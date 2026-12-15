"""Exact verifier for expanded.json (standard library only).

Port of check-expanded.mjs.  Usage: check_expanded.py [path/to/expanded.json]
(run it with the isolated-mode flag -I from a virtual environment).
All decisions use Python integers; no floating point is involved.  Any failed
check prints a message to stderr and exits with status 1 (no bare assert).
"""
import json
import os
import sys


class CheckFailure(Exception):
    pass


def check(cond, msg):
    if not cond:
        raise CheckFailure(msg)


def isint(v):
    # JSON integers only: reject bool and float (the JS accepts integral floats
    # like 3.0; expanded.json contains none, so this is only stricter).
    return type(v) is int


GOALS = [20, 26, 16, 19, 21, 23]


def verify_width(idx, rec):
    b, basis, proofs = rec["b"], rec["basis"], rec["proofs"]
    m = b // 2
    t = 2 ** m
    all_ = t * t - 1
    goal = GOALS[idx]
    mask = t - 1

    # popcount table for m-bit halves (exact; Python 3.9 has no int.bit_count)
    pc = bytearray(t)
    for i in range(1, t):
        pc[i] = pc[i >> 1] + (i & 1)

    def valid(x):
        check(isint(x) and 0 <= x <= all_, "invalid mask %r at width %d" % (x, b))

    def negate(x):
        return all_ - x

    def dot(x, y):
        return b - 2 * (pc[(x & mask) ^ (y & mask)] + pc[(x >> m) ^ (y >> m)])

    def gram(rows):
        for r in rows:
            valid(r)
        for i in range(len(rows)):
            for j in range(i + 1):
                check(dot(rows[i], rows[j]) == (b if i == j else 0),
                      "Gram failure at width %d, rows %d,%d" % (b, i, j))

    gram(basis)
    check(len(basis) == b, "basis length %d != %d at width %d" % (len(basis), b, b))

    # A possible sign column is balanced on each half: the common rows P[0]=0
    # and P[1]=t-1 force wt(low)=wt(high)=m/2.  Fix the last sign (bit m-1 of
    # the high half) to 0 (y < t/2); exactly one of v, -v has this property, so
    # the pool is V(P) up to sign.  Low and high halves are matched by the
    # exact tuple of half distances (replacing the JS 32-bit hash); the final
    # exact dot-product test over all of P is kept.  The JS retains hash
    # collisions and filters them by that test, so its output set equals the
    # set of exact-key matches passing the dot test, i.e. the set built here
    # (same enumeration order: y ascending, x ascending).
    halves = [x for x in range(t) if pc[x] == m // 2]
    cache = {}

    def pool(P):
        tag = tuple(P)
        if tag in cache:
            return cache[tag]
        gram(P)
        check(P[0] == 0, "P[0] != 0 at width %d" % b)
        check(P[1] == t - 1, "P[1] != t-1 at width %d" % b)
        L = [x & mask for x in P]
        H = [x >> m for x in P]
        Ltail, Htail = L[2:], H[2:]
        left = {}
        for x in halves:
            key = tuple(pc[x ^ l] for l in Ltail)
            left.setdefault(key, []).append(x)
        out = []
        half_t = t // 2
        for y in halves:
            if y < half_t:
                key = tuple(m - pc[y ^ h] for h in Htail)
                for x in left.get(key, ()):
                    v = x + t * y
                    if all(dot(v, a) == 0 for a in P):
                        out.append(v)
        check(len(out) > 0, "empty pool at width %d" % b)
        cache[tag] = out
        return out

    for rcd in proofs:
        kind, d, e, rows = rcd["kind"], rcd["d"], rcd["e"], rcd["rows"]
        P = rows[0]
        p = pool(P)
        if kind == "solo" or kind == "pair":
            A = rows[1]
            gram(P + A)
            check(b - len(P) - len(A) == d, "deficit d mismatch (%s, width %d)" % (kind, b))
            if kind == "solo":
                check(e == 0, "solo record with e != 0 at width %d" % b)
                for x in p:
                    check(any(dot(a, x) != 0 for a in A),
                          "solo: sign vector orthogonal to all of A at width %d" % b)
            else:
                B, M = rows[2], rows[3]
                gram(P + B)
                check(b - len(P) - len(B) == e, "deficit e mismatch (pair, width %d)" % b)
                check(len(M) == len(A) * len(B), "M size mismatch at width %d" % b)
                check(all(isint(v) and abs(v) <= 1000000 for v in M), "bad M entry at width %d" % b)
                for x in p:
                    da = [dot(a, x) for a in A]
                    dz = [dot(z, x) for z in B]
                    s = 0
                    k = 0
                    for u in da:
                        for w in dz:
                            s += u * M[k] * w
                            k += 1
                    check(s > 0, "pair: non-positive form value at width %d" % b)
        else:
            check(kind == "double" or kind == "extra", "unknown kind %r" % (kind,))
            pairs = rows[-1]
            check(len(pairs) % 2 == 0, "odd length pair list at width %d" % b)
            for v in pairs:
                valid(v)
            C = [pairs[i * 2:i * 2 + 2] for i in range(len(pairs) // 2)]
            check(d == 2 * b - 2 * len(P) - len(C), "double/extra deficit mismatch at width %d" % b)
            for x, y in C:
                check(all(dot(r, x) == 0 and dot(r, y) == 0 for r in P),
                      "pair row not orthogonal to P at width %d" % b)
            for i in range(len(C)):
                for j in range(i):
                    check(dot(C[i][0], C[j][0]) + dot(C[i][1], C[j][1]) == 0,
                          "pair rows not orthogonal at width %d" % b)
            both = p + [negate(x) for x in p]
            # A global sign fixes the last sign in the first half.
            for x in p:
                for y in both:
                    check(any(dot(a, x) + dot(z, y) != 0 for a, z in C),
                          "uncovered sign vector pair at width %d" % b)
            if kind == "extra":
                A = rows[1]
                gram(P + A)
                check(e == b - len(P) - len(A), "extra e mismatch at width %d" % b)
                imgs = set(tuple(dot(a, x) for a in A) for x in both)
                check(len(imgs) == len(both), "extra: map not injective at width %d" % b)
            else:
                check(e == 0, "double record with e != 0 at width %d" % b)

    def coverage(h):
        S = {0}
        for r in proofs:
            kind, d, e = r["kind"], r["d"], r["e"]
            if kind == "solo" or kind == "pair":
                for i in range(h + 1):
                    for j in range(h - i + 1):
                        S.add(d * i + e * j)
            else:
                for j in range(h - 1):
                    S.add(d + j * e)
        return S

    small = b <= 24
    for h in ([2] if small else [1, 2, 4, 5, 6, 7]):
        S = coverage(h)
        top = goal if small else h * goal
        for d in range(8, top + 1):
            if d == 8 or d == 12 or d >= 14:
                check(d in S, "uncovered %s" % ([b, h, d],))

    if b >= 28:
        for j in range(14, goal):
            check(any(v["kind"] == "pair" and v["d"] == j and v["e"] == j + 1 for v in proofs),
                  "missing pair record (%d,%d) at width %d" % (j, j + 1, b))
        check(7 * goal + 1 >= 14 * 8, "7*goal+1 < 112")

    print("Width %d passed %d records and coverage up to %s"
          % (b, len(proofs), str(goal) + ("" if small else "h")))
    sys.stdout.flush()


def main(argv):
    if len(argv) > 2:
        sys.stderr.write("usage: check_expanded.py [expanded.json]\n")
        return 2
    path = argv[1] if len(argv) == 2 else os.path.join(
        os.path.dirname(os.path.abspath(__file__)), "expanded.json")
    try:
        with open(path, "r") as fh:
            data = json.load(fh)
        check(isinstance(data, list) and [x["b"] for x in data] == [20, 24, 28, 32, 36, 40],
              "widths are not [20,24,28,32,36,40]")
        for idx, rec in enumerate(data):
            verify_width(idx, rec)
    except CheckFailure as ex:
        sys.stderr.write("FAILED: %s\n" % ex)
        return 1
    except (KeyError, TypeError, IndexError, ValueError, AttributeError, OSError) as ex:
        sys.stderr.write("FAILED (malformed input or file): %s: %s\n" % (type(ex).__name__, ex))
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
