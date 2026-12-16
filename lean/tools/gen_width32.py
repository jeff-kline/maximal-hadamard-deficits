# SPDX-License-Identifier: GPL-3.0-only
"""Regenerate the width-32 Lean data from code/expanded.json.

Writes P0.lean ... P4.lean, Basis.lean and Recs.lean of lean/MaxDef/Width32/.  The pruning rows
(triples (i, k, s), meaning the row (P_i + s P_k)/2 of the array P) chosen for each array are read
from lean/tools/pruning-rows.json.  Run from anywhere with Python 3 (standard library only):

    python3 lean/tools/gen_width32.py            # rewrite the committed files
    python3 lean/tools/gen_width32.py --check    # regenerate in a temporary directory and compare
"""
import json, os, re, sys, tempfile, filecmp

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))) + '/'
CHECK = '--check' in sys.argv[1:]
COMMITTED = ROOT + 'lean/MaxDef/Width32/'
OUT = tempfile.mkdtemp() + '/' if CHECK else COMMITTED
QSEL = json.load(open(ROOT + 'lean/tools/pruning-rows.json'))
DEPTH = 4


d = json.load(open(ROOT + 'code/expanded.json'))
r32 = [x for x in d if x['b'] == 32][0]
Ps = {}
for i, p in enumerate(r32['proofs']):
    Ps.setdefault(tuple(p['rows'][0]), []).append(i)
keys = list(Ps.keys())


def getQ(k):
    return QSEL[str(k)]




def ent(P, i, j):
    return -1 if (P[i] >> j) & 1 else 1


def pk(ds):
    return sum(v * 256 ** t for t, v in enumerate(ds))


def chk(R, S, Rm):
    for _ in range(R):
        a, b = S % 256, Rm % 256
        if not (64 <= a + b and a <= 64 + b):
            return False
        S //= 256
        Rm //= 256
    return True


def emit(k):
    P = keys[k]
    nR = len(P)
    Q = getQ(k)
    R = len(Q)
    u = [[(ent(P, q[0], j) + q[2] * ent(P, q[1], j)) // 2 for j in range(32)] for q in Q]
    for r in u:
        assert all(v in (0, 1, -1) for v in r)
    cP = [pk([1 if u[t][j] == 1 else 0 for t in range(R)]) for j in range(32)]
    cN = [pk([1 if u[t][j] == -1 else 0 for t in range(R)]) for j in range(32)]
    cA = [pk([0 if u[t][j] == 0 else 1 for t in range(R)]) for j in range(32)]
    S1 = pk([64 + u[t][0] for t in range(R)])
    Rm1 = pk([sum(abs(u[t][j]) for j in range(1, 32)) for t in range(R)])
    cnt = [0]
    leaves = []
    chunks = []

    def term(n, j, S, Rm, m, depth):
        if not chk(R, S, Rm):
            return "go_pruned _ _ _ _ _ %d %d %d %d %d (by decide +kernel)" % (n - 1, j, S, Rm, m)
        if depth == DEPTH:
            name = "c%d" % len(chunks)
            chunks.append((name, n, j, S, Rm, m))
            return name
        s1 = S + cP[j] - cN[j]
        s2 = S + cN[j] - cP[j]
        r = Rm - cA[j]
        a = term(n - 1, j + 1, s1, r, m, depth + 1)
        b = term(n - 1, j + 1, s2, r, m + (1 << j), depth + 1)
        return ("go_node _ _ _ _ _ %d %d %d %d %d %d %d %d %d %d (by decide +kernel) (by decide +kernel) "
                "(by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨%s, %s⟩)"
                % (n - 1, j, S, Rm, m, s1, r, s2, r, m + (1 << j), a, b))

    def go(n, j, S, Rm, m):
        cnt[0] += 1
        if not chk(R, S, Rm):
            return
        if n == 0:
            leaves.append(m)
            return
        go(n - 1, j + 1, S + cP[j] - cN[j], Rm - cA[j], m)
        go(n - 1, j + 1, S + cN[j] - cP[j], Rm - cA[j], m + (1 << j))

    sys.setrecursionlimit(10000)
    go(31, 1, S1, Rm1, 0)
    for v in leaves:
        for i in range(nR):
            assert sum(ent(P, i, j) * (-1 if (v >> j) & 1 else 1) for j in range(32)) == 0
    V = sorted(leaves)
    tree = term(31, 1, S1, Rm1, 0, 0)
    nodes = cnt[0]
    lst = lambda l: "[" + ", ".join(str(x) for x in l) + "]"
    ns = "MaxDef.W32.P%d" % k
    sp = Ps[P]
    qs = "[" + ", ".join("(%d, %d, %d)" % tuple(q) for q in Q) + "]"
    out = f"""import MaxDef.Width32.Common

/-!
# Width 32, array P{k}: completeness of the vector set

Array `P{k}` has {nR} rows of length 32.  It is the row array of the width-32 certificate records
with indices {sp} of `code/expanded.json` (record index within the width-32 list).

Mirror of this exact search outside Lean: nodes = {nodes}, pruning rows = {R}, solutions up to
sign `|V| = {len(V)}`, chunk depth {DEPTH} ({len(chunks)} chunks).
-/

set_option maxHeartbeats 1000000

namespace {ns}

open MaxDef.W32 Matrix

/-- Number of rows of `P{k}`. -/
def nR : ℕ := {nR}

/-- Row masks of `P{k}` (bit `j` set: entry `-1` at column `j`). -/
def mp : List ℕ := {lst(P)}

/-- Pruning rows `(i, k, s)` denote `(P_i + s P_k)/2`. -/
def Q : List (ℕ × ℕ × ℤ) := {qs}

/-- Representatives of the solutions with first entry `1`, as masks (bit set: entry `-1`). -/
def V : List ℕ := {lst(V)}

def colP : List ℕ := {lst(cP)}

def colN : List ℕ := {lst(cN)}

def colA : List ℕ := {lst(cA)}

def S1 : ℕ := {S1}

def Rm1 : ℕ := {Rm1}

/-- The search with the tables of `P{k}`. -/
abbrev goP : ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  go Q.length (fun j => colP.getD j 0) (fun j => colN.getD j 0) (fun j => colA.getD j 0) V

theorem hQi : ∀ t, t < Q.length →
    (Q.getD t (0, 0, 0)).1 < nR ∧ (Q.getD t (0, 0, 0)).2.1 < nR := by
  decide +kernel

theorem hQ2 : ∀ t, t < Q.length → ∀ k, k < 32 → 2 * uOf mp Q t k =
    eP mp (Q.getD t (0, 0, 0)).1 k + (Q.getD t (0, 0, 0)).2.2 * eP mp (Q.getD t (0, 0, 0)).2.1 k := by
  decide +kernel

theorem hu : ∀ t, t < Q.length → ∀ k, k < 32 →
    uOf mp Q t k = 0 ∨ uOf mp Q t k = 1 ∨ uOf mp Q t k = -1 := by
  decide +kernel

theorem hP : ∀ j, j < 32 → colP.getD j 0 =
    packF Q.length (fun t => if uOf mp Q t j = 1 then 1 else 0) := by
  decide +kernel

theorem hN : ∀ j, j < 32 → colN.getD j 0 =
    packF Q.length (fun t => if uOf mp Q t j = -1 then 1 else 0) := by
  decide +kernel

theorem hA : ∀ j, j < 32 → colA.getD j 0 =
    packF Q.length (fun t => if uOf mp Q t j = 0 then 0 else 1) := by
  decide +kernel

theorem hS1 : S1 = packF Q.length (fun t => (64 + uOf mp Q t 0).toNat) := by
  decide +kernel

theorem hR1 : Rm1 = packF Q.length (fun t => (absFrom (uOf mp Q) t 1 31).toNat) := by
  decide +kernel

theorem Vvalid : ∀ v ∈ V, (∀ i : Fin 32, ofMaskV v i = 1 ∨ ofMaskV v i = -1) ∧
    PmM nR mp *ᵥ ofMaskV v = 0 := by
  decide +kernel

"""
    binders = " ".join(f"({name} : goP {n} {j} {S} {Rm} {m} = true)" for (name, n, j, S, Rm, m) in chunks)
    names = " ".join(name for (name, n, j, S, Rm, m) in chunks)
    out += f"""/-- The whole search, assembled from the chunk statements. -/
theorem search_of {binders} :
    goP 31 1 S1 Rm1 0 = true :=
  {tree}

"""
    for (name, n, j, S, Rm, m) in chunks:
        out += f"theorem {name} : goP {n} {j} {S} {Rm} {m} = true := by decide +kernel\n\n"
    out += f"""theorem search : goP 31 1 S1 Rm1 0 = true := search_of {names}

/-- Completeness: every `±1` vector in the kernel of `P{k}` is, up to sign, listed. -/
theorem vP_complete : ∀ x : Fin 32 → ℤ, IsSignVec x → PmM nR mp *ᵥ x = 0 →
    x ∈ Vset V ∨ -x ∈ Vset V :=
  complete_of_go nR mp Q V _ _ _ S1 Rm1 hQi hQ2 hu hP hN hA hS1 hR1 search

/-- Every listed vector is a `±1` vector in the kernel of `P{k}`. -/
theorem Vset_valid : ∀ y ∈ Vset V, IsSignVec y ∧ PmM nR mp *ᵥ y = 0 :=
  Vset_valid_of nR mp V Vvalid

end {ns}
"""
    open(OUT + "P%d.lean" % k, 'w').write(out)
    print(k, "records", sp, "nR", nR, "R", R, "nodes", nodes, "|V|", len(V), "chunks", len(chunks))


for k in range(5):
    emit(k)

# ---- Hadamard basis and records ----
kof = {k: n for n, k in enumerate(keys)}


def ent2(m, j):
    return -1 if (m >> j) & 1 else 1


def dot(a, x):
    return sum(ent2(a, j) * x[j] for j in range(32))


def vecs(k):
    s = open(OUT + 'P%d.lean' % k).read()
    m = re.search(r'def V : List ℕ := \[([^\]]*)\]', s)
    V = [int(t) for t in m.group(1).split(',')]
    return V


lst = lambda l: "[" + ", ".join(str(x) for x in l) + "]"

basis = r32['basis']
assert len(basis) == 32
# Basis file
bs = f"""import MaxDef.Width32.Link

/-!
# The Hadamard matrix of order 32 used for the full blocks

The rows are the masks `basis` of the width-32 entry of `code/expanded.json`.
-/

namespace MaxDef.W32

open Matrix MaxDef

/-- Row masks of a Hadamard matrix of order `32` (bit `j` set: entry `-1`). -/
def basis32 : List ℕ := {lst(basis)}

/-- The rows of the Hadamard matrix of order `32`. -/
def HB32 (a : ℕ) : Fin 32 → ℤ := rowOf basis32 a

theorem HB32_sign : ∀ a < 32, IsSignVec (HB32 a) := fun a _ => rowOf_sign _ _

theorem HB32_orth : ∀ a < 32, ∀ b < 32, a ≠ b → HB32 a ⬝ᵥ HB32 b = 0 := by
  decide +kernel

theorem HB32_col : ∀ r s : Fin 32,
    ∑ a ∈ Finset.range 32, HB32 a r * HB32 a s = if r = s then 32 else 0 := by
  decide +kernel

end MaxDef.W32
"""
open(OUT + 'Basis.lean', 'w').write(bs)

# sanity: basis orthogonal
for a in range(32):
    for b in range(32):
        v = sum(ent2(basis[a], j) * ent2(basis[b], j) for j in range(32))
        assert v == (32 if a == b else 0)

head = """import MaxDef.Width32.P0
import MaxDef.Width32.P1
import MaxDef.Width32.P2
import MaxDef.Width32.P3
import MaxDef.Width32.P4
import MaxDef.Width32.Basis
import MaxDef.Width32.Cover
import MaxDef.Mix.Pair
import MaxDef.Mix.Double

/-!
# The twelve width-32 certificate records

Records are indexed as in the `proofs` list of the width-32 entry of `code/expanded.json`.
Eleven are `pair` records and one (index 11) is a `double` record.  Each pair record is checked
against `V(P)` through the completeness theorem `vP_complete` of the module of its array `P`.
-/

namespace MaxDef.W32

open Matrix MaxDef

"""
body = ""
okdefs = []
for i, p in enumerate(r32['proofs']):
    P = tuple(p['rows'][0])
    k = kof[P]
    V = vecs(k)
    if p['kind'] == 'pair':
        A, B, T = p['rows'][1], p['rows'][2], p['rows'][3]
        nA, nB = len(A), len(B)
        nP = len(P)
        dd, ee = p['d'], p['e']
        assert nP + nA + dd == 32 and nP + nB + ee == 32 and len(T) == nA * nB
        for v in V:
            da = [dot(a, [ent2(v, j) for j in range(32)]) for a in A]
            db = [dot(b, [ent2(v, j) for j in range(32)]) for b in B]
            s = sum(da[a] * T[a * nB + b] * db[b] for a in range(nA) for b in range(nB))
            assert s > 0, (i, v, s)
        body += f"""/-! ### Record {i}: pair, `P{k}`, deficits `({dd}, {ee})` -/

namespace Rec{i}

def Alist : List ℕ := {lst(A)}

def Blist : List ℕ := {lst(B)}

def Tlist : List ℤ := {lst(T)}

def Tf (a b : ℕ) : ℤ := Tlist.getD (a * {nB} + b) 0

theorem posV : ∀ v ∈ P{k}.V,
    0 < Fq Alist.length Blist.length (rowOf Alist) (rowOf Blist) Tf (ofMaskV v) := by
  decide +kernel

def pd : PairData where
  nP := P{k}.nR
  nA := Alist.length
  nB := Blist.length
  P := rowOf P{k}.mp
  A := rowOf Alist
  B := rowOf Blist
  T := Tf
  d := {dd}
  e := {ee}
  hdA := by decide
  hdB := by decide
  sP := fun p _ => rowOf_sign _ _
  sA := fun a _ => rowOf_sign _ _
  sB := fun b _ => rowOf_sign _ _
  orthA := by decide +kernel
  orthB := by decide +kernel
  pos := pos_of_V _ _ _ _ _ P{k}.vP_complete posV

/-- Pair record {i}: deficits `I * {dd} + J * {ee}` with `I + J ≤ h`. -/
theorem ok : PairOK {dd} {ee} := fun h hh I J hIJ =>
  pair_occurs pd hh HB32 HB32_sign HB32_orth HB32_col I J hIJ

end Rec{i}

"""
        okdefs.append((i, dd, ee))
    else:
        pairs = p['rows'][-1]
        assert len(pairs) % 2 == 0
        nC = len(pairs) // 2
        nP = len(P)
        assert p['d'] == 64 - 2 * nP - nC
        body += f"""/-! ### Record {i}: double, `P{k}`, deficit {p['d']} -/

namespace Rec{i}

/-- Pairs of masks `(x_j, y_j)`, flattened. -/
def Clist : List ℕ := {lst(pairs)}

def Cx (j : ℕ) : Fin 32 → ℤ := rowOf Clist (2 * j)

def Cy (j : ℕ) : Fin 32 → ℤ := rowOf Clist (2 * j + 1)

theorem hmax : ∀ v1 ∈ P{k}.V, ∀ v2 ∈ P{k}.V,
    ∀ x ∈ [ofMaskV v1, -ofMaskV v1], ∀ y ∈ [ofMaskV v2, -ofMaskV v2],
    ∃ j < {nC}, Cx j ⬝ᵥ x + Cy j ⬝ᵥ y ≠ 0 := by
  decide +kernel

def dd : DoubleData where
  nP := P{k}.nR
  nC := {nC}
  P := rowOf P{k}.mp
  Cx := Cx
  Cy := Cy
  d := {p['d']}
  hd := by decide
  sP := fun p _ => rowOf_sign _ _
  sCx := fun j _ => rowOf_sign _ _
  sCy := fun j _ => rowOf_sign _ _
  orthP := by decide +kernel
  CP := by decide +kernel
  orthC := by decide +kernel
  maxC := by
    intro u v hu hv hPu hPv
    obtain ⟨v1, hv1, e1⟩ := vcomplete' P{k}.vP_complete u hu hPu
    obtain ⟨v2, hv2, e2⟩ := vcomplete' P{k}.vP_complete v hv hPv
    have := hmax v1 hv1 v2 hv2 u (by rcases e1 with h | h <;> simp [h]) v
      (by rcases e2 with h | h <;> simp [h])
    exact this

/-- The double record: deficit `{p['d']}` at every length `32 h` with `h ≥ 2`. -/
theorem ok : ∀ h, 2 ≤ h → IsHadamardOrder h → DeficitOccurs (32 * h) {p['d']} :=
  fun h hh2 hh => double_occurs dd hh2 hh HB32 HB32_sign HB32_orth HB32_col

end Rec{i}

"""
        dbl = (i, p['d'])

# PairOK def must come before
pre = """/-- The pair record with deficits `(d, e)` supplies `I d + J e` for `I + J ≤ h`. -/
def PairOK (d e : ℕ) : Prop :=
  ∀ h, IsHadamardOrder h → ∀ I J, I + J ≤ h → DeficitOccurs (32 * h) (I * d + J * e)

"""
allp = "[" + ", ".join("(%d, %d)" % (dd, ee) for (_, dd, ee) in okdefs) + "]"
tail = """theorem pairOK_all : ∀ p ∈ pairList, PairOK p.1 p.2 := by
  intro p hp
  simp [pairList] at hp
  rcases hp with """ + " | ".join("rfl" for _ in okdefs) + """
""" + "".join(f"  · exact Rec{i}.ok\n" for (i, _, _) in okdefs) + """
end MaxDef.W32
"""
open(OUT + 'Recs.lean', 'w').write(head + pre + body + tail)
print("records ok", len(okdefs), dbl)

if CHECK:
    bad = [f for f in ['P0.lean', 'P1.lean', 'P2.lean', 'P3.lean', 'P4.lean', 'Basis.lean', 'Recs.lean']
           if not filecmp.cmp(OUT + f, COMMITTED + f, shallow=False)]
    print('MISMATCH: ' + ', '.join(bad) if bad else 'Width-32 Lean data MATCH')
    sys.exit(1 if bad else 0)
