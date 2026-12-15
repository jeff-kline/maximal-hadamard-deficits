import MaxDef.Basic

/-!
# Feasibility probe: kernel proof that the vector set `V(P)` is complete (width 32)

`P` is one of the five distinct arrays `P` (as 32-column sign arrays with `12` rows) that occur in
the width-32 records of `code/expanded.json` (record indices [3] of the width-32 list).  We prove that every
`±1` vector `x` of length 32 with `P x = 0` is, up to sign, one of the 71 listed vectors, by a
verified depth-first search closed with `decide +kernel`.

The search fixes the coordinates in order (the first coordinate is `+1`; the sign is recovered at
the end) and prunes a node when some pruning row `u` of the list `Q` has a partial sum that the
remaining coordinates cannot cancel.  Each pruning row is `u = (P_i + s P_k) / 2` with entries in
`{0, ±1}`, so `u x = 0` for every solution `x`, and the bound on the remaining part of the sum is
the number of nonzero entries of `u` still to come.  The soundness theorem `go_sound` is proved
for arbitrary data; only the final `go_check` is a kernel computation.

Search statistics measured in Python for this exact search (nodes = calls of `go`, rows = rows
examined by `bad`): nodes = 321643, rows = 2908352.
-/

set_option profiler true
set_option profiler.threshold 200

namespace MaxDef.ProbeB

open Matrix

/-- Row masks of the array `P`: bit `j` of `maskP i` is set where row `i` has entry `-1` at column `j`. -/
def maskP : List ℕ := [0, 65535, 1431022649, 1156933783, 1850929745, 1907914292, 1499845411, 594420087, 264849138, 129816681, 691751833, 1831448782]

/-- Entry `(i, j)` of `P`. -/
def e (i j : ℕ) : ℤ := if Nat.testBit (maskP.getD i 0) j then -1 else 1

/-- The array `P`. -/
def Pm : Matrix (Fin 12) (Fin 32) ℤ := Matrix.of fun i j => e i j

/-- Pruning rows `(i, k, s)` denote `u = (P_i + s P_k) / 2`. -/
def Q : List (ℕ × ℕ × ℤ) := [(0, 1, -1), (1, 10, -1), (2, 3, -1), (2, 6, -1), (3, 9, -1), (4, 5, 1), (4, 11, -1), (5, 8, 1), (6, 9, 1), (7, 10, -1), (8, 9, -1), (10, 11, -1)]

/-- Entry `j` of the pruning row `q`. -/
def uf (q : ℕ × ℕ × ℤ) (j : ℕ) : ℤ := (e q.1 j + q.2.2 * e q.2.1 j) / 2

/-- Column `j` of the pruning rows, tabulated. -/
def colTab : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, -1, 1, -1, 0, 1, -1],
    [1, -1, 1, 1, -1, 1, 1, 0, 0, -1, -1, 1],
    [1, -1, 1, 0, -1, 0, 1, 0, 1, -1, 0, 1],
    [1, 0, -1, -1, 1, 1, 1, 1, 0, 1, 1, 0],
    [1, 0, 0, -1, -1, -1, -1, -1, 1, 0, -1, -1],
    [1, -1, -1, 0, 1, 0, 0, -1, -1, -1, 0, 0],
    [1, -1, 0, 0, 1, 0, 0, 0, 0, -1, 0, 1],
    [1, 0, 1, 0, -1, 1, 1, 0, 1, 1, -1, 0],
    [1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, -1],
    [1, 0, 0, 1, 0, -1, -1, -1, 0, 1, -1, -1],
    [1, -1, -1, -1, 0, 0, 0, -1, 1, 0, -1, 0],
    [1, 0, 0, -1, 0, 1, 0, 1, 0, 1, 1, -1],
    [1, -1, 0, 1, 1, -1, 0, 0, -1, 0, 1, 1],
    [1, -1, 0, -1, -1, -1, 0, 0, 1, -1, 0, 1],
    [1, 0, 1, 1, 0, -1, -1, -1, -1, 1, 0, -1],
    [1, -1, -1, 0, 1, 0, 0, 1, -1, 0, 1, 1],
    [0, 1, 0, 0, -1, 1, 1, 0, 0, 1, -1, 0],
    [0, 1, -1, -1, 0, 0, -1, 1, 1, 0, 0, -1],
    [0, 0, 1, 1, 0, 1, 0, 1, -1, -1, 1, 0],
    [0, 1, -1, -1, 1, 0, 1, -1, 0, 0, 0, 0],
    [0, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1, -1],
    [0, 1, 1, 1, 0, 0, 1, 0, -1, 0, 1, 0],
    [0, 0, 0, 0, -1, 0, -1, 0, 0, -1, -1, 0],
    [0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0],
    [0, 1, -1, 0, 1, 0, 1, -1, -1, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, -1, 0, 0, -1, 0, 0],
    [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1],
    [0, 1, 0, 1, 0, 0, 0, 0, 0, 1, -1, 0],
    [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0]]

/-- Representatives `x` of `V(P)` up to sign (first entry `1`), as lists of length 32. -/
def Vl : List (List ℤ) := [
    [1, 1, 1, 1, 1, -1, -1, -1, -1, -1, 1, -1, -1, -1, 1, 1, -1, 1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1, -1, -1, 1, 1],
    [1, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, -1],
    [1, 1, 1, 1, -1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, -1, -1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1, 1, -1, -1, -1],
    [1, 1, 1, 1, -1, -1, -1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1],
    [1, 1, 1, 1, -1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, -1, 1, -1, 1, -1, -1, 1, -1],
    [1, 1, 1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, -1, 1, -1, 1, -1, -1, -1, 1, 1, -1],
    [1, 1, 1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1, 1, -1, 1, -1, -1, 1, -1, 1],
    [1, 1, 1, -1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, 1],
    [1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, -1, -1, -1, -1, -1, 1, -1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, -1, 1, 1],
    [1, 1, 1, -1, -1, 1, -1, 1, -1, -1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1],
    [1, 1, 1, -1, -1, 1, -1, 1, -1, -1, -1, 1, -1, -1, 1, 1, -1, 1, -1, 1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1],
    [1, 1, 1, -1, -1, 1, -1, -1, -1, 1, 1, 1, -1, -1, -1, 1, -1, -1, -1, 1, 1, 1, 1, -1, -1, -1, 1, 1, -1, 1, -1, 1],
    [1, 1, 1, -1, -1, -1, 1, -1, 1, -1, 1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, -1, 1, 1, -1, -1],
    [1, 1, -1, 1, 1, 1, 1, 1, -1, 1, -1, -1, -1, -1, -1, -1, -1, -1, 1, -1, 1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1],
    [1, 1, -1, 1, 1, 1, -1, 1, -1, 1, -1, -1, 1, -1, -1, -1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1],
    [1, 1, -1, 1, 1, 1, -1, -1, 1, -1, -1, -1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, -1, 1, -1, 1, -1, 1, -1, -1, 1, 1],
    [1, 1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1, -1, 1, -1, 1, -1, -1, 1, -1, 1, 1, -1, -1],
    [1, 1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, -1, 1, -1, -1, -1, -1, 1, -1, 1, 1, -1, -1, 1, -1, 1, 1, 1, -1, -1, 1],
    [1, 1, -1, 1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1, -1, -1, -1, -1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1],
    [1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, -1, 1, -1, 1, -1, 1, 1, 1, -1, -1, -1, -1, 1, 1, -1, -1, -1, -1, 1, 1, 1],
    [1, 1, -1, 1, 1, -1, -1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1],
    [1, 1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1],
    [1, 1, -1, 1, -1, 1, 1, 1, -1, 1, -1, -1, -1, 1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1, 1, 1, -1, 1, -1],
    [1, 1, -1, 1, -1, 1, 1, -1, -1, 1, -1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, -1, 1, -1, -1, 1, -1, 1, 1, -1, 1],
    [1, 1, -1, 1, -1, 1, -1, 1, -1, -1, -1, -1, 1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1],
    [1, 1, -1, 1, -1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, 1, -1, -1, 1, -1, 1],
    [1, 1, -1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, 1],
    [1, 1, -1, -1, 1, 1, 1, 1, -1, -1, -1, 1, 1, -1, -1, -1, 1, -1, -1, -1, 1, -1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1],
    [1, 1, -1, -1, 1, 1, 1, -1, -1, -1, 1, 1, 1, -1, -1, -1, 1, -1, 1, 1, 1, -1, -1, -1, -1, -1, -1, 1, -1, 1, 1, 1],
    [1, 1, -1, -1, 1, -1, 1, 1, -1, -1, 1, -1, 1, -1, -1, 1, 1, 1, 1, -1, 1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, -1],
    [1, 1, -1, -1, 1, -1, 1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1, 1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, 1],
    [1, 1, -1, -1, -1, 1, 1, 1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1],
    [1, 1, -1, -1, -1, 1, -1, 1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1, 1, 1, -1, -1, -1, 1, -1, -1, 1, 1, 1, 1, -1, -1],
    [1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1, 1, 1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, -1, -1, -1, 1, 1, 1, -1, -1],
    [1, -1, 1, 1, 1, 1, 1, -1, 1, -1, -1, -1, 1, -1, -1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, -1, -1, 1, 1],
    [1, -1, 1, 1, 1, 1, -1, 1, -1, -1, -1, -1, 1, -1, 1, -1, -1, -1, 1, 1, -1, -1, 1, -1, -1, -1, 1, 1, 1, 1, -1, 1],
    [1, -1, 1, 1, 1, -1, 1, 1, -1, 1, -1, -1, 1, -1, -1, -1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1, -1, -1, 1, -1, 1, -1],
    [1, -1, 1, 1, 1, -1, 1, -1, 1, -1, -1, -1, 1, -1, 1, -1, 1, -1, -1, -1, -1, -1, 1, 1, 1, -1, 1, -1, 1, 1, -1, 1],
    [1, -1, 1, 1, 1, -1, -1, 1, -1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, -1],
    [1, -1, 1, 1, 1, -1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1, -1],
    [1, -1, 1, 1, -1, 1, 1, -1, -1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, -1, -1, -1, 1, -1, -1, 1, 1],
    [1, -1, 1, 1, -1, -1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1, 1, -1, 1, -1],
    [1, -1, 1, 1, -1, -1, -1, 1, 1, 1, 1, -1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, -1, 1, -1],
    [1, -1, 1, 1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, -1, -1, 1, -1, 1, -1, -1, -1, 1, 1, 1, 1, -1, 1, -1, 1, -1, -1],
    [1, -1, 1, -1, 1, 1, 1, 1, -1, 1, -1, -1, -1, -1, -1, 1, 1, -1, 1, -1, 1, -1, -1, -1, 1, -1, 1, -1, 1, 1, -1, 1],
    [1, -1, 1, -1, 1, 1, 1, -1, -1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, -1, -1, -1, 1, -1, 1, 1, 1],
    [1, -1, 1, -1, 1, 1, -1, 1, 1, -1, 1, -1, -1, -1, -1, 1, -1, -1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1],
    [1, -1, 1, -1, 1, 1, -1, 1, -1, 1, -1, -1, 1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1, -1, -1, 1, -1, 1],
    [1, -1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, -1, -1, 1],
    [1, -1, 1, -1, -1, 1, 1, 1, -1, 1, -1, -1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1, 1, 1, -1, -1, -1],
    [1, -1, 1, -1, -1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, -1, 1, -1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, -1, 1],
    [1, -1, 1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1, -1, -1, 1, 1, -1, -1, 1, 1, -1],
    [1, -1, 1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1],
    [1, -1, 1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, -1, 1, -1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, 1],
    [1, -1, 1, -1, -1, -1, 1, -1, -1, 1, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, 1, -1, 1, -1, 1, -1, -1, 1, -1, -1, -1, 1],
    [1, -1, 1, -1, -1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, 1, -1, -1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, -1, -1],
    [1, -1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, -1, 1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1],
    [1, -1, -1, 1, 1, -1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, -1, -1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, 1, 1],
    [1, -1, -1, 1, 1, -1, 1, -1, 1, 1, 1, -1, -1, 1, -1, -1, -1, -1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, -1, -1, 1, 1],
    [1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, -1, -1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1, -1, -1, -1, -1, 1, -1, -1, 1, 1],
    [1, -1, -1, 1, -1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1, -1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1],
    [1, -1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, -1, 1, -1, -1, 1, 1, -1, 1, -1, 1, -1, 1, 1, -1, 1],
    [1, -1, -1, -1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, -1, -1, 1, -1, 1, -1, 1, -1, -1, -1, 1, -1, 1, -1, -1, 1, 1, 1],
    [1, -1, -1, -1, 1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1, -1, -1, 1, 1],
    [1, -1, -1, -1, -1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, -1, -1, -1, 1, 1, -1, -1, -1, 1, -1, -1, 1, 1, 1, 1, 1, -1],
    [1, -1, -1, -1, -1, 1, 1, 1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1, 1, -1, -1, 1, -1],
    [1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, -1, 1],
    [1, -1, -1, -1, -1, -1, 1, 1, 1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1, -1, 1, 1, -1, -1],
    [1, -1, -1, -1, -1, -1, 1, 1, -1, 1, 1, 1, -1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1, -1, 1, 1, 1, -1, -1],
    [1, -1, -1, -1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, 1, -1, 1, -1, -1, -1, -1, 1, 1, -1, 1, 1, -1, -1, 1, 1, -1, 1],
    [1, -1, -1, -1, -1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1, -1, 1, 1, 1, 1, -1, 1, -1, -1, 1, -1, 1]]

/-- The vector of a list. -/
def toVec (l : List ℤ) : Fin 32 → ℤ := fun i => l.getD i.val 0

/-- The set `V(P)` up to sign, as the vectors of the list `Vl`. -/
def Vset : Set (Fin 32 → ℤ) := {y | ∃ l ∈ Vl, y = toVec l}

/-- Extension of a vector on `Fin 32` to `ℕ`. -/
def xe (y : Fin 32 → ℤ) (k : ℕ) : ℤ := if h : k < 32 then y ⟨k, h⟩ else 1

/-! ### Kernel facts about the data -/

theorem hQi : ∀ q ∈ Q, q.1 < 12 ∧ q.2.1 < 12 := by decide +kernel

theorem hQ2 : ∀ q ∈ Q, ∀ k, k < 32 → 2 * uf q k = e q.1 k + q.2.2 * e q.2.1 k := by decide +kernel

theorem hUabs : ∀ q ∈ Q, ∀ k, k < 32 → |uf q k| = uf q k * uf q k := by decide +kernel

theorem colTab_eq : ∀ j, j < 32 → colTab.getD j [] = Q.map (fun q => uf q j) := by decide +kernel

theorem Vl_valid : ∀ l ∈ Vl, (∀ i : Fin 32, toVec l i = 1 ∨ toVec l i = -1) ∧
    Pm *ᵥ toVec l = 0 := by decide +kernel

/-! ### The search -/

/-- Update the states (partial sum, remaining weight) of the pruning rows after choosing sign `s`
at the current column, whose entries in the pruning rows are `u :: us`. -/
def upd (s : ℤ) : List ℤ → List (ℤ × ℤ) → List (ℤ × ℤ)
  | [], [] => []
  | [], _ :: _ => []
  | _ :: _, [] => []
  | u :: us, st :: sts => (st.1 + s * u, st.2 - u * u) :: upd s us sts

/-- Some pruning row has a partial sum that the remaining weight cannot cancel. -/
def bad : List (ℤ × ℤ) → Bool
  | [] => false
  | st :: sts => decide (st.2 < st.1) || decide (st.1 < -st.2) || bad sts

/-- Initial states: partial sum `0`, remaining weight the full weight of the row. -/
def initSt : List (ℕ × ℕ × ℤ) → List (ℤ × ℤ)
  | [] => []
  | q :: qs => ((0 : ℤ), ∑ k ∈ Finset.range 32, uf q k * uf q k) :: initSt qs

/-- Record the chosen sign at position `j`. -/
def setp (pre : ℕ → ℤ) (j : ℕ) (s : ℤ) : ℕ → ℤ := fun i => if i = j then s else pre i

/-- The assembled vector `pre` is a listed vector. -/
def leaf (pre : ℕ → ℤ) : Bool :=
  Vl.any (fun l => (List.range 32).all (fun i => l.getD i 0 == pre i))

/-- Depth-first search: `true` means that every surviving leaf below is a listed vector. -/
def go : ℕ → ℕ → List (ℤ × ℤ) → (ℕ → ℤ) → Bool
  | 0, _, sts, pre => bad sts || leaf pre
  | n + 1, j, sts, pre =>
    bad sts || (go n (j + 1) (upd 1 (colTab.getD j []) sts) (setp pre j 1) &&
      go n (j + 1) (upd (-1) (colTab.getD j []) sts) (setp pre j (-1)))

/-! ### Soundness of the search, for arbitrary data -/

/-- Invariant relating states to the partial sums and remaining weights. -/
def Inv (x : ℕ → ℤ) (j : ℕ) : List (ℕ × ℕ × ℤ) → List (ℤ × ℤ) → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | q :: qs, st :: sts =>
    st.1 = ∑ k ∈ Finset.range j, uf q k * x k ∧
    st.2 = ∑ k ∈ Finset.Ico j 32, uf q k * uf q k ∧ Inv x j qs sts

theorem init_inv (x : ℕ → ℤ) : ∀ qs : List (ℕ × ℕ × ℤ), Inv x 0 qs (initSt qs) := by
  intro qs
  induction qs with
  | nil => simp [Inv, initSt]
  | cons q qs ih =>
    simp only [initSt, Inv]
    refine ⟨by simp, ?_, ih⟩
    rw [Finset.range_eq_Ico]

theorem upd_inv (x : ℕ → ℤ) (j : ℕ) (hj : j < 32) :
    ∀ (qs : List (ℕ × ℕ × ℤ)) (sts : List (ℤ × ℤ)), Inv x j qs sts →
      Inv x (j + 1) qs (upd (x j) (qs.map (fun q => uf q j)) sts) := by
  intro qs
  induction qs with
  | nil =>
    intro sts h
    cases sts with
    | nil => simp [Inv, upd]
    | cons st sts => simp [Inv] at h
  | cons q qs ih =>
    intro sts h
    cases sts with
    | nil => simp [Inv] at h
    | cons st sts =>
      simp only [Inv] at h
      obtain ⟨h1, h2, h3⟩ := h
      simp only [List.map_cons, upd, Inv]
      refine ⟨?_, ?_, ih sts h3⟩
      · rw [Finset.sum_range_succ, h1]
        ring
      · have a := Finset.sum_range_add_sum_Ico (fun k => uf q k * uf q k) hj.le
        have b := Finset.sum_range_add_sum_Ico (fun k => uf q k * uf q k) (by omega : j + 1 ≤ 32)
        have c := Finset.sum_range_succ (fun k => uf q k * uf q k) j
        rw [h2]
        linarith

theorem bad_false (x : ℕ → ℤ) (hx : ∀ k, x k = 1 ∨ x k = -1) (j : ℕ) (hj : j ≤ 32) :
    ∀ (qs : List (ℕ × ℕ × ℤ)) (sts : List (ℤ × ℤ)),
      (∀ q ∈ qs, ∑ k ∈ Finset.range 32, uf q k * x k = 0) →
      (∀ q ∈ qs, ∀ k, k < 32 → |uf q k| = uf q k * uf q k) →
      Inv x j qs sts → bad sts = false := by
  intro qs
  induction qs with
  | nil =>
    intro sts _ _ h
    cases sts with
    | nil => rfl
    | cons st sts => simp [Inv] at h
  | cons q qs ih =>
    intro sts hz hU h
    cases sts with
    | nil => simp [Inv] at h
    | cons st sts =>
      simp only [Inv] at h
      obtain ⟨h1, h2, h3⟩ := h
      have hb : bad sts = false :=
        ih sts (fun q' hq' => hz q' (List.mem_cons_of_mem _ hq'))
          (fun q' hq' => hU q' (List.mem_cons_of_mem _ hq')) h3
      have hsum := Finset.sum_range_add_sum_Ico (fun k => uf q k * x k) hj
      have hz0 := hz q (by simp)
      have hst : st.1 = -∑ k ∈ Finset.Ico j 32, uf q k * x k := by linarith
      have key : |st.1| ≤ st.2 := by
        rw [hst, abs_neg, h2]
        calc |∑ k ∈ Finset.Ico j 32, uf q k * x k|
            ≤ ∑ k ∈ Finset.Ico j 32, |uf q k * x k| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k ∈ Finset.Ico j 32, uf q k * uf q k := by
            refine Finset.sum_congr rfl (fun k hk => ?_)
            rw [abs_mul, ← hU q (by simp) k (Finset.mem_Ico.mp hk).2]
            rcases hx k with h | h <;> simp [h]
      obtain ⟨k1, k2⟩ := abs_le.mp key
      have e1 : decide (st.2 < st.1) = false := decide_eq_false (not_lt.mpr k2)
      have e2 : decide (st.1 < -st.2) = false := decide_eq_false (not_lt.mpr k1)
      show (decide (st.2 < st.1) || decide (st.1 < -st.2) || bad sts) = false
      first
        | (rw [hb, e1, e2]; done)
        | (rw [hb, e1, e2]; rfl)

theorem go_sound (x : ℕ → ℤ) (hx : ∀ k, x k = 1 ∨ x k = -1)
    (hz : ∀ q ∈ Q, ∑ k ∈ Finset.range 32, uf q k * x k = 0) :
    ∀ (n j : ℕ) (sts : List (ℤ × ℤ)) (pre : ℕ → ℤ), n + j = 32 → Inv x j Q sts →
      (∀ i, i < j → pre i = x i) → go n j sts pre = true →
      ∃ l ∈ Vl, ∀ i, i < 32 → l.getD i 0 = x i := by
  intro n
  induction n with
  | zero =>
    intro j sts pre hnj hinv hpre hgo
    have hj : j = 32 := by omega
    subst hj
    have hb := bad_false x hx 32 le_rfl Q sts hz hUabs hinv
    simp only [go, hb, Bool.false_or] at hgo
    simp only [leaf, List.any_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hgo
    obtain ⟨l, hl, hall⟩ := hgo
    exact ⟨l, hl, fun i hi => (hall i hi).trans (hpre i hi)⟩
  | succ n ih =>
    intro j sts pre hnj hinv hpre hgo
    have hj : j < 32 := by omega
    have hb := bad_false x hx j hj.le Q sts hz hUabs hinv
    simp only [go, hb, Bool.false_or, Bool.and_eq_true] at hgo
    obtain ⟨hA, hB⟩ := hgo
    have hcol := colTab_eq j hj
    rw [hcol] at hA hB
    have hinv' := upd_inv x j hj Q sts hinv
    rcases hx j with h | h
    · rw [h] at hinv'
      refine ih (j + 1) _ (setp pre j 1) (by omega) hinv' ?_ hA
      intro i hi
      by_cases hij : i = j
      · subst hij
        simp [setp, h]
      · have hlt : i < j := by omega
        simp [setp, hij, hpre i hlt]
    · rw [h] at hinv'
      refine ih (j + 1) _ (setp pre j (-1)) (by omega) hinv' ?_ hB
      intro i hi
      by_cases hij : i = j
      · subst hij
        simp [setp, h]
      · have hlt : i < j := by omega
        simp [setp, hij, hpre i hlt]

/-! ### The kernel computation -/

/-- The search succeeds: the one expensive kernel computation of this file. -/
theorem go_check :
    go 31 1 (upd 1 (colTab.getD 0 []) (initSt Q)) (setp (fun _ => 0) 0 1) = true := by
  decide +kernel

/-! ### Completeness of `V(P)` -/

theorem xe_sign (y : Fin 32 → ℤ) (hy : IsSignVec y) (k : ℕ) : xe y k = 1 ∨ xe y k = -1 := by
  unfold xe
  split_ifs with h
  · exact hy _
  · left
    rfl

theorem hPx (y : Fin 32 → ℤ) (hz : Pm *ᵥ y = 0) (i : ℕ) (hi : i < 12) :
    ∑ k ∈ Finset.range 32, e i k * xe y k = 0 := by
  have h := congrFun hz ⟨i, hi⟩
  calc ∑ k ∈ Finset.range 32, e i k * xe y k
      = ∑ k : Fin 32, e i k * xe y k := Finset.sum_range _
    _ = ∑ k : Fin 32, e i k * y k :=
        Finset.sum_congr rfl (fun k _ => by simp [xe, k.isLt])
    _ = 0 := by simpa [Matrix.mulVec, dotProduct, Pm] using h

theorem hQz (y : Fin 32 → ℤ) (hz : Pm *ᵥ y = 0) :
    ∀ q ∈ Q, ∑ k ∈ Finset.range 32, uf q k * xe y k = 0 := by
  intro q hq
  obtain ⟨hi1, hi2⟩ := hQi q hq
  have h1 := hPx y hz q.1 hi1
  have h2 := hPx y hz q.2.1 hi2
  have h : 2 * ∑ k ∈ Finset.range 32, uf q k * xe y k =
      ∑ k ∈ Finset.range 32, e q.1 k * xe y k +
        q.2.2 * ∑ k ∈ Finset.range 32, e q.2.1 k * xe y k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have := hQ2 q hq k (Finset.mem_range.mp hk)
    linear_combination (xe y k) * this
  rw [h1, h2, mul_zero, add_zero] at h
  linarith

theorem core (y : Fin 32 → ℤ) (hy : IsSignVec y) (hz : Pm *ᵥ y = 0) (h0 : y 0 = 1) :
    y ∈ Vset := by
  have hx := xe_sign y hy
  have hx0 : xe y 0 = 1 := by
    unfold xe
    rw [dif_pos (by norm_num)]
    exact h0
  have h1 : Inv (xe y) 1 Q (upd 1 (colTab.getD 0 []) (initSt Q)) := by
    have h := upd_inv (xe y) 0 (by norm_num) Q (initSt Q) (init_inv (xe y) Q)
    rw [hx0] at h
    rw [colTab_eq 0 (by norm_num)]
    exact h
  have hpre : ∀ i, i < 1 → setp (fun _ => 0) 0 1 i = xe y i := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp [setp, hx0]
  obtain ⟨l, hl, hl2⟩ :=
    go_sound (xe y) hx (hQz y hz) 31 1 _ _ (by norm_num) h1 hpre go_check
  show ∃ l ∈ Vl, y = toVec l
  refine ⟨l, hl, ?_⟩
  funext i
  simp only [toVec]
  rw [hl2 i.val i.isLt]
  simp [xe, i.isLt]

/-- Completeness of `V(P)` (the main output of this probe): every `±1` vector `x` of length 32
with `P x = 0` is, up to sign, one of the listed vectors. -/
theorem vP_complete : ∀ x : Fin 32 → ℤ, IsSignVec x → Pm *ᵥ x = 0 → x ∈ Vset ∨ -x ∈ Vset := by
  intro x hx hz
  rcases hx 0 with h | h
  · exact Or.inl (core x hx hz h)
  · right
    refine core (-x) ?_ ?_ ?_
    · intro i
      rcases hx i with h' | h' <;> simp [h']
    · simp [hz]
    · simp [h]

/-- Every listed vector is a `±1` vector in `V(P)`. -/
theorem Vset_valid : ∀ y ∈ Vset, IsSignVec y ∧ Pm *ᵥ y = 0 := by
  rintro y ⟨l, hl, rfl⟩
  exact Vl_valid l hl

end MaxDef.ProbeB
