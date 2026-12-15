import MaxDef.Width32.Link

/-!
# The Hadamard matrix of order 32 used for the full blocks

The rows are the masks `basis` of the width-32 entry of `code/expanded.json`.
-/

namespace MaxDef.W32

open Matrix MaxDef

/-- Row masks of a Hadamard matrix of order `32` (bit `j` set: entry `-1`). -/
def basis32 : List ℕ := [0, 65535, 2863311530, 2863289685, 3435973836, 3435934515, 1717986918, 1718000025, 4042322160, 4042264335, 1515870810, 1515890085, 1010580540, 1010615235, 2526451350, 2526439785, 4278255360, 4278190335, 1437226410, 1437248085, 869020620, 869059635, 2573637990, 2573624985, 267390960, 267448335, 2774181210, 2774162085, 3275539260, 3275504835, 1771465110, 1771476585]

/-- The rows of the Hadamard matrix of order `32`. -/
def HB32 (a : ℕ) : Fin 32 → ℤ := rowOf basis32 a

theorem HB32_sign : ∀ a < 32, IsSignVec (HB32 a) := fun a _ => rowOf_sign _ _

theorem HB32_orth : ∀ a < 32, ∀ b < 32, a ≠ b → HB32 a ⬝ᵥ HB32 b = 0 := by
  decide +kernel

theorem HB32_col : ∀ r s : Fin 32,
    ∑ a ∈ Finset.range 32, HB32 a r * HB32 a s = if r = s then 32 else 0 := by
  decide +kernel

end MaxDef.W32
