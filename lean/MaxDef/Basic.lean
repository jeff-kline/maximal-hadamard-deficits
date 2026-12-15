import Mathlib

/-!
# Definitions for the maximal-deficits formalization (round 1)

`IsSignVec`, `IsSignMat`, `IsMaximal` and `dot_self_sign` are copied from
`PartialHad/Basic.lean` of the sibling formalization (partial-hadamard-two-thirds, release
v1.0.0, same author, GPL-3.0-only), with the namespace changed.  The remaining definitions are new.
-/

namespace MaxDef

open Matrix

/-- Every entry of `x` is `1` or `-1`. -/
def IsSignVec {ι : Type*} (x : ι → ℤ) : Prop := ∀ i, x i = 1 ∨ x i = -1

/-- Every entry of `A` is `1` or `-1`. -/
def IsSignMat {m n : Type*} (A : Matrix m n ℤ) : Prop := ∀ i j, A i j = 1 ∨ A i j = -1

/-- `A` is maximal: no sign vector is orthogonal to every row of `A`. -/
def IsMaximal {m n : Type*} [Fintype n] (A : Matrix m n ℤ) : Prop :=
  ∀ x : n → ℤ, IsSignVec x → A *ᵥ x ≠ 0

/-- A sign vector has squared norm equal to its length. -/
lemma dot_self_sign {ι : Type*} [Fintype ι] {v : ι → ℤ} (hv : IsSignVec v) :
    v ⬝ᵥ v = (Fintype.card ι : ℤ) := by
  have h : ∀ i, v i * v i = 1 := by
    intro i
    rcases hv i with h | h <;> rw [h] <;> norm_num
  simp only [dotProduct, h]
  simp

/-- The deficits `d` excluded by Theorem 2: `1, …, 7, 9, 10, 11, 13`. -/
def forbiddenSet : Finset ℕ := {1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13}

/-- `A` is an `r × n` array of `±1` entries with mutually orthogonal rows. -/
def IsOrthSign {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℤ) : Prop :=
  IsSignMat A ∧ A * Aᵀ = (n : ℤ) • (1 : Matrix (Fin r) (Fin r) ℤ)

/-- A maximal partial Hadamard matrix: length `n` a positive multiple of `4`, orthogonal `±1`
rows, and no `±1` row orthogonal to all of them. -/
def IsMaxPH {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℤ) : Prop :=
  0 < n ∧ 4 ∣ n ∧ IsOrthSign A ∧ IsMaximal A

/-- The deficit `d` occurs at length `n`: some maximal partial Hadamard matrix of length `n` has
`n - d` rows. -/
def DeficitOccurs (n d : ℕ) : Prop :=
  d ≤ n ∧ ∃ A : Matrix (Fin (n - d)) (Fin n) ℤ, IsMaxPH A

/-- `h` is the order of a Hadamard matrix (including `h = 1` and `h = 2`). -/
def IsHadamardOrder (h : ℕ) : Prop :=
  0 < h ∧ ∃ H : Matrix (Fin h) (Fin h) ℤ, IsOrthSign H

/-- External hypothesis (Kneser's classification, used only through this consequence), in
Gram-matrix form: every positive definite unimodular integral lattice of rank `r` has a vector of
norm one.  It is true for `r ≤ 7` and `r ∈ {9, 10, 11, 13}` by Kneser's classification (Conway and
Sloane, SPLAG, Chapter 16); it is false for `r = 8` (`E₈`) and `r = 12` (`D₁₂⁺`).  It is taken as a
hypothesis in the principal theorems and is not proved here. -/
def KneserNormOne (r : ℕ) : Prop :=
  ∀ G : Matrix (Fin r) (Fin r) ℤ, G.IsSymm → G.det = 1 →
    (∀ v : Fin r → ℤ, v ≠ 0 → 0 < v ⬝ᵥ (G *ᵥ v)) →
    ∃ v : Fin r → ℤ, v ⬝ᵥ (G *ᵥ v) = 1

/-- Non-vacuity: the hypothesis holds in rank `1`. -/
theorem kneserNormOne_one : KneserNormOne 1 := by
  intro G _ hdet _
  have h : G 0 0 = 1 := by
    rw [Matrix.det_unique] at hdet
    exact hdet
  refine ⟨fun _ => 1, ?_⟩
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, h]

/-- Non-vacuity: `1` is a Hadamard order. -/
theorem isHadamardOrder_one : IsHadamardOrder 1 := by
  refine ⟨Nat.one_pos, Matrix.of fun _ _ => 1, fun _ _ => Or.inl rfl, ?_⟩
  refine Matrix.ext ?_
  decide +kernel

end MaxDef
