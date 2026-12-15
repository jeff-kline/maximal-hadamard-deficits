import Mathlib
import MaxDef.Basic

/-!
# Hadamard matrices: entries, column orthogonality, order mod 4, products

Paper Section 3 uses a Hadamard matrix `H` of order `h` through `H Hᵀ = h I` and `Hᵀ H = h I`; the
paper's proof of Theorem 3 uses that a Hadamard order is `1`, `2` or a multiple of `4`.
-/

namespace MaxDef

open Matrix

theorem orth_entries {h : ℕ} {H : Matrix (Fin h) (Fin h) ℤ}
    (hH : H * Hᵀ = (h : ℤ) • (1 : Matrix (Fin h) (Fin h) ℤ)) (i j : Fin h) :
    ∑ k, H i k * H j k = if i = j then (h : ℤ) else 0 := by
  have e := congrFun (congrFun hH i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at e
  rw [e]
  split_ifs <;> simp

theorem col_mat {h : ℕ} (hpos : 0 < h) {H : Matrix (Fin h) (Fin h) ℤ}
    (hH : H * Hᵀ = (h : ℤ) • (1 : Matrix (Fin h) (Fin h) ℤ)) :
    Hᵀ * H = (h : ℤ) • (1 : Matrix (Fin h) (Fin h) ℤ) := by
  have hdet : H.det ≠ 0 := by
    intro h0
    have e := congrArg Matrix.det hH
    rw [Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, Matrix.det_smul, Matrix.det_one,
      mul_one] at e
    have hne : (h : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
    exact pow_ne_zero _ hne e.symm
  have key : H * (Hᵀ * H - (h : ℤ) • (1 : Matrix (Fin h) (Fin h) ℤ)) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hH, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one, sub_self]
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin h) (Fin h) ℤ, N = Hᵀ * H - (h : ℤ) • 1 := ⟨_, rfl⟩
  rw [← hN] at key
  ext i j
  have h0 : H *ᵥ (fun i => N i j) = 0 := by
    funext a
    have e := congrFun (congrFun key a) j
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using e
  have e2 := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet h0) i
  have e3 : N i j = 0 := e2
  rw [hN, Matrix.sub_apply] at e3
  exact sub_eq_zero.mp e3

theorem col_entries {h : ℕ} (hpos : 0 < h) {H : Matrix (Fin h) (Fin h) ℤ}
    (hH : H * Hᵀ = (h : ℤ) • (1 : Matrix (Fin h) (Fin h) ℤ)) (k l : Fin h) :
    ∑ i, H i k * H i l = if k = l then (h : ℤ) else 0 := by
  have e := congrFun (congrFun (col_mat hpos hH) k) l
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at e
  rw [e]
  split_ifs <;> simp

/-- The three-row argument: a Hadamard matrix of order `h ≥ 3` has `4 ∣ h`. -/
theorem hadamard_mod4 {h : ℕ} (h3 : 3 ≤ h) {H : Matrix (Fin h) (Fin h) ℤ} (hs : IsSignMat H)
    (hH : H * Hᵀ = (h : ℤ) • (1 : Matrix (Fin h) (Fin h) ℤ)) : 4 ∣ h := by
  let i0 : Fin h := ⟨0, by omega⟩
  let i1 : Fin h := ⟨1, by omega⟩
  let i2 : Fin h := ⟨2, by omega⟩
  have n10 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  have n20 : i2 ≠ i0 := by simp [i0, i2, Fin.ext_iff]
  have n12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have e01 := orth_entries hH i1 i0
  have e02 := orth_entries hH i2 i0
  have e12 := orth_entries hH i1 i2
  rw [if_neg n10] at e01
  rw [if_neg n20] at e02
  rw [if_neg n12] at e12
  have hk : ∀ k, (1 + H i1 k * H i0 k) * (1 + H i2 k * H i0 k)
      = 1 + H i1 k * H i0 k + H i2 k * H i0 k + H i1 k * H i2 k := by
    intro k
    rcases hs i0 k with h0 | h0 <;> rw [h0] <;> ring
  have hsum : ∑ k, (1 + H i1 k * H i0 k) * (1 + H i2 k * H i0 k) = (h : ℤ) := by
    rw [Finset.sum_congr rfl fun k _ => hk k]
    simp only [Finset.sum_add_distrib, e01, e02, e12]
    simp
  have key : ∀ k, ∃ t : ℤ, (1 + H i1 k * H i0 k) * (1 + H i2 k * H i0 k) = 4 * t := by
    intro k
    rcases hs i1 k with h1 | h1 <;> rcases hs i2 k with h2 | h2 <;> rcases hs i0 k with h0 | h0 <;>
      first
      | (refine ⟨1, ?_⟩; rw [h0, h1, h2]; norm_num; done)
      | (refine ⟨0, ?_⟩; rw [h0, h1, h2]; norm_num; done)
  choose t ht using key
  have : (h : ℤ) = 4 * ∑ k, t k := by
    rw [← hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => ht k
  have h4 : (4 : ℤ) ∣ (h : ℤ) := ⟨_, this⟩
  exact_mod_cast h4

/-- Products of Hadamard orders are Hadamard orders (Kronecker product). -/
theorem isHadamardOrder_mul {a b : ℕ} (ha : IsHadamardOrder a) (hb : IsHadamardOrder b) :
    IsHadamardOrder (a * b) := by
  obtain ⟨hapos, Ha, hAs, hAo⟩ := ha
  obtain ⟨hbpos, Hb, hBs, hBo⟩ := hb
  let e : Fin a × Fin b ≃ Fin (a * b) := finProdFinEquiv
  let M : Matrix (Fin (a * b)) (Fin (a * b)) ℤ :=
    Matrix.of fun i j => Ha (e.symm i).1 (e.symm j).1 * Hb (e.symm i).2 (e.symm j).2
  refine ⟨Nat.mul_pos hapos hbpos, M, ?_, ?_⟩
  · intro i j
    simp only [M, Matrix.of_apply]
    rcases hAs (e.symm i).1 (e.symm j).1 with h1 | h1 <;>
      rcases hBs (e.symm i).2 (e.symm j).2 with h2 | h2 <;> rw [h1, h2] <;> norm_num
  · ext i i'
    have ea := orth_entries hAo (e.symm i).1 (e.symm i').1
    have eb := orth_entries hBo (e.symm i).2 (e.symm i').2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, M, Matrix.of_apply]
    have hsw : ∑ j : Fin (a * b), Ha (e.symm i).1 (e.symm j).1 * Hb (e.symm i).2 (e.symm j).2 *
        (Ha (e.symm i').1 (e.symm j).1 * Hb (e.symm i').2 (e.symm j).2)
        = ∑ p : Fin a × Fin b, Ha (e.symm i).1 p.1 * Hb (e.symm i).2 p.2 *
        (Ha (e.symm i').1 p.1 * Hb (e.symm i').2 p.2) :=
      Equiv.sum_comp e.symm (fun p : Fin a × Fin b => Ha (e.symm i).1 p.1 * Hb (e.symm i).2 p.2 *
        (Ha (e.symm i').1 p.1 * Hb (e.symm i').2 p.2))
    rw [hsw, Fintype.sum_prod_type]
    have hsplit : ∑ x : Fin a, ∑ y : Fin b, Ha (e.symm i).1 x * Hb (e.symm i).2 y *
        (Ha (e.symm i').1 x * Hb (e.symm i').2 y)
        = (∑ x, Ha (e.symm i).1 x * Ha (e.symm i').1 x) *
          (∑ y, Hb (e.symm i).2 y * Hb (e.symm i').2 y) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [hsplit, ea, eb]
    by_cases hii : i = i'
    · subst hii; simp
    · have hne : ¬ ((e.symm i).1 = (e.symm i').1 ∧ (e.symm i).2 = (e.symm i').2) := by
        rintro ⟨h1, h2⟩
        exact hii (e.symm.injective (Prod.ext h1 h2))
      by_cases h1 : (e.symm i).1 = (e.symm i').1
      · have h2 : ¬ (e.symm i).2 = (e.symm i').2 := fun h2 => hne ⟨h1, h2⟩
        simp [hii, h1, h2]
      · simp [hii, h1]

/-- The `2 × 2` Hadamard matrix. -/
theorem isHadamardOrder_two : IsHadamardOrder 2 := by
  refine ⟨by norm_num, !![1, 1; 1, -1], ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp
  · refine Matrix.ext ?_
    decide +kernel

theorem isHadamardOrder_two_pow (m : ℕ) : IsHadamardOrder (2 ^ m) := by
  induction m with
  | zero => simpa using isHadamardOrder_one
  | succ m ih =>
    rw [pow_succ]
    exact isHadamardOrder_mul ih isHadamardOrder_two

/-- Paper: a Hadamard order is `1`, `2`, or a multiple of `4`. -/
theorem hadamard_order_cases {h : ℕ} (hh : IsHadamardOrder h) : h = 1 ∨ h = 2 ∨ 4 ∣ h := by
  obtain ⟨hpos, H, hs, ho⟩ := hh
  by_cases h3 : 3 ≤ h
  · exact Or.inr (Or.inr (hadamard_mod4 h3 hs ho))
  · omega

end MaxDef
