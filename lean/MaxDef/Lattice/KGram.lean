import Mathlib
import MaxDef.Lattice.KLat

/-!
# The Gram matrix of `K` (milestone L5, part 2)

For a `ℤ`-basis `k` of `K` we produce an integer symmetric positive definite matrix `G` of
determinant `1` representing the form on `K`.
-/

open Matrix

namespace MaxDef.Lattice

variable {n r : ℕ}

theorem Bn_self_pos (hpos : 0 < n) (x : Fin n → ℚ) (hx : x ≠ 0) : 0 < Bn n x x := by
  have h0 : 0 ≤ Bn n x x := by
    rw [Bn_apply]
    unfold dotProduct
    exact div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (Nat.cast_nonneg n)
  exact lt_of_le_of_ne h0 (fun h => hx (Bn_self_eq_zero n hpos x h.symm))

/-- `∑ i, v i • k i`. -/
noncomputable def xv {d : ℕ} (k : Fin d → Fin n → ℚ) (v : Fin d → ℚ) : Fin n → ℚ := ∑ i, v i • k i

section Gram
variable {d : ℕ} (k : Fin d → Fin n → ℚ) (G : Matrix (Fin d) (Fin d) ℤ)
  (hG : ∀ i j, Bn n (k i) (k j) = (G i j : ℚ))

include hG in
theorem quad (v : Fin d → ℚ) :
    Bn n (xv k v) (xv k v) = v ⬝ᵥ ((G.map (Int.cast : ℤ → ℚ)) *ᵥ v) := by
  have h1 : ∀ w, Bn n (xv k v) w = ∑ i, v i * Bn n (k i) w := fun w => by
    simp only [xv, Bn_sum_left, Bn_smul_left]
  have h2 : ∀ i, Bn n (k i) (xv k v) = ∑ j, v j * (G i j : ℚ) := fun i => by
    simp only [xv, Bn_sum_right, Bn_smul_right, hG]
  rw [h1]
  simp only [h2]
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem xv_eq_zero (hk : LinearIndependent ℚ k) (v : Fin d → ℚ) (h : xv k v = 0) : v = 0 := by
  funext i
  exact (Fintype.linearIndependent_iff.1 hk v h) i

include hG in
theorem quad_pos (hpos : 0 < n) (hk : LinearIndependent ℚ k) (v : Fin d → ℤ) (hv : v ≠ 0) :
    0 < v ⬝ᵥ (G *ᵥ v) := by
  have hv' : (fun i => (v i : ℚ)) ≠ 0 := fun h =>
    hv (funext fun i => by simpa using congrFun h i)
  have hx : xv k (fun i => (v i : ℚ)) ≠ 0 := fun h => hv' (xv_eq_zero k hk _ h)
  have h1 := Bn_self_pos hpos _ hx
  rw [quad k G hG] at h1
  have h2 : ((v ⬝ᵥ (G *ᵥ v) : ℤ) : ℚ) = (fun i => (v i : ℚ)) ⬝ᵥ
      ((G.map (Int.cast : ℤ → ℚ)) *ᵥ (fun i => (v i : ℚ))) := by
    simp [dotProduct, Matrix.mulVec, Matrix.map_apply]
  rw [← h2] at h1
  exact_mod_cast h1

include hG in
theorem Gq_unit (hpos : 0 < n) (hk : LinearIndependent ℚ k) :
    IsUnit (G.map (Int.cast : ℤ → ℚ)) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  have key : ∀ w, (G.map (Int.cast : ℤ → ℚ)) *ᵥ w = 0 → w = 0 := by
    intro w hw
    apply xv_eq_zero k hk
    apply Bn_self_eq_zero n hpos
    rw [quad k G hG, hw, dotProduct_zero]
  intro w w' h
  have : (G.map (Int.cast : ℤ → ℚ)) *ᵥ (w - w') = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
  exact sub_eq_zero.mp (key _ this)

include hG in
theorem exists_dual_coeffs (hpos : 0 < n) (hk : LinearIndependent ℚ k) :
    ∃ c : Fin d → Fin d → ℚ, ∀ i j, ∑ l, c j l * (G i l : ℚ) = if i = j then 1 else 0 := by
  have hunit := Gq_unit k G hG hpos hk
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hunit
  have hmul := Matrix.mul_nonsing_inv _ hdet
  refine ⟨fun j => (G.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ Pi.single j 1, fun i j => ?_⟩
  have h := congrFun (show (G.map (Int.cast : ℤ → ℚ)) *ᵥ
      ((G.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ (Pi.single j 1 : Fin d → ℚ)) = Pi.single j 1 by
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]) i
  have h2 : ∑ l, ((G.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ (Pi.single j 1 : Fin d → ℚ)) l * (G i l : ℚ)
      = (Pi.single j 1 : Fin d → ℚ) i := by
    rw [← h]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  dsimp only
  rw [h2, Pi.single_apply]

end Gram

section Det
variable {A : Matrix (Fin r) (Fin n) ℤ} (hA : IsOrthSign A) (hpos : 0 < n) (m : ℕ)
  (hm : n = 4 * m) (i₀ : Fin n) (u : Fin n → Fin n → ℚ)
  (hu : ∀ i j, Bn n (u i) (u j) = if i = j then 1 else 0)
  {d : ℕ} (k : Fin d → Fin n → ℚ)
  (hKk : Klat A m i₀ u = Submodule.span ℤ (Set.range k))

include hKk in
theorem k_mem (i : Fin d) : k i ∈ Klat A m i₀ u := by
  rw [hKk]
  exact Submodule.subset_span ⟨i, rfl⟩

include hA hpos hm hu hKk in
theorem xv_mem (j : Fin d) (c : Fin d → ℚ)
    (hdual : ∀ i, Bn n (k i) (xv k c) = if i = j then 1 else 0) : xv k c ∈ Klat A m i₀ u := by
  have hperp : ∀ a, Bn n (xv k c) (rowQ A a) = 0 := by
    intro a
    simp only [xv, Bn_sum_left, Bn_smul_left]
    apply Finset.sum_eq_zero
    intro l _
    rw [(mem_Klat.1 (k_mem m i₀ u k hKk l)).2 a, mul_zero]
  rw [mem_Klat]
  refine ⟨?_, hperp⟩
  rw [← Mlat_dual hA hpos m hm i₀ u hu, mem_dual_iff]
  intro μ hμ
  have hint := Mlat_integral hA hpos m hm i₀ u hu
  have hrowM : ∀ a, rowQ A a ∈ Mlat A m i₀ u := fun a =>
    Llat_le_Mlat m i₀ u (Submodule.subset_span (Or.inl (Or.inr ⟨a, rfl⟩)))
  choose z hz using fun a => hint μ hμ (rowQ A a) (hrowM a)
  have hρM : (∑ a, z a • rowQ A a) ∈ Mlat A m i₀ u :=
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hrowM a)
  have hρb : ∀ b, Bn n (∑ a, z a • rowQ A a) (rowQ A b) = z b := by
    intro b
    simp only [Bn_sum_left, map_zsmul, LinearMap.smul_apply, rowQ_dot hA hpos]
    simp
  have hμ' : μ - ∑ a, z a • rowQ A a ∈ Klat A m i₀ u := by
    rw [mem_Klat]
    refine ⟨Submodule.sub_mem _ hμ hρM, fun b => ?_⟩
    rw [Bn_sub_left, hz b, hρb b, sub_self]
  rw [hKk, Submodule.mem_span_range_iff_exists_fun] at hμ'
  obtain ⟨w, hw⟩ := hμ'
  refine ⟨w j, ?_⟩
  have hcomm : ∀ l, Bn n (xv k c) (k l) = if l = j then 1 else 0 := fun l => by
    rw [Bn_comm]
    exact hdual l
  have e : μ = (μ - ∑ a, z a • rowQ A a) + ∑ a, z a • rowQ A a := by abel
  have h1 : Bn n (xv k c) (∑ l, w l • k l) = w j := by
    rw [Bn_sum_right]
    have hl : ∀ l, Bn n (xv k c) (w l • k l) = if l = j then (w l : ℚ) else 0 := by
      intro l
      rw [map_zsmul, hcomm]
      split_ifs <;> simp
    simp only [hl]
    simp
  have h2 : Bn n (xv k c) (∑ a, z a • rowQ A a) = 0 := by
    simp only [Bn_sum_right, map_zsmul, hperp, smul_zero, Finset.sum_const_zero]
  rw [e, Bn_add_right, ← hw, h1, h2, add_zero]

include hA hpos hm hu hKk in
theorem gram_det_one (hk : LinearIndependent ℚ k) (G : Matrix (Fin d) (Fin d) ℤ)
    (hG : ∀ i j, Bn n (k i) (k j) = (G i j : ℚ)) (hdet : 0 < G.det) : G.det = 1 := by
  obtain ⟨c, hc⟩ := exists_dual_coeffs k G hG hpos hk
  have hdual : ∀ j i, Bn n (k i) (xv k (c j)) = if i = j then 1 else 0 := by
    intro j i
    simp only [xv, Bn_sum_right, Bn_smul_right, hG]
    exact hc i j
  have hmem : ∀ j, xv k (c j) ∈ Klat A m i₀ u := fun j =>
    xv_mem hA hpos m hm i₀ u hu k hKk j (c j) (hdual j)
  have hmem' : ∀ j, ∃ w : Fin d → ℤ, ∑ l, w l • k l = xv k (c j) := by
    intro j
    have := hmem j
    rw [hKk, Submodule.mem_span_range_iff_exists_fun] at this
    exact this
  choose W hW using hmem'
  let Wm : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun l j => W j l
  have hGW : G * Wm = 1 := by
    refine Matrix.ext fun i j => ?_
    have h : (((G * Wm) i j : ℤ) : ℚ) = (((1 : Matrix (Fin d) (Fin d) ℤ) i j : ℤ) : ℚ) := by
      calc (((G * Wm) i j : ℤ) : ℚ) = ∑ l, (G i l : ℚ) * (W j l : ℚ) := by
            simp [Matrix.mul_apply, Wm]
        _ = Bn n (k i) (∑ l, W j l • k l) := by
            simp only [Bn_sum_right, map_zsmul, hG]
            exact Finset.sum_congr rfl fun l _ => by rw [zsmul_eq_mul]; ring
        _ = Bn n (k i) (xv k (c j)) := by rw [hW j]
        _ = (if i = j then 1 else 0) := hdual j i
        _ = (((1 : Matrix (Fin d) (Fin d) ℤ) i j : ℤ) : ℚ) := by
            simp [Matrix.one_apply]
    exact_mod_cast h
  have hdm := congrArg Matrix.det hGW
  rw [Matrix.det_mul, Matrix.det_one] at hdm
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hdm with h | h
  · exact h
  · omega

include hA hpos hm hu in
theorem Klat_integral : IntegralOn n (Klat A m i₀ u) :=
  integralOn_mono inf_le_left (Mlat_integral hA hpos m hm i₀ u hu)

include hA hpos hm hu hKk in
theorem gram_exists (i j : Fin d) : ∃ z : ℤ, Bn n (k i) (k j) = z :=
  Klat_integral hA hpos m hm i₀ u hu _ (k_mem m i₀ u k hKk i) _ (k_mem m i₀ u k hKk j)

end Det

end MaxDef.Lattice
