import Mathlib
import MaxDef.Lattice.Basis
import MaxDef.Lattice.MLat

/-!
# The lattice `K` (milestone L5, part 1): rank and a `ℤ`-basis
-/

open Matrix

namespace MaxDef.Lattice

variable {n r : ℕ}

/-- `x ↦ (B(x, a_i))_i`. -/
noncomputable def rowMap (A : Matrix (Fin r) (Fin n) ℤ) : (Fin n → ℚ) →ₗ[ℚ] (Fin r → ℚ) :=
  LinearMap.pi fun i => (Bn n).flip (rowQ A i)

theorem rowMap_apply (A : Matrix (Fin r) (Fin n) ℤ) (x : Fin n → ℚ) (i : Fin r) :
    rowMap A x i = Bn n x (rowQ A i) := rfl

/-- `K = {x ∈ M : B(x, a_i) = 0 for all rows}`. -/
noncomputable def Klat (A : Matrix (Fin r) (Fin n) ℤ) (m : ℕ) (i₀ : Fin n) (u : Fin n → Fin n → ℚ) :
    Submodule ℤ (Fin n → ℚ) :=
  Mlat A m i₀ u ⊓ (LinearMap.ker (rowMap A)).restrictScalars ℤ

theorem mem_Klat {A : Matrix (Fin r) (Fin n) ℤ} {m : ℕ} {i₀ : Fin n} {u : Fin n → Fin n → ℚ}
    {x : Fin n → ℚ} :
    x ∈ Klat A m i₀ u ↔ x ∈ Mlat A m i₀ u ∧ ∀ i, Bn n x (rowQ A i) = 0 := by
  unfold Klat
  rw [Submodule.mem_inf, Submodule.restrictScalars_mem, LinearMap.mem_ker]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h i
    exact congrFun h i
  · intro h
    funext i
    exact h i

section
variable {A : Matrix (Fin r) (Fin n) ℤ} (hA : IsOrthSign A) (hpos : 0 < n) (m : ℕ)
  (hm : n = 4 * m) (i₀ : Fin n) (u : Fin n → Fin n → ℚ)
  (hu : ∀ i j, Bn n (u i) (u j) = if i = j then 1 else 0) (hc : ∑ i, u i = cvec n i₀)

include hA hpos in
theorem rowMap_surj : Function.Surjective (rowMap A) := by
  intro w
  refine ⟨∑ j, w j • rowQ A j, ?_⟩
  funext i
  rw [rowMap_apply, Bn_sum_left]
  simp [Bn_smul_left, rowQ_dot hA hpos]

include hA hpos in
theorem finrank_ker_rowMap : Module.finrank ℚ (LinearMap.ker (rowMap A)) = n - r := by
  have h := LinearMap.finrank_range_add_finrank_ker (rowMap A)
  rw [LinearMap.range_eq_top.mpr (rowMap_surj hA hpos), finrank_top] at h
  simp at h
  omega

include hpos hm in
theorem span_Klat : Submodule.span ℚ ((Klat A m i₀ u : Submodule ℤ (Fin n → ℚ)) :
    Set (Fin n → ℚ)) = LinearMap.ker (rowMap A) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    exact (Submodule.mem_inf.1 hx).2
  · intro y hy
    have hyM : y ∈ Submodule.span ℚ ((Mlat A m i₀ u : Submodule ℤ (Fin n → ℚ)) :
        Set (Fin n → ℚ)) := by
      rw [Mlat_span_top hpos m hm i₀ u]
      trivial
    obtain ⟨k, hk0, hky⟩ := exists_int_smul_mem _ y hyM
    have hker : k • y ∈ Klat A m i₀ u := by
      rw [mem_Klat]
      refine ⟨hky, fun i => ?_⟩
      have h0 : Bn n y (rowQ A i) = 0 := congrFun (LinearMap.mem_ker.1 hy) i
      have h1 : Bn n (k • y) (rowQ A i) = k • Bn n y (rowQ A i) := by
        rw [map_zsmul, LinearMap.smul_apply]
      rw [h1, h0, smul_zero]
    have e : ((k : ℚ)⁻¹) • (k • y) = y := by
      rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hk0),
        one_smul]
    have := Submodule.smul_mem (Submodule.span ℚ ((Klat A m i₀ u : Submodule ℤ (Fin n → ℚ)) :
      Set (Fin n → ℚ))) ((k : ℚ)⁻¹) (Submodule.subset_span hker)
    rwa [e] at this

theorem Klat_fg : (Klat A m i₀ u).FG :=
  Submodule.FG.of_le (Mlat_fg m i₀ u) inf_le_left

include hA hpos hm in
theorem Klat_basis {d : ℕ} (hd : n - r = d) : ∃ k : Fin d → Fin n → ℚ,
    LinearIndependent ℚ k ∧ Klat A m i₀ u = Submodule.span ℤ (Set.range k) := by
  obtain ⟨ι, hι, b, hli, hN⟩ := exists_lin_indep_basis (Klat A m i₀ u) (Klat_fg m i₀ u)
  have hspan : Submodule.span ℚ (Set.range b) = LinearMap.ker (rowMap A) := by
    rw [← span_Klat hpos m hm i₀ u, hN, Submodule.span_span_of_tower]
  have hcard : Fintype.card ι = d := by
    rw [← finrank_span_eq_card hli, hspan, finrank_ker_rowMap hA hpos, hd]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨b ∘ e.symm, hli.comp _ e.symm.injective, ?_⟩
  rw [hN, e.symm.surjective.range_comp]

end

end MaxDef.Lattice
