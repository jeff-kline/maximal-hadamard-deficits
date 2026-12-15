import Mathlib
import MaxDef.Lattice.Gen
import MaxDef.Lattice.Ambient3

/-!
# The lattice `U` spanned by an orthonormal basis summing to `c` (milestone L2, second half)
-/

open Matrix

namespace MaxDef.Lattice

section U
variable (n : ℕ) (u : Fin n → Fin n → ℚ)
  (hu : ∀ i j, Bn n (u i) (u j) = if i = j then 1 else 0)

include hu in
theorem u_linInd : LinearIndependent ℚ u := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h : Bn n (∑ j, g j • u j) (u i) = Bn n 0 (u i) := by rw [hg]
  simp only [Bn_sum_left, Bn_smul_left, hu] at h
  simpa using h

include hu in
theorem u_span : Submodule.span ℚ (Set.range u) = ⊤ :=
  (u_linInd n u hu).span_eq_top_of_card_eq_finrank' (by simp)

include hu in
theorem u_expand (y : Fin n → ℚ) : y = ∑ i, Bn n y (u i) • u i := by
  have hy : y ∈ Submodule.span ℚ (Set.range u) := by
    rw [u_span n u hu]
    trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hy
  obtain ⟨g, hg⟩ := hy
  have key : ∀ j, Bn n y (u j) = g j := by
    intro j
    rw [← hg, Bn_sum_left]
    simp [Bn_smul_left, hu]
  simp_rw [key]
  exact hg.symm

/-- The integer span of `u`. -/
def Ulat : Submodule ℤ (Fin n → ℚ) := Submodule.span ℤ (Set.range u)

include hu in
theorem Ulat_integral : IntegralOn n (Ulat n u) := by
  apply integralOn_span
  rintro x ⟨i, rfl⟩ y ⟨j, rfl⟩
  rw [hu]
  split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

theorem Ulat_fg : (Ulat n u).FG := Submodule.fg_span (Set.finite_range u)

theorem Ulat_span_top (hspan : Submodule.span ℚ (Set.range u) = ⊤) :
    Submodule.span ℚ ((Ulat n u : Submodule ℤ (Fin n → ℚ)) : Set (Fin n → ℚ)) = ⊤ := by
  apply top_unique
  rw [← hspan]
  apply Submodule.span_mono
  exact fun x hx => Submodule.subset_span hx

include hu in
theorem Ulat_dual : (Bn n).dualSubmodule (Ulat n u) = Ulat n u := by
  apply le_antisymm
  · intro y hy
    rw [mem_dual_iff] at hy
    have e := u_expand n u hu y
    rw [e]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨z, hz⟩ := hy (u i) (Submodule.subset_span ⟨i, rfl⟩)
    have hz' : Bn n y (u i) = z := by
      rw [Bn_comm n y (u i)]
      exact hz
    rw [hz', Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · exact le_dual_of_integral (Ulat_integral n u hu)

include hu in
theorem Ulat_char (c : Fin n → ℚ) (hc : ∑ i, u i = c) : CharOn n (Ulat n u) c := by
  refine charOn_span c (Set.range u) (Ulat_integral n u hu) ?_
  rintro x ⟨i, rfl⟩
  refine ⟨0, ?_⟩
  rw [← hc, Bn_sum_left]
  simp [hu]

theorem Ulat_mem_c (c : Fin n → ℚ) (hc : ∑ i, u i = c) : c ∈ Ulat n u := by
  rw [← hc]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, rfl⟩

end U

end MaxDef.Lattice
