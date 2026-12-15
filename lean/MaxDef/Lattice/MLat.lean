import Mathlib
import MaxDef.Lattice.LLat
import MaxDef.Lattice.UFacts
import MaxDef.Lattice.Unit

/-!
# The unimodular lattice `M = L + (U ∩ L*)` (milestone L4, part 2)
-/

open Matrix

namespace MaxDef.Lattice

variable {n r : ℕ}

theorem charOn_mono {c : Fin n → ℚ} {N₁ N₂ : Submodule ℤ (Fin n → ℚ)} (h : N₁ ≤ N₂)
    (h2 : CharOn n N₂ c) : CharOn n N₁ c :=
  fun x hx => h2 x (h hx)

/-- The lattice `M = L + (U ∩ L*)`. -/
noncomputable def Mlat (A : Matrix (Fin r) (Fin n) ℤ) (m : ℕ) (i₀ : Fin n) (u : Fin n → Fin n → ℚ) :
    Submodule ℤ (Fin n → ℚ) :=
  Llat A m i₀ ⊔ (Ulat n u ⊓ (Bn n).dualSubmodule (Llat A m i₀))

section
variable {A : Matrix (Fin r) (Fin n) ℤ} (hA : IsOrthSign A) (hpos : 0 < n) (m : ℕ)
  (hm : n = 4 * m) (i₀ : Fin n) (u : Fin n → Fin n → ℚ)
  (hu : ∀ i j, Bn n (u i) (u j) = if i = j then 1 else 0) (hc : ∑ i, u i = cvec n i₀)

include hA hpos hm in
theorem Llat_le_dual : Llat A m i₀ ≤ (Bn n).dualSubmodule (Llat A m i₀) :=
  le_dual_of_integral (Llat_integral hA hpos m hm i₀)

include hA hpos hm hu in
theorem Mlat_integral : IntegralOn n (Mlat A m i₀ u) := by
  refine integralOn_sup (Llat_integral hA hpos m hm i₀)
    (integralOn_mono inf_le_left (Ulat_integral n u hu)) ?_
  intro x hx y hy
  have hy' := (mem_dual_iff _ y).1 (Submodule.mem_inf.1 hy).2 x hx
  exact int_symm hy'

include hA hpos hm hu hc in
theorem Mlat_char : CharOn n (Mlat A m i₀ u) (cvec n i₀) := by
  refine charOn_sup (Llat_char hA hpos m hm i₀)
    (charOn_mono inf_le_left (Ulat_char n u hu _ hc)) ?_
  intro x hx y hy
  have hy' := (mem_dual_iff _ y).1 (Submodule.mem_inf.1 hy).2 x hx
  exact int_symm hy'

include hA hpos hm hu in
theorem Mlat_dual : (Bn n).dualSubmodule (Mlat A m i₀ u) = Mlat A m i₀ u := by
  have hB := Bn_nondeg n hpos
  have hs := Bn_symm n
  have hLfg := Llat_fg (A := A) m i₀
  have hLsp := Llat_span_top (A := A) hpos m hm i₀
  have hLs := dual_fullrank (Bn n) hB (Llat A m i₀) hLfg hLsp
  have hUfg := Ulat_fg n u
  have hUsp := Ulat_span_top n u (u_span n u hu)
  unfold Mlat
  rw [dual_sup, dual_inf (Bn n) hB hs _ _ hUfg hLs.1 hUsp hLs.2, Ulat_dual n u hu,
    dual_dual (Bn n) hB hs _ hLfg hLsp, inf_comm ((Bn n).dualSubmodule (Llat A m i₀)), sup_comm (Ulat n u),
    sup_inf_assoc_of_le (Ulat n u) (Llat_le_dual hA hpos m hm i₀)]

theorem Mlat_fg : (Mlat A m i₀ u).FG :=
  (Llat_fg m i₀).sup (Submodule.FG.of_le (Ulat_fg n u) inf_le_left)

include hpos hm in
theorem Mlat_span_top : Submodule.span ℚ ((Mlat A m i₀ u : Submodule ℤ (Fin n → ℚ)) :
    Set (Fin n → ℚ)) = ⊤ := by
  apply top_unique
  rw [← Llat_span_top (A := A) hpos m hm i₀]
  exact Submodule.span_mono (SetLike.coe_subset_coe.mpr le_sup_left)

theorem Llat_le_Mlat : Llat A m i₀ ≤ Mlat A m i₀ u := le_sup_left

include hA hpos hm hu hc in
/-- Lemma unit for `M`. -/
theorem Mlat_unit (x : Fin n → ℚ) (hx : x ∈ Mlat A m i₀ u) (hq : Bn n x x = 1) :
    ∃ y : Fin n → ℤ, IsSignVec y ∧ ∀ j, x j = (y j : ℚ) := by
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hmq : (n : ℚ) = 4 * m := by exact_mod_cast hm
  obtain ⟨k, hk⟩ := Mlat_char hA hpos m hm i₀ u hu hc x hx
  rw [Bn_cvec_left n hpos, hq] at hk
  refine unit_int x i₀ ⟨k, by linarith⟩ ?_ ?_
  · intro j
    have hpj : pvec m i₀ j ∈ Mlat A m i₀ u :=
      Submodule.mem_sup_left (Submodule.subset_span (Or.inr ⟨j, rfl⟩))
    obtain ⟨z, hz⟩ := Mlat_integral hA hpos m hm i₀ u hu _ hpj x hx
    refine ⟨z, ?_⟩
    have h2 : Bn n (pvec m i₀ j) x = (x j - x i₀) / 2 := by
      simp only [pvec, Bn_smul_left, Bn_sub_left, Bn_Ev_vec, hmq]
      have hm0 : (m : ℚ) ≠ 0 := by
        have : m ≠ 0 := by omega
        exact_mod_cast this
      field_simp
      ring
    rw [h2] at hz
    linarith
  · rw [Bn_apply, div_eq_one_iff_eq hn] at hq
    simp only [sq]
    exact hq

end

end MaxDef.Lattice
