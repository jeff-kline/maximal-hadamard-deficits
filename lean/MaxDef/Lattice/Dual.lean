import Mathlib

/-!
# General facts about dual lattices (milestone L3)

For a nondegenerate symmetric `ℚ`-bilinear form `B` on a `ℚ`-vector space `M`, the dual of a
`ℤ`-submodule is `B.dualSubmodule`.  We prove, for finitely generated `ℤ`-submodules whose
`ℚ`-span is everything ("full rank"): double dual, and `(N₁ ⊓ N₂)* = N₁* ⊔ N₂*`.
-/

open LinearMap (BilinForm)
open Module

set_option maxHeartbeats 1600000

namespace MaxDef.Lattice

section
variable (M : Type*) [AddCommGroup M] [Module ℚ M]

theorem isTorsionFree_int : Module.IsTorsionFree ℤ M :=
  ⟨fun r hr => by
    have hr0 : r ≠ 0 := (isRegular_iff_ne_zero).mp hr
    intro a b hab
    have hab' : r • a = r • b := hab
    have h2 : (r : ℚ) • a = (r : ℚ) • b := by
      simpa [Int.cast_smul_eq_zsmul] using hab'
    exact smul_right_injective M (Int.cast_ne_zero.mpr hr0) h2⟩
end

universe u
variable {M : Type u} [AddCommGroup M] [Module ℚ M]

/-- A finitely generated `ℤ`-submodule of full rank is the `ℤ`-span of a `ℚ`-basis. -/
theorem exists_basis (N : Submodule ℤ M) (hfg : N.FG)
    (hspan : Submodule.span ℚ (N : Set M) = ⊤) :
    ∃ (ι : Type u) (_ : Fintype ι) (b : Basis ι ℚ M), N = Submodule.span ℤ (Set.range b) := by
  haveI : Module.IsTorsionFree ℤ M := isTorsionFree_int M
  haveI : Module.Finite ℤ N := Module.Finite.iff_fg.mpr hfg
  let bN := Module.Free.chooseBasis ℤ N
  let v : Module.Free.ChooseBasisIndex ℤ N → M := fun i => (bN i : M)
  have hli : LinearIndependent ℤ v :=
    bN.linearIndependent.map' N.subtype (Submodule.ker_subtype N)
  have hliQ : LinearIndependent ℚ v := (LinearIndependent.iff_fractionRing ℤ ℚ).mp hli
  have h1 : Submodule.map N.subtype (Submodule.span ℤ (Set.range bN)) = N := by
    rw [bN.span_eq, Submodule.map_top, Submodule.range_subtype]
  have h2 : Submodule.map N.subtype (Submodule.span ℤ (Set.range bN)) =
      Submodule.span ℤ (Set.range v) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have hspanZ : Submodule.span ℤ (Set.range v) = N := h2.symm.trans h1
  have hspanQ : Submodule.span ℚ (Set.range v) = ⊤ := by
    have := Submodule.span_span_of_tower ℤ ℚ (Set.range v)
    rw [← this, hspanZ]
    exact hspan
  refine ⟨_, inferInstance, Basis.mk hliQ hspanQ.ge, ?_⟩
  rw [Basis.coe_mk]
  exact hspanZ.symm

variable (B : BilinForm ℚ M) (hB : B.Nondegenerate) (hs : B.IsSymm)

include hB hs in
/-- Double dual of a full-rank finitely generated lattice. -/
theorem dual_dual (N : Submodule ℤ M) (hfg : N.FG)
    (hspan : Submodule.span ℚ (N : Set M) = ⊤) :
    B.dualSubmodule (B.dualSubmodule N) = N := by
  obtain ⟨ι, _, b, hb⟩ := exists_basis N hfg hspan
  subst hb
  classical
  exact LinearMap.BilinForm.dualSubmodule_dualSubmodule_of_basis B hB hs b

include hB in
/-- The dual of a full-rank finitely generated lattice is again one. -/
theorem dual_fullrank (N : Submodule ℤ M) (hfg : N.FG)
    (hspan : Submodule.span ℚ (N : Set M) = ⊤) :
    (B.dualSubmodule N).FG ∧ Submodule.span ℚ ((B.dualSubmodule N : Submodule ℤ M) : Set M) = ⊤ := by
  obtain ⟨ι, _, b, hb⟩ := exists_basis N hfg hspan
  subst hb
  classical
  rw [LinearMap.BilinForm.dualSubmodule_span_of_basis B hB b]
  refine ⟨Submodule.fg_span (Set.finite_range _), ?_⟩
  rw [Submodule.span_span_of_tower ℤ ℚ]
  exact (B.dualBasis hB b).span_eq

/-- (c): the dual of a sum is the intersection of the duals. -/
theorem dual_sup (N₁ N₂ : Submodule ℤ M) :
    B.dualSubmodule (N₁ ⊔ N₂) = B.dualSubmodule N₁ ⊓ B.dualSubmodule N₂ := by
  ext x
  simp only [LinearMap.BilinForm.mem_dualSubmodule, Submodule.mem_inf]
  constructor
  · intro h
    exact ⟨fun y hy => h y (Submodule.mem_sup_left hy),
      fun y hy => h y (Submodule.mem_sup_right hy)⟩
  · rintro ⟨h1, h2⟩ y hy
    obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add]
    exact add_mem (h1 y1 hy1) (h2 y2 hy2)

include hB hs in
/-- (d): the dual of an intersection of full-rank finitely generated lattices. -/
theorem dual_inf (N₁ N₂ : Submodule ℤ M) (hfg₁ : N₁.FG) (hfg₂ : N₂.FG)
    (hsp₁ : Submodule.span ℚ (N₁ : Set M) = ⊤) (hsp₂ : Submodule.span ℚ (N₂ : Set M) = ⊤) :
    B.dualSubmodule (N₁ ⊓ N₂) = B.dualSubmodule N₁ ⊔ B.dualSubmodule N₂ := by
  have hD1 := dual_fullrank B hB N₁ hfg₁ hsp₁
  have hD2 := dual_fullrank B hB N₂ hfg₂ hsp₂
  obtain ⟨S, hS⟩ : ∃ S : Submodule ℤ M, S = B.dualSubmodule N₁ ⊔ B.dualSubmodule N₂ := ⟨_, rfl⟩
  have hSfg : S.FG := by
    rw [hS]
    exact hD1.1.sup hD2.1
  have hSsp : Submodule.span ℚ (S : Set M) = ⊤ := by
    apply top_unique
    calc (⊤ : Submodule ℚ M) = Submodule.span ℚ ((B.dualSubmodule N₁ : Submodule ℤ M) : Set M) :=
          hD1.2.symm
      _ ≤ Submodule.span ℚ (S : Set M) := by
          apply Submodule.span_mono
          rw [hS]
          exact SetLike.coe_subset_coe.mpr le_sup_left
  have h1 : B.dualSubmodule S = N₁ ⊓ N₂ := by
    rw [hS, dual_sup, dual_dual B hB hs N₁ hfg₁ hsp₁, dual_dual B hB hs N₂ hfg₂ hsp₂]
  rw [← hS, ← h1]
  exact dual_dual B hB hs S hSfg hSsp

end MaxDef.Lattice
