import Mathlib
import MaxDef.Lattice.Dual

/-!
# Bases of finitely generated `ℤ`-submodules of a `ℚ`-vector space (milestone L5, generic part)
-/

set_option maxHeartbeats 1600000

open Module

namespace MaxDef.Lattice

universe u

variable {M : Type u} [AddCommGroup M] [Module ℚ M]

/-- A finitely generated `ℤ`-submodule is the `ℤ`-span of a `ℚ`-linearly independent family. -/
theorem exists_lin_indep_basis (N : Submodule ℤ M) (hfg : N.FG) :
    ∃ (ι : Type u) (_ : Fintype ι) (b : ι → M),
      LinearIndependent ℚ b ∧ N = Submodule.span ℤ (Set.range b) := by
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
  exact ⟨_, inferInstance, v, hliQ, hspanZ.symm⟩

/-- Every vector of the `ℚ`-span of a lattice has a nonzero integer multiple in the lattice. -/
theorem exists_int_smul_mem (N : Submodule ℤ M) (y : M)
    (hy : y ∈ Submodule.span ℚ (N : Set M)) : ∃ k : ℤ, k ≠ 0 ∧ k • y ∈ N := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by simpa using hx⟩
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hax⟩ := hx
    obtain ⟨b, hb, hby⟩ := hy
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    have e : (a * b) • (x + y) = b • (a • x) + a • (b • y) := by
      rw [smul_add, ← mul_smul, ← mul_smul, mul_comm b a]
    rw [e]
    exact N.add_mem (N.smul_mem _ hax) (N.smul_mem _ hby)
  | smul q x _ hx =>
    obtain ⟨a, ha, hax⟩ := hx
    refine ⟨a * q.den, mul_ne_zero ha (by exact_mod_cast q.den_ne_zero), ?_⟩
    have e : ((a * q.den : ℤ) • (q • x) : M) = q.num • (a • x) := by
      simp only [← Int.cast_smul_eq_zsmul ℚ, smul_smul]
      congr 1
      have h := Rat.mul_den_eq_num q
      push_cast
      linear_combination (a : ℚ) * h
    rw [e]
    exact N.smul_mem _ hax

end MaxDef.Lattice
