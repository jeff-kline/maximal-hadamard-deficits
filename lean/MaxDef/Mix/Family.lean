import Mathlib
import MaxDef.Basic

/-!
# From an indexed family of rows to `DeficitOccurs`

`IsMaxPH` is stated for matrices with rows indexed by `Fin (n - d)`.  Here rows are an arbitrary
finite family; the family is reindexed by an equivalence.
-/

namespace MaxDef

open Matrix

theorem occurs_of_family {ι κ : Type} [Fintype ι] [Fintype κ] (n d : ℕ)
    (hκ : Fintype.card κ = n) (hι : Fintype.card ι + d = n) (hn : 0 < n) (h4 : 4 ∣ n)
    (R : ι → κ → ℤ) (hs : ∀ i k, R i k = 1 ∨ R i k = -1)
    (ho : ∀ i j, i ≠ j → ∑ k, R i k * R j k = 0)
    (hm : ∀ x : κ → ℤ, IsSignVec x → ∃ i, ∑ k, R i k * x k ≠ 0) : DeficitOccurs n d := by
  have hr : n - d = Fintype.card ι := by omega
  refine ⟨by omega, ?_⟩
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eκ : κ ≃ Fin n := Fintype.equivFinOfCardEq hκ
  let ρ : Fin (n - d) ≃ ι := (finCongr hr).trans eι.symm
  refine ⟨Matrix.of fun a b => R (ρ a) (eκ.symm b), hn, h4, ⟨?_, ?_⟩, ?_⟩
  · intro a b
    exact hs _ _
  · ext a a'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    have hsw : ∑ b : Fin n, R (ρ a) (eκ.symm b) * R (ρ a') (eκ.symm b)
        = ∑ k : κ, R (ρ a) k * R (ρ a') k :=
      Equiv.sum_comp eκ.symm (fun k : κ => R (ρ a) k * R (ρ a') k)
    rw [hsw]
    by_cases haa : a = a'
    · have hρ : ρ a = ρ a' := by rw [haa]
      have : ∀ k : κ, R (ρ a) k * R (ρ a') k = 1 := by
        intro k
        rw [← hρ]
        rcases hs (ρ a) k with h | h <;> rw [h] <;> norm_num
      rw [Finset.sum_congr rfl fun k _ => this k, if_pos haa, mul_one, Finset.sum_const,
        Finset.card_univ, hκ]
      simp
    · have hne : ρ a ≠ ρ a' := fun e => haa (ρ.injective e)
      rw [ho _ _ hne]
      simp [haa]
  · intro x hx hAx
    obtain ⟨i, hi⟩ := hm (fun k => x (eκ k)) (fun k => hx _)
    obtain ⟨a, ha⟩ := ρ.surjective i
    apply hi
    have e := congrFun hAx a
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at e
    rw [← ha]
    refine ((Equiv.sum_comp eκ.symm (fun k : κ => R (ρ a) k * x (eκ k))).symm.trans ?_).trans e
    exact Finset.sum_congr rfl fun b _ => by simp

end MaxDef
