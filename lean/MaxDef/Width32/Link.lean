import Mathlib
import MaxDef.Basic
import MaxDef.Width32.Common
import MaxDef.Mix.Cols

/-!
# Linking the certificate records to the vector sets `V(P)`

`rowOf L a` is the `±1` row with mask `L[a]`.  If `V` lists, up to sign, all sign vectors
orthogonal to the rows of `P` (completeness `vP_complete`), a statement checked on the listed
vectors extends to all of `V(P)`.
-/

namespace MaxDef.W32

open Matrix MaxDef

/-- The row with mask `L[a]` (default mask `0`). -/
def rowOf (L : List ℕ) (a : ℕ) : Fin 32 → ℤ := ofMaskV (L.getD a 0)

theorem ofMaskV_sign (m : ℕ) : IsSignVec (ofMaskV m) := by
  intro i
  unfold ofMaskV
  split_ifs <;> simp

theorem rowOf_sign (L : List ℕ) (a : ℕ) : IsSignVec (rowOf L a) := ofMaskV_sign _

theorem Fq_neg (nA nB : ℕ) (A B : ℕ → Fin 32 → ℤ) (T : ℕ → ℕ → ℤ) (x : Fin 32 → ℤ) :
    Fq nA nB A B T (-x) = Fq nA nB A B T x := by
  unfold Fq
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [dotProduct_neg, dotProduct_neg]
  ring

theorem pm_of_dots (nR : ℕ) (mp : List ℕ) (x : Fin 32 → ℤ)
    (h : ∀ p < nR, rowOf mp p ⬝ᵥ x = 0) : PmM nR mp *ᵥ x = 0 := by
  funext i
  exact h i.val i.2

/-- Completeness in the form "every vector is `±` a listed one". -/
theorem vcomplete' {nR : ℕ} {mp V : List ℕ}
    (hc : ∀ x : Fin 32 → ℤ, IsSignVec x → PmM nR mp *ᵥ x = 0 → x ∈ Vset V ∨ -x ∈ Vset V)
    (x : Fin 32 → ℤ) (hx : IsSignVec x) (hP : ∀ p < nR, rowOf mp p ⬝ᵥ x = 0) :
    ∃ v ∈ V, x = ofMaskV v ∨ x = -ofMaskV v := by
  rcases hc x hx (pm_of_dots nR mp x hP) with h | h
  · obtain ⟨v, hv, e⟩ := h
    exact ⟨v, hv, Or.inl e⟩
  · obtain ⟨v, hv, e⟩ := h
    refine ⟨v, hv, Or.inr ?_⟩
    rw [← e]
    simp

theorem pos_of_V {nR : ℕ} {mp V : List ℕ} (nA nB : ℕ) (A B : ℕ → Fin 32 → ℤ)
    (T : ℕ → ℕ → ℤ)
    (hc : ∀ x : Fin 32 → ℤ, IsSignVec x → PmM nR mp *ᵥ x = 0 → x ∈ Vset V ∨ -x ∈ Vset V)
    (hv : ∀ v ∈ V, 0 < Fq nA nB A B T (ofMaskV v)) :
    ∀ x, IsSignVec x → (∀ p < nR, rowOf mp p ⬝ᵥ x = 0) → 0 < Fq nA nB A B T x := by
  intro x hx hP
  obtain ⟨v, hvV, e | e⟩ := vcomplete' hc x hx hP
  · rw [e]; exact hv v hvV
  · rw [e, Fq_neg]; exact hv v hvV

end MaxDef.W32
