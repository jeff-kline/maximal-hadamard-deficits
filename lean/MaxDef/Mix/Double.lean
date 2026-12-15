import Mathlib
import MaxDef.Basic
import MaxDef.Mix.Had
import MaxDef.Mix.Family
import MaxDef.Mix.Cols
import MaxDef.Mix.Lift

/-!
# Double records (paper Lemma lift applied to a width-64 array `D`)

`D` consists of `(p, p)` and `(p, -p)` for the rows `p` of `P`, and further pairs `(Cx j, Cy j)`.
-/

namespace MaxDef

open Matrix

/-- The data of a double record at width `32`. -/
structure DoubleData where
  nP : ℕ
  nC : ℕ
  P : ℕ → Fin 32 → ℤ
  Cx : ℕ → Fin 32 → ℤ
  Cy : ℕ → Fin 32 → ℤ
  d : ℕ
  hd : 2 * nP + nC + d = 64
  sP : ∀ p < nP, IsSignVec (P p)
  sCx : ∀ j < nC, IsSignVec (Cx j)
  sCy : ∀ j < nC, IsSignVec (Cy j)
  orthP : ∀ p < nP, ∀ q < nP, p ≠ q → P p ⬝ᵥ P q = 0
  CP : ∀ j < nC, ∀ p < nP, Cx j ⬝ᵥ P p = 0 ∧ Cy j ⬝ᵥ P p = 0
  orthC : ∀ i < nC, ∀ j < nC, i ≠ j → Cx i ⬝ᵥ Cx j + Cy i ⬝ᵥ Cy j = 0
  maxC : ∀ u v, IsSignVec u → IsSignVec v → (∀ p < nP, P p ⬝ᵥ u = 0) →
    (∀ p < nP, P p ⬝ᵥ v = 0) → ∃ j < nC, Cx j ⬝ᵥ u + Cy j ⬝ᵥ v ≠ 0

/-- First half of row `a` of `D`. -/
def DoubleData.Du (dd : DoubleData) (a : ℕ) : Fin 32 → ℤ :=
  if a < dd.nP then dd.P a else if a < 2 * dd.nP then dd.P (a - dd.nP)
  else dd.Cx (a - 2 * dd.nP)

/-- Second half of row `a` of `D`. -/
def DoubleData.Dv (dd : DoubleData) (a : ℕ) : Fin 32 → ℤ :=
  if a < dd.nP then dd.P a else if a < 2 * dd.nP then -dd.P (a - dd.nP)
  else dd.Cy (a - 2 * dd.nP)

theorem Du_cases (dd : DoubleData) (a : ℕ) (ha : a < 2 * dd.nP + dd.nC) :
    (a < dd.nP ∧ dd.Du a = dd.P a ∧ dd.Dv a = dd.P a) ∨
    (dd.nP ≤ a ∧ a < 2 * dd.nP ∧ dd.Du a = dd.P (a - dd.nP) ∧ dd.Dv a = -dd.P (a - dd.nP)) ∨
    (2 * dd.nP ≤ a ∧ a - 2 * dd.nP < dd.nC ∧ dd.Du a = dd.Cx (a - 2 * dd.nP) ∧
      dd.Dv a = dd.Cy (a - 2 * dd.nP)) := by
  unfold DoubleData.Du DoubleData.Dv
  by_cases h1 : a < dd.nP
  · left
    simp [h1]
  · by_cases h2 : a < 2 * dd.nP
    · right; left
      refine ⟨by omega, h2, ?_, ?_⟩ <;> simp [h1, h2]
    · right; right
      refine ⟨by omega, by omega, ?_, ?_⟩ <;> simp [h1, h2]

theorem neg_sign {ι : Type*} {x : ι → ℤ} (h : IsSignVec x) : IsSignVec (-x) := by
  intro i
  rcases h i with a | a <;> simp [a]

theorem double_occurs (dd : DoubleData) {h : ℕ} (hh2 : 2 ≤ h) (hh : IsHadamardOrder h)
    (HB : ℕ → Fin 32 → ℤ) (hBs : ∀ a < 32, IsSignVec (HB a))
    (hBo : ∀ a < 32, ∀ b < 32, a ≠ b → HB a ⬝ᵥ HB b = 0)
    (hBc : ∀ r s, ∑ a ∈ Finset.range 32, HB a r * HB a s = if r = s then 32 else 0) :
    DeficitOccurs (32 * h) dd.d := by
  obtain ⟨hpos, H, hs, hH⟩ := hh
  have hCP' : ∀ j < dd.nC, ∀ p < dd.nP, dd.P p ⬝ᵥ dd.Cx j = 0 ∧ dd.P p ⬝ᵥ dd.Cy j = 0 := by
    intro j hj p hp
    obtain ⟨a, b⟩ := dd.CP j hj p hp
    exact ⟨by rw [dotProduct_comm]; exact a, by rw [dotProduct_comm]; exact b⟩
  refine lift_occurs hh2 hs hH (2 * dd.nP + dd.nC) dd.d dd.hd dd.Du dd.Dv ?_ ?_ ?_ HB hBs hBo hBc
  · intro a ha
    rcases Du_cases dd a ha with ⟨h1, eu, ev⟩ | ⟨h1, h1', eu, ev⟩ | ⟨h1, h1', eu, ev⟩
    · rw [eu, ev]; exact ⟨dd.sP a h1, dd.sP a h1⟩
    · rw [eu, ev]; exact ⟨dd.sP _ (by omega), neg_sign (dd.sP _ (by omega))⟩
    · rw [eu, ev]; exact ⟨dd.sCx _ h1', dd.sCy _ h1'⟩
  · intro a b ha hb hab
    rcases Du_cases dd a ha with ⟨h1, eu, ev⟩ | ⟨h1, h1', eu, ev⟩ | ⟨h1, h1', eu, ev⟩ <;>
      rcases Du_cases dd b hb with ⟨g1, fu, fv⟩ | ⟨g1, g1', fu, fv⟩ | ⟨g1, g1', fu, fv⟩ <;>
      rw [eu, ev, fu, fv]
    · have := dd.orthP a h1 b g1 hab
      simp [this]
    · simp [dotProduct_neg]
    · have e := hCP' (b - 2 * dd.nP) g1' a h1
      simp [e.1, e.2]
    · simp [neg_dotProduct]
    · have : a - dd.nP ≠ b - dd.nP := by omega
      have := dd.orthP (a - dd.nP) (by omega) (b - dd.nP) (by omega) this
      simp [neg_dotProduct, dotProduct_neg, this]
    · have e := hCP' (b - 2 * dd.nP) g1' (a - dd.nP) (by omega)
      simp [dotProduct_neg, neg_dotProduct, e.1, e.2]
    · have e := dd.CP (a - 2 * dd.nP) h1' b g1
      simp [e.1, e.2]
    · have e := dd.CP (a - 2 * dd.nP) h1' (b - dd.nP) (by omega)
      simp [dotProduct_neg, e.1, e.2]
    · have : a - 2 * dd.nP ≠ b - 2 * dd.nP := by omega
      exact dd.orthC _ h1' _ g1' this
  · intro u v hu hv
    by_contra hall
    push_neg at hall
    have hp : ∀ p < dd.nP, dd.P p ⬝ᵥ u = 0 ∧ dd.P p ⬝ᵥ v = 0 := by
      intro p hp
      have e1 := hall p (by omega)
      have e2 := hall (dd.nP + p) (by omega)
      have h2 : ¬ (dd.nP + p < dd.nP) := by omega
      have h3 : dd.nP + p < 2 * dd.nP := by omega
      simp only [DoubleData.Du, DoubleData.Dv, if_pos hp] at e1
      simp only [DoubleData.Du, DoubleData.Dv, if_neg h2, if_pos h3, Nat.add_sub_cancel_left,
        neg_dotProduct] at e2
      constructor <;> linarith
    obtain ⟨j, hj, hne⟩ := dd.maxC u v hu hv (fun p hp' => (hp p hp').1)
      (fun p hp' => (hp p hp').2)
    have e3 := hall (2 * dd.nP + j) (by omega)
    have h4 : ¬ (2 * dd.nP + j < dd.nP) := by omega
    have h5 : ¬ (2 * dd.nP + j < 2 * dd.nP) := by omega
    simp only [DoubleData.Du, DoubleData.Dv, if_neg h4, if_neg h5, Nat.add_sub_cancel_left]
      at e3
    exact hne e3

end MaxDef
