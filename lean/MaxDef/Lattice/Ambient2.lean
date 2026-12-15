import Mathlib
import MaxDef.Lattice.Ambient

/-!
# Lemma ambient, part 2: an orthonormal basis summing to `c` (milestone L2)
-/

open Matrix

namespace MaxDef.Lattice

/-- The reflection step: from an orthonormal family `r` with `Q(∑ r) = Q(c)`, produce an
orthonormal family with sum `c`. -/
theorem reflect_family (n : ℕ) (hn : 0 < n) (c : Fin n → ℚ) (r : Fin n → Fin n → ℚ)
    (hr : ∀ i j, Bn n (r i) (r j) = if i = j then 1 else 0)
    (hc : Bn n c c = n) :
    ∃ u : Fin n → Fin n → ℚ, (∀ i j, Bn n (u i) (u j) = if i = j then 1 else 0) ∧
      ∑ i, u i = c := by
  set s : Fin n → ℚ := ∑ i, r i with hs
  have hss : Bn n s s = n := by
    rw [hs, Bn_sum_left]
    simp_rw [Bn_sum_right, hr]
    simp
  set w : Fin n → ℚ := s - c with hw
  by_cases hQ : Bn n w w = 0
  · have hw0 : w = 0 := Bn_self_eq_zero n hn w hQ
    refine ⟨r, hr, ?_⟩
    have : s - c = 0 := hw0
    exact sub_eq_zero.mp this
  · refine ⟨fun i => r i - (2 * Bn n (r i) w / Bn n w w) • w, ?_, ?_⟩
    · intro i j
      simp only [Bn_sub_left, Bn_sub_right, Bn_smul_left, Bn_smul_right, hr]
      rw [Bn_comm n w (r j)]
      field_simp
      ring
    · have hsw : ∑ i, Bn n (r i) w = Bn n s w := by
        rw [hs, Bn_sum_left]
      have key : ∑ i, 2 * Bn n (r i) w / Bn n w w = 2 * Bn n s w / Bn n w w := by
        rw [← Finset.sum_div, ← Finset.mul_sum, hsw]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, key]
      have hcs : Bn n s c = Bn n c s := Bn_comm n s c
      have h2 : 2 * Bn n s w / Bn n w w = 1 := by
        have e1 : Bn n w w = 2 * (n - Bn n s c) := by
          simp only [hw, Bn_sub_left, Bn_sub_right, hss, hc, Bn_comm n c s]
          ring
        have e2 : Bn n s w = n - Bn n s c := by
          simp only [hw, Bn_sub_right, hss]
        rw [e2]
        rw [e1] at hQ ⊢
        have : (n : ℚ) - Bn n s c ≠ 0 := by
          intro h
          apply hQ
          rw [h]
          ring
        field_simp
      rw [h2, one_smul]
      change s - (s - c) = c
      abel

end MaxDef.Lattice
