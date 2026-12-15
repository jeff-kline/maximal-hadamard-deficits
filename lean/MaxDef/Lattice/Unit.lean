import MaxDef.Basic

/-!
# Lemma unit (paper Lemma 5): a lattice vector of norm one is a `±1` row

If `x` has an odd integer coordinate `x i₀`, every `(x j - x i₀)/2` is an integer, and
`∑ x j ^ 2 = n`, then `x` is a `±1` vector.
-/

namespace MaxDef

theorem one_le_sq_odd (k : ℤ) : (1 : ℚ) ≤ ((2 * k + 1 : ℤ) : ℚ) ^ 2 := by
  have h : (1 : ℤ) ≤ (2 * k + 1) ^ 2 := by
    rcases le_or_gt 0 k with hk | hk
    · nlinarith
    · nlinarith [mul_nonneg (show (0 : ℤ) ≤ -k by omega) (show (0 : ℤ) ≤ -k - 1 by omega)]
  exact_mod_cast h

/-- Lemma unit over `ℚ`. -/
theorem unit_rat {n : ℕ} (x : Fin n → ℚ) (i₀ : Fin n) (hodd : ∃ m : ℤ, x i₀ = 2 * m + 1)
    (hdiff : ∀ j, ∃ m : ℤ, x j - x i₀ = 2 * m) (hsum : ∑ j, x j ^ 2 = n) :
    ∀ j, x j = 1 ∨ x j = -1 := by
  obtain ⟨m, hm⟩ := hodd
  have hk : ∀ j, ∃ k : ℤ, x j = ((2 * k + 1 : ℤ) : ℚ) := by
    intro j
    obtain ⟨m', hm'⟩ := hdiff j
    refine ⟨m + m', ?_⟩
    push_cast
    linarith
  have hge : ∀ j, 1 ≤ x j ^ 2 := by
    intro j
    obtain ⟨k, hk'⟩ := hk j
    rw [hk']
    exact one_le_sq_odd k
  have hsum' : ∑ j, (x j ^ 2 - 1) = 0 := by
    rw [Finset.sum_sub_distrib, hsum]
    simp
  intro j
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sub_nonneg.mpr (hge j))).mp hsum' j (Finset.mem_univ _)
  have h1 : x j * x j = 1 := by
    rw [← sq]
    linarith
  exact mul_self_eq_one_iff.mp h1

/-- Lemma unit, returning an integer sign vector. -/
theorem unit_int {n : ℕ} (x : Fin n → ℚ) (i₀ : Fin n) (hodd : ∃ m : ℤ, x i₀ = 2 * m + 1)
    (hdiff : ∀ j, ∃ m : ℤ, x j - x i₀ = 2 * m) (hsum : ∑ j, x j ^ 2 = n) :
    ∃ y : Fin n → ℤ, IsSignVec y ∧ ∀ j, x j = (y j : ℚ) := by
  have hx := unit_rat x i₀ hodd hdiff hsum
  refine ⟨fun j => if x j = 1 then 1 else -1, ?_, ?_⟩
  · intro j
    by_cases h : x j = 1 <;> simp [h]
  · intro j
    rcases hx j with h | h
    · simp [h]
    · have h' : x j ≠ 1 := by rw [h]; norm_num
      simp [h', h]

end MaxDef
