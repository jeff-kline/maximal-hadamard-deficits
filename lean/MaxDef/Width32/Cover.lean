import Mathlib

/-!
# Coverage and induction (paper Section 4, equation (cover)) at width `32`, `M = 19`

`InS h x`: the records supply deficit `x` at slot count `h`.  Pair records supply `I d + J e`
with `I + J ≤ h`; the double record supplies `21` when `h ≥ 2`.
-/

namespace MaxDef.W32

/-- `(d, e)` of the eleven pair records at width `32`, in the order of `code/expanded.json`. -/
def pairList : List (ℕ × ℕ) :=
  [(14, 15), (15, 16), (16, 17), (17, 18), (18, 19), (8, 12), (12, 15), (8, 17), (12, 14),
    (8, 14), (8, 15)]

/-- The deficits supplied at slot count `h`. -/
def InS (h x : ℕ) : Prop :=
  (∃ p ∈ pairList, ∃ I J, I + J ≤ h ∧ x = I * p.1 + J * p.2) ∨ (2 ≤ h ∧ x = 21)

def inSb (h x : ℕ) : Bool :=
  pairList.any (fun p => (List.range (h + 1)).any fun I => (List.range (h + 1)).any fun J =>
    decide (I + J ≤ h ∧ x = I * p.1 + J * p.2)) || decide (2 ≤ h ∧ x = 21)

theorem inS_of_b {h x : ℕ} (e : inSb h x = true) : InS h x := by
  unfold inSb at e
  simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, List.mem_range] at e
  rcases e with ⟨p, hp, I, hI, J, hJ, hc⟩ | hc
  · exact Or.inl ⟨p, hp, I, J, hc⟩
  · exact Or.inr hc

theorem inS_mono {h x : ℕ} (e : InS h x) : InS (h + 1) x := by
  rcases e with ⟨p, hp, I, J, hc, hx⟩ | ⟨h2, hx⟩
  · exact Or.inl ⟨p, hp, I, J, by omega, hx⟩
  · exact Or.inr ⟨by omega, hx⟩

theorem mem_pair (j : ℕ) (h1 : 14 ≤ j) (h2 : j ≤ 18) : (j, j + 1) ∈ pairList := by
  interval_cases j <;> simp [pairList]

theorem top_interval (N x : ℕ) (hN : 1 ≤ N) (h1 : 14 * N ≤ x) (h2 : x ≤ 19 * N) :
    ∃ j m, 14 ≤ j ∧ j ≤ 18 ∧ m ≤ N ∧ x = N * j + m := by
  by_cases hx : x < 19 * N
  · refine ⟨x / N, x % N, ?_, ?_, (Nat.mod_lt _ (by omega)).le, (Nat.div_add_mod x N).symm⟩
    · exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
    · have := (Nat.div_lt_iff_lt_mul (by omega : 0 < N)).mpr hx
      omega
  · exact ⟨18, N, by norm_num, by norm_num, le_refl _, by omega⟩

/-- The interval `[14 N, 19 N]` is covered by the pair records `(j, j + 1)`. -/
theorem inS_top (N x : ℕ) (hN : 1 ≤ N) (h1 : 14 * N ≤ x) (h2 : x ≤ 19 * N) : InS N x := by
  obtain ⟨j, m, hj1, hj2, hm, hx⟩ := top_interval N x hN h1 h2
  refine Or.inl ⟨(j, j + 1), mem_pair j hj1 hj2, N - m, m, by omega, ?_⟩
  show x = (N - m) * j + m * (j + 1)
  obtain ⟨I, hI⟩ : ∃ I, N = I + m := ⟨N - m, by omega⟩
  have e : N - m = I := by omega
  rw [e, hx, hI]
  ring

theorem base1 : ∀ x < 20, (x = 0 ∨ x = 8 ∨ x = 12 ∨ 14 ≤ x) → inSb 1 x = true := by
  decide +kernel

theorem base2 : ∀ x < 39, (x = 0 ∨ x = 8 ∨ x = 12 ∨ 14 ≤ x) → inSb 2 x = true := by
  decide +kernel

theorem base4 : ∀ x < 77, (x = 0 ∨ x = 8 ∨ x = 12 ∨ 14 ≤ x) → inSb 4 x = true := by
  decide +kernel

theorem cover_ge4 : ∀ h, 4 ≤ h → ∀ x, (x = 0 ∨ x = 8 ∨ x = 12 ∨ (14 ≤ x ∧ x ≤ 19 * h)) →
    InS h x := by
  intro h hh
  induction h, hh using Nat.le_induction with
  | base =>
    intro x hx
    exact inS_of_b (base4 x (by omega) (by omega))
  | succ h hh ih =>
    intro x hx
    by_cases hxl : x ≤ 19 * h
    · exact inS_mono (ih x (by omega))
    · exact inS_top (h + 1) x (by omega) (by omega) (by omega)

/-- Equation (cover): for `h ∈ {1, 2}` or `h ≥ 4`, `{0, 8, 12} ∪ [14, 19 h]` is supplied. -/
theorem cover (h : ℕ) (hh : h = 1 ∨ h = 2 ∨ 4 ≤ h) (x : ℕ)
    (hx : x = 0 ∨ x = 8 ∨ x = 12 ∨ (14 ≤ x ∧ x ≤ 19 * h)) : InS h x := by
  rcases hh with rfl | rfl | hh
  · exact inS_of_b (base1 x (by omega) (by omega))
  · exact inS_of_b (base2 x (by omega) (by omega))
  · exact cover_ge4 h hh x hx

end MaxDef.W32
