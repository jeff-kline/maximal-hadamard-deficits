import MaxDef.Width32.Recs
import MaxDef.Mix.Had

/-!
# Existence at width `32`: `window32_exists`

For every Hadamard order `h` and every `d ∈ {0, 8, 12} ∪ [14, 19 h]`, the deficit `d` occurs at
length `32 h`.  The proof combines the pair records and the double record (`Recs`), the coverage
statement `cover`, and the fact that a Hadamard order is `1`, `2` or a multiple of `4`.
-/

namespace MaxDef

open MaxDef.W32

theorem window32_exists {h : ℕ} (hh : IsHadamardOrder h) (d : ℕ)
    (hd : d = 0 ∨ d = 8 ∨ d = 12 ∨ (14 ≤ d ∧ d ≤ 19 * h)) : DeficitOccurs (32 * h) d := by
  have hpos := hh.1
  have hc : h = 1 ∨ h = 2 ∨ 4 ≤ h := by
    rcases hadamard_order_cases hh with e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Nat.le_of_dvd hpos e))
  rcases cover h hc d hd with ⟨p, hp, I, J, hIJ, hx⟩ | ⟨h2, hx⟩
  · rw [hx]
    exact pairOK_all p hp h hh I J hIJ
  · rw [hx]
    exact Rec11.ok h h2 hh

theorem lt_two_pow' (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

end MaxDef
