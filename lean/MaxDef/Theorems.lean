import MaxDef.Basic
import MaxDef.Lattice.Forbidden

/-!
# Principal statements (round 1: statements only)

This is the only file allowed to contain `sorry` in round 1.
-/

namespace MaxDef

open Matrix

/-- Paper Theorem 2.  Let `4 ∣ n` and let `A` consist of `n - d` mutually orthogonal `±1` rows of
length `n`.  If `d ∈ {1,…,7} ∪ {9,10,11,13}`, some `±1` row is orthogonal to every row of `A`.
Kneser's classification enters through `KneserNormOne d`. -/
theorem forbidden (n d : ℕ) (hn : 4 ∣ n) (hd : d ∈ forbiddenSet) (hK : KneserNormOne d)
    (A : Matrix (Fin (n - d)) (Fin n) ℤ) (hA : IsOrthSign A) :
    ∃ x : Fin n → ℤ, IsSignVec x ∧ A *ᵥ x = 0 := by
  by_cases hpos : 0 < n
  · by_cases hdn : d ≤ n
    · exact forbidden_lattice n d hn hK A hA hpos hdn
    · exact ⟨fun _ => 1, fun _ => Or.inl rfl, funext fun a => absurd a.2 (by omega)⟩
  · have h0 : n = 0 := by omega
    subst h0
    exact ⟨fun i => i.elim0, fun i => i.elim0, funext fun a => absurd a.2 (by omega)⟩

/-- Paper Theorem 3 for `(b, M) = (32, 19)`. -/
theorem window32 (hK : ∀ r ∈ forbiddenSet, KneserNormOne r) (h : ℕ) (hh : IsHadamardOrder h)
    (d : ℕ) (hd : d ≤ 19 * h) :
    DeficitOccurs (32 * h) d ↔ (d = 0 ∨ d = 8 ∨ d = 12 ∨ 14 ≤ d) := by
  sorry

/-- Existence half of paper Theorem 1 (no Kneser hypothesis). -/
theorem global_exists (d : ℕ) (hd : d = 8 ∨ d = 12 ∨ 14 ≤ d) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → DeficitOccurs (2 ^ k) d := by
  sorry

/-- The first sentence of paper Theorem 1: the positive deficits of maximal partial Hadamard
matrices are exactly `8`, `12` and every integer `≥ 14`.  The second sentence of Theorem 1 is
`global_exists`. -/
theorem global (hK : ∀ r ∈ forbiddenSet, KneserNormOne r) (d : ℕ) (hd : 0 < d) :
    (∃ n : ℕ, DeficitOccurs n d) ↔ (d = 8 ∨ d = 12 ∨ 14 ≤ d) := by
  sorry

end MaxDef
