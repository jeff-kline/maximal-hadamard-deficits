import Mathlib
import MaxDef.Lattice.Ambient2

/-!
# Lemma ambient, part 3: the family `u` (milestone L2)
-/

open Matrix

namespace MaxDef.Lattice

theorem Bn_cvec_self (n : ℕ) (hn : 0 < n) (i₀ : Fin n) : Bn n (cvec n i₀) (cvec n i₀) = n := by
  rw [Bn_cvec_left n hn]
  simp [cvec]

/-- For `4 ∣ n` there is a `B`-orthonormal family summing to `c = n e_{i₀}`. -/
theorem ambient_family (n : ℕ) (hn : 4 ∣ n) (hpos : 0 < n) (i₀ : Fin n) :
    ∃ u : Fin n → Fin n → ℚ, (∀ i j, Bn n (u i) (u j) = if i = j then 1 else 0) ∧
      ∑ i, u i = cvec n i₀ := by
  obtain ⟨k, hk⟩ := hn
  have hk' : n = k * 4 := by omega
  subst hk'
  obtain ⟨a, b, f, g, habc⟩ := Nat.sum_four_squares (k * 4)
  have hq : ((a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (f : ℤ) ^ 2 + (g : ℤ) ^ 2) = ((k * 4 : ℕ) : ℤ) := by
    exact_mod_cast habc
  have hn' : ((k * 4 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hr : ∀ i j : Fin (k * 4),
      Bn (k * 4) (blockRow k a b f g (finProdFinEquiv.symm i))
        (blockRow k a b f g (finProdFinEquiv.symm j)) = if i = j then 1 else 0 := by
    intro i j
    rw [Bn_apply, blockRow_dot, hq]
    by_cases h : i = j
    · have : finProdFinEquiv.symm i = finProdFinEquiv.symm j := by rw [h]
      rw [if_pos this, if_pos h, Int.cast_natCast]
      exact div_self hn'
    · have : ¬ finProdFinEquiv.symm i = finProdFinEquiv.symm j := fun e =>
        h (finProdFinEquiv.symm.injective e)
      rw [if_neg this, if_neg h]
      simp
  exact reflect_family (k * 4) hpos (cvec (k * 4) i₀) _ hr (Bn_cvec_self _ hpos i₀)

end MaxDef.Lattice
