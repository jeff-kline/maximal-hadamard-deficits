import Mathlib
import MaxDef.Lattice.Dual

/-!
# The ambient form `B(x,y) = (x ⬝ᵥ y)/n` on `ℚⁿ`
-/

open LinearMap (BilinForm)
open Matrix

namespace MaxDef.Lattice

variable (n : ℕ)

/-- The scaled form `B(x,y) = (x ⬝ᵥ y) / n` on `Fin n → ℚ`. -/
noncomputable def Bn : BilinForm ℚ (Fin n → ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => (x ⬝ᵥ y) / (n : ℚ))
    (fun x y z => by simp [add_dotProduct, add_div])
    (fun c x y => by simp [smul_dotProduct, smul_eq_mul, mul_div_assoc])
    (fun x y z => by simp [dotProduct_add, add_div])
    (fun c x y => by simp [dotProduct_smul, smul_eq_mul, mul_div_assoc])

theorem Bn_apply (x y : Fin n → ℚ) : Bn n x y = (x ⬝ᵥ y) / (n : ℚ) := rfl

theorem Bn_symm : (Bn n).IsSymm :=
  ⟨fun x y => by rw [Bn_apply, Bn_apply, dotProduct_comm]⟩

theorem Bn_comm (x y : Fin n → ℚ) : Bn n x y = Bn n y x := (Bn_symm n).eq x y

theorem Bn_nondeg (hn : 0 < n) : (Bn n).Nondegenerate := by
  have key : ∀ x : Fin n → ℚ, (∀ y, Bn n x y = 0) → x = 0 := by
    intro x hx
    have h := hx x
    rw [Bn_apply] at h
    have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have h0 : x ⬝ᵥ x = 0 := by
      rcases div_eq_zero_iff.mp h with h | h
      · exact h
      · exact absurd h hn'
    exact dotProduct_self_eq_zero.mp h0
  exact (⟨key, fun y hy => key y (fun x => by rw [Bn_comm]; exact hy x)⟩ :
    LinearMap.SeparatingLeft (Bn n) ∧ LinearMap.SeparatingRight (Bn n))

end MaxDef.Lattice
