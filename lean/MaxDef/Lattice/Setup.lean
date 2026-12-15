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

namespace MaxDef.Lattice

variable (n : ℕ)

theorem Bn_add_left (x y z : Fin n → ℚ) : Bn n (x + y) z = Bn n x z + Bn n y z := by
  rw [map_add, LinearMap.add_apply]

theorem Bn_add_right (x y z : Fin n → ℚ) : Bn n x (y + z) = Bn n x y + Bn n x z := by
  rw [map_add]

theorem Bn_sub_left (x y z : Fin n → ℚ) : Bn n (x - y) z = Bn n x z - Bn n y z := by
  rw [map_sub, LinearMap.sub_apply]

theorem Bn_sub_right (x y z : Fin n → ℚ) : Bn n x (y - z) = Bn n x y - Bn n x z := by
  rw [map_sub]

theorem Bn_smul_left (c : ℚ) (x y : Fin n → ℚ) : Bn n (c • x) y = c * Bn n x y := by
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem Bn_smul_right (c : ℚ) (x y : Fin n → ℚ) : Bn n x (c • y) = c * Bn n x y := by
  rw [map_smul, smul_eq_mul]

theorem Bn_zero_right (x : Fin n → ℚ) : Bn n x 0 = 0 := by
  rw [map_zero]

theorem Bn_sum_left {α : Type*} (t : Finset α) (g : α → Fin n → ℚ) (w : Fin n → ℚ) :
    Bn n (∑ i ∈ t, g i) w = ∑ i ∈ t, Bn n (g i) w := by
  rw [map_sum, LinearMap.sum_apply]

theorem Bn_sum_right {α : Type*} (t : Finset α) (w : Fin n → ℚ) (g : α → Fin n → ℚ) :
    Bn n w (∑ i ∈ t, g i) = ∑ i ∈ t, Bn n w (g i) := by
  rw [map_sum]

/-- The vector `c = n e_{i₀}`. -/
noncomputable def cvec (i₀ : Fin n) : Fin n → ℚ := Pi.single i₀ (n : ℚ)

theorem Bn_cvec_left (hn : 0 < n) (i₀ : Fin n) (x : Fin n → ℚ) : Bn n (cvec n i₀) x = x i₀ := by
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Bn_apply, cvec, single_dotProduct]
  field_simp

theorem Bn_self_eq_zero (hn : 0 < n) (x : Fin n → ℚ) (h : Bn n x x = 0) : x = 0 := by
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Bn_apply] at h
  rcases div_eq_zero_iff.mp h with h | h
  · exact dotProduct_self_eq_zero.mp h
  · exact absurd h hn'

end MaxDef.Lattice
