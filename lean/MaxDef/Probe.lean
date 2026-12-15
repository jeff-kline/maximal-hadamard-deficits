import MaxDef.Probe.C7

set_option profiler true
set_option profiler.threshold 100
set_option maxHeartbeats 1000000

namespace MaxDef.Probe

open Matrix

theorem paths6 : paths 6 = [[1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, -1], [1, 1, 1, 1, -1, 1], [1, 1, 1, 1, -1, -1], [1, 1, 1, -1, 1, 1], [1, 1, 1, -1, 1, -1], [1, 1, 1, -1, -1, 1], [1, 1, 1, -1, -1, -1], [1, 1, -1, 1, 1, 1], [1, 1, -1, 1, 1, -1], [1, 1, -1, 1, -1, 1], [1, 1, -1, 1, -1, -1], [1, 1, -1, -1, 1, 1], [1, 1, -1, -1, 1, -1], [1, 1, -1, -1, -1, 1], [1, 1, -1, -1, -1, -1], [1, -1, 1, 1, 1, 1], [1, -1, 1, 1, 1, -1], [1, -1, 1, 1, -1, 1], [1, -1, 1, 1, -1, -1], [1, -1, 1, -1, 1, 1], [1, -1, 1, -1, 1, -1], [1, -1, 1, -1, -1, 1], [1, -1, 1, -1, -1, -1], [1, -1, -1, 1, 1, 1], [1, -1, -1, 1, 1, -1], [1, -1, -1, 1, -1, 1], [1, -1, -1, 1, -1, -1], [1, -1, -1, -1, 1, 1], [1, -1, -1, -1, 1, -1], [1, -1, -1, -1, -1, 1], [1, -1, -1, -1, -1, -1], [-1, 1, 1, 1, 1, 1], [-1, 1, 1, 1, 1, -1], [-1, 1, 1, 1, -1, 1], [-1, 1, 1, 1, -1, -1], [-1, 1, 1, -1, 1, 1], [-1, 1, 1, -1, 1, -1], [-1, 1, 1, -1, -1, 1], [-1, 1, 1, -1, -1, -1], [-1, 1, -1, 1, 1, 1], [-1, 1, -1, 1, 1, -1], [-1, 1, -1, 1, -1, 1], [-1, 1, -1, 1, -1, -1], [-1, 1, -1, -1, 1, 1], [-1, 1, -1, -1, 1, -1], [-1, 1, -1, -1, -1, 1], [-1, 1, -1, -1, -1, -1], [-1, -1, 1, 1, 1, 1], [-1, -1, 1, 1, 1, -1], [-1, -1, 1, 1, -1, 1], [-1, -1, 1, 1, -1, -1], [-1, -1, 1, -1, 1, 1], [-1, -1, 1, -1, 1, -1], [-1, -1, 1, -1, -1, 1], [-1, -1, 1, -1, -1, -1], [-1, -1, -1, 1, 1, 1], [-1, -1, -1, 1, 1, -1], [-1, -1, -1, 1, -1, 1], [-1, -1, -1, 1, -1, -1], [-1, -1, -1, -1, 1, 1], [-1, -1, -1, -1, 1, -1], [-1, -1, -1, -1, -1, 1], [-1, -1, -1, -1, -1, -1]] := by decide +kernel

/-- The search succeeds. -/
theorem go_check : go 31 1 S0 P0 = true := by
  refine go_of_paths 6 31 1 _ _ (by norm_num) ?_
  rw [paths6]
  simp only [List.forall_mem_cons]
  first
    | exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63, by simp⟩
    | exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63⟩

/-! ### Completeness of `V(P)` -/

theorem xe_sign (y : Fin 32 → ℤ) (hy : IsSignVec y) (k : ℕ) : xe y k = 1 ∨ xe y k = -1 := by
  unfold xe
  split_ifs with h
  · exact hy _
  · left
    rfl

theorem hPx (y : Fin 32 → ℤ) (hz : Pm *ᵥ y = 0) (i : ℕ) (hi : i < 12) :
    ∑ k ∈ Finset.range 32, e i k * xe y k = 0 := by
  have h := congrFun hz ⟨i, hi⟩
  calc ∑ k ∈ Finset.range 32, e i k * xe y k
      = ∑ k : Fin 32, e i k * xe y k := Finset.sum_range _
    _ = ∑ k : Fin 32, e i k * y k :=
        Finset.sum_congr rfl (fun k _ => by simp [xe, k.isLt])
    _ = 0 := by simpa [Matrix.mulVec, dotProduct, Pm] using h

theorem hQz (y : Fin 32 → ℤ) (hz : Pm *ᵥ y = 0) :
    ∀ q ∈ Q, ∑ k ∈ Finset.range 32, uf q k * xe y k = 0 := by
  intro q hq
  obtain ⟨hi1, hi2⟩ := hQi q hq
  have h1 := hPx y hz q.1 hi1
  have h2 := hPx y hz q.2.1 hi2
  have h : 2 * ∑ k ∈ Finset.range 32, uf q k * xe y k =
      ∑ k ∈ Finset.range 32, e q.1 k * xe y k +
        q.2.2 * ∑ k ∈ Finset.range 32, e q.2.1 k * xe y k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have := hQ2 q hq k (Finset.mem_range.mp hk)
    linear_combination (xe y k) * this
  rw [h1, h2, mul_zero, add_zero] at h
  linarith

theorem core (y : Fin 32 → ℤ) (hy : IsSignVec y) (hz : Pm *ᵥ y = 0) (h0 : y 0 = 1) :
    y ∈ Vset := by
  have hx := xe_sign y hy
  have hx0 : xe y 0 = 1 := by
    unfold xe
    rw [dif_pos (by norm_num)]
    exact h0
  have h1 : Inv (xe y) 1 Q (upd 1 (colTab.getD 0 []) (initSt Q)) := by
    have h := upd_inv (xe y) 0 (by norm_num) Q (initSt Q) (init_inv (xe y) Q)
    rw [hx0] at h
    rw [colTab_eq 0 (by norm_num)]
    exact h
  have hpre : ∀ i, i < 1 → setp (fun _ => 0) 0 1 i = xe y i := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp [setp, hx0]
  obtain ⟨l, hl, hl2⟩ :=
    go_sound (xe y) hx (hQz y hz) 31 1 _ _ (by norm_num) h1 hpre go_check
  show ∃ l ∈ Vl, y = toVec l
  refine ⟨l, hl, ?_⟩
  funext i
  simp only [toVec]
  rw [hl2 i.val i.isLt]
  simp [xe, i.isLt]

/-- Completeness of `V(P)` (the main output of this probe): every `±1` vector `x` of length 32
with `P x = 0` is, up to sign, one of the listed vectors. -/
theorem vP_complete : ∀ x : Fin 32 → ℤ, IsSignVec x → Pm *ᵥ x = 0 → x ∈ Vset ∨ -x ∈ Vset := by
  intro x hx hz
  rcases hx 0 with h | h
  · exact Or.inl (core x hx hz h)
  · right
    refine core (-x) ?_ ?_ ?_
    · intro i
      rcases hx i with h' | h' <;> simp [h']
    · simp [hz]
    · simp [h]

/-- Every listed vector is a `±1` vector in `V(P)`. -/
theorem Vset_valid : ∀ y ∈ Vset, IsSignVec y ∧ Pm *ᵥ y = 0 := by
  rintro y ⟨l, hl, rfl⟩
  exact Vl_valid l hl

end MaxDef.Probe
