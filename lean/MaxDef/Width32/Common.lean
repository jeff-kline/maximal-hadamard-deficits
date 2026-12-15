import Mathlib
import MaxDef.Basic

/-!
# Width 32: packed-natural-number search and its soundness (shared module)

The state of the search is two natural numbers.  The first packs, in base `256`, the partial sums
`s_t + 64` of the pruning rows `u_t` over the coordinates fixed so far; the second packs the
remaining weights `r_t = ∑_{k ≥ j} |u_{t k}|`.  Digit `t` of a pair is *consistent* iff
`|s_t| ≤ r_t`, i.e. `64 ≤ (s_t+64) + r_t` and `s_t + 64 ≤ 64 + r_t`.  A node is pruned as soon as
one digit is inconsistent.

The theorem `go_sound` is proved for arbitrary data (rows `u`, packed column tables, a list `V` of
masks); only the final `go ... = true` is a kernel computation in each instance.  No digit can
underflow or overflow: from consistency, `f_t ≥ 64 - W ≥ 4` and `f_t ≤ 64 + W < 256` (we assume
`W ≤ 60`).
-/

namespace MaxDef.W32

open Matrix

/-! ### Packing -/

/-- Base-256 packing of the first `k` digits of `f`. -/
def packF : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, f => f 0 + 256 * packF k (fun t => f (t + 1))

theorem packF_add (k : ℕ) : ∀ f g : ℕ → ℕ,
    packF k f + packF k g = packF k (fun t => f t + g t) := by
  induction k with
  | zero => intro f g; rfl
  | succ k ih =>
    intro f g
    have h := ih (fun t => f (t + 1)) (fun t => g (t + 1))
    simp only [packF]
    beta_reduce at h ⊢
    omega

theorem packF_mono (k : ℕ) : ∀ f h : ℕ → ℕ, (∀ t, t < k → h t ≤ f t) →
    packF k h ≤ packF k f := by
  induction k with
  | zero => intro f h _; exact le_refl _
  | succ k ih =>
    intro f h hle
    have h1 := ih (fun t => f (t + 1)) (fun t => h (t + 1)) (fun t ht => hle (t + 1) (by omega))
    have h0 := hle 0 (by omega)
    simp only [packF]
    beta_reduce at h1 ⊢
    omega

theorem packF_sub (k : ℕ) : ∀ f h : ℕ → ℕ, (∀ t, t < k → h t ≤ f t) →
    packF k f - packF k h = packF k (fun t => f t - h t) := by
  induction k with
  | zero => intro f h _; rfl
  | succ k ih =>
    intro f h hle
    have h1 := ih (fun t => f (t + 1)) (fun t => h (t + 1)) (fun t ht => hle (t + 1) (by omega))
    have h2 := packF_mono k (fun t => f (t + 1)) (fun t => h (t + 1))
      (fun t ht => hle (t + 1) (by omega))
    have h0 := hle 0 (by omega)
    simp only [packF]
    beta_reduce at h1 h2 ⊢
    omega

theorem upd_rep (R : ℕ) (f p q : ℕ → ℕ) (hq : ∀ t, t < R → q t ≤ f t + p t) :
    packF R f + packF R p - packF R q = packF R (fun t => f t + p t - q t) := by
  rw [packF_add, packF_sub R (fun t => f t + p t) q hq]

theorem nat_upd (a p q : ℕ) (h : q ≤ a + p) : ((a + p - q : ℕ) : ℤ) = a + p - q := by omega

/-! ### The consistency check -/

/-- All of the first `k` digit pairs are consistent. -/
def chk : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, S, Rm =>
    (decide (64 ≤ S % 256 + Rm % 256) && decide (S % 256 ≤ 64 + Rm % 256)) &&
      chk k (S / 256) (Rm / 256)

theorem chk_iff (k : ℕ) : ∀ f g : ℕ → ℕ, (∀ t, t < k → f t < 256 ∧ g t < 256) →
    (chk k (packF k f) (packF k g) = true ↔
      ∀ t, t < k → 64 ≤ f t + g t ∧ f t ≤ 64 + g t) := by
  induction k with
  | zero => intro f g _; simp [chk]
  | succ k ih =>
    intro f g hd
    have hf0 := (hd 0 (by omega)).1
    have hg0 := (hd 0 (by omega)).2
    have e1 : packF (k + 1) f % 256 = f 0 := by simp only [packF]; omega
    have e2 : packF (k + 1) g % 256 = g 0 := by simp only [packF]; omega
    have e3 : packF (k + 1) f / 256 = packF k (fun t => f (t + 1)) := by simp only [packF]; omega
    have e4 : packF (k + 1) g / 256 = packF k (fun t => g (t + 1)) := by simp only [packF]; omega
    have ih' := ih (fun t => f (t + 1)) (fun t => g (t + 1))
      (fun t ht => hd (t + 1) (by omega))
    simp only [chk, e1, e2, e3, e4, Bool.and_eq_true, decide_eq_true_eq]
    rw [ih']
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩ t ht
      cases t with
      | zero => exact ⟨h1, h2⟩
      | succ t => exact h3 t (by omega)
    · intro h
      exact ⟨⟨(h 0 (by omega)).1, (h 0 (by omega)).2⟩, fun t ht => h (t + 1) (by omega)⟩

/-! ### Row sums -/

/-- `∑_{i<n} u t (a+i) * x (a+i)`. -/
def sumFrom (u : ℕ → ℕ → ℤ) (x : ℕ → ℤ) (t : ℕ) : ℕ → ℕ → ℤ
  | _, 0 => 0
  | a, n + 1 => u t a * x a + sumFrom u x t (a + 1) n

/-- `∑_{i<n} |u t (a+i)|`. -/
def absFrom (u : ℕ → ℕ → ℤ) (t : ℕ) : ℕ → ℕ → ℤ
  | _, 0 => 0
  | a, n + 1 => |u t a| + absFrom u t (a + 1) n

section Sums
variable (u : ℕ → ℕ → ℤ) (x : ℕ → ℤ) (t : ℕ)

theorem sumFrom_add (n : ℕ) : ∀ (a m : ℕ),
    sumFrom u x t a (n + m) = sumFrom u x t a n + sumFrom u x t (a + n) m := by
  induction n with
  | zero => intro a m; simp [sumFrom]
  | succ n ih =>
    intro a m
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [sumFrom]
    rw [ih (a + 1) m, show a + 1 + n = a + (n + 1) by omega]
    ring

theorem sumFrom_succ0 (j : ℕ) : sumFrom u x t 0 (j + 1) = sumFrom u x t 0 j + u t j * x j := by
  rw [sumFrom_add]
  simp [sumFrom]

theorem sumFrom_eq_sum (n : ℕ) : sumFrom u x t 0 n = ∑ k ∈ Finset.range n, u t k * x k := by
  induction n with
  | zero => simp [sumFrom]
  | succ n ih => rw [sumFrom_succ0, ih, Finset.sum_range_succ]

theorem sum_bounds (n : ℕ) : ∀ a : ℕ,
    (∀ k, a ≤ k → k < a + n → u t k = 0 ∨ u t k = 1 ∨ u t k = -1) →
    (∀ k, a ≤ k → k < a + n → x k = 1 ∨ x k = -1) →
    (-absFrom u t a n ≤ sumFrom u x t a n ∧ sumFrom u x t a n ≤ absFrom u t a n) ∧
      0 ≤ absFrom u t a n ∧ absFrom u t a n ≤ n := by
  induction n with
  | zero => intro a _ _; simp [sumFrom, absFrom]
  | succ n ih =>
    intro a hu hx
    have h := ih (a + 1) (fun k h1 h2 => hu k (by omega) (by omega))
      (fun k h1 h2 => hx k (by omega) (by omega))
    have hua := hu a le_rfl (by omega)
    have hxa := hx a le_rfl (by omega)
    simp only [sumFrom, absFrom]
    rcases hua with h1 | h1 | h1 <;> rcases hxa with h2 | h2 <;> simp [h1, h2] <;>
      push_cast <;> omega

end Sums

/-! ### The search -/

/-- Depth-first search with fuel `n`, current coordinate `j`, packed states `S`, `Rm` and the
mask `m` of the coordinates fixed so far (bit `i` set iff the entry is `-1`).  The checker at
the leaves requires the mask to be in `V`. -/
def go (R : ℕ) (cP cN cA : ℕ → ℕ) (V : List ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, S, Rm, m => !(chk R S Rm) || V.any (· == m)
  | n + 1, j, S, Rm, m =>
    !(chk R S Rm) ||
      (go R cP cN cA V n (j + 1) (S + cP j - cN j) (Rm - cA j) m &&
       go R cP cN cA V n (j + 1) (S + cN j - cP j) (Rm - cA j) (2 ^ j + m))

/-- One step of the search, for assembling chunked proofs. -/
theorem go_node (R : ℕ) (cP cN cA : ℕ → ℕ) (V : List ℕ) (n j S Rm m S1 R1 S2 R2 m2 : ℕ)
    (e1 : S + cP j - cN j = S1) (e2 : Rm - cA j = R1) (e3 : S + cN j - cP j = S2)
    (e4 : Rm - cA j = R2) (e5 : 2 ^ j + m = m2)
    (h : chk R S Rm = false ∨
      (go R cP cN cA V n (j + 1) S1 R1 m = true ∧ go R cP cN cA V n (j + 1) S2 R2 m2 = true)) :
    go R cP cN cA V (n + 1) j S Rm m = true := by
  subst e1 e2 e3 e4 e5
  simp only [go]
  rcases h with h | ⟨h1, h2⟩
  · simp [h]
  · simp [h1, h2]


theorem go_pruned (R : ℕ) (cP cN cA : ℕ → ℕ) (V : List ℕ) (n j S Rm m : ℕ)
    (h : chk R S Rm = false) : go R cP cN cA V (n + 1) j S Rm m = true := by
  simp [go, h]

/-! ### Soundness of the search -/

section Sound

variable (R W : ℕ) (hW : W ≤ 60) (u : ℕ → ℕ → ℤ) (x : ℕ → ℤ)
  (hu : ∀ t, t < R → ∀ k, k < W → u t k = 0 ∨ u t k = 1 ∨ u t k = -1)
  (hx : ∀ k, k < W → x k = 1 ∨ x k = -1)
  (hrow : ∀ t, t < R → sumFrom u x t 0 W = 0)

include hW hu hx hrow in
/-- At a node whose digit pairs represent the true row sums, every digit is in range, the digit
pair is consistent, and `f_t ≥ 4` (so the subtraction in the update does not underflow). -/
theorem node_facts (j : ℕ) (hj : j ≤ W) (f g : ℕ → ℕ)
    (hrel : ∀ t, t < R → (f t : ℤ) = 64 + sumFrom u x t 0 j ∧ (g t : ℤ) = absFrom u t j (W - j)) :
    ∀ t, t < R → f t < 256 ∧ g t < 256 ∧ 64 ≤ f t + g t ∧ f t ≤ 64 + g t ∧ 4 ≤ f t := by
  intro t ht
  obtain ⟨hf, hg⟩ := hrel t ht
  have hb1 := sum_bounds u x t j 0 (fun k _ hk => hu t ht k (by omega))
    (fun k _ hk => hx k (by omega))
  have hb2 := sum_bounds u x t (W - j) j (fun k _ hk => hu t ht k (by omega))
    (fun k _ hk => hx k (by omega))
  have hs := sumFrom_add u x t j 0 (W - j)
  rw [show j + (W - j) = W by omega, Nat.zero_add, hrow t ht] at hs
  obtain ⟨⟨hb1a, hb1b⟩, hb1c, hb1d⟩ := hb1
  obtain ⟨⟨hb2a, hb2b⟩, hb2c, hb2d⟩ := hb2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

variable (cP cN cA : ℕ → ℕ) (V : List ℕ)
  (hP : ∀ j, j < W → cP j = packF R (fun t => if u t j = 1 then 1 else 0))
  (hN : ∀ j, j < W → cN j = packF R (fun t => if u t j = -1 then 1 else 0))
  (hA : ∀ j, j < W → cA j = packF R (fun t => if u t j = 0 then 0 else 1))

include hW hu hx hrow hP hN hA in
theorem go_sound : ∀ (n j S Rm m : ℕ), j + n = W →
    (∃ f g : ℕ → ℕ, S = packF R f ∧ Rm = packF R g ∧ ∀ t, t < R →
      ((f t : ℤ) = 64 + sumFrom u x t 0 j ∧ (g t : ℤ) = absFrom u t j (W - j))) →
    (∀ i, i < j → m.testBit i = decide (x i = -1)) → m < 2 ^ j →
    go R cP cN cA V n j S Rm m = true →
    ∃ v ∈ V, ∀ i, i < W → v.testBit i = decide (x i = -1) := by
  intro n
  induction n with
  | zero =>
    intro j S Rm m hj hrep hm1 hm2 hgo
    obtain ⟨f, g, hS, hRm, hrel⟩ := hrep
    have hF := node_facts R W hW u x hu hx hrow j (by omega) f g hrel
    have hchk : chk R S Rm = true := by
      rw [hS, hRm]
      exact (chk_iff R f g (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩)).2
        (fun t ht => ⟨(hF t ht).2.2.1, (hF t ht).2.2.2.1⟩)
    simp only [go, hchk, Bool.not_true, Bool.false_or] at hgo
    rw [List.any_eq_true] at hgo
    obtain ⟨v, hv, hvm⟩ := hgo
    have hvm' : v = m := by simpa using hvm
    exact ⟨v, hv, fun i hi => by rw [hvm']; exact hm1 i (by omega)⟩
  | succ n ih =>
    intro j S Rm m hj hrep hm1 hm2 hgo
    obtain ⟨f, g, hS, hRm, hrel⟩ := hrep
    have hjW : j < W := by omega
    have hF := node_facts R W hW u x hu hx hrow j (by omega) f g hrel
    have hchk : chk R S Rm = true := by
      rw [hS, hRm]
      exact (chk_iff R f g (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩)).2
        (fun t ht => ⟨(hF t ht).2.2.1, (hF t ht).2.2.2.1⟩)
    simp only [go, hchk, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hgo
    obtain ⟨hgoA, hgoB⟩ := hgo
    have hWj : W - j = n + 1 := by omega
    have hWj' : W - (j + 1) = n := by omega
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
    -- the new remaining weights
    have hgj : ∀ t, t < R → (g t : ℤ) = |u t j| + absFrom u t (j + 1) n := by
      intro t ht
      have h := (hrel t ht).2
      rw [hWj] at h
      simpa only [absFrom] using h
    have hnn : ∀ t, t < R → 0 ≤ absFrom u t (j + 1) n := by
      intro t ht
      exact (sum_bounds u x t n (j + 1) (fun k _ hk => hu t ht k (by omega))
        (fun k _ hk => hx k (by omega))).2.1
    have haj : ∀ t, t < R → (((if u t j = 0 then 0 else 1 : ℕ)) : ℤ) = |u t j| := by
      intro t ht
      rcases hu t ht j hjW with h | h | h <;> simp [h]
    have hAj : ∀ t, t < R → (if u t j = 0 then 0 else 1 : ℕ) ≤ g t := by
      intro t ht
      have e1 := haj t ht
      have e2 := hgj t ht
      have e3 := hnn t ht
      omega
    have hRm' : Rm - cA j = packF R (fun t => g t - (if u t j = 0 then 0 else 1)) := by
      rw [hRm, hA j hjW]
      exact packF_sub R g _ hAj
    have hgrel : ∀ t, t < R → (((g t - (if u t j = 0 then 0 else 1) : ℕ)) : ℤ) =
        absFrom u t (j + 1) (W - (j + 1)) := by
      intro t ht
      rw [hWj']
      have e1 := haj t ht
      have e2 := hgj t ht
      have e3 := hAj t ht
      omega
    rcases hx j hjW with hxj | hxj
    · -- x j = 1
      have hq : ∀ t, t < R → (if u t j = -1 then 1 else 0 : ℕ) ≤
          f t + (if u t j = 1 then 1 else 0) := by
        intro t ht
        have := (hF t ht).2.2.2.2
        split_ifs <;> omega
      have hS' : S + cP j - cN j = packF R (fun t => f t + (if u t j = 1 then 1 else 0) -
          (if u t j = -1 then 1 else 0)) := by
        rw [hS, hP j hjW, hN j hjW]
        exact upd_rep R f _ _ hq
      refine ih (j + 1) _ _ m (by omega) ⟨_, _, hS', hRm', ?_⟩ ?_ ?_ hgoA
      · intro t ht
        refine ⟨?_, hgrel t ht⟩
        have hf := (hrel t ht).1
        rw [sumFrom_succ0]
        rw [nat_upd _ _ _ (hq t ht)]
        rcases hu t ht j hjW with h | h | h <;> simp [h, hxj] <;> linarith
      · intro i hi
        by_cases hij : i = j
        · subst hij
          rw [Nat.testBit_lt_two_pow hm2]
          simp [hxj]
        · exact hm1 i (by omega)
      · omega
    · -- x j = -1
      have hq : ∀ t, t < R → (if u t j = 1 then 1 else 0 : ℕ) ≤
          f t + (if u t j = -1 then 1 else 0) := by
        intro t ht
        have := (hF t ht).2.2.2.2
        split_ifs <;> omega
      have hS' : S + cN j - cP j = packF R (fun t => f t + (if u t j = -1 then 1 else 0) -
          (if u t j = 1 then 1 else 0)) := by
        rw [hS, hP j hjW, hN j hjW]
        exact upd_rep R f _ _ hq
      refine ih (j + 1) _ _ (2 ^ j + m) (by omega) ⟨_, _, hS', hRm', ?_⟩ ?_ ?_ hgoB
      · intro t ht
        refine ⟨?_, hgrel t ht⟩
        have hf := (hrel t ht).1
        rw [sumFrom_succ0]
        rw [nat_upd _ _ _ (hq t ht)]
        rcases hu t ht j hjW with h | h | h <;> simp [h, hxj] <;> linarith
      · intro i hi
        by_cases hij : i = j
        · subst hij
          rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hm2]
          simp [hxj]
        · rw [Nat.testBit_two_pow_add_gt (by omega)]
          exact hm1 i (by omega)
      · omega
end Sound


/-! ### Connection with the arrays `P` -/

/-- Entry `(i, j)` of the array whose row `i` has mask `mp.getD i 0` (bit set: entry `-1`). -/
def eP (mp : List ℕ) (i j : ℕ) : ℤ := if (mp.getD i 0).testBit j then -1 else 1

/-- The array `P` with `nR` rows and `32` columns. -/
def PmM (nR : ℕ) (mp : List ℕ) : Matrix (Fin nR) (Fin 32) ℤ := Matrix.of fun i j => eP mp i j

/-- The pruning row `(P_i + s P_k)/2` for `q = (i, k, s)`. -/
def ufq (mp : List ℕ) (q : ℕ × ℕ × ℤ) (j : ℕ) : ℤ :=
  (eP mp q.1 j + q.2.2 * eP mp q.2.1 j) / 2

/-- Entry `k` of pruning row `t`. -/
def uOf (mp : List ℕ) (Q : List (ℕ × ℕ × ℤ)) (t k : ℕ) : ℤ := ufq mp (Q.getD t (0, 0, 0)) k

/-- The `±1` vector of a mask (bit set: entry `-1`). -/
def ofMaskV (v : ℕ) : Fin 32 → ℤ := fun i => if v.testBit i then -1 else 1

/-- The vectors of the list `V` of masks. -/
def Vset (V : List ℕ) : Set (Fin 32 → ℤ) := {y | ∃ v ∈ V, y = ofMaskV v}

/-- Extension of a vector on `Fin 32` to `ℕ`. -/
def xe (y : Fin 32 → ℤ) (k : ℕ) : ℤ := if h : k < 32 then y ⟨k, h⟩ else 1

theorem hPx (nR : ℕ) (mp : List ℕ) (y : Fin 32 → ℤ) (hz : PmM nR mp *ᵥ y = 0) (i : ℕ)
    (hi : i < nR) : ∑ k ∈ Finset.range 32, eP mp i k * xe y k = 0 := by
  have h := congrFun hz ⟨i, hi⟩
  calc ∑ k ∈ Finset.range 32, eP mp i k * xe y k
      = ∑ k : Fin 32, eP mp i k * xe y k := Finset.sum_range _
    _ = ∑ k : Fin 32, eP mp i k * y k :=
        Finset.sum_congr rfl (fun k _ => by simp [xe, k.isLt])
    _ = 0 := by simpa [Matrix.mulVec, dotProduct, PmM] using h

theorem rows_zero (nR : ℕ) (mp : List ℕ) (Q : List (ℕ × ℕ × ℤ))
    (hQi : ∀ t, t < Q.length → (Q.getD t (0, 0, 0)).1 < nR ∧ (Q.getD t (0, 0, 0)).2.1 < nR)
    (hQ2 : ∀ t, t < Q.length → ∀ k, k < 32 → 2 * uOf mp Q t k =
      eP mp (Q.getD t (0, 0, 0)).1 k + (Q.getD t (0, 0, 0)).2.2 * eP mp (Q.getD t (0, 0, 0)).2.1 k)
    (y : Fin 32 → ℤ) (hz : PmM nR mp *ᵥ y = 0) :
    ∀ t, t < Q.length → sumFrom (uOf mp Q) (xe y) t 0 32 = 0 := by
  intro t ht
  obtain ⟨hi1, hi2⟩ := hQi t ht
  have h1 := hPx nR mp y hz _ hi1
  have h2 := hPx nR mp y hz _ hi2
  rw [sumFrom_eq_sum]
  have h : 2 * ∑ k ∈ Finset.range 32, uOf mp Q t k * xe y k =
      ∑ k ∈ Finset.range 32, eP mp (Q.getD t (0, 0, 0)).1 k * xe y k +
        (Q.getD t (0, 0, 0)).2.2 * ∑ k ∈ Finset.range 32,
          eP mp (Q.getD t (0, 0, 0)).2.1 k * xe y k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have := hQ2 t ht k (Finset.mem_range.mp hk)
    linear_combination (xe y k) * this
  rw [h1, h2, mul_zero, add_zero] at h
  linarith

/-- The mask checker certifies completeness: every `±1` vector in the kernel of `P` is, up to
sign, one of the listed vectors. -/
theorem complete_of_go (nR : ℕ) (mp : List ℕ) (Q : List (ℕ × ℕ × ℤ)) (V : List ℕ)
    (cP cN cA : ℕ → ℕ) (S1 Rm1 : ℕ)
    (hQi : ∀ t, t < Q.length → (Q.getD t (0, 0, 0)).1 < nR ∧ (Q.getD t (0, 0, 0)).2.1 < nR)
    (hQ2 : ∀ t, t < Q.length → ∀ k, k < 32 → 2 * uOf mp Q t k =
      eP mp (Q.getD t (0, 0, 0)).1 k + (Q.getD t (0, 0, 0)).2.2 * eP mp (Q.getD t (0, 0, 0)).2.1 k)
    (hu : ∀ t, t < Q.length → ∀ k, k < 32 →
      uOf mp Q t k = 0 ∨ uOf mp Q t k = 1 ∨ uOf mp Q t k = -1)
    (hP : ∀ j, j < 32 → cP j = packF Q.length (fun t => if uOf mp Q t j = 1 then 1 else 0))
    (hN : ∀ j, j < 32 → cN j = packF Q.length (fun t => if uOf mp Q t j = -1 then 1 else 0))
    (hA : ∀ j, j < 32 → cA j = packF Q.length (fun t => if uOf mp Q t j = 0 then 0 else 1))
    (hS1 : S1 = packF Q.length (fun t => (64 + uOf mp Q t 0).toNat))
    (hR1 : Rm1 = packF Q.length (fun t => (absFrom (uOf mp Q) t 1 31).toNat))
    (hgo : go Q.length cP cN cA V 31 1 S1 Rm1 0 = true) :
    ∀ x : Fin 32 → ℤ, IsSignVec x → PmM nR mp *ᵥ x = 0 → x ∈ Vset V ∨ -x ∈ Vset V := by
  have core : ∀ y : Fin 32 → ℤ, IsSignVec y → PmM nR mp *ᵥ y = 0 → y 0 = 1 → y ∈ Vset V := by
    intro y hy hz h0
    have hx : ∀ k, k < 32 → xe y k = 1 ∨ xe y k = -1 := by
      intro k hk
      unfold xe
      rw [dif_pos hk]
      exact hy _
    have hx0 : xe y 0 = 1 := by
      unfold xe
      rw [dif_pos (by norm_num)]
      exact h0
    have hrow := rows_zero nR mp Q hQi hQ2 y hz
    have hnn : ∀ t, t < Q.length → 0 ≤ absFrom (uOf mp Q) t 1 31 := fun t ht =>
      (sum_bounds (uOf mp Q) (xe y) t 31 1 (fun k _ hk => hu t ht k (by omega))
        (fun k _ hk => hx k (by omega))).2.1
    have hrelinit : ∀ t, t < Q.length →
        (((fun t => (64 + uOf mp Q t 0).toNat) t : ℕ) : ℤ) = 64 + sumFrom (uOf mp Q) (xe y) t 0 1 ∧
        (((fun t => (absFrom (uOf mp Q) t 1 31).toNat) t : ℕ) : ℤ) =
          absFrom (uOf mp Q) t 1 (32 - 1) := by
      intro t ht
      have e1 : sumFrom (uOf mp Q) (xe y) t 0 1 = uOf mp Q t 0 := by
        simp [sumFrom, hx0]
      have e2 : (32 - 1 : ℕ) = 31 := rfl
      have hs := hu t ht 0 (by norm_num)
      refine ⟨?_, ?_⟩
      · show (((64 + uOf mp Q t 0).toNat : ℕ) : ℤ) = _
        rw [e1]
        have : 0 ≤ 64 + uOf mp Q t 0 := by omega
        exact Int.toNat_of_nonneg this
      · show (((absFrom (uOf mp Q) t 1 31).toNat : ℕ) : ℤ) = _
        rw [e2]
        exact Int.toNat_of_nonneg (hnn t ht)
    have hm1init : ∀ i, i < 1 → (0 : ℕ).testBit i = decide (xe y i = -1) := by
      intro i hi
      have : i = 0 := by omega
      subst this
      simp [hx0]
    obtain ⟨v, hv, hbits⟩ := go_sound Q.length 32 (by norm_num) (uOf mp Q) (xe y) hu hx hrow
      cP cN cA V hP hN hA 31 1 S1 Rm1 0 (by norm_num)
      ⟨fun t => (64 + uOf mp Q t 0).toNat, fun t => (absFrom (uOf mp Q) t 1 31).toNat,
        hS1, hR1, hrelinit⟩ hm1init (by norm_num) hgo
    refine ⟨v, hv, ?_⟩
    funext i
    have hb := hbits i.val i.isLt
    have hxi : xe y i.val = y i := by simp [xe, i.isLt]
    rw [hxi] at hb
    simp only [ofMaskV]
    rcases hy i with h | h
    · rw [h] at hb
      simp at hb
      simp [hb, h]
    · rw [h] at hb
      simp at hb
      simp [hb, h]
  intro x hx hz
  rcases hx 0 with h | h
  · exact Or.inl (core x hx hz h)
  · right
    refine core (-x) ?_ ?_ ?_
    · intro i
      rcases hx i with h' | h' <;> simp [h']
    · simp [Matrix.mulVec_neg, hz]
    · simp [h]

/-- Every listed vector is a `±1` vector in the kernel of `P`, given the kernel check. -/
theorem Vset_valid_of (nR : ℕ) (mp : List ℕ) (V : List ℕ)
    (h : ∀ v ∈ V, (∀ i : Fin 32, ofMaskV v i = 1 ∨ ofMaskV v i = -1) ∧
      PmM nR mp *ᵥ ofMaskV v = 0) : ∀ y ∈ Vset V, IsSignVec y ∧ PmM nR mp *ᵥ y = 0 := by
  rintro y ⟨v, hv, rfl⟩
  exact h v hv

end MaxDef.W32
-- round 3 probe: all five width-32 arrays
