module

public import ColoringChannels.ColoringTelescoping

/-!
# Coloring Channels — Module 6: Sharp Universal Constants & Small-`t` Block Bounds (`ColoringChannels/KappaBounds.lean`)

Proves **Main Theorem 2C** (`MainTheorem2C_Prop`) and exports the exact small-`t`
block-threshold bound `bSun_mul_zetaInt_gt_one_imp_M_b_lt_one` consumed by Module 8
(`ColoringChannels/LocalOptAndBlocks.lean` for `MainTheorem4B_Prop`):

1. **Monotone Bridge & Unified Analytic Tail (`kappa_analytic_tail`):**
   Monotonicity of `M_b t b ζ` in `ζ` transfers `MainTheorem2A` from exact `ζ_t^*` /
   `ζ_int(t, c)` to any upper bound `ζ ≤ q < 1`, and a single analytic tail lemma
   using `b = ⌈B / C⌉, k = b - 1` discharges all three infinite tails simultaneously
   (`t ≥ 30` real `1.461`, `t ≥ 55` integer `c ≥ 3` `1.473`, `t ≥ 50` standalone `c = 2` `1.542`).
2. **Real-Core Sharp Constants (`1.461` & `t ≥ 25` `-ln t`):**
   Pure-`ℕ` sound rational certificate for `t ∈ [3, 10]`, fixed `k = 2` window on
   `t ∈ [11, 29]`, analytic tail on `t ≥ 30`, and `k = ⌊1 + ln t⌋` for `t ≥ 25`.
3. **Integer-Core Sharp Constants (`1.473` for `c ≥ 3`, `1.542` for `c = 2`):**
   Pure-`ℕ` convexity-window checker for `c ≥ 3, t ∈ [3, 54]` (simultaneously certifying
   `M_{b_0}(t, ζ_0) < 1` whenever `b_0 ζ_0 > 1`), analytic tail for `t ≥ 55`, plus
   the sharp `t ζ_int(t, 2) < 2 (ln t - ln ln t + 1/2)` bound shrinking the `c = 2`
   finite table to `t ∈ [3, 27]` with a `k = 3` bridge on `[28, 49]` and tail on `t ≥ 50`.
-/

namespace ColoringChannels

@[expose] public section

open Finset
open scoped Classical

/-! ### 1. Monotonicity of `M_b`, Split-Shearer Bridges, and Elementary `log`/`exp` Bounds -/

section BridgesAndTails

/-- `M_b t b ζ` is monotone increasing in `ζ ∈ (0, 1)` for every `b ≥ 2`. -/
theorem M_b_mono_zeta {t b : ℕ} (hb : 2 ≤ b) {ζ₁ ζ₂ : ℝ}
    (hζ₁0 : 0 < ζ₁) (hle : ζ₁ ≤ ζ₂) (hζ₂1 : ζ₂ < 1) :
    M_b t b ζ₁ ≤ M_b t b ζ₂ := by
  have hb_not1 : ¬ b ≤ 1 := by omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hbm1_pos : (0 : ℝ) < (b : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have h1m1 : 0 < 1 - ζ₁ := by linarith
  have h1m2 : 0 < 1 - ζ₂ := by linarith
  unfold M_b
  simp only [hb_not1, ite_false]
  by_cases h1 : (b : ℝ) * ζ₁ ≤ 1 <;> by_cases h2 : (b : ℝ) * ζ₂ ≤ 1
  · simp only [h1, h2, ite_true]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle ht_nn) (le_of_lt hb_pos)
  · simp only [h1, h2, ite_true, ite_false]
    have hgt : 1 < (b : ℝ) * ζ₂ := lt_of_not_ge h2
    have hrat_ge1 : (1 : ℝ) ≤ ((b : ℝ) - 1) / ((b : ℝ) * (1 - ζ₂)) := by
      rw [one_le_div (mul_pos hb_pos h1m2)]; linarith
    have hpow_ge1 : (1 : ℝ) ≤ (((b : ℝ) - 1) / ((b : ℝ) * (1 - ζ₂))) ^ (b - 1) :=
      one_le_pow₀ hrat_ge1
    have hleft : (t : ℝ) * ζ₁ / (b : ℝ) ≤ (t : ℝ) / (b : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ hb_pos (pow_pos hb_pos 2)]
      have hmul : (b : ℝ) * ζ₁ * (b : ℝ) ≤ 1 * (b : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (le_of_lt hb_pos)
      nlinarith
    have hright : (t : ℝ) / (b : ℝ) ^ 2 ≤
        (t : ℝ) / (b : ℝ) ^ 2 * (((b : ℝ) - 1) / ((b : ℝ) * (1 - ζ₂))) ^ (b - 1) := by
      have htb_nn : 0 ≤ (t : ℝ) / (b : ℝ) ^ 2 := by positivity
      simpa using mul_le_mul_of_nonneg_left hpow_ge1 htb_nn
    exact le_trans hleft hright
  · exfalso
    have : (b : ℝ) * ζ₁ ≤ (b : ℝ) * ζ₂ := mul_le_mul_of_nonneg_left hle (le_of_lt hb_pos)
    exact h1 (le_trans this h2)
  · simp only [h1, h2, ite_false]
    have hrat_le : ((b : ℝ) - 1) / ((b : ℝ) * (1 - ζ₁)) ≤
        ((b : ℝ) - 1) / ((b : ℝ) * (1 - ζ₂)) :=
      div_le_div_of_nonneg_left (le_of_lt hbm1_pos) (mul_pos hb_pos h1m2)
        (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hb_pos))
    have hpow_le : (((b : ℝ) - 1) / ((b : ℝ) * (1 - ζ₁))) ^ (b - 1) ≤
        (((b : ℝ) - 1) / ((b : ℝ) * (1 - ζ₂))) ^ (b - 1) :=
      pow_le_pow_left₀ (by positivity) hrat_le (b - 1)
    exact mul_le_mul_of_nonneg_left hpow_le (by positivity)

/-- Monotone bridge from `MainTheorem2A` to any upper bound `zetaStarReal t ≤ q < 1`. -/
theorem realWeightGrowthRate_le_kappa_of_zeta_bound {t k : ℕ} (ht : 3 ≤ t) (hk1 : 1 ≤ k)
    (hkt : k ≤ t - 1) {c : ℝ} (hc : 0 < c) (W : RealWeightProfile t c) (hW : W.Valid)
    {q : ℝ} (hq_ge : zetaStarReal t ≤ q) (hq_lt1 : q < 1) :
    realWeightGrowthRate W ≤
      max (((1 - q) ^ (k - 1))⁻¹) (max (M_b t (k + 1) q) 1) * ThetaSunReal t c := by
  rcases ThetaSunReal_spec (by omega : 2 ≤ t) hc with ⟨_, _, hζ0, hζ1, hTh_gt, hinv, _, _⟩
  have hTh_pos : 0 < ThetaSunReal t c := lt_trans hc hTh_gt
  let ζ : ℝ := zetaStarReal t
  have hFtt : ∀ j : Fin t,
      F_b t t ((∑ J : Finset (Fin t), if j ∈ J ∧ k + 1 ≤ J.card then W.w J else 0) / c) ζ ≤ 1 := by
    intro j
    let xj : ℝ := ∑ J : Finset (Fin t), if j ∈ J ∧ k + 1 ≤ J.card then W.w J else 0
    have hxj0 : 0 ≤ xj := Finset.sum_nonneg (fun J _ => by split_ifs <;> [exact hW.2.1 J; exact le_rfl])
    have hxjc : xj ≤ c := by
      calc xj ≤ ∑ J : Finset (Fin t), if j ∈ J then W.w J else 0 := by
            refine Finset.sum_le_sum (fun J _ => ?_)
            by_cases hj : j ∈ J
            · simp only [hj, true_and, ite_true]; split_ifs <;> [exact le_rfl; exact hW.2.1 J]
            · simp [hj]
        _ = c := hW.2.2 j
    have hVII4 := (lemma_VII_4_real (by omega : 2 ≤ t) hc hxj0 hxjc).1
    have hden_pos : 0 < 1 - (1 - xj / c) * ζ := by
      have h0 : 0 ≤ xj / c := div_nonneg hxj0 (le_of_lt hc)
      have h1 : xj / c ≤ 1 := (div_le_one hc).mpr hxjc
      nlinarith
    unfold F_b
    rw [div_self (by exact_mod_cast (by omega : t ≠ 0)), one_mul, div_le_one (pow_pos hden_pos t)]
    have h1 : (xj / c) * ζ = xj * (ThetaSunReal t c)⁻¹ := by
      dsimp [ζ]; rw [hinv]; field_simp [ne_of_gt hc]
    have h2 : 1 - (1 - xj / c) * ζ = 1 - (c - xj) * (ThetaSunReal t c)⁻¹ := by
      dsimp [ζ]; rw [hinv]; field_simp [ne_of_gt hc]
    rw [h1, h2]; exact hVII4
  have h2A := (mainTheorem2A t k (by omega) hk1 hkt c hc W hW ζ hζ0 hζ1).2 hFtt
  have hcζ : c / ζ = ThetaSunReal t c := by
    have h1 : (ThetaSunReal t c)⁻¹ = ζ / c := hinv
    have h2 : (ζ / c)⁻¹ = c / ζ := inv_div ζ c
    rw [← h2, ← h1, inv_inv]
  rw [hcζ] at h2A
  have h1mq : 0 < 1 - q := by linarith
  have hpow_le : (1 - q) ^ (k - 1) ≤ (1 - ζ) ^ (k - 1) :=
    pow_le_pow_left₀ (le_of_lt h1mq) (by linarith) _
  have hinv_le : ((1 - ζ) ^ (k - 1))⁻¹ ≤ ((1 - q) ^ (k - 1))⁻¹ :=
    inv_anti₀ (pow_pos h1mq _) hpow_le
  have hMb_le : M_b t (k + 1) ζ ≤ M_b t (k + 1) q :=
    M_b_mono_zeta (by omega) hζ0 hq_ge hq_lt1
  have hmax_le : max (((1 - ζ) ^ (k - 1))⁻¹) (max (M_b t (k + 1) ζ) 1) ≤
      max (((1 - q) ^ (k - 1))⁻¹) (max (M_b t (k + 1) q) 1) :=
    max_le_max hinv_le (max_le_max hMb_le le_rfl)
  exact le_trans h2A (mul_le_mul_of_nonneg_right hmax_le (le_of_lt hTh_pos))

/-- Monotone bridge from `MainTheorem2A` to any upper bound `zetaInt t c ≤ q < 1`. -/
theorem ThetaMax_le_kappa_of_zetaInt_bound {t c k : ℕ} (ht : 3 ≤ t) (hc : 2 ≤ c)
    (hk1 : 1 ≤ k) (hkt : k ≤ t - 1) {q : ℝ} (hq_ge : zetaInt t c ≤ q) (hq_lt1 : q < 1) :
    ThetaMax t c ≤
      max (((1 - q) ^ (k - 1))⁻¹) (max (M_b t (k + 1) q) 1) * ThetaSun t c := by
  refine ThetaMax_le_of_forall_le (by omega) hc ?_
  intro q' P hP
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  rcases ThetaSun_spec (by omega : 2 ≤ t) hc with ⟨_, hTh_gt, _, _, _⟩
  have hTh_pos : 0 < ThetaSun t c := lt_trans hc_pos hTh_gt
  let ζ : ℝ := zetaInt t c
  have hζ0 : 0 < ζ := div_pos hc_pos hTh_pos
  have hζ1 : ζ < 1 := (div_lt_one hTh_pos).mpr hTh_gt
  rw [P.profileGrowthRate_eq_weightGrowthRate hP]
  let W : WeightProfile t c := P.toWeightProfile
  have hW : W.Valid := P.toWeightProfile_valid hP
  let WR : RealWeightProfile t (c : ℝ) := W.toReal
  have hWR : WR.Valid := W.toReal_valid hW
  have hFtt : ∀ j : Fin t,
      F_b t t ((∑ J : Finset (Fin t), if j ∈ J ∧ k + 1 ≤ J.card then WR.w J else 0) / (c : ℝ)) ζ ≤ 1 := by
    intro j
    let xj : ℕ := ∑ J : Finset (Fin t), if j ∈ J ∧ k + 1 ≤ J.card then W.w J else 0
    have hxj_le : xj ≤ c := by
      calc xj ≤ ∑ J : Finset (Fin t), if j ∈ J then W.w J else 0 := by
            refine Finset.sum_le_sum (fun J _ => ?_)
            by_cases hj : j ∈ J <;> simp [hj]
            split_ifs <;> omega
        _ = c := hW.2 j
    have hsum_cast : (∑ J : Finset (Fin t), if j ∈ J ∧ k + 1 ≤ J.card then WR.w J else 0) = (xj : ℝ) := by
      dsimp [xj, WR, WeightProfile.toReal]; push_cast
      refine Finset.sum_congr rfl (fun J _ => by split_ifs <;> simp)
    rw [hsum_cast]
    have hVII4 := (lemma_VII_4_int (by omega : 2 ≤ t) hc hxj_le).1
    have hden_pos : 0 < 1 - (1 - (xj : ℝ) / (c : ℝ)) * ζ := by
      have h0 : 0 ≤ (xj : ℝ) / (c : ℝ) := by positivity
      have h1 : (xj : ℝ) / (c : ℝ) ≤ 1 := (div_le_one hc_pos).mpr (by exact_mod_cast hxj_le)
      nlinarith
    unfold F_b
    rw [div_self (by exact_mod_cast (by omega : t ≠ 0)), one_mul, div_le_one (pow_pos hden_pos t)]
    have h1 : ((xj : ℝ) / (c : ℝ)) * ζ = (xj : ℝ) * (ThetaSun t c)⁻¹ := by
      dsimp [ζ, zetaInt]; field_simp [ne_of_gt hc_pos, ne_of_gt hTh_pos]
    have h2 : 1 - (1 - (xj : ℝ) / (c : ℝ)) * ζ = 1 - ((c : ℝ) - (xj : ℝ)) * (ThetaSun t c)⁻¹ := by
      dsimp [ζ, zetaInt]; field_simp [ne_of_gt hc_pos, ne_of_gt hTh_pos]
    rw [h1, h2]; exact hVII4
  have h2A := (mainTheorem2A t k (by omega) hk1 hkt (c : ℝ) hc_pos WR hWR ζ hζ0 hζ1).2 hFtt
  have hcζ : (c : ℝ) / ζ = ThetaSun t c := by
    dsimp [ζ, zetaInt]; field_simp [ne_of_gt hc_pos, ne_of_gt hTh_pos]
  rw [hcζ] at h2A
  have h1mq : 0 < 1 - q := by linarith
  have hinv_le : ((1 - ζ) ^ (k - 1))⁻¹ ≤ ((1 - q) ^ (k - 1))⁻¹ :=
    inv_anti₀ (pow_pos h1mq _) (pow_le_pow_left₀ (le_of_lt h1mq) (by linarith) _)
  have hMb_le : M_b t (k + 1) ζ ≤ M_b t (k + 1) q :=
    M_b_mono_zeta (by omega) hζ0 hq_ge hq_lt1
  have hmax_le : max (((1 - ζ) ^ (k - 1))⁻¹) (max (M_b t (k + 1) ζ) 1) ≤
      max (((1 - q) ^ (k - 1))⁻¹) (max (M_b t (k + 1) q) 1) :=
    max_le_max hinv_le (max_le_max hMb_le le_rfl)
  exact le_trans h2A (mul_le_mul_of_nonneg_right hmax_le (le_of_lt hTh_pos))

/-- Degree-5 Taylor upper bound for `Real.exp x` on `[0, 1]` from Mathlib's `Real.exp_bound`. -/
private lemma exp_le_poly5 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 100 := by
  have habs : |x| ≤ 1 := by rw [abs_of_nonneg hx0]; exact hx1
  have hb := Real.exp_bound habs (n := 5) (by omega)
  rw [abs_of_nonneg hx0, abs_le] at hb
  have hsum : ∑ m ∈ Finset.range 5, x ^ m / (m.factorial : ℝ) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have hcoef : ((Nat.succ 5 : ℕ) : ℝ) / ((Nat.factorial 5 : ℝ) * (5 : ℕ)) = 1 / 100 := by
    norm_num [Nat.factorial]
  rw [hsum, hcoef] at hb
  linarith

private lemma log_1461_ge : (379 / 1000 : ℝ) ≤ Real.log (1461 / 1000 : ℝ) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h := exp_le_poly5 (x := 379 / 1000) (by norm_num) (by norm_num)
  linarith [show (1 : ℝ) + 379 / 1000 + (379 / 1000) ^ 2 / 2 + (379 / 1000) ^ 3 / 6 +
      (379 / 1000) ^ 4 / 24 + (379 / 1000) ^ 5 / 100 ≤ 1461 / 1000 by norm_num]

private lemma log_1473_ge : (387 / 1000 : ℝ) ≤ Real.log (1473 / 1000 : ℝ) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h := exp_le_poly5 (x := 387 / 1000) (by norm_num) (by norm_num)
  linarith [show (1 : ℝ) + 387 / 1000 + (387 / 1000) ^ 2 / 2 + (387 / 1000) ^ 3 / 6 +
      (387 / 1000) ^ 4 / 24 + (387 / 1000) ^ 5 / 100 ≤ 1473 / 1000 by norm_num]

private lemma log_1542_ge : (433 / 1000 : ℝ) ≤ Real.log (1542 / 1000 : ℝ) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h := exp_le_poly5 (x := 433 / 1000) (by norm_num) (by norm_num)
  linarith [show (1 : ℝ) + 433 / 1000 + (433 / 1000) ^ 2 / 2 + (433 / 1000) ^ 3 / 6 +
      (433 / 1000) ^ 4 / 24 + (433 / 1000) ^ 5 / 100 ≤ 1542 / 1000 by norm_num]

private lemma exp_three_halves_gt : (448 / 100 : ℝ) < Real.exp (3 / 2 : ℝ) := by
  have he1 : (271828 / 100000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hsq : (448 / 100 : ℝ) ^ 2 < (Real.exp (3 / 2 : ℝ)) ^ 2 := by
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num,
      Real.exp_nat_mul]
    have hpow : (271828 / 100000 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    linarith [show (448 / 100 : ℝ) ^ 2 < (271828 / 100000 : ℝ) ^ 3 by norm_num]
  nlinarith [Real.exp_pos (3 / 2 : ℝ)]

private lemma exp_two_gt : (7388 / 1000 : ℝ) < Real.exp 2 := by
  have he1 : (271828 / 100000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  have hpow : (271828 / 100000 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
    pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
  linarith [show (7388 / 1000 : ℝ) < (271828 / 100000 : ℝ) ^ 2 by norm_num]

private lemma log_le_linear_sqrt {x a eLo : ℝ} (hx : 0 < x) (heLo0 : 0 < eLo)
    (heLo : eLo ≤ Real.exp a) :
    Real.log x ≤ 2 * (a - 1 + Real.sqrt x / eLo) := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 := Real.log_le_sub_one_of_pos (div_pos hs_pos (Real.exp_pos a))
  rw [Real.log_div (ne_of_gt hs_pos) (ne_of_gt (Real.exp_pos a)), Real.log_exp] at h1
  have hlogx : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [← Real.sq_sqrt (le_of_lt hx), Real.log_pow]; norm_num
  have hdiv : Real.sqrt x / Real.exp a ≤ Real.sqrt x / eLo :=
    div_le_div_of_nonneg_left (le_of_lt hs_pos) heLo0 heLo
  linarith

/-- Unified analytic tail lemma using `b = ⌈B / C⌉` and `k = b - 1`. -/
private lemma kappa_analytic_tail {t : ℕ} (ht : 3 ≤ t) {B C : ℝ}
    (hC1 : 1 < C) (hBC_ge : 2 ≤ B / C)
    (hquad : (B / C + 1) * B ≤ (t : ℝ))
    (hexp : (B / C - 1) * B ≤ Real.log C * ((t : ℝ) - B)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ t - 1 ∧
      B / (t : ℝ) < 1 ∧
      max (((1 - B / (t : ℝ)) ^ (k - 1))⁻¹) (max (M_b t (k + 1) (B / (t : ℝ))) 1) ≤ C := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hC0 : 0 < C := by linarith
  have hB0 : 0 < B := by
    have : 2 * C ≤ B := (le_div_iff₀ hC0).mp hBC_ge
    linarith
  have hBt_lt1 : B / (t : ℝ) < 1 := by
    rw [div_lt_one ht_pos]; nlinarith
  have h1mBt_pos : 0 < 1 - B / (t : ℝ) := by linarith
  let b : ℕ := Nat.ceil (B / C)
  have hb_ge2 : 2 ≤ b := by
    have : (2 : ℝ) ≤ (b : ℝ) := le_trans hBC_ge (Nat.le_ceil (B / C))
    exact_mod_cast this
  have hb_ge_BC : B / C ≤ (b : ℝ) := Nat.le_ceil (B / C)
  have hb_lt : (b : ℝ) < B / C + 1 := Nat.ceil_lt_add_one (by linarith)
  let k : ℕ := b - 1
  have hk1 : 1 ≤ k := by omega
  have hkb : k + 1 = b := by omega
  have hkt : k ≤ t - 1 := by
    have hB_ge2 : 2 ≤ B := by
      have := (le_div_iff₀ hC0).mp hBC_ge
      nlinarith
    have hb_le_t : (b : ℝ) < (t : ℝ) := by nlinarith
    have : b < t := by exact_mod_cast hb_le_t
    omega
  refine ⟨k, hk1, hkt, hBt_lt1, ?_⟩
  have hbz_le1 : ((k + 1 : ℕ) : ℝ) * (B / (t : ℝ)) ≤ 1 := by
    rw [hkb, ← mul_div_assoc, div_le_one ht_pos]
    exact le_trans (mul_le_mul_of_nonneg_right (le_of_lt hb_lt) (le_of_lt hB0)) hquad
  have hMb_le : M_b t (k + 1) (B / (t : ℝ)) ≤ C := by
    unfold M_b
    have hnot : ¬ k + 1 ≤ 1 := by omega
    simp only [hnot, hbz_le1, ite_false, ite_true]
    rw [hkb]
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hnum : (t : ℝ) * (B / (t : ℝ)) = B := mul_div_cancel₀ B (ne_of_gt ht_pos)
    rw [hnum, div_le_iff₀ hb_pos]
    have h1 := (div_le_iff₀ hC0).mp hb_ge_BC
    linarith
  have hkm1_le : ((k - 1 : ℕ) : ℝ) ≤ B / C - 1 := by
    have h1 : ((k - 1 : ℕ) : ℝ) = (b : ℝ) - 2 := by
      have : k - 1 = b - 2 := by omega
      rw [this, Nat.cast_sub hb_ge2]; norm_num
    linarith
  have hinv_le : ((1 - B / (t : ℝ)) ^ (k - 1))⁻¹ ≤ C := by
    have hneg_log : -Real.log (1 - B / (t : ℝ)) ≤ B / ((t : ℝ) - B) := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mBt_pos)
      rw [Real.log_inv] at h1
      have h2 : (1 - B / (t : ℝ))⁻¹ - 1 = B / ((t : ℝ) - B) := by
        have htB : (t : ℝ) - B ≠ 0 := by
          have : B < (t : ℝ) := (div_lt_one ht_pos).mp hBt_lt1
          linarith
        field_simp [ne_of_gt ht_pos, ne_of_gt h1mBt_pos, htB]
        ring
      linarith
    have hlog_pow : Real.log (((1 - B / (t : ℝ)) ^ (k - 1))⁻¹) ≤ Real.log C := by
      rw [Real.log_inv, Real.log_pow]
      have hnonneg : 0 ≤ -Real.log (1 - B / (t : ℝ)) :=
        neg_nonneg.mpr (Real.log_nonpos (le_of_lt h1mBt_pos) (by linarith [div_pos hB0 ht_pos]))
      have hstep1 : -(((k - 1 : ℕ) : ℝ) * Real.log (1 - B / (t : ℝ))) =
          ((k - 1 : ℕ) : ℝ) * (-Real.log (1 - B / (t : ℝ))) := by ring
      rw [hstep1]
      have hstep2 : ((k - 1 : ℕ) : ℝ) * (-Real.log (1 - B / (t : ℝ))) ≤
          (B / C - 1) * (B / ((t : ℝ) - B)) :=
        mul_le_mul hkm1_le hneg_log hnonneg (by linarith)
      have hstep3 : (B / C - 1) * (B / ((t : ℝ) - B)) ≤ Real.log C := by
        have htB : 0 < (t : ℝ) - B := by
          have : B < (t : ℝ) := (div_lt_one ht_pos).mp hBt_lt1
          linarith
        rw [← mul_div_assoc, div_le_iff₀ htB]
        exact hexp
      exact le_trans hstep2 hstep3
    have hpos_lhs : 0 < ((1 - B / (t : ℝ)) ^ (k - 1))⁻¹ := inv_pos.mpr (pow_pos h1mBt_pos _)
    exact (Real.log_le_log_iff hpos_lhs hC0).mp hlog_pow
  exact max_le hinv_le (max_le hMb_le (le_of_lt hC1))

end BridgesAndTails

/-! ### 2. Pure-`ℕ` Rational Checkers, Real-Core `1.461` & `t ≥ 25`, and Standalone `c = 2` (`1.542`) -/

section RealAndC2Bounds

/-- Pure-`ℕ` sound checker for `max (((1 - p/d)^(k-1))⁻¹) (max (M_b t (k+1) (p/d)) 1) ≤ cNum/1000`. -/
def checkKappaNat (t p d k cNum : ℕ) : Bool :=
  decide (3 ≤ t ∧ 0 < p ∧ p < d ∧ 1 ≤ k ∧ k ≤ t - 1 ∧
    1000 * d ^ (k - 1) ≤ cNum * (d - p) ^ (k - 1) ∧
    (if (k + 1) * p ≤ d then
      1000 * t * p ≤ cNum * (k + 1) * d
    else
      1000 * t * k ^ k * d ^ k ≤ cNum * (k + 1) ^ (k + 2) * (d - p) ^ k))

private lemma kappa_le_of_checkKappaNat {t p d k cNum : ℕ} (hcNum : 1000 ≤ cNum)
    (hchk : checkKappaNat t p d k cNum = true) :
    3 ≤ t ∧ 1 ≤ k ∧ k ≤ t - 1 ∧ 0 < (p : ℝ) / (d : ℝ) ∧ (p : ℝ) / (d : ℝ) < 1 ∧
    max (((1 - (p : ℝ) / (d : ℝ)) ^ (k - 1))⁻¹)
      (max (M_b t (k + 1) ((p : ℝ) / (d : ℝ))) 1) ≤ (cNum : ℝ) / 1000 := by
  unfold checkKappaNat at hchk
  rw [decide_eq_true_eq] at hchk
  rcases hchk with ⟨ht3, hp0, hpd, hk1, hkt, hinv_nat, hmb_nat⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  have hdp_pos : (0 : ℝ) < ((d - p : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - p)
  have hq0 : 0 < (p : ℝ) / (d : ℝ) := div_pos hp_pos hd_pos
  have hq1 : (p : ℝ) / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr (by exact_mod_cast hpd)
  have h1mq : 1 - (p : ℝ) / (d : ℝ) = ((d - p : ℕ) : ℝ) / (d : ℝ) := by
    rw [Nat.cast_sub (le_of_lt hpd)]; field_simp [ne_of_gt hd_pos]
  refine ⟨ht3, hk1, hkt, hq0, hq1, max_le ?_ (max_le ?_ ?_)⟩
  · rw [h1mq, div_pow, inv_div]
    rw [div_le_div_iff₀ (pow_pos hdp_pos _) (by norm_num : (0 : ℝ) < 1000)]
    have hcast : (1000 : ℝ) * (d : ℝ) ^ (k - 1) ≤ (cNum : ℝ) * ((d - p : ℕ) : ℝ) ^ (k - 1) := by
      exact_mod_cast hinv_nat
    linarith
  · unfold M_b
    have hnot : ¬ k + 1 ≤ 1 := by omega
    simp only [hnot, ite_false]
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
    by_cases hle : (k + 1) * p ≤ d
    · have hleR : ((k + 1 : ℕ) : ℝ) * ((p : ℝ) / (d : ℝ)) ≤ 1 := by
        rw [← mul_div_assoc, div_le_one hd_pos]; exact_mod_cast hle
      simp only [hleR, ite_true]
      simp only [hle, ite_true] at hmb_nat
      have hcast : (1000 : ℝ) * (t : ℝ) * (p : ℝ) ≤ (cNum : ℝ) * ((k + 1 : ℕ) : ℝ) * (d : ℝ) := by
        exact_mod_cast hmb_nat
      have hrew : (t : ℝ) * ((p : ℝ) / (d : ℝ)) / ((k + 1 : ℕ) : ℝ) =
          (t : ℝ) * (p : ℝ) / (((k + 1 : ℕ) : ℝ) * (d : ℝ)) := by ring
      rw [hrew, div_le_div_iff₀ (mul_pos hk1_pos hd_pos) (by norm_num : (0 : ℝ) < 1000)]
      linarith
    · have hgtR : ¬ ((k + 1 : ℕ) : ℝ) * ((p : ℝ) / (d : ℝ)) ≤ 1 := by
        rw [← mul_div_assoc, div_le_one hd_pos]
        exact fun h => hle (by exact_mod_cast h)
      simp only [hgtR, ite_false]
      simp only [hle, ite_false] at hmb_nat
      have hsub1 : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
      have hk_sub : k + 1 - 1 = k := by omega
      rw [hsub1, hk_sub, h1mq]
      have hrat : (k : ℝ) / (((k + 1 : ℕ) : ℝ) * (((d - p : ℕ) : ℝ) / (d : ℝ))) =
          ((k : ℝ) * (d : ℝ)) / (((k + 1 : ℕ) : ℝ) * ((d - p : ℕ) : ℝ)) := by
        field_simp [ne_of_gt hd_pos, ne_of_gt hk1_pos, ne_of_gt hdp_pos]
      rw [hrat, div_pow, mul_pow, mul_pow]
      have hden_pos : 0 < ((k + 1 : ℕ) : ℝ) ^ (k + 2) * ((d - p : ℕ) : ℝ) ^ k :=
        mul_pos (pow_pos hk1_pos _) (pow_pos hdp_pos _)
      have hrew : (t : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 *
          ((k : ℝ) ^ k * (d : ℝ) ^ k / (((k + 1 : ℕ) : ℝ) ^ k * ((d - p : ℕ) : ℝ) ^ k)) =
          ((t : ℝ) * (k : ℝ) ^ k * (d : ℝ) ^ k) /
            (((k + 1 : ℕ) : ℝ) ^ (k + 2) * ((d - p : ℕ) : ℝ) ^ k) := by
        have hpow : ((k + 1 : ℕ) : ℝ) ^ (k + 2) =
            ((k + 1 : ℕ) : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ k := by ring
        rw [hpow]; ring
      rw [hrew, div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 1000)]
      have hcast : (1000 : ℝ) * (t : ℝ) * (k : ℝ) ^ k * (d : ℝ) ^ k ≤
          (cNum : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (k + 2) * ((d - p : ℕ) : ℝ) ^ k := by
        exact_mod_cast hmb_nat
      linarith
  · rw [one_le_div (by norm_num : (0 : ℝ) < 1000)]; exact_mod_cast hcNum

private lemma zetaStarReal_le_of_nat {t p d : ℕ} (ht : 2 ≤ t) (hp0 : 0 < p) (hpd : p < d)
    (hnat : t * (t * (d - p)) ^ (t - 1) ≤ (t - 1) ^ (t - 1) * d ^ (t - 1)) :
    zetaStarReal t ≤ (p : ℝ) / (d : ℝ) := by
  rcases sunU_spec ht with ⟨hu1, hupow, _⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hu_pos : 0 < sunU t := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hdp_pos : (0 : ℝ) < ((d - p : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - p)
  have htm1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < t - 1)
  have hbase_le : sunU t ≤ ((t - 1 : ℕ) : ℝ) * (d : ℝ) / ((t : ℝ) * ((d - p : ℕ) : ℝ)) := by
    have hpow_le : (sunU t) ^ (t - 1) ≤
        (((t - 1 : ℕ) : ℝ) * (d : ℝ) / ((t : ℝ) * ((d - p : ℕ) : ℝ))) ^ (t - 1) := by
      rw [hupow, div_pow, mul_pow, le_div_iff₀ (pow_pos (mul_pos ht_pos hdp_pos) _)]
      exact_mod_cast hnat
    exact (pow_le_pow_iff_left₀ (le_of_lt hu_pos) (by positivity) (by omega : t - 1 ≠ 0)).mp hpow_le
  have hmul : (t : ℝ) * ((d - p : ℕ) : ℝ) * sunU t ≤ ((t - 1 : ℕ) : ℝ) * (d : ℝ) := by
    have h1 := (le_div_iff₀ (mul_pos ht_pos hdp_pos)).mp hbase_le
    linarith
  have hrew : zetaStarReal t = 1 - ((t - 1 : ℕ) : ℝ) / ((t : ℝ) * sunU t) := by
    unfold zetaStarReal
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
    field_simp [ne_of_gt ht_pos, ne_of_gt hu_pos]; ring
  rw [hrew]
  have hdiv : ((d - p : ℕ) : ℝ) / (d : ℝ) ≤ ((t - 1 : ℕ) : ℝ) / ((t : ℝ) * sunU t) := by
    rw [div_le_div_iff₀ hd_pos (mul_pos ht_pos hu_pos)]; linarith
  have h1mp : 1 - (p : ℝ) / (d : ℝ) = ((d - p : ℕ) : ℝ) / (d : ℝ) := by
    rw [Nat.cast_sub (le_of_lt hpd)]; field_simp [ne_of_gt hd_pos]
  linarith

def checkRealRow (r : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (t, p, d, k) := r
  checkKappaNat t p d k 1461 &&
  decide (t * (t * (d - p)) ^ (t - 1) ≤ (t - 1) ^ (t - 1) * d ^ (t - 1))

def realSmallTable : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (3, 77, 125, 1), (4, 66, 125, 1), (5, 233, 500, 1), (6, 209, 500, 1),
    (7, 381, 1000, 1), (8, 7, 20, 1), (9, 1623, 5000, 1), (10, 38, 125, 2) ]

private theorem realSmallTable_ok : realSmallTable.all checkRealRow = true := by decide

private lemma realSmallTable_cov :
    (List.range' 3 8).all (fun t => realSmallTable.any (fun r => decide (r.1 = t))) = true := by
  decide

private lemma real_kappa_small {t : ℕ} (ht3 : 3 ≤ t) (ht10 : t ≤ 10) {c : ℝ} (hc : 0 < c)
    (W : RealWeightProfile t c) (hW : W.Valid) :
    realWeightGrowthRate W ≤ (1461 / 1000 : ℝ) * ThetaSunReal t c := by
  have hmem_range : t ∈ List.range' 3 8 := List.mem_range'.mpr ⟨t - 3, by omega, by omega⟩
  have hany := List.all_eq_true.mp realSmallTable_cov t hmem_range
  rcases List.any_eq_true.mp hany with ⟨⟨t', p, d, k⟩, hmem, htEq⟩
  rw [decide_eq_true_eq] at htEq
  subst htEq
  have hrow := List.all_eq_true.mp realSmallTable_ok (t', p, d, k) hmem
  unfold checkRealRow at hrow
  rw [Bool.and_eq_true, decide_eq_true_eq] at hrow
  rcases kappa_le_of_checkKappaNat (by norm_num) hrow.1 with ⟨_, hk1, hkt, hq0, hq1, hkap⟩
  have hp0 : 0 < p := by
    have : 0 < (p : ℝ) := by
      have hd0 : 0 < (d : ℝ) := by
        by_contra h; push Not at h
        have hd_eq : (d : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg d)
        rw [hd_eq, div_zero] at hq0; exact lt_irrefl 0 hq0
      exact (div_pos_iff_of_pos_right hd0).mp hq0
    exact_mod_cast this
  have hpd : p < d := by
    have hd0 : 0 < (d : ℝ) := by
      by_contra h; push Not at h
      have hd_eq : (d : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg d)
      rw [hd_eq, div_zero] at hq0; exact lt_irrefl 0 hq0
    exact_mod_cast (div_lt_one hd0).mp hq1
  have hz_le := zetaStarReal_le_of_nat (by omega) hp0 hpd hrow.2
  have hbr := realWeightGrowthRate_le_kappa_of_zeta_bound ht3 hk1 hkt hc W hW hz_le hq1
  have hTh_pos : 0 < ThetaSunReal t' c := lt_trans hc (ThetaSunReal_spec (by omega) hc).2.2.2.2.1
  exact le_trans hbr (mul_le_mul_of_nonneg_right (by norm_num at hkap ⊢; exact hkap) (le_of_lt hTh_pos))

private lemma exp_five_halves_gt : (1218 / 100 : ℝ) < Real.exp (5 / 2 : ℝ) := by
  have he1 : (271828 / 100000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hsq : (1218 / 100 : ℝ) ^ 2 < (Real.exp (5 / 2 : ℝ)) ^ 2 := by
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (5 / 2 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num,
      Real.exp_nat_mul]
    have hpow : (271828 / 100000 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    linarith [show (1218 / 100 : ℝ) ^ 2 < (271828 / 100000 : ℝ) ^ 5 by norm_num]
  nlinarith [Real.exp_pos (5 / 2 : ℝ)]

private lemma exp_seven_halves_gt : (3311 / 100 : ℝ) < Real.exp (7 / 2 : ℝ) := by
  have he1 : (271828 / 100000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hsq : (3311 / 100 : ℝ) ^ 2 < (Real.exp (7 / 2 : ℝ)) ^ 2 := by
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (7 / 2 : ℝ) = ((7 : ℕ) : ℝ) * 1 by norm_num,
      Real.exp_nat_mul]
    have hpow : (271828 / 100000 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    linarith [show (3311 / 100 : ℝ) ^ 2 < (271828 / 100000 : ℝ) ^ 7 by norm_num]
  nlinarith [Real.exp_pos (7 / 2 : ℝ)]

private lemma real_kappa_mid {t : ℕ} (ht11 : 11 ≤ t) (ht29 : t ≤ 29) {c : ℝ} (hc : 0 < c)
    (W : RealWeightProfile t c) (hW : W.Valid) :
    realWeightGrowthRate W ≤ (1461 / 1000 : ℝ) * ThetaSunReal t c := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have ht11R : (11 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht11
  have ht29R : (t : ℝ) ≤ (29 : ℝ) := by exact_mod_cast ht29
  have hlog11_le : Real.log 11 ≤ 241 / 100 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 11) (Real.exp_pos (5 / 2)))
    rw [Real.log_div (by norm_num) (ne_of_gt (Real.exp_pos (5 / 2))), Real.log_exp] at h1
    have hdiv : (11 : ℝ) / Real.exp (5 / 2) ≤ 11 / (1218 / 100) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt exp_five_halves_gt)
    linarith
  have hlog29_le : Real.log 29 ≤ 338 / 100 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 29) (Real.exp_pos (7 / 2)))
    rw [Real.log_div (by norm_num) (ne_of_gt (Real.exp_pos (7 / 2))), Real.log_exp] at h1
    have hdiv : (29 : ℝ) / Real.exp (7 / 2) ≤ 29 / (3311 / 100) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt exp_seven_halves_gt)
    linarith
  have hlogt_le : Real.log (t : ℝ) ≤ 338 / 100 :=
    le_trans (Real.log_le_log ht_pos ht29R) hlog29_le
  have hratio_le : (1 + Real.log (t : ℝ)) / (t : ℝ) ≤ 341 / 1100 := by
    have hstep1 : (1 + Real.log (t : ℝ)) / (t : ℝ) ≤ (1 + Real.log 11) / 11 := by
      rw [div_le_div_iff₀ ht_pos (by norm_num : (0 : ℝ) < 11)]
      have hdiv := Real.log_le_sub_one_of_pos (div_pos ht_pos (by norm_num : (0 : ℝ) < 11))
      rw [Real.log_div (ne_of_gt ht_pos) (by norm_num)] at hdiv
      have hlog11_pos : 0 < Real.log 11 := Real.log_pos (by norm_num)
      nlinarith
    linarith
  set q : ℝ := (1 + Real.log (t : ℝ)) / (t : ℝ)
  have hq_ge : zetaStarReal t ≤ q := le_of_lt (lemma_D_1_zetaStarReal_lt (by omega))
  have hq_lt1 : q < 1 := by linarith
  have hbr := realWeightGrowthRate_le_kappa_of_zeta_bound (by omega) (k := 2) (by omega) (by omega) hc W hW hq_ge hq_lt1
  have h3q : ((2 + 1 : ℕ) : ℝ) * q ≤ 1 := by norm_num; linarith
  have hMb : M_b t 3 q ≤ 1461 / 1000 := by
    unfold M_b
    have h3q' : (3 : ℝ) * q ≤ 1 := by norm_num at h3q; exact h3q
    simp only [show ¬ (3 : ℕ) ≤ 1 by omega, ite_false, show ((3 : ℕ) : ℝ) * q ≤ 1 by norm_num; linarith, ite_true]
    have hnum : (t : ℝ) * q = 1 + Real.log (t : ℝ) := mul_div_cancel₀ _ (ne_of_gt ht_pos)
    rw [hnum]; norm_num; linarith
  have hinv : ((1 - q) ^ (2 - 1))⁻¹ ≤ 1461 / 1000 := by
    simp only [Nat.reduceSub, pow_one]
    rw [inv_le_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 1461 / 1000)]
    linarith
  have hmax : max (((1 - q) ^ (2 - 1))⁻¹) (max (M_b t (2 + 1) q) 1) ≤ 1461 / 1000 :=
    max_le hinv (max_le hMb (by norm_num))
  have hTh_pos : 0 < ThetaSunReal t c := lt_trans hc (ThetaSunReal_spec (by omega) hc).2.2.2.2.1
  exact le_trans hbr (mul_le_mul_of_nonneg_right hmax (le_of_lt hTh_pos))

private lemma real_kappa_tail {t : ℕ} (ht30 : 30 ≤ t) {c : ℝ} (hc : 0 < c)
    (W : RealWeightProfile t c) (hW : W.Valid) :
    realWeightGrowthRate W ≤ (1461 / 1000 : ℝ) * ThetaSunReal t c := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  set s : ℝ := Real.sqrt (t : ℝ)
  have hs_sq : s ^ 2 = (t : ℝ) := Real.sq_sqrt (le_of_lt ht_pos)
  have hs_ge : (547 / 100 : ℝ) ≤ s := by
    rw [Real.le_sqrt (by norm_num) (le_of_lt ht_pos)]
    have h30 : (30 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht30
    linarith
  let B : ℝ := 1 + Real.log (t : ℝ)
  have hlog_ge : (2 : ℝ) * (1461 / 1000 : ℝ) ≤ B := by
    have he2 : (7388 / 1000 : ℝ) < Real.exp 2 := exp_two_gt
    have ht_gt : Real.exp 2 < (t : ℝ) := by
      have h30 : (30 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht30
      have he2_lt : Real.exp 2 < 8 := by
        have he1 : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        have hpow : (Real.exp 1) ^ 2 < (272 / 100 : ℝ) ^ 2 :=
          pow_lt_pow_left₀ he1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
        linarith [show (272 / 100 : ℝ) ^ 2 < 8 by norm_num]
      linarith
    have hlog2 : 2 < Real.log (t : ℝ) := by
      have := (Real.lt_log_iff_exp_lt ht_pos).mpr ht_gt; exact this
    dsimp [B]; linarith
  have hBC_ge : 2 ≤ B / (1461 / 1000 : ℝ) := (le_div_iff₀ (by norm_num)).mpr hlog_ge
  have hB_le : B ≤ 2 + 2 * s / (448 / 100) := by
    have hlin := log_le_linear_sqrt ht_pos (by norm_num) (le_of_lt exp_three_halves_gt)
    dsimp [B]; linarith
  have hB_pos : 0 < B := by linarith
  have hquad : (B / (1461 / 1000 : ℝ) + 1) * B ≤ (t : ℝ) := by
    set Bu : ℝ := 2 + 2 * s / (448 / 100)
    have h1 : (B / (1461 / 1000 : ℝ) + 1) * B ≤ (Bu / (1461 / 1000 : ℝ) + 1) * Bu :=
      mul_le_mul (by linarith) hB_le (le_of_lt hB_pos) (by positivity)
    rw [← hs_sq]; dsimp [Bu] at h1; nlinarith
  have hexp : (B / (1461 / 1000 : ℝ) - 1) * B ≤
      Real.log (1461 / 1000 : ℝ) * ((t : ℝ) - B) := by
    set Bu : ℝ := 2 + 2 * s / (448 / 100)
    have htBu : 0 ≤ (t : ℝ) - Bu := by rw [← hs_sq]; dsimp [Bu]; nlinarith
    have h1 : (B / (1461 / 1000 : ℝ) - 1) * B ≤ (Bu / (1461 / 1000 : ℝ) - 1) * Bu :=
      mul_le_mul (by linarith) hB_le (le_of_lt hB_pos) (by dsimp [Bu]; linarith)
    have h2 : (Bu / (1461 / 1000 : ℝ) - 1) * Bu ≤ (379 / 1000 : ℝ) * ((t : ℝ) - Bu) := by
      rw [← hs_sq]; dsimp [Bu]; nlinarith
    have h3 : (379 / 1000 : ℝ) * ((t : ℝ) - Bu) ≤ Real.log (1461 / 1000 : ℝ) * ((t : ℝ) - B) :=
      mul_le_mul log_1461_ge (by linarith) htBu (le_trans (by norm_num) log_1461_ge)
    exact le_trans h1 (le_trans h2 h3)
  rcases kappa_analytic_tail (by omega) (by norm_num) hBC_ge hquad hexp with ⟨k, hk1, hkt, hBt1, hkap⟩
  have hq_ge : zetaStarReal t ≤ B / (t : ℝ) := le_of_lt (lemma_D_1_zetaStarReal_lt (by omega))
  have hbr := realWeightGrowthRate_le_kappa_of_zeta_bound (by omega) hk1 hkt hc W hW hq_ge hBt1
  have hTh_pos : 0 < ThetaSunReal t c := lt_trans hc (ThetaSunReal_spec (by omega) hc).2.2.2.2.1
  exact le_trans hbr (mul_le_mul_of_nonneg_right hkap (le_of_lt hTh_pos))

/-- Conjunct 3 of `MainTheorem2C_Prop`: `Θ(t, c) ≤ (1 - (1 + ln t)/t)^{-ln t} Θ_sun^R(t, c)` for `t ≥ 25`. -/
private lemma real_kappa_asymptotic_25 {t c : ℕ} (ht25 : 25 ≤ t) (hc : 2 ≤ c) :
    ThetaMax t c ≤
      (1 - (1 + Real.log (t : ℝ)) / (t : ℝ)) ^ (-Real.log (t : ℝ)) * ThetaSunReal t (c : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  set s : ℝ := Real.sqrt (t : ℝ)
  have hs_sq : s ^ 2 = (t : ℝ) := Real.sq_sqrt (le_of_lt ht_pos)
  have hs_ge5 : (5 : ℝ) ≤ s := by
    rw [Real.le_sqrt (by norm_num) (le_of_lt ht_pos)]
    exact_mod_cast ht25
  let B : ℝ := 1 + Real.log (t : ℝ)
  have hlog_ge2 : (2 : ℝ) ≤ Real.log (t : ℝ) := by
    have he2_lt : Real.exp 2 < 25 := by
      have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have hpow : (Real.exp 1) ^ 2 < 3 ^ 2 := pow_lt_pow_left₀ he1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
      linarith [show (3 : ℝ) ^ 2 < 25 by norm_num]
    exact le_of_lt ((Real.lt_log_iff_exp_lt ht_pos).mpr (lt_of_lt_of_le he2_lt (by exact_mod_cast ht25)))
  have hB_ge3 : 3 ≤ B := by dsimp [B]; linarith
  have hB_le : B ≤ 2 + 2 * s / (448 / 100) := by
    have hlin := log_le_linear_sqrt ht_pos (by norm_num) (le_of_lt exp_three_halves_gt)
    dsimp [B]; linarith
  have hquad : (B + 1) * B ≤ (t : ℝ) := by
    set Bu : ℝ := 2 + 2 * s / (448 / 100)
    have h1 : (B + 1) * B ≤ (Bu + 1) * Bu :=
      mul_le_mul (by linarith) hB_le (by linarith) (by dsimp [Bu]; linarith)
    rw [← hs_sq]; dsimp [Bu] at h1; nlinarith
  let k : ℕ := Nat.floor B
  have hk_ge3 : 3 ≤ k := Nat.le_floor hB_ge3
  have hk_le_B : (k : ℝ) ≤ B := Nat.floor_le (by linarith)
  have hB_lt_k1 : B < (k : ℝ) + 1 := Nat.lt_floor_add_one B
  have hkt : k ≤ t - 1 := by
    have : (k : ℝ) < (t : ℝ) := by nlinarith
    have : k < t := by exact_mod_cast this
    omega
  have hBt_lt1 : B / (t : ℝ) < 1 := by rw [div_lt_one ht_pos]; nlinarith
  have h1mBt_pos : 0 < 1 - B / (t : ℝ) := by linarith
  have h1mBt_le1 : 1 - B / (t : ℝ) ≤ 1 := by linarith [div_pos (by linarith : 0 < B) ht_pos]
  have hbz_le1 : ((k + 1 : ℕ) : ℝ) * (B / (t : ℝ)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one ht_pos]
    have h1 : ((k + 1 : ℕ) : ℝ) ≤ B + 1 := by push_cast; linarith
    exact le_trans (mul_le_mul_of_nonneg_right h1 (by linarith)) hquad
  have hMb_le1 : M_b t (k + 1) (B / (t : ℝ)) ≤ 1 := by
    unfold M_b
    simp only [show ¬ k + 1 ≤ 1 by omega, ite_false, hbz_le1, ite_true]
    have hnum : (t : ℝ) * (B / (t : ℝ)) = B := mul_div_cancel₀ B (ne_of_gt ht_pos)
    rw [hnum, div_le_one (by exact_mod_cast (by omega : 0 < k + 1))]
    push_cast; linarith
  have hinv_le : ((1 - B / (t : ℝ)) ^ (k - 1))⁻¹ ≤ (1 - B / (t : ℝ)) ^ (-Real.log (t : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (le_of_lt h1mBt_pos)]
    refine Real.rpow_le_rpow_of_exponent_ge h1mBt_pos h1mBt_le1 ?_
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hk1]; dsimp [B] at hk_le_B; linarith
  have hmax : max (((1 - B / (t : ℝ)) ^ (k - 1))⁻¹) (max (M_b t (k + 1) (B / (t : ℝ))) 1) ≤
      (1 - B / (t : ℝ)) ^ (-Real.log (t : ℝ)) := by
    rw [max_eq_right hMb_le1]
    have h1_le : 1 ≤ ((1 - B / (t : ℝ)) ^ (k - 1))⁻¹ :=
      (one_le_inv₀ (pow_pos h1mBt_pos _)).mpr (pow_le_one₀ (le_of_lt h1mBt_pos) h1mBt_le1)
    rw [max_eq_left h1_le]; exact hinv_le
  refine ThetaMax_le_of_forall_le (by omega) hc ?_
  intro q' P hP
  rw [P.profileGrowthRate_eq_weightGrowthRate hP]
  have hbr := realWeightGrowthRate_le_kappa_of_zeta_bound (by omega) (by omega) hkt hc_pos
    P.toWeightProfile.toReal (P.toWeightProfile.toReal_valid (P.toWeightProfile_valid hP))
    (le_of_lt (lemma_D_1_zetaStarReal_lt (by omega))) hBt_lt1
  have hTh_pos : 0 < ThetaSunReal t (c : ℝ) := lt_trans hc_pos (ThetaSunReal_spec (by omega) hc_pos).2.2.2.2.1
  exact le_trans hbr (mul_le_mul_of_nonneg_right hmax (le_of_lt hTh_pos))

/-! #### Standalone `c = 2` (`1.542`) via Sharp `2 (ln t - ln ln t + 1/2)` Bound & Table `t ∈ [3, 27]` -/

private lemma zetaInt_c2_le_of_nat {t p d : ℕ} (ht : 2 ≤ t) (hp0 : 0 < p) (hpd : p < d)
    (hnat : (2 * d - p) ^ t ≤ p * (2 * d) ^ (t - 1)) :
    zetaInt t 2 ≤ (p : ℝ) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  set z : ℝ := (p : ℝ) / (2 * (d : ℝ))
  have hz0 : 0 < z := div_pos hp_pos (by linarith)
  have hpoly : sunflowerPoly t 2 1 z ≤ 0 := by
    unfold sunflowerPoly
    have h1mz : 1 - ((2 : ℝ) - 1) * z = ((2 * d - p : ℕ) : ℝ) / (2 * (d : ℝ)) := by
      rw [Nat.cast_sub (by omega : p ≤ 2 * d)]; push_cast; dsimp [z]; field_simp [ne_of_gt hd_pos]; ring
    rw [h1mz, one_mul, div_pow, sub_nonpos]
    have hden_pos : 0 < (2 * (d : ℝ)) ^ t := pow_pos (by linarith) t
    rw [div_le_iff₀ hden_pos]
    have hpow : (2 * (d : ℝ)) ^ t = (2 * (d : ℝ)) * (2 * (d : ℝ)) ^ (t - 1) := by
      have hts : t = (t - 1) + 1 := by omega
      calc (2 * (d : ℝ)) ^ t = (2 * (d : ℝ)) ^ ((t - 1) + 1) := by rw [← hts]
        _ = (2 * (d : ℝ)) * (2 * (d : ℝ)) ^ (t - 1) := by rw [pow_succ, mul_comm]
    have hrhs : z * (2 * (d : ℝ)) ^ t = (p : ℝ) * (2 * (d : ℝ)) ^ (t - 1) := by
      rw [hpow]; dsimp [z]; field_simp [ne_of_gt hd_pos]
    rw [hrhs]
    have hcast : (((2 * d - p : ℕ) : ℝ)) ^ t ≤ (p : ℝ) * (2 * (d : ℝ)) ^ (t - 1) := by
      exact_mod_cast hnat
    exact hcast
  rcases sunflowerPoly_root_spec (t := t) (by omega) (by norm_num : (0 : ℝ) < 2)
    (x := 1) (by norm_num) (by norm_num) with ⟨hρ0, _, hρpos, _⟩
  have hρ_le : smallestPosRoot (sunflowerPoly t 2 1) ≤ z := by
    by_contra hlt
    push Not at hlt
    have hpos := hρpos z (le_of_lt hz0) hlt
    linarith
  have hth_ge : z⁻¹ ≤ thetaSun t 2 1 := inv_anti₀ hρ0 hρ_le
  have hTh_ge : z⁻¹ ≤ ThetaSun t 2 := by
    have h1 := (ThetaSun_spec ht (by omega : 2 ≤ 2)).2.2.2.1 1 (by omega)
    exact le_trans hth_ge (by simpa using h1)
  have hTh_pos : 0 < ThetaSun t 2 := lt_of_lt_of_le (inv_pos.mpr hz0) hTh_ge
  unfold zetaInt
  rw [div_le_div_iff₀ hTh_pos hd_pos]
  have hinv_eq : z⁻¹ = 2 * (d : ℝ) / (p : ℝ) := by dsimp [z]; rw [inv_div]
  rw [hinv_eq] at hTh_ge
  have hmul := mul_le_mul_of_nonneg_left hTh_ge (le_of_lt hp_pos)
  have hsimp : (p : ℝ) * (2 * (d : ℝ) / (p : ℝ)) = 2 * (d : ℝ) := mul_div_cancel₀ _ (ne_of_gt hp_pos)
  push_cast; linarith

def checkC2Row (r : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (t, p, d, k) := r
  checkKappaNat t p d k 1542 &&
  decide ((2 * d - p) ^ t ≤ p * (2 * d) ^ (t - 1))

def c2SmallTable : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (3, 159, 250, 1), (4, 69, 125, 1), (5, 123, 250, 1), (6, 111, 250, 1),
    (7, 51, 125, 1), (8, 19, 50, 1), (9, 1757, 5000, 2), (10, 3299, 10000, 2),
    (11, 39, 125, 2), (12, 37, 125, 2), (13, 71, 250, 2), (14, 67, 250, 2),
    (15, 13, 50, 2), (16, 31, 125, 2), (17, 6, 25, 2), (18, 57, 250, 2),
    (19, 11, 50, 2), (20, 27, 125, 2), (21, 26, 125, 2), (22, 1, 5, 2),
    (23, 49, 250, 2), (24, 47, 250, 2), (25, 23, 125, 3), (26, 9, 50, 3),
    (27, 22, 125, 3) ]

private theorem c2SmallTable_ok : c2SmallTable.all checkC2Row = true := by decide

private theorem c2SmallTable_cov :
    (List.range' 3 25).all (fun t => c2SmallTable.any (fun r => decide (r.1 = t))) = true := by
  decide

private lemma c2_kappa_small {t : ℕ} (ht3 : 3 ≤ t) (ht27 : t ≤ 27) :
    ThetaMax t 2 ≤ (1542 / 1000 : ℝ) * ThetaSun t 2 := by
  have hmem_range : t ∈ List.range' 3 25 := List.mem_range'.mpr ⟨t - 3, by omega, by omega⟩
  have hany := List.all_eq_true.mp c2SmallTable_cov t hmem_range
  rcases List.any_eq_true.mp hany with ⟨⟨t', p, d, k⟩, hmem, htEq⟩
  rw [decide_eq_true_eq] at htEq
  subst htEq
  have hrow := List.all_eq_true.mp c2SmallTable_ok (t', p, d, k) hmem
  unfold checkC2Row at hrow
  rw [Bool.and_eq_true, decide_eq_true_eq] at hrow
  rcases kappa_le_of_checkKappaNat (by norm_num) hrow.1 with ⟨_, hk1, hkt, hq0, hq1, hkap⟩
  have hd0 : (0 : ℝ) < (d : ℝ) := by
    by_contra h; push Not at h
    have hd_eq : (d : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg d)
    rw [hd_eq, div_zero] at hq0; exact lt_irrefl 0 hq0
  have hp0 : 0 < p := by exact_mod_cast (div_pos_iff_of_pos_right hd0).mp hq0
  have hpd : p < d := by exact_mod_cast (div_lt_one hd0).mp hq1
  have hz_le := zetaInt_c2_le_of_nat (by omega) hp0 hpd hrow.2
  have hbr := ThetaMax_le_kappa_of_zetaInt_bound ht3 le_rfl hk1 hkt hz_le hq1
  have hTh_pos : 0 < ThetaSun t' 2 := lt_trans (by norm_num) (ThetaSun_spec (by omega) le_rfl).2.1
  exact le_trans hbr (mul_le_mul_of_nonneg_right (by norm_num at hkap ⊢; exact hkap) (le_of_lt hTh_pos))

/-- Sharp universal bound `t * zetaInt t 2 < 2 * (ln t - ln ln t + 1/2)` for all `t ≥ 3`. -/
private lemma t_mul_zetaInt_c2_sharp {t : ℕ} (ht : 3 ≤ t) :
    (t : ℝ) * zetaInt t 2 < 2 * (Real.log (t : ℝ) - Real.log (Real.log (t : ℝ)) + 1 / 2) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  set L : ℝ := Real.log (t : ℝ)
  have hL_gt1 : 1 < L := by
    have he1 : Real.exp 1 < (t : ℝ) :=
      lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3))
        (by exact_mod_cast ht)
    exact (Real.lt_log_iff_exp_lt ht_pos).mpr he1
  have hL_pos : 0 < L := by linarith
  have hlogL_pos : 0 < Real.log L := Real.log_pos hL_gt1
  have hlogL_le : Real.log L ≤ L / Real.exp 1 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hL_pos (Real.exp_pos 1))
    rw [Real.log_div (ne_of_gt hL_pos) (ne_of_gt (Real.exp_pos 1)), Real.log_exp] at h1
    linarith
  set u : ℝ := L - Real.log L + 1 / 2
  have hu_ge : (1 - (Real.exp 1)⁻¹) * L ≤ u := by
    have h1 : (Real.exp 1)⁻¹ * L = L / Real.exp 1 := by ring
    dsimp [u]; linarith
  have he1_gt : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hu_pos : 0 < u := by
    have hinv_lt1 : (Real.exp 1)⁻¹ < 1 := (inv_lt_one₀ (Real.exp_pos 1)).mpr (by linarith)
    nlinarith
  have hu_lt_t : u < (t : ℝ) := by
    have hL_le : L ≤ (t : ℝ) - 1 := Real.log_le_sub_one_of_pos ht_pos
    dsimp [u]; linarith
  have hexp_half_gt : (1648 / 1000 : ℝ) < Real.exp (1 / 2 : ℝ) := by
    have hsq : (1648 / 1000 : ℝ) ^ 2 < (Real.exp (1 / 2 : ℝ)) ^ 2 := by
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num]
      linarith [show (1648 / 1000 : ℝ) ^ 2 < 2718 / 1000 by norm_num]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hcoef_gt1 : 1 < (1 - (Real.exp 1)⁻¹) * Real.exp (1 / 2 : ℝ) := by
    have hinv_eq : (Real.exp 1)⁻¹ * Real.exp (1 / 2 : ℝ) = (Real.exp (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add, ← Real.exp_neg]; congr 1; ring
    have hinv_lt : (Real.exp (1 / 2 : ℝ))⁻¹ < 1000 / 1648 := by
      rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
    linarith [show (1 - (Real.exp 1)⁻¹) * Real.exp (1 / 2 : ℝ) =
      Real.exp (1 / 2 : ℝ) - (Real.exp 1)⁻¹ * Real.exp (1 / 2 : ℝ) by ring]
  have hexp_u : Real.exp u = (t : ℝ) / L * Real.exp (1 / 2 : ℝ) := by
    dsimp [u]
    rw [Real.exp_add, Real.exp_sub, Real.exp_log ht_pos, Real.exp_log hL_pos]
  have hu_exp_gt : (t : ℝ) < u * Real.exp u := by
    rw [hexp_u]
    have hmul : (1 - (Real.exp 1)⁻¹) * L * ((t : ℝ) / L * Real.exp (1 / 2 : ℝ)) ≤
        u * ((t : ℝ) / L * Real.exp (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right hu_ge (by positivity)
    have hsimp : (1 - (Real.exp 1)⁻¹) * L * ((t : ℝ) / L * Real.exp (1 / 2 : ℝ)) =
        ((1 - (Real.exp 1)⁻¹) * Real.exp (1 / 2 : ℝ)) * (t : ℝ) := by
      field_simp [ne_of_gt hL_pos]
    rw [hsimp] at hmul
    nlinarith
  set z : ℝ := u / (t : ℝ)
  have hz0 : 0 < z := div_pos hu_pos ht_pos
  have hpoly_neg : sunflowerPoly t 2 1 z < 0 := by
    unfold sunflowerPoly
    have h1mz_nn : 0 ≤ 1 - z := by dsimp [z]; rw [sub_nonneg, div_le_one ht_pos]; exact le_of_lt hu_lt_t
    have hpow_le : (1 - z) ^ t ≤ Real.exp (-u) := by
      have h1 : 1 - z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
      calc (1 - z) ^ t ≤ (Real.exp (-z)) ^ t := pow_le_pow_left₀ h1mz_nn h1 t
        _ = Real.exp ((t : ℝ) * (-z)) := (Real.exp_nat_mul (-z) t).symm
        _ = Real.exp (-u) := by congr 1; dsimp [z]; field_simp [ne_of_gt ht_pos]
    have hexp_lt_z : Real.exp (-u) < z := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos u) hz0]
      dsimp [z]; rw [inv_div, div_lt_iff₀ hu_pos]; linarith
    have h21 : ((2 : ℝ) - 1) * z = z := by ring
    rw [h21, one_mul]; linarith
  rcases sunflowerPoly_root_spec (t := t) (by omega) (by norm_num : (0 : ℝ) < 2)
    (x := 1) (by norm_num) (by norm_num) with ⟨hρ0, hρzero, hρpos, _⟩
  have hρ_lt : smallestPosRoot (sunflowerPoly t 2 1) < z := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [← heq] at hρzero; linarith
    · linarith [hρpos z (le_of_lt hz0) hlt]
  have hth_gt : z⁻¹ < thetaSun t 2 1 := inv_strictAnti₀ hρ0 hρ_lt
  have hTh_gt : z⁻¹ < ThetaSun t 2 := by
    have h1 := (ThetaSun_spec (t := t) (c := 2) (by omega) le_rfl).2.2.2.1 1 (by omega)
    exact lt_of_lt_of_le hth_gt (by simpa using h1)
  have hTh_pos : 0 < ThetaSun t 2 := lt_trans (inv_pos.mpr hz0) hTh_gt
  unfold zetaInt
  have hinv_eq : z⁻¹ = (t : ℝ) / u := by dsimp [z]; rw [inv_div]
  rw [hinv_eq] at hTh_gt
  have h1 : (t : ℝ) < ThetaSun t 2 * u := by
    have := (div_lt_iff₀ hu_pos).mp hTh_gt; linarith
  have h2 : (t : ℝ) * ((2 : ℝ) / ThetaSun t 2) < 2 * u := by
    rw [← mul_div_assoc, div_lt_iff₀ hTh_pos]; linarith
  simpa using h2

private lemma log_sub_log_log_mono {x y : ℝ} (hx : Real.exp 1 < x) (hxy : x ≤ y) :
    Real.log x - Real.log (Real.log x) ≤ Real.log y - Real.log (Real.log y) := by
  have hx0 : 0 < x := lt_trans (Real.exp_pos 1) hx
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  have hLx1 : 1 < Real.log x := (Real.lt_log_iff_exp_lt hx0).mpr hx
  have hLx_pos : 0 < Real.log x := by linarith
  have hLy_ge : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
  have hLy_pos : 0 < Real.log y := lt_of_lt_of_le hLx_pos hLy_ge
  have h1 := Real.log_le_sub_one_of_pos (div_pos hLy_pos hLx_pos)
  rw [Real.log_div (ne_of_gt hLy_pos) (ne_of_gt hLx_pos)] at h1
  have h2 : Real.log y / Real.log x - 1 = (Real.log y - Real.log x) / Real.log x := by
    field_simp [ne_of_gt hLx_pos]
  have h3 : (Real.log y - Real.log x) / Real.log x ≤ Real.log y - Real.log x :=
    div_le_self (by linarith) (le_of_lt hLx1)
  linarith

private lemma c2_kappa_mid {t : ℕ} (ht28 : 28 ≤ t) (ht49 : t ≤ 49) :
    ThetaMax t 2 ≤ (1542 / 1000 : ℝ) * ThetaSun t 2 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have ht28R : (28 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht28
  have ht49R : (t : ℝ) ≤ (49 : ℝ) := by exact_mod_cast ht49
  have he1_lt : Real.exp 1 < 2718282 / 1000000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog28_ge : (333 / 100 : ℝ) ≤ Real.log 28 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have he3 : Real.exp 3 < (2718282 / 1000000 : ℝ) ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he1_lt (le_of_lt (Real.exp_pos 1)) (by norm_num)
    have he33 := exp_le_poly5 (x := 33 / 100) (by norm_num) (by norm_num)
    rw [show (333 / 100 : ℝ) = 3 + 33 / 100 by norm_num, Real.exp_add]
    have hnum : (2718282 / 1000000 : ℝ) ^ 3 * (1 + 33 / 100 + (33 / 100) ^ 2 / 2 +
        (33 / 100) ^ 3 / 6 + (33 / 100) ^ 4 / 24 + (33 / 100) ^ 5 / 100) ≤ 28 := by norm_num
    nlinarith [Real.exp_pos (33 / 100 : ℝ)]
  have hlog28_le : Real.log 28 ≤ 335 / 100 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 28) (Real.exp_pos (7 / 2)))
    rw [Real.log_div (by norm_num) (ne_of_gt (Real.exp_pos (7 / 2))), Real.log_exp] at h1
    have hdiv : (28 : ℝ) / Real.exp (7 / 2) ≤ 28 / (3311 / 100) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt exp_seven_halves_gt)
    linarith
  have hloglog28_ge : (120 / 100 : ℝ) ≤ Real.log (Real.log 28) := by
    refine le_trans ?_ (Real.log_le_log (by norm_num) hlog28_ge)
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have he20 := exp_le_poly5 (x := 20 / 100) (by norm_num) (by norm_num)
    rw [show (120 / 100 : ℝ) = 1 + 20 / 100 by norm_num, Real.exp_add]
    have hnum : (2718282 / 1000000 : ℝ) * (1 + 20 / 100 + (20 / 100) ^ 2 / 2 +
        (20 / 100) ^ 3 / 6 + (20 / 100) ^ 4 / 24 + (20 / 100) ^ 5 / 100) ≤ 333 / 100 := by norm_num
    nlinarith [Real.exp_pos (20 / 100 : ℝ)]
  have hlog49_ge : (388 / 100 : ℝ) ≤ Real.log 49 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have he4 : Real.exp 4 < (2718282 / 1000000 : ℝ) ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he1_lt (le_of_lt (Real.exp_pos 1)) (by norm_num)
    have hden : (112 / 100 : ℝ) ≤ Real.exp (12 / 100) := by linarith [Real.add_one_le_exp (12 / 100 : ℝ)]
    rw [show (388 / 100 : ℝ) = 4 - 12 / 100 by norm_num, Real.exp_sub, div_le_iff₀ (Real.exp_pos _)]
    have hnum : (2718282 / 1000000 : ℝ) ^ 4 ≤ 49 * (112 / 100) := by norm_num
    nlinarith
  have hlog49_le : Real.log 49 ≤ 390 / 100 := by
    have he4_gt : (5459 / 100 : ℝ) < Real.exp 4 := by
      have he1 : (271828 / 100000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have hpow : (271828 / 100000 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      linarith [show (5459 / 100 : ℝ) < (271828 / 100000 : ℝ) ^ 4 by norm_num]
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 49) (Real.exp_pos 4))
    rw [Real.log_div (by norm_num) (ne_of_gt (Real.exp_pos 4)), Real.log_exp] at h1
    have hdiv : (49 : ℝ) / Real.exp 4 ≤ 49 / (5459 / 100) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt he4_gt)
    linarith
  have hloglog49_ge : (135 / 100 : ℝ) ≤ Real.log (Real.log 49) := by
    refine le_trans ?_ (Real.log_le_log (by norm_num) hlog49_ge)
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have he35 := exp_le_poly5 (x := 35 / 100) (by norm_num) (by norm_num)
    rw [show (135 / 100 : ℝ) = 1 + 35 / 100 by norm_num, Real.exp_add]
    have hnum : (2718282 / 1000000 : ℝ) * (1 + 35 / 100 + (35 / 100) ^ 2 / 2 +
        (35 / 100) ^ 3 / 6 + (35 / 100) ^ 4 / 24 + (35 / 100) ^ 5 / 100) ≤ 388 / 100 := by norm_num
    nlinarith [Real.exp_pos (35 / 100 : ℝ)]
  set B : ℝ := 2 * (Real.log (t : ℝ) - Real.log (Real.log (t : ℝ)) + 1 / 2)
  have hB_le : B ≤ 610 / 100 := by
    have hmono := log_sub_log_log_mono (lt_of_lt_of_le he1_lt (by linarith)) ht49R
    dsimp [B]; linarith
  have hBt_le : B / (t : ℝ) ≤ 53 / 280 := by
    have hloglogt : Real.log (Real.log 28) ≤ Real.log (Real.log (t : ℝ)) :=
      Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) ht28R)
    have hlogt_div := Real.log_le_sub_one_of_pos (div_pos ht_pos (by norm_num : (0 : ℝ) < 28))
    rw [Real.log_div (ne_of_gt ht_pos) (by norm_num)] at hlogt_div
    rw [div_le_iff₀ ht_pos]; dsimp [B]; nlinarith
  set q : ℝ := B / (t : ℝ)
  have hq_ge : zetaInt t 2 ≤ q := by
    have hsh := t_mul_zetaInt_c2_sharp (by omega : 3 ≤ t)
    dsimp [q]; rw [le_div_iff₀ ht_pos]; dsimp [B]; linarith
  have hq_lt1 : q < 1 := by linarith
  have hbr := ThetaMax_le_kappa_of_zetaInt_bound (by omega) le_rfl (k := 3) (by omega) (by omega) hq_ge hq_lt1
  have hMb : M_b t 4 q ≤ 1542 / 1000 := by
    unfold M_b
    simp only [show ¬ (4 : ℕ) ≤ 1 by omega, ite_false, show ((4 : ℕ) : ℝ) * q ≤ 1 by norm_num; linarith, ite_true]
    have hnum : (t : ℝ) * q = B := mul_div_cancel₀ B (ne_of_gt ht_pos)
    rw [hnum]; norm_num; linarith
  have hinv : ((1 - q) ^ (3 - 1))⁻¹ ≤ 1542 / 1000 := by
    simp only [Nat.reduceSub]
    rw [inv_le_comm₀ (pow_pos (by linarith) 2) (by norm_num : (0 : ℝ) < 1542 / 1000)]
    nlinarith
  have hmax : max (((1 - q) ^ (3 - 1))⁻¹) (max (M_b t (3 + 1) q) 1) ≤ 1542 / 1000 :=
    max_le hinv (max_le hMb (by norm_num))
  have hTh_pos : 0 < ThetaSun t 2 := lt_trans (by norm_num) (ThetaSun_spec (by omega) le_rfl).2.1
  exact le_trans hbr (mul_le_mul_of_nonneg_right hmax (le_of_lt hTh_pos))

private lemma c2_kappa_tail {t : ℕ} (ht50 : 50 ≤ t) :
    ThetaMax t 2 ≤ (1542 / 1000 : ℝ) * ThetaSun t 2 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have ht50R : (50 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht50
  set s : ℝ := Real.sqrt (t : ℝ)
  have hs_sq : s ^ 2 = (t : ℝ) := Real.sq_sqrt (le_of_lt ht_pos)
  have hs_ge : (707 / 100 : ℝ) ≤ s := by
    rw [Real.le_sqrt (by norm_num) (le_of_lt ht_pos)]; linarith
  have he1_lt : Real.exp 1 < 2718282 / 1000000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog50_ge : (390 / 100 : ℝ) ≤ Real.log 50 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have he4 : Real.exp 4 < (2718282 / 1000000 : ℝ) ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he1_lt (le_of_lt (Real.exp_pos 1)) (by norm_num)
    have hden : (110 / 100 : ℝ) ≤ Real.exp (10 / 100) := by linarith [Real.add_one_le_exp (10 / 100 : ℝ)]
    rw [show (390 / 100 : ℝ) = 4 - 10 / 100 by norm_num, Real.exp_sub, div_le_iff₀ (Real.exp_pos _)]
    have hnum : (2718282 / 1000000 : ℝ) ^ 4 ≤ 50 * (110 / 100) := by norm_num
    nlinarith
  have hloglog50_ge : (136 / 100 : ℝ) ≤ Real.log (Real.log 50) := by
    refine le_trans ?_ (Real.log_le_log (by norm_num) hlog50_ge)
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have he36 := exp_le_poly5 (x := 36 / 100) (by norm_num) (by norm_num)
    rw [show (136 / 100 : ℝ) = 1 + 36 / 100 by norm_num, Real.exp_add]
    have hnum : (2718282 / 1000000 : ℝ) * (1 + 36 / 100 + (36 / 100) ^ 2 / 2 +
        (36 / 100) ^ 3 / 6 + (36 / 100) ^ 4 / 24 + (36 / 100) ^ 5 / 100) ≤ 390 / 100 := by norm_num
    nlinarith [Real.exp_pos (36 / 100 : ℝ)]
  let B : ℝ := 2 * (Real.log (t : ℝ) - Real.log (Real.log (t : ℝ)) + 1 / 2)
  have hloglogt_ge : (136 / 100 : ℝ) ≤ Real.log (Real.log (t : ℝ)) :=
    le_trans hloglog50_ge (Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) ht50R))
  have hB_ge : (2 : ℝ) * (1542 / 1000 : ℝ) ≤ B := by
    have hmono := log_sub_log_log_mono (lt_of_lt_of_le he1_lt (by linarith)) ht50R
    have hlog50_le : Real.log 50 ≤ 4 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he4_gt : (54 : ℝ) < Real.exp 4 := by
        have he1 : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        have hpow : (2718 / 1000 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
        linarith [show (54 : ℝ) < (2718 / 1000 : ℝ) ^ 4 by norm_num]
      linarith
    have hloglog50_le : Real.log (Real.log 50) ≤ 14 / 10 := by
      refine le_trans (Real.log_le_log (by linarith) hlog50_le) ?_
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he14 : (4 : ℝ) < Real.exp (14 / 10) := by
        have he1 : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have hq : (1 + (4 / 10 : ℝ) + (4 / 10 : ℝ) ^ 2 / 2) ≤ Real.exp (4 / 10) := by
          have := Real.sum_le_exp_of_nonneg (x := 4 / 10) (by norm_num) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        rw [show (14 / 10 : ℝ) = 1 + 4 / 10 by norm_num, Real.exp_add]
        nlinarith [Real.exp_pos (4 / 10 : ℝ)]
      linarith
    dsimp [B]; linarith
  have hBC_ge : 2 ≤ B / (1542 / 1000 : ℝ) := (le_div_iff₀ (by norm_num)).mpr hB_ge
  have hB_le : B ≤ 228 / 100 + 4 * s / (7388 / 1000) := by
    have hlin := log_le_linear_sqrt ht_pos (by norm_num) (le_of_lt exp_two_gt)
    dsimp [B]; linarith
  have hB_pos : 0 < B := by linarith
  have hquad : (B / (1542 / 1000 : ℝ) + 1) * B ≤ (t : ℝ) := by
    set Bu : ℝ := 228 / 100 + 4 * s / (7388 / 1000)
    have h1 : (B / (1542 / 1000 : ℝ) + 1) * B ≤ (Bu / (1542 / 1000 : ℝ) + 1) * Bu :=
      mul_le_mul (by linarith) hB_le (le_of_lt hB_pos) (by dsimp [Bu]; linarith)
    rw [← hs_sq]; dsimp [Bu] at h1; nlinarith
  have hexp : (B / (1542 / 1000 : ℝ) - 1) * B ≤
      Real.log (1542 / 1000 : ℝ) * ((t : ℝ) - B) := by
    set Bu : ℝ := 228 / 100 + 4 * s / (7388 / 1000)
    have htBu : 0 ≤ (t : ℝ) - Bu := by rw [← hs_sq]; dsimp [Bu]; nlinarith
    have h1 : (B / (1542 / 1000 : ℝ) - 1) * B ≤ (Bu / (1542 / 1000 : ℝ) - 1) * Bu :=
      mul_le_mul (by linarith) hB_le (le_of_lt hB_pos) (by dsimp [Bu]; linarith)
    have h2 : (Bu / (1542 / 1000 : ℝ) - 1) * Bu ≤ (433 / 1000 : ℝ) * ((t : ℝ) - Bu) := by
      rw [← hs_sq]; dsimp [Bu]; nlinarith
    have h3 : (433 / 1000 : ℝ) * ((t : ℝ) - Bu) ≤ Real.log (1542 / 1000 : ℝ) * ((t : ℝ) - B) :=
      mul_le_mul log_1542_ge (by linarith) htBu (le_trans (by norm_num) log_1542_ge)
    exact le_trans h1 (le_trans h2 h3)
  rcases kappa_analytic_tail (by omega) (by norm_num) hBC_ge hquad hexp with ⟨k, hk1, hkt, hBt1, hkap⟩
  have hq_ge : zetaInt t 2 ≤ B / (t : ℝ) := by
    rw [le_div_iff₀ ht_pos]
    have hsh := t_mul_zetaInt_c2_sharp (t := t) (by omega)
    dsimp [B]; linarith
  have hbr := ThetaMax_le_kappa_of_zetaInt_bound (by omega) (le_rfl : 2 ≤ 2) hk1 hkt hq_ge hBt1
  have hTh_pos : 0 < ThetaSun t 2 := lt_trans (by norm_num) (ThetaSun_spec (t := t) (c := 2) (by omega) le_rfl).2.1
  exact le_trans hbr (mul_le_mul_of_nonneg_right hkap (le_of_lt hTh_pos))

end RealAndC2Bounds

/-! ### 3. Integer `c ≥ 3` (`1.473`), `MainTheorem2C_Prop`, and Module 8 Block Export -/

section C3AndAssembly

/-- Elementary convexity of `y ↦ y ^ t` on `[0, ∞)` without extra convexity imports. -/
private lemma pow_convex_comb (t : ℕ) {u v lam : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    ((1 - lam) * u + lam * v) ^ t ≤ (1 - lam) * u ^ t + lam * v ^ t := by
  induction t with
  | zero => simp
  | succ k ih =>
    have hcomb_nn : 0 ≤ (1 - lam) * u + lam * v := by nlinarith
    have hstep1 : ((1 - lam) * u + lam * v) ^ (k + 1) ≤
        ((1 - lam) * u + lam * v) * ((1 - lam) * u ^ k + lam * v ^ k) := by
      rw [pow_succ, mul_comm _ ((1 - lam) * u + lam * v)]
      exact mul_le_mul_of_nonneg_left ih hcomb_nn
    have hcheb : 0 ≤ (u - v) * (u ^ k - v ^ k) := by
      rcases le_total u v with huv | hvu
      · have hpk : u ^ k ≤ v ^ k := pow_le_pow_left₀ hu huv k
        nlinarith
      · have hpk : v ^ k ≤ u ^ k := pow_le_pow_left₀ hv hvu k
        nlinarith
    have hdiff : ((1 - lam) * u ^ (k + 1) + lam * v ^ (k + 1)) -
        ((1 - lam) * u + lam * v) * ((1 - lam) * u ^ k + lam * v ^ k) =
        lam * (1 - lam) * ((u - v) * (u ^ k - v ^ k)) := by ring
    have hnn : 0 ≤ lam * (1 - lam) * ((u - v) * (u ^ k - v ^ k)) :=
      mul_nonneg (mul_nonneg hlam0 (by linarith)) hcheb
    linarith

private lemma phi_le_zero_of_endpoints {t : ℕ} {q α₁ α α₂ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hα₁0 : 0 ≤ α₁) (h1 : α₁ ≤ α) (h2 : α ≤ α₂) (_hα₂1 : α₂ ≤ 1)
    (hφ1 : (1 - (1 - α₁) * q) ^ t - α₁ * q ≤ 0)
    (hφ2 : (1 - (1 - α₂) * q) ^ t - α₂ * q ≤ 0) :
    (1 - (1 - α) * q) ^ t - α * q ≤ 0 := by
  rcases eq_or_lt_of_le (le_trans h1 h2) with heq | hlt
  · have hαeq : α = α₁ := le_antisymm (heq ▸ h2) h1
    rw [hαeq]; exact hφ1
  · set lam : ℝ := (α - α₁) / (α₂ - α₁)
    have hden : 0 < α₂ - α₁ := sub_pos.mpr hlt
    have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr h1) (le_of_lt hden)
    have hlam1 : lam ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hα_eq : α = (1 - lam) * α₁ + lam * α₂ := by dsimp [lam]; field_simp [ne_of_gt hden]; ring
    set u : ℝ := 1 - (1 - α₁) * q
    set v : ℝ := 1 - (1 - α₂) * q
    have hu : 0 ≤ u := by dsimp [u]; nlinarith
    have hv : 0 ≤ v := by dsimp [v]; nlinarith
    have hlin : 1 - (1 - α) * q = (1 - lam) * u + lam * v := by rw [hα_eq]; dsimp [u, v]; ring
    rw [hlin]
    have hconv := pow_convex_comb t hu hv hlam0 hlam1
    rw [hα_eq]
    nlinarith

def checkPhiNat (t p d a m : ℕ) : Bool :=
  decide (0 < a ∧ a < m ∧ 0 < p ∧ p < d ∧ (d * m - (m - a) * p) ^ t ≤ a * p * (d * m) ^ (t - 1))

private lemma phi_le_zero_of_checkPhiNat {t p d a m : ℕ} (ht : 1 ≤ t)
    (hchk : checkPhiNat t p d a m = true) :
    (1 - (1 - (a : ℝ) / (m : ℝ)) * ((p : ℝ) / (d : ℝ))) ^ t -
      ((a : ℝ) / (m : ℝ)) * ((p : ℝ) / (d : ℝ)) ≤ 0 := by
  unfold checkPhiNat at hchk
  rw [decide_eq_true_eq] at hchk
  rcases hchk with ⟨ha0, ham, hp0, hpd, hnat⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hdm_pos : (0 : ℝ) < (d : ℝ) * (m : ℝ) := mul_pos hd_pos hm_pos
  have hsub_le : (m - a) * p ≤ d * m := by
    have h1 : m - a ≤ m := Nat.sub_le m a
    have h2 : p ≤ d := le_of_lt hpd
    nlinarith
  have hbase : 1 - (1 - (a : ℝ) / (m : ℝ)) * ((p : ℝ) / (d : ℝ)) =
      (((d * m - (m - a) * p : ℕ) : ℝ)) / ((d : ℝ) * (m : ℝ)) := by
    rw [Nat.cast_sub hsub_le, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (le_of_lt ham)]
    field_simp [ne_of_gt hm_pos, ne_of_gt hd_pos]
  rw [hbase, div_pow, sub_nonpos, div_le_iff₀ (pow_pos hdm_pos t)]
  have hpow : ((d : ℝ) * (m : ℝ)) ^ t = ((d : ℝ) * (m : ℝ)) * ((d : ℝ) * (m : ℝ)) ^ (t - 1) := by
    have hts : t = (t - 1) + 1 := by omega
    calc ((d : ℝ) * (m : ℝ)) ^ t = ((d : ℝ) * (m : ℝ)) ^ ((t - 1) + 1) := by rw [← hts]
      _ = ((d : ℝ) * (m : ℝ)) * ((d : ℝ) * (m : ℝ)) ^ (t - 1) := by rw [pow_succ, mul_comm]
  have hrhs : (a : ℝ) / (m : ℝ) * ((p : ℝ) / (d : ℝ)) * ((d : ℝ) * (m : ℝ)) ^ t =
      (a : ℝ) * (p : ℝ) * ((d : ℝ) * (m : ℝ)) ^ (t - 1) := by
    rw [hpow]; field_simp [ne_of_gt hm_pos, ne_of_gt hd_pos]
  rw [hrhs]
  exact_mod_cast hnat

private lemma zetaInt_le_of_phi_witness {t c x : ℕ} (ht : 2 ≤ t) (hc : 2 ≤ c) (hxc : x ≤ c)
    {q : ℝ} (hq0 : 0 < q)
    (hphi : (1 - (1 - (x : ℝ) / (c : ℝ)) * q) ^ t - ((x : ℝ) / (c : ℝ)) * q ≤ 0) :
    zetaInt t c ≤ q := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  set z : ℝ := q / (c : ℝ)
  have hz0 : 0 < z := div_pos hq0 hc_pos
  have hpoly : sunflowerPoly t (c : ℝ) (x : ℝ) z ≤ 0 := by
    unfold sunflowerPoly
    have h1 : 1 - ((c : ℝ) - (x : ℝ)) * z = 1 - (1 - (x : ℝ) / (c : ℝ)) * q := by
      dsimp [z]; field_simp [ne_of_gt hc_pos]
    have h2 : (x : ℝ) * z = ((x : ℝ) / (c : ℝ)) * q := by dsimp [z]; ring
    rw [h1, h2]; exact hphi
  rcases sunflowerPoly_root_spec (t := t) (by omega) hc_pos (Nat.cast_nonneg x)
    (by exact_mod_cast hxc) with ⟨hρ0, _, hρpos, _⟩
  have hρ_le : smallestPosRoot (sunflowerPoly t (c : ℝ) (x : ℝ)) ≤ z := by
    by_contra hlt; push Not at hlt
    linarith [hρpos z (le_of_lt hz0) hlt]
  have hth_ge : z⁻¹ ≤ thetaSun t (c : ℝ) (x : ℝ) := inv_anti₀ hρ0 hρ_le
  have hTh_ge : z⁻¹ ≤ ThetaSun t c := le_trans hth_ge ((ThetaSun_spec ht hc).2.2.2.1 x hxc)
  have hTh_pos : 0 < ThetaSun t c := lt_of_lt_of_le (inv_pos.mpr hz0) hTh_ge
  unfold zetaInt
  rw [div_le_iff₀ hTh_pos]
  have hinv_eq : z⁻¹ = (c : ℝ) / q := by dsimp [z]; rw [inv_div]
  rw [hinv_eq] at hTh_ge
  have hmul := mul_le_mul_of_nonneg_right hTh_ge (le_of_lt hq0)
  rw [div_mul_cancel₀ _ (ne_of_gt hq0)] at hmul
  linarith

structure C3Row where
  t : ℕ
  p : ℕ
  d : ℕ
  k : ℕ
  al : ℕ
  ah : ℕ
  m : ℕ
  bCeil : ℕ
  smallCs : List (ℕ × ℕ)

def checkC3Row (r : C3Row) : Bool :=
  checkKappaNat r.t r.p r.d r.k 1473 &&
  checkPhiNat r.t r.p r.d r.al r.m &&
  checkPhiNat r.t r.p r.d r.ah r.m &&
  decide (r.al < r.ah ∧ r.m ≤ 13 * (r.ah - r.al) ∧ r.t * r.p ≤ r.bCeil * r.d) &&
  (List.range' 3 10).all (fun c =>
    decide (r.m ≤ c * (r.ah - r.al)) ||
    r.smallCs.any (fun cx => decide (cx.1 = c ∧ 1 ≤ cx.2 ∧ cx.2 < c) && checkPhiNat r.t r.p r.d cx.2 c)) &&
  (if r.bCeil * r.p ≤ r.d then true
   else decide (2 ≤ r.bCeil ∧ r.bCeil ≤ r.t ∧
     (r.t - 1) ^ (r.t - 1) < r.t * (r.t - r.bCeil + 1) ^ (r.t - 1) ∧
     r.t * (r.bCeil - 1) ^ (r.bCeil - 1) * r.d ^ (r.bCeil - 1) <
       r.bCeil ^ (r.bCeil + 1) * (r.d - r.p) ^ (r.bCeil - 1)))

def c3SmallTable : List C3Row :=
  [ ⟨3, 311, 500, 1, 109, 210, 500, 2, [(3, 1), (4, 1)]⟩,
    ⟨4, 67, 125, 1, 49, 104, 250, 3, [(3, 1), (4, 1)]⟩,
    ⟨5, 237, 500, 1, 91, 206, 500, 3, [(3, 1), (4, 1)]⟩,
    ⟨6, 213, 500, 1, 87, 200, 500, 3, [(3, 1), (4, 1)]⟩,
    ⟨7, 193, 500, 1, 91, 187, 500, 3, [(3, 1), (4, 1), (5, 1)]⟩,
    ⟨8, 89, 250, 1, 86, 187, 500, 3, [(3, 1), (4, 1)]⟩,
    ⟨9, 8183, 25000, 1, 49, 83, 250, 3, [(3, 1), (4, 1), (5, 1), (6, 2), (7, 2)]⟩,
    ⟨10, 31, 100, 2, 39, 94, 250, 4, [(3, 1), (4, 1)]⟩,
    ⟨11, 29, 100, 2, 80, 179, 500, 4, [(3, 1), (4, 1), (5, 1)]⟩,
    ⟨12, 137, 500, 2, 39, 89, 250, 4, [(3, 1), (4, 1)]⟩,
    ⟨13, 13, 50, 2, 75, 178, 500, 4, [(3, 1), (4, 1)]⟩,
    ⟨14, 123, 500, 2, 79, 169, 500, 4, [(3, 1), (4, 1), (5, 1)]⟩,
    ⟨15, 1, 4, 2, 2, 9, 20, 4, []⟩,
    ⟨16, 1, 4, 2, 1, 5, 10, 4, []⟩,
    ⟨17, 9, 40, 2, 23, 107, 250, 4, []⟩,
    ⟨18, 11, 50, 2, 2, 9, 20, 4, []⟩,
    ⟨19, 1, 5, 2, 69, 170, 500, 4, [(3, 1), (4, 1)]⟩,
    ⟨20, 1, 5, 2, 45, 207, 500, 4, [(3, 1)]⟩,
    ⟨21, 1, 5, 2, 2, 9, 20, 5, []⟩,
    ⟨22, 1, 5, 2, 1, 5, 10, 5, []⟩,
    ⟨23, 7, 40, 2, 63, 170, 500, 5, [(3, 1), (4, 1)]⟩,
    ⟨24, 7, 40, 2, 9, 40, 100, 5, [(3, 1)]⟩,
    ⟨25, 7, 40, 2, 2, 11, 25, 5, []⟩,
    ⟨26, 4, 25, 2, 62, 167, 500, 5, [(3, 1), (4, 1)]⟩,
    ⟨27, 4, 25, 3, 45, 194, 500, 5, [(3, 1)]⟩,
    ⟨28, 4, 25, 3, 4, 21, 50, 5, []⟩,
    ⟨29, 3, 20, 3, 50, 181, 500, 5, [(3, 1)]⟩,
    ⟨30, 3, 20, 3, 38, 203, 500, 5, [(3, 1)]⟩,
    ⟨31, 3, 20, 3, 3, 22, 50, 5, []⟩,
    ⟨32, 3, 20, 3, 1, 9, 20, 5, []⟩,
    ⟨33, 3, 20, 3, 1, 9, 20, 5, []⟩,
    ⟨34, 3, 20, 3, 1, 5, 10, 6, []⟩,
    ⟨35, 3, 20, 3, 1, 5, 10, 6, []⟩,
    ⟨36, 3, 20, 3, 1, 5, 10, 6, []⟩,
    ⟨37, 3, 20, 3, 1, 5, 10, 6, []⟩,
    ⟨38, 3, 20, 3, 1, 5, 10, 6, []⟩,
    ⟨39, 3, 20, 3, 1, 6, 10, 6, []⟩,
    ⟨40, 3, 25, 3, 19, 95, 250, 5, [(3, 1)]⟩,
    ⟨41, 3, 25, 3, 8, 51, 125, 5, []⟩,
    ⟨42, 3, 25, 3, 3, 21, 50, 6, []⟩,
    ⟨43, 3, 25, 3, 1, 9, 20, 6, []⟩,
    ⟨44, 3, 25, 3, 1, 9, 20, 6, []⟩,
    ⟨45, 3, 25, 3, 1, 9, 20, 6, []⟩,
    ⟨46, 3, 25, 3, 1, 5, 10, 6, []⟩,
    ⟨47, 3, 25, 3, 1, 5, 10, 6, []⟩,
    ⟨48, 3, 25, 3, 1, 5, 10, 6, []⟩,
    ⟨49, 3, 25, 4, 1, 5, 10, 6, []⟩,
    ⟨50, 1, 10, 3, 41, 176, 500, 5, [(3, 1)]⟩,
    ⟨51, 1, 10, 3, 35, 188, 500, 6, [(3, 1)]⟩,
    ⟨52, 1, 10, 3, 30, 199, 500, 6, []⟩,
    ⟨53, 1, 10, 3, 3, 20, 50, 6, []⟩,
    ⟨54, 1, 10, 3, 1, 8, 20, 6, []⟩ ]

private theorem c3SmallTable_ok : c3SmallTable.all checkC3Row = true := by decide

private theorem c3SmallTable_cov :
    (List.range' 3 52).all (fun t => c3SmallTable.any (fun r => decide (r.t = t))) = true := by
  decide

private lemma c3_row_sound {r : C3Row} (hr : checkC3Row r = true) {c : ℕ} (hc : 3 ≤ c) :
    zetaInt r.t c ≤ (r.p : ℝ) / (r.d : ℝ) ∧
    ThetaMax r.t c ≤ (1473 / 1000 : ℝ) * ThetaSun r.t c ∧
    (1 < (bSun r.t c : ℝ) * zetaInt r.t c → M_b r.t (bSun r.t c) (zetaInt r.t c) < 1) := by
  unfold checkC3Row at hr
  simp only [Bool.and_eq_true] at hr
  rcases hr with ⟨⟨⟨⟨⟨hkap_b, hphi_l⟩, hphi_h⟩, hmeta⟩, hsmall_all⟩, hb_chk⟩
  rw [decide_eq_true_eq] at hmeta
  rcases hmeta with ⟨hal_ah, h13, htp_bc⟩
  rcases kappa_le_of_checkKappaNat (by norm_num) hkap_b with ⟨ht3, hk1, hkt, hq0, hq1, hkap⟩
  have hphiL := phi_le_zero_of_checkPhiNat (by omega) hphi_l
  have hphiH := phi_le_zero_of_checkPhiNat (by omega) hphi_h
  have hm0 : 0 < r.m := by
    unfold checkPhiNat at hphi_l; rw [decide_eq_true_eq] at hphi_l; omega
  have hal0 : 0 < r.al := by
    unfold checkPhiNat at hphi_l; rw [decide_eq_true_eq] at hphi_l; omega
  have hahm : r.ah < r.m := by
    unfold checkPhiNat at hphi_h; rw [decide_eq_true_eq] at hphi_h; omega
  have hm_pos : (0 : ℝ) < (r.m : ℝ) := by exact_mod_cast hm0
  have hd_pos : (0 : ℝ) < (r.d : ℝ) := by
    unfold checkPhiNat at hphi_l; rw [decide_eq_true_eq] at hphi_l; exact_mod_cast (by omega : 0 < r.d)
  have hpd : r.p < r.d := by
    unfold checkPhiNat at hphi_l; rw [decide_eq_true_eq] at hphi_l; omega
  have hzeta_le : zetaInt r.t c ≤ (r.p : ℝ) / (r.d : ℝ) := by
    by_cases hwide : r.m ≤ c * (r.ah - r.al)
    · have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
      let x : ℕ := Nat.ceil ((c : ℝ) * (r.al : ℝ) / (r.m : ℝ))
      have hx_ge : (c : ℝ) * (r.al : ℝ) / (r.m : ℝ) ≤ (x : ℝ) := Nat.le_ceil _
      have hx_lt : (x : ℝ) < (c : ℝ) * (r.al : ℝ) / (r.m : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hα1 : (r.al : ℝ) / (r.m : ℝ) ≤ (x : ℝ) / (c : ℝ) := by
        rw [div_le_div_iff₀ hm_pos hc_pos]
        have := (div_le_iff₀ hm_pos).mp hx_ge; linarith
      have hα2 : (x : ℝ) / (c : ℝ) ≤ (r.ah : ℝ) / (r.m : ℝ) := by
        rw [div_le_div_iff₀ hc_pos hm_pos]
        have h1 : (x : ℝ) * (r.m : ℝ) < (c : ℝ) * (r.al : ℝ) + (r.m : ℝ) := by
          have := mul_lt_mul_of_pos_right hx_lt hm_pos
          rw [add_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hm_pos)] at this; exact this
        have h2 : (r.m : ℝ) ≤ (c : ℝ) * ((r.ah : ℝ) - (r.al : ℝ)) := by
          have hcast : (r.m : ℝ) ≤ (c : ℝ) * ((r.ah - r.al : ℕ) : ℝ) := by exact_mod_cast hwide
          rw [Nat.cast_sub (le_of_lt hal_ah)] at hcast; exact hcast
        linarith
      have hxc : x ≤ c := by
        have hlt1 : (x : ℝ) / (c : ℝ) < 1 := lt_of_le_of_lt hα2 ((div_lt_one hm_pos).mpr (by exact_mod_cast hahm))
        have : (x : ℝ) < (c : ℝ) := (div_lt_one hc_pos).mp hlt1
        exact le_of_lt (by exact_mod_cast this)
      have hphi_x := phi_le_zero_of_endpoints hq0 hq1 (by positivity) hα1 hα2
        (le_of_lt ((div_lt_one hm_pos).mpr (by exact_mod_cast hahm))) hphiL hphiH
      exact zetaInt_le_of_phi_witness (by omega) (by omega) hxc hq0 hphi_x
    · have hc_lt13 : c < 13 := by
        by_contra hge; push Not at hge
        have hmul : 13 * (r.ah - r.al) ≤ c * (r.ah - r.al) := Nat.mul_le_mul_right _ hge
        exact hwide (le_trans h13 hmul)
      have hc_mem : c ∈ List.range' 3 10 := List.mem_range'.mpr ⟨c - 3, by omega, by omega⟩
      have hcase := List.all_eq_true.mp hsmall_all c hc_mem
      rw [Bool.or_eq_true, decide_eq_true_eq] at hcase
      rcases hcase with hwide' | hany
      · exact absurd hwide' hwide
      · rcases List.any_eq_true.mp hany with ⟨⟨c', x⟩, _, hcx⟩
        rw [Bool.and_eq_true, decide_eq_true_eq] at hcx
        rcases hcx with ⟨⟨rfl, _, hxc⟩, hphix⟩
        exact zetaInt_le_of_phi_witness (by omega) (by omega) (le_of_lt hxc) hq0
          (phi_le_zero_of_checkPhiNat (by omega) hphix)
  have hTh_pos : 0 < ThetaSun r.t c := lt_trans (by exact_mod_cast (by omega : 0 < c))
    (ThetaSun_spec (by omega) (by omega)).2.1
  have h1473 : ThetaMax r.t c ≤ (1473 / 1000 : ℝ) * ThetaSun r.t c := by
    have hbr := ThetaMax_le_kappa_of_zetaInt_bound ht3 (by omega) hk1 hkt hzeta_le hq1
    exact le_trans hbr (mul_le_mul_of_nonneg_right (by norm_num at hkap ⊢; exact hkap) (le_of_lt hTh_pos))
  refine ⟨hzeta_le, h1473, ?_⟩
  intro hgt1
  have hb_le : bSun r.t c ≤ r.bCeil := by
    unfold bSun
    refine Nat.ceil_le.mpr ?_
    have h1 : (r.t : ℝ) * zetaInt r.t c ≤ (r.t : ℝ) * ((r.p : ℝ) / (r.d : ℝ)) :=
      mul_le_mul_of_nonneg_left hzeta_le (Nat.cast_nonneg _)
    have h2 : (r.t : ℝ) * ((r.p : ℝ) / (r.d : ℝ)) ≤ (r.bCeil : ℝ) := by
      rw [← mul_div_assoc, div_le_iff₀ hd_pos]; exact_mod_cast htp_bc
    exact le_trans h1 h2
  by_cases hbp : r.bCeil * r.p ≤ r.d
  · exfalso
    have h1 : (bSun r.t c : ℝ) * zetaInt r.t c ≤ (r.bCeil : ℝ) * ((r.p : ℝ) / (r.d : ℝ)) :=
      mul_le_mul (by exact_mod_cast hb_le) hzeta_le
        (div_nonneg (Nat.cast_nonneg c) (le_of_lt hTh_pos)) (Nat.cast_nonneg _)
    have h2 : (r.bCeil : ℝ) * ((r.p : ℝ) / (r.d : ℝ)) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one hd_pos]; exact_mod_cast hbp
    linarith
  · simp only [hbp, ite_false, decide_eq_true_eq] at hb_chk
    rcases hb_chk with ⟨hbc2, hbc_le_t, hzstar_gt, hmb_nat⟩
    -- Show bSun r.t c = r.bCeil using zetaStarReal r.t ≤ zetaInt r.t c
    have hzstar_le_zint : zetaStarReal r.t ≤ zetaInt r.t c := by
      have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
      rcases ThetaSun_spec (by omega : 2 ≤ r.t) (by omega : 2 ≤ c) with ⟨_, _, hTh_le, _, _⟩
      rcases ThetaSunReal_spec (by omega : 2 ≤ r.t) hc_pos with ⟨_, _, _, _, hThR_gt, hinvR, _, _⟩
      have h1 : (ThetaSunReal r.t (c : ℝ))⁻¹ ≤ (ThetaSun r.t c)⁻¹ := inv_anti₀ hTh_pos hTh_le
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hc_pos)
      rw [hinvR, mul_div_cancel₀ _ (ne_of_gt hc_pos)] at h2
      simpa [zetaInt, div_eq_mul_inv] using h2
    have hb_ge : r.bCeil ≤ bSun r.t c := by
      rcases sunU_spec (by omega : 2 ≤ r.t) with ⟨hu1, hupow, _⟩
      have ht_pos : (0 : ℝ) < (r.t : ℝ) := by exact_mod_cast (by omega : 0 < r.t)
      have hu_pos : 0 < sunU r.t := by linarith
      have htmb_pos : (0 : ℝ) < ((r.t - r.bCeil + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r.t - r.bCeil + 1)
      have hu_gt : ((r.t - 1 : ℕ) : ℝ) / ((r.t - r.bCeil + 1 : ℕ) : ℝ) < sunU r.t := by
        have hpow_lt : (((r.t - 1 : ℕ) : ℝ) / ((r.t - r.bCeil + 1 : ℕ) : ℝ)) ^ (r.t - 1) < (sunU r.t) ^ (r.t - 1) := by
          rw [hupow, div_pow, div_lt_iff₀ (pow_pos htmb_pos _)]
          exact_mod_cast hzstar_gt
        exact (pow_lt_pow_iff_left₀ (by positivity) (le_of_lt hu_pos) (by omega : r.t - 1 ≠ 0)).mp hpow_lt
      have htz_gt : ((r.bCeil - 1 : ℕ) : ℝ) < (r.t : ℝ) * zetaStarReal r.t := by
        have hrew : (r.t : ℝ) * zetaStarReal r.t = (r.t : ℝ) - ((r.t - 1 : ℕ) : ℝ) / sunU r.t := by
          unfold zetaStarReal
          rw [Nat.cast_sub (by omega : 1 ≤ r.t), Nat.cast_one]
          field_simp [ne_of_gt ht_pos, ne_of_gt hu_pos]; ring
        rw [hrew]
        have hdiv_lt : ((r.t - 1 : ℕ) : ℝ) / sunU r.t < ((r.t - r.bCeil + 1 : ℕ) : ℝ) := by
          rw [div_lt_iff₀ hu_pos]
          have h1 := (div_lt_iff₀ htmb_pos).mp hu_gt
          linarith
        have hcast_eq : (r.t : ℝ) - ((r.t - r.bCeil + 1 : ℕ) : ℝ) = ((r.bCeil - 1 : ℕ) : ℝ) := by
          have : r.bCeil - 1 + (r.t - r.bCeil + 1) = r.t := by omega
          have hR : ((r.bCeil - 1 : ℕ) : ℝ) + ((r.t - r.bCeil + 1 : ℕ) : ℝ) = (r.t : ℝ) := by exact_mod_cast this
          linarith
        linarith
      have htzint_gt : ((r.bCeil - 1 : ℕ) : ℝ) < (r.t : ℝ) * zetaInt r.t c :=
        lt_of_lt_of_le htz_gt (mul_le_mul_of_nonneg_left hzstar_le_zint (le_of_lt ht_pos))
      have hlt_b : r.bCeil - 1 < bSun r.t c := by
        unfold bSun
        have : ((r.bCeil - 1 : ℕ) : ℝ) < ((Nat.ceil ((r.t : ℝ) * zetaInt r.t c) : ℕ) : ℝ) :=
          lt_of_lt_of_le htzint_gt (Nat.le_ceil _)
        exact_mod_cast this
      omega
    have hb_eq : bSun r.t c = r.bCeil := le_antisymm hb_le hb_ge
    rw [hb_eq]
    have hζ0 : 0 < zetaInt r.t c := div_pos (by exact_mod_cast (by omega : 0 < c)) hTh_pos
    have hmono := M_b_mono_zeta (t := r.t) hbc2 hζ0 hzeta_le hq1
    refine lt_of_le_of_lt hmono ?_
    unfold M_b
    have hnot1 : ¬ r.bCeil ≤ 1 := by omega
    have hgtR : ¬ (r.bCeil : ℝ) * ((r.p : ℝ) / (r.d : ℝ)) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one hd_pos]; exact fun h => hbp (by exact_mod_cast h)
    simp only [hnot1, hgtR, ite_false]
    have hbc_pos : (0 : ℝ) < (r.bCeil : ℝ) := by exact_mod_cast (by omega : 0 < r.bCeil)
    have hdp_pos : (0 : ℝ) < ((r.d - r.p : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r.d - r.p)
    have h1mq : 1 - (r.p : ℝ) / (r.d : ℝ) = ((r.d - r.p : ℕ) : ℝ) / (r.d : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hpd)]; field_simp [ne_of_gt hd_pos]
    have hsub1 : (r.bCeil : ℝ) - 1 = ((r.bCeil - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; simp
    rw [hsub1, h1mq]
    have hrat : ((r.bCeil - 1 : ℕ) : ℝ) / ((r.bCeil : ℝ) * (((r.d - r.p : ℕ) : ℝ) / (r.d : ℝ))) =
        (((r.bCeil - 1 : ℕ) : ℝ) * (r.d : ℝ)) / ((r.bCeil : ℝ) * ((r.d - r.p : ℕ) : ℝ)) := by
      field_simp [ne_of_gt hd_pos, ne_of_gt hbc_pos, ne_of_gt hdp_pos]
    rw [hrat, div_pow, mul_pow, mul_pow]
    have hpow_b : (r.bCeil : ℝ) ^ (r.bCeil + 1) = (r.bCeil : ℝ) ^ 2 * (r.bCeil : ℝ) ^ (r.bCeil - 1) := by
      have : r.bCeil + 1 = 2 + (r.bCeil - 1) := by omega
      rw [this, pow_add]
    have hrew : (r.t : ℝ) / (r.bCeil : ℝ) ^ 2 *
        (((r.bCeil - 1 : ℕ) : ℝ) ^ (r.bCeil - 1) * (r.d : ℝ) ^ (r.bCeil - 1) /
          ((r.bCeil : ℝ) ^ (r.bCeil - 1) * ((r.d - r.p : ℕ) : ℝ) ^ (r.bCeil - 1))) =
        ((r.t : ℝ) * ((r.bCeil - 1 : ℕ) : ℝ) ^ (r.bCeil - 1) * (r.d : ℝ) ^ (r.bCeil - 1)) /
          ((r.bCeil : ℝ) ^ (r.bCeil + 1) * ((r.d - r.p : ℕ) : ℝ) ^ (r.bCeil - 1)) := by
      rw [hpow_b]; ring
    rw [hrew, div_lt_one (mul_pos (pow_pos hbc_pos _) (pow_pos hdp_pos _))]
    exact_mod_cast hmb_nat

private lemma c3_tail_quad_and_kappa {t c : ℕ} (ht55 : 55 ≤ t) (hc : 3 ≤ c) :
    ThetaMax t c ≤ (1473 / 1000 : ℝ) * ThetaSun t c ∧
    (bSun t c : ℝ) * zetaInt t c ≤ 1 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have ht55R : (55 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht55
  set s : ℝ := Real.sqrt (t : ℝ)
  have hs_sq : s ^ 2 = (t : ℝ) := Real.sq_sqrt (le_of_lt ht_pos)
  have hs_ge : (741 / 100 : ℝ) ≤ s := by
    rw [Real.le_sqrt (by norm_num) (le_of_lt ht_pos)]; linarith
  let B : ℝ := (3 / 2 : ℝ) * Real.log (t : ℝ)
  have hlog_ge4 : (4 : ℝ) ≤ Real.log (t : ℝ) := by
    rw [Real.le_log_iff_exp_le ht_pos]
    have he1_lt : Real.exp 1 < 27183 / 10000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he4 : Real.exp 4 < (27183 / 10000 : ℝ) ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he1_lt (le_of_lt (Real.exp_pos 1)) (by norm_num)
    linarith [show (27183 / 10000 : ℝ) ^ 4 < 55 by norm_num]
  have hBC_ge : 2 ≤ B / (1473 / 1000 : ℝ) := by
    rw [le_div_iff₀ (by norm_num)]; dsimp [B]; linarith
  have hB_le : B ≤ 3 + 3 * s / (7388 / 1000) := by
    have hlin := log_le_linear_sqrt ht_pos (by norm_num) (le_of_lt exp_two_gt)
    dsimp [B]; linarith
  have hB_pos : 0 < B := by dsimp [B]; linarith
  have hquad_full : (B + 1) * B ≤ (t : ℝ) := by
    set Bu : ℝ := 3 + 3 * s / (7388 / 1000)
    have h1 : (B + 1) * B ≤ (Bu + 1) * Bu :=
      mul_le_mul (by linarith) hB_le (le_of_lt hB_pos) (by dsimp [Bu]; linarith)
    rw [← hs_sq]; dsimp [Bu] at h1; nlinarith
  have hquad : (B / (1473 / 1000 : ℝ) + 1) * B ≤ (t : ℝ) := by
    have : B / (1473 / 1000 : ℝ) ≤ B := div_le_self (le_of_lt hB_pos) (by norm_num)
    nlinarith
  have hexp : (B / (1473 / 1000 : ℝ) - 1) * B ≤
      Real.log (1473 / 1000 : ℝ) * ((t : ℝ) - B) := by
    set Bu : ℝ := 3 + 3 * s / (7388 / 1000)
    have htBu : 0 ≤ (t : ℝ) - Bu := by rw [← hs_sq]; dsimp [Bu]; nlinarith
    have h1 : (B / (1473 / 1000 : ℝ) - 1) * B ≤ (Bu / (1473 / 1000 : ℝ) - 1) * Bu :=
      mul_le_mul (by linarith) hB_le (le_of_lt hB_pos) (by dsimp [Bu]; linarith)
    have h2 : (Bu / (1473 / 1000 : ℝ) - 1) * Bu ≤ (387 / 1000 : ℝ) * ((t : ℝ) - Bu) := by
      rw [← hs_sq]; dsimp [Bu]; nlinarith
    have h3 : (387 / 1000 : ℝ) * ((t : ℝ) - Bu) ≤ Real.log (1473 / 1000 : ℝ) * ((t : ℝ) - B) :=
      mul_le_mul log_1473_ge (by linarith) htBu (le_trans (by norm_num) log_1473_ge)
    exact le_trans h1 (le_trans h2 h3)
  have htz_le : (t : ℝ) * zetaInt t c ≤ B := t_mul_zetaInt_le_three_halves_log ht55 hc
  have hq_ge : zetaInt t c ≤ B / (t : ℝ) := by rw [le_div_iff₀ ht_pos]; linarith
  rcases kappa_analytic_tail (by omega) (by norm_num) hBC_ge hquad hexp with ⟨k, hk1, hkt, hBt1, hkap⟩
  have hTh_pos : 0 < ThetaSun t c := lt_trans (by exact_mod_cast (by omega : 0 < c))
    (ThetaSun_spec (by omega) (by omega)).2.1
  have h1473 : ThetaMax t c ≤ (1473 / 1000 : ℝ) * ThetaSun t c := by
    have hbr := ThetaMax_le_kappa_of_zetaInt_bound (by omega) (by omega) hk1 hkt hq_ge hBt1
    exact le_trans hbr (mul_le_mul_of_nonneg_right hkap (le_of_lt hTh_pos))
  have hbsun_le1 : (bSun t c : ℝ) * zetaInt t c ≤ 1 := by
    have hζ0 : 0 ≤ zetaInt t c := div_nonneg (Nat.cast_nonneg c) (le_of_lt hTh_pos)
    have hb_lt : (bSun t c : ℝ) < B + 1 := by
      unfold bSun
      have h1 : ((Nat.ceil ((t : ℝ) * zetaInt t c) : ℕ) : ℝ) < (t : ℝ) * zetaInt t c + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg t) hζ0)
      linarith
    have h1 : (bSun t c : ℝ) * zetaInt t c ≤ (B + 1) * (B / (t : ℝ)) :=
      mul_le_mul (le_of_lt hb_lt) hq_ge hζ0 (by linarith)
    have h2 : (B + 1) * (B / (t : ℝ)) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one ht_pos]; exact hquad_full
    exact le_trans h1 h2
  exact ⟨h1473, hbsun_le1⟩

/-- Exported small-`t` block bound for Module 8 (`MainTheorem4B_Prop`):
whenever `b_sun(t, c) * ζ_int(t, c) > 1` (`t ≥ 3, c ≥ 3`), we have `M_{b_sun}(t, ζ_int) < 1`. -/
theorem bSun_mul_zetaInt_gt_one_imp_M_b_lt_one {t c : ℕ} (ht : 3 ≤ t) (hc : 3 ≤ c)
    (hgt : 1 < (bSun t c : ℝ) * zetaInt t c) :
    M_b t (bSun t c) (zetaInt t c) < 1 := by
  by_cases ht54 : t ≤ 54
  · have hmem_range : t ∈ List.range' 3 52 := List.mem_range'.mpr ⟨t - 3, by omega, by omega⟩
    have hany := List.all_eq_true.mp c3SmallTable_cov t hmem_range
    rcases List.any_eq_true.mp hany with ⟨r, hmem, htEq⟩
    rw [decide_eq_true_eq] at htEq
    have hrow := List.all_eq_true.mp c3SmallTable_ok r hmem
    rw [← htEq] at hgt ⊢
    exact (c3_row_sound hrow hc).2.2 hgt
  · exfalso
    have hle := (c3_tail_quad_and_kappa (t := t) (by omega) hc).2
    linarith

/-- **Main Theorem 2C (Sharp Non-Asymptotic Universal Constants):**
`1.461` real (`∀ t ≥ 3, c ≥ 2`), `t ≥ 25` `-ln t` real asymptotic, `1.473` integer (`c ≥ 3`),
and self-contained `1.542` integer (`c = 2`). -/
theorem mainTheorem2C : MainTheorem2C_Prop := by
  have hC1 : ∀ t c : ℕ, 3 ≤ t → 2 ≤ c → ∀ W : RealWeightProfile t (c : ℝ), W.Valid →
      realWeightGrowthRate W ≤ (1461 / 1000 : ℝ) * ThetaSunReal t (c : ℝ) := by
    intro t c ht hc W hW
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
    by_cases h10 : t ≤ 10
    · exact real_kappa_small ht h10 hc_pos W hW
    · by_cases h29 : t ≤ 29
      · exact real_kappa_mid (by omega) h29 hc_pos W hW
      · exact real_kappa_tail (by omega) hc_pos W hW
  have hC2 : ∀ t c : ℕ, 3 ≤ t → 2 ≤ c →
      ThetaMax t c ≤ (1461 / 1000 : ℝ) * ThetaSunReal t (c : ℝ) := by
    intro t c ht hc
    refine ThetaMax_le_of_forall_le (by omega) hc ?_
    intro q P hP
    rw [P.profileGrowthRate_eq_weightGrowthRate hP]
    exact hC1 t c ht hc P.toWeightProfile.toReal
      (P.toWeightProfile.toReal_valid (P.toWeightProfile_valid hP))
  have hC3 : ∀ t c : ℕ, 25 ≤ t → 2 ≤ c →
      ThetaMax t c ≤
        (1 - (1 + Real.log (t : ℝ)) / (t : ℝ)) ^ (-Real.log (t : ℝ)) * ThetaSunReal t (c : ℝ) :=
    fun _ _ ht hc => real_kappa_asymptotic_25 ht hc
  have hC4 : ∀ t c : ℕ, 3 ≤ t → 3 ≤ c →
      ThetaMax t c ≤ (1473 / 1000 : ℝ) * ThetaSun t c := by
    intro t c ht hc
    by_cases ht54 : t ≤ 54
    · have hmem_range : t ∈ List.range' 3 52 := List.mem_range'.mpr ⟨t - 3, by omega, by omega⟩
      have hany := List.all_eq_true.mp c3SmallTable_cov t hmem_range
      rcases List.any_eq_true.mp hany with ⟨r, hmem, htEq⟩
      rw [decide_eq_true_eq] at htEq
      have hrow := List.all_eq_true.mp c3SmallTable_ok r hmem
      rw [← htEq]
      exact (c3_row_sound hrow hc).2.1
    · exact (c3_tail_quad_and_kappa (by omega) hc).1
  have hC5 : ∀ t : ℕ, 3 ≤ t →
      ThetaMax t 2 ≤ (1542 / 1000 : ℝ) * ThetaSun t 2 := by
    intro t ht
    by_cases h27 : t ≤ 27
    · exact c2_kappa_small ht h27
    · by_cases h49 : t ≤ 49
      · exact c2_kappa_mid (by omega) h49
      · exact c2_kappa_tail (by omega)
  exact ⟨hC1, hC2, hC3, hC4, hC5⟩

end C3AndAssembly

end

end ColoringChannels
