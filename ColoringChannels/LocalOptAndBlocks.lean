module

public import ColoringChannels.KappaBounds
public import ColoringChannels.UniformPaths
public import ColoringChannels.T4Regime2Cert

/-!
# Coloring Channels — Module 8: Universal Local Optimality, Block Uniqueness & Witness Suite (`ColoringChannels/LocalOptAndBlocks.lean`)

Proves **Main Theorem 4A** (`MainTheorem4A_Prop`), **Main Theorem 4B** (`MainTheorem4B_Prop`),
and the constructive non-vacuity witness suite **`NV1`–`NV5`**:

1. **Main Theorem 4A (`mainTheorem4A`):**
   Pure natural-number inequality `t^(k-1) < k^(t-1)` (`3 ≤ t`, `2 ≤ k < t`) gives strict
   positive linear slopes for all non-sunflower signatures, combined with exact 2nd-order
   `δx²` strict positivity, higher-order/cross-term absorption, and derivative-free Lipschitz
   telescoping on `[0, z*]` to isolate `realSunWeight t c` as a strict local maximizer across
   the full `(2^t - t - 1)`-dimensional feasible polytope in `ℝ^{2^t - 1}` for every `t ≥ 3, c > 0`.
2. **Main Theorem 4B (`mainTheorem4B`):**
   Upgrades `Theorem VII.12` to a strict non-sunflower inequality (under the 3-disjunct boundary
   criterion) across all `t ≥ 3, c ≥ 3` via weighted
   AM-GM (`prod_le_avg_pow`), strict log-convexity of `b ↦ F_b(t, b, u, ζ₀)`, strict
   Bernoulli `(1 - h)^b > 1 - b h`, and the Module 6 (`ColoringChannels/KappaBounds.lean`) small-`t` Case 2 bridge
   `bSun_mul_zetaInt_gt_one_imp_M_b_lt_one`.
3. **Constructive Non-Vacuity Witness Suite (`NV1`–`NV5`):**
   Kernel-verified realizability and strict-gap witnesses across all four headline theorems.
-/

namespace ColoringChannels

@[expose] public section

open Finset
open scoped Classical

/-! ### 1. Main Theorem 4A Helpers: Slopes, Product/Power Lipschitz Bounds & Real Sunflower Poly -/

section MainTheorem4A

/-- Elementary strict inequality `t^(k-1) < k^(t-1)` for all `3 ≤ t`, `2 ≤ k < t`. -/
theorem nat_pow_lt_swap {t k : ℕ} (ht : 3 ≤ t) (hk2 : 2 ≤ k) (hkt : k < t) :
    t ^ (k - 1) < k ^ (t - 1) := by
  have hstep_ratio : ∀ n : ℕ, 3 ≤ k → k ≤ n → (n + 1) ^ (k - 1) < k * n ^ (k - 1) := by
    intro n hk3 hkn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1 : (1 + 1 / (n : ℝ)) ^ (k - 1) < (k : ℝ) := by
      have hexp1 : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / (n : ℝ))]
      have hpow : (1 + 1 / (n : ℝ)) ^ (k - 1) ≤ Real.exp (((k - 1 : ℕ) : ℝ) / (n : ℝ)) := by
        calc (1 + 1 / (n : ℝ)) ^ (k - 1) ≤ (Real.exp (1 / (n : ℝ))) ^ (k - 1) :=
              pow_le_pow_left₀ (by positivity) hexp1 _
          _ = Real.exp (((k - 1 : ℕ) : ℝ) * (1 / (n : ℝ))) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp (((k - 1 : ℕ) : ℝ) / (n : ℝ)) := by ring_nf
      have hfrac_lt1 : ((k - 1 : ℕ) : ℝ) / (n : ℝ) < 1 := by
        rw [div_lt_one hn_pos]; exact_mod_cast (by omega : k - 1 < n)
      have hexp_lt3 : Real.exp (((k - 1 : ℕ) : ℝ) / (n : ℝ)) < (3 : ℝ) :=
        lt_trans (Real.exp_lt_exp.mpr hfrac_lt1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
      have hk3R : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      linarith
    have hmul : ((n + 1 : ℕ) : ℝ) ^ (k - 1) < (k : ℝ) * (n : ℝ) ^ (k - 1) := by
      have hrew : ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
        push_cast; field_simp [ne_of_gt hn_pos]
      have hpow_pos : 0 < (n : ℝ) ^ (k - 1) := pow_pos hn_pos _
      have := mul_lt_mul_of_pos_right h1 hpow_pos
      rw [← hrew, div_pow, div_mul_cancel₀ _ (ne_of_gt hpow_pos)] at this
      exact this
    exact_mod_cast hmul
  induction t with
  | zero => omega
  | succ m ih =>
    by_cases hkm : k = m
    · subst hkm
      by_cases hk2_eq : k = 2
      · subst hk2_eq; norm_num
      · have hk3 : 3 ≤ k := by omega
        have h1 := hstep_ratio k hk3 le_rfl
        have hpow : k * k ^ (k - 1) = k ^ k := by
          have hk_eq : k = (k - 1) + 1 := by omega
          calc k * k ^ (k - 1) = k ^ ((k - 1) + 1) := by rw [pow_succ, mul_comm]
            _ = k ^ k := by rw [← hk_eq]
        simpa [hpow] using h1
    · have hlt_m : k < m := by omega
      have ihm : m ^ (k - 1) < k ^ (m - 1) := ih (by omega) hlt_m
      have hpow_m : k * k ^ (m - 1) = k ^ m := by
        have hm_eq : m = (m - 1) + 1 := by omega
        calc k * k ^ (m - 1) = k ^ ((m - 1) + 1) := by rw [pow_succ, mul_comm]
          _ = k ^ m := by rw [← hm_eq]
      by_cases hk2_eq : k = 2
      · subst hk2_eq
        simp only [Nat.reduceSub, pow_one] at ihm ⊢
        have hm3 : 3 ≤ m := by omega
        have : m + 1 < 2 * m := by omega
        have h2 : 2 * m < 2 * 2 ^ (m - 1) := Nat.mul_lt_mul_of_pos_left ihm (by omega)
        rw [show m + 1 - 1 = m by omega, ← hpow_m]
        omega
      · have h1 := hstep_ratio m (by omega) (le_of_lt hlt_m)
        have h2 : k * m ^ (k - 1) < k * k ^ (m - 1) := Nat.mul_lt_mul_of_pos_left ihm (by omega)
        simpa [hpow_m] using lt_trans h1 h2

private lemma first_order_slope_pos {t k : ℕ} (ht : 3 ≤ t) (hk2 : 2 ≤ k) (hkt : k < t)
    {c : ℝ} (hc : 0 < c) :
    0 < (ThetaSunReal t c)⁻¹ *
      ((k : ℝ) / (t : ℝ) - (t : ℝ) ^ (-(((t - k : ℕ) : ℝ) / ((t - 1 : ℕ) : ℝ)))) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have htm1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < t - 1)
  have hTh_pos : 0 < ThetaSunReal t c := lt_trans hc (ThetaSunReal_spec (by omega) hc).2.2.2.2.1
  have hrpow_lt : (t : ℝ) ^ (-(((t - k : ℕ) : ℝ) / ((t - 1 : ℕ) : ℝ))) < (k : ℝ) / (t : ℝ) := by
    have hpow_lt : ((t : ℝ) ^ (-(((t - k : ℕ) : ℝ) / ((t - 1 : ℕ) : ℝ)))) ^ (t - 1) <
        ((k : ℝ) / (t : ℝ)) ^ (t - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ht_pos)]
      have hexp : -(((t - k : ℕ) : ℝ) / ((t - 1 : ℕ) : ℝ)) * ((t - 1 : ℕ) : ℝ) = -((t - k : ℕ) : ℝ) := by
        field_simp [ne_of_gt htm1_pos]
      rw [hexp, Real.rpow_neg (le_of_lt ht_pos), Real.rpow_natCast, div_pow,
        inv_eq_one_div, div_lt_div_iff₀ (pow_pos ht_pos _) (pow_pos ht_pos _), one_mul]
      have hadd : (t - k) + (k - 1) = t - 1 := by omega
      have hmul : (t : ℝ) ^ (t - 1) = (t : ℝ) ^ (t - k) * (t : ℝ) ^ (k - 1) := by
        rw [← pow_add, hadd]
      rw [hmul]
      have hnat : (t : ℝ) ^ (k - 1) < (k : ℝ) ^ (t - 1) := by exact_mod_cast nat_pow_lt_swap ht hk2 hkt
      nlinarith [pow_pos ht_pos (t - k)]
    exact (pow_lt_pow_iff_left₀ (le_of_lt (Real.rpow_pos_of_pos ht_pos _)) (by positivity)
      (by omega : t - 1 ≠ 0)).mp hpow_lt
  exact mul_pos (inv_pos.mpr hTh_pos) (sub_pos.mpr hrpow_lt)

/-- Monotonicity of finite products of nonnegative reals. -/
private lemma real_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- Product Lipschitz bound `|∏ f - ∏ g| ≤ |s| * M^|s| * δ`. -/
private lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {M δ : ℝ}
    (hM1 : 1 ≤ M) (hδ : 0 ≤ δ)
    (hf : ∀ i ∈ s, |f i| ≤ M) (hg : ∀ i ∈ s, |g i| ≤ M) (hfg : ∀ i ∈ s, |f i - g i| ≤ δ) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ (s.card : ℝ) * M ^ s.card * δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    have hf' : ∀ i ∈ s, |f i| ≤ M := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hg' : ∀ i ∈ s, |g i| ≤ M := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hfg' : ∀ i ∈ s, |f i - g i| ≤ δ := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    have hih := ih hf' hg' hfg'
    have hprod_g : |∏ i ∈ s, g i| ≤ M ^ s.card := by
      rw [Finset.abs_prod]
      calc ∏ i ∈ s, |g i| ≤ ∏ _i ∈ s, M :=
            real_prod_le_prod s (fun i _ => abs_nonneg (g i)) hg'
        _ = M ^ s.card := by simp
    have hsplit : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        (f a - g a) * (∏ i ∈ s, g i) + f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by ring
    rw [hsplit]
    have htri := abs_add_le ((f a - g a) * ∏ i ∈ s, g i) (f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i))
    rw [abs_mul, abs_mul] at htri
    have h1 : |f a - g a| * |∏ i ∈ s, g i| ≤ δ * M ^ s.card :=
      mul_le_mul hfga hprod_g (abs_nonneg _) hδ
    have h2 : |f a| * |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ M * ((s.card : ℝ) * M ^ s.card * δ) :=
      mul_le_mul hfa hih (abs_nonneg _) (by linarith)
    have hM_pow : M ^ s.card ≤ M ^ (s.card + 1) := by
      rw [pow_succ]; nlinarith [pow_pos (by linarith : 0 < M) s.card]
    have h2' : M * ((s.card : ℝ) * M ^ s.card * δ) = (s.card : ℝ) * M ^ (s.card + 1) * δ := by
      rw [pow_succ]; ring
    have h1' : δ * M ^ s.card ≤ M ^ (s.card + 1) * δ := by
      have := mul_le_mul_of_nonneg_left hM_pow hδ; linarith
    push_cast; linarith

/-- Elementary power-difference bound `|z₁^m - z₂^m| ≤ m * Z^m * |z₁ - z₂|` for `0 ≤ z₁, z₂ ≤ Z` and `Z ≥ 1`. -/
private lemma abs_pow_sub_pow_le (m : ℕ) {z₁ z₂ Z : ℝ} (hz₁0 : 0 ≤ z₁) (hz₂0 : 0 ≤ z₂)
    (hz₁Z : z₁ ≤ Z) (hz₂Z : z₂ ≤ Z) (hZ1 : 1 ≤ Z) :
    |z₁ ^ m - z₂ ^ m| ≤ (m : ℝ) * Z ^ m * |z₁ - z₂| := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hsplit : z₁ ^ (k + 1) - z₂ ^ (k + 1) = (z₁ - z₂) * z₂ ^ k + z₁ * (z₁ ^ k - z₂ ^ k) := by ring
    rw [hsplit]
    have htri := abs_add_le ((z₁ - z₂) * z₂ ^ k) (z₁ * (z₁ ^ k - z₂ ^ k))
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hz₂0 k), abs_of_nonneg hz₁0] at htri
    have h1 : |z₁ - z₂| * z₂ ^ k ≤ |z₁ - z₂| * Z ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz₂0 hz₂Z k) (abs_nonneg _)
    have h2 : z₁ * |z₁ ^ k - z₂ ^ k| ≤ Z * ((k : ℝ) * Z ^ k * |z₁ - z₂|) :=
      mul_le_mul hz₁Z ih (abs_nonneg _) (by linarith)
    have hZk : Z ^ k ≤ Z ^ (k + 1) := by
      rw [pow_succ]; nlinarith [pow_pos (by linarith : 0 < Z) k]
    have h2' : Z * ((k : ℝ) * Z ^ k * |z₁ - z₂|) = (k : ℝ) * Z ^ (k + 1) * |z₁ - z₂| := by
      rw [pow_succ]; ring
    have h1' : |z₁ - z₂| * Z ^ k ≤ Z ^ (k + 1) * |z₁ - z₂| := by
      have := mul_le_mul_of_nonneg_right hZk (abs_nonneg (z₁ - z₂)); linarith
    push_cast; linarith

/-- Exact identity `sigPoly (realSunWeight t c) z = sunflowerPoly t c (xSunReal t c) z` whenever `q ≠ 0`. -/
private lemma sigPoly_realSunWeight {t : ℕ} (ht : 2 ≤ t) {c z : ℝ}
    (hq : 1 - (c - xSunReal t c) * z ≠ 0) :
    sigPoly (realSunWeight t c) z = sunflowerPoly t c (xSunReal t c) z := by
  have hsing : ∀ j : Fin t, realSunWeight t c {j} = c - xSunReal t c := fun j => by
    unfold realSunWeight
    have hne : ({j} : Finset (Fin t)) ≠ Finset.univ := fun h => by
      have hc1 : ({j} : Finset (Fin t)).card = t := by rw [h, Finset.card_univ, Fintype.card_fin]
      simp at hc1; omega
    simp [hne]
  have hq_all : ∀ j : Fin t, 1 - realSunWeight t c {j} * z ≠ 0 := fun j => by
    rw [hsing j]; exact hq
  have hpart := sigPoly_eq_prod_mul_disjointPartition (realSunWeight t c) z hq_all
  dsimp only at hpart
  rw [hpart]
  set 𝒯 := (Finset.univ : Finset (Finset (Fin t))).filter (fun J => 2 ≤ J.card)
  set y : Finset (Fin t) → ℝ := fun J =>
    realSunWeight t c J * z / ∏ j ∈ J, (1 - realSunWeight t c {j} * z)
  have hy_zero : ∀ J ∈ 𝒯, J ≠ Finset.univ → y J = 0 := by
    intro J hJ hne
    have h2 : 2 ≤ J.card := (Finset.mem_filter.mp hJ).2
    have hw0 : realSunWeight t c J = 0 := by
      unfold realSunWeight; simp [hne, show J.card ≠ 1 by omega]
    simp [y, hw0]
  have hdisj_eq : disjointPartition 𝒯 y = 1 - y Finset.univ := by
    unfold disjointPartition
    have hmem_empty : (∅ : Finset (Finset (Fin t))) ∈ 𝒯.powerset.filter IsPairwiseDisjoint := by
      simp [IsPairwiseDisjoint]
    have hmem_univ : ({Finset.univ} : Finset (Finset (Fin t))) ∈ 𝒯.powerset.filter IsPairwiseDisjoint := by
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff, 𝒯,
        Finset.mem_univ, true_and, Finset.card_univ, Fintype.card_fin]
      exact ⟨ht, fun J₁ h1 J₂ h2 hne => by
        rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2] at hne; exact absurd rfl hne⟩
    have hsum_eq : ∑ ℱ ∈ 𝒯.powerset.filter IsPairwiseDisjoint, ∏ J ∈ ℱ, (-y J) =
        ∑ ℱ ∈ ({∅, {Finset.univ}} : Finset (Finset (Finset (Fin t)))), ∏ J ∈ ℱ, (-y J) := by
      refine (Finset.sum_subset ?_ ?_).symm
      · intro ℱ hℱ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hℱ
        rcases hℱ with rfl | rfl <;> assumption
      · intro ℱ hℱ hnot
        have hsub : ℱ ⊆ 𝒯 := Finset.mem_powerset.mp (Finset.mem_filter.mp hℱ).1
        have hhas_other : ∃ J ∈ ℱ, J ≠ Finset.univ := by
          by_contra hall; push Not at hall
          by_cases he : ℱ = ∅
          · exact hnot (by simp [he])
          · rcases Finset.nonempty_iff_ne_empty.mpr he with ⟨J₀, hJ₀⟩
            have hEq : ℱ = {Finset.univ} := by
              ext J; constructor
              · intro hJ; exact Finset.mem_singleton.mpr (hall J hJ)
              · intro hJ; rw [Finset.mem_singleton.mp hJ, ← hall J₀ hJ₀]; exact hJ₀
            exact hnot (by simp [hEq])
        rcases hhas_other with ⟨J, hJℱ, hJne⟩
        exact Finset.prod_eq_zero hJℱ (by rw [hy_zero J (hsub hJℱ) hJne, neg_zero])
    rw [hsum_eq, Finset.sum_pair (by simp)]
    simp [sub_eq_add_neg]
  rw [hdisj_eq]
  have hprod_eq : ∏ j : Fin t, (1 - realSunWeight t c {j} * z) = (1 - (c - xSunReal t c) * z) ^ t := by
    simp [hsing, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hy_univ : y Finset.univ = xSunReal t c * z / (1 - (c - xSunReal t c) * z) ^ t := by
    dsimp [y]; rw [hprod_eq]; simp [realSunWeight]
  rw [hprod_eq, hy_univ, mul_sub, mul_one, mul_div_cancel₀ _ (pow_ne_zero t hq)]
  rfl

/-- Degree partition for any valid `RealWeightProfile t c` (`t ≥ 3`):
`W.w {j} + W.w univ + ∑_{J ∈ nonSunSigs, j ∈ J} W.w J = c`. -/
private lemma realWeightProfile_deg_split {t : ℕ} (ht : 3 ≤ t) {c : ℝ}
    (W : RealWeightProfile t c) (hW : W.Valid) (j : Fin t) :
    W.w {j} + W.w Finset.univ + ∑ J ∈ nonSunSigs t, (if j ∈ J then W.w J else 0) = c := by
  have hdeg := hW.2.2 j
  have hpair : ∑ K ∈ ({({j} : Finset (Fin t)), Finset.univ} : Finset (Finset (Fin t))),
      (if j ∈ K then W.w K else 0) = W.w {j} + W.w Finset.univ := by
    have hne_s : ({j} : Finset (Fin t)) ≠ Finset.univ := fun h => by
      have hc1 : ({j} : Finset (Fin t)).card = t := by rw [h, Finset.card_univ, Fintype.card_fin]
      simp at hc1; omega
    rw [Finset.sum_pair hne_s]; simp
  have hdisj : Disjoint ({({j} : Finset (Fin t)), Finset.univ} : Finset (Finset (Fin t))) (nonSunSigs t) := by
    rw [Finset.disjoint_left]
    intro K hK1 hK2
    have hcard := (Finset.mem_filter.mp hK2).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hK1
    rcases hK1 with rfl | rfl <;> simp at hcard
  have hsub : ∑ K : Finset (Fin t), (if j ∈ K then W.w K else 0) =
      ∑ K ∈ ({({j} : Finset (Fin t)), Finset.univ} : Finset (Finset (Fin t))) ∪ nonSunSigs t,
        (if j ∈ K then W.w K else 0) := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro K _ hKnot
    by_cases hjK : j ∈ K
    · exfalso
      have hKpos : 1 ≤ K.card := Finset.card_pos.mpr ⟨j, hjK⟩
      have hKle : K.card ≤ t := by simpa using Finset.card_le_univ K
      by_cases hc1 : K.card = 1
      · rcases Finset.card_eq_one.mp hc1 with ⟨j', rfl⟩
        have : j = j' := Finset.mem_singleton.mp hjK
        subst this; exact hKnot (by simp)
      · by_cases hct : K.card = t
        · exact hKnot (by simp [Finset.eq_univ_of_card K (by simpa using hct)])
        · exact hKnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩))
    · simp [hjK]
  rw [hsub, Finset.sum_union hdisj, hpair] at hdeg
  exact hdeg

/-- Cardinality-graded expansion of `∏ j : Fin t, (q + Δ j)` into orders `0, 1, 2, ≥ 3`. -/
private lemma prod_add_card_split {t : ℕ} (q : ℝ) (Δ : Fin t → ℝ) :
    ∏ j : Fin t, (q + Δ j) =
      q ^ t + q ^ (t - 1) * (∑ j : Fin t, Δ j) +
      q ^ (t - 2) * (∑ A ∈ (Finset.univ : Finset (Fin t)).powerset.filter (fun A => A.card = 2), ∏ j ∈ A, Δ j) +
      ∑ A ∈ (Finset.univ : Finset (Fin t)).powerset.filter (fun A => 3 ≤ A.card),
        q ^ (t - A.card) * ∏ j ∈ A, Δ j := by
  have hprod_exp : ∏ j : Fin t, (q + Δ j) =
      ∑ A ∈ (Finset.univ : Finset (Fin t)).powerset, q ^ (t - A.card) * ∏ j ∈ A, Δ j := by
    have h1 : ∏ j : Fin t, (q + Δ j) = ∏ j ∈ (Finset.univ : Finset (Fin t)), (Δ j + q) :=
      Finset.prod_congr rfl (fun j _ => add_comm q (Δ j))
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [Finset.prod_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, mul_comm]
  rw [hprod_exp]
  let P012 := (Finset.univ : Finset (Fin t)).powerset.filter (fun A => A.card ≤ 2)
  let P3 := (Finset.univ : Finset (Fin t)).powerset.filter (fun A => 3 ≤ A.card)
  let P0 := (Finset.univ : Finset (Fin t)).powerset.filter (fun A => A.card = 0)
  let P1 := (Finset.univ : Finset (Fin t)).powerset.filter (fun A => A.card = 1)
  let P2 := (Finset.univ : Finset (Fin t)).powerset.filter (fun A => A.card = 2)
  have hdisj : Disjoint P012 P3 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  have hunion : P012 ∪ P3 = (Finset.univ : Finset (Fin t)).powerset := by
    ext A; simp only [P012, P3, Finset.mem_union, Finset.mem_filter]; constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases h2 : A.card ≤ 2
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨h, by omega⟩
  have h012 : P012 = (P0 ∪ P1) ∪ P2 := by
    ext A
    simp only [P012, P0, P1, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_univ, true_and]
    omega
  have hd01 : Disjoint P0 P1 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  have hd012 : Disjoint (P0 ∪ P1) P2 := Finset.disjoint_left.mpr (fun A h1 h2 => by
    simp only [P0, P1, P2, Finset.mem_union, Finset.mem_filter] at h1 h2; omega)
  have hP0 : ∑ A ∈ P0, q ^ (t - A.card) * ∏ j ∈ A, Δ j = q ^ t := by
    have : P0 = {∅} := by ext A; simp [P0, Finset.card_eq_zero]
    rw [this]; simp
  have hP1 : ∑ A ∈ P1, q ^ (t - A.card) * ∏ j ∈ A, Δ j = q ^ (t - 1) * ∑ j : Fin t, Δ j := by
    have : P1 = (Finset.univ : Finset (Fin t)).image (fun j => ({j} : Finset (Fin t))) := by
      ext A; simp only [P1, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_image, Finset.mem_univ, Finset.card_eq_one]; tauto
    rw [this, Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h), Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by simp)
  have hP2 : ∑ A ∈ P2, q ^ (t - A.card) * ∏ j ∈ A, Δ j = q ^ (t - 2) * ∑ A ∈ P2, ∏ j ∈ A, Δ j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun A hA => by rw [(Finset.mem_filter.mp hA).2])
  calc ∑ A ∈ (Finset.univ : Finset (Fin t)).powerset, q ^ (t - A.card) * ∏ j ∈ A, Δ j
      = ∑ A ∈ P012 ∪ P3, q ^ (t - A.card) * ∏ j ∈ A, Δ j := by rw [hunion]
    _ = (∑ A ∈ P012, q ^ (t - A.card) * ∏ j ∈ A, Δ j) + ∑ A ∈ P3, q ^ (t - A.card) * ∏ j ∈ A, Δ j :=
        Finset.sum_union hdisj
    _ = ((∑ A ∈ P0, q ^ (t - A.card) * ∏ j ∈ A, Δ j) + ∑ A ∈ P1, q ^ (t - A.card) * ∏ j ∈ A, Δ j) +
        (∑ A ∈ P2, q ^ (t - A.card) * ∏ j ∈ A, Δ j) + ∑ A ∈ P3, q ^ (t - A.card) * ∏ j ∈ A, Δ j := by
        rw [h012, Finset.sum_union hd012, Finset.sum_union hd01]
    _ = q ^ t + q ^ (t - 1) * (∑ j : Fin t, Δ j) + q ^ (t - 2) * (∑ A ∈ P2, ∏ j ∈ A, Δ j) +
        ∑ A ∈ P3, q ^ (t - A.card) * ∏ j ∈ A, Δ j := by rw [hP0, hP1, hP2]

/-- Lipschitz monotonicity helper on `[0, zStar]` for `MainTheorem4A`. -/
private lemma sigPoly_local_lip_ge {t : ℕ} (ht : 3 ≤ t) {c : ℝ} (hc : 0 < c)
    (W : RealWeightProfile t c) (hW : W.Valid) {z : ℝ}
    (hz0 : 0 ≤ z) (hzz : z ≤ (ThetaSunReal t c)⁻¹)
    (hclose :
      let zStar := (ThetaSunReal t c)⁻¹
      let M_w := max 1 (c + 1)
      let Z_max := max 1 zStar
      let L_tot := ((disjointFamilies t).card : ℝ) * ((2 ^ t : ℝ) * M_w ^ (2 ^ t)) * ((2 ^ t : ℝ) * Z_max ^ (2 ^ t))
      L_tot * (|W.w Finset.univ - xSunReal t c| + ∑ J ∈ nonSunSigs t, W.w J) ≤ xSunReal t c) :
    sigPoly W.w (ThetaSunReal t c)⁻¹ ≤ sigPoly W.w z := by
  rcases sunU_spec (by omega : 2 ≤ t) with ⟨hu1, _, hden⟩
  rcases ThetaSunReal_spec (by omega : 2 ≤ t) hc with ⟨hx_pos, hx_lt, _, _, hTh_gt, _, _, _⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hTh_pos : 0 < ThetaSunReal t c := lt_trans hc hTh_gt
  set zStar : ℝ := (ThetaSunReal t c)⁻¹
  have hzStar_pos : 0 < zStar := inv_pos.mpr hTh_pos
  set xStar : ℝ := xSunReal t c
  set qStar : ℝ := (sunU t)⁻¹
  have hqStar_pos : 0 < qStar := inv_pos.mpr (by linarith)
  have h1_sub : 1 - (c - xStar) * zStar = qStar := by
    dsimp [xStar, zStar, qStar]; unfold xSunReal ThetaSunReal
    field_simp [ne_of_gt hc, ne_of_gt ht_pos, ne_of_gt (by linarith : 0 < sunU t), ne_of_gt hden]; ring
  set δx : ℝ := W.w Finset.univ - xStar
  set S_ns : ℝ := ∑ J ∈ nonSunSigs t, W.w J
  have hSns_nn : 0 ≤ S_ns := Finset.sum_nonneg (fun J _ => hW.2.1 J)
  have hnorm_nn : 0 ≤ |δx| + S_ns := add_nonneg (abs_nonneg δx) hSns_nn
  let r_ns : Fin t → ℝ := fun j => ∑ J ∈ nonSunSigs t, if j ∈ J then W.w J else 0
  have hr_ns_nn : ∀ j, 0 ≤ r_ns j := fun j => Finset.sum_nonneg (fun J _ => by split_ifs <;> [exact hW.2.1 J; exact le_rfl])
  have hr_ns_le : ∀ j, r_ns j ≤ S_ns := fun j =>
    Finset.sum_le_sum (fun J _ => by split_ifs <;> [exact le_rfl; exact hW.2.1 J])
  have hsing_eq : ∀ j : Fin t, W.w {j} = (c - xStar) - δx - r_ns j := fun j => by
    have hdeg := realWeightProfile_deg_split ht W hW j; dsimp [δx, r_ns]; linarith
  set M_w : ℝ := max 1 (c + 1)
  have hMw1 : 1 ≤ M_w := le_max_left _ _
  set Z_max : ℝ := max 1 zStar
  have hZmax1 : 1 ≤ Z_max := le_max_left _ _
  let L_tot : ℝ := ((disjointFamilies t).card : ℝ) * ((2 ^ t : ℝ) * M_w ^ (2 ^ t)) * ((2 ^ t : ℝ) * Z_max ^ (2 ^ t))
  have hsun_diff : xStar * (zStar - z) ≤ sigPoly (realSunWeight t c) z - sigPoly (realSunWeight t c) zStar := by
    have hq_z : 0 < 1 - (c - xStar) * z := by
      have : (c - xStar) * z ≤ (c - xStar) * zStar := mul_le_mul_of_nonneg_left hzz (le_of_lt (sub_pos.mpr hx_lt))
      linarith
    rw [sigPoly_realSunWeight (by omega) (ne_of_gt hq_z),
      sigPoly_realSunWeight (by omega) (by rw [h1_sub]; exact ne_of_gt hqStar_pos)]
    unfold sunflowerPoly
    have hpow_ge : (1 - (c - xStar) * zStar) ^ t ≤ (1 - (c - xStar) * z) ^ t :=
      pow_le_pow_left₀ (by linarith) (by nlinarith [sub_pos.mpr hx_lt]) t
    linarith
  have hw_diff : ∀ J : Finset (Fin t), |W.w J - realSunWeight t c J| ≤ |δx| + S_ns := by
    intro J
    by_cases hJu : J = Finset.univ
    · subst hJu; simp only [realSunWeight, ite_true]; dsimp [δx]; linarith
    · by_cases hJ1 : J.card = 1
      · rcases Finset.card_eq_one.mp hJ1 with ⟨j, rfl⟩
        simp only [realSunWeight, hJu, ite_false, Finset.card_singleton, ite_true]
        rw [hsing_eq j, show (c - xStar) - δx - r_ns j - (c - xStar) = -(δx + r_ns j) by ring, abs_neg]
        have := abs_add_le δx (r_ns j); rw [abs_of_nonneg (hr_ns_nn j)] at this; linarith [hr_ns_le j]
      · by_cases hJ0 : J = ∅
        · subst hJ0; simp [realSunWeight, hJu, hW.1]; exact hnorm_nn
        · have hJpos : 1 ≤ J.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hJ0)
          have hJlt : J.card < t := by
            have hle : J.card ≤ t := by simpa using Finset.card_le_univ J
            by_contra hge; exact hJu (Finset.eq_univ_of_card J (by simpa using (by omega : J.card = t)))
          have hmem : J ∈ nonSunSigs t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hJlt⟩
          simp only [realSunWeight, hJu, hJ1, ite_false, sub_zero, abs_of_nonneg (hW.2.1 J)]
          linarith [Finset.single_le_sum (fun K _ => hW.2.1 K) hmem, abs_nonneg δx]
  have hw_bd : ∀ J : Finset (Fin t), |(-W.w J)| ≤ M_w ∧ |(-realSunWeight t c J)| ≤ M_w := by
    intro J
    have hWle : W.w J ≤ c := by
      by_cases hJ0 : J = ∅
      · subst hJ0; rw [hW.1]; exact le_of_lt hc
      · rcases Finset.nonempty_iff_ne_empty.mpr hJ0 with ⟨j, hjJ⟩
        have h1 : W.w J ≤ ∑ K : Finset (Fin t), (if j ∈ K then W.w K else 0) := by
          simpa [hjJ] using Finset.single_le_sum (f := fun K => if j ∈ K then W.w K else 0)
            (fun K _ => by split_ifs <;> [exact hW.2.1 K; exact le_rfl]) (Finset.mem_univ J)
        linarith [hW.2.2 j]
    have hSun_nn : 0 ≤ realSunWeight t c J := by unfold realSunWeight; split_ifs <;> linarith
    have hSun_le : realSunWeight t c J ≤ c := by unfold realSunWeight; split_ifs <;> linarith
    exact ⟨by rw [abs_neg, abs_of_nonneg (hW.2.1 J)]; exact le_trans (by linarith) (le_max_right 1 _),
           by rw [abs_neg, abs_of_nonneg hSun_nn]; exact le_trans (by linarith) (le_max_right 1 _)⟩
  have hdiff_bound : |(sigPoly W.w z - sigPoly (realSunWeight t c) z) -
      (sigPoly W.w zStar - sigPoly (realSunWeight t c) zStar)| ≤ L_tot * (|δx| + S_ns) * (zStar - z) := by
    have hrew : (sigPoly W.w z - sigPoly (realSunWeight t c) z) -
        (sigPoly W.w zStar - sigPoly (realSunWeight t c) zStar) =
        ∑ ℱ ∈ disjointFamilies t,
          ((∏ J ∈ ℱ, (-W.w J)) - (∏ J ∈ ℱ, (-realSunWeight t c J))) * (z ^ ℱ.card - zStar ^ ℱ.card) := by
      unfold sigPoly sigPolyOn disjointFamilies
      have hfac : ∀ (w : Finset (Fin t) → ℝ) (z' : ℝ) (ℱ : Finset (Finset (Fin t))),
          ∏ J ∈ ℱ, (-w J * z') = (∏ J ∈ ℱ, (-w J)) * z' ^ ℱ.card := fun w z' ℱ => by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
      simp_rw [hfac, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun ℱ _ => by ring)
    rw [hrew]
    have hterm : ∀ ℱ ∈ disjointFamilies t,
        |((∏ J ∈ ℱ, (-W.w J)) - (∏ J ∈ ℱ, (-realSunWeight t c J))) * (z ^ ℱ.card - zStar ^ ℱ.card)| ≤
          ((2 ^ t : ℝ) * M_w ^ (2 ^ t)) * ((2 ^ t : ℝ) * Z_max ^ (2 ^ t)) * (|δx| + S_ns) * (zStar - z) := by
      intro ℱ _; rw [abs_mul]
      have hFc : ℱ.card ≤ 2 ^ t := by
        simpa [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] using Finset.card_le_univ ℱ
      have hFcR : (ℱ.card : ℝ) ≤ (2 ^ t : ℝ) := by exact_mod_cast hFc
      have h1 := abs_prod_sub_prod_le ℱ (fun J => -W.w J) (fun J => -realSunWeight t c J) hMw1
        hnorm_nn (fun J _ => (hw_bd J).1) (fun J _ => (hw_bd J).2)
        (fun J _ => by rw [show -W.w J - -realSunWeight t c J = -(W.w J - realSunWeight t c J) by ring, abs_neg]; exact hw_diff J)
      have h1' : |∏ J ∈ ℱ, (-W.w J) - ∏ J ∈ ℱ, (-realSunWeight t c J)| ≤ ((2 ^ t : ℝ) * M_w ^ (2 ^ t)) * (|δx| + S_ns) :=
        le_trans h1 (mul_le_mul_of_nonneg_right (mul_le_mul hFcR (pow_le_pow_right₀ hMw1 hFc) (by positivity) (by positivity)) hnorm_nn)
      have h2 := abs_pow_sub_pow_le ℱ.card hz0 (le_of_lt hzStar_pos)
        (le_trans hzz (le_max_right 1 zStar)) (le_max_right 1 zStar) hZmax1
      rw [show |z - zStar| = zStar - z by rw [abs_sub_comm, abs_of_nonneg (by linarith)]] at h2
      have h2' : |z ^ ℱ.card - zStar ^ ℱ.card| ≤ ((2 ^ t : ℝ) * Z_max ^ (2 ^ t)) * (zStar - z) :=
        le_trans h2 (mul_le_mul_of_nonneg_right (mul_le_mul hFcR (pow_le_pow_right₀ hZmax1 hFc) (by positivity) (by positivity)) (by linarith))
      linarith [mul_le_mul h1' h2' (abs_nonneg _) (by positivity)]
    calc _ ≤ ∑ ℱ ∈ disjointFamilies t, |((∏ J ∈ ℱ, (-W.w J)) - (∏ J ∈ ℱ, (-realSunWeight t c J))) * (z ^ ℱ.card - zStar ^ ℱ.card)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ℱ ∈ disjointFamilies t, (((2 ^ t : ℝ) * M_w ^ (2 ^ t)) * ((2 ^ t : ℝ) * Z_max ^ (2 ^ t)) * (|δx| + S_ns) * (zStar - z)) :=
          Finset.sum_le_sum hterm
      _ = L_tot * (|δx| + S_ns) * (zStar - z) := by simp [L_tot]; ring
  have hdiff_lb := (abs_le.mp hdiff_bound).1
  nlinarith

/-- Multi-signature (`≥ 2` disjoint shared blocks) remainder bound for `sigPoly` at `zStar`. -/
private lemma sigPoly_decomp_piece3 {t : ℕ} (ht : 3 ≤ t) {c : ℝ}
    (W : RealWeightProfile t c) (hW : W.Valid) {zStar qStar M_q : ℝ}
    (hzStar_pos : 0 < zStar) (hqStar_pos : 0 < qStar) (hqStar_lt1 : qStar < 1)
    (hSns_le1 : ∑ J ∈ nonSunSigs t, W.w J ≤ 1)
    (hqj_ge : ∀ j : Fin t, qStar / 2 ≤ 1 - W.w {j} * zStar)
    (hqj_le : ∀ j : Fin t, |1 - W.w {j} * zStar| ≤ M_q) :
    let qj : Fin t → ℝ := fun j => 1 - W.w {j} * zStar
    let S_ns : ℝ := ∑ J ∈ nonSunSigs t, W.w J
    let K_p3 : ℝ := M_q ^ t *
      (((Finset.univ : Finset (Finset (Fin t))).filter (fun J => 2 ≤ J.card)).powerset.card : ℝ) *
      (max 1 (zStar / (qStar / 2) ^ t)) ^ (2 ^ t)
    |sigPoly W.w zStar - ((∏ j : Fin t, qj j) - W.w Finset.univ * zStar -
      ∑ J ∈ nonSunSigs t, W.w J * zStar * ∏ j ∈ Finset.univ \ J, qj j)| ≤ K_p3 * S_ns ^ 2 := by
  intro qj S_ns K_p3
  have hSns_nn : 0 ≤ S_ns := Finset.sum_nonneg (fun J _ => hW.2.1 J)
  have hqj_pos : ∀ j, 0 < qj j := fun j => lt_of_lt_of_le (by positivity) (hqj_ge j)
  have hpart := sigPoly_eq_prod_mul_disjointPartition W.w zStar (fun j => ne_of_gt (hqj_pos j))
  dsimp only at hpart
  set 𝒯 := (Finset.univ : Finset (Finset (Fin t))).filter (fun J => 2 ≤ J.card)
  set y : Finset (Fin t) → ℝ := fun J => W.w J * zStar / ∏ j ∈ J, qj j
  set 𝒟 := 𝒯.powerset.filter IsPairwiseDisjoint
  let 𝒟01 : Finset (Finset (Finset (Fin t))) :=
    insert ∅ (insert {Finset.univ} ((nonSunSigs t).image (fun J => ({J} : Finset (Finset (Fin t))))))
  have h𝒟01_sub : 𝒟01 ⊆ 𝒟 := by
    intro 𝒢 h𝒢; simp only [𝒟01, Finset.mem_insert, Finset.mem_image] at h𝒢
    rcases h𝒢 with rfl | rfl | ⟨J, hJ, rfl⟩
    · simp [𝒟, IsPairwiseDisjoint]
    · simp only [𝒟, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff,
        𝒯, Finset.mem_univ, true_and, Finset.card_univ, Fintype.card_fin]
      exact ⟨by omega, fun J₁ h1 J₂ h2 hne => by
        rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2] at hne; exact absurd rfl hne⟩
    · simp only [𝒟, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff,
        𝒯, Finset.mem_univ, true_and]
      exact ⟨(Finset.mem_filter.mp hJ).2.1, fun J₁ h1 J₂ h2 hne => by
        rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2] at hne; exact absurd rfl hne⟩
  have hsplit_Z : disjointPartition 𝒯 y =
      1 - y Finset.univ - (∑ J ∈ nonSunSigs t, y J) + ∑ 𝒢 ∈ 𝒟 \ 𝒟01, ∏ J ∈ 𝒢, (-y J) := by
    unfold disjointPartition; rw [← Finset.sum_sdiff h𝒟01_sub]
    have h01_eq : ∑ 𝒢 ∈ 𝒟01, ∏ J ∈ 𝒢, (-y J) = 1 - y Finset.univ - ∑ J ∈ nonSunSigs t, y J := by
      have hnot1 : (∅ : Finset (Finset (Fin t))) ∉
          insert ({Finset.univ} : Finset (Finset (Fin t)))
            ((nonSunSigs t).image (fun J => ({J} : Finset (Finset (Fin t))))) := by simp
      have hnot2 : ({Finset.univ} : Finset (Finset (Fin t))) ∉
          (nonSunSigs t).image (fun J => ({J} : Finset (Finset (Fin t)))) := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨J, hJ, hEq⟩
        have hJu : J = Finset.univ := Finset.singleton_injective hEq
        have hcard := (Finset.mem_filter.mp hJ).2.2; rw [hJu, Finset.card_univ, Fintype.card_fin] at hcard; omega
      rw [show 𝒟01 = insert ∅ (insert {Finset.univ}
          ((nonSunSigs t).image (fun J => ({J} : Finset (Finset (Fin t)))))) from rfl,
        Finset.sum_insert hnot1, Finset.sum_insert hnot2,
        Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h)]
      simp [Finset.sum_neg_distrib]; ring
    linarith
  have hdiff_eq : sigPoly W.w zStar - ((∏ j : Fin t, qj j) - W.w Finset.univ * zStar -
      ∑ J ∈ nonSunSigs t, W.w J * zStar * ∏ j ∈ Finset.univ \ J, qj j) =
      (∏ j : Fin t, qj j) * ∑ 𝒢 ∈ 𝒟 \ 𝒟01, ∏ J ∈ 𝒢, (-y J) := by
    have hprod_mul_Z : (∏ j : Fin t, qj j) * disjointPartition 𝒯 y =
        (∏ j : Fin t, qj j) - W.w Finset.univ * zStar -
          (∑ J ∈ nonSunSigs t, W.w J * zStar * ∏ j ∈ Finset.univ \ J, qj j) +
          (∏ j : Fin t, qj j) * ∑ 𝒢 ∈ 𝒟 \ 𝒟01, ∏ J ∈ 𝒢, (-y J) := by
      rw [hsplit_Z, mul_add, mul_sub, mul_sub, mul_one]
      have hy_u : (∏ j : Fin t, qj j) * y Finset.univ = W.w Finset.univ * zStar := by
        dsimp [y]; exact mul_div_cancel₀ _ (Finset.prod_ne_zero_iff.mpr (fun j _ => ne_of_gt (hqj_pos j)))
      have hy_ns : (∏ j : Fin t, qj j) * ∑ J ∈ nonSunSigs t, y J =
          ∑ J ∈ nonSunSigs t, W.w J * zStar * ∏ j ∈ Finset.univ \ J, qj j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun J _ => ?_)
        have hpart_J : ∏ j : Fin t, qj j = (∏ j ∈ Finset.univ \ J, qj j) * ∏ j ∈ J, qj j := by
          rw [← Finset.prod_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset (Finset.subset_univ J)]
        dsimp [y]; rw [hpart_J, mul_assoc, mul_div_cancel₀ _ (Finset.prod_ne_zero_iff.mpr (fun j _ => ne_of_gt (hqj_pos j)))]; ring
      rw [hy_u, hy_ns]
    have hpart' : sigPoly W.w zStar = (∏ j : Fin t, qj j) * disjointPartition 𝒯 y := hpart
    rw [hpart', hprod_mul_Z]; ring
  rw [hdiff_eq, abs_mul]
  have hprod_le : |∏ j : Fin t, qj j| ≤ M_q ^ t := by
    rw [Finset.abs_prod]
    calc ∏ j : Fin t, |qj j| ≤ ∏ _j : Fin t, M_q := real_prod_le_prod Finset.univ (fun j _ => abs_nonneg (qj j)) (fun j _ => hqj_le j)
      _ = M_q ^ t := by simp
  have hterm_le : ∀ 𝒢 ∈ 𝒟 \ 𝒟01, |∏ J ∈ 𝒢, (-y J)| ≤ (max 1 (zStar / (qStar / 2) ^ t)) ^ (2 ^ t) * S_ns ^ 2 := by
    intro 𝒢 h𝒢
    have h𝒢𝒟 := (Finset.mem_sdiff.mp h𝒢).1; have h𝒢not := (Finset.mem_sdiff.mp h𝒢).2
    have h𝒢sub : 𝒢 ⊆ 𝒯 := Finset.mem_powerset.mp (Finset.mem_filter.mp h𝒢𝒟).1
    have h𝒢disj : IsPairwiseDisjoint 𝒢 := (Finset.mem_filter.mp h𝒢𝒟).2
    have hcard2 : 2 ≤ 𝒢.card := by
      by_contra hlt; push Not at hlt
      interval_cases hc𝒢 : 𝒢.card
      · exact h𝒢not (by simp [𝒟01, Finset.card_eq_zero.mp hc𝒢])
      · rcases Finset.card_eq_one.mp hc𝒢 with ⟨J, rfl⟩
        have hJ2 := (Finset.mem_filter.mp (h𝒢sub (Finset.mem_singleton_self J))).2
        by_cases hJu : J = Finset.univ
        · subst hJu; exact h𝒢not (by simp [𝒟01])
        · have hJlt : J.card < t := by
            have hle : J.card ≤ t := by simpa using Finset.card_le_univ J
            by_contra hge; exact hJu (Finset.eq_univ_of_card J (by simpa using (by omega : J.card = t)))
          exact h𝒢not (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ2, hJlt⟩, rfl⟩)))
    have hmem_ns : ∀ J ∈ 𝒢, J ∈ nonSunSigs t := by
      intro J hJ
      have hJ2 := (Finset.mem_filter.mp (h𝒢sub hJ)).2
      have hJne_u : J ≠ Finset.univ := by
        intro hJu; subst hJu
        have hcard_er : 1 ≤ (𝒢.erase Finset.univ).card := by rw [Finset.card_erase_of_mem hJ]; omega
        rcases Finset.card_pos.mp hcard_er with ⟨K, hK⟩
        have hK2 := (Finset.mem_filter.mp (h𝒢sub (Finset.mem_of_mem_erase hK))).2
        rcases Finset.card_pos.mp (by omega : 0 < K.card) with ⟨j, hjK⟩
        exact Finset.disjoint_left.mp (h𝒢disj Finset.univ hJ K (Finset.mem_of_mem_erase hK)
          (Ne.symm (Finset.ne_of_mem_erase hK))) (Finset.mem_univ j) hjK
      have hJlt : J.card < t := by
        have hle : J.card ≤ t := by simpa using Finset.card_le_univ J
        by_contra hge; exact hJne_u (Finset.eq_univ_of_card J (by simpa using (by omega : J.card = t)))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ2, hJlt⟩
    have hy_le : ∀ J ∈ 𝒢, |(-y J)| ≤ max 1 (zStar / (qStar / 2) ^ t) * S_ns := by
      intro J hJ
      have hw_le : W.w J ≤ S_ns := Finset.single_le_sum (fun K _ => hW.2.1 K) (hmem_ns J hJ)
      have hden_ge : (qStar / 2) ^ t ≤ ∏ j ∈ J, qj j := by
        calc (qStar / 2) ^ t ≤ (qStar / 2) ^ J.card :=
              pow_le_pow_of_le_one (by positivity) (by linarith) (by simpa using Finset.card_le_univ J)
          _ = ∏ _j ∈ J, (qStar / 2) := (Finset.prod_const _).symm
          _ ≤ ∏ j ∈ J, qj j := real_prod_le_prod J (fun _ _ => by positivity) (fun j _ => hqj_ge j)
      rw [abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg (hW.2.1 J) (le_of_lt hzStar_pos))
        (Finset.prod_nonneg (fun j _ => le_of_lt (hqj_pos j))))]
      have h1 : W.w J * zStar / ∏ j ∈ J, qj j ≤ S_ns * zStar / (qStar / 2) ^ t :=
        div_le_div₀ (mul_nonneg hSns_nn (le_of_lt hzStar_pos))
          (mul_le_mul_of_nonneg_right hw_le (le_of_lt hzStar_pos)) (by positivity) hden_ge
      have h2 : S_ns * zStar / (qStar / 2) ^ t = (zStar / (qStar / 2) ^ t) * S_ns := by ring
      rw [h2] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_right 1 _) hSns_nn)
    rw [Finset.abs_prod]
    calc ∏ J ∈ 𝒢, |(-y J)| ≤ ∏ _J ∈ 𝒢, (max 1 (zStar / (qStar / 2) ^ t) * S_ns) :=
          real_prod_le_prod 𝒢 (fun J _ => abs_nonneg (-y J)) hy_le
      _ = (max 1 (zStar / (qStar / 2) ^ t)) ^ 𝒢.card * S_ns ^ 𝒢.card := by rw [Finset.prod_const, mul_pow]
      _ ≤ (max 1 (zStar / (qStar / 2) ^ t)) ^ (2 ^ t) * S_ns ^ 2 := by
          have hGc : 𝒢.card ≤ 2 ^ t := by
            simpa [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] using Finset.card_le_univ 𝒢
          exact mul_le_mul (pow_le_pow_right₀ (le_max_left _ _) hGc)
            (pow_le_pow_of_le_one hSns_nn hSns_le1 hcard2) (pow_nonneg hSns_nn _) (by positivity)
  have hsum_abs : |∑ 𝒢 ∈ 𝒟 \ 𝒟01, ∏ J ∈ 𝒢, (-y J)| ≤
      (𝒯.powerset.card : ℝ) * ((max 1 (zStar / (qStar / 2) ^ t)) ^ (2 ^ t) * S_ns ^ 2) := by
    calc _ ≤ ∑ 𝒢 ∈ 𝒟 \ 𝒟01, |∏ J ∈ 𝒢, (-y J)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _𝒢 ∈ 𝒟 \ 𝒟01, ((max 1 (zStar / (qStar / 2) ^ t)) ^ (2 ^ t) * S_ns ^ 2) := Finset.sum_le_sum hterm_le
      _ = ((𝒟 \ 𝒟01).card : ℝ) * ((max 1 (zStar / (qStar / 2) ^ t)) ^ (2 ^ t) * S_ns ^ 2) := by simp
      _ ≤ (𝒯.powerset.card : ℝ) * ((max 1 (zStar / (qStar / 2) ^ t)) ^ (2 ^ t) * S_ns ^ 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.sdiff_subset.trans (Finset.filter_subset _ _))) (by positivity)
  have hMq_nn : 0 ≤ M_q := le_trans (by positivity) (le_trans (hqj_ge ⟨0, by omega⟩) (le_trans (le_abs_self _) (hqj_le ⟨0, by omega⟩)))
  calc |∏ j : Fin t, qj j| * |∑ 𝒢 ∈ 𝒟 \ 𝒟01, ∏ J ∈ 𝒢, (-y J)|
      ≤ M_q ^ t * ((𝒯.powerset.card : ℝ) * ((max 1 (zStar / (qStar / 2) ^ t)) ^ (2 ^ t) * S_ns ^ 2)) :=
        mul_le_mul hprod_le hsum_abs (abs_nonneg _) (pow_nonneg hMq_nn t)
    _ = K_p3 * S_ns ^ 2 := by dsimp [K_p3]; ring

private lemma local_piece2_abs {t : ℕ} {c : ℝ}
    (W : RealWeightProfile t c) (hW : W.Valid)
    {zStar qStar M_q δx S_ns : ℝ} (hzStar_pos : 0 < zStar) (hqStar_pos : 0 < qStar)
    (hqStar_lt1 : qStar < 1) (hMq1 : 1 ≤ M_q) (hSns_nn : 0 ≤ S_ns)
    (hSns_eq : S_ns = ∑ J ∈ nonSunSigs t, W.w J)
    {qj Δ : Fin t → ℝ}
    (hqj_eq : ∀ j, qj j = qStar + Δ j)
    (hqj_le_Mq : ∀ j, |qj j| ≤ M_q)
    (hΔ_abs : ∀ j, |Δ j| ≤ (|δx| + S_ns) * zStar) :
    |∑ J ∈ nonSunSigs t, W.w J * zStar *
        ((∏ j ∈ Finset.univ \ J, qj j) - qStar ^ (t - J.card))| ≤
      (zStar ^ 2 * ((t : ℝ) * M_q ^ t)) * (|δx| + S_ns) * S_ns := by
  have hnorm_nn : 0 ≤ |δx| + S_ns := add_nonneg (abs_nonneg δx) hSns_nn
  have hterm : ∀ J ∈ nonSunSigs t,
      |W.w J * zStar * ((∏ j ∈ Finset.univ \ J, qj j) - qStar ^ (t - J.card))| ≤
        W.w J * ((zStar ^ 2 * ((t : ℝ) * M_q ^ t)) * (|δx| + S_ns)) := by
    intro J _
    have hqpow : qStar ^ (t - J.card) = ∏ _j ∈ Finset.univ \ J, qStar := by
      rw [Finset.prod_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    rw [hqpow, abs_mul, abs_of_nonneg (mul_nonneg (hW.2.1 J) (le_of_lt hzStar_pos))]
    have hlip := abs_prod_sub_prod_le (Finset.univ \ J) qj (fun _ => qStar) hMq1
      (mul_nonneg hnorm_nn (le_of_lt hzStar_pos))
      (fun j _ => hqj_le_Mq j)
      (fun _ _ => by rw [abs_of_pos hqStar_pos]; exact le_trans (le_of_lt hqStar_lt1) hMq1)
      (fun j _ => by rw [hqj_eq j, add_sub_cancel_left]; exact hΔ_abs j)
    have hcard_le : ((Finset.univ \ J).card : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast (Finset.card_le_univ (Finset.univ \ J)).trans_eq (by simp)
    have hpow_le : M_q ^ (Finset.univ \ J).card ≤ M_q ^ t :=
      pow_le_pow_right₀ hMq1 ((Finset.card_le_univ _).trans_eq (by simp))
    have hbound : |∏ j ∈ Finset.univ \ J, qj j - ∏ _j ∈ Finset.univ \ J, qStar| ≤
        (t : ℝ) * M_q ^ t * ((|δx| + S_ns) * zStar) :=
      le_trans hlip (mul_le_mul_of_nonneg_right
        (mul_le_mul hcard_le hpow_le (by positivity) (by positivity)) (by positivity))
    have hmul := mul_le_mul_of_nonneg_left hbound (mul_nonneg (hW.2.1 J) (le_of_lt hzStar_pos))
    have hrhs : W.w J * zStar * ((t : ℝ) * M_q ^ t * ((|δx| + S_ns) * zStar)) =
        W.w J * ((zStar ^ 2 * ((t : ℝ) * M_q ^ t)) * (|δx| + S_ns)) := by ring
    linarith
  calc _ ≤ ∑ J ∈ nonSunSigs t, |W.w J * zStar * ((∏ j ∈ Finset.univ \ J, qj j) - qStar ^ (t - J.card))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ J ∈ nonSunSigs t, W.w J * ((zStar ^ 2 * ((t : ℝ) * M_q ^ t)) * (|δx| + S_ns)) := Finset.sum_le_sum hterm
    _ = S_ns * ((zStar ^ 2 * ((t : ℝ) * M_q ^ t)) * (|δx| + S_ns)) := by rw [← Finset.sum_mul, ← hSns_eq]
    _ = (zStar ^ 2 * ((t : ℝ) * M_q ^ t)) * (|δx| + S_ns) * S_ns := by ring

private lemma local_order1_lb {t : ℕ} {c : ℝ} (ht : 3 ≤ t)
    (W : RealWeightProfile t c) (hW : W.Valid)
    {zStar qStar cMin δx S_ns : ℝ}
    (htqStar : (t : ℝ) * qStar ^ (t - 1) = 1)
    (hSns_eq : S_ns = ∑ J ∈ nonSunSigs t, W.w J)
    (hcMin_le : ∀ J ∈ nonSunSigs t, cMin ≤ zStar * ((J.card : ℝ) / (t : ℝ) - qStar ^ (t - J.card))) :
    cMin * S_ns ≤
      qStar ^ (t - 1) *
          (∑ j : Fin t, (δx + ∑ J ∈ nonSunSigs t, if j ∈ J then W.w J else 0) * zStar) -
        δx * zStar -
        ∑ J ∈ nonSunSigs t, W.w J * zStar * qStar ^ (t - J.card) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hsumΔ : ∑ j : Fin t, (δx + ∑ J ∈ nonSunSigs t, if j ∈ J then W.w J else 0) * zStar =
      (t : ℝ) * δx * zStar + (∑ j : Fin t, ∑ J ∈ nonSunSigs t, if j ∈ J then W.w J else 0) * zStar := by
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]; ring
  have hsum_rns : (∑ j : Fin t, ∑ J ∈ nonSunSigs t, if j ∈ J then W.w J else 0) =
      ∑ J ∈ nonSunSigs t, (J.card : ℝ) * W.w J := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun J _ => ?_)
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hqtm1 : qStar ^ (t - 1) = (t : ℝ)⁻¹ := by
    calc qStar ^ (t - 1) = (t : ℝ)⁻¹ * ((t : ℝ) * qStar ^ (t - 1)) := by field_simp [ne_of_gt ht_pos]
      _ = (t : ℝ)⁻¹ := by rw [htqStar, mul_one]
  have hrew : qStar ^ (t - 1) *
        (∑ j : Fin t, (δx + ∑ J ∈ nonSunSigs t, if j ∈ J then W.w J else 0) * zStar) -
        δx * zStar -
        ∑ J ∈ nonSunSigs t, W.w J * zStar * qStar ^ (t - J.card) =
        ∑ J ∈ nonSunSigs t, W.w J * (zStar * ((J.card : ℝ) / (t : ℝ) - qStar ^ (t - J.card))) := by
    rw [hsumΔ, hsum_rns, mul_add,
      show qStar ^ (t - 1) * ((t : ℝ) * δx * zStar) = ((t : ℝ) * qStar ^ (t - 1)) * (δx * zStar) by ring,
      htqStar, one_mul, add_sub_cancel_left, hqtm1, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun J _ => by rw [div_eq_mul_inv]; ring)
  rw [hrew, hSns_eq, Finset.mul_sum]
  exact Finset.sum_le_sum (fun J hJ => by linarith [mul_le_mul_of_nonneg_right (hcMin_le J hJ) (hW.2.1 J)])

private lemma local_order2_lb {t : ℕ} {zStar qStar δx S_ns : ℝ}
    (hqStar_pos : 0 < qStar) (hSns_nn : 0 ≤ S_ns)
    {r_ns : Fin t → ℝ} (hr_ns_nn : ∀ j, 0 ≤ r_ns j) (hr_ns_le : ∀ j, r_ns j ≤ S_ns) :
    (((t * (t - 1) / 2 : ℕ) : ℝ) * qStar ^ (t - 2) * zStar ^ 2) * δx ^ 2 -
      (((t * (t - 1) : ℕ) : ℝ) * qStar ^ (t - 2) * zStar ^ 2) * (|δx| + S_ns) * S_ns ≤
      qStar ^ (t - 2) *
        ∑ A ∈ (Finset.univ : Finset (Fin t)).powerset.filter (fun A => A.card = 2),
          ∏ j ∈ A, ((δx + r_ns j) * zStar) := by
  let P2 := (Finset.univ : Finset (Fin t)).powerset.filter (fun A => A.card = 2)
  have hP2_card : P2.card = t * (t - 1) / 2 := by
    have h1 : P2 = (Finset.univ : Finset (Fin t)).powersetCard 2 := by
      ext A; simp [P2, Finset.mem_powersetCard]
    rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]
  have hterm2 : ∀ A ∈ P2, (δx ^ 2 - 2 * |δx| * S_ns) * zStar ^ 2 ≤ ∏ j ∈ A, ((δx + r_ns j) * zStar) := by
    intro A hA
    rcases Finset.card_eq_two.mp (Finset.mem_filter.mp hA).2 with ⟨i, j, hij, rfl⟩
    rw [Finset.prod_pair hij,
      show (δx + r_ns i) * zStar * ((δx + r_ns j) * zStar) =
        (δx ^ 2 + δx * (r_ns i + r_ns j) + r_ns i * r_ns j) * zStar ^ 2 by ring]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg zStar)
    have hcross : -(2 * |δx| * S_ns) ≤ δx * (r_ns i + r_ns j) := by
      have h1 : |δx * (r_ns i + r_ns j)| ≤ |δx| * (2 * S_ns) := by
        rw [abs_mul, abs_of_nonneg (add_nonneg (hr_ns_nn i) (hr_ns_nn j))]
        exact mul_le_mul_of_nonneg_left (by linarith [hr_ns_le i, hr_ns_le j]) (abs_nonneg _)
      linarith [(abs_le.mp h1).1]
    linarith [mul_nonneg (hr_ns_nn i) (hr_ns_nn j)]
  have hsum2 : (P2.card : ℝ) * ((δx ^ 2 - 2 * |δx| * S_ns) * zStar ^ 2) ≤
      ∑ A ∈ P2, ∏ j ∈ A, ((δx + r_ns j) * zStar) := by
    calc _ = ∑ _A ∈ P2, ((δx ^ 2 - 2 * |δx| * S_ns) * zStar ^ 2) := by simp
      _ ≤ ∑ A ∈ P2, ∏ j ∈ A, ((δx + r_ns j) * zStar) := Finset.sum_le_sum hterm2
  have hmul := mul_le_mul_of_nonneg_left hsum2 (pow_nonneg (le_of_lt hqStar_pos) (t - 2))
  have h2divR : (2 : ℝ) * ((t * (t - 1) / 2 : ℕ) : ℝ) ≤ ((t * (t - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_div_le (t * (t - 1)) 2
  rw [hP2_card] at hmul
  have hcr : qStar ^ (t - 2) * (((t * (t - 1) / 2 : ℕ) : ℝ) * (2 * |δx| * S_ns * zStar ^ 2)) ≤
      (((t * (t - 1) : ℕ) : ℝ) * qStar ^ (t - 2) * zStar ^ 2) * (|δx| + S_ns) * S_ns := by
    have h1 : ((t * (t - 1) / 2 : ℕ) : ℝ) * (2 * |δx| * S_ns) ≤
        ((t * (t - 1) : ℕ) : ℝ) * ((|δx| + S_ns) * S_ns) := by
      have ha : (2 : ℝ) * ((t * (t - 1) / 2 : ℕ) : ℝ) * (|δx| * S_ns) ≤
          ((t * (t - 1) : ℕ) : ℝ) * (|δx| * S_ns) :=
        mul_le_mul_of_nonneg_right h2divR (mul_nonneg (abs_nonneg δx) hSns_nn)
      have hb : ((t * (t - 1) : ℕ) : ℝ) * (|δx| * S_ns) ≤
          ((t * (t - 1) : ℕ) : ℝ) * ((|δx| + S_ns) * S_ns) :=
        mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg δx, hSns_nn]) (Nat.cast_nonneg _)
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (le_of_lt hqStar_pos) (t - 2))
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg zStar)
    linarith
  linarith

private lemma local_order3_abs {t : ℕ} {zStar qStar δx S_ns : ℝ}
    (hzStar_pos : 0 < zStar) (hqStar_pos : 0 < qStar) (hqStar_lt1 : qStar < 1)
    (hSns_nn : 0 ≤ S_ns) (hnorm_le1 : |δx| + S_ns ≤ 1)
    {Δ : Fin t → ℝ} (hΔ_abs : ∀ j, |Δ j| ≤ (|δx| + S_ns) * zStar) :
    |∑ A ∈ (Finset.univ : Finset (Fin t)).powerset.filter (fun A => 3 ≤ A.card),
        qStar ^ (t - A.card) * ∏ j ∈ A, Δ j| ≤
      ((2 ^ t : ℝ) * (max 1 zStar) ^ t) * |δx| ^ 3 +
        7 * ((2 ^ t : ℝ) * (max 1 zStar) ^ t) * (|δx| + S_ns) * S_ns := by
  let P3 := (Finset.univ : Finset (Fin t)).powerset.filter (fun A => 3 ≤ A.card)
  have hnorm_nn : 0 ≤ |δx| + S_ns := add_nonneg (abs_nonneg δx) hSns_nn
  have hterm3 : ∀ A ∈ P3, |qStar ^ (t - A.card) * ∏ j ∈ A, Δ j| ≤ (max 1 zStar) ^ t * (|δx| + S_ns) ^ 3 := by
    intro A hA
    have hA3 : 3 ≤ A.card := (Finset.mem_filter.mp hA).2
    have hAt : A.card ≤ t := by simpa using Finset.card_le_univ A
    rw [abs_mul, abs_of_pos (pow_pos hqStar_pos _), Finset.abs_prod]
    have hq_le1 : qStar ^ (t - A.card) ≤ 1 := pow_le_one₀ (le_of_lt hqStar_pos) (le_of_lt hqStar_lt1)
    have hprod_le : ∏ j ∈ A, |Δ j| ≤ ((|δx| + S_ns) * zStar) ^ A.card := by
      calc ∏ j ∈ A, |Δ j| ≤ ∏ _j ∈ A, ((|δx| + S_ns) * zStar) :=
            real_prod_le_prod A (fun j _ => abs_nonneg (Δ j)) (fun j _ => hΔ_abs j)
        _ = ((|δx| + S_ns) * zStar) ^ A.card := Finset.prod_const _
    have hpow_split3 : ((|δx| + S_ns) * zStar) ^ A.card ≤ (max 1 zStar) ^ t * (|δx| + S_ns) ^ 3 := by
      rw [mul_pow, mul_comm]
      exact mul_le_mul (le_trans (pow_le_pow_left₀ (le_of_lt hzStar_pos) (le_max_right 1 zStar) _)
          (pow_le_pow_right₀ (le_max_left 1 zStar) hAt))
        (pow_le_pow_of_le_one hnorm_nn hnorm_le1 hA3) (pow_nonneg hnorm_nn _) (by positivity)
    have h1 : qStar ^ (t - A.card) * ∏ j ∈ A, |Δ j| ≤ 1 * ((max 1 zStar) ^ t * (|δx| + S_ns) ^ 3) :=
      mul_le_mul hq_le1 (le_trans hprod_le hpow_split3) (Finset.prod_nonneg (fun j _ => abs_nonneg (Δ j))) zero_le_one
    linarith
  have hP3_card : (P3.card : ℝ) ≤ (2 ^ t : ℝ) := by
    have h1 : (P3.card : ℝ) ≤ ((Finset.univ : Finset (Fin t)).powerset.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    simpa [Finset.card_powerset, Finset.card_univ, Fintype.card_fin] using h1
  have hsum3 : |∑ A ∈ P3, qStar ^ (t - A.card) * ∏ j ∈ A, Δ j| ≤
      ((2 ^ t : ℝ) * (max 1 zStar) ^ t) * (|δx| + S_ns) ^ 3 := by
    calc _ ≤ ∑ A ∈ P3, |qStar ^ (t - A.card) * ∏ j ∈ A, Δ j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _A ∈ P3, ((max 1 zStar) ^ t * (|δx| + S_ns) ^ 3) := Finset.sum_le_sum hterm3
      _ = (P3.card : ℝ) * ((max 1 zStar) ^ t * (|δx| + S_ns) ^ 3) := by simp
      _ ≤ (2 ^ t : ℝ) * ((max 1 zStar) ^ t * (|δx| + S_ns) ^ 3) := mul_le_mul_of_nonneg_right hP3_card (by positivity)
      _ = ((2 ^ t : ℝ) * (max 1 zStar) ^ t) * (|δx| + S_ns) ^ 3 := by ring
  have hcube : (|δx| + S_ns) ^ 3 ≤ |δx| ^ 3 + 7 * (|δx| + S_ns) * S_ns := by
    have h1 : (|δx| + S_ns) ^ 3 = |δx| ^ 3 + (3 * |δx| ^ 2 + 3 * |δx| * S_ns + S_ns ^ 2) * S_ns := by ring
    have h2 : 3 * |δx| ^ 2 + 3 * |δx| * S_ns + S_ns ^ 2 ≤ 7 * (|δx| + S_ns) := by
      nlinarith [abs_nonneg δx, hSns_nn, hnorm_le1]
    linarith [mul_le_mul_of_nonneg_right h2 hSns_nn]
  linarith [mul_le_mul_of_nonneg_left hcube (by positivity : 0 ≤ (2 ^ t : ℝ) * (max 1 zStar) ^ t)]

private lemma local_combine_algebra
    {P X0 X1 X2 X2s T0 T1 T2 T3 dxZ cMin A2 Kc Kp2 Khi Kp3 S dx : ℝ}
    (h1 : -(Kp3 * S ^ 2) ≤ P - (X0 - X1 - X2))
    (h2 : X2 - X2s ≤ Kp2 * (|dx| + S) * S)
    (h3 : X0 = T0 + T1 + T2 + T3)
    (h4 : X1 = T0 + dxZ)
    (h5 : cMin * S ≤ T1 - dxZ - X2s)
    (h6 : A2 * dx ^ 2 - Kc * (|dx| + S) * S ≤ T2)
    (h7 : -(Khi * |dx| ^ 3 + 7 * Khi * (|dx| + S) * S) ≤ T3)
    (h8 : Kp3 * S ^ 2 ≤ Kp3 * (|dx| + S) * S) :
    cMin * S + A2 * dx ^ 2 - (Kc + Kp2 + 7 * Khi + Kp3) * (|dx| + S) * S - Khi * |dx| ^ 3 ≤ P := by
  linarith

private lemma local_pos_of_margin
    {cMin A2 M1 M2 S dx : ℝ}
    (hcMin : 0 < cMin) (hA2 : 0 < A2) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hS : 0 ≤ S) (hpos : 0 < |dx| + S)
    (h1 : |dx| + S < cMin / (2 * M1 + 1)) (h2 : |dx| + S < A2 / (2 * M2 + 1)) :
    0 < cMin * S + A2 * dx ^ 2 - M1 * (|dx| + S) * S - M2 * |dx| ^ 3 := by
  have hM1_lt : M1 * (|dx| + S) < cMin / 2 := by
    have ha := (lt_div_iff₀ (by linarith : 0 < 2 * M1 + 1)).mp h1
    nlinarith [abs_nonneg dx]
  have hM2_lt : M2 * |dx| < A2 / 2 := by
    have ha := (lt_div_iff₀ (by linarith : 0 < 2 * M2 + 1)).mp h2
    nlinarith [abs_nonneg dx]
  have hsq : |dx| ^ 2 = dx ^ 2 := sq_abs dx
  have hcube : |dx| ^ 3 = |dx| * dx ^ 2 := by rw [pow_succ, hsq]; ring
  rw [hcube]
  rcases eq_or_lt_of_le hS with hS0 | hSpos
  · have hdx2 : 0 < dx ^ 2 := by rw [← hsq]; exact sq_pos_of_pos (by linarith)
    nlinarith
  · nlinarith [sq_nonneg dx]

private lemma local_cMin_exists {t : ℕ} (ht : 3 ≤ t) {c : ℝ} (hc : 0 < c) :
    ∃ cMin : ℝ, 0 < cMin ∧
      ∀ J ∈ nonSunSigs t,
        cMin ≤ (ThetaSunReal t c)⁻¹ * ((J.card : ℝ) / (t : ℝ) - ((sunU t)⁻¹) ^ (t - J.card)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  let slopeOf : ℕ → ℝ := fun k => (ThetaSunReal t c)⁻¹ * ((k : ℝ) / (t : ℝ) - ((sunU t)⁻¹) ^ (t - k))
  have hslope_pos : ∀ k : ℕ, 2 ≤ k → k < t → 0 < slopeOf k := by
    intro k hk2 hkt
    have hpow_eq : ((sunU t)⁻¹) ^ (t - k) = (t : ℝ) ^ (-(((t - k : ℕ) : ℝ) / ((t - 1 : ℕ) : ℝ))) := by
      unfold sunU
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ht_pos), ← Real.rpow_neg (le_of_lt ht_pos)]
      congr 1; rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]; ring
    dsimp only [slopeOf]; rw [hpow_eq]; exact first_order_slope_pos ht hk2 hkt hc
  have hns_ne : (nonSunSigs t).Nonempty := by
    let j0 : Fin t := ⟨0, by omega⟩; let j1 : Fin t := ⟨1, by omega⟩
    refine ⟨{j0, j1}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hne : j0 ≠ j1 := fun h => by have := congrArg Fin.val h; simp [j0, j1] at this
    rw [Finset.card_pair hne]; omega
  rcases Finset.exists_min_image (nonSunSigs t) (fun J => slopeOf J.card) hns_ne with ⟨J₀, hJ₀, hmin⟩
  exact ⟨slopeOf J₀.card, hslope_pos J₀.card (Finset.mem_filter.mp hJ₀).2.1 (Finset.mem_filter.mp hJ₀).2.2, hmin⟩

private lemma local_norm_pos_of_ne {t : ℕ} (ht : 3 ≤ t) {c : ℝ}
    (W : RealWeightProfile t c) (hW : W.Valid) (hWne : W.w ≠ realSunWeight t c) :
    0 < |W.w Finset.univ - xSunReal t c| + ∑ J ∈ nonSunSigs t, W.w J := by
  by_contra hle; push Not at hle
  have hSns_nn : 0 ≤ ∑ J ∈ nonSunSigs t, W.w J := Finset.sum_nonneg (fun J _ => hW.2.1 J)
  have hδx0 : W.w Finset.univ - xSunReal t c = 0 :=
    abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
  have hSns0 : ∑ J ∈ nonSunSigs t, W.w J = 0 := le_antisymm (by linarith [abs_nonneg (W.w Finset.univ - xSunReal t c)]) hSns_nn
  have hns_zero : ∀ J ∈ nonSunSigs t, W.w J = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun J _ => hW.2.1 J)).mp hSns0
  apply hWne; funext J
  by_cases hJu : J = Finset.univ
  · subst hJu; simp only [realSunWeight, ite_true]; linarith
  · by_cases hJ1 : J.card = 1
    · rcases Finset.card_eq_one.mp hJ1 with ⟨j, rfl⟩
      simp only [realSunWeight, hJu, ite_false, Finset.card_singleton, ite_true]
      have hdeg := realWeightProfile_deg_split ht W hW j
      have hr0 : (∑ K ∈ nonSunSigs t, if j ∈ K then W.w K else 0) = 0 :=
        Finset.sum_eq_zero (fun K hK => by split_ifs <;> [exact hns_zero K hK; rfl])
      linarith
    · by_cases hJ0 : J = ∅
      · subst hJ0; simp [realSunWeight, hJu, hW.1]
      · have hJpos : 1 ≤ J.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hJ0)
        have hJlt : J.card < t := by
          have hle : J.card ≤ t := by simpa using Finset.card_le_univ J
          by_contra hge; exact hJu (Finset.eq_univ_of_card J (by simpa using (by omega : J.card = t)))
        have hmem : J ∈ nonSunSigs t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hJlt⟩
        simp [realSunWeight, hJu, hJ1, hns_zero J hmem]

private lemma local_lip_eps_exists {t : ℕ} (ht : 3 ≤ t) {c : ℝ} (hc : 0 < c) :
    ∃ ε₂ : ℝ, 0 < ε₂ ∧
      ∀ W : RealWeightProfile t c, W.Valid →
        |W.w Finset.univ - xSunReal t c| + ∑ J ∈ nonSunSigs t, W.w J < ε₂ →
        ∀ z ∈ Set.Icc 0 (ThetaSunReal t c)⁻¹,
          sigPoly W.w (ThetaSunReal t c)⁻¹ ≤ sigPoly W.w z := by
  rcases ThetaSunReal_spec (by omega : 2 ≤ t) hc with ⟨hx_pos, _, _, _, _, _, _, _⟩
  let zStar := (ThetaSunReal t c)⁻¹
  let M_w := max 1 (c + 1)
  let Z_max := max 1 zStar
  let L_tot := ((disjointFamilies t).card : ℝ) * ((2 ^ t : ℝ) * M_w ^ (2 ^ t)) * ((2 ^ t : ℝ) * Z_max ^ (2 ^ t))
  have hL_nn : 0 ≤ L_tot := by positivity
  refine ⟨xSunReal t c / (2 * L_tot + 1), div_pos hx_pos (by linarith), fun W hW hdist z ⟨hz0, hzz⟩ => ?_⟩
  have hnorm_nn : 0 ≤ |W.w Finset.univ - xSunReal t c| + ∑ J ∈ nonSunSigs t, W.w J :=
    add_nonneg (abs_nonneg _) (Finset.sum_nonneg (fun J _ => hW.2.1 J))
  have h1 : (|W.w Finset.univ - xSunReal t c| + ∑ J ∈ nonSunSigs t, W.w J) * (2 * L_tot + 1) < xSunReal t c :=
    (lt_div_iff₀ (by linarith)).mp hdist
  have hclose : L_tot * (|W.w Finset.univ - xSunReal t c| + ∑ J ∈ nonSunSigs t, W.w J) ≤ xSunReal t c := by
    have h2 : L_tot * (|W.w Finset.univ - xSunReal t c| + ∑ J ∈ nonSunSigs t, W.w J) ≤
        (|W.w Finset.univ - xSunReal t c| + ∑ J ∈ nonSunSigs t, W.w J) * (2 * L_tot + 1) := by
      rw [mul_comm L_tot]; exact mul_le_mul_of_nonneg_left (by linarith) hnorm_nn
    exact le_of_lt (lt_of_le_of_lt h2 h1)
  exact sigPoly_local_lip_ge ht hc W hW hz0 hzz hclose

private lemma local_zStar_eps_exists {t : ℕ} (ht : 3 ≤ t) {c : ℝ} (hc : 0 < c) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧
      ∀ W : RealWeightProfile t c, W.Valid →
        W.w ≠ realSunWeight t c →
        |W.w Finset.univ - xSunReal t c| + ∑ J ∈ nonSunSigs t, W.w J < ε₁ →
        0 < sigPoly W.w (ThetaSunReal t c)⁻¹ := by
  rcases sunU_spec (by omega : 2 ≤ t) with ⟨hu1, hupow, hden⟩
  rcases ThetaSunReal_spec (by omega : 2 ≤ t) hc with ⟨_, _, _, _, hTh_gt, _, hzero, _⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hTh_pos : 0 < ThetaSunReal t c := lt_trans hc hTh_gt
  obtain ⟨zStar, hzStar_eq⟩ : ∃ z : ℝ, z = (ThetaSunReal t c)⁻¹ := ⟨_, rfl⟩
  have hzStar_pos : 0 < zStar := by rw [hzStar_eq]; exact inv_pos.mpr hTh_pos
  obtain ⟨xStar, hxStar_eq⟩ : ∃ x : ℝ, x = xSunReal t c := ⟨_, rfl⟩
  obtain ⟨qStar, hqStar_eq⟩ : ∃ q : ℝ, q = (sunU t)⁻¹ := ⟨_, rfl⟩
  have hqStar_pos : 0 < qStar := by rw [hqStar_eq]; exact inv_pos.mpr (by linarith)
  have hqStar_lt1 : qStar < 1 := by rw [hqStar_eq]; exact (inv_lt_one₀ (by linarith)).mpr hu1
  have h1_sub : 1 - (c - xStar) * zStar = qStar := by
    rw [hxStar_eq, hzStar_eq, hqStar_eq]; unfold xSunReal ThetaSunReal
    field_simp [ne_of_gt hc, ne_of_gt ht_pos, ne_of_gt (by linarith : 0 < sunU t), ne_of_gt hden]; ring
  have hxzStar : xStar * zStar = qStar ^ t := by
    unfold sunflowerPoly at hzero; rw [← hxStar_eq, ← hzStar_eq, h1_sub] at hzero; linarith
  have htqStar : (t : ℝ) * qStar ^ (t - 1) = 1 := by
    rw [hqStar_eq, inv_pow, hupow, mul_inv_cancel₀ (ne_of_gt ht_pos)]
  rcases local_cMin_exists ht hc with ⟨cMin, hcMin_pos, hcMin_le_raw⟩
  have hcMin_le : ∀ J ∈ nonSunSigs t, cMin ≤ zStar * ((J.card : ℝ) / (t : ℝ) - qStar ^ (t - J.card)) := by
    rw [hzStar_eq, hqStar_eq]; exact hcMin_le_raw
  obtain ⟨A2, hA2_eq⟩ : ∃ a : ℝ, a = ((t * (t - 1) / 2 : ℕ) : ℝ) * qStar ^ (t - 2) * zStar ^ 2 := ⟨_, rfl⟩
  have hA2_pos : 0 < A2 := by
    rw [hA2_eq]
    have hpair_pos : 0 < t * (t - 1) / 2 := by
      have h6 : 3 * 2 ≤ t * (t - 1) := Nat.mul_le_mul ht (by omega)
      omega
    have hcast_pos : (0 : ℝ) < ((t * (t - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hpair_pos
    exact mul_pos (mul_pos hcast_pos (pow_pos hqStar_pos _)) (sq_pos_of_pos hzStar_pos)
  obtain ⟨δ0, hδ0_pos, hδ0_le1, hδ0_leq⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ d ≤ qStar / (2 * zStar) :=
    ⟨min 1 (qStar / (2 * zStar)), lt_min one_pos (div_pos hqStar_pos (by linarith)), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨M_q, hMq1, hMq_ge⟩ : ∃ m : ℝ, 1 ≤ m ∧ qStar + δ0 * zStar ≤ m :=
    ⟨max 1 (qStar + δ0 * zStar), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨K_cross, hKc_eq⟩ : ∃ k : ℝ, k = ((t * (t - 1) : ℕ) : ℝ) * qStar ^ (t - 2) * zStar ^ 2 := ⟨_, rfl⟩
  obtain ⟨K_p2, hKp2_eq⟩ : ∃ k : ℝ, k = zStar ^ 2 * ((t : ℝ) * M_q ^ t) := ⟨_, rfl⟩
  obtain ⟨K_hi, hKhi_eq⟩ : ∃ k : ℝ, k = (2 ^ t : ℝ) * (max 1 zStar) ^ t := ⟨_, rfl⟩
  obtain ⟨K_p3, hKp3_eq⟩ : ∃ k : ℝ, k = M_q ^ t *
      (((Finset.univ : Finset (Finset (Fin t))).filter (fun J => 2 ≤ J.card)).powerset.card : ℝ) *
      (max 1 (zStar / (qStar / 2) ^ t)) ^ (2 ^ t) := ⟨_, rfl⟩
  have hKc_nn : 0 ≤ K_cross := by rw [hKc_eq]; positivity
  have hKp2_nn : 0 ≤ K_p2 := by rw [hKp2_eq]; positivity
  have hKhi_nn : 0 ≤ K_hi := by rw [hKhi_eq]; positivity
  have hKp3_nn : 0 ≤ K_p3 := by rw [hKp3_eq]; positivity
  obtain ⟨M1, hM1_eq⟩ : ∃ m : ℝ, m = K_cross + K_p2 + 7 * K_hi + K_p3 := ⟨_, rfl⟩
  have hM1_nn : 0 ≤ M1 := by linarith only [hM1_eq, hKc_nn, hKp2_nn, hKhi_nn, hKp3_nn]
  obtain ⟨ε₁, hε₁_pos, hε_δ0, hε_M1, hε_M2⟩ :
      ∃ e : ℝ, 0 < e ∧ e ≤ δ0 ∧ e ≤ cMin / (2 * M1 + 1) ∧ e ≤ A2 / (2 * K_hi + 1) :=
    ⟨min δ0 (min (cMin / (2 * M1 + 1)) (A2 / (2 * K_hi + 1))),
      lt_min hδ0_pos (lt_min (div_pos hcMin_pos (by linarith only [hM1_nn])) (div_pos hA2_pos (by linarith only [hKhi_nn]))),
      min_le_left _ _, le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
  refine ⟨ε₁, hε₁_pos, fun W hW hWne hdist => ?_⟩
  rw [← hzStar_eq]
  obtain ⟨δx, hδx_eq⟩ : ∃ d : ℝ, d = W.w Finset.univ - xStar := ⟨_, rfl⟩
  obtain ⟨S_ns, hSns_eq⟩ : ∃ s : ℝ, s = ∑ J ∈ nonSunSigs t, W.w J := ⟨_, rfl⟩
  have hSns_nn : 0 ≤ S_ns := by rw [hSns_eq]; exact Finset.sum_nonneg (fun J _ => hW.2.1 J)
  have hnorm_lt_ε : |δx| + S_ns < ε₁ := by rw [hδx_eq, hxStar_eq, hSns_eq]; exact hdist
  have hnorm_le_δ0 : |δx| + S_ns ≤ δ0 := le_of_lt (lt_of_lt_of_le hnorm_lt_ε hε_δ0)
  have hnorm_le1 : |δx| + S_ns ≤ 1 := le_trans hnorm_le_δ0 hδ0_le1
  have hnorm_pos : 0 < |δx| + S_ns := by
    rw [hδx_eq, hxStar_eq, hSns_eq]; exact local_norm_pos_of_ne ht W hW hWne
  let r_ns : Fin t → ℝ := fun j => ∑ J ∈ nonSunSigs t, if j ∈ J then W.w J else 0
  have hr_ns_nn : ∀ j, 0 ≤ r_ns j := fun j =>
    Finset.sum_nonneg (fun J _ => by split_ifs <;> [exact hW.2.1 J; exact le_rfl])
  have hr_ns_le : ∀ j, r_ns j ≤ S_ns := fun j => by
    rw [hSns_eq]; exact Finset.sum_le_sum (fun J _ => by split_ifs <;> [exact le_rfl; exact hW.2.1 J])
  have hsing_eq : ∀ j : Fin t, W.w {j} = (c - xStar) - δx - r_ns j := fun j => by
    have hdeg := realWeightProfile_deg_split ht W hW j; linarith only [hdeg, hδx_eq]
  let Δ : Fin t → ℝ := fun j => (δx + r_ns j) * zStar
  let qj : Fin t → ℝ := fun j => 1 - W.w {j} * zStar
  have hqj_eq : ∀ j, qj j = qStar + Δ j := fun j => by
    dsimp only [qj, Δ]; rw [hsing_eq j]; linarith only [h1_sub]
  have hΔ_abs : ∀ j, |Δ j| ≤ (|δx| + S_ns) * zStar := fun j => by
    dsimp only [Δ]; rw [abs_mul, abs_of_pos hzStar_pos]
    have h1 : |δx + r_ns j| ≤ |δx| + S_ns := by
      have := abs_add_le δx (r_ns j); rw [abs_of_nonneg (hr_ns_nn j)] at this; linarith only [this, hr_ns_le j]
    exact mul_le_mul_of_nonneg_right h1 (le_of_lt hzStar_pos)
  have hqj_ge : ∀ j, qStar / 2 ≤ qj j := fun j => by
    have h1 := (abs_le.mp (hΔ_abs j)).1
    have h2 : (|δx| + S_ns) * zStar ≤ qStar / 2 := by
      have h3 := mul_le_mul_of_nonneg_right (le_trans hnorm_le_δ0 hδ0_leq) (le_of_lt hzStar_pos)
      rwa [show qStar / (2 * zStar) * zStar = qStar / 2 by field_simp [ne_of_gt hzStar_pos]] at h3
    rw [hqj_eq j]; linarith only [h1, h2]
  have hqj_le_Mq : ∀ j, |qj j| ≤ M_q := fun j => by
    rw [abs_of_pos (lt_of_lt_of_le (by positivity) (hqj_ge j)), hqj_eq j]
    have h1 := (abs_le.mp (hΔ_abs j)).2
    have h2 := mul_le_mul_of_nonneg_right hnorm_le_δ0 (le_of_lt hzStar_pos)
    linarith only [h1, h2, hMq_ge]
  have hP3_raw := sigPoly_decomp_piece3 ht W hW hzStar_pos hqStar_pos hqStar_lt1
    (by rw [← hSns_eq]; linarith only [hnorm_le1, abs_nonneg δx]) hqj_ge hqj_le_Mq
  have hP3_lb : -(K_p3 * S_ns ^ 2) ≤
      sigPoly W.w zStar - ((∏ j : Fin t, qj j) - W.w Finset.univ * zStar -
        ∑ J ∈ nonSunSigs t, W.w J * zStar * ∏ j ∈ Finset.univ \ J, qj j) := by
    rw [hKp3_eq, hSns_eq]; exact (abs_le.mp hP3_raw).1
  have hP2_raw := local_piece2_abs W hW hzStar_pos hqStar_pos hqStar_lt1 hMq1 hSns_nn hSns_eq
    hqj_eq hqj_le_Mq hΔ_abs
  have hP2_ub : (∑ J ∈ nonSunSigs t, W.w J * zStar * ∏ j ∈ Finset.univ \ J, qj j) -
      (∑ J ∈ nonSunSigs t, W.w J * zStar * qStar ^ (t - J.card)) ≤ K_p2 * (|δx| + S_ns) * S_ns := by
    have hrew : (∑ J ∈ nonSunSigs t, W.w J * zStar * ∏ j ∈ Finset.univ \ J, qj j) -
        (∑ J ∈ nonSunSigs t, W.w J * zStar * qStar ^ (t - J.card)) =
        ∑ J ∈ nonSunSigs t, W.w J * zStar * ((∏ j ∈ Finset.univ \ J, qj j) - qStar ^ (t - J.card)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun J _ => by ring)
    rw [hrew, hKp2_eq]; exact (abs_le.mp hP2_raw).2
  have hprod_split : ∏ j : Fin t, qj j =
      qStar ^ t + qStar ^ (t - 1) * (∑ j : Fin t, Δ j) +
      qStar ^ (t - 2) * (∑ A ∈ (Finset.univ : Finset (Fin t)).powerset.filter (fun A => A.card = 2), ∏ j ∈ A, Δ j) +
      ∑ A ∈ (Finset.univ : Finset (Fin t)).powerset.filter (fun A => 3 ≤ A.card),
        qStar ^ (t - A.card) * ∏ j ∈ A, Δ j := by
    have heq : ∏ j : Fin t, qj j = ∏ j : Fin t, (qStar + Δ j) := Finset.prod_congr rfl (fun j _ => hqj_eq j)
    rw [heq]; exact prod_add_card_split qStar Δ
  have hWu_eq : W.w Finset.univ * zStar = qStar ^ t + δx * zStar := by
    have h1 : W.w Finset.univ = xStar + δx := by linarith only [hδx_eq]
    rw [h1, add_mul, hxzStar]
  have hord1 : cMin * S_ns ≤ qStar ^ (t - 1) * (∑ j : Fin t, Δ j) - δx * zStar -
      ∑ J ∈ nonSunSigs t, W.w J * zStar * qStar ^ (t - J.card) :=
    local_order1_lb ht W hW htqStar hSns_eq hcMin_le
  have hord2 : A2 * δx ^ 2 - K_cross * (|δx| + S_ns) * S_ns ≤
      qStar ^ (t - 2) * ∑ A ∈ (Finset.univ : Finset (Fin t)).powerset.filter (fun A => A.card = 2), ∏ j ∈ A, Δ j := by
    rw [hA2_eq, hKc_eq]; exact local_order2_lb hqStar_pos hSns_nn hr_ns_nn hr_ns_le
  have hord3 : -(K_hi * |δx| ^ 3 + 7 * K_hi * (|δx| + S_ns) * S_ns) ≤
      ∑ A ∈ (Finset.univ : Finset (Fin t)).powerset.filter (fun A => 3 ≤ A.card),
        qStar ^ (t - A.card) * ∏ j ∈ A, Δ j := by
    rw [hKhi_eq]; exact (abs_le.mp (local_order3_abs hzStar_pos hqStar_pos hqStar_lt1 hSns_nn hnorm_le1 hΔ_abs)).1
  have hP3_lin : K_p3 * S_ns ^ 2 ≤ K_p3 * (|δx| + S_ns) * S_ns := by
    have hsq : S_ns ^ 2 ≤ (|δx| + S_ns) * S_ns := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg δx)) hSns_nn
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq hKp3_nn
  have hmain_lb : cMin * S_ns + A2 * δx ^ 2 - M1 * (|δx| + S_ns) * S_ns - K_hi * |δx| ^ 3 ≤
      sigPoly W.w zStar := by
    rw [hM1_eq]
    exact local_combine_algebra hP3_lb hP2_ub hprod_split hWu_eq hord1 hord2 hord3 hP3_lin
  have hpos_rhs : 0 < cMin * S_ns + A2 * δx ^ 2 - M1 * (|δx| + S_ns) * S_ns - K_hi * |δx| ^ 3 :=
    local_pos_of_margin hcMin_pos hA2_pos hM1_nn hKhi_nn hSns_nn hnorm_pos
      (lt_of_lt_of_le hnorm_lt_ε hε_M1) (lt_of_lt_of_le hnorm_lt_ε hε_M2)
  exact lt_of_lt_of_le hpos_rhs hmain_lb

/-- **Main Theorem 4A (Universal `∀ t ≥ 3` Strict Local Optimality of Real Uniform Sunflowers).** -/
theorem mainTheorem4A : MainTheorem4A_Prop := by
  refine ⟨fun t k ht hk2 hkt => ⟨nat_pow_lt_swap ht hk2 hkt, fun c hc => first_order_slope_pos ht hk2 hkt hc⟩, ?_⟩
  intro t ht c hc
  rcases local_zStar_eps_exists ht hc with ⟨ε₁, hε₁, hpos1⟩
  rcases local_lip_eps_exists ht hc with ⟨ε₂, hε₂, hlip2⟩
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun W hW hWne hdist => ?_⟩
  have hP0 : 0 < sigPoly W.w (ThetaSunReal t c)⁻¹ :=
    hpos1 W hW hWne (lt_of_lt_of_le hdist (min_le_left _ _))
  have hIcc : ∀ z ∈ Set.Icc 0 (ThetaSunReal t c)⁻¹, 0 < sigPoly W.w z := fun z hz =>
    lt_of_lt_of_le hP0 (hlip2 W hW (lt_of_lt_of_le hdist (min_le_right _ _)) z hz)
  rcases ThetaSunReal_spec (by omega : 2 ≤ t) hc with ⟨_, _, _, _, hTh_gt, _, _, _⟩
  rcases realWeightProfile_root_spec (by omega : 1 ≤ t) hc W hW with ⟨hρ0, _, hρzero⟩
  exact growthRate_lt_of_pos_on_Icc (sigPolyOn_continuous W.w Finset.univ)
    (by rw [sigPolyOn_zero]; norm_num) ⟨smallestPosRoot (sigPoly W.w), hρ0, le_of_eq hρzero⟩
    (lt_trans hc hTh_gt) hIcc

end MainTheorem4A

/-! ### 2. Main Theorem 4B: Strict Uniqueness Upgrade of `Theorem VII.12` -/

section MainTheorem4B

/-- For every `t ≥ 3, c ≥ 3`, `2 ≤ bSun t c ≤ t` and `0 < zetaInt t c < 1`. -/
private lemma bSun_bounds {t c : ℕ} (ht : 3 ≤ t) (hc : 3 ≤ c) :
    2 ≤ bSun t c ∧ bSun t c ≤ t ∧ 0 < zetaInt t c ∧ zetaInt t c < 1 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  rcases sunU_spec (by omega : 2 ≤ t) with ⟨hu1, _, _⟩
  rcases ThetaSun_spec (by omega : 2 ≤ t) (by omega : 2 ≤ c) with ⟨_, hTh_gt, hTh_le, _, _⟩
  rcases ThetaSunReal_spec (by omega : 2 ≤ t) hc_pos with ⟨_, _, _, _, hThR_gt, hThR_inv, _, _⟩
  have hTh_pos : 0 < ThetaSun t c := lt_trans hc_pos hTh_gt
  have hζ0 : 0 < zetaInt t c := div_pos hc_pos hTh_pos
  have hζ1 : zetaInt t c < 1 := (div_lt_one hTh_pos).mpr hTh_gt
  have hζstar_le : zetaStarReal t ≤ zetaInt t c := by
    have h1 : (c : ℝ) / ThetaSunReal t (c : ℝ) = zetaStarReal t := by
      rw [div_eq_mul_inv, hThR_inv]; field_simp [ne_of_gt hc_pos]
    rw [← h1]; exact div_le_div_of_nonneg_left (le_of_lt hc_pos) hTh_pos hTh_le
  have h1_lt : (1 : ℝ) < (t : ℝ) * zetaStarReal t := by
    unfold zetaStarReal
    have hu_pos : 0 < sunU t := by linarith
    have hrew : (t : ℝ) * (((t : ℝ) * sunU t - (t : ℝ) + 1) / ((t : ℝ) * sunU t)) =
        ((t : ℝ) * sunU t - (t : ℝ) + 1) / sunU t := by
      field_simp [ne_of_gt ht_pos, ne_of_gt hu_pos]
    rw [hrew, lt_div_iff₀ hu_pos]
    have ht3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    nlinarith
  have htζ_gt1 : (1 : ℝ) < (t : ℝ) * zetaInt t c :=
    lt_of_lt_of_le h1_lt (mul_le_mul_of_nonneg_left hζstar_le (le_of_lt ht_pos))
  have hb_ge2 : 2 ≤ bSun t c := by
    unfold bSun
    have hgt1 : 1 < Nat.ceil ((t : ℝ) * zetaInt t c) := by
      by_contra hle; push Not at hle
      have h1 : (t : ℝ) * zetaInt t c ≤ (1 : ℕ) := (Nat.ceil_le).mp hle
      simp at h1; linarith
    omega
  have hb_le_t : bSun t c ≤ t := by
    unfold bSun
    exact Nat.ceil_le.mpr (le_of_lt (by nlinarith))
  exact ⟨hb_ge2, hb_le_t, hζ0, hζ1⟩

/-- Inverse AM-GM on a nonempty signature `J`: `(∏_{j ∈ J} q_j)⁻¹ ≤ |J|⁻¹ ∑_{j ∈ J} q_j^{-|J|}`. -/
private lemma prod_inv_le_avg_pow_card {t : ℕ} (J : Finset (Fin t)) (hJ : J.Nonempty)
    (q : Fin t → ℝ) (hq : ∀ j ∈ J, 0 < q j) :
    (∏ j ∈ J, q j)⁻¹ ≤ (J.card : ℝ)⁻¹ * ∑ j ∈ J, ((q j)⁻¹) ^ J.card := by
  have hcard_ne : J.card ≠ 0 := (Finset.card_pos.mpr hJ).ne'
  have hcard_pos : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hJ
  have ham := prod_le_avg_pow J hJ (fun j => ((q j)⁻¹) ^ J.card) (fun j hj => by positivity [hq j hj])
  rw [Finset.prod_pow] at ham
  have hle : ∏ j ∈ J, (q j)⁻¹ ≤ (∑ j ∈ J, ((q j)⁻¹) ^ J.card) / (J.card : ℝ) :=
    le_of_pow_le_pow_left₀ hcard_ne
      (div_nonneg (Finset.sum_nonneg (fun j hj => by positivity [hq j hj])) (le_of_lt hcard_pos)) ham
  rw [Finset.prod_inv_distrib, div_eq_inv_mul] at hle
  exact hle

/-- Strict Bernoulli inequality: for `2 ≤ b` and `0 < h < 1`, `1 - b h < (1 - h)^b`. -/
private lemma one_sub_pow_gt_bernoulli {b : ℕ} (hb : 2 ≤ b) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    1 - (b : ℝ) * h < (1 - h) ^ b := by
  induction b, hb using Nat.le_induction with
  | base =>
    have : (1 - h) ^ 2 - (1 - (2 : ℝ) * h) = h ^ 2 := by ring
    have hsq : 0 < h ^ 2 := sq_pos_of_pos hh0
    norm_num; linarith
  | succ k hk ih =>
    have hmul : (1 - (k : ℝ) * h) * (1 - h) < (1 - h) ^ k * (1 - h) :=
      mul_lt_mul_of_pos_right ih (by linarith)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hkh2 : 0 < (k : ℝ) * h ^ 2 := mul_pos hk_pos (sq_pos_of_pos hh0)
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    nlinarith

/-- Strict log-convexity of `b ↦ F_b(t, b, u, ζ)` on `b₀ < b < t` (`0 < u ≤ 1, 0 < ζ < 1`). -/
private lemma F_b_strict_lt_max_endpoints {t b₀ b : ℕ} (hb₀ : 2 ≤ b₀) (h1 : b₀ < b) (h2 : b < t)
    {u ζ : ℝ} (hu0 : 0 < u) (_hu1 : u ≤ 1) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    F_b t b u ζ < max (F_b t b₀ u ζ) (F_b t t u ζ) := by
  have hb₀_pos : (0 : ℝ) < (b₀ : ℝ) := by exact_mod_cast (by omega : 0 < b₀)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hb₀_lt_b : (b₀ : ℝ) < (b : ℝ) := by exact_mod_cast h1
  have hb_lt_t : (b : ℝ) < (t : ℝ) := by exact_mod_cast h2
  have hden_pos : 0 < 1 - (1 - u) * ζ := by nlinarith
  let A : ℝ := (1 - (1 - u) * ζ)⁻¹
  have hA_pos : 0 < A := inv_pos.mpr hden_pos
  let lam : ℝ := ((b : ℝ) - (b₀ : ℝ)) / ((t : ℝ) - (b₀ : ℝ))
  have hlam0 : 0 < lam := div_pos (by linarith) (by linarith)
  have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hconv : (1 - lam) * (b₀ : ℝ) + lam * (t : ℝ) = (b : ℝ) := by
    dsimp only [lam]; field_simp [ne_of_gt (by linarith : (0 : ℝ) < (t : ℝ) - (b₀ : ℝ))]; ring
  have hlog_conc : (1 - lam) * Real.log (b₀ : ℝ) + lam * Real.log (t : ℝ) < Real.log (b : ℝ) := by
    have hq1 := Real.log_lt_sub_one_of_pos (div_pos hb₀_pos hb_pos) (ne_of_lt ((div_lt_one hb_pos).mpr hb₀_lt_b))
    have hq2 := Real.log_lt_sub_one_of_pos (div_pos ht_pos hb_pos) (ne_of_gt ((one_lt_div hb_pos).mpr hb_lt_t))
    rw [Real.log_div (ne_of_gt hb₀_pos) (ne_of_gt hb_pos)] at hq1
    rw [Real.log_div (ne_of_gt ht_pos) (ne_of_gt hb_pos)] at hq2
    have hm1 := mul_lt_mul_of_pos_left hq1 (by linarith : 0 < 1 - lam)
    have hm2 := mul_lt_mul_of_pos_left hq2 hlam0
    have hsum_rhs : (1 - lam) * ((b₀ : ℝ) / (b : ℝ) - 1) + lam * ((t : ℝ) / (b : ℝ) - 1) = 0 := by
      have : (1 - lam) * ((b₀ : ℝ) / (b : ℝ) - 1) + lam * ((t : ℝ) / (b : ℝ) - 1) =
          ((1 - lam) * (b₀ : ℝ) + lam * (t : ℝ)) / (b : ℝ) - 1 := by ring
      rw [this, hconv, div_self (ne_of_gt hb_pos), sub_self]
    linarith
  have hlog_core : Real.log (A ^ b / (b : ℝ)) <
      (1 - lam) * Real.log (A ^ b₀ / (b₀ : ℝ)) + lam * Real.log (A ^ t / (t : ℝ)) := by
    rw [Real.log_div (ne_of_gt (pow_pos hA_pos b)) (ne_of_gt hb_pos),
      Real.log_div (ne_of_gt (pow_pos hA_pos b₀)) (ne_of_gt hb₀_pos),
      Real.log_div (ne_of_gt (pow_pos hA_pos t)) (ne_of_gt ht_pos),
      Real.log_pow, Real.log_pow, Real.log_pow]
    have hA_cancel : (1 - lam) * ((b₀ : ℝ) * Real.log A) + lam * ((t : ℝ) * Real.log A) =
        (b : ℝ) * Real.log A := by
      calc _ = ((1 - lam) * (b₀ : ℝ) + lam * (t : ℝ)) * Real.log A := by ring
        _ = (b : ℝ) * Real.log A := by rw [hconv]
    linarith
  have hcore_lt : A ^ b / (b : ℝ) < max (A ^ b₀ / (b₀ : ℝ)) (A ^ t / (t : ℝ)) := by
    by_cases hcmp : Real.log (A ^ b₀ / (b₀ : ℝ)) ≤ Real.log (A ^ t / (t : ℝ))
    · have hlt_log : Real.log (A ^ b / (b : ℝ)) < Real.log (A ^ t / (t : ℝ)) := by nlinarith
      have hlt := (Real.log_lt_log_iff (div_pos (pow_pos hA_pos b) hb_pos) (div_pos (pow_pos hA_pos t) ht_pos)).mp hlt_log
      exact lt_of_lt_of_le hlt (le_max_right _ _)
    · push Not at hcmp
      have hlt_log : Real.log (A ^ b / (b : ℝ)) < Real.log (A ^ b₀ / (b₀ : ℝ)) := by nlinarith
      have hlt := (Real.log_lt_log_iff (div_pos (pow_pos hA_pos b) hb_pos) (div_pos (pow_pos hA_pos b₀) hb₀_pos)).mp hlt_log
      exact lt_of_lt_of_le hlt (le_max_left _ _)
  have hF_eq : ∀ k : ℕ, 0 < k → F_b t k u ζ = ((t : ℝ) * u * ζ) * (A ^ k / (k : ℝ)) := fun k hk => by
    unfold F_b; dsimp only [A]; rw [inv_pow]; field_simp [ne_of_gt (by exact_mod_cast hk : (0 : ℝ) < k), ne_of_gt (pow_pos hden_pos k)]
  have hpref : 0 < (t : ℝ) * u * ζ := mul_pos (mul_pos ht_pos hu0) hζ0
  rw [hF_eq b (by omega), hF_eq b₀ (by omega), hF_eq t (by omega), ← mul_max_of_nonneg _ _ (le_of_lt hpref)]
  exact mul_lt_mul_of_pos_left hcore_lt hpref

/-- Non-strict endpoint domination `F_b(t, b, u, ζ) ≤ max (F_b t b₀ u ζ) (F_b t t u ζ)` for `b₀ ≤ b ≤ t`. -/
private lemma F_b_le_max_endpoints {t b₀ b : ℕ} (hb₀ : 2 ≤ b₀) (h1 : b₀ ≤ b) (h2 : b ≤ t)
    {u ζ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    F_b t b u ζ ≤ max (F_b t b₀ u ζ) (F_b t t u ζ) := by
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp [F_b]
  · rcases eq_or_lt_of_le h1 with rfl | h1'
    · exact le_max_left _ _
    · rcases eq_or_lt_of_le h2 with rfl | h2'
      · exact le_max_right _ _
      · exact le_of_lt (F_b_strict_lt_max_endpoints hb₀ h1' h2' hu_pos hu1 hζ0 hζ1)

/-- Degree split for integer `WeightProfile t c`: singleton weight `W.w {j}` plus shared sum `r_j` equals `c`. -/
private lemma weightProfile_deg_shared_split {t c : ℕ} (W : WeightProfile t c) (hW : W.Valid) (j : Fin t) :
    W.w {j} + ∑ J ∈ (Finset.univ : Finset (Finset (Fin t))).filter (fun J => 2 ≤ J.card),
      (if j ∈ J then W.w J else 0) = c := by
  have hdeg := hW.2 j
  let S := (Finset.univ : Finset (Finset (Fin t))).filter (fun J => 2 ≤ J.card)
  have hsplit : ∑ J : Finset (Fin t), (if j ∈ J then W.w J else 0) =
      W.w {j} + ∑ J ∈ S, (if j ∈ J then W.w J else 0) := by
    have hdisj : Disjoint ({({j} : Finset (Fin t))} : Finset (Finset (Fin t))) S := by
      rw [Finset.disjoint_singleton_left]; simp [S]
    have hpart : ∑ J ∈ insert ({j} : Finset (Fin t)) S, (if j ∈ J then W.w J else 0) =
        W.w {j} + ∑ J ∈ S, (if j ∈ J then W.w J else 0) := by
      rw [Finset.sum_insert (Finset.disjoint_singleton_left.mp hdisj)]; simp
    rw [← hpart]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun J _ hJnot => ?_)
    by_cases hj : j ∈ J
    · exfalso
      have hcard_pos : 1 ≤ J.card := Finset.card_pos.mpr ⟨j, hj⟩
      by_cases h1 : J.card = 1
      · rcases Finset.card_eq_one.mp h1 with ⟨k, rfl⟩
        have hjk : j = k := Finset.mem_singleton.mp hj
        subst hjk; exact hJnot (Finset.mem_insert_self _ _)
      · exact hJnot (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
    · simp [hj]
  dsimp only [S] at hsplit; omega

/-- Key `F_b` evaluation at `b = t` from `lemma_VII_4_int` for integer shared degree `r ≤ c`. -/
private lemma F_b_at_t_bounds {t c r : ℕ} (ht : 3 ≤ t) (hc : 3 ≤ c) (hrc : r ≤ c) {z : ℝ}
    (hz0 : 0 < z) (hzz : z ≤ (ThetaSun t c)⁻¹) :
    F_b t t ((r : ℝ) / (c : ℝ)) ((c : ℝ) * z) ≤ 1 ∧
    (z < (ThetaSun t c)⁻¹ → F_b t t ((r : ℝ) / (c : ℝ)) ((c : ℝ) * z) < 1) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  rcases ThetaSun_spec (by omega : 2 ≤ t) (by omega : 2 ≤ c) with ⟨_, hTh_gt, _, _, _⟩
  have hTh_pos : 0 < ThetaSun t c := lt_trans hc_pos hTh_gt
  have hζ_lt1 : (c : ℝ) * z < 1 := by
    calc (c : ℝ) * z ≤ (c : ℝ) * (ThetaSun t c)⁻¹ := mul_le_mul_of_nonneg_left hzz (le_of_lt hc_pos)
      _ = (c : ℝ) / ThetaSun t c := by rw [div_eq_mul_inv]
      _ < 1 := (div_lt_one hTh_pos).mpr hTh_gt
  have hr_le : (r : ℝ) ≤ (c : ℝ) := by exact_mod_cast hrc
  have hden_eq : 1 - (1 - (r : ℝ) / (c : ℝ)) * ((c : ℝ) * z) = 1 - ((c : ℝ) - (r : ℝ)) * z := by
    field_simp [ne_of_gt hc_pos]
  have hden_pos : 0 < 1 - ((c : ℝ) - (r : ℝ)) * z := by nlinarith [Nat.cast_nonneg (α := ℝ) r]
  have hF_rew : F_b t t ((r : ℝ) / (c : ℝ)) ((c : ℝ) * z) =
      ((r : ℝ) * z) / (1 - ((c : ℝ) - (r : ℝ)) * z) ^ t := by
    unfold F_b; rw [hden_eq, div_self (ne_of_gt ht_pos), one_mul]
    congr 1; field_simp [ne_of_gt hc_pos]
  rw [hF_rew]
  have hVII4 := lemma_VII_4_int (by omega : 2 ≤ t) (by omega : 2 ≤ c) hrc
  constructor
  · rcases eq_or_lt_of_le hzz with rfl | hlt
    · exact (div_le_one (pow_pos hden_pos t)).mpr hVII4.1
    · exact le_of_lt ((div_lt_one (pow_pos hden_pos t)).mpr (hVII4.2 z hz0 hlt))
  · intro hlt
    exact (div_lt_one (pow_pos hden_pos t)).mpr (hVII4.2 z hz0 hlt)

/-- Key `F_b` evaluation at `b = bSun t c`: `≤ 1` at `z₀`, `< 1` for `0 < z < z₀`. -/
private lemma F_b_at_bSun_bounds {t c : ℕ} (ht : 3 ≤ t) (hc : 3 ≤ c) {u z : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hz0 : 0 < z) (hzz : z ≤ (ThetaSun t c)⁻¹) :
    F_b t (bSun t c) u ((c : ℝ) * z) ≤ 1 ∧
    (z < (ThetaSun t c)⁻¹ → F_b t (bSun t c) u ((c : ℝ) * z) < 1) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  rcases bSun_bounds ht hc with ⟨hb2, _, hζ0_pos, hζ0_lt1⟩
  have hb_pos : (0 : ℝ) < (bSun t c : ℝ) := by exact_mod_cast (by omega : 0 < bSun t c)
  have hζ_pos : 0 < (c : ℝ) * z := mul_pos hc_pos hz0
  have hζ_le : (c : ℝ) * z ≤ zetaInt t c := by
    unfold zetaInt; rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hzz (le_of_lt hc_pos)
  have hζ_lt1 : (c : ℝ) * z < 1 := lt_of_le_of_lt hζ_le hζ0_lt1
  have hFM : F_b t (bSun t c) u ((c : ℝ) * z) ≤ M_b t (bSun t c) ((c : ℝ) * z) :=
    lemma_D_2_F_b_le_M_b hb2 hu0 hu1 hζ_pos hζ_lt1
  have hM_le_1 : M_b t (bSun t c) (zetaInt t c) ≤ 1 := by
    by_cases hbz : (bSun t c : ℝ) * zetaInt t c ≤ 1
    · unfold M_b; simp only [show ¬ bSun t c ≤ 1 by omega, ite_false, hbz, ite_true]
      exact (div_le_one hb_pos).mpr (Nat.le_ceil _)
    · exact le_of_lt (bSun_mul_zetaInt_gt_one_imp_M_b_lt_one ht hc (lt_of_not_ge hbz))
  have hM_mono : M_b t (bSun t c) ((c : ℝ) * z) ≤ M_b t (bSun t c) (zetaInt t c) :=
    M_b_mono_zeta hb2 hζ_pos hζ_le hζ0_lt1
  refine ⟨le_trans hFM (le_trans hM_mono hM_le_1), fun hlt => ?_⟩
  by_cases hbz : (bSun t c : ℝ) * zetaInt t c ≤ 1
  · have hζ_lt : (c : ℝ) * z < zetaInt t c := by
      unfold zetaInt; rw [div_eq_mul_inv]; exact mul_lt_mul_of_pos_left hlt hc_pos
    have hbz' : (bSun t c : ℝ) * ((c : ℝ) * z) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left (le_of_lt hζ_lt) (le_of_lt hb_pos)) hbz
    have hM_lt : M_b t (bSun t c) ((c : ℝ) * z) < 1 := by
      unfold M_b; simp only [show ¬ bSun t c ≤ 1 by omega, ite_false, hbz', ite_true]
      rw [div_lt_one hb_pos]
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
      have hceil : (t : ℝ) * zetaInt t c ≤ (bSun t c : ℝ) := Nat.le_ceil _
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hζ_lt ht_pos) hceil
    exact lt_of_le_of_lt hFM hM_lt
  · exact lt_of_le_of_lt (le_trans hFM hM_mono)
      (bSun_mul_zetaInt_gt_one_imp_M_b_lt_one ht hc (lt_of_not_ge hbz))

/-- Strict `< 1` bound for `F_b t b u ζ₀` at `z = z₀` under any of the 3 strictness disjuncts. -/
private lemma F_b_at_z0_strict {t c b : ℕ} (ht : 3 ≤ t) (hc : 3 ≤ c)
    (hb_ge : bSun t c ≤ b) (hb_lt : b < t) {r : ℕ} (hr_pos : 0 < r) (hrc : r ≤ c)
    (hstrict : bSun t c < b ∨ (t : ℝ) * zetaInt t c < (bSun t c : ℝ) ∨ r < c) :
    F_b t b ((r : ℝ) / (c : ℝ)) (zetaInt t c) < 1 := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  rcases bSun_bounds ht hc with ⟨hb2, _, hζ0_pos, hζ0_lt1⟩
  have hb0_pos : (0 : ℝ) < (bSun t c : ℝ) := by exact_mod_cast (by omega : 0 < bSun t c)
  have hu_pos : 0 < (r : ℝ) / (c : ℝ) := div_pos (by exact_mod_cast hr_pos) hc_pos
  have hu_le1 : (r : ℝ) / (c : ℝ) ≤ 1 := (div_le_one hc_pos).mpr (by exact_mod_cast hrc)
  have hcz : (c : ℝ) * (ThetaSun t c)⁻¹ = zetaInt t c := by unfold zetaInt; rw [div_eq_mul_inv]
  have hFt : F_b t t ((r : ℝ) / (c : ℝ)) (zetaInt t c) ≤ 1 := by
    rw [← hcz]; exact (F_b_at_t_bounds ht hc hrc (inv_pos.mpr (by
      rcases ThetaSun_spec (by omega : 2 ≤ t) (by omega : 2 ≤ c) with ⟨_, hgt, _, _, _⟩; linarith)) le_rfl).1
  have hFb0 : F_b t (bSun t c) ((r : ℝ) / (c : ℝ)) (zetaInt t c) ≤ 1 := by
    rw [← hcz]; exact (F_b_at_bSun_bounds ht hc (le_of_lt hu_pos) hu_le1 (inv_pos.mpr (by
      rcases ThetaSun_spec (by omega : 2 ≤ t) (by omega : 2 ≤ c) with ⟨_, hgt, _, _, _⟩; linarith)) le_rfl).1
  by_cases hblt : bSun t c < b
  · exact lt_of_lt_of_le (F_b_strict_lt_max_endpoints hb2 hblt hb_lt hu_pos hu_le1 hζ0_pos hζ0_lt1) (max_le hFb0 hFt)
  · have hbeq : b = bSun t c := by omega
    subst hbeq
    by_cases hbz : (bSun t c : ℝ) * zetaInt t c ≤ 1
    · rcases hstrict with hlt | htz | hrc_lt
      · omega
      · have hFM := lemma_D_2_F_b_le_M_b (t := t) hb2 (le_of_lt hu_pos) hu_le1 hζ0_pos hζ0_lt1
        have hM_lt : M_b t (bSun t c) (zetaInt t c) < 1 := by
          unfold M_b; simp only [show ¬ bSun t c ≤ 1 by omega, ite_false, hbz, ite_true]
          exact (div_lt_one hb0_pos).mpr htz
        exact lt_of_le_of_lt hFM hM_lt
      · have hu_lt1 : (r : ℝ) / (c : ℝ) < 1 := (div_lt_one hc_pos).mpr (by exact_mod_cast hrc_lt)
        let u := (r : ℝ) / (c : ℝ)
        have hh0 : 0 < (1 - u) * zetaInt t c := mul_pos (by linarith) hζ0_pos
        have hh1 : (1 - u) * zetaInt t c < 1 := by nlinarith
        have hbern := one_sub_pow_gt_bernoulli hb2 hh0 hh1
        have hu_lt_pow : u < (1 - (1 - u) * zetaInt t c) ^ bSun t c := by
          have : u ≤ 1 - (bSun t c : ℝ) * ((1 - u) * zetaInt t c) := by nlinarith
          linarith
        have hpow_pos : 0 < (1 - (1 - u) * zetaInt t c) ^ bSun t c := pow_pos (by linarith) _
        have hceil : (t : ℝ) * zetaInt t c ≤ (bSun t c : ℝ) := Nat.le_ceil _
        unfold F_b; change ((t : ℝ) / (bSun t c : ℝ)) * (u * zetaInt t c) / (1 - (1 - u) * zetaInt t c) ^ bSun t c < 1
        rw [div_lt_one hpow_pos]
        have hstep1 : ((t : ℝ) / (bSun t c : ℝ)) * (u * zetaInt t c) =
            ((t : ℝ) * zetaInt t c / (bSun t c : ℝ)) * u := by ring
        rw [hstep1]
        have hfac_le1 : (t : ℝ) * zetaInt t c / (bSun t c : ℝ) ≤ 1 := (div_le_one hb0_pos).mpr hceil
        exact lt_of_le_of_lt (mul_le_of_le_one_left (le_of_lt hu_pos) hfac_le1) hu_lt_pow
    · exact lt_of_le_of_lt (lemma_D_2_F_b_le_M_b hb2 (le_of_lt hu_pos) hu_le1 hζ0_pos hζ0_lt1)
        (bSun_mul_zetaInt_gt_one_imp_M_b_lt_one ht hc (lt_of_not_ge hbz))

/-- Core sum-swap inequality for `WeightProfile t c`: reduces `∑_{J ∈ 𝒯} y_J` to coordinate averages of `F_b`. -/
private lemma blocks_sum_y_le {t c : ℕ} (ht : 3 ≤ t) (hc : 3 ≤ c)
    (W : WeightProfile t c) (hW : W.Valid) {z : ℝ} (hz0 : 0 < z) (hzz : z ≤ (ThetaSun t c)⁻¹) :
    let 𝒯 := (Finset.univ : Finset (Finset (Fin t))).filter (fun J => 2 ≤ J.card)
    let q : Fin t → ℝ := fun j => 1 - (W.w {j} : ℝ) * z
    let rNat : Fin t → ℕ := fun j => ∑ J ∈ 𝒯, if j ∈ J then W.w J else 0
    (∀ j : Fin t, 0 < q j) ∧
    (∑ J ∈ 𝒯, ((W.w J : ℝ) * z / ∏ j ∈ J, q j)) ≤
      ∑ j : Fin t,
        if rNat j = 0 then 0
        else (1 / (t : ℝ)) *
          ∑ J ∈ 𝒯, if j ∈ J then ((W.w J : ℝ) / (rNat j : ℝ)) *
            F_b t J.card ((rNat j : ℝ) / (c : ℝ)) ((c : ℝ) * z) else 0 := by
  intro 𝒯 q rNat
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  rcases ThetaSun_spec (by omega : 2 ≤ t) (by omega : 2 ≤ c) with ⟨_, hTh_gt, _, _, _⟩
  have hTh_pos : 0 < ThetaSun t c := lt_trans hc_pos hTh_gt
  have hcz_lt1 : (c : ℝ) * z < 1 := by
    calc (c : ℝ) * z ≤ (c : ℝ) * (ThetaSun t c)⁻¹ := mul_le_mul_of_nonneg_left hzz (le_of_lt hc_pos)
      _ = (c : ℝ) / ThetaSun t c := by rw [div_eq_mul_inv]
      _ < 1 := (div_lt_one hTh_pos).mpr hTh_gt
  have hsplit : ∀ j : Fin t, W.w {j} + rNat j = c := fun j => weightProfile_deg_shared_split W hW j
  have hq_pos : ∀ j : Fin t, 0 < q j := fun j => by
    have hw_le : (W.w {j} : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by have := hsplit j; omega : W.w {j} ≤ c)
    dsimp only [q]; nlinarith
  refine ⟨hq_pos, ?_⟩
  have hstep1 : ∑ J ∈ 𝒯, ((W.w J : ℝ) * z / ∏ j ∈ J, q j) ≤
      ∑ J ∈ 𝒯, ∑ j : Fin t, if j ∈ J then ((W.w J : ℝ) * z / (J.card : ℝ)) * ((q j)⁻¹) ^ J.card else 0 := by
    refine Finset.sum_le_sum (fun J hJ => ?_)
    have hJ2 : 2 ≤ J.card := (Finset.mem_filter.mp hJ).2
    have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
    have hinv := prod_inv_le_avg_pow_card J hJne q (fun j _ => hq_pos j)
    have hmul := mul_le_mul_of_nonneg_left hinv (mul_nonneg (Nat.cast_nonneg (W.w J)) (le_of_lt hz0))
    rw [← div_eq_mul_inv] at hmul
    have hrhs_eq : (W.w J : ℝ) * z * ((J.card : ℝ)⁻¹ * ∑ j ∈ J, ((q j)⁻¹) ^ J.card) =
        ∑ j : Fin t, if j ∈ J then ((W.w J : ℝ) * z / (J.card : ℝ)) * ((q j)⁻¹) ^ J.card else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by rw [div_eq_mul_inv])
    linarith
  rw [Finset.sum_comm] at hstep1
  refine le_trans hstep1 (Finset.sum_le_sum (fun j _ => ?_))
  by_cases hr0 : rNat j = 0
  · simp only [hr0, ite_true]
    have hzero : ∀ J ∈ 𝒯, j ∈ J → W.w J = 0 := fun J hJ hj => by
      have hle : W.w J ≤ rNat j := by
        have := Finset.single_le_sum (f := fun K => if j ∈ K then W.w K else 0) (fun _ _ => Nat.zero_le _) hJ
        simpa [hj] using this
      omega
    have hsum0 : (∑ J ∈ 𝒯, if j ∈ J then ((W.w J : ℝ) * z / (J.card : ℝ)) * ((q j)⁻¹) ^ J.card else 0) = 0 :=
      Finset.sum_eq_zero (fun J hJ => by split_ifs with hj <;> [simp [hzero J hJ hj]; rfl])
    linarith
  · simp only [hr0, ite_false, Finset.mul_sum]
    have hr_pos : (0 : ℝ) < (rNat j : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hr0)
    have hqj_eq : 1 - (1 - (rNat j : ℝ) / (c : ℝ)) * ((c : ℝ) * z) = q j := by
      have hw : (W.w {j} : ℝ) = (c : ℝ) - (rNat j : ℝ) := by
        have h1 : (W.w {j} : ℝ) + (rNat j : ℝ) = (c : ℝ) := by exact_mod_cast hsplit j
        linarith
      dsimp only [q]; rw [hw]; field_simp [ne_of_gt hc_pos]
    refine le_of_eq (Finset.sum_congr rfl (fun J hJ => ?_))
    have hJpos : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast (by have := (Finset.mem_filter.mp hJ).2; omega : 0 < J.card)
    split_ifs with hj
    · unfold F_b; rw [hqj_eq, inv_pow]
      field_simp [ne_of_gt ht_pos, ne_of_gt hr_pos, ne_of_gt hc_pos, ne_of_gt hJpos, ne_of_gt (pow_pos (hq_pos j) J.card)]
    · ring

/-- Core `WeightProfile` half of **Main Theorem 4B** (`∀ t ≥ 3, c ≥ 3`). -/
private lemma mainTheorem4B_weight {t c : ℕ} (ht : 3 ≤ t) (hc : 3 ≤ c)
    (W : WeightProfile t c) (hW : W.Valid)
    (hmin_b : ∀ J : Finset (Fin t), 2 ≤ J.card → 0 < W.w J → bSun t c ≤ J.card) :
    weightGrowthRate W ≤ ThetaSun t c ∧
    ((∃ Jstar : Finset (Fin t),
        2 ≤ Jstar.card ∧ Jstar.card ≤ t - 1 ∧ 0 < W.w Jstar ∧
        (bSun t c < Jstar.card ∨
         (t : ℝ) * zetaInt t c < (bSun t c : ℝ) ∨
         ∃ j ∈ Jstar, 0 < W.w {j})) →
      weightGrowthRate W < ThetaSun t c) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  rcases ThetaSun_spec (by omega : 2 ≤ t) (by omega : 2 ≤ c) with ⟨_, hTh_gt, _, _, _⟩
  have hTh_pos : 0 < ThetaSun t c := lt_trans hc_pos hTh_gt
  rcases bSun_bounds ht hc with ⟨hb2, _, _, hζ0_lt1⟩
  let 𝒯 := (Finset.univ : Finset (Finset (Fin t))).filter (fun J => 2 ≤ J.card)
  let rNat : Fin t → ℕ := fun j => ∑ J ∈ 𝒯, if j ∈ J then W.w J else 0
  have hsplit : ∀ j : Fin t, W.w {j} + rNat j = c := fun j => weightProfile_deg_shared_split W hW j
  have hpos_Ico : ∀ z ∈ Set.Ico 0 (ThetaSun t c)⁻¹, 0 < sigPoly (fun J => (W.w J : ℝ)) z := by
    intro z ⟨hz0, hzz⟩
    rcases eq_or_lt_of_le hz0 with rfl | hz_pos
    · rw [sigPoly, sigPolyOn_zero]; norm_num
    · rcases blocks_sum_y_le ht hc W hW hz_pos (le_of_lt hzz) with ⟨hq_pos, hsum_le⟩
      have hcoord_lt : ∀ j : Fin t,
          (if rNat j = 0 then (0 : ℝ)
           else (1 / (t : ℝ)) *
             ∑ J ∈ 𝒯, if j ∈ J then ((W.w J : ℝ) / (rNat j : ℝ)) *
               F_b t J.card ((rNat j : ℝ) / (c : ℝ)) ((c : ℝ) * z) else 0) < 1 / (t : ℝ) := by
        intro j
        by_cases hr0 : rNat j = 0
        · simp only [hr0, ite_true]; positivity
        · simp only [hr0, ite_false]
          have hr_pos : (0 : ℝ) < (rNat j : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hr0)
          have hrc : rNat j ≤ c := by have := hsplit j; omega
          have hu0 : 0 ≤ (rNat j : ℝ) / (c : ℝ) := by positivity
          have hu1 : (rNat j : ℝ) / (c : ℝ) ≤ 1 := (div_le_one hc_pos).mpr (by exact_mod_cast hrc)
          have hζ_pos : 0 < (c : ℝ) * z := mul_pos hc_pos hz_pos
          have hζ_lt1 : (c : ℝ) * z < 1 := by
            have : (c : ℝ) * z < zetaInt t c := by
              unfold zetaInt; rw [div_eq_mul_inv]; exact mul_lt_mul_of_pos_left hzz hc_pos
            linarith
          have hFt_lt : F_b t t ((rNat j : ℝ) / (c : ℝ)) ((c : ℝ) * z) < 1 :=
            (F_b_at_t_bounds ht hc hrc hz_pos (le_of_lt hzz)).2 hzz
          have hFb_lt : F_b t (bSun t c) ((rNat j : ℝ) / (c : ℝ)) ((c : ℝ) * z) < 1 :=
            (F_b_at_bSun_bounds ht hc hu0 hu1 hz_pos (le_of_lt hzz)).2 hzz
          have hsum_w : (∑ J ∈ 𝒯, if j ∈ J then (W.w J : ℝ) / (rNat j : ℝ) else 0) = 1 := by
            have h1 : (∑ J ∈ 𝒯, if j ∈ J then (W.w J : ℝ) / (rNat j : ℝ) else 0) =
                (∑ J ∈ 𝒯, if j ∈ J then (W.w J : ℝ) else 0) / (rNat j : ℝ) := by
              rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun J _ => by split_ifs <;> simp)
            have h2 : (∑ J ∈ 𝒯, if j ∈ J then (W.w J : ℝ) else 0) = (rNat j : ℝ) := by
              dsimp only [rNat]; push_cast; exact Finset.sum_congr rfl (fun J _ => by split_ifs <;> simp)
            rw [h1, h2, div_self (ne_of_gt hr_pos)]
          have hex : ∃ J ∈ 𝒯, j ∈ J ∧ 0 < W.w J := by
            by_contra hno; push Not at hno
            have : rNat j = 0 := Finset.sum_eq_zero (fun J hJ => by
              split_ifs with hj <;> [exact Nat.eq_zero_of_le_zero (hno J hJ hj); rfl])
            exact hr0 this
          rcases hex with ⟨J₀, hJ₀, hjJ₀, hwJ₀⟩
          have hsum_lt1 : (∑ J ∈ 𝒯, if j ∈ J then ((W.w J : ℝ) / (rNat j : ℝ)) *
              F_b t J.card ((rNat j : ℝ) / (c : ℝ)) ((c : ℝ) * z) else 0) < 1 := by
            rw [← hsum_w]
            refine Finset.sum_lt_sum (fun J hJ => ?_) ⟨J₀, hJ₀, ?_⟩
            · split_ifs with hj
              · by_cases hw0 : W.w J = 0
                · simp [hw0]
                · have hFbJ : F_b t J.card ((rNat j : ℝ) / (c : ℝ)) ((c : ℝ) * z) ≤ 1 :=
                    le_trans (F_b_le_max_endpoints hb2 (hmin_b J (Finset.mem_filter.mp hJ).2 (Nat.pos_of_ne_zero hw0))
                      (by simpa using Finset.card_le_univ J) hu0 hu1 hζ_pos hζ_lt1)
                      (max_le (le_of_lt hFb_lt) (le_of_lt hFt_lt))
                  exact mul_le_of_le_one_right (div_nonneg (Nat.cast_nonneg _) (le_of_lt hr_pos)) hFbJ
              · exact le_rfl
            · simp only [hjJ₀, ite_true]
              have hFbJ : F_b t J₀.card ((rNat j : ℝ) / (c : ℝ)) ((c : ℝ) * z) < 1 :=
                lt_of_le_of_lt (F_b_le_max_endpoints hb2 (hmin_b J₀ (Finset.mem_filter.mp hJ₀).2 hwJ₀)
                  (by simpa using Finset.card_le_univ J₀) hu0 hu1 hζ_pos hζ_lt1)
                  (max_lt hFb_lt hFt_lt)
              have hw_pos : 0 < (W.w J₀ : ℝ) / (rNat j : ℝ) := div_pos (by exact_mod_cast hwJ₀) hr_pos
              nlinarith
          have : (1 / (t : ℝ)) * (∑ J ∈ 𝒯, if j ∈ J then ((W.w J : ℝ) / (rNat j : ℝ)) *
              F_b t J.card ((rNat j : ℝ) / (c : ℝ)) ((c : ℝ) * z) else 0) < (1 / (t : ℝ)) * 1 :=
            mul_lt_mul_of_pos_left hsum_lt1 (by positivity)
          linarith
      have htot_lt1 : (∑ J ∈ 𝒯, ((W.w J : ℝ) * z / ∏ j ∈ J, (1 - (W.w {j} : ℝ) * z))) < 1 := by
        have hlt_sum : (∑ j : Fin t, if rNat j = 0 then (0 : ℝ) else (1 / (t : ℝ)) *
            ∑ J ∈ 𝒯, if j ∈ J then ((W.w J : ℝ) / (rNat j : ℝ)) *
              F_b t J.card ((rNat j : ℝ) / (c : ℝ)) ((c : ℝ) * z) else 0) < ∑ _j : Fin t, (1 / (t : ℝ)) :=
          Finset.sum_lt_sum (fun j _ => le_of_lt (hcoord_lt j)) ⟨⟨0, by omega⟩, Finset.mem_univ _, hcoord_lt ⟨0, by omega⟩⟩
        have h1 : (∑ _j : Fin t, (1 / (t : ℝ))) = 1 := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ne_of_gt ht_pos]
        linarith
      rw [sigPoly_eq_prod_mul_disjointPartition (fun J => (W.w J : ℝ)) z (fun j => ne_of_gt (hq_pos j))]
      have hZ_pos : 0 < disjointPartition 𝒯 (fun J => (W.w J : ℝ) * z / ∏ j ∈ J, (1 - (W.w {j} : ℝ) * z)) := by
        have hVII5 := lemma_VII_5_disjointPartition 𝒯 (fun J => (W.w J : ℝ) * z / ∏ j ∈ J, (1 - (W.w {j} : ℝ) * z))
          (fun J _ => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hz_pos))
            (Finset.prod_nonneg (fun j _ => le_of_lt (hq_pos j)))) (le_of_lt htot_lt1)
        linarith [hVII5.1]
      exact mul_pos (Finset.prod_pos (fun j _ => hq_pos j)) hZ_pos
  rcases realWeightProfile_root_spec (by omega : 1 ≤ t) hc_pos W.toReal (W.toReal_valid hW) with ⟨hρ0, _, hρzero⟩
  have hle : weightGrowthRate W ≤ ThetaSun t c :=
    growthRate_le_of_pos_on_Ico (sigPolyOn_continuous (fun J => (W.w J : ℝ)) Finset.univ)
      (by rw [sigPolyOn_zero]; norm_num) ⟨smallestPosRoot (sigPoly (fun J => (W.w J : ℝ))), hρ0, le_of_eq hρzero⟩
      hTh_pos hpos_Ico
  refine ⟨hle, ?_⟩
  rintro ⟨Jstar, hJs2, hJst, hwJs_pos, hdisj⟩
  have hJs_mem : Jstar ∈ 𝒯 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJs2⟩
  have hjs_exists : ∃ jStar ∈ Jstar,
      bSun t c < Jstar.card ∨ (t : ℝ) * zetaInt t c < (bSun t c : ℝ) ∨ rNat jStar < c := by
    rcases hdisj with h1 | h2 | ⟨jStar, hjStar, hw_sing⟩
    · rcases Finset.card_pos.mp (by omega : 0 < Jstar.card) with ⟨jStar, hjStar⟩
      exact ⟨jStar, hjStar, Or.inl h1⟩
    · rcases Finset.card_pos.mp (by omega : 0 < Jstar.card) with ⟨jStar, hjStar⟩
      exact ⟨jStar, hjStar, Or.inr (Or.inl h2)⟩
    · have hrc_lt : rNat jStar < c := by have := hsplit jStar; omega
      exact ⟨jStar, hjStar, Or.inr (Or.inr hrc_lt)⟩
  rcases hjs_exists with ⟨jStar, hjStar, hstrict_j⟩
  have hpos_z0 : 0 < sigPoly (fun J => (W.w J : ℝ)) (ThetaSun t c)⁻¹ := by
    have hz0_pos : 0 < (ThetaSun t c)⁻¹ := inv_pos.mpr hTh_pos
    rcases blocks_sum_y_le ht hc W hW hz0_pos le_rfl with ⟨hq_pos, hsum_le⟩
    have hcz : (c : ℝ) * (ThetaSun t c)⁻¹ = zetaInt t c := by unfold zetaInt; rw [div_eq_mul_inv]
    have hcoord_le : ∀ j : Fin t,
        (if rNat j = 0 then (0 : ℝ)
         else (1 / (t : ℝ)) *
           ∑ J ∈ 𝒯, if j ∈ J then ((W.w J : ℝ) / (rNat j : ℝ)) *
             F_b t J.card ((rNat j : ℝ) / (c : ℝ)) ((c : ℝ) * (ThetaSun t c)⁻¹) else 0) ≤ 1 / (t : ℝ) := by
      intro j
      by_cases hr0 : rNat j = 0
      · simp only [hr0, ite_true]; positivity
      · simp only [hr0, ite_false]
        have hr_pos : (0 : ℝ) < (rNat j : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hr0)
        have hrc : rNat j ≤ c := by have := hsplit j; omega
        have hu0 : 0 ≤ (rNat j : ℝ) / (c : ℝ) := by positivity
        have hu1 : (rNat j : ℝ) / (c : ℝ) ≤ 1 := (div_le_one hc_pos).mpr (by exact_mod_cast hrc)
        have hFt := (F_b_at_t_bounds ht hc hrc hz0_pos le_rfl).1
        have hFb := (F_b_at_bSun_bounds ht hc hu0 hu1 hz0_pos le_rfl).1
        have hsum_w : (∑ J ∈ 𝒯, if j ∈ J then (W.w J : ℝ) / (rNat j : ℝ) else 0) = 1 := by
          have h1 : (∑ J ∈ 𝒯, if j ∈ J then (W.w J : ℝ) / (rNat j : ℝ) else 0) =
              (∑ J ∈ 𝒯, if j ∈ J then (W.w J : ℝ) else 0) / (rNat j : ℝ) := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun J _ => by split_ifs <;> simp)
          have h2 : (∑ J ∈ 𝒯, if j ∈ J then (W.w J : ℝ) else 0) = (rNat j : ℝ) := by
            dsimp only [rNat]; push_cast; exact Finset.sum_congr rfl (fun J _ => by split_ifs <;> simp)
          rw [h1, h2, div_self (ne_of_gt hr_pos)]
        have hsum_le1 : (∑ J ∈ 𝒯, if j ∈ J then ((W.w J : ℝ) / (rNat j : ℝ)) *
            F_b t J.card ((rNat j : ℝ) / (c : ℝ)) ((c : ℝ) * (ThetaSun t c)⁻¹) else 0) ≤ 1 := by
          rw [← hsum_w]
          refine Finset.sum_le_sum (fun J hJ => ?_)
          split_ifs with hj
          · by_cases hw0 : W.w J = 0
            · simp [hw0]
            · have hFbJ := le_trans (F_b_le_max_endpoints hb2 (hmin_b J (Finset.mem_filter.mp hJ).2 (Nat.pos_of_ne_zero hw0))
                (by simpa using Finset.card_le_univ J) hu0 hu1 (mul_pos hc_pos hz0_pos) (by rw [hcz]; exact hζ0_lt1))
                (max_le hFb hFt)
              exact mul_le_of_le_one_right (div_nonneg (Nat.cast_nonneg _) (le_of_lt hr_pos)) hFbJ
          · exact le_rfl
        have := mul_le_mul_of_nonneg_left hsum_le1 (by positivity : (0 : ℝ) ≤ 1 / (t : ℝ))
        linarith
    have hrJs_pos : 0 < rNat jStar := by
      have hge : W.w Jstar ≤ rNat jStar := by
        have := Finset.single_le_sum (f := fun K => if jStar ∈ K then W.w K else 0) (fun _ _ => Nat.zero_le _) hJs_mem
        simpa [hjStar] using this
      omega
    have hcoord_lt_star :
        (if rNat jStar = 0 then (0 : ℝ)
         else (1 / (t : ℝ)) *
           ∑ J ∈ 𝒯, if jStar ∈ J then ((W.w J : ℝ) / (rNat jStar : ℝ)) *
             F_b t J.card ((rNat jStar : ℝ) / (c : ℝ)) ((c : ℝ) * (ThetaSun t c)⁻¹) else 0) < 1 / (t : ℝ) := by
      simp only [show rNat jStar ≠ 0 by omega, ite_false]
      have hr_pos : (0 : ℝ) < (rNat jStar : ℝ) := by exact_mod_cast hrJs_pos
      have hrc : rNat jStar ≤ c := by have := hsplit jStar; omega
      have hu0 : 0 ≤ (rNat jStar : ℝ) / (c : ℝ) := by positivity
      have hu1 : (rNat jStar : ℝ) / (c : ℝ) ≤ 1 := (div_le_one hc_pos).mpr (by exact_mod_cast hrc)
      have hFt := (F_b_at_t_bounds ht hc hrc hz0_pos le_rfl).1
      have hFb := (F_b_at_bSun_bounds ht hc hu0 hu1 hz0_pos le_rfl).1
      have hsum_w : (∑ J ∈ 𝒯, if jStar ∈ J then (W.w J : ℝ) / (rNat jStar : ℝ) else 0) = 1 := by
        have h1 : (∑ J ∈ 𝒯, if jStar ∈ J then (W.w J : ℝ) / (rNat jStar : ℝ) else 0) =
            (∑ J ∈ 𝒯, if jStar ∈ J then (W.w J : ℝ) else 0) / (rNat jStar : ℝ) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun J _ => by split_ifs <;> simp)
        have h2 : (∑ J ∈ 𝒯, if jStar ∈ J then (W.w J : ℝ) else 0) = (rNat jStar : ℝ) := by
          dsimp only [rNat]; push_cast; exact Finset.sum_congr rfl (fun J _ => by split_ifs <;> simp)
        rw [h1, h2, div_self (ne_of_gt hr_pos)]
      have hF_star_lt : F_b t Jstar.card ((rNat jStar : ℝ) / (c : ℝ)) ((c : ℝ) * (ThetaSun t c)⁻¹) < 1 := by
        rw [hcz]
        exact F_b_at_z0_strict ht hc (hmin_b Jstar hJs2 hwJs_pos) (by omega) hrJs_pos hrc hstrict_j
      have hsum_lt1 : (∑ J ∈ 𝒯, if jStar ∈ J then ((W.w J : ℝ) / (rNat jStar : ℝ)) *
          F_b t J.card ((rNat jStar : ℝ) / (c : ℝ)) ((c : ℝ) * (ThetaSun t c)⁻¹) else 0) < 1 := by
        rw [← hsum_w]
        refine Finset.sum_lt_sum (fun J hJ => ?_) ⟨Jstar, hJs_mem, ?_⟩
        · split_ifs with hj
          · by_cases hw0 : W.w J = 0
            · simp [hw0]
            · have hFbJ := le_trans (F_b_le_max_endpoints hb2 (hmin_b J (Finset.mem_filter.mp hJ).2 (Nat.pos_of_ne_zero hw0))
                (by simpa using Finset.card_le_univ J) hu0 hu1 (mul_pos hc_pos hz0_pos) (by rw [hcz]; exact hζ0_lt1))
                (max_le hFb hFt)
              exact mul_le_of_le_one_right (div_nonneg (Nat.cast_nonneg _) (le_of_lt hr_pos)) hFbJ
          · exact le_rfl
        · simp only [hjStar, ite_true]
          have hw_pos : 0 < (W.w Jstar : ℝ) / (rNat jStar : ℝ) := div_pos (by exact_mod_cast hwJs_pos) hr_pos
          nlinarith
      have := mul_lt_mul_of_pos_left hsum_lt1 (by positivity : (0 : ℝ) < 1 / (t : ℝ))
      linarith
    have htot_lt1 : (∑ J ∈ 𝒯, ((W.w J : ℝ) * (ThetaSun t c)⁻¹ / ∏ j ∈ J, (1 - (W.w {j} : ℝ) * (ThetaSun t c)⁻¹))) < 1 := by
      have hlt_sum : (∑ j : Fin t, if rNat j = 0 then (0 : ℝ) else (1 / (t : ℝ)) *
          ∑ J ∈ 𝒯, if j ∈ J then ((W.w J : ℝ) / (rNat j : ℝ)) *
            F_b t J.card ((rNat j : ℝ) / (c : ℝ)) ((c : ℝ) * (ThetaSun t c)⁻¹) else 0) < ∑ _j : Fin t, (1 / (t : ℝ)) :=
        Finset.sum_lt_sum (fun j _ => hcoord_le j) ⟨jStar, Finset.mem_univ _, hcoord_lt_star⟩
      have h1 : (∑ _j : Fin t, (1 / (t : ℝ))) = 1 := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ne_of_gt ht_pos]
      linarith
    rw [sigPoly_eq_prod_mul_disjointPartition (fun J => (W.w J : ℝ)) (ThetaSun t c)⁻¹ (fun j => ne_of_gt (hq_pos j))]
    have hZ_pos : 0 < disjointPartition 𝒯 (fun J => (W.w J : ℝ) * (ThetaSun t c)⁻¹ / ∏ j ∈ J, (1 - (W.w {j} : ℝ) * (ThetaSun t c)⁻¹)) := by
      have hVII5 := lemma_VII_5_disjointPartition 𝒯 (fun J => (W.w J : ℝ) * (ThetaSun t c)⁻¹ / ∏ j ∈ J, (1 - (W.w {j} : ℝ) * (ThetaSun t c)⁻¹))
        (fun J _ => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hz0_pos))
          (Finset.prod_nonneg (fun j _ => le_of_lt (hq_pos j)))) (le_of_lt htot_lt1)
      linarith [hVII5.1]
    exact mul_pos (Finset.prod_pos (fun j _ => hq_pos j)) hZ_pos
  have hpos_Icc : ∀ z ∈ Set.Icc 0 (ThetaSun t c)⁻¹, 0 < sigPoly (fun J => (W.w J : ℝ)) z := by
    intro z ⟨hz0, hzz⟩
    rcases eq_or_lt_of_le hzz with rfl | hlt
    · exact hpos_z0
    · exact hpos_Ico z ⟨hz0, hlt⟩
  exact growthRate_lt_of_pos_on_Icc (sigPolyOn_continuous (fun J => (W.w J : ℝ)) Finset.univ)
    (by rw [sigPolyOn_zero]; norm_num) ⟨smallestPosRoot (sigPoly (fun J => (W.w J : ℝ))), hρ0, le_of_eq hρzero⟩
    hTh_pos hpos_Icc

/-- **Main Theorem 4B (Strict Uniqueness Upgrade of `Theorem VII.12` across `∀ t ≥ 3, c ≥ 3`).** -/
theorem mainTheorem4B : MainTheorem4B_Prop := by
  intro t c ht hc
  refine ⟨fun W hW hmin_b => mainTheorem4B_weight ht hc W hW hmin_b, ?_⟩
  intro q P hP hmin_b
  rw [P.profileGrowthRate_eq_weightGrowthRate hP]
  exact mainTheorem4B_weight ht hc P.toWeightProfile (P.toWeightProfile_valid hP) hmin_b

end MainTheorem4B

/-! ### 3. Constructive Non-Vacuity Witness Suite (`NV1`–`NV5`) -/

section NonVacuityWitnesses

/-- **`NV1` (Main Theorem 1 at previously open `(t = 4, c = 11)`):**
Constructs both an optimal uniform sunflower coloring profile achieving `ThetaSun 4 11`
and a valid non-sunflower weight profile with strictly smaller growth rate `< ThetaSun 4 11`. -/
theorem nv1_t4_c11_open :
    (∃ x ∈ XSun 4 11, 1 ≤ x ∧ x ≤ 10 ∧
      (mkUniformSunflowerProfile 4 11 x).Valid ∧
      profileGrowthRate (mkUniformSunflowerProfile 4 11 x) = ThetaSun 4 11) ∧
    (∃ W : WeightProfile 4 11, W.Valid ∧ weightGrowthRate W < ThetaSun 4 11) := by
  rcases mainTheorem1 11 (by omega) with ⟨_, hW_all, _, ⟨x, hx⟩, hxb⟩
  rcases hxb x hx with ⟨hx1, hx10⟩
  rcases mkUniformSunflowerProfile_spec (t := 4) (c := 11) (x := x) (by omega) hx1 hx10 with ⟨hPv, _, hPr⟩
  refine ⟨⟨x, hx, hx1, hx10, hPv, by rw [hPr, hx.2]⟩, ?_⟩
  let J₀ : Finset (Fin 4) := {0, 1, 2}
  let W : WeightProfile 4 11 :=
    ⟨fun J => if J = J₀ then 1 else if J = ({3} : Finset (Fin 4)) then 11 else if J.card = 1 then 10 else 0⟩
  have hW_valid : W.Valid := by
    refine ⟨by decide, ?_⟩
    intro j; fin_cases j <;> decide
  rcases hW_all W hW_valid with ⟨hle, hiff⟩
  have hne : weightGrowthRate W ≠ ThetaSun 4 11 := by
    intro heq
    rcases hiff.mp heq with ⟨x', _, _, _, hzero⟩
    have h0 : W.w J₀ = 0 := hzero J₀ (by decide) (by decide)
    have h1 : W.w J₀ = 1 := by simp [W]
    omega
  exact ⟨W, hW_valid, lt_of_le_of_ne hle hne⟩

/-- Parametric `ThetaSun t c ≤ ThetaMax t c` via `mainTheorem2C.1` (keeps `t` symbolic). -/
private lemma ThetaSun_le_ThetaMax_of_main2C {t c : ℕ} (ht : 3 ≤ t) (hc : 2 ≤ c) :
    ThetaSun t c ≤ ThetaMax t c := by
  refine ThetaSun_le_ThetaMax (by omega) hc ⟨(1461 / 1000 : ℝ) * ThetaSunReal t (c : ℝ), ?_⟩
  rintro r ⟨q, P, hP, rfl⟩
  rw [P.profileGrowthRate_eq_weightGrowthRate hP]
  exact mainTheorem2C.1 t c ht hc P.toWeightProfile.toReal
    (P.toWeightProfile.toReal_valid (P.toWeightProfile_valid hP))

/-- Symbolic witness extractor for `MainTheorem2A` (keeps `t` symbolic during typechecking). -/
private lemma main2A_pos_witness {t k : ℕ} (ht : 2 ≤ t) (hk1 : 1 ≤ k) (hkt : k ≤ t - 1)
    {c : ℝ} (hc : 0 < c) (W : RealWeightProfile t c) (hW : W.Valid)
    {ζ z : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hz0 : 0 ≤ z) (hzz : z ≤ (ζ / c) * (1 - ζ) ^ (k - 1)) :
    0 < sigPolyOn (fun J => if J.card ≤ k then W.w J else 0) Finset.univ z :=
  ((mainTheorem2A t k ht hk1 hkt c hc W hW ζ hζ0 hζ1).1 z hz0 hzz Finset.univ).1

private lemma nv2_partA :
    ∃ W : RealWeightProfile 3 ((3 : ℕ) : ℝ), W.Valid ∧
      0 < sigPolyOn (fun J => if J.card ≤ 1 then W.w J else 0) Finset.univ (1 / 6 : ℝ) := by
  have hPv := (mkUniformSunflowerProfile_spec (t := 3) (c := 3) (x := 1) (by omega) (by omega) (by omega)).1
  let W := (mkUniformSunflowerProfile 3 3 1).toWeightProfile.toReal
  have hWv : W.Valid := (mkUniformSunflowerProfile 3 3 1).toWeightProfile.toReal_valid
    ((mkUniformSunflowerProfile 3 3 1).toWeightProfile_valid hPv)
  refine ⟨W, hWv, main2A_pos_witness (by omega) (by omega) (by omega) (by norm_num) W hWv
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num) (by norm_num)⟩

private lemma nv2_partB :
    ThetaSun 55 3 ≤ ThetaMax 55 3 ∧
    ThetaMax 55 3 ≤ (1473 / 1000 : ℝ) * ThetaSun 55 3 ∧
    ((55 : ℕ) : ℝ) * zetaInt 55 3 ≤ (3 / 2 : ℝ) * Real.log ((55 : ℕ) : ℝ) :=
  ⟨ThetaSun_le_ThetaMax_of_main2C (by omega) (by omega),
   mainTheorem2C.2.2.2.1 55 3 (by omega) (by omega),
   mainTheorem2B.2.2.1 55 3 (by omega) (by omega)⟩

/-- **`NV2` (Main Theorems 2A, 2B, 2C — Telescoping Positivity + Open `(t = 55, c = 3)` Tail):**
Constructs a valid continuous weight profile witnessing `MainTheorem2A` (`t = 3, k = 1, c = 3, ζ = 1/2`),
and certifies `ThetaSun 55 3 ≤ ThetaMax 55 3 ≤ 1.473 · ThetaSun 55 3` and `55 ζ_int(55, 3) ≤ (3/2) ln 55`. -/
theorem nv2_telescoping_and_c3_tail :
    (∃ W : RealWeightProfile 3 ((3 : ℕ) : ℝ), W.Valid ∧
      0 < sigPolyOn (fun J => if J.card ≤ 1 then W.w J else 0) Finset.univ (1 / 6 : ℝ)) ∧
    (ThetaSun 55 3 ≤ ThetaMax 55 3 ∧
      ThetaMax 55 3 ≤ (1473 / 1000 : ℝ) * ThetaSun 55 3 ∧
      ((55 : ℕ) : ℝ) * zetaInt 55 3 ≤ (3 / 2 : ℝ) * Real.log ((55 : ℕ) : ℝ)) :=
  ⟨nv2_partA, nv2_partB⟩

/-- **`NV3` (Main Theorem 3 — Exact Equality Boundary & Strict Interior Sandwich):**
Certifies exact boundary equality `thetaUniformPath 3 2 1 = thetaCycle 3 2 1 = 3` at `(t = 3, c = 2, x = 1)`
with secular angle `π/6`, and strict separation `θ_path < θ_unip < Ψ(π/7) ≤ θ_cyc` at `(t = 4, c = 5, x = 1)`. -/
theorem nv3_uniform_path_witnesses :
    (unipSecularEq 3 2 1 (Real.pi / 6) = 0 ∧
      thetaUniformPath 3 2 1 = 3 ∧
      thetaCycle 3 2 1 = 3) ∧
    (thetaPath 4 5 1 < thetaUniformPath 4 5 1 ∧
      thetaUniformPath 4 5 1 < unipSpectralVal 5 1 (Real.pi / 7) ∧
      unipSpectralVal 5 1 (Real.pi / 7) ≤ thetaCycle 4 5 1 ∧
      thetaUniformPath 4 5 1 < thetaCycle 4 5 1) := by
  have hΨ3 : unipSpectralVal 2 1 (Real.pi / 6) = 3 := by
    unfold unipSpectralVal
    rw [Real.cos_pi_div_six, Real.sin_pi_div_six, Real.sqrt_one, one_mul]
    have h1 : (2 : ℝ) - 1 * (1 + (1 / 2 : ℝ) ^ 2) = (3 : ℝ) / 4 := by norm_num
    rw [h1, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have h2 : Real.sqrt 3 / 2 + Real.sqrt 3 / 2 = Real.sqrt 3 := by ring
    rw [h2, Real.sq_sqrt (by norm_num)]
  have hsec3 : unipSecularEq 3 2 1 (Real.pi / 6) = 0 := by
    unfold unipSecularEq unipSecularR
    rw [hΨ3, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one,
      show (((3 : ℕ) : ℝ) + 1) * (Real.pi / 6) = Real.pi - Real.pi / 3 by norm_num; ring,
      show ((3 : ℕ) : ℝ) * (Real.pi / 6) = Real.pi / 2 by norm_num; ring,
      show (((3 : ℕ) : ℝ) - 1) * (Real.pi / 6) = Real.pi / 3 by norm_num; ring,
      Real.sin_pi_sub, Real.sin_pi_div_three, Real.sin_pi_div_two]
    have hs3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hs3_ne]
    rw [Real.sq_sqrt (by norm_num)]; ring
  have hT3_bd := (mainTheorem3.1 3 (by omega) 2 1 (by norm_num) (by norm_num)).2 (Real.pi / 6)
    (by norm_num) (by norm_num; linarith [Real.pi_pos]) hsec3
  have hθu3 : thetaUniformPath 3 2 1 = 3 := by rw [hT3_bd.1, hΨ3]
  have hθc3 : thetaCycle 3 2 1 = 3 := by
    rw [hT3_bd.2.2.1, show Real.pi / (2 * ((3 : ℕ) : ℝ)) = Real.pi / 6 by norm_num, hΨ3]
  rcases mainTheorem3.1 4 (by omega) 5 1 (by norm_num) (by norm_num) with ⟨⟨φ, ⟨hφ1, hφ2, hsec4⟩, _⟩, hT3_4⟩
  have h4 := hT3_4 φ hφ1 hφ2 hsec4
  have h4_eq7 : Real.pi / (((4 : ℕ) : ℝ) + 3) = Real.pi / 7 := by norm_num
  have h4_lt_Ψ : thetaUniformPath 4 5 1 < unipSpectralVal 5 1 (Real.pi / 7) := by
    rw [← h4_eq7]
    exact lt_of_le_of_ne h4.2.2.2.2.1 (fun heq => by have := h4.2.2.2.2.2.1.mp heq; norm_num at this)
  refine ⟨⟨hsec3, hθu3, hθc3⟩, h4.2.2.2.1, h4_lt_Ψ, ?_, h4.2.2.2.2.2.2.2 (Or.inl (by omega))⟩
  rw [← h4_eq7]; exact h4.2.2.2.2.2.2.1

/-- **`NV4` (Main Theorem 4A — Concrete Positive Slope & Non-Vacuous Perturbed Profile at `(t = 5, k = 3, c = 1)`):**
Verifies `5^2 < 3^4`, strict first-order slope positivity, and an explicit valid non-sunflower
perturbation within the `MainTheorem4A` isolation ball achieving `realWeightGrowthRate W < ThetaSunReal 5 1`. -/
theorem nv4_local_opt_witness :
    5 ^ 2 < 3 ^ 4 ∧
    0 < (ThetaSunReal 5 1)⁻¹ * ((3 : ℝ) / 5 - (5 : ℝ) ^ (-(((5 - 3 : ℕ) : ℝ) / ((5 - 1 : ℕ) : ℝ)))) ∧
    (∃ W : RealWeightProfile 5 1, W.Valid ∧ W.w ≠ realSunWeight 5 1 ∧
      realWeightGrowthRate W < ThetaSunReal 5 1) := by
  have h4A1 := mainTheorem4A.1 5 3 (by omega) (by omega) (by omega)
  rcases mainTheorem4A.2 5 (by omega) 1 (by norm_num) with ⟨ε, hε_pos, hloc⟩
  rcases ThetaSunReal_spec (t := 5) (by omega) (by norm_num : (0 : ℝ) < 1) with ⟨hx_pos, hx_lt, _, _, _, _, _, _⟩
  let δ : ℝ := min (xSunReal 5 1 / 2) (ε / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_le_x : δ ≤ xSunReal 5 1 / 2 := min_le_left _ _
  have hδ_le_ε : δ ≤ ε / 4 := min_le_right _ _
  let J₁ : Finset (Fin 5) := {0, 1, 2}
  let J₂ : Finset (Fin 5) := {3, 4}
  let W : RealWeightProfile 5 1 :=
    ⟨fun J =>
      if J = Finset.univ then xSunReal 5 1 - δ
      else if J = J₁ then δ
      else if J = J₂ then δ
      else if J.card = 1 then 1 - xSunReal 5 1
      else 0⟩
  have hJ₁_ns : J₁ ∈ nonSunSigs 5 := by decide
  have hJ₂_ns : J₂ ∈ nonSunSigs 5 := by decide
  have hJ₁_ne_J₂ : J₁ ≠ J₂ := by decide
  have hJ₁_ne_u : J₁ ≠ Finset.univ := by decide
  have hJ₂_ne_u : J₂ ≠ Finset.univ := by decide
  have hW_valid : W.Valid := by
    have h0_eq : W.w ∅ = 0 := by
      dsimp [W]
      have h0u : (∅ : Finset (Fin 5)) ≠ Finset.univ := by decide
      have h01 : (∅ : Finset (Fin 5)) ≠ J₁ := by decide
      have h02 : (∅ : Finset (Fin 5)) ≠ J₂ := by decide
      simp [h0u, h01, h02]
    refine ⟨h0_eq, fun J => by dsimp [W]; split_ifs <;> linarith, fun j => ?_⟩
    have hsplit_j : ∀ (K : Finset (Fin 5)), K = J₁ ∨ K = J₂ → j ∈ K →
        (∑ J : Finset (Fin 5), if j ∈ J then W.w J else 0) =
          W.w Finset.univ + W.w K + W.w {j} := by
      intro K hK hjK
      have hS_sub : ({Finset.univ, K, ({j} : Finset (Fin 5))} : Finset (Finset (Fin 5))) ⊆ Finset.univ :=
        Finset.subset_univ _
      rw [← Finset.sum_subset hS_sub]
      · have hne_uK : (Finset.univ : Finset (Fin 5)) ≠ K := by rcases hK with rfl | rfl <;> exact Ne.symm (by decide)
        have hne_uj : (Finset.univ : Finset (Fin 5)) ≠ {j} := fun h => by have := congrArg Finset.card h; simp at this
        have hne_Kj : K ≠ {j} := fun h => by
          have := congrArg Finset.card h; rcases hK with rfl | rfl <;> simp [J₁, J₂] at this
        rw [Finset.sum_insert (by simp [hne_uK, hne_uj]), Finset.sum_pair hne_Kj]
        simp [hjK]; ring
      · intro J _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        split_ifs with hj
        · have hnotJ₁ : J ≠ J₁ := fun h => by
            subst h; rcases hK with rfl | rfl
            · exact hnot.2.1 rfl
            · have : j ∉ J₁ := by fin_cases j <;> simp [J₁, J₂] at hjK ⊢
              exact this hj
          have hnotJ₂ : J ≠ J₂ := fun h => by
            subst h; rcases hK with rfl | rfl
            · have : j ∉ J₂ := by fin_cases j <;> simp [J₁, J₂] at hjK ⊢
              exact this hj
            · exact hnot.2.1 rfl
          have hnot1 : J.card ≠ 1 := fun hc1 => by
            rcases Finset.card_eq_one.mp hc1 with ⟨k, rfl⟩
            have hjk : j = k := Finset.mem_singleton.mp hj
            subst hjk; exact hnot.2.2 rfl
          simp [W, hnot.1, hnotJ₁, hnotJ₂, hnot1]
        · rfl
    have hj_mem : (j ∈ J₁) ∨ (j ∈ J₂) := by fin_cases j <;> decide
    rcases hj_mem with hj1 | hj2
    · rw [hsplit_j J₁ (Or.inl rfl) hj1]
      have hne_ju : ({j} : Finset (Fin 5)) ≠ Finset.univ := fun h => by have := congrArg Finset.card h; simp at this
      have hne_j1 : ({j} : Finset (Fin 5)) ≠ J₁ := fun h => by have := congrArg Finset.card h; simp [J₁] at this
      have hne_j2 : ({j} : Finset (Fin 5)) ≠ J₂ := fun h => by have := congrArg Finset.card h; simp [J₂] at this
      simp [W, hJ₁_ne_u, hne_ju, hne_j1, hne_j2]
    · rw [hsplit_j J₂ (Or.inr rfl) hj2]
      have hne_ju : ({j} : Finset (Fin 5)) ≠ Finset.univ := fun h => by have := congrArg Finset.card h; simp at this
      have hne_j1 : ({j} : Finset (Fin 5)) ≠ J₁ := fun h => by have := congrArg Finset.card h; simp [J₁] at this
      have hne_j2 : ({j} : Finset (Fin 5)) ≠ J₂ := fun h => by have := congrArg Finset.card h; simp [J₂] at this
      simp [W, hJ₂_ne_u, hJ₁_ne_J₂.symm, hne_ju, hne_j1, hne_j2]
  have hWne : W.w ≠ realSunWeight 5 1 := by
    intro heq
    have h1 := congrFun heq J₁
    have hcard : J₁.card ≠ 1 := by decide
    simp [W, realSunWeight, hJ₁_ne_u, hcard] at h1
    linarith
  have hns_sum : ∑ J ∈ nonSunSigs 5, W.w J = 2 * δ := by
    have hsub : ({J₁, J₂} : Finset (Finset (Fin 5))) ⊆ nonSunSigs 5 := by
      intro J hJ; simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
      rcases hJ with rfl | rfl <;> assumption
    rw [← Finset.sum_subset hsub, Finset.sum_pair hJ₁_ne_J₂]
    · simp [W, hJ₁_ne_u, hJ₂_ne_u, hJ₁_ne_J₂.symm]; ring
    · intro J hJ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hJ2 := (Finset.mem_filter.mp hJ).2.1
      have hJlt := (Finset.mem_filter.mp hJ).2.2
      have hJu : J ≠ Finset.univ := fun h => by subst h; simp at hJlt
      simp [W, hJu, hnot.1, hnot.2, show J.card ≠ 1 by omega]
  have hdist : |W.w Finset.univ - xSunReal 5 1| + ∑ J ∈ nonSunSigs 5, W.w J < ε := by
    rw [hns_sum, show W.w Finset.univ = xSunReal 5 1 - δ by simp [W],
      show xSunReal 5 1 - δ - xSunReal 5 1 = -δ by ring, abs_neg, abs_of_pos hδ_pos]
    linarith
  exact ⟨h4A1.1, h4A1.2 1 (by norm_num), ⟨W, hW_valid, hWne, hloc W hW_valid hWne hdist⟩⟩

/-- **`NV5` (Main Theorem 4B — Concrete Strict Uniqueness Witness at `(t = 4, c = 4)`):**
Proves `bSun 4 4 ≤ 3` directly via `sunflowerPoly 4 4 1 (3/16) < 0` and exhibits a valid
profile with shared block `J* = {0, 1, 2}` satisfying `bSun 4 4 ≤ |J*|`, `W.w {0} = 3 > 0`,
and `weightGrowthRate W < ThetaSun 4 4` via `mainTheorem4B`. -/
theorem nv5_blocks_strict_witness :
    bSun 4 4 ≤ 3 ∧
    ∃ W : WeightProfile 4 4, W.Valid ∧
      (∀ J : Finset (Fin 4), 2 ≤ J.card → 0 < W.w J → bSun 4 4 ≤ J.card) ∧
      weightGrowthRate W < ThetaSun 4 4 := by
  have hTh44_gt : (16 / 3 : ℝ) < ThetaSun 4 4 := by
    have hpoly_neg : sunflowerPoly 4 4 1 (3 / 16 : ℝ) < 0 := by unfold sunflowerPoly; norm_num
    rcases sunflowerPoly_root_spec (t := 4) (c := 4) (x := 1) (by omega) (by norm_num) (by norm_num) (by norm_num) with
      ⟨hρ0, _, hlt_pos, _⟩
    have hρ_lt : smallestPosRoot (sunflowerPoly 4 4 1) < (3 / 16 : ℝ) := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hlt
      · have hzero := (sunflowerPoly_root_spec (t := 4) (c := 4) (x := 1) (by omega) (by norm_num) (by norm_num) (by norm_num)).2.1
        rw [← heq] at hzero; linarith
      · have := hlt_pos (3 / 16 : ℝ) (by norm_num) hlt; linarith
    have hth1_gt : (16 / 3 : ℝ) < thetaSun 4 (4 : ℝ) (1 : ℝ) := by
      unfold thetaSun growthRate
      have hinv := inv_strictAnti₀ hρ0 hρ_lt
      norm_num at hinv; exact hinv
    have hle := (ThetaSun_spec (t := 4) (c := 4) (by omega) (by omega)).2.2.2.1 1 (by omega)
    exact lt_of_lt_of_le hth1_gt (by simpa using hle)
  have hb44_le3 : bSun 4 4 ≤ 3 := by
    unfold bSun zetaInt
    refine Nat.ceil_le.mpr (le_of_lt ?_)
    have hTh_pos : 0 < ThetaSun 4 4 := by linarith
    have : ((4 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) / ThetaSun 4 4) = 16 / ThetaSun 4 4 := by norm_num; ring
    rw [this, div_lt_iff₀ hTh_pos]; norm_num; linarith
  let Jstar : Finset (Fin 4) := {0, 1, 2}
  let W : WeightProfile 4 4 :=
    ⟨fun J => if J = Jstar then 1 else if J = ({3} : Finset (Fin 4)) then 4 else if J.card = 1 then 3 else 0⟩
  have hW_valid : W.Valid := by
    refine ⟨by decide, ?_⟩
    intro j; fin_cases j <;> decide
  have hmin_b : ∀ J : Finset (Fin 4), 2 ≤ J.card → 0 < W.w J → bSun 4 4 ≤ J.card := by
    intro J hJ2 hw
    have hEq : J = Jstar := by
      by_contra hne
      have h1 : J.card ≠ 1 := by omega
      have h3 : J ≠ ({3} : Finset (Fin 4)) := fun h => by subst h; simp at hJ2
      simp [W, hne, h3, h1] at hw
    subst hEq; exact le_trans hb44_le3 (by decide)
  have h4B := (mainTheorem4B 4 4 (by omega) (by omega)).1 W hW_valid hmin_b
  have hlt : weightGrowthRate W < ThetaSun 4 4 :=
    h4B.2 ⟨Jstar, by decide, by decide, by decide, Or.inr (Or.inr ⟨0, by decide, by decide⟩)⟩
  exact ⟨hb44_le3, W, hW_valid, hmin_b, hlt⟩

end NonVacuityWitnesses

end

end ColoringChannels
