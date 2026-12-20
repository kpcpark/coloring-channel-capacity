module

public import ColoringChannels.Foundation
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Coloring Channels — Module 5: `(k - 1)` Coloring-Telescoping Split-Shearer & Fixed-`c` Optimality (`ColoringChannels/ColoringTelescoping.lean`)

Proves **Main Theorem 2A** and **Main Theorem 2B**:
1. **Part Q (Single-Coloring Deletion):** Sharpens `Lemma D.4`'s `(1 - ζ)^{-k}` to `(1 - ζ)^{-(k - 1)}`
   via strong induction on `|U|` using `sigPolyOn_div_erase` and product telescoping.
2. **Part R (Universal `∀ U` Large-Signature Induction):** Adds large signatures `|K| ≥ k + 1` one
   by one using `sigPolyOn_shearer_mono`, discrete quasi-convexity of `b ↦ F_b(t, b, u, ζ)` on
   `[k + 1, t]`, and AM-GM (`prod_le_avg_pow`), proving `MainTheorem2A_Prop`.
3. **Universal `t ζ_int(t, c)` Bounds & Fixed-`c` Asymptotics:** Proves all 8 conjuncts of
   `MainTheorem2B_Prop`, resolving `Section VIII` Open Problem #2 (`lim_{t → ∞} Θ(t, c)/Θ_sun(t, c) = 1`).
-/

namespace ColoringChannels

@[expose] public section

open Finset
open scoped Classical

/-! ### 1. Part Q: Single-Coloring Deletion & `(k - 1)` Product Telescoping -/

section MainTheorem2A

/-- Telescoping lower bound on `sigPolyOn w U z / sigPolyOn w (U \ S) z` across a subset `S ⊆ U`. -/
private lemma sigPolyOn_telescoping_prod {t : ℕ} (w : Finset (Fin t) → ℝ) (z : ℝ)
    {U S : Finset (Fin t)} (hSU : S ⊆ U) {a : Fin t → ℝ}
    (ha_pos : ∀ j ∈ S, 0 < a j)
    (hpos : ∀ V ⊆ U, 0 < sigPolyOn w V z)
    (hratio : ∀ V ⊆ U, ∀ j ∈ V, a j ≤ sigPolyOn w V z / sigPolyOn w (V.erase j) z) :
    (∏ j ∈ S, a j) * sigPolyOn w (U \ S) z ≤ sigPolyOn w U z := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S' hjS' ih =>
    have hS'U : S' ⊆ U := Finset.Subset.trans (Finset.subset_insert j S') hSU
    have hjU : j ∈ U := hSU (Finset.mem_insert_self j S')
    have hj_mem : j ∈ U \ S' := Finset.mem_sdiff.mpr ⟨hjU, hjS'⟩
    have hUS'_sub : U \ S' ⊆ U := Finset.sdiff_subset
    have hdiff_eq : U \ insert j S' = (U \ S').erase j := by
      ext x; simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
    have hP_erase_pos : 0 < sigPolyOn w ((U \ S').erase j) z :=
      hpos _ (Finset.Subset.trans (Finset.erase_subset j _) hUS'_sub)
    have hstep : a j * sigPolyOn w ((U \ S').erase j) z ≤ sigPolyOn w (U \ S') z :=
      (le_div_iff₀ hP_erase_pos).mp (hratio (U \ S') hUS'_sub j hj_mem)
    have hprod_nn : 0 ≤ ∏ i ∈ S', a i :=
      Finset.prod_nonneg (fun i hi => le_of_lt (ha_pos i (Finset.mem_insert_of_mem hi)))
    have hih := ih hS'U (fun i hi => ha_pos i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert hjS', hdiff_eq]
    calc (a j * ∏ i ∈ S', a i) * sigPolyOn w ((U \ S').erase j) z
        = (∏ i ∈ S', a i) * (a j * sigPolyOn w ((U \ S').erase j) z) := by ring
      _ ≤ (∏ i ∈ S', a i) * sigPolyOn w (U \ S') z := mul_le_mul_of_nonneg_left hstep hprod_nn
      _ ≤ sigPolyOn w U z := hih

/-- **Part Q (Single-Coloring Deletion):** For `smallW J = if |J| ≤ k then W.w J else 0` and
`0 ≤ z ≤ (ζ / c) * (1 - ζ)^(k - 1)`, every `U ⊆ Fin t` satisfies strict positivity and the
exact per-coordinate ratio bound `1 - (degSmall(j)/c) * ζ ≤ P_U / P_{U \ {j}}`. -/
theorem partQ_coloring_telescoping {t k : ℕ} (hk1 : 1 ≤ k) {c : ℝ} (hc : 0 < c)
    (W : RealWeightProfile t c) (hW : W.Valid) {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    {z : ℝ} (_hz0 : 0 ≤ z) (hz_le : z ≤ (ζ / c) * (1 - ζ) ^ (k - 1)) :
    let smallW : Finset (Fin t) → ℝ := fun J => if J.card ≤ k then W.w J else 0
    ∀ U : Finset (Fin t),
      0 < sigPolyOn smallW U z ∧
      (∀ j ∈ U,
        1 - ((∑ J : Finset (Fin t), if j ∈ J then smallW J else 0) / c) * ζ ≤
          sigPolyOn smallW U z / sigPolyOn smallW (U.erase j) z) := by
  intro smallW
  have h1mζ_pos : 0 < 1 - ζ := by linarith
  have h1mζ_le1 : 1 - ζ ≤ 1 := by linarith
  have hsmall_nn : ∀ J, 0 ≤ smallW J := by
    intro J; dsimp [smallW]; split_ifs; exact hW.2.1 J; exact le_rfl
  have hdeg_le : ∀ j : Fin t, (∑ J : Finset (Fin t), if j ∈ J then smallW J else 0) ≤ c := by
    intro j
    calc ∑ J : Finset (Fin t), (if j ∈ J then smallW J else 0)
        ≤ ∑ J : Finset (Fin t), (if j ∈ J then W.w J else 0) := by
          refine Finset.sum_le_sum (fun J _ => ?_)
          split_ifs
          · dsimp [smallW]; split_ifs; exact le_rfl; exact hW.2.1 J
          · exact le_rfl
      _ = c := hW.2.2 j
  have hmain : ∀ n : ℕ, ∀ U : Finset (Fin t), U.card = n →
      0 < sigPolyOn smallW U z ∧
      (∀ j ∈ U,
        1 - ((∑ J : Finset (Fin t), if j ∈ J then smallW J else 0) / c) * ζ ≤
          sigPolyOn smallW U z / sigPolyOn smallW (U.erase j) z) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U hUn
      have hsub_ih : ∀ V : Finset (Fin t), V ⊂ U →
          0 < sigPolyOn smallW V z ∧
          (∀ j ∈ V,
            1 - ((∑ J : Finset (Fin t), if j ∈ J then smallW J else 0) / c) * ζ ≤
              sigPolyOn smallW V z / sigPolyOn smallW (V.erase j) z) := by
        intro V hVU
        exact ih V.card (hUn ▸ Finset.card_lt_card hVU) V rfl
      have hratio_U : ∀ j ∈ U,
          1 - ((∑ J : Finset (Fin t), if j ∈ J then smallW J else 0) / c) * ζ ≤
            sigPolyOn smallW U z / sigPolyOn smallW (U.erase j) z := by
        intro j hjU
        have hUe_ssub : U.erase j ⊂ U := Finset.erase_ssubset hjU
        have hUe_pos : 0 < sigPolyOn smallW (U.erase j) z := (hsub_ih (U.erase j) hUe_ssub).1
        rw [sigPolyOn_div_erase smallW j z (ne_of_gt hUe_pos)]
        have hterm_le : ∀ J ∈ U.powerset.filter (fun J => j ∈ J),
            (smallW J * z) * (sigPolyOn smallW (U \ J) z / sigPolyOn smallW (U.erase j) z) ≤
              (smallW J / c) * ζ := by
          intro J hJ
          rcases Finset.mem_filter.mp hJ with ⟨hJpow, hjJ⟩
          have hJU : J ⊆ U := Finset.mem_powerset.mp hJpow
          by_cases hJk : J.card ≤ k
          · let S : Finset (Fin t) := J.erase j
            have hSUe : S ⊆ U.erase j := Finset.erase_subset_erase j hJU
            have hdiff : (U.erase j) \ S = U \ J := by
              ext x; simp only [S, Finset.mem_sdiff, Finset.mem_erase]
              constructor
              · rintro ⟨⟨hxne, hxU⟩, hxS⟩
                exact ⟨hxU, fun hxJ => hxS ⟨hxne, hxJ⟩⟩
              · rintro ⟨hxU, hxJ⟩
                exact ⟨⟨fun h => hxJ (h ▸ hjJ), hxU⟩, fun h => hxJ h.2⟩
            have htel := sigPolyOn_telescoping_prod smallW z hSUe (a := fun _ => 1 - ζ)
              (fun _ _ => h1mζ_pos)
              (fun V hV => (hsub_ih V (lt_of_le_of_lt hV hUe_ssub)).1)
              (fun V hV i hiV => by
                have hr := (hsub_ih V (lt_of_le_of_lt hV hUe_ssub)).2 i hiV
                have hdiv_le : (∑ K : Finset (Fin t), if i ∈ K then smallW K else 0) / c ≤ 1 :=
                  (div_le_one hc).mpr (hdeg_le i)
                have hmul_le : ((∑ K : Finset (Fin t), if i ∈ K then smallW K else 0) / c) * ζ ≤ ζ := by
                  nlinarith
                linarith)
            rw [Finset.prod_const, hdiff] at htel
            have hScard : S.card ≤ k - 1 := by
              have h1 : S.card = J.card - 1 := Finset.card_erase_of_mem hjJ
              omega
            have hpow_le : (1 - ζ) ^ (k - 1) ≤ (1 - ζ) ^ S.card :=
              pow_le_pow_of_le_one (le_of_lt h1mζ_pos) h1mζ_le1 hScard
            have hPUJ_pos : 0 < sigPolyOn smallW (U \ J) z := by
              have hUJ_ssub : U \ J ⊂ U := by
                rw [← hdiff]
                exact lt_of_le_of_lt Finset.sdiff_subset hUe_ssub
              exact (hsub_ih (U \ J) hUJ_ssub).1
            have hpow_mul : (1 - ζ) ^ (k - 1) * sigPolyOn smallW (U \ J) z ≤
                sigPolyOn smallW (U.erase j) z :=
              le_trans (mul_le_mul_of_nonneg_right hpow_le (le_of_lt hPUJ_pos)) htel
            have hratio_le : sigPolyOn smallW (U \ J) z / sigPolyOn smallW (U.erase j) z ≤
                ((1 - ζ) ^ (k - 1))⁻¹ := by
              rw [div_le_iff₀ hUe_pos]
              have hpos_pow : 0 < (1 - ζ) ^ (k - 1) := pow_pos h1mζ_pos _
              calc sigPolyOn smallW (U \ J) z
                  = ((1 - ζ) ^ (k - 1))⁻¹ * ((1 - ζ) ^ (k - 1) * sigPolyOn smallW (U \ J) z) := by
                    field_simp [ne_of_gt hpos_pow]
                _ ≤ ((1 - ζ) ^ (k - 1))⁻¹ * sigPolyOn smallW (U.erase j) z :=
                    mul_le_mul_of_nonneg_left hpow_mul (inv_nonneg.mpr (le_of_lt hpos_pow))
            have hpos_pow : 0 < (1 - ζ) ^ (k - 1) := pow_pos h1mζ_pos _
            calc (smallW J * z) * (sigPolyOn smallW (U \ J) z / sigPolyOn smallW (U.erase j) z)
                ≤ (smallW J * ((ζ / c) * (1 - ζ) ^ (k - 1))) * ((1 - ζ) ^ (k - 1))⁻¹ := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_left hz_le (hsmall_nn J)) hratio_le
                    (div_nonneg (le_of_lt hPUJ_pos) (le_of_lt hUe_pos))
                    (mul_nonneg (hsmall_nn J) (mul_nonneg (div_nonneg (le_of_lt hζ0) (le_of_lt hc))
                      (le_of_lt hpos_pow)))
              _ = (smallW J / c) * ζ := by field_simp [ne_of_gt hpos_pow, ne_of_gt hc]
          · have h0 : smallW J = 0 := by simp [smallW, hJk]
            rw [h0]; simp
        have hsum_le : ∑ J ∈ U.powerset.filter (fun J => j ∈ J),
            (smallW J * z) * (sigPolyOn smallW (U \ J) z / sigPolyOn smallW (U.erase j) z) ≤
            ((∑ J : Finset (Fin t), if j ∈ J then smallW J else 0) / c) * ζ := by
          calc ∑ J ∈ U.powerset.filter (fun J => j ∈ J),
                (smallW J * z) * (sigPolyOn smallW (U \ J) z / sigPolyOn smallW (U.erase j) z)
              ≤ ∑ J ∈ U.powerset.filter (fun J => j ∈ J), (smallW J / c) * ζ :=
                Finset.sum_le_sum hterm_le
            _ ≤ ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin t) => j ∈ J), (smallW J / c) * ζ := by
                refine Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.filter_subset_filter _ (Finset.subset_univ _))
                  (fun K _ _ => mul_nonneg (div_nonneg (hsmall_nn K) (le_of_lt hc)) (le_of_lt hζ0))
            _ = ((∑ J ∈ Finset.univ.filter (fun J : Finset (Fin t) => j ∈ J), smallW J) / c) * ζ := by
                rw [← Finset.sum_mul, ← Finset.sum_div]
            _ = ((∑ J : Finset (Fin t), if j ∈ J then smallW J else 0) / c) * ζ := by
                rw [Finset.sum_filter]
        linarith
      refine ⟨?_, hratio_U⟩
      rcases U.eq_empty_or_nonempty with rfl | ⟨j, hjU⟩
      · rw [sigPolyOn_empty]; norm_num
      · have hUe_pos : 0 < sigPolyOn smallW (U.erase j) z :=
          (hsub_ih (U.erase j) (Finset.erase_ssubset hjU)).1
        have hdiv_le : (∑ J : Finset (Fin t), if j ∈ J then smallW J else 0) / c ≤ 1 :=
          (div_le_one hc).mpr (hdeg_le j)
        have hrat_pos : 0 < sigPolyOn smallW U z / sigPolyOn smallW (U.erase j) z := by
          have hr := hratio_U j hjU
          have h1 : ((∑ J : Finset (Fin t), if j ∈ J then smallW J else 0) / c) * ζ ≤ ζ := by
            nlinarith
          linarith
        exact (div_pos_iff_of_pos_right hUe_pos).mp hrat_pos
  exact fun U => hmain U.card U rfl

/-- Elementary discrete quasi-convexity of `b ↦ A^b / b` for `A ≥ 1`: on any integer interval
`[b₀, b₁]` (`1 ≤ b₀`), the maximum is achieved at an endpoint. -/
private lemma pow_div_nat_le_max_endpoints {A : ℝ} (hA : 1 ≤ A) {b₀ b b₁ : ℕ}
    (hb₀ : 1 ≤ b₀) (hlo : b₀ ≤ b) (hhi : b ≤ b₁) :
    A ^ b / (b : ℝ) ≤ max (A ^ b₀ / (b₀ : ℝ)) (A ^ b₁ / (b₁ : ℝ)) := by
  have hA_pos : 0 < A := by linarith
  by_cases hinc : (b : ℝ) + 1 ≤ A * (b : ℝ)
  · suffices h : ∀ d : ℕ, A ^ b / (b : ℝ) ≤ A ^ (b + d) / ((b + d : ℕ) : ℝ) by
      have h1 := h (b₁ - b)
      have heq : b + (b₁ - b) = b₁ := by omega
      rw [heq] at h1
      exact le_trans h1 (le_max_right _ _)
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      refine le_trans ih ?_
      have hm_pos : (0 : ℝ) < ((b + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b + d)
      have hm1_pos : (0 : ℝ) < ((b + d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b + d + 1)
      rw [show b + (d + 1) = (b + d) + 1 by omega, div_le_div_iff₀ hm_pos hm1_pos, pow_succ]
      have hbd : (b : ℝ) ≤ ((b + d : ℕ) : ℝ) := by exact_mod_cast (by omega : b ≤ b + d)
      have hstep : ((b + d : ℕ) : ℝ) + 1 ≤ A * ((b + d : ℕ) : ℝ) := by nlinarith
      have hcast : ((b + d + 1 : ℕ) : ℝ) = ((b + d : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hpow_nn : 0 ≤ A ^ (b + d) := pow_nonneg (le_of_lt hA_pos) _
      nlinarith
  · push Not at hinc
    suffices h : ∀ d : ℕ, d ≤ b - b₀ →
        A ^ b / (b : ℝ) ≤ A ^ (b - d) / ((b - d : ℕ) : ℝ) by
      have h1 := h (b - b₀) le_rfl
      have heq : b - (b - b₀) = b₀ := by omega
      rw [heq] at h1
      exact le_trans h1 (le_max_left _ _)
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      refine le_trans (ih (by omega)) ?_
      have hm_pos : (0 : ℝ) < ((b - (d + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b - (d + 1))
      have hm1_pos : (0 : ℝ) < ((b - d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b - d)
      rw [div_le_div_iff₀ hm1_pos hm_pos]
      have hsucc : b - d = (b - (d + 1)) + 1 := by omega
      rw [hsucc, pow_succ]
      have hle_b : ((b - (d + 1) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : b - (d + 1) ≤ b)
      have hstep : A * ((b - (d + 1) : ℕ) : ℝ) ≤ ((b - (d + 1) : ℕ) : ℝ) + 1 := by nlinarith
      have hcast : (((b - (d + 1)) + 1 : ℕ) : ℝ) = ((b - (d + 1) : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hpow_nn : 0 ≤ A ^ (b - (d + 1)) := pow_nonneg (le_of_lt hA_pos) _
      nlinarith

/-- Endpoint dominance for `F_b`: for `k + 1 ≤ b ≤ t`, `F_b t b u ζ ≤ max (M_b t (k+1) ζ) (F_b t t u ζ)`. -/
private lemma F_b_le_max_Mb_Ft {t k b : ℕ} (hk1 : 1 ≤ k) (hlo : k + 1 ≤ b) (hhi : b ≤ t)
    {u ζ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    F_b t b u ζ ≤ max (M_b t (k + 1) ζ) (F_b t t u ζ) := by
  have hden_pos : 0 < 1 - (1 - u) * ζ := by nlinarith
  have hden_le1 : 1 - (1 - u) * ζ ≤ 1 := by nlinarith
  let A : ℝ := (1 - (1 - u) * ζ)⁻¹
  have hA : 1 ≤ A := (one_le_inv₀ hden_pos).mpr hden_le1
  have hkey := pow_div_nat_le_max_endpoints hA (by omega : 1 ≤ k + 1) hlo hhi
  have hF_eq : ∀ m : ℕ, F_b t m u ζ = ((t : ℝ) * (u * ζ)) * (A ^ m / (m : ℝ)) := by
    intro m; unfold F_b; dsimp [A]; rw [inv_pow]; ring
  have hc_nn : 0 ≤ (t : ℝ) * (u * ζ) := by positivity
  rw [hF_eq b]
  have hmul : ((t : ℝ) * (u * ζ)) * (A ^ b / (b : ℝ)) ≤
      max (((t : ℝ) * (u * ζ)) * (A ^ (k + 1) / ((k + 1 : ℕ) : ℝ)))
          (((t : ℝ) * (u * ζ)) * (A ^ t / (t : ℝ))) := by
    rcases le_max_iff.mp hkey with h1 | h2
    · exact le_max_of_le_left (mul_le_mul_of_nonneg_left h1 hc_nn)
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left h2 hc_nn)
  rw [← hF_eq (k + 1), ← hF_eq t] at hmul
  have hMb := lemma_D_2_F_b_le_M_b (t := t) (b := k + 1) (by omega) hu0 hu1 hζ0 hζ1
  exact le_trans hmul (max_le_max_right _ hMb)

/-- Single-signature deletion identity on `sigPolyOn` when toggling one nonempty signature `K`. -/
private lemma sigPolyOn_insert_sig {t : ℕ} (w : Finset (Fin t) → ℝ) (K : Finset (Fin t))
    (hKne : K.Nonempty) (hK0 : w K = 0) (vK : ℝ) (U : Finset (Fin t)) (z : ℝ) :
    let w' : Finset (Fin t) → ℝ := fun J => if J = K then vK else w J
    sigPolyOn w' U z =
      if K ⊆ U then sigPolyOn w U z - (vK * z) * sigPolyOn w (U \ K) z
      else sigPolyOn w U z := by
  intro w'
  have hprod_not_mem : ∀ ℱ : Finset (Finset (Fin t)), K ∉ ℱ →
      ∏ J ∈ ℱ, (-w' J * z) = ∏ J ∈ ℱ, (-w J * z) := by
    intro ℱ hKnot
    refine Finset.prod_congr rfl (fun J hJ => ?_)
    have hne : J ≠ K := fun h => hKnot (h ▸ hJ)
    simp [w', hne]
  have hnot_eq : ∑ ℱ ∈ (disjointFamiliesOn U).filter (fun ℱ => K ∉ ℱ), ∏ J ∈ ℱ, (-w' J * z) =
      sigPolyOn w U z := by
    unfold sigPolyOn
    rw [← Finset.sum_filter_add_sum_filter_not (disjointFamiliesOn U) (fun ℱ => K ∉ ℱ)]
    have hzero : ∑ ℱ ∈ (disjointFamiliesOn U).filter (fun ℱ => ¬ K ∉ ℱ), ∏ J ∈ ℱ, (-w J * z) = 0 := by
      refine Finset.sum_eq_zero (fun ℱ hℱ => ?_)
      have hKmem : K ∈ ℱ := by simpa using (Finset.mem_filter.mp hℱ).2
      exact Finset.prod_eq_zero hKmem (by simp [hK0])
    rw [hzero, add_zero]
    exact Finset.sum_congr rfl (fun ℱ hℱ => hprod_not_mem ℱ (Finset.mem_filter.mp hℱ).2)
  split_ifs with hKU
  · change ∑ ℱ ∈ disjointFamiliesOn U, ∏ J ∈ ℱ, (-w' J * z) =
      sigPolyOn w U z - vK * z * sigPolyOn w (U \ K) z
    rw [← Finset.sum_filter_add_sum_filter_not (disjointFamiliesOn U) (fun ℱ => K ∉ ℱ), hnot_eq]
    have hmem_eq :
        ∑ ℱ ∈ (disjointFamiliesOn U).filter (fun ℱ => ¬ K ∉ ℱ), ∏ J ∈ ℱ, (-w' J * z) =
        -(vK * z) * sigPolyOn w (U \ K) z := by
      unfold sigPolyOn
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun ℱ _ => ℱ.erase K) ?_ ?_ ?_ ?_
      · intro ℱ hℱ
        rcases Finset.mem_filter.mp hℱ with ⟨hℱfam, hKmem⟩
        have hKmem' : K ∈ ℱ := by simpa using hKmem
        rcases Finset.mem_filter.mp hℱfam with ⟨hℱpow, hℱdisj⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun J hJ => ?_), ?_⟩
        · rcases Finset.mem_erase.mp hJ with ⟨hJne, hJℱ⟩
          have hJU := Finset.mem_filter.mp (Finset.mem_powerset.mp hℱpow hJℱ)
          have hdisj := hℱdisj J hJℱ K hKmem' hJne
          exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun x hx =>
            Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp hJU.1 hx,
              Finset.disjoint_left.mp hdisj hx⟩), hJU.2⟩
        · intro J₁ hJ₁ J₂ hJ₂ hne
          exact hℱdisj J₁ (Finset.mem_of_mem_erase hJ₁) J₂ (Finset.mem_of_mem_erase hJ₂) hne
      · intro ℱ₁ hℱ₁ ℱ₂ hℱ₂ heq
        have hK1 : K ∈ ℱ₁ := by simpa using (Finset.mem_filter.mp hℱ₁).2
        have hK2 : K ∈ ℱ₂ := by simpa using (Finset.mem_filter.mp hℱ₂).2
        rw [← Finset.insert_erase hK1, ← Finset.insert_erase hK2, heq]
      · intro 𝒢 h𝒢
        rcases Finset.mem_filter.mp h𝒢 with ⟨h𝒢pow, h𝒢disj⟩
        have hKnot : K ∉ 𝒢 := by
          intro hKmem
          have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_powerset.mp h𝒢pow hKmem)).1
          rcases hKne with ⟨a, ha⟩
          exact (Finset.mem_sdiff.mp (hsub ha)).2 ha
        refine ⟨insert K 𝒢, ?_, Finset.erase_insert hKnot⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩, by simp⟩
        · intro J hJ
          rcases Finset.mem_insert.mp hJ with rfl | hJ𝒢
          · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hKU, hKne⟩
          · have hJ' := Finset.mem_filter.mp (Finset.mem_powerset.mp h𝒢pow hJ𝒢)
            exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
              (Finset.Subset.trans (Finset.mem_powerset.mp hJ'.1) Finset.sdiff_subset), hJ'.2⟩
        · intro J₁ hJ₁ J₂ hJ₂ hne
          rcases Finset.mem_insert.mp hJ₁ with rfl | hJ₁' <;>
          rcases Finset.mem_insert.mp hJ₂ with rfl | hJ₂'
          · exact absurd rfl hne
          · have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_powerset.mp h𝒢pow hJ₂')).1
            exact Finset.disjoint_right.mpr (fun a ha => (Finset.mem_sdiff.mp (hsub ha)).2)
          · have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_powerset.mp h𝒢pow hJ₁')).1
            exact Finset.disjoint_left.mpr (fun a ha => (Finset.mem_sdiff.mp (hsub ha)).2)
          · exact h𝒢disj J₁ hJ₁' J₂ hJ₂' hne
      · intro ℱ hℱ
        have hKmem : K ∈ ℱ := by simpa using (Finset.mem_filter.mp hℱ).2
        rw [← Finset.mul_prod_erase ℱ _ hKmem, hprod_not_mem (ℱ.erase K) (Finset.notMem_erase K ℱ)]
        simp only [w', ite_true]; ring
    rw [hmem_eq]; ring
  · change ∑ ℱ ∈ disjointFamiliesOn U, ∏ J ∈ ℱ, (-w' J * z) = sigPolyOn w U z
    rw [← Finset.sum_filter_add_sum_filter_not (disjointFamiliesOn U) (fun ℱ => K ∉ ℱ), hnot_eq]
    have hzero : ∑ ℱ ∈ (disjointFamiliesOn U).filter (fun ℱ => ¬ K ∉ ℱ), ∏ J ∈ ℱ, (-w' J * z) = 0 := by
      refine Finset.sum_eq_zero (fun ℱ hℱ => ?_)
      rcases Finset.mem_filter.mp hℱ with ⟨hℱfam, hKmem⟩
      have hKmem' : K ∈ ℱ := by simpa using hKmem
      have hsub := Finset.mem_powerset.mp
        (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hℱfam).1 hKmem')).1
      exact absurd hsub hKU
    rw [hzero, add_zero]

/-- **Main Theorem 2A (Sharpened `(k - 1)` Coloring-Telescoping Split-Shearer Lemma).** -/
theorem mainTheorem2A : MainTheorem2A_Prop := by
  intro t k ht hk1 hkt c hc W hW ζ hζ0 hζ1 smallW
  refine ⟨fun z hz0 hzle => partQ_coloring_telescoping hk1 hc W hW hζ0 hζ1 hz0 hzle, ?_⟩
  intro hFtt
  let α : ℝ := max (((1 - ζ) ^ (k - 1))⁻¹) (max (M_b t (k + 1) ζ) 1)
  have h1mζ_pos : 0 < 1 - ζ := by linarith
  have hα_ge1 : 1 ≤ α := le_trans (le_max_right _ _) (le_max_right _ _)
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα_ge1
  have hα_ge_inv : ((1 - ζ) ^ (k - 1))⁻¹ ≤ α := le_max_left _ _
  have hα_ge_Mb : M_b t (k + 1) ζ ≤ α := le_trans (le_max_left _ _) (le_max_right _ _)
  let z₀ : ℝ := ζ / (c * α)
  have hz₀_pos : 0 < z₀ := by dsimp [z₀]; positivity
  have hz₀_inv : z₀⁻¹ = α * (c / ζ) := by
    dsimp [z₀]; field_simp [ne_of_gt hc, ne_of_gt hζ0, ne_of_gt hα_pos]
  have hneg : ∃ z₁ > 0, sigPoly W.w z₁ ≤ 0 := by
    rcases realWeightProfile_has_root_le_inv (by omega) hc W hW with ⟨z₁, hz₁, hzero⟩
    exact ⟨z₁, hz₁.1, le_of_eq hzero⟩
  have hθ₀ : 0 < z₀⁻¹ := inv_pos.mpr hz₀_pos
  rw [← hz₀_inv]
  refine growthRate_le_of_pos_on_Ico (sigPolyOn_continuous W.w Finset.univ)
    (by rw [sigPolyOn_zero]; norm_num) hneg hθ₀ ?_
  intro z ⟨hz0, hz_lt⟩
  rw [inv_inv] at hz_lt
  have hz_le_Q : z ≤ (ζ / c) * (1 - ζ) ^ (k - 1) := by
    have hpow_pos : 0 < (1 - ζ) ^ (k - 1) := pow_pos h1mζ_pos _
    have h1 : α⁻¹ ≤ (1 - ζ) ^ (k - 1) := by
      have := inv_anti₀ (inv_pos.mpr hpow_pos) hα_ge_inv
      rwa [inv_inv] at this
    calc z ≤ z₀ := le_of_lt hz_lt
      _ = (ζ / c) * α⁻¹ := by dsimp [z₀]; field_simp [ne_of_gt hc, ne_of_gt hα_pos]
      _ ≤ (ζ / c) * (1 - ζ) ^ (k - 1) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg (le_of_lt hζ0) (le_of_lt hc))
  have hQ := partQ_coloring_telescoping hk1 hc W hW hζ0 hζ1 hz0 hz_le_Q
  let largeB : Finset (Finset (Fin t)) := Finset.univ.filter (fun J => k + 1 ≤ J.card)
  let degLarge : Fin t → ℝ := fun j => ∑ J : Finset (Fin t), if j ∈ J ∧ k + 1 ≤ J.card then W.w J else 0
  let uOf : Fin t → ℝ := fun j => degLarge j / c
  have hdeg_split : ∀ j : Fin t,
      (∑ J : Finset (Fin t), if j ∈ J then smallW J else 0) + degLarge j = c := by
    intro j
    rw [← hW.2.2 j, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun J _ => ?_)
    dsimp [smallW]; by_cases hj : j ∈ J
    · by_cases hJk : J.card ≤ k
      · have hnot : ¬ (k + 1 ≤ J.card) := by omega
        simp [hj, hJk, hnot]
      · have hge : k + 1 ≤ J.card := by omega
        simp [hj, hJk, hge]
    · simp [hj]
  have hu_bounds : ∀ j : Fin t, 0 ≤ uOf j ∧ uOf j ≤ 1 := by
    intro j
    have hdl_nn : 0 ≤ degLarge j :=
      Finset.sum_nonneg (fun J _ => by split_ifs; exact hW.2.1 J; exact le_rfl)
    have hds_nn : 0 ≤ ∑ J : Finset (Fin t), if j ∈ J then smallW J else 0 :=
      Finset.sum_nonneg (fun J _ => by
        split_ifs; dsimp [smallW]; split_ifs; exact hW.2.1 J; exact le_rfl; exact le_rfl)
    exact ⟨div_nonneg hdl_nn (le_of_lt hc), (div_le_one hc).mpr (by linarith [hdeg_split j])⟩
  have hsum_lt_small : ∀ U : Finset (Fin t),
      ∑ K ∈ largeB.filter (fun K => K ⊆ U), (W.w K * z) * sigPolyOn smallW (U \ K) z <
        sigPolyOn smallW U z := by
    intro U
    have hPU_pos : 0 < sigPolyOn smallW U z := (hQ U).1
    rw [← div_lt_one hPU_pos, Finset.sum_div]
    have hterm_amgm : ∀ K ∈ largeB.filter (fun K => K ⊆ U),
        (W.w K * z) * sigPolyOn smallW (U \ K) z / sigPolyOn smallW U z ≤
          (W.w K * z) * ((∑ j ∈ K, ((1 - (1 - uOf j) * ζ)⁻¹) ^ K.card) / (K.card : ℝ)) := by
      intro K hK
      rcases Finset.mem_filter.mp hK with ⟨hKl, hKU⟩
      have hKcard : k + 1 ≤ K.card := (Finset.mem_filter.mp hKl).2
      have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
      have ha_pos : ∀ j ∈ K, 0 < 1 - (1 - uOf j) * ζ := by
        intro j _; have := hu_bounds j; nlinarith
      have htel := sigPolyOn_telescoping_prod smallW z hKU (a := fun j => 1 - (1 - uOf j) * ζ)
        ha_pos (fun V _ => (hQ V).1) (fun V _ j hjV => by
          have hr := (hQ V).2 j hjV
          have h1u : (∑ J : Finset (Fin t), if j ∈ J then smallW J else 0) / c = 1 - uOf j := by
            dsimp [uOf]; field_simp [ne_of_gt hc]; linarith [hdeg_split j]
          rwa [h1u] at hr)
      have hprod_pos : 0 < ∏ j ∈ K, (1 - (1 - uOf j) * ζ) := Finset.prod_pos ha_pos
      have hrat_le : sigPolyOn smallW (U \ K) z / sigPolyOn smallW U z ≤
          ∏ j ∈ K, (1 - (1 - uOf j) * ζ)⁻¹ := by
        rw [Finset.prod_inv_distrib, div_le_iff₀ hPU_pos]
        calc sigPolyOn smallW (U \ K) z
            = (∏ j ∈ K, (1 - (1 - uOf j) * ζ))⁻¹ *
                ((∏ j ∈ K, (1 - (1 - uOf j) * ζ)) * sigPolyOn smallW (U \ K) z) := by
              rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hprod_pos), one_mul]
          _ ≤ (∏ j ∈ K, (1 - (1 - uOf j) * ζ))⁻¹ * sigPolyOn smallW U z :=
              mul_le_mul_of_nonneg_left htel (inv_nonneg.mpr (le_of_lt hprod_pos))
      have hamgm_pow := prod_le_avg_pow K hKne
        (fun j => ((1 - (1 - uOf j) * ζ)⁻¹) ^ K.card)
        (fun j hj => pow_nonneg (inv_nonneg.mpr (le_of_lt (ha_pos j hj))) _)
      have hpp : (∏ j ∈ K, (1 - (1 - uOf j) * ζ)⁻¹) ^ K.card =
          ∏ j ∈ K, ((1 - (1 - uOf j) * ζ)⁻¹) ^ K.card :=
        (Finset.prod_pow K _ _).symm
      rw [← hpp] at hamgm_pow
      have hamgm : ∏ j ∈ K, (1 - (1 - uOf j) * ζ)⁻¹ ≤
          (∑ j ∈ K, ((1 - (1 - uOf j) * ζ)⁻¹) ^ K.card) / (K.card : ℝ) :=
        le_of_pow_le_pow_left₀ (by omega : K.card ≠ 0)
          (div_nonneg (Finset.sum_nonneg (fun j hj => pow_nonneg (inv_nonneg.mpr (le_of_lt (ha_pos j hj))) _))
            (Nat.cast_nonneg _)) hamgm_pow
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (le_trans hrat_le hamgm) (mul_nonneg (hW.2.1 K) hz0)
    have hsum1 : ∑ K ∈ largeB.filter (fun K => K ⊆ U),
          (W.w K * z) * sigPolyOn smallW (U \ K) z / sigPolyOn smallW U z ≤
        ∑ K ∈ largeB, (W.w K * z) * ((∑ j ∈ K, ((1 - (1 - uOf j) * ζ)⁻¹) ^ K.card) / (K.card : ℝ)) := by
      refine le_trans (Finset.sum_le_sum hterm_amgm) ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun K hK _ => ?_)
      refine mul_nonneg (mul_nonneg (hW.2.1 K) hz0) (div_nonneg ?_ (Nat.cast_nonneg _))
      refine Finset.sum_nonneg (fun j _ => pow_nonneg (inv_nonneg.mpr ?_) _)
      have := hu_bounds j; nlinarith
    have hswap : ∑ K ∈ largeB,
          (W.w K * z) * ((∑ j ∈ K, ((1 - (1 - uOf j) * ζ)⁻¹) ^ K.card) / (K.card : ℝ)) =
        ∑ j : Fin t, ∑ K ∈ largeB.filter (fun K => j ∈ K),
          (W.w K * z) * (((1 - (1 - uOf j) * ζ)⁻¹) ^ K.card / (K.card : ℝ)) := by
      have hrew : ∀ K ∈ largeB,
          (W.w K * z) * ((∑ j ∈ K, ((1 - (1 - uOf j) * ζ)⁻¹) ^ K.card) / (K.card : ℝ)) =
          ∑ j : Fin t, if j ∈ K then
            (W.w K * z) * (((1 - (1 - uOf j) * ζ)⁻¹) ^ K.card / (K.card : ℝ)) else 0 := by
        intro K _
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_filter]
      dsimp [largeB]
      rw [Finset.sum_filter, Finset.sum_filter]
    have hcoord_le : ∀ j : Fin t,
        ∑ K ∈ largeB.filter (fun K => j ∈ K),
          (W.w K * z) * (((1 - (1 - uOf j) * ζ)⁻¹) ^ K.card / (K.card : ℝ)) ≤
        (1 / (t : ℝ)) * ((z * c / ζ) * α) := by
      intro j
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
      by_cases huj : uOf j = 0
      · have hdl0 : degLarge j = 0 := by
          dsimp [uOf] at huj; exact (div_eq_zero_iff.mp huj).resolve_right (ne_of_gt hc)
        have hzero : ∑ K ∈ largeB.filter (fun K => j ∈ K),
            (W.w K * z) * (((1 - (1 - uOf j) * ζ)⁻¹) ^ K.card / (K.card : ℝ)) = 0 := by
          refine Finset.sum_eq_zero (fun K hK => ?_)
          rcases Finset.mem_filter.mp hK with ⟨hKl, hjK⟩
          have hKcard := (Finset.mem_filter.mp hKl).2
          have hle0 : W.w K ≤ 0 := by
            have hle := Finset.single_le_sum
              (f := fun J : Finset (Fin t) => if j ∈ J ∧ k + 1 ≤ J.card then W.w J else 0)
              (fun J _ => by split_ifs; exact hW.2.1 J; exact le_rfl) (Finset.mem_univ K)
            simp only [hjK, hKcard, and_self, ite_true] at hle
            linarith [hdl0]
          have hw0 : W.w K = 0 := le_antisymm hle0 (hW.2.1 K)
          simp [hw0]
        rw [hzero]; positivity
      · have huj_pos : 0 < uOf j := lt_of_le_of_ne (hu_bounds j).1 (Ne.symm huj)
        have hdl_pos : 0 < degLarge j := by
          dsimp [uOf] at huj_pos; exact (div_pos_iff_of_pos_right hc).mp huj_pos
        have hterm_j : ∀ K ∈ largeB.filter (fun K => j ∈ K),
            (W.w K * z) * (((1 - (1 - uOf j) * ζ)⁻¹) ^ K.card / (K.card : ℝ)) ≤
              (W.w K / degLarge j) * ((1 / (t : ℝ)) * ((z * c / ζ) * α)) := by
          intro K hK
          rcases Finset.mem_filter.mp hK with ⟨hKl, hjK⟩
          have hKlo : k + 1 ≤ K.card := (Finset.mem_filter.mp hKl).2
          have hKhi : K.card ≤ t := by simpa using K.card_le_univ
          have hF_le : F_b t K.card (uOf j) ζ ≤ α := by
            have h1 := F_b_le_max_Mb_Ft hk1 hKlo hKhi (hu_bounds j).1 (hu_bounds j).2 hζ0 hζ1
            have h2 : max (M_b t (k + 1) ζ) (F_b t t (uOf j) ζ) ≤ max (M_b t (k + 1) ζ) 1 :=
              max_le_max_left _ (hFtt j)
            exact le_trans h1 (le_trans h2 (le_max_right _ _))
          have hden_pos : 0 < 1 - (1 - uOf j) * ζ := by have := hu_bounds j; nlinarith
          have hK_pos : (0 : ℝ) < (K.card : ℝ) := by exact_mod_cast (by omega : 0 < K.card)
          have hid : (W.w K * z) * (((1 - (1 - uOf j) * ζ)⁻¹) ^ K.card / (K.card : ℝ)) =
              (W.w K / degLarge j) * ((1 / (t : ℝ)) * ((z * c / ζ) * F_b t K.card (uOf j) ζ)) := by
            unfold F_b; dsimp [uOf]
            rw [inv_pow]
            field_simp [ne_of_gt hdl_pos, ne_of_gt hc, ne_of_gt hζ0, ne_of_gt ht_pos,
              ne_of_gt hK_pos, ne_of_gt hden_pos]
          rw [hid]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hF_le (by positivity)) (by positivity))
            (div_nonneg (hW.2.1 K) (le_of_lt hdl_pos))
        calc ∑ K ∈ largeB.filter (fun K => j ∈ K),
              (W.w K * z) * (((1 - (1 - uOf j) * ζ)⁻¹) ^ K.card / (K.card : ℝ))
            ≤ ∑ K ∈ largeB.filter (fun K => j ∈ K),
                (W.w K / degLarge j) * ((1 / (t : ℝ)) * ((z * c / ζ) * α)) :=
              Finset.sum_le_sum hterm_j
          _ = ((∑ K ∈ largeB.filter (fun K => j ∈ K), W.w K) / degLarge j) *
                ((1 / (t : ℝ)) * ((z * c / ζ) * α)) := by
              rw [← Finset.sum_mul, ← Finset.sum_div]
          _ = (1 / (t : ℝ)) * ((z * c / ζ) * α) := by
              have hsumK : ∑ K ∈ largeB.filter (fun K => j ∈ K), W.w K = degLarge j := by
                dsimp [largeB, degLarge]
                rw [Finset.filter_filter, Finset.sum_filter]
                refine Finset.sum_congr rfl (fun K _ => by simp [and_comm])
              rw [hsumK, div_self (ne_of_gt hdl_pos), one_mul]
    have hfinal_le : ∑ K ∈ largeB.filter (fun K => K ⊆ U),
          (W.w K * z) * sigPolyOn smallW (U \ K) z / sigPolyOn smallW U z ≤
        (z * c / ζ) * α := by
      calc _ ≤ ∑ j : Fin t, ∑ K ∈ largeB.filter (fun K => j ∈ K),
                (W.w K * z) * (((1 - (1 - uOf j) * ζ)⁻¹) ^ K.card / (K.card : ℝ)) := by
              rw [← hswap]; exact hsum1
        _ ≤ ∑ _j : Fin t, (1 / (t : ℝ)) * ((z * c / ζ) * α) := Finset.sum_le_sum (fun j _ => hcoord_le j)
        _ = (z * c / ζ) * α := by
            have ht_ne : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            field_simp [ht_ne]
    have hlt1 : (z * c / ζ) * α < 1 := by
      have h1 : z * (c * α) < ζ := (lt_div_iff₀ (mul_pos hc hα_pos)).mp hz_lt
      rw [mul_comm, ← mul_div_assoc, div_lt_one hζ0]
      linarith
    exact lt_of_le_of_lt hfinal_le hlt1
  let wOf : Finset (Finset (Fin t)) → Finset (Fin t) → ℝ :=
    fun ℬ J => if J.card ≤ k then W.w J else if J ∈ ℬ then W.w J else 0
  have hind : ∀ ℬ : Finset (Finset (Fin t)), ℬ ⊆ largeB →
      ∀ U : Finset (Fin t),
        sigPolyOn smallW U z - ∑ K ∈ ℬ.filter (fun K => K ⊆ U), (W.w K * z) * sigPolyOn smallW (U \ K) z ≤
          sigPolyOn (wOf ℬ) U z ∧
        0 < sigPolyOn (wOf ℬ) U z := by
    intro ℬ
    induction ℬ using Finset.induction_on with
    | empty =>
      intro _ U
      have hw_eq : wOf ∅ = smallW := by
        ext J; simp [wOf, smallW]
      rw [hw_eq]; simp; exact (hQ U).1
    | @insert K₀ ℬ' hK₀not ih =>
      intro hsub U
      have hℬ'sub : ℬ' ⊆ largeB := Finset.Subset.trans (Finset.subset_insert K₀ ℬ') hsub
      have hK₀large : K₀ ∈ largeB := hsub (Finset.mem_insert_self K₀ ℬ')
      have hK₀card : k + 1 ≤ K₀.card := (Finset.mem_filter.mp hK₀large).2
      have hK₀ne : K₀.Nonempty := Finset.card_pos.mp (by omega)
      have hih := ih hℬ'sub
      have hsmall_le : ∀ J, smallW J ≤ wOf ℬ' J := by
        intro J; dsimp [smallW, wOf]
        split_ifs; exact le_rfl; exact hW.2.1 J; exact le_rfl
      have hsmall_nn : ∀ J, 0 ≤ smallW J := by
        intro J; dsimp [smallW]; split_ifs; exact hW.2.1 J; exact le_rfl
      have hmono := (sigPolyOn_shearer_mono hsmall_nn hsmall_le hz0 (U := Finset.univ)
        (fun V _ => (hih V).2)).1
      have hwK₀0 : wOf ℬ' K₀ = 0 := by
        have hnotk : ¬ K₀.card ≤ k := by omega
        simp [wOf, hnotk, hK₀not]
      have hw_ins : wOf (insert K₀ ℬ') = fun J => if J = K₀ then W.w K₀ else wOf ℬ' J := by
        ext J; dsimp [wOf]
        by_cases hJK : J = K₀
        · subst hJK; have hnotk : ¬ J.card ≤ k := by omega
          simp [hnotk]
        · by_cases hJk : J.card ≤ k
          · simp [hJk, hJK]
          · simp [hJk, Finset.mem_insert, hJK]
      have hdel := sigPolyOn_insert_sig (wOf ℬ') K₀ hK₀ne hwK₀0 (W.w K₀) U z
      rw [← hw_ins] at hdel
      have hlb : sigPolyOn smallW U z -
            ∑ K ∈ (insert K₀ ℬ').filter (fun K => K ⊆ U), (W.w K * z) * sigPolyOn smallW (U \ K) z ≤
          sigPolyOn (wOf (insert K₀ ℬ')) U z := by
        rw [hdel]
        split_ifs with hK₀U
        · have hfilt : (insert K₀ ℬ').filter (fun K => K ⊆ U) =
              insert K₀ (ℬ'.filter (fun K => K ⊆ U)) := by
            ext K; simp [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | h, hKU⟩; exact Or.inl rfl; exact Or.inr ⟨h, hKU⟩
            · rintro (rfl | ⟨h, hKU⟩); exact ⟨Or.inl rfl, hK₀U⟩; exact ⟨Or.inr h, hKU⟩
          have hnotf : K₀ ∉ ℬ'.filter (fun K => K ⊆ U) := fun h => hK₀not (Finset.mem_filter.mp h).1
          rw [hfilt, Finset.sum_insert hnotf]
          have hP_le : sigPolyOn (wOf ℬ') (U \ K₀) z ≤ sigPolyOn smallW (U \ K₀) z :=
            (hmono (U \ K₀) (Finset.subset_univ _)).2
          have hmul_le : (W.w K₀ * z) * sigPolyOn (wOf ℬ') (U \ K₀) z ≤
              (W.w K₀ * z) * sigPolyOn smallW (U \ K₀) z :=
            mul_le_mul_of_nonneg_left hP_le (mul_nonneg (hW.2.1 K₀) hz0)
          linarith [(hih U).1]
        · have hfilt : (insert K₀ ℬ').filter (fun K => K ⊆ U) = ℬ'.filter (fun K => K ⊆ U) := by
            ext K; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | h, hKU⟩; exact absurd hKU hK₀U; exact ⟨h, hKU⟩
            · rintro ⟨h, hKU⟩; exact ⟨Or.inr h, hKU⟩
          rw [hfilt]; exact (hih U).1
      have hsum_sub : ∑ K ∈ (insert K₀ ℬ').filter (fun K => K ⊆ U),
            (W.w K * z) * sigPolyOn smallW (U \ K) z ≤
          ∑ K ∈ largeB.filter (fun K => K ⊆ U),
            (W.w K * z) * sigPolyOn smallW (U \ K) z :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hsub)
          (fun K _ _ => mul_nonneg (mul_nonneg (hW.2.1 K) hz0) (le_of_lt (hQ (U \ K)).1))
      exact ⟨hlb, lt_of_lt_of_le (by linarith [hsum_lt_small U, hsum_sub]) hlb⟩
  have hw_full : wOf largeB = W.w := by
    ext J; dsimp [wOf, largeB]
    by_cases hJk : J.card ≤ k
    · simp [hJk]
    · simp [hJk]
  have hfull := (hind largeB Finset.Subset.rfl Finset.univ).2
  rw [hw_full] at hfull
  exact hfull

end MainTheorem2A

/-! ### 2. Universal `t ζ_int(t, c)` Bounds & Fixed-`c` Asymptotic Optimality (`MainTheorem2B`) -/

section MainTheorem2B

private lemma exp_div_mono {u v : ℝ} (hu1 : 1 ≤ u) (huv : u ≤ v) :
    Real.exp u / u ≤ Real.exp v / v := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hexp : 1 + (v - u) ≤ Real.exp (v - u) := by linarith [Real.add_one_le_exp (v - u)]
  have h1 : v / u ≤ 1 + (v - u) := by
    rw [div_le_iff₀ hu0]
    nlinarith
  have h2 : v / u ≤ Real.exp v / Real.exp u := by
    rw [← Real.exp_sub]
    exact le_trans h1 hexp
  rw [div_le_div_iff₀ hu0 hv0]
  rw [div_le_div_iff₀ hu0 (Real.exp_pos u)] at h2
  nlinarith

/-- Master integer-core witness bound: if `1 ≤ x ≤ c - 1`, `(1 - x/c)*B ≤ t`, and
`exp(u) / u ≤ exp(B) / t` at `u = B * x / c`, then strict `t * zetaInt t c < B`. -/
private lemma t_mul_zetaInt_lt_of_witness {t c x : ℕ} (ht : 2 ≤ t) (hc : 2 ≤ c)
    (hx1 : 1 ≤ x) (hxc : x ≤ c - 1) {B : ℝ} (hB0 : 0 < B)
    (hy_le1 : (1 - (x : ℝ) / (c : ℝ)) * B ≤ (t : ℝ))
    (hexp_cond : Real.exp (B * ((x : ℝ) / (c : ℝ))) / (B * ((x : ℝ) / (c : ℝ))) ≤
      Real.exp B / (t : ℝ)) :
    (t : ℝ) * zetaInt t c < B := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hcx_pos : (0 : ℝ) < (c : ℝ) - (x : ℝ) := by
    have : (x : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : x < c)
    linarith
  let z : ℝ := B / ((t : ℝ) * (c : ℝ))
  have hz_pos : 0 < z := by dsimp [z]; positivity
  let y : ℝ := ((c : ℝ) - (x : ℝ)) * z
  have hy_pos : 0 < y := mul_pos hcx_pos hz_pos
  have hy_eq : (t : ℝ) * y = (1 - (x : ℝ) / (c : ℝ)) * B := by
    dsimp [y, z]; field_simp [ne_of_gt ht_pos, ne_of_gt hc_pos]
  have hy_le : y ≤ 1 := by
    have : (t : ℝ) * y ≤ (t : ℝ) * 1 := by linarith [hy_eq, hy_le1]
    exact le_of_mul_le_mul_left this ht_pos
  have h1my_nn : 0 ≤ 1 - y := by linarith
  have hlt_exp : 1 - y < Real.exp (-y) := by
    have := Real.add_one_lt_exp (neg_ne_zero.mpr (ne_of_gt hy_pos))
    linarith
  have hpow_lt : (1 - y) ^ t < Real.exp (-((t : ℝ) * y)) := by
    calc (1 - y) ^ t < (Real.exp (-y)) ^ t := pow_lt_pow_left₀ hlt_exp h1my_nn (by omega)
      _ = Real.exp ((t : ℝ) * (-y)) := (Real.exp_nat_mul (-y) t).symm
      _ = Real.exp (-((t : ℝ) * y)) := by ring_nf
  let u : ℝ := B * ((x : ℝ) / (c : ℝ))
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hxz_eq : (x : ℝ) * z = u / (t : ℝ) := by
    dsimp [u, z]; field_simp [ne_of_gt ht_pos, ne_of_gt hc_pos]
  have hexp_le : Real.exp (-((t : ℝ) * y)) ≤ (x : ℝ) * z := by
    have hsplit : -((t : ℝ) * y) = u - B := by dsimp [u]; linarith [hy_eq]
    rw [hsplit, Real.exp_sub, hxz_eq]
    rw [div_le_div_iff₀ hu_pos ht_pos] at hexp_cond
    rw [div_le_div_iff₀ (Real.exp_pos B) ht_pos]
    nlinarith
  have hsun_neg : sunflowerPoly t (c : ℝ) (x : ℝ) z < 0 := by
    unfold sunflowerPoly
    change (1 - y) ^ t - (x : ℝ) * z < 0
    linarith
  rcases sunflowerPoly_root_spec (t := t) (by omega) hc_pos (Nat.cast_nonneg x)
    (by exact_mod_cast (by omega : x ≤ c)) with ⟨hρ_pos, hρ_zero, hlt_pos, _⟩
  have hρ_lt_z : smallestPosRoot (sunflowerPoly t (c : ℝ) (x : ℝ)) < z := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [← heq] at hρ_zero; linarith
    · linarith [hlt_pos z (le_of_lt hz_pos) hlt]
  have hth_gt : z⁻¹ < thetaSun t (c : ℝ) (x : ℝ) := inv_strictAnti₀ hρ_pos hρ_lt_z
  rcases ThetaSun_spec ht hc with ⟨_, hTh_gt, _, hle_all, _⟩
  have hTh_pos : 0 < ThetaSun t c := lt_trans hc_pos hTh_gt
  have hTh_gt_zinv : z⁻¹ < ThetaSun t c := lt_of_lt_of_le hth_gt (hle_all x (by omega))
  unfold zetaInt
  have h1 : (c : ℝ) / ThetaSun t c < (c : ℝ) / z⁻¹ :=
    div_lt_div_of_pos_left hc_pos (inv_pos.mpr hz_pos) hTh_gt_zinv
  rw [div_inv_eq_mul] at h1
  calc (t : ℝ) * ((c : ℝ) / ThetaSun t c) < (t : ℝ) * ((c : ℝ) * z) :=
        mul_lt_mul_of_pos_left h1 ht_pos
    _ = B := by dsimp [z]; field_simp [ne_of_gt ht_pos, ne_of_gt hc_pos]

private lemma one_lt_log_of_ge_three {t : ℕ} (ht : 3 ≤ t) : (1 : ℝ) < Real.log (t : ℝ) := by
  have h3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have he : Real.exp 1 < (t : ℝ) := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) h3
  have h := Real.log_lt_log (Real.exp_pos 1) he
  simpa [Real.log_exp] using h

private lemma log_le_div_exp_one {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx (Real.exp_pos 1))
  rw [Real.log_div (ne_of_gt hx) (ne_of_gt (Real.exp_pos 1)), Real.log_exp] at h
  linarith

/-- Conjunct 1 of `MainTheorem2B_Prop`: sharp `x = 1` bound for `c - 1 ≤ e (1 + ln t)`. -/
theorem t_mul_zetaInt_lt_small_c {t c : ℕ} (ht : 3 ≤ t) (hc : 2 ≤ c)
    (hce : (c : ℝ) - 1 ≤ Real.exp 1 * (1 + Real.log (t : ℝ))) :
    (t : ℝ) * zetaInt t c < ((c : ℝ) / ((c : ℝ) - 1)) * (1 + Real.log (t : ℝ)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hcm1_pos : (0 : ℝ) < (c : ℝ) - 1 := by
    have hc2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    linarith
  have hlog_gt1 : 1 < Real.log (t : ℝ) := one_lt_log_of_ge_three ht
  let B : ℝ := ((c : ℝ) / ((c : ℝ) - 1)) * (1 + Real.log (t : ℝ))
  have hB0 : 0 < B := by dsimp [B]; positivity
  have h1mB : (1 - (1 : ℝ) / (c : ℝ)) * B = 1 + Real.log (t : ℝ) := by
    dsimp [B]; field_simp [ne_of_gt hc_pos, ne_of_gt hcm1_pos]
  have hy_le1 : (1 - ((1 : ℕ) : ℝ) / (c : ℝ)) * B ≤ (t : ℝ) := by
    simp only [Nat.cast_one, h1mB]
    linarith [Real.log_le_sub_one_of_pos ht_pos]
  have hu_eq : B * (((1 : ℕ) : ℝ) / (c : ℝ)) = (1 + Real.log (t : ℝ)) / ((c : ℝ) - 1) := by
    simp only [Nat.cast_one]; dsimp [B]; field_simp [ne_of_gt hc_pos, ne_of_gt hcm1_pos]
  have hBu : B - B * (((1 : ℕ) : ℝ) / (c : ℝ)) = 1 + Real.log (t : ℝ) := by
    have : B - B * (((1 : ℕ) : ℝ) / (c : ℝ)) = (1 - (1 : ℝ) / (c : ℝ)) * B := by
      simp only [Nat.cast_one]; ring
    rw [this, h1mB]
  have hexp_cond : Real.exp (B * (((1 : ℕ) : ℝ) / (c : ℝ))) / (B * (((1 : ℕ) : ℝ) / (c : ℝ))) ≤
      Real.exp B / (t : ℝ) := by
    have hu_pos : 0 < B * (((1 : ℕ) : ℝ) / (c : ℝ)) := by positivity
    rw [div_le_div_iff₀ hu_pos ht_pos]
    have h1 : Real.exp B = Real.exp (B * (((1 : ℕ) : ℝ) / (c : ℝ))) *
        Real.exp (1 + Real.log (t : ℝ)) := by
      rw [← Real.exp_add]; congr 1; linarith [hBu]
    rw [h1, Real.exp_add, Real.exp_log ht_pos, hu_eq]
    have h2 : 1 ≤ ((1 + Real.log (t : ℝ)) / ((c : ℝ) - 1)) * Real.exp 1 := by
      rw [mul_comm, ← mul_div_assoc, one_le_div hcm1_pos]; linarith
    have hexp_pos : 0 < Real.exp (B * (((1 : ℕ) : ℝ) / (c : ℝ))) := Real.exp_pos _
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (le_of_lt hexp_pos) (le_of_lt ht_pos))
    rw [hu_eq] at h3
    linarith
  exact t_mul_zetaInt_lt_of_witness (by omega) hc le_rfl (by omega) hB0 hy_le1 hexp_cond

/-- Conjunct 2 of `MainTheorem2B_Prop`: universal `(3/2)(1 + ln t)` bound for `t ≥ 3, c ≥ 3`. -/
theorem t_mul_zetaInt_le_three_halves_one_add_log {t c : ℕ} (ht : 3 ≤ t) (hc : 3 ≤ c) :
    (t : ℝ) * zetaInt t c ≤ (3 / 2 : ℝ) * (1 + Real.log (t : ℝ)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hlog_gt1 : 1 < Real.log (t : ℝ) := one_lt_log_of_ge_three ht
  by_cases hce : (c : ℝ) - 1 ≤ Real.exp 1 * (1 + Real.log (t : ℝ))
  · have hlt := t_mul_zetaInt_lt_small_c ht (by omega) hce
    have hc3 : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hcm1_pos : (0 : ℝ) < (c : ℝ) - 1 := by linarith
    have hfrac : (c : ℝ) / ((c : ℝ) - 1) ≤ 3 / 2 := by
      rw [div_le_iff₀ hcm1_pos]; linarith
    have h1 : ((c : ℝ) / ((c : ℝ) - 1)) * (1 + Real.log (t : ℝ)) ≤
        (3 / 2 : ℝ) * (1 + Real.log (t : ℝ)) :=
      mul_le_mul_of_nonneg_right hfrac (by linarith)
    exact le_of_lt (lt_of_lt_of_le hlt h1)
  · push Not at hce
    let B : ℝ := (3 / 2 : ℝ) * (1 + Real.log (t : ℝ))
    have hB_gt3 : 3 < B := by dsimp [B]; linarith
    have hB0 : 0 < B := by linarith
    have he1_gt : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he1_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hB_lt_c : B < (c : ℝ) := by
      have h1 : B < Real.exp 1 * (1 + Real.log (t : ℝ)) := by
        dsimp [B]; nlinarith
      linarith
    let x : ℕ := Nat.ceil ((c : ℝ) / B)
    have hx_ge : (c : ℝ) / B ≤ (x : ℝ) := Nat.le_ceil _
    have hx_lt : (x : ℝ) < (c : ℝ) / B + 1 := Nat.ceil_lt_add_one (by positivity)
    have hx1 : 1 ≤ x := by
      have h1 : (1 : ℝ) < (c : ℝ) / B := (one_lt_div hB0).mpr hB_lt_c
      have h2 : (1 : ℝ) < (x : ℝ) := lt_of_lt_of_le h1 hx_ge
      exact_mod_cast le_of_lt h2
    have hxc : x ≤ c - 1 := by
      have h1 : (c : ℝ) / B + 1 < (c : ℝ) := by
        have h3 : (c : ℝ) / B < (c : ℝ) / 3 := div_lt_div_of_pos_left hc_pos (by norm_num) hB_gt3
        have hc3 : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
        linarith
      have h2 : (x : ℝ) < (c : ℝ) := lt_trans hx_lt h1
      have h3 : x < c := by exact_mod_cast h2
      omega
    have hu_lo : 1 ≤ B * ((x : ℝ) / (c : ℝ)) := by
      have h1 : (c : ℝ) ≤ B * (x : ℝ) := (div_le_iff₀ hB0).mp hx_ge |> fun h => by linarith
      rw [← mul_div_assoc, one_le_div hc_pos]; linarith
    have hu_hi : B * ((x : ℝ) / (c : ℝ)) ≤ 2 := by
      have h1 : B * (x : ℝ) < (c : ℝ) + B := by
        have := mul_lt_mul_of_pos_left hx_lt hB0
        have hmul : B * ((c : ℝ) / B + 1) = (c : ℝ) + B := by field_simp [ne_of_gt hB0]
        linarith
      rw [← mul_div_assoc, div_le_iff₀ hc_pos]; linarith
    have hy_le1 : (1 - (x : ℝ) / (c : ℝ)) * B ≤ (t : ℝ) := by
      have hlog_le : Real.log (t : ℝ) ≤ (t : ℝ) / Real.exp 1 := log_le_div_exp_one ht_pos
      have hdiv_le : (t : ℝ) / Real.exp 1 ≤ (t : ℝ) / (27 / 10 : ℝ) :=
        div_le_div_of_nonneg_left (le_of_lt ht_pos) (by norm_num) (le_of_lt he1_gt)
      have ht3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      have hB_sub : (1 - (x : ℝ) / (c : ℝ)) * B ≤ B - 1 := by linarith
      dsimp [B] at hB_sub ⊢
      linarith
    have hexp_cond : Real.exp (B * ((x : ℝ) / (c : ℝ))) / (B * ((x : ℝ) / (c : ℝ))) ≤
        Real.exp B / (t : ℝ) := by
      have h1 : Real.exp (B * ((x : ℝ) / (c : ℝ))) / (B * ((x : ℝ) / (c : ℝ))) ≤ Real.exp 2 := by
        calc Real.exp (B * ((x : ℝ) / (c : ℝ))) / (B * ((x : ℝ) / (c : ℝ)))
            ≤ Real.exp (B * ((x : ℝ) / (c : ℝ))) / 1 :=
              div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) zero_lt_one hu_lo
          _ = Real.exp (B * ((x : ℝ) / (c : ℝ))) := div_one _
          _ ≤ Real.exp 2 := Real.exp_le_exp.mpr hu_hi
      have h2 : Real.exp 2 ≤ Real.exp B / (t : ℝ) := by
        rw [le_div_iff₀ ht_pos]
        have hsq_le : (Real.exp 2 * (t : ℝ)) ^ 2 ≤ (Real.exp B) ^ 2 := by
          have hlhs : (Real.exp 2 * (t : ℝ)) ^ 2 = Real.exp 4 * (t : ℝ) ^ 2 := by
            rw [mul_pow, ← Real.exp_nat_mul]; norm_num
          have hrhs : (Real.exp B) ^ 2 = Real.exp 3 * (t : ℝ) ^ 3 := by
            rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * B = 3 + ((3 : ℕ) : ℝ) * Real.log (t : ℝ) by
              dsimp [B]; ring, Real.exp_add, Real.exp_nat_mul, Real.exp_log ht_pos]
          rw [hlhs, hrhs, show (4 : ℝ) = 3 + 1 by norm_num, Real.exp_add]
          have ht3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
          have he3 : 0 < Real.exp 3 := Real.exp_pos 3
          have ht2 : 0 < (t : ℝ) ^ 2 := sq_pos_of_pos ht_pos
          nlinarith
        exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (le_of_lt (Real.exp_pos B)) hsq_le
      exact le_trans h1 h2
    exact le_of_lt (t_mul_zetaInt_lt_of_witness (by omega) (by omega) hx1 hxc hB0 hy_le1 hexp_cond)

/-- Conjunct 3 of `MainTheorem2B_Prop`: tightened `(3/2) ln t` bound for `t ≥ 55, c ≥ 3`. -/
theorem t_mul_zetaInt_le_three_halves_log {t c : ℕ} (ht : 55 ≤ t) (hc : 3 ≤ c) :
    (t : ℝ) * zetaInt t c ≤ (3 / 2 : ℝ) * Real.log (t : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have he4_lt : Real.exp 4 < (t : ℝ) := by
    have he1 : Real.exp 1 < (27183 / 10000 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    have hpow : (Real.exp 1) ^ 4 < (27183 / 10000 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ he1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
    have h55 : (55 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith [show (27183 / 10000 : ℝ) ^ 4 < 55 by norm_num]
  have hlog_gt4 : (4 : ℝ) < Real.log (t : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos 4) he4_lt
    simpa [Real.log_exp] using this
  let B : ℝ := (3 / 2 : ℝ) * Real.log (t : ℝ)
  have hB_gt6 : 6 < B := by dsimp [B]; linarith
  have hB0 : 0 < B := by linarith
  have hB_le_t : B ≤ (t : ℝ) := by
    have hlog_le : Real.log (t : ℝ) ≤ (t : ℝ) / Real.exp 1 := log_le_div_exp_one ht_pos
    have he1_gt : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hdiv_le : (t : ℝ) / Real.exp 1 ≤ (t : ℝ) / (27 / 10 : ℝ) :=
      div_le_div_of_nonneg_left (le_of_lt ht_pos) (by norm_num) (le_of_lt he1_gt)
    dsimp [B]; linarith
  have hrhs_eq : Real.exp B / (t : ℝ) = Real.sqrt (t : ℝ) := by
    have hsq : (Real.exp B / (t : ℝ)) ^ 2 = (Real.sqrt (t : ℝ)) ^ 2 := by
      rw [div_pow, ← Real.exp_nat_mul, Real.sq_sqrt (le_of_lt ht_pos)]
      have h2B : ((2 : ℕ) : ℝ) * B = ((3 : ℕ) : ℝ) * Real.log (t : ℝ) := by dsimp [B]; ring
      rw [h2B, Real.exp_nat_mul, Real.exp_log ht_pos]
      field_simp [ne_of_gt ht_pos]
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (Real.sqrt_nonneg _)] at h1
  by_cases hcB : (c : ℝ) ≤ B
  · have hu_lo : 1 ≤ B * (((1 : ℕ) : ℝ) / (c : ℝ)) := by
      simp only [Nat.cast_one, ← mul_div_assoc, mul_one, one_le_div hc_pos]; exact hcB
    have hu_hi : B * (((1 : ℕ) : ℝ) / (c : ℝ)) ≤ (1 / 2 : ℝ) * Real.log (t : ℝ) := by
      simp only [Nat.cast_one, ← mul_div_assoc, mul_one, div_le_iff₀ hc_pos]
      have hc3 : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      dsimp [B]; nlinarith
    have hy_le1 : (1 - ((1 : ℕ) : ℝ) / (c : ℝ)) * B ≤ (t : ℝ) := by
      have h1 : (0 : ℝ) ≤ ((1 : ℕ) : ℝ) / (c : ℝ) := by positivity
      nlinarith
    have hexp_cond : Real.exp (B * (((1 : ℕ) : ℝ) / (c : ℝ))) / (B * (((1 : ℕ) : ℝ) / (c : ℝ))) ≤
        Real.exp B / (t : ℝ) := by
      rw [hrhs_eq]
      have hmono := exp_div_mono hu_lo hu_hi
      have hv_eq : Real.exp ((1 / 2 : ℝ) * Real.log (t : ℝ)) = Real.sqrt (t : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht_pos]; congr 1; ring
      rw [hv_eq] at hmono
      have hdiv_le : Real.sqrt (t : ℝ) / ((1 / 2 : ℝ) * Real.log (t : ℝ)) ≤ Real.sqrt (t : ℝ) :=
        div_le_self (Real.sqrt_nonneg _) (by linarith)
      exact le_trans hmono hdiv_le
    exact le_of_lt (t_mul_zetaInt_lt_of_witness (by omega) (by omega) le_rfl (by omega) hB0 hy_le1 hexp_cond)
  · push Not at hcB
    let x : ℕ := Nat.ceil ((c : ℝ) / B)
    have hx_ge : (c : ℝ) / B ≤ (x : ℝ) := Nat.le_ceil _
    have hx_lt : (x : ℝ) < (c : ℝ) / B + 1 := Nat.ceil_lt_add_one (by positivity)
    have hx1 : 1 ≤ x := by
      have h1 : (1 : ℝ) < (c : ℝ) / B := (one_lt_div hB0).mpr hcB
      exact_mod_cast le_of_lt (lt_of_lt_of_le h1 hx_ge)
    have hxc : x ≤ c - 1 := by
      have h1 : (c : ℝ) / B + 1 < (c : ℝ) := by
        have h6 : (c : ℝ) / B < (c : ℝ) / 6 := div_lt_div_of_pos_left hc_pos (by norm_num) hB_gt6
        have hc3 : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
        linarith
      have h2 : x < c := by exact_mod_cast lt_trans hx_lt h1
      omega
    have hu_lo : 1 ≤ B * ((x : ℝ) / (c : ℝ)) := by
      have h1 : (c : ℝ) ≤ B * (x : ℝ) := (div_le_iff₀ hB0).mp hx_ge |> fun h => by linarith
      rw [← mul_div_assoc, one_le_div hc_pos]; linarith
    have hu_hi : B * ((x : ℝ) / (c : ℝ)) ≤ 2 := by
      have h1 : B * (x : ℝ) < (c : ℝ) + B := by
        have := mul_lt_mul_of_pos_left hx_lt hB0
        have hmul : B * ((c : ℝ) / B + 1) = (c : ℝ) + B := by field_simp [ne_of_gt hB0]
        linarith
      rw [← mul_div_assoc, div_le_iff₀ hc_pos]; linarith
    have hy_le1 : (1 - (x : ℝ) / (c : ℝ)) * B ≤ (t : ℝ) := by
      have h1 : 0 ≤ (x : ℝ) / (c : ℝ) := by positivity
      nlinarith
    have hexp_cond : Real.exp (B * ((x : ℝ) / (c : ℝ))) / (B * ((x : ℝ) / (c : ℝ))) ≤
        Real.exp B / (t : ℝ) := by
      rw [hrhs_eq]
      have h1 : Real.exp (B * ((x : ℝ) / (c : ℝ))) / (B * ((x : ℝ) / (c : ℝ))) ≤ Real.exp 2 := by
        calc _ ≤ Real.exp (B * ((x : ℝ) / (c : ℝ))) / 1 :=
              div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) zero_lt_one hu_lo
          _ = Real.exp (B * ((x : ℝ) / (c : ℝ))) := div_one _
          _ ≤ Real.exp 2 := Real.exp_le_exp.mpr hu_hi
      have h2 : Real.exp 2 ≤ Real.sqrt (t : ℝ) := by
        rw [Real.le_sqrt (le_of_lt (Real.exp_pos 2)) (le_of_lt ht_pos), ← Real.exp_nat_mul]
        norm_num; exact le_of_lt he4_lt
      exact le_trans h1 h2
    exact le_of_lt (t_mul_zetaInt_lt_of_witness (by omega) (by omega) hx1 hxc hB0 hy_le1 hexp_cond)

/-- Conjunct 4 of `MainTheorem2B_Prop`: universal `2 ln t` bound for `c = 2, t ≥ 3`. -/
theorem t_mul_zetaInt_c2_le_two_log {t : ℕ} (ht : 3 ≤ t) :
    (t : ℝ) * zetaInt t 2 ≤ 2 * Real.log (t : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hlog_gt1 : 1 < Real.log (t : ℝ) := one_lt_log_of_ge_three ht
  let B : ℝ := 2 * Real.log (t : ℝ)
  have hB0 : 0 < B := by dsimp [B]; linarith
  have hy_le1 : (1 - ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) * B ≤ (t : ℝ) := by
    have : (1 - ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) * B = Real.log (t : ℝ) := by
      dsimp [B]; push_cast; ring
    rw [this]; linarith [Real.log_le_sub_one_of_pos ht_pos]
  have hexp_cond : Real.exp (B * (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ))) /
      (B * (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ))) ≤ Real.exp B / (t : ℝ) := by
    have hu : B * (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = Real.log (t : ℝ) := by
      dsimp [B]; push_cast; ring
    rw [hu, Real.exp_log ht_pos]
    have hBexp : Real.exp B = (t : ℝ) ^ 2 := by
      dsimp [B]; rw [show 2 * Real.log (t : ℝ) = ((2 : ℕ) : ℝ) * Real.log (t : ℝ) by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log ht_pos]
    rw [hBexp, show (t : ℝ) ^ 2 / (t : ℝ) = (t : ℝ) by field_simp [ne_of_gt ht_pos]]
    exact div_le_self (le_of_lt ht_pos) (le_of_lt hlog_gt1)
  exact le_of_lt (t_mul_zetaInt_lt_of_witness (by omega) le_rfl le_rfl (by omega) hB0 hy_le1 hexp_cond)

/-- Per-profile bridge from any upper bound `t * zetaInt t c ≤ B` with `(B + 1) * B ≤ t` to the
explicit non-asymptotic rate `profileGrowthRate P ≤ (1 - B/t)^(-(B-1)) * ThetaSun t c`. -/
private lemma profileGrowthRate_le_rpow_of_B {t c q : ℕ} (ht : 3 ≤ t) (hc : 2 ≤ c) {B : ℝ}
    (hB_ge2 : 2 ≤ B) (hB_bound : (t : ℝ) * zetaInt t c ≤ B) (hquad : (B + 1) * B ≤ (t : ℝ))
    (P : ColoringProfile t c q) (hP : P.Valid) :
    profileGrowthRate P ≤ (1 - B / (t : ℝ)) ^ (-(B - 1)) * ThetaSun t c := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  rcases ThetaSun_spec (by omega : 2 ≤ t) hc with ⟨_, hTh_gt, _, _, _⟩
  have hTh_pos : 0 < ThetaSun t c := lt_trans hc_pos hTh_gt
  let ζ : ℝ := zetaInt t c
  have hζ0 : 0 < ζ := div_pos hc_pos hTh_pos
  have hζ1 : ζ < 1 := (div_lt_one hTh_pos).mpr hTh_gt
  have hζ_le_Bt : ζ ≤ B / (t : ℝ) := by
    rw [le_div_iff₀ ht_pos]; linarith
  have hBt_lt1 : B / (t : ℝ) < 1 := by
    rw [div_lt_one ht_pos]; nlinarith
  let k : ℕ := Nat.floor B
  have hk1 : 1 ≤ k := by
    have : 2 ≤ k := Nat.le_floor hB_ge2
    omega
  have hk_le_B : (k : ℝ) ≤ B := Nat.floor_le (by linarith)
  have hB_lt_k1 : B < (k : ℝ) + 1 := Nat.lt_floor_add_one B
  have hkt : k ≤ t - 1 := by
    have hk_lt_t : (k : ℝ) < (t : ℝ) := by nlinarith
    have : k < t := by exact_mod_cast hk_lt_t
    omega
  have hk1ζ_le1 : ((k + 1 : ℕ) : ℝ) * ζ ≤ 1 := by
    have h1 : ((k + 1 : ℕ) : ℝ) ≤ B + 1 := by push_cast; linarith
    have h2 : ((k + 1 : ℕ) : ℝ) * ζ ≤ (B + 1) * (B / (t : ℝ)) :=
      mul_le_mul h1 hζ_le_Bt (le_of_lt hζ0) (by linarith)
    have h3 : (B + 1) * (B / (t : ℝ)) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one ht_pos]; exact hquad
    exact le_trans h2 h3
  have hMb_le1 : M_b t (k + 1) ζ ≤ 1 := by
    unfold M_b
    have hnot : ¬ (k + 1 ≤ 1) := by omega
    simp only [hnot, hk1ζ_le1, ↓reduceIte]
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
    rw [div_le_one hk1_pos]
    have hBk1 : B < ((k + 1 : ℕ) : ℝ) := by push_cast; exact hB_lt_k1
    linarith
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
  have hmax_eq : max (((1 - ζ) ^ (k - 1))⁻¹) (max (M_b t (k + 1) ζ) 1) = ((1 - ζ) ^ (k - 1))⁻¹ := by
    rw [max_eq_right hMb_le1]
    have h1mζ_pos : 0 < 1 - ζ := by linarith
    have hpow_le1 : (1 - ζ) ^ (k - 1) ≤ 1 := pow_le_one₀ (le_of_lt h1mζ_pos) (by linarith)
    exact max_eq_left ((one_le_inv₀ (pow_pos h1mζ_pos _)).mpr hpow_le1)
  have hcζ : (c : ℝ) / ζ = ThetaSun t c := by
    dsimp [ζ, zetaInt]; field_simp [ne_of_gt hc_pos, ne_of_gt hTh_pos]
  rw [hmax_eq, hcζ] at h2A
  have hfac_le : ((1 - ζ) ^ (k - 1))⁻¹ ≤ (1 - B / (t : ℝ)) ^ (-(B - 1)) := by
    have h1mBt_pos : 0 < 1 - B / (t : ℝ) := by linarith
    have h1mBt_le1 : 1 - B / (t : ℝ) ≤ 1 := by
      have : 0 ≤ B / (t : ℝ) := by positivity
      linarith
    have hbase_le : 1 - B / (t : ℝ) ≤ 1 - ζ := by linarith
    have hpow_le : (1 - B / (t : ℝ)) ^ (k - 1) ≤ (1 - ζ) ^ (k - 1) :=
      pow_le_pow_left₀ (le_of_lt h1mBt_pos) hbase_le _
    have hinv_le : ((1 - ζ) ^ (k - 1))⁻¹ ≤ ((1 - B / (t : ℝ)) ^ (k - 1))⁻¹ :=
      inv_anti₀ (pow_pos h1mBt_pos _) hpow_le
    have hrpow_eq : ((1 - B / (t : ℝ)) ^ (k - 1))⁻¹ =
        (1 - B / (t : ℝ)) ^ (-((k - 1 : ℕ) : ℝ)) := by
      rw [Real.rpow_neg (le_of_lt h1mBt_pos), Real.rpow_natCast]
    have hexp_le : -(B - 1) ≤ -((k - 1 : ℕ) : ℝ) := by
      have hk1' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk1]; simp
      rw [hk1']; linarith
    exact le_trans hinv_le (hrpow_eq ▸ Real.rpow_le_rpow_of_exponent_ge h1mBt_pos h1mBt_le1 hexp_le)
  exact le_trans h2A (mul_le_mul_of_nonneg_right hfac_le (le_of_lt hTh_pos))

/-- Bridge from any upper bound `t * zetaInt t c ≤ B` with `(B + 1) * B ≤ t` to the explicit
non-asymptotic rate `ThetaMax t c ≤ (1 - B/t)^(-(B-1)) * ThetaSun t c`. -/
private lemma ThetaMax_le_rpow_of_B {t c : ℕ} (ht : 3 ≤ t) (hc : 2 ≤ c) {B : ℝ}
    (hB_ge2 : 2 ≤ B) (hB_bound : (t : ℝ) * zetaInt t c ≤ B) (hquad : (B + 1) * B ≤ (t : ℝ)) :
    ThetaMax t c ≤ (1 - B / (t : ℝ)) ^ (-(B - 1)) * ThetaSun t c :=
  ThetaMax_le_of_forall_le (by omega) hc
    (fun _ P hP => profileGrowthRate_le_rpow_of_B ht hc hB_ge2 hB_bound hquad P hP)

private lemma quad_B_c3_le {t : ℕ} (ht : 81 ≤ t) :
    let B : ℝ := (3 / 2 : ℝ) * (1 + Real.log (t : ℝ))
    (B + 1) * B ≤ (t : ℝ) := by
  intro B
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  set s : ℝ := Real.sqrt (t : ℝ)
  have hs_ge9 : (9 : ℝ) ≤ s := by
    rw [Real.le_sqrt (by norm_num) (le_of_lt ht_pos)]
    have h81 : (81 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hs_sq : s ^ 2 = (t : ℝ) := Real.sq_sqrt (le_of_lt ht_pos)
  have he2_gt : (738 / 100 : ℝ) < Real.exp 2 := by
    have he1 : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have hpow : (2718 / 1000 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    linarith [show (738 / 100 : ℝ) < (2718 / 1000 : ℝ) ^ 2 by norm_num]
  have hlog_le : Real.log (t : ℝ) ≤ 2 + 2 * s / (738 / 100 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < s) (Real.exp_pos 2))
    rw [Real.log_div (by linarith) (ne_of_gt (Real.exp_pos 2)), Real.log_exp] at h1
    have hlogt : Real.log (t : ℝ) = 2 * Real.log s := by
      rw [← hs_sq, Real.log_pow]; norm_num
    have hdiv : s / Real.exp 2 ≤ s / (738 / 100 : ℝ) :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) (le_of_lt he2_gt)
    linarith
  have hB_nn : 0 ≤ B := by
    have := one_lt_log_of_ge_three (by omega : 3 ≤ t)
    dsimp [B]; linarith
  have hB_le : B ≤ 9 / 2 + 3 * s / (738 / 100 : ℝ) := by dsimp [B]; linarith
  have hprod : (B + 1) * B ≤ (11 / 2 + 3 * s / (738 / 100 : ℝ)) * (9 / 2 + 3 * s / (738 / 100 : ℝ)) :=
    mul_le_mul (by linarith) hB_le hB_nn (by linarith)
  rw [← hs_sq]; nlinarith

private lemma quad_B_c2_le {t : ℕ} (ht : 169 ≤ t) :
    let B : ℝ := 2 * (1 + Real.log (t : ℝ))
    (B + 1) * B ≤ (t : ℝ) := by
  intro B
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  set s : ℝ := Real.sqrt (t : ℝ)
  have hs_ge13 : (13 : ℝ) ≤ s := by
    rw [Real.le_sqrt (by norm_num) (le_of_lt ht_pos)]
    have h169 : (169 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hs_sq : s ^ 2 = (t : ℝ) := Real.sq_sqrt (le_of_lt ht_pos)
  have he52_gt : (121 / 10 : ℝ) < Real.exp (5 / 2) := by
    have he1 : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hsq : (121 / 10 : ℝ) ^ 2 < (Real.exp (5 / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (5 / 2 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num,
        Real.exp_nat_mul]
      have hpow : (2718 / 1000 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
        pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      linarith [show (121 / 10 : ℝ) ^ 2 < (2718 / 1000 : ℝ) ^ 5 by norm_num]
    nlinarith [Real.exp_pos (5 / 2 : ℝ)]
  have hlog_le : Real.log (t : ℝ) ≤ 3 + 2 * s / (121 / 10 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < s) (Real.exp_pos (5 / 2)))
    rw [Real.log_div (by linarith) (ne_of_gt (Real.exp_pos (5 / 2))), Real.log_exp] at h1
    have hlogt : Real.log (t : ℝ) = 2 * Real.log s := by
      rw [← hs_sq, Real.log_pow]; norm_num
    have hdiv : s / Real.exp (5 / 2) ≤ s / (121 / 10 : ℝ) :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) (le_of_lt he52_gt)
    linarith
  have hB_nn : 0 ≤ B := by
    have := one_lt_log_of_ge_three (by omega : 3 ≤ t)
    dsimp [B]; linarith
  have hB_le : B ≤ 8 + 4 * s / (121 / 10 : ℝ) := by dsimp [B]; linarith
  have hprod : (B + 1) * B ≤ (9 + 4 * s / (121 / 10 : ℝ)) * (8 + 4 * s / (121 / 10 : ℝ)) :=
    mul_le_mul (by linarith) hB_le hB_nn (by linarith)
  rw [← hs_sq]; nlinarith

/-- **Main Theorem 2B (Resolution of `Section VIII` Open Problem #2 — Fixed-`c` Asymptotic
Optimality of Integer-Core Uniform Sunflowers).** -/
theorem mainTheorem2B : MainTheorem2B_Prop := by
  have hC1 : ∀ t c : ℕ, 3 ≤ t → 2 ≤ c →
      (c : ℝ) - 1 ≤ Real.exp 1 * (1 + Real.log (t : ℝ)) →
      (t : ℝ) * zetaInt t c < ((c : ℝ) / ((c : ℝ) - 1)) * (1 + Real.log (t : ℝ)) :=
    fun _ _ ht hc hce => t_mul_zetaInt_lt_small_c ht hc hce
  have hC2 : ∀ t c : ℕ, 3 ≤ t → 3 ≤ c →
      (t : ℝ) * zetaInt t c ≤ (3 / 2 : ℝ) * (1 + Real.log (t : ℝ)) :=
    fun _ _ ht hc => t_mul_zetaInt_le_three_halves_one_add_log ht hc
  have hC3 : ∀ t c : ℕ, 55 ≤ t → 3 ≤ c →
      (t : ℝ) * zetaInt t c ≤ (3 / 2 : ℝ) * Real.log (t : ℝ) :=
    fun _ _ ht hc => t_mul_zetaInt_le_three_halves_log ht hc
  have hC4 : ∀ t : ℕ, 3 ≤ t → (t : ℝ) * zetaInt t 2 ≤ 2 * Real.log (t : ℝ) :=
    fun _ ht => t_mul_zetaInt_c2_le_two_log ht
  have hC5 : ∀ t c : ℕ, 3 ≤ t → 2 ≤ c →
      (c : ℝ) - 1 ≤ Real.exp 1 * (1 + Real.log (t : ℝ)) →
      let B : ℝ := ((c : ℝ) / ((c : ℝ) - 1)) * (1 + Real.log (t : ℝ))
      (B + 1) * B ≤ (t : ℝ) →
      ThetaMax t c ≤ (1 - B / (t : ℝ)) ^ (-(B - 1)) * ThetaSun t c := by
    intro t c ht hc hce B hquad
    have hlog1 : 1 < Real.log (t : ℝ) := one_lt_log_of_ge_three ht
    have hc2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hcm1_pos : (0 : ℝ) < (c : ℝ) - 1 := by linarith
    have hfrac_ge1 : 1 ≤ (c : ℝ) / ((c : ℝ) - 1) := (one_le_div hcm1_pos).mpr (by linarith)
    have hB_ge2 : 2 ≤ B := by dsimp [B]; nlinarith
    exact ThetaMax_le_rpow_of_B ht hc hB_ge2 (le_of_lt (hC1 t c ht hc hce)) hquad
  have hC6 : ∀ t c : ℕ, 81 ≤ t → 3 ≤ c →
      let B : ℝ := (3 / 2 : ℝ) * (1 + Real.log (t : ℝ))
      ThetaMax t c ≤ (1 - B / (t : ℝ)) ^ (-(B - 1)) * ThetaSun t c := by
    intro t c ht hc B
    have hlog1 : 1 < Real.log (t : ℝ) := one_lt_log_of_ge_three (by omega)
    exact ThetaMax_le_rpow_of_B (by omega) (by omega) (by dsimp [B]; linarith)
      (hC2 t c (by omega) hc) (quad_B_c3_le ht)
  have hC7 : ∀ t : ℕ, 169 ≤ t →
      let B : ℝ := 2 * (1 + Real.log (t : ℝ))
      ThetaMax t 2 ≤ (1 - B / (t : ℝ)) ^ (-(B - 1)) * ThetaSun t 2 := by
    intro t ht B
    have hlog1 : 1 < Real.log (t : ℝ) := one_lt_log_of_ge_three (by omega)
    have hB_bound : (t : ℝ) * zetaInt t 2 ≤ B := by
      dsimp [B]; linarith [hC4 t (by omega)]
    exact ThetaMax_le_rpow_of_B (by omega) le_rfl (by dsimp [B]; linarith)
      hB_bound (quad_B_c2_le ht)
  refine ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7, ?_⟩
  intro c hc
  let B : ℕ → ℝ := fun t => 2 * (1 + Real.log (t : ℝ))
  let U : ℕ → ℝ := fun t => (1 - B t / (t : ℝ)) ^ (-(B t - 1))
  have hU_tendsto : Filter.Tendsto U Filter.atTop (nhds 1) := by
    let g : ℕ → ℝ := fun t => -(B t - 1) * Real.log (1 - B t / (t : ℝ))
    have hg_zero : Filter.Tendsto g Filter.atTop (nhds 0) := by
      let h : ℕ → ℝ := fun t => 200 / Real.sqrt (t : ℝ)
      have hh_zero : Filter.Tendsto h Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      refine squeeze_zero' ?_ ?_ hh_zero
      · filter_upwards [Filter.eventually_ge_atTop 169] with t ht
        have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
        have hlog1 : 1 < Real.log (t : ℝ) := one_lt_log_of_ge_three (by omega)
        have hB_ge4 : 4 ≤ B t := by dsimp [B]; linarith
        have hquad := quad_B_c2_le ht
        have hBt_pos : 0 < B t / (t : ℝ) := by positivity
        have hBt_lt1 : B t / (t : ℝ) < 1 := by rw [div_lt_one ht_pos]; nlinarith
        have hlog_le0 : Real.log (1 - B t / (t : ℝ)) ≤ 0 :=
          Real.log_nonpos (by linarith) (by linarith)
        dsimp [g]; nlinarith
      · filter_upwards [Filter.eventually_ge_atTop 169] with t ht
        have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
        have hlog1 : 1 < Real.log (t : ℝ) := one_lt_log_of_ge_three (by omega)
        have hB_ge4 : 4 ≤ B t := by dsimp [B]; linarith
        have hquad := quad_B_c2_le ht
        have hBt_nn : 0 ≤ B t / (t : ℝ) := by positivity
        have hBt_le_half : B t / (t : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ ht_pos]; nlinarith
        have h1m_pos : 0 < 1 - B t / (t : ℝ) := by linarith
        have hneg_log : -Real.log (1 - B t / (t : ℝ)) ≤ 2 * (B t / (t : ℝ)) := by
          have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1m_pos)
          rw [Real.log_inv] at h1
          have h2 : (1 - B t / (t : ℝ))⁻¹ - 1 ≤ 2 * (B t / (t : ℝ)) := by
            have hinv_le : (1 - B t / (t : ℝ))⁻¹ ≤ 2 := by
              rw [inv_le_comm₀ h1m_pos (by norm_num)]; linarith
            have heq : (1 - B t / (t : ℝ))⁻¹ - 1 = (B t / (t : ℝ)) * (1 - B t / (t : ℝ))⁻¹ := by
              calc (1 - B t / (t : ℝ))⁻¹ - 1
                  = (1 - B t / (t : ℝ))⁻¹ - (1 - B t / (t : ℝ)) * (1 - B t / (t : ℝ))⁻¹ := by
                    rw [mul_inv_cancel₀ (ne_of_gt h1m_pos)]
                _ = (B t / (t : ℝ)) * (1 - B t / (t : ℝ))⁻¹ := by ring
            have hmul := mul_le_mul_of_nonneg_left hinv_le hBt_nn
            linarith
          linarith
        set q : ℝ := Real.sqrt (Real.sqrt (t : ℝ))
        have hq_ge1 : 1 ≤ q := by
          have hs1 : 1 ≤ Real.sqrt (t : ℝ) := by
            rw [Real.le_sqrt (by norm_num) (le_of_lt ht_pos)]
            have h169 : (169 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
            linarith
          rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)]
          linarith
        have hq_sq : q ^ 2 = Real.sqrt (t : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
        have hlog_q : Real.log (t : ℝ) ≤ 4 * q := by
          have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < q)
          have hlogt : Real.log (t : ℝ) = 4 * Real.log q := by
            have hsq4 : q ^ 4 = (t : ℝ) := by
              calc q ^ 4 = (q ^ 2) ^ 2 := by ring
                _ = (Real.sqrt (t : ℝ)) ^ 2 := by rw [hq_sq]
                _ = (t : ℝ) := Real.sq_sqrt (le_of_lt ht_pos)
            rw [← hsq4, Real.log_pow]; norm_num
          linarith
        have hB_le_q : B t ≤ 10 * q := by dsimp [B]; linarith
        have hg_le : g t ≤ 2 * (B t) ^ 2 / (t : ℝ) := by
          dsimp [g]
          have h1 : -(B t - 1) * Real.log (1 - B t / (t : ℝ)) =
              (B t - 1) * (-Real.log (1 - B t / (t : ℝ))) := by ring
          rw [h1]
          have h2 : (B t - 1) * (-Real.log (1 - B t / (t : ℝ))) ≤ (B t) * (2 * (B t / (t : ℝ))) :=
            mul_le_mul (by linarith) hneg_log
              (neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))) (by linarith)
          linarith [show (B t) * (2 * (B t / (t : ℝ))) = 2 * (B t) ^ 2 / (t : ℝ) by ring]
        have h200 : 2 * (B t) ^ 2 / (t : ℝ) ≤ h t := by
          dsimp [h]
          have hBsq : (B t) ^ 2 ≤ 100 * Real.sqrt (t : ℝ) := by
            calc (B t) ^ 2 ≤ (10 * q) ^ 2 := pow_le_pow_left₀ (by linarith) hB_le_q 2
              _ = 100 * q ^ 2 := by ring
              _ = 100 * Real.sqrt (t : ℝ) := by rw [hq_sq]
          rw [div_le_div_iff₀ ht_pos (Real.sqrt_pos.mpr ht_pos)]
          have hsq : Real.sqrt (t : ℝ) * Real.sqrt (t : ℝ) = (t : ℝ) := Real.mul_self_sqrt (le_of_lt ht_pos)
          nlinarith [Real.sqrt_pos.mpr ht_pos]
        exact le_trans hg_le h200
    have hexp_tendsto : Filter.Tendsto (fun t => Real.exp (g t)) Filter.atTop (nhds 1) := by
      simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hg_zero
    refine hexp_tendsto.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 169] with t ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have hlog1 : 1 < Real.log (t : ℝ) := one_lt_log_of_ge_three (by omega)
    have hquad := quad_B_c2_le ht
    have h1m_pos : 0 < 1 - B t / (t : ℝ) := by
      have : B t / (t : ℝ) < 1 := by rw [div_lt_one ht_pos]; dsimp [B] at *; nlinarith
      linarith
    dsimp [U, g]
    rw [Real.rpow_def_of_pos h1m_pos, mul_comm]
  have hB_all : ∀ t : ℕ, 169 ≤ t → (t : ℝ) * zetaInt t c ≤ B t := by
    intro t ht
    by_cases hc2 : c = 2
    · subst hc2; dsimp [B]; linarith [hC4 t (by omega)]
    · have := hC2 t c (by omega) (by omega)
      have := one_lt_log_of_ge_three (by omega : 3 ≤ t)
      dsimp [B]; linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU_tendsto ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 169] with t ht
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
    have hTh_pos : 0 < ThetaSun t c := lt_trans hc_pos (ThetaSun_spec (by omega : 2 ≤ t) hc).2.1
    have hlog1 : 1 < Real.log (t : ℝ) := one_lt_log_of_ge_three (by omega)
    have hbdd : BddAbove {r : ℝ | ∃ (q : ℕ) (P : ColoringProfile t c q), P.Valid ∧ r = profileGrowthRate P} :=
      ⟨U t * ThetaSun t c, by
        rintro r ⟨q, P, hP, rfl⟩
        exact profileGrowthRate_le_rpow_of_B (by omega) hc (by dsimp [B]; linarith)
          (hB_all t ht) (quad_B_c2_le ht) P hP⟩
    rw [one_le_div hTh_pos]
    exact ThetaSun_le_ThetaMax (by omega) hc hbdd
  · filter_upwards [Filter.eventually_ge_atTop 169] with t ht
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
    have hTh_pos : 0 < ThetaSun t c := lt_trans hc_pos (ThetaSun_spec (by omega : 2 ≤ t) hc).2.1
    have hlog1 : 1 < Real.log (t : ℝ) := one_lt_log_of_ge_three (by omega)
    rw [div_le_iff₀ hTh_pos]
    exact ThetaMax_le_rpow_of_B (by omega) hc (by dsimp [B]; linarith)
      (hB_all t ht) (quad_B_c2_le ht)

end MainTheorem2B

end

end ColoringChannels
