module

public import ColoringChannels.Foundation

/-!
# Coloring Channels — Module 2: `t = 4` Regime 1, Monotonicity, and `(4, 2)` (`ColoringChannels/T4Regime1.lean`)

Establishes the complete analytic half of **Main Theorem 1** (`Conjecture VII.14`
for `t = 4`, all `c ≥ 2`) together with shared `t = 4` infrastructure for Modules 3–4:
1. Exact `t = 4` signature-polynomial expansion `sigPoly_t4_expand` and matching
   form `Z_4(z)` (`sigPoly_t4_eq_prod_Z4`).
2. Uniform rational threshold `zetaInt 4 c < 267 / 500` for all `c ≥ 3`
   (`zetaInt_t4_lt_267_500`, using `x₀ = (c + 3) / 4` and elementary quartic convexity).
3. Exact 3-matching edge-price bound `y_{ij}(z) ≤ 125 / 233 < 1` on `(0, 267 / (500 c)]`
   and monotonicity of `Z_4(z)` (`t4_pos_of_Z4_pos`, reused by Module 4 Regime 2).
4. Complete Regime 1 (`∀ j : Fin 4, 2 * (c - p_j) ≤ c`) strict proof for all `c ≥ 3`
   (`t4_regime1_strict`).
5. Self-contained `(t = 4, c = 2)` kernel verification over all 139 valid
   `WeightProfile 4 2` tuples (`= 136` non-sunflowers `+ 3` sunflowers) at `z = 7 / 25`
   (`t4_c2_complete`, zero `native_decide`, zero custom axioms; standard axioms only,
   no reliance on Gubarev [24]).
-/

namespace ColoringChannels

@[expose] public section

open Finset

/-! ### 1. Exact `t = 4` Signature Polynomial Expansion & `Z_4` Formula -/

/-- Canonical `t = 4` pair subsets. -/
def s01 : Finset (Fin 4) := {0, 1}
def s02 : Finset (Fin 4) := {0, 2}
def s03 : Finset (Fin 4) := {0, 3}
def s12 : Finset (Fin 4) := {1, 2}
def s13 : Finset (Fin 4) := {1, 3}
def s23 : Finset (Fin 4) := {2, 3}

/-- Canonical `t = 4` triple subsets (`tri_k` omits vertex `k`, avoiding collision with `r_tot_k`). -/
def tri0 : Finset (Fin 4) := {1, 2, 3}
def tri1 : Finset (Fin 4) := {0, 2, 3}
def tri2 : Finset (Fin 4) := {0, 1, 3}
def tri3 : Finset (Fin 4) := {0, 1, 2}

/-- Exact `t = 4` 3-matching partition expression `Z_4(y)`. -/
def Z4Expr (y : Finset (Fin 4) → ℝ) : ℝ :=
  (1 - y s01) * (1 - y s23) + (1 - y s02) * (1 - y s13) + (1 - y s03) * (1 - y s12) - 2 -
    (y tri0 + y tri1 + y tri2 + y tri3 + y Finset.univ)

/-- Explicit `t = 4` polynomial expression `P_4(w, z)` in terms of `q_j = 1 - w {j} z`. -/
def P4Expr (w : Finset (Fin 4) → ℝ) (z : ℝ) : ℝ :=
  let q0 := 1 - w {0} * z
  let q1 := 1 - w {1} * z
  let q2 := 1 - w {2} * z
  let q3 := 1 - w {3} * z
  q0 * q1 * q2 * q3 -
    (w s01 * q2 * q3 + w s02 * q1 * q3 + w s03 * q1 * q2 +
     w s12 * q0 * q3 + w s13 * q0 * q2 + w s23 * q0 * q1) * z +
    (w s01 * w s23 + w s02 * w s13 + w s03 * w s12) * z ^ 2 -
    (w tri0 * q0 + w tri1 * q1 + w tri2 * q2 + w tri3 * q3) * z -
    w Finset.univ * z

private theorem shared4_eq :
    ((Finset.univ : Finset (Finset (Fin 4))).filter (fun J => 2 ≤ J.card)) =
      {s01, s02, s03, s12, s13, s23, tri0, tri1, tri2, tri3, Finset.univ} := by
  decide

private theorem disjoint_shared4_eq :
    (@Finset.filter _ IsPairwiseDisjoint (Classical.decPred _)
        (((Finset.univ : Finset (Finset (Fin 4))).filter (fun J => 2 ≤ J.card)).powerset)) =
      {∅, {s01}, {s02}, {s03}, {s12}, {s13}, {s23}, {tri0}, {tri1}, {tri2}, {tri3},
        {Finset.univ}, {s01, s23}, {s02, s13}, {s03, s12}} := by
  ext ℱ
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hsub, hdisj⟩
    have hcard_le : ℱ.card ≤ 2 := by
      have hsum : ∑ J ∈ ℱ, J.card ≤ 4 := by
        calc
          ∑ J ∈ ℱ, J.card = (ℱ.biUnion id).card := by
            symm
            exact Finset.card_biUnion (fun J₁ h1 J₂ h2 hne => hdisj J₁ h1 J₂ h2 hne)
          _ ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = 4 := by simp
      have hge : 2 * ℱ.card ≤ ∑ J ∈ ℱ, J.card := by
        calc
          2 * ℱ.card = ∑ _J ∈ ℱ, 2 := by simp [mul_comm]
          _ ≤ ∑ J ∈ ℱ, J.card := Finset.sum_le_sum (fun J hJ => (Finset.mem_filter.mp (hsub hJ)).2)
      omega
    rcases (by omega : ℱ.card = 0 ∨ ℱ.card = 1 ∨ ℱ.card = 2) with h0 | h1 | h2
    · left; exact Finset.card_eq_zero.mp h0
    · rcases Finset.card_eq_one.mp h1 with ⟨J, rfl⟩
      have hJmem : J ∈ ({s01, s02, s03, s12, s13, s23, tri0, tri1, tri2, tri3, Finset.univ} :
          Finset (Finset (Fin 4))) := by
        rw [← shared4_eq]; exact hsub (Finset.mem_singleton_self J)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hJmem
      rcases hJmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp
    · rcases Finset.card_eq_two.mp h2 with ⟨J₁, J₂, hne, rfl⟩
      have hJ1 : J₁ ∈ ({s01, s02, s03, s12, s13, s23, tri0, tri1, tri2, tri3, Finset.univ} :
          Finset (Finset (Fin 4))) := by
        rw [← shared4_eq]; exact hsub (Finset.mem_insert_self J₁ {J₂})
      have hJ2 : J₂ ∈ ({s01, s02, s03, s12, s13, s23, tri0, tri1, tri2, tri3, Finset.univ} :
          Finset (Finset (Fin 4))) := by
        rw [← shared4_eq]; exact hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self J₂))
      have hd : Disjoint J₁ J₂ :=
        hdisj J₁ (Finset.mem_insert_self _ _) J₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hne
      have hpair_aux : ∀ A B : Finset (Fin 4),
          A ∈ ({s01, s02, s03, s12, s13, s23, tri0, tri1, tri2, tri3, Finset.univ} :
            Finset (Finset (Fin 4))) →
          B ∈ ({s01, s02, s03, s12, s13, s23, tri0, tri1, tri2, tri3, Finset.univ} :
            Finset (Finset (Fin 4))) →
          Disjoint A B →
          ({A, B} : Finset (Finset (Fin 4))) = {s01, s23} ∨
          ({A, B} : Finset (Finset (Fin 4))) = {s02, s13} ∨
          ({A, B} : Finset (Finset (Fin 4))) = {s03, s12} := by
        decide
      rcases hpair_aux J₁ J₂ hJ1 hJ2 hd with h | h | h <;> simp [h]
  · intro hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨?_, ?_⟩ <;> (try unfold IsPairwiseDisjoint) <;> decide

theorem disjointPartition_t4 (y : Finset (Fin 4) → ℝ) :
    disjointPartition ((Finset.univ : Finset (Finset (Fin 4))).filter (fun J => 2 ≤ J.card)) y =
      Z4Expr y := by
  unfold disjointPartition Z4Expr
  rw [disjoint_shared4_eq]
  have h1 : (∅ : Finset (Finset (Fin 4))) ∉ ({ {s01}, {s02}, {s03}, {s12}, {s13}, {s23},
      {tri0}, {tri1}, {tri2}, {tri3}, {Finset.univ}, {s01, s23}, {s02, s13}, {s03, s12} } :
      Finset (Finset (Finset (Fin 4)))) := by decide
  have h2 : ({s01} : Finset (Finset (Fin 4))) ∉ ({ {s02}, {s03}, {s12}, {s13}, {s23},
      {tri0}, {tri1}, {tri2}, {tri3}, {Finset.univ}, {s01, s23}, {s02, s13}, {s03, s12} } :
      Finset (Finset (Finset (Fin 4)))) := by decide
  have h3 : ({s02} : Finset (Finset (Fin 4))) ∉ ({ {s03}, {s12}, {s13}, {s23},
      {tri0}, {tri1}, {tri2}, {tri3}, {Finset.univ}, {s01, s23}, {s02, s13}, {s03, s12} } :
      Finset (Finset (Finset (Fin 4)))) := by decide
  have h4 : ({s03} : Finset (Finset (Fin 4))) ∉ ({ {s12}, {s13}, {s23},
      {tri0}, {tri1}, {tri2}, {tri3}, {Finset.univ}, {s01, s23}, {s02, s13}, {s03, s12} } :
      Finset (Finset (Finset (Fin 4)))) := by decide
  have h5 : ({s12} : Finset (Finset (Fin 4))) ∉ ({ {s13}, {s23},
      {tri0}, {tri1}, {tri2}, {tri3}, {Finset.univ}, {s01, s23}, {s02, s13}, {s03, s12} } :
      Finset (Finset (Finset (Fin 4)))) := by decide
  have h6 : ({s13} : Finset (Finset (Fin 4))) ∉ ({ {s23},
      {tri0}, {tri1}, {tri2}, {tri3}, {Finset.univ}, {s01, s23}, {s02, s13}, {s03, s12} } :
      Finset (Finset (Finset (Fin 4)))) := by decide
  have h7 : ({s23} : Finset (Finset (Fin 4))) ∉ ({
      {tri0}, {tri1}, {tri2}, {tri3}, {Finset.univ}, {s01, s23}, {s02, s13}, {s03, s12} } :
      Finset (Finset (Finset (Fin 4)))) := by decide
  have h8 : ({tri0} : Finset (Finset (Fin 4))) ∉ ({
      {tri1}, {tri2}, {tri3}, {Finset.univ}, {s01, s23}, {s02, s13}, {s03, s12} } :
      Finset (Finset (Finset (Fin 4)))) := by decide
  have h9 : ({tri1} : Finset (Finset (Fin 4))) ∉ ({
      {tri2}, {tri3}, {Finset.univ}, {s01, s23}, {s02, s13}, {s03, s12} } :
      Finset (Finset (Finset (Fin 4)))) := by decide
  have h10 : ({tri2} : Finset (Finset (Fin 4))) ∉ ({
      {tri3}, {Finset.univ}, {s01, s23}, {s02, s13}, {s03, s12} } :
      Finset (Finset (Finset (Fin 4)))) := by decide
  have h11 : ({tri3} : Finset (Finset (Fin 4))) ∉ ({
      {Finset.univ}, {s01, s23}, {s02, s13}, {s03, s12} } :
      Finset (Finset (Finset (Fin 4)))) := by decide
  have h12 : ({Finset.univ} : Finset (Finset (Fin 4))) ∉ ({
      {s01, s23}, {s02, s13}, {s03, s12} } :
      Finset (Finset (Finset (Fin 4)))) := by decide
  have h13 : ({s01, s23} : Finset (Finset (Fin 4))) ∉ ({ {s02, s13}, {s03, s12} } :
      Finset (Finset (Finset (Fin 4)))) := by decide
  have h14 : ({s02, s13} : Finset (Finset (Fin 4))) ∉ ({ {s03, s12} } :
      Finset (Finset (Finset (Fin 4)))) := by decide
  have hp1 : s01 ≠ s23 := by decide
  have hp2 : s02 ≠ s13 := by decide
  have hp3 : s03 ≠ s12 := by decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_insert h6,
    Finset.sum_insert h7, Finset.sum_insert h8, Finset.sum_insert h9,
    Finset.sum_insert h10, Finset.sum_insert h11, Finset.sum_insert h12,
    Finset.sum_insert h13, Finset.sum_insert h14, Finset.sum_singleton]
  simp only [Finset.prod_empty, Finset.prod_singleton, Finset.prod_pair hp1,
    Finset.prod_pair hp2, Finset.prod_pair hp3]
  ring

theorem sigPoly_t4_eq_prod_Z4 (w : Finset (Fin 4) → ℝ) (z : ℝ)
    (hq : ∀ j : Fin 4, 1 - w {j} * z ≠ 0) :
    sigPoly w z =
      (1 - w {0} * z) * (1 - w {1} * z) * (1 - w {2} * z) * (1 - w {3} * z) *
        Z4Expr (fun J => w J * z / ∏ j ∈ J, (1 - w {j} * z)) := by
  have h := sigPoly_eq_prod_mul_disjointPartition w z hq
  dsimp only at h
  rw [h, disjointPartition_t4, Fin.prod_univ_four]

theorem sigPoly_t4_expand (w : Finset (Fin 4) → ℝ) (z : ℝ)
    (hq : ∀ j : Fin 4, 1 - w {j} * z ≠ 0) :
    sigPoly w z = P4Expr w z := by
  rw [sigPoly_t4_eq_prod_Z4 w z hq]
  unfold Z4Expr P4Expr
  have hq0 : 1 - w {0} * z ≠ 0 := hq 0
  have hq1 : 1 - w {1} * z ≠ 0 := hq 1
  have hq2 : 1 - w {2} * z ≠ 0 := hq 2
  have hq3 : 1 - w {3} * z ≠ 0 := hq 3
  have hs01 : ∏ j ∈ s01, (1 - w {j} * z) = (1 - w {0} * z) * (1 - w {1} * z) := by
    simp [s01, Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1)]
  have hs02 : ∏ j ∈ s02, (1 - w {j} * z) = (1 - w {0} * z) * (1 - w {2} * z) := by
    simp [s02, Finset.prod_pair (by decide : (0 : Fin 4) ≠ 2)]
  have hs03 : ∏ j ∈ s03, (1 - w {j} * z) = (1 - w {0} * z) * (1 - w {3} * z) := by
    simp [s03, Finset.prod_pair (by decide : (0 : Fin 4) ≠ 3)]
  have hs12 : ∏ j ∈ s12, (1 - w {j} * z) = (1 - w {1} * z) * (1 - w {2} * z) := by
    simp [s12, Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2)]
  have hs13 : ∏ j ∈ s13, (1 - w {j} * z) = (1 - w {1} * z) * (1 - w {3} * z) := by
    simp [s13, Finset.prod_pair (by decide : (1 : Fin 4) ≠ 3)]
  have hs23 : ∏ j ∈ s23, (1 - w {j} * z) = (1 - w {2} * z) * (1 - w {3} * z) := by
    simp [s23, Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3)]
  have ht0 : ∏ j ∈ tri0, (1 - w {j} * z) = (1 - w {1} * z) * (1 - w {2} * z) * (1 - w {3} * z) := by
    rw [tri0, Finset.prod_insert (by decide), Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3)]; ring
  have ht1 : ∏ j ∈ tri1, (1 - w {j} * z) = (1 - w {0} * z) * (1 - w {2} * z) * (1 - w {3} * z) := by
    rw [tri1, Finset.prod_insert (by decide), Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3)]; ring
  have ht2 : ∏ j ∈ tri2, (1 - w {j} * z) = (1 - w {0} * z) * (1 - w {1} * z) * (1 - w {3} * z) := by
    rw [tri2, Finset.prod_insert (by decide), Finset.prod_pair (by decide : (1 : Fin 4) ≠ 3)]; ring
  have ht3 : ∏ j ∈ tri3, (1 - w {j} * z) = (1 - w {0} * z) * (1 - w {1} * z) * (1 - w {2} * z) := by
    rw [tri3, Finset.prod_insert (by decide), Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2)]; ring
  have hu : ∏ j ∈ (Finset.univ : Finset (Fin 4)), (1 - w {j} * z) =
      (1 - w {0} * z) * (1 - w {1} * z) * (1 - w {2} * z) * (1 - w {3} * z) := by
    rw [Fin.prod_univ_four]
  dsimp only
  rw [hs01, hs02, hs03, hs12, hs13, hs23, ht0, ht1, ht2, ht3, hu]
  set q0 := 1 - w {0} * z
  set q1 := 1 - w {1} * z
  set q2 := 1 - w {2} * z
  set q3 := 1 - w {3} * z
  field_simp [hq0, hq1, hq2, hq3]
  ring

/-! ### 2. Uniform Rational Threshold `ζ_int(4, c) < 267 / 500` (`∀ c ≥ 3`) -/

private theorem quartic_convex_step {A B t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) * A + t * B) ^ 4 ≤ (1 - t) * A ^ 4 + t * B ^ 4 := by
  have hsq : ((1 - t) * A + t * B) ^ 2 ≤ (1 - t) * A ^ 2 + t * B ^ 2 := by
    have hid : (1 - t) * A ^ 2 + t * B ^ 2 - ((1 - t) * A + t * B) ^ 2 =
        t * (1 - t) * (A - B) ^ 2 := by ring
    have hnn : 0 ≤ t * (1 - t) * (A - B) ^ 2 :=
      mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg _)
    linarith
  have hsq2 : ((1 - t) * A ^ 2 + t * B ^ 2) ^ 2 ≤ (1 - t) * A ^ 4 + t * B ^ 4 := by
    have hid : (1 - t) * A ^ 4 + t * B ^ 4 - ((1 - t) * A ^ 2 + t * B ^ 2) ^ 2 =
        t * (1 - t) * (A ^ 2 - B ^ 2) ^ 2 := by ring
    have hnn : 0 ≤ t * (1 - t) * (A ^ 2 - B ^ 2) ^ 2 :=
      mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg _)
    linarith
  have hpow : ((1 - t) * A + t * B) ^ 4 ≤ ((1 - t) * A ^ 2 + t * B ^ 2) ^ 2 := by
    have h1 : ((1 - t) * A + t * B) ^ 4 = (((1 - t) * A + t * B) ^ 2) ^ 2 := by ring
    rw [h1]
    exact pow_le_pow_left₀ (sq_nonneg _) hsq 2
  linarith

theorem zetaInt_t4_lt_267_500 {c : ℕ} (hc : 3 ≤ c) :
    zetaInt 4 c < (267 / 500 : ℝ) := by
  let x₀ : ℕ := (c + 3) / 4
  have hx1 : 1 ≤ x₀ := by omega
  have hxc : x₀ ≤ c - 1 := by omega
  have hlo_nat : c ≤ 4 * x₀ := by omega
  have hhi_nat : 5 * x₀ ≤ 2 * c := by omega
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  let u : ℝ := (x₀ : ℝ) / (c : ℝ)
  have hu_lo : (1 / 4 : ℝ) ≤ u := by
    rw [div_le_div_iff₀ (by norm_num) hc_pos]
    have : (c : ℝ) ≤ 4 * (x₀ : ℝ) := by exact_mod_cast hlo_nat
    linarith
  have hu_hi : u ≤ (2 / 5 : ℝ) := by
    rw [div_le_div_iff₀ hc_pos (by norm_num)]
    have : 5 * (x₀ : ℝ) ≤ 2 * (c : ℝ) := by exact_mod_cast hhi_nat
    linarith
  let lam : ℝ := (u - 1 / 4) / (2 / 5 - 1 / 4)
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by norm_num)
  have hlam1 : lam ≤ 1 := (div_le_one (by norm_num)).mpr (by linarith)
  have hu_comb : u = (1 - lam) * (1 / 4 : ℝ) + lam * (2 / 5 : ℝ) := by
    dsimp [lam]; ring
  let A : ℝ := 233 / 500 + (267 / 500) * (1 / 4)
  let B : ℝ := 233 / 500 + (267 / 500) * (2 / 5)
  have hlin : 1 - (1 - u) * (267 / 500 : ℝ) = (1 - lam) * A + lam * B := by
    rw [hu_comb]; dsimp [A, B]; ring
  have hconv := quartic_convex_step (A := A) (B := B) hlam0 hlam1
  have hA_neg : A ^ 4 - (267 / 500 : ℝ) * (1 / 4) < 0 := by dsimp [A]; norm_num
  have hB_neg : B ^ 4 - (267 / 500 : ℝ) * (2 / 5) < 0 := by dsimp [B]; norm_num
  have hneg_u : (1 - (1 - u) * (267 / 500 : ℝ)) ^ 4 - (267 / 500 : ℝ) * u < 0 := by
    rw [hlin, hu_comb]
    have h1 : (1 - lam) * (A ^ 4 - (267 / 500 : ℝ) * (1 / 4)) +
        lam * (B ^ 4 - (267 / 500 : ℝ) * (2 / 5)) < 0 := by
      rcases eq_or_lt_of_le hlam0 with h0 | hpos
      · rw [← h0]; linarith
      · nlinarith
    calc
      ((1 - lam) * A + lam * B) ^ 4 - (267 / 500 : ℝ) * ((1 - lam) * (1 / 4) + lam * (2 / 5))
        ≤ (1 - lam) * A ^ 4 + lam * B ^ 4 - (267 / 500 : ℝ) * ((1 - lam) * (1 / 4) + lam * (2 / 5)) :=
          sub_le_sub_right hconv _
      _ = (1 - lam) * (A ^ 4 - (267 / 500 : ℝ) * (1 / 4)) +
          lam * (B ^ 4 - (267 / 500 : ℝ) * (2 / 5)) := by ring
      _ < 0 := h1
  have hsun_neg : sunflowerPoly 4 (c : ℝ) (x₀ : ℝ) ((267 / 500 : ℝ) / (c : ℝ)) < 0 := by
    unfold sunflowerPoly
    have h1 : 1 - ((c : ℝ) - (x₀ : ℝ)) * ((267 / 500 : ℝ) / (c : ℝ)) =
        1 - (1 - u) * (267 / 500 : ℝ) := by
      dsimp [u]; field_simp [ne_of_gt hc_pos]
    have h2 : (x₀ : ℝ) * ((267 / 500 : ℝ) / (c : ℝ)) = (267 / 500 : ℝ) * u := by
      dsimp [u]; ring
    rw [h1, h2]
    exact hneg_u
  rcases sunflowerPoly_root_spec (t := 4) (by omega) hc_pos (Nat.cast_nonneg x₀)
    (by exact_mod_cast (by omega : x₀ ≤ c)) with ⟨hρ_pos, hρ_zero, hlt_pos, _⟩
  have hρ_lt : smallestPosRoot (sunflowerPoly 4 (c : ℝ) (x₀ : ℝ)) < (267 / 500 : ℝ) / (c : ℝ) := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [← heq] at hρ_zero; linarith
    · linarith [hlt_pos ((267 / 500 : ℝ) / (c : ℝ)) (div_nonneg (by norm_num) (le_of_lt hc_pos)) hlt]
  rcases ThetaSun_spec (t := 4) (c := c) (by omega) (by omega) with ⟨_, hTh_gt, _, hle_all, _⟩
  have hTh_pos : 0 < ThetaSun 4 c := lt_trans hc_pos hTh_gt
  have hth_le : thetaSun 4 (c : ℝ) (x₀ : ℝ) ≤ ThetaSun 4 c := hle_all x₀ (by omega)
  have hth_gt : (c : ℝ) / (267 / 500 : ℝ) < thetaSun 4 (c : ℝ) (x₀ : ℝ) := by
    unfold thetaSun growthRate
    have hinv := inv_strictAnti₀ hρ_pos hρ_lt
    rw [inv_div] at hinv
    exact hinv
  have hTh_gt_rat : (c : ℝ) / (267 / 500 : ℝ) < ThetaSun 4 c := lt_of_lt_of_le hth_gt hth_le
  unfold zetaInt
  rw [div_lt_iff₀ hTh_pos]
  have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 267 / 500)).mp hTh_gt_rat
  linarith

/-! ### 3. Exact 3-Matching Edge Price Bound & Monotonicity of `Z_4` -/

theorem edge_price_le_inv_four_sub {t : ℕ} {c : ℝ}
    (W : RealWeightProfile t c) (hW : W.Valid) {i j : Fin t} (hij : i ≠ j)
    {z : ℝ} (hz0 : 0 ≤ z) (hcz : c * z < 1) :
    let e := W.w {i, j}
    let qi := 1 - W.w {i} * z
    let qj := 1 - W.w {j} * z
    0 < qi ∧ 0 < qj ∧ e * z / (qi * qj) ≤ 1 / (4 * (1 - c * z)) := by
  intro e qi qj
  rcases hW with ⟨_, hw_nn, hdeg⟩
  have he_nn : 0 ≤ e := hw_nn {i, j}
  have hpi_nn : 0 ≤ W.w {i} := hw_nn {i}
  have hpj_nn : 0 ≤ W.w {j} := hw_nn {j}
  have hne_i : ({i} : Finset (Fin t)) ≠ {i, j} := by
    intro h
    have hj_mem : j ∈ ({i} : Finset (Fin t)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
    exact hij (Finset.mem_singleton.mp hj_mem).symm
  have hne_j : ({j} : Finset (Fin t)) ≠ {i, j} := by
    intro h
    have hi_mem : i ∈ ({j} : Finset (Fin t)) := h ▸ Finset.mem_insert_self i {j}
    exact hij (Finset.mem_singleton.mp hi_mem)
  have hsum_i : W.w {i} + e ≤ c := by
    have hsub : ({({i} : Finset (Fin t)), {i, j}} : Finset (Finset (Fin t))) ⊆
        Finset.univ.filter (fun J => i ∈ J) := by
      intro J hJ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
      rcases hJ with rfl | rfl <;> simp
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun J _ _ => hw_nn J)
    rw [Finset.sum_pair hne_i, Finset.sum_filter, hdeg i] at hle
    exact hle
  have hsum_j : W.w {j} + e ≤ c := by
    have hsub : ({({j} : Finset (Fin t)), {i, j}} : Finset (Finset (Fin t))) ⊆
        Finset.univ.filter (fun J => j ∈ J) := by
      intro J hJ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
      rcases hJ with rfl | rfl <;> simp
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun J _ _ => hw_nn J)
    rw [Finset.sum_pair hne_j, Finset.sum_filter, hdeg j] at hle
    exact hle
  have h1m : 0 < 1 - c * z := sub_pos.mpr hcz
  have hqi_ge : 1 - (c - e) * z ≤ qi := by dsimp [qi]; nlinarith
  have hqj_ge : 1 - (c - e) * z ≤ qj := by dsimp [qj]; nlinarith
  have hbase_pos : 0 < 1 - (c - e) * z := by nlinarith
  have hqi_pos : 0 < qi := lt_of_lt_of_le hbase_pos hqi_ge
  have hqj_pos : 0 < qj := lt_of_lt_of_le hbase_pos hqj_ge
  refine ⟨hqi_pos, hqj_pos, ?_⟩
  have hprod_ge : (1 - (c - e) * z) ^ 2 ≤ qi * qj := by nlinarith
  have hsq_id : 4 * (1 - c * z) * (e * z) ≤ (1 - (c - e) * z) ^ 2 := by
    have : (1 - (c - e) * z) ^ 2 - 4 * (1 - c * z) * (e * z) = ((1 - c * z) - e * z) ^ 2 := by ring
    nlinarith [sq_nonneg ((1 - c * z) - e * z)]
  rw [div_le_div_iff₀ (mul_pos hqi_pos hqj_pos) (by linarith)]
  nlinarith

theorem edge_price_le_125_233 {c : ℝ} (W : RealWeightProfile 4 c) (hW : W.Valid)
    {i j : Fin 4} (hij : i ≠ j) {z : ℝ} (hz0 : 0 ≤ z) (hcz : c * z ≤ 267 / 500) :
    W.w {i, j} * z / ((1 - W.w {i} * z) * (1 - W.w {j} * z)) ≤ 125 / 233 := by
  rcases edge_price_le_inv_four_sub W hW hij hz0 (by linarith) with ⟨_, _, hle⟩
  have h1 : 1 / (4 * (1 - c * z)) ≤ 125 / 233 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  exact le_trans hle h1

/-- Monotonicity of `Z_4`: if all 6 edge prices are `≤ 1` at `z_hi` and `Z_4(z_hi) > 0`,
then `sigPoly W.w z > 0` on ALL of `[0, z_hi]`, hence `realWeightGrowthRate W < z_hi⁻¹`. -/
theorem t4_pos_of_Z4_pos {c : ℝ} (hc : 0 < c) (W : RealWeightProfile 4 c) (hW : W.Valid)
    {z_hi : ℝ} (hz_hi : 0 < z_hi) (hcz_hi : ∀ j : Fin 4, W.w {j} * z_hi < 1)
    (hy_le1 : ∀ J ∈ ({s01, s02, s03, s12, s13, s23} : Finset (Finset (Fin 4))),
      W.w J * z_hi / ∏ j ∈ J, (1 - W.w {j} * z_hi) ≤ 1)
    (hZ_pos : 0 < Z4Expr (fun J => W.w J * z_hi / ∏ j ∈ J, (1 - W.w {j} * z_hi))) :
    (∀ z ∈ Set.Icc 0 z_hi, 0 < sigPoly W.w z) ∧ realWeightGrowthRate W < z_hi⁻¹ := by
  have hw_nn : ∀ J, 0 ≤ W.w J := hW.2.1
  let yOf : ℝ → Finset (Fin 4) → ℝ := fun z J => W.w J * z / ∏ j ∈ J, (1 - W.w {j} * z)
  have hq_pos : ∀ z ∈ Set.Icc 0 z_hi, ∀ j : Fin 4, 0 < 1 - W.w {j} * z := by
    intro z ⟨hz0, hzle⟩ j
    have h1 : W.w {j} * z ≤ W.w {j} * z_hi := mul_le_mul_of_nonneg_left hzle (hw_nn {j})
    linarith [hcz_hi j]
  have hy_mono : ∀ z ∈ Set.Icc 0 z_hi, ∀ J : Finset (Fin 4),
      0 ≤ yOf z J ∧ yOf z J ≤ yOf z_hi J := by
    intro z hz J
    have hnum_nn : 0 ≤ W.w J * z := mul_nonneg (hw_nn J) hz.1
    have hden_z_pos : 0 < ∏ j ∈ J, (1 - W.w {j} * z) :=
      Finset.prod_pos (fun j _ => hq_pos z hz j)
    have hden_hi_pos : 0 < ∏ j ∈ J, (1 - W.w {j} * z_hi) :=
      Finset.prod_pos (fun j _ => hq_pos z_hi ⟨le_of_lt hz_hi, le_rfl⟩ j)
    have hden_le : ∏ j ∈ J, (1 - W.w {j} * z_hi) ≤ ∏ j ∈ J, (1 - W.w {j} * z) := by
      have hind : ∀ S : Finset (Fin 4),
          ∏ j ∈ S, (1 - W.w {j} * z_hi) ≤ ∏ j ∈ S, (1 - W.w {j} * z) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert j S' hnot ih =>
          rw [Finset.prod_insert hnot, Finset.prod_insert hnot]
          refine mul_le_mul ?_ ih
            (Finset.prod_nonneg (fun k _ => le_of_lt (hq_pos z_hi ⟨le_of_lt hz_hi, le_rfl⟩ k)))
            (le_of_lt (hq_pos z hz j))
          have := mul_le_mul_of_nonneg_left hz.2 (hw_nn {j})
          linarith
      exact hind J
    refine ⟨div_nonneg hnum_nn (le_of_lt hden_z_pos), ?_⟩
    rw [div_le_div_iff₀ hden_z_pos hden_hi_pos]
    have hnum_le : W.w J * z ≤ W.w J * z_hi := mul_le_mul_of_nonneg_left hz.2 (hw_nn J)
    exact mul_le_mul hnum_le hden_le (le_of_lt hden_hi_pos) (mul_nonneg (hw_nn J) (le_of_lt hz_hi))
  have hpos_Icc : ∀ z ∈ Set.Icc 0 z_hi, 0 < sigPoly W.w z := by
    intro z hz
    have hq_ne : ∀ j : Fin 4, 1 - W.w {j} * z ≠ 0 := fun j => ne_of_gt (hq_pos z hz j)
    rw [sigPoly_t4_eq_prod_Z4 W.w z hq_ne]
    have hprod_pos : 0 < (1 - W.w {0} * z) * (1 - W.w {1} * z) * (1 - W.w {2} * z) * (1 - W.w {3} * z) := by
      have h0 := hq_pos z hz 0; have h1 := hq_pos z hz 1
      have h2 := hq_pos z hz 2; have h3 := hq_pos z hz 3
      positivity
    have hZ_ge : Z4Expr (yOf z_hi) ≤ Z4Expr (yOf z) := by
      unfold Z4Expr
      have hpair : ∀ a b : Finset (Fin 4),
          a ∈ ({s01, s02, s03, s12, s13, s23} : Finset (Finset (Fin 4))) →
          b ∈ ({s01, s02, s03, s12, s13, s23} : Finset (Finset (Fin 4))) →
          (1 - yOf z_hi a) * (1 - yOf z_hi b) ≤ (1 - yOf z a) * (1 - yOf z b) := by
        intro a b ha hb
        have hya := (hy_mono z hz a).2
        have hyb := (hy_mono z hz b).2
        have ha1 : 0 ≤ 1 - yOf z_hi a := sub_nonneg.mpr (hy_le1 a ha)
        have hb1 : 0 ≤ 1 - yOf z_hi b := sub_nonneg.mpr (hy_le1 b hb)
        nlinarith
      have hp1 := hpair s01 s23 (by decide) (by decide)
      have hp2 := hpair s02 s13 (by decide) (by decide)
      have hp3 := hpair s03 s12 (by decide) (by decide)
      have ht0 := (hy_mono z hz tri0).2
      have ht1 := (hy_mono z hz tri1).2
      have ht2 := (hy_mono z hz tri2).2
      have ht3 := (hy_mono z hz tri3).2
      have hu := (hy_mono z hz Finset.univ).2
      linarith
    exact mul_pos hprod_pos (lt_of_lt_of_le hZ_pos hZ_ge)
  refine ⟨hpos_Icc, ?_⟩
  rcases realWeightProfile_has_root_le_inv (by omega) hc W hW with ⟨r, ⟨hr0, _⟩, hfr⟩
  have hcont : Continuous (sigPoly W.w) := sigPolyOn_continuous W.w Finset.univ
  have hf0 : 0 < sigPoly W.w 0 := by change 0 < sigPolyOn W.w Finset.univ 0; rw [sigPolyOn_zero]; norm_num
  have hlt := growthRate_lt_of_pos_on_Icc hcont hf0 ⟨r, hr0, le_of_eq hfr⟩
    (inv_pos.mpr hz_hi) (by simpa [inv_inv] using hpos_Icc)
  exact hlt

/-! ### 4. Regime 1 (`∀ j : Fin 4, 2 * (c - p_j) ≤ c`) Strict Proof (`∀ c ≥ 3`) -/

private theorem F_b_4_2_lt_one {u ζ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2)
    (hζ0 : 0 < ζ) (hζ1 : ζ < 267 / 500) :
    F_b 4 2 u ζ < 1 := by
  have hden : 0 < 1 - (1 - u) * ζ := by nlinarith
  have hsq : 2 * u * ζ < (1 - (1 - u) * ζ) ^ 2 := by
    have hid : (1 - (1 - u) * ζ) ^ 2 - 2 * u * ζ =
        (1 - ζ) ^ 2 - (3 / 4) * ζ ^ 2 + (1 / 2 - u) * (3 / 2 - u) * ζ ^ 2 := by ring
    have hbase : 0 < (1 - ζ) ^ 2 - (3 / 4) * ζ ^ 2 := by nlinarith
    have hnn : 0 ≤ (1 / 2 - u) * (3 / 2 - u) * ζ ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    linarith
  unfold F_b
  rw [div_lt_one (pow_pos hden 2)]
  norm_num
  linarith

private theorem F_b_4_3_lt_one {u ζ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hζ0 : 0 < ζ) (hζ1 : ζ < 267 / 500) :
    F_b 4 3 u ζ < 1 := by
  have hmono : F_b 4 3 u ζ ≤ F_b 4 3 u (267 / 500) := by
    unfold F_b
    have hden1 : 0 < 1 - (1 - u) * ζ := by nlinarith
    have hden2 : 0 < 1 - (1 - u) * (267 / 500 : ℝ) := by nlinarith
    have hden_le : (1 - (1 - u) * (267 / 500 : ℝ)) ^ 3 ≤ (1 - (1 - u) * ζ) ^ 3 :=
      pow_le_pow_left₀ (le_of_lt hden2) (by nlinarith) 3
    rw [div_le_div_iff₀ (pow_pos hden1 3) (pow_pos hden2 3)]
    have hnum : (4 : ℝ) / 3 * (u * ζ) ≤ (4 : ℝ) / 3 * (u * (267 / 500 : ℝ)) := by nlinarith
    have hnum_nn : 0 ≤ (4 : ℝ) / 3 * (u * (267 / 500 : ℝ)) := by positivity
    exact mul_le_mul hnum hden_le (le_of_lt (pow_pos hden2 3)) hnum_nn
  have hM := lemma_D_2_F_b_le_M_b (t := 4) (b := 3) (by omega) hu0 hu1
    (by norm_num : (0 : ℝ) < 267 / 500) (by norm_num : (267 / 500 : ℝ) < 1)
  have hM_lt : M_b 4 3 (267 / 500) < 1 := by
    unfold M_b
    norm_num
  linarith

private theorem prod_inv_le_sum_inv_pow {J : Finset (Fin 4)} (hJ : J.Nonempty)
    {q : Fin 4 → ℝ} (hq : ∀ j ∈ J, 0 < q j) :
    (∏ j ∈ J, q j)⁻¹ ≤ (∑ j ∈ J, (q j)⁻¹ ^ J.card) / (J.card : ℝ) := by
  have ham := prod_le_avg_pow J hJ (fun j => (q j)⁻¹ ^ J.card)
    (fun j hj => pow_nonneg (inv_nonneg.mpr (le_of_lt (hq j hj))) _)
  have hprod : ∏ j ∈ J, (q j)⁻¹ ^ J.card = ((∏ j ∈ J, q j)⁻¹) ^ J.card := by
    rw [Finset.prod_pow, Finset.prod_inv_distrib]
  rw [hprod] at ham
  have hcard_ne : J.card ≠ 0 := Nat.ne_of_gt (Finset.card_pos.mpr hJ)
  have hbase_nn : 0 ≤ (∑ j ∈ J, (q j)⁻¹ ^ J.card) / (J.card : ℝ) :=
    div_nonneg (Finset.sum_nonneg (fun j hj => pow_nonneg (inv_nonneg.mpr (le_of_lt (hq j hj))) _))
      (Nat.cast_nonneg _)
  exact le_of_pow_le_pow_left₀ hcard_ne hbase_nn ham

/-- **Regime 1 Strict Theorem (`∀ c ≥ 3`):** Every valid `WeightProfile 4 c` with
`∀ j : Fin 4, 2 * (c - W.w {j}) ≤ c` satisfies `weightGrowthRate W ≤ ThetaSun 4 c`,
with equality iff `W` is a uniform sunflower with core `x ∈ XSun 4 c`. -/
theorem t4_regime1_strict {c : ℕ} (hc : 3 ≤ c) (W : WeightProfile 4 c) (hW : W.Valid)
    (hreg1 : ∀ j : Fin 4, 2 * (c - W.w {j}) ≤ c) :
    weightGrowthRate W ≤ ThetaSun 4 c ∧
    (weightGrowthRate W = ThetaSun 4 c ↔ ∃ x ∈ XSun 4 c, isUniformSunflowerWeight W x) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  rcases ThetaSun_spec (t := 4) (c := c) (by omega) (by omega) with
    ⟨_, hTh_gt, _, hle_all, _⟩
  have hTh_pos : 0 < ThetaSun 4 c := lt_trans hc_pos hTh_gt
  let z₀ : ℝ := (ThetaSun 4 c)⁻¹
  have hz₀_pos : 0 < z₀ := inv_pos.mpr hTh_pos
  have hζ_lt : zetaInt 4 c < 267 / 500 := zetaInt_t4_lt_267_500 hc
  have hcz₀_eq : (c : ℝ) * z₀ = zetaInt 4 c := by
    unfold zetaInt; dsimp [z₀]; ring
  have hζ_pos : 0 < zetaInt 4 c := by unfold zetaInt; exact div_pos hc_pos hTh_pos
  -- Case split: uniform sunflower vs non-sunflower
  by_cases hns : ∃ Jstar ∈ nonSunSigs 4, 0 < W.w Jstar
  · -- Non-sunflower: prove STRICT `weightGrowthRate W < ThetaSun 4 c`
    have hstrict : weightGrowthRate W < ThetaSun 4 c := by
      let WR : RealWeightProfile 4 (c : ℝ) := W.toReal
      have hWR : WR.Valid := W.toReal_valid hW
      let q : Fin 4 → ℝ := fun j => 1 - (W.w {j} : ℝ) * z₀
      have hp_le : ∀ j : Fin 4, W.w {j} ≤ c := by
        intro j
        have hle := Finset.single_le_sum (f := fun J : Finset (Fin 4) => if j ∈ J then W.w J else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ ({j} : Finset (Fin 4)))
        simp only [Finset.mem_singleton_self, ite_true] at hle
        rw [hW.2 j] at hle
        exact hle
      have hq_pos : ∀ j : Fin 4, 0 < q j := by
        intro j
        have hpj : (W.w {j} : ℝ) ≤ (c : ℝ) := by exact_mod_cast hp_le j
        dsimp [q]; nlinarith
      let shared4 : Finset (Finset (Fin 4)) := Finset.univ.filter (fun J => 2 ≤ J.card)
      let y : Finset (Fin 4) → ℝ := fun J => (W.w J : ℝ) * z₀ / ∏ j ∈ J, q j
      have hy_nn : ∀ J, 0 ≤ y J := fun J =>
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hz₀_pos))
          (le_of_lt (Finset.prod_pos (fun j _ => hq_pos j)))
      -- Bound `∑ J ∈ shared4, y J < 1` via AM-GM + `F_b`
      have hsum_y_lt : ∑ J ∈ shared4, y J < 1 := by
        have hstep1 : ∑ J ∈ shared4, y J ≤
            ∑ J ∈ shared4, ∑ j ∈ J, (W.w J : ℝ) * z₀ * ((q j)⁻¹ ^ J.card / (J.card : ℝ)) := by
          refine Finset.sum_le_sum ?_
          intro J hJ
          have hJ2 : 2 ≤ J.card := (Finset.mem_filter.mp hJ).2
          have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
          have ham := prod_inv_le_sum_inv_pow hJne (fun j _ => hq_pos j)
          have hmul := mul_le_mul_of_nonneg_left ham (mul_nonneg (Nat.cast_nonneg (W.w J)) (le_of_lt hz₀_pos))
          calc
            y J = (W.w J : ℝ) * z₀ * (∏ j ∈ J, q j)⁻¹ := by dsimp [y]; ring
            _ ≤ (W.w J : ℝ) * z₀ * ((∑ j ∈ J, (q j)⁻¹ ^ J.card) / (J.card : ℝ)) := hmul
            _ = ∑ j ∈ J, (W.w J : ℝ) * z₀ * ((q j)⁻¹ ^ J.card / (J.card : ℝ)) := by
              rw [Finset.sum_div, Finset.mul_sum]
        have hswap : ∑ J ∈ shared4, ∑ j ∈ J, (W.w J : ℝ) * z₀ * ((q j)⁻¹ ^ J.card / (J.card : ℝ)) =
            ∑ j : Fin 4, ∑ J ∈ shared4.filter (fun J => j ∈ J),
              (W.w J : ℝ) * z₀ * ((q j)⁻¹ ^ J.card / (J.card : ℝ)) := by
          have h1 : ∀ J ∈ shared4,
              ∑ j ∈ J, (W.w J : ℝ) * z₀ * ((q j)⁻¹ ^ J.card / (J.card : ℝ)) =
              ∑ j : Fin 4, if j ∈ J then (W.w J : ℝ) * z₀ * ((q j)⁻¹ ^ J.card / (J.card : ℝ)) else 0 := by
            intro J _
            rw [← Finset.sum_filter]
            congr 1; ext j; simp
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro j _
          rw [← Finset.sum_filter]
        -- For every vertex `j`, inner sum `≤ 1 / 4`, and strictly `< 1 / 4` at `j* ∈ J*`
        have hdeg_shared : ∀ j : Fin 4,
            ∑ J ∈ shared4.filter (fun J => j ∈ J), W.w J = c - W.w {j} := by
          intro j
          have htot := hW.2 j
          rw [← Finset.sum_filter] at htot
          have hpart : (Finset.univ.filter (fun J : Finset (Fin 4) => j ∈ J)) =
              insert ({j} : Finset (Fin 4)) (shared4.filter (fun J => j ∈ J)) := by
            ext J
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, shared4]
            constructor
            · intro hjJ
              by_cases h2 : 2 ≤ J.card
              · exact Or.inr ⟨h2, hjJ⟩
              · left
                have hpos : 0 < J.card := Finset.card_pos.mpr ⟨j, hjJ⟩
                rcases Finset.card_eq_one.mp (by omega : J.card = 1) with ⟨k, rfl⟩
                have := Finset.mem_singleton.mp hjJ
                rw [this]
            · rintro (rfl | ⟨_, hjJ⟩)
              · exact Finset.mem_singleton_self j
              · exact hjJ
          have hnot : ({j} : Finset (Fin 4)) ∉ shared4.filter (fun J => j ∈ J) := by
            simp [shared4]
          rw [hpart, Finset.sum_insert hnot] at htot
          omega
        have hterm_eq : ∀ (j : Fin 4) (J : Finset (Fin 4)), 2 ≤ J.card → 0 < c - W.w {j} →
            (W.w J : ℝ) * z₀ * ((q j)⁻¹ ^ J.card / (J.card : ℝ)) =
            ((W.w J : ℝ) / ((c - W.w {j} : ℕ) : ℝ)) * (1 / 4) *
              F_b 4 J.card (((c - W.w {j} : ℕ) : ℝ) / (c : ℝ)) (zetaInt 4 c) := by
          intro j J hJ2 hrpos
          have hr_pos : (0 : ℝ) < ((c - W.w {j} : ℕ) : ℝ) := by exact_mod_cast hrpos
          have hJ_pos : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast (by omega : 0 < J.card)
          have h1m : 1 - (1 - ((c - W.w {j} : ℕ) : ℝ) / (c : ℝ)) * zetaInt 4 c = q j := by
            dsimp [q]
            rw [Nat.cast_sub (hp_le j), ← hcz₀_eq]
            field_simp [ne_of_gt hc_pos]
            ring
          unfold F_b
          rw [h1m, ← hcz₀_eq, inv_pow]
          have hq_ne : q j ≠ 0 := ne_of_gt (hq_pos j)
          field_simp [ne_of_gt hr_pos, ne_of_gt hc_pos, ne_of_gt hJ_pos, hq_ne]
          norm_num
        have hF_le : ∀ (j : Fin 4) (J : Finset (Fin 4)), 2 ≤ J.card →
            F_b 4 J.card (((c - W.w {j} : ℕ) : ℝ) / (c : ℝ)) (zetaInt 4 c) ≤ 1 := by
          intro j J hJ2
          have hJle4 : J.card ≤ 4 := by
            calc J.card ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_card (Finset.subset_univ _)
              _ = 4 := by simp
          have hu0 : 0 ≤ ((c - W.w {j} : ℕ) : ℝ) / (c : ℝ) :=
            div_nonneg (Nat.cast_nonneg _) (le_of_lt hc_pos)
          have hu12 : ((c - W.w {j} : ℕ) : ℝ) / (c : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hc_pos (by norm_num)]
            have : (2 : ℝ) * ((c - W.w {j} : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast hreg1 j
            linarith
          rcases (by omega : J.card = 2 ∨ J.card = 3 ∨ J.card = 4) with h2 | h3 | h4
          · rw [h2]; exact le_of_lt (F_b_4_2_lt_one hu0 hu12 hζ_pos hζ_lt)
          · rw [h3]; exact le_of_lt (F_b_4_3_lt_one hu0 (by linarith) hζ_pos hζ_lt)
          · rw [h4]
            unfold F_b
            have h1m : 1 - (1 - ((c - W.w {j} : ℕ) : ℝ) / (c : ℝ)) * zetaInt 4 c =
                1 - ((c : ℝ) - ((c - W.w {j} : ℕ) : ℝ)) * z₀ := by
              rw [← hcz₀_eq]; field_simp [ne_of_gt hc_pos]
            rw [h1m]
            have h44 : ((4 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = 1 := by norm_num
            rw [h44, one_mul]
            have hnum : ((c - W.w {j} : ℕ) : ℝ) / (c : ℝ) * zetaInt 4 c =
                ((c - W.w {j} : ℕ) : ℝ) * z₀ := by
              rw [← hcz₀_eq]; field_simp [ne_of_gt hc_pos]
            rw [hnum]
            have hden_pos : 0 < 1 - ((c : ℝ) - ((c - W.w {j} : ℕ) : ℝ)) * z₀ := by
              have hEq : 1 - ((c : ℝ) - ((c - W.w {j} : ℕ) : ℝ)) * z₀ = q j := by
                dsimp [q]; rw [Nat.cast_sub (hp_le j)]; ring
              rw [hEq]; exact hq_pos j
            rw [div_le_one (pow_pos hden_pos 4)]
            exact (lemma_VII_4_int (t := 4) (c := c) (by omega) (by omega) (Nat.sub_le c _)).1
        have hF_lt_ns : ∀ (j : Fin 4) (J : Finset (Fin 4)), 2 ≤ J.card → J.card < 4 →
            F_b 4 J.card (((c - W.w {j} : ℕ) : ℝ) / (c : ℝ)) (zetaInt 4 c) < 1 := by
          intro j J hJ2 hJlt
          have hu0 : 0 ≤ ((c - W.w {j} : ℕ) : ℝ) / (c : ℝ) :=
            div_nonneg (Nat.cast_nonneg _) (le_of_lt hc_pos)
          have hu12 : ((c - W.w {j} : ℕ) : ℝ) / (c : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hc_pos (by norm_num)]
            have : (2 : ℝ) * ((c - W.w {j} : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast hreg1 j
            linarith
          rcases (by omega : J.card = 2 ∨ J.card = 3) with h2 | h3
          · rw [h2]; exact F_b_4_2_lt_one hu0 hu12 hζ_pos hζ_lt
          · rw [h3]; exact F_b_4_3_lt_one hu0 (by linarith) hζ_pos hζ_lt
        have hrow_le : ∀ j : Fin 4,
            ∑ J ∈ shared4.filter (fun J => j ∈ J),
              (W.w J : ℝ) * z₀ * ((q j)⁻¹ ^ J.card / (J.card : ℝ)) ≤ 1 / 4 := by
          intro j
          by_cases hr0 : c - W.w {j} = 0
          · have hzero : ∀ J ∈ shared4.filter (fun J => j ∈ J), W.w J = 0 := by
              intro J hJ
              have hle := Finset.single_le_sum (f := fun K => W.w K) (fun _ _ => Nat.zero_le _) hJ
              rw [hdeg_shared j, hr0] at hle; omega
            have hsum0 : ∑ J ∈ shared4.filter (fun J => j ∈ J),
                (W.w J : ℝ) * z₀ * ((q j)⁻¹ ^ J.card / (J.card : ℝ)) = 0 :=
              Finset.sum_eq_zero (fun J hJ => by rw [hzero J hJ]; simp)
            rw [hsum0]; norm_num
          · have hrpos : 0 < c - W.w {j} := Nat.pos_of_ne_zero hr0
            have h1 : ∑ J ∈ shared4.filter (fun J => j ∈ J),
                (W.w J : ℝ) * z₀ * ((q j)⁻¹ ^ J.card / (J.card : ℝ)) ≤
                ∑ J ∈ shared4.filter (fun J => j ∈ J),
                  ((W.w J : ℝ) / ((c - W.w {j} : ℕ) : ℝ)) * (1 / 4) := by
              refine Finset.sum_le_sum ?_
              intro J hJ
              have hJ2 : 2 ≤ J.card := (Finset.mem_filter.mp (Finset.mem_filter.mp hJ).1).2
              rw [hterm_eq j J hJ2 hrpos]
              have hcoeff_nn : 0 ≤ ((W.w J : ℝ) / ((c - W.w {j} : ℕ) : ℝ)) * (1 / 4) := by positivity
              nlinarith [hF_le j J hJ2]
            have h2 : ∑ J ∈ shared4.filter (fun J => j ∈ J),
                ((W.w J : ℝ) / ((c - W.w {j} : ℕ) : ℝ)) * (1 / 4) = 1 / 4 := by
              rw [← Finset.sum_mul, ← Finset.sum_div]
              have hcast : ∑ J ∈ shared4.filter (fun J => j ∈ J), (W.w J : ℝ) =
                  ((c - W.w {j} : ℕ) : ℝ) := by
                exact_mod_cast hdeg_shared j
              rw [hcast, div_self (by exact_mod_cast (Nat.ne_of_gt hrpos)), one_mul]
            linarith
        rcases hns with ⟨Jstar, hJstar_mem, hJstar_pos⟩
        have hJstar_cards := (Finset.mem_filter.mp hJstar_mem).2
        rcases Finset.card_pos.mp (by omega : 0 < Jstar.card) with ⟨jstar, hjstar⟩
        have hJstar_in : Jstar ∈ shared4.filter (fun J => jstar ∈ J) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJstar_cards.1⟩, hjstar⟩
        have hrstar_pos : 0 < c - W.w {jstar} := by
          have hle := Finset.single_le_sum (f := fun K => W.w K) (fun _ _ => Nat.zero_le _) hJstar_in
          rw [hdeg_shared jstar] at hle; omega
        have hrow_lt : ∑ J ∈ shared4.filter (fun J => jstar ∈ J),
            (W.w J : ℝ) * z₀ * ((q jstar)⁻¹ ^ J.card / (J.card : ℝ)) < 1 / 4 := by
          have hlt_sum : ∑ J ∈ shared4.filter (fun J => jstar ∈ J),
              (W.w J : ℝ) * z₀ * ((q jstar)⁻¹ ^ J.card / (J.card : ℝ)) <
              ∑ J ∈ shared4.filter (fun J => jstar ∈ J),
                ((W.w J : ℝ) / ((c - W.w {jstar} : ℕ) : ℝ)) * (1 / 4) := by
            refine Finset.sum_lt_sum ?_ ⟨Jstar, hJstar_in, ?_⟩
            · intro J hJ
              have hJ2 : 2 ≤ J.card := (Finset.mem_filter.mp (Finset.mem_filter.mp hJ).1).2
              rw [hterm_eq jstar J hJ2 hrstar_pos]
              have hcoeff_nn : 0 ≤ ((W.w J : ℝ) / ((c - W.w {jstar} : ℕ) : ℝ)) * (1 / 4) := by positivity
              nlinarith [hF_le jstar J hJ2]
            · rw [hterm_eq jstar Jstar hJstar_cards.1 hrstar_pos]
              have hcoeff_pos : 0 < ((W.w Jstar : ℝ) / ((c - W.w {jstar} : ℕ) : ℝ)) * (1 / 4) := by
                have hw_pos : (0 : ℝ) < (W.w Jstar : ℝ) := by exact_mod_cast hJstar_pos
                have hr_pos : (0 : ℝ) < ((c - W.w {jstar} : ℕ) : ℝ) := by exact_mod_cast hrstar_pos
                positivity
              nlinarith [hF_lt_ns jstar Jstar hJstar_cards.1 hJstar_cards.2]
          have h2 : ∑ J ∈ shared4.filter (fun J => jstar ∈ J),
              ((W.w J : ℝ) / ((c - W.w {jstar} : ℕ) : ℝ)) * (1 / 4) = 1 / 4 := by
            rw [← Finset.sum_mul, ← Finset.sum_div]
            have hcast : ∑ J ∈ shared4.filter (fun J => jstar ∈ J), (W.w J : ℝ) =
                ((c - W.w {jstar} : ℕ) : ℝ) := by
              exact_mod_cast hdeg_shared jstar
            rw [hcast, div_self (by exact_mod_cast (Nat.ne_of_gt hrstar_pos)), one_mul]
          linarith
        have htot_lt : ∑ j : Fin 4, ∑ J ∈ shared4.filter (fun J => j ∈ J),
            (W.w J : ℝ) * z₀ * ((q j)⁻¹ ^ J.card / (J.card : ℝ)) < ∑ _j : Fin 4, (1 / 4 : ℝ) :=
          Finset.sum_lt_sum (fun j _ => hrow_le j) ⟨jstar, Finset.mem_univ _, hrow_lt⟩
        have hsum4 : ∑ _j : Fin 4, (1 / 4 : ℝ) = 1 := by simp
        linarith
      -- Relate `Z4Expr y ≥ 1 - ∑ J ∈ shared4, y J > 0`
      have hZ4_pos : 0 < Z4Expr y := by
        have hsum_exp : ∑ J ∈ shared4, y J =
            y s01 + y s02 + y s03 + y s12 + y s13 + y s23 +
            y tri0 + y tri1 + y tri2 + y tri3 + y Finset.univ := by
          dsimp [shared4]
          rw [shared4_eq]
          rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_singleton]
          ring
        have hZ4_id : Z4Expr y = 1 - ∑ J ∈ shared4, y J +
            y s01 * y s23 + y s02 * y s13 + y s03 * y s12 := by
          rw [hsum_exp]; unfold Z4Expr; ring
        have hnn1 : 0 ≤ y s01 * y s23 := mul_nonneg (hy_nn s01) (hy_nn s23)
        have hnn2 : 0 ≤ y s02 * y s13 := mul_nonneg (hy_nn s02) (hy_nn s13)
        have hnn3 : 0 ≤ y s03 * y s12 := mul_nonneg (hy_nn s03) (hy_nn s12)
        linarith
      -- Apply `t4_pos_of_Z4_pos`
      have hcz_le : (c : ℝ) * z₀ ≤ 267 / 500 := by linarith
      have hy_le1 : ∀ J ∈ ({s01, s02, s03, s12, s13, s23} : Finset (Finset (Fin 4))),
          WR.w J * z₀ / ∏ j ∈ J, (1 - WR.w {j} * z₀) ≤ 1 := by
        intro J hJ
        have hpair : ∀ (i j : Fin 4), i ≠ j →
            WR.w {i, j} * z₀ / ∏ k ∈ ({i, j} : Finset (Fin 4)), (1 - WR.w {k} * z₀) ≤ 1 := by
          intro i j hij
          rw [Finset.prod_pair hij]
          have h125 := edge_price_le_125_233 WR hWR hij (le_of_lt hz₀_pos) hcz_le
          linarith
        simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
        rcases hJ with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hpair 0 1 (by decide)
        · exact hpair 0 2 (by decide)
        · exact hpair 0 3 (by decide)
        · exact hpair 1 2 (by decide)
        · exact hpair 1 3 (by decide)
        · exact hpair 2 3 (by decide)
      have hrate := (t4_pos_of_Z4_pos hc_pos WR hWR hz₀_pos
        (fun j => by have := hq_pos j; dsimp [q, WR, WeightProfile.toReal] at this ⊢; linarith)
        hy_le1 hZ4_pos).2
      simpa [z₀, WR, WeightProfile.toReal, realWeightGrowthRate, weightGrowthRate] using hrate
    refine ⟨le_of_lt hstrict, ?_⟩
    constructor
    · intro heq; exact absurd heq (ne_of_lt hstrict)
    · rintro ⟨x, _, ⟨_, _, hzero⟩⟩
      rcases hns with ⟨Jstar, hJstar_mem, hJstar_pos⟩
      have hc2 := (Finset.mem_filter.mp hJstar_mem).2
      have hne1 : Jstar.card ≠ 1 := by omega
      have hne_u : Jstar ≠ Finset.univ := by
        intro h; rw [h] at hc2; simp at hc2
      have := hzero Jstar hne1 hne_u
      omega
  · -- Uniform sunflower case: `∀ J ∈ nonSunSigs 4, W.w J = 0`
    push Not at hns
    let x := W.w Finset.univ
    have hzero : ∀ J : Finset (Fin 4), J.card ≠ 1 → J ≠ Finset.univ → W.w J = 0 := by
      intro J hJ1 hJnu
      by_cases hJ0 : J.card = 0
      · rw [Finset.card_eq_zero.mp hJ0]; exact hW.1
      · have hJlt : J.card < 4 := by
          have hss : J ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hJnu
          have := Finset.card_lt_card hss
          simpa using this
        have hmem : J ∈ nonSunSigs 4 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hJlt⟩
        exact Nat.eq_zero_of_le_zero (hns J hmem)
    have hpriv : ∀ j : Fin 4, W.w {j} = c - x := by
      intro j
      have hdeg := hW.2 j
      have hsub : ({({j} : Finset (Fin 4)), Finset.univ} : Finset (Finset (Fin 4))) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hsum_eq : ∑ J : Finset (Fin 4), (if j ∈ J then W.w J else 0) =
          W.w {j} + W.w Finset.univ := by
        rw [← Finset.sum_subset hsub]
        · have hne : ({j} : Finset (Fin 4)) ≠ Finset.univ := by
            intro h; have := congrArg Finset.card h; simp at this
          rw [Finset.sum_pair hne]; simp
        · intro J _ hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          by_cases hjJ : j ∈ J
          · simp only [hjJ, ite_true]
            have hJ1 : J.card ≠ 1 := by
              intro h1
              rcases Finset.card_eq_one.mp h1 with ⟨k, rfl⟩
              have hjk := Finset.mem_singleton.mp hjJ
              exact hnot.1 (by rw [hjk])
            exact hzero J hJ1 hnot.2
          · simp [hjJ]
      rw [hsum_eq] at hdeg
      dsimp [x]; omega
    have hsun : isUniformSunflowerWeight W x := ⟨rfl, hpriv, hzero⟩
    have hxle : x ≤ c := by
      have := hW.2 0
      have hle := Finset.single_le_sum (f := fun J : Finset (Fin 4) => if (0 : Fin 4) ∈ J then W.w J else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Finset.univ : Finset (Fin 4)))
      simp only [Finset.mem_univ, ite_true] at hle
      dsimp [x]; omega
    have hrate : weightGrowthRate W = thetaSun 4 (c : ℝ) (x : ℝ) := by
      unfold weightGrowthRate thetaSun growthRate smallestPosRoot
      congr 2; ext z
      simp only [Set.mem_ofPred_eq, sigPoly_uniformSunflower (by omega) hxle W hsun z]
    rw [hrate]
    refine ⟨hle_all x hxle, ?_⟩
    constructor
    · intro heq; exact ⟨x, ⟨hxle, heq⟩, hsun⟩
    · rintro ⟨x', hx', hsun'⟩
      have hxx' : x = x' := hsun'.1
      rw [hxx']; exact hx'.2

/-! ### 5. Self-Contained `(t = 4, c = 2)` Exact Verification at `z = 7 / 25` -/

/-- Bounded universal `Bool` quantifier `∀ k ≤ n, f k = true` (kernel-reducible, `0` `native_decide`). -/
def allLe (n : ℕ) (f : ℕ → Bool) : Bool :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1) && allLe k f

theorem allLe_true_iff (n : ℕ) (f : ℕ → Bool) :
    allLe n f = true ↔ ∀ k ≤ n, f k = true := by
  induction n with
  | zero =>
    simp [allLe]
  | succ k ih =>
    simp only [allLe, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ m hm
      rcases eq_or_lt_of_le hm with rfl | hlt
      · exact h1
      · exact h2 m (by omega)
    · intro h
      exact ⟨h (k + 1) (le_refl _), fun m hm => h m (by omega)⟩

/-- Exact integer polynomial `25^4 * P_4(w, 7/25)` for `c = 2`. -/
def p4ScaledC2 (e01 e02 e03 e12 e13 e23 t0 t1 t2 t3 x : ℕ) : ℤ :=
  let p0 : ℤ := 2 - (e01 + e02 + e03 + t1 + t2 + t3 + x : ℕ)
  let p1 : ℤ := 2 - (e01 + e12 + e13 + t0 + t2 + t3 + x : ℕ)
  let p2 : ℤ := 2 - (e02 + e12 + e23 + t0 + t1 + t3 + x : ℕ)
  let p3 : ℤ := 2 - (e03 + e13 + e23 + t0 + t1 + t2 + x : ℕ)
  let q0 : ℤ := 25 - 7 * p0
  let q1 : ℤ := 25 - 7 * p1
  let q2 : ℤ := 25 - 7 * p2
  let q3 : ℤ := 25 - 7 * p3
  q0 * q1 * q2 * q3 -
    175 * ((e01 : ℤ) * q2 * q3 + (e02 : ℤ) * q1 * q3 + (e03 : ℤ) * q1 * q2 +
           (e12 : ℤ) * q0 * q3 + (e13 : ℤ) * q0 * q2 + (e23 : ℤ) * q0 * q1) +
    30625 * ((e01 : ℤ) * e23 + (e02 : ℤ) * e13 + (e03 : ℤ) * e12) -
    4375 * ((t0 : ℤ) * q0 + (t1 : ℤ) * q1 + (t2 : ℤ) * q2 + (t3 : ℤ) * q3) -
    109375 * (x : ℤ)

/-- Exhaustive residual-bounded check over all 139 valid `WeightProfile 4 2` tuples
(`= 136` non-sunflowers `+ 3` sunflowers):
every tuple other than the `x = 1` uniform sunflower has `25^4 * P_4(7/25) > 0`. -/
def checkC2All : Bool :=
  allLe 2 fun x =>
    allLe (2 - x) fun t0 =>
      allLe (2 - x - t0) fun t1 =>
        allLe (2 - x - t0 - t1) fun t2 =>
          allLe (min (2 - x - t1 - t2) (min (2 - x - t0 - t2) (2 - x - t0 - t1))) fun t3 =>
            let r0 := 2 - x - t1 - t2 - t3
            let r1 := 2 - x - t0 - t2 - t3
            let r2 := 2 - x - t0 - t1 - t3
            let r3 := 2 - x - t0 - t1 - t2
            allLe (min r0 r1) fun e01 =>
              allLe (min (r0 - e01) r2) fun e02 =>
                allLe (min (r0 - e01 - e02) r3) fun e03 =>
                  allLe (min (r1 - e01) (r2 - e02)) fun e12 =>
                    allLe (min (r1 - e01 - e12) (r3 - e03)) fun e13 =>
                      allLe (min (r2 - e02 - e12) (r3 - e03 - e13)) fun e23 =>
                        (x == 1 && e01 == 0 && e02 == 0 && e03 == 0 && e12 == 0 && e13 == 0 &&
                          e23 == 0 && t0 == 0 && t1 == 0 && t2 == 0 && t3 == 0) ||
                        decide (0 < p4ScaledC2 e01 e02 e03 e12 e13 e23 t0 t1 t2 t3 x)

private theorem checkC2All_true : checkC2All = true := by decide

private theorem c2_deg_expand (W : WeightProfile 4 2) (hW : W.Valid) :
    W.w {0} + W.w s01 + W.w s02 + W.w s03 + W.w tri1 + W.w tri2 + W.w tri3 + W.w Finset.univ = 2 ∧
    W.w {1} + W.w s01 + W.w s12 + W.w s13 + W.w tri0 + W.w tri2 + W.w tri3 + W.w Finset.univ = 2 ∧
    W.w {2} + W.w s02 + W.w s12 + W.w s23 + W.w tri0 + W.w tri1 + W.w tri3 + W.w Finset.univ = 2 ∧
    W.w {3} + W.w s03 + W.w s13 + W.w s23 + W.w tri0 + W.w tri1 + W.w tri2 + W.w Finset.univ = 2 := by
  have h0 : Finset.univ.filter (fun J : Finset (Fin 4) => (0 : Fin 4) ∈ J) =
      {{0}, s01, s02, s03, tri1, tri2, tri3, Finset.univ} := by decide
  have h1 : Finset.univ.filter (fun J : Finset (Fin 4) => (1 : Fin 4) ∈ J) =
      {{1}, s01, s12, s13, tri0, tri2, tri3, Finset.univ} := by decide
  have h2 : Finset.univ.filter (fun J : Finset (Fin 4) => (2 : Fin 4) ∈ J) =
      {{2}, s02, s12, s23, tri0, tri1, tri3, Finset.univ} := by decide
  have h3 : Finset.univ.filter (fun J : Finset (Fin 4) => (3 : Fin 4) ∈ J) =
      {{3}, s03, s13, s23, tri0, tri1, tri2, Finset.univ} := by decide
  have hd0 := hW.2 0; rw [← Finset.sum_filter, h0] at hd0
  have hd1 := hW.2 1; rw [← Finset.sum_filter, h1] at hd1
  have hd2 := hW.2 2; rw [← Finset.sum_filter, h2] at hd2
  have hd3 := hW.2 3; rw [← Finset.sum_filter, h3] at hd3
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at hd0 hd1 hd2 hd3
  refine ⟨by omega, by omega, by omega, by omega⟩

private theorem nonSun4_meta :
    ∀ J ∈ ({s01, s02, s03, s12, s13, s23, tri0, tri1, tri2, tri3} :
      Finset (Finset (Fin 4))), J.card ≠ 1 ∧ J ≠ Finset.univ := by decide

/-- **Complete Self-Contained `(t = 4, c = 2)` Theorem (Zero Custom Axioms; Standard Axioms Only, No Reliance on Gubarev [24]):**
`XSun 4 2 = {1}`, `ThetaSun 4 2 = thetaSun 4 2 1 > 25 / 7`, and every valid `WeightProfile 4 2`
satisfies `weightGrowthRate W ≤ ThetaSun 4 2` with equality iff `isUniformSunflowerWeight W 1`. -/
theorem t4_c2_complete :
    (∀ W : WeightProfile 4 2, W.Valid →
      weightGrowthRate W ≤ ThetaSun 4 2 ∧
      (weightGrowthRate W = ThetaSun 4 2 ↔ ∃ x ∈ XSun 4 2, isUniformSunflowerWeight W x)) ∧
    XSun 4 2 = {1} ∧
    (25 / 7 : ℝ) < ThetaSun 4 2 := by
  have hsun1_neg : sunflowerPoly 4 (2 : ℝ) (1 : ℝ) (7 / 25 : ℝ) < 0 := by
    unfold sunflowerPoly; norm_num
  rcases sunflowerPoly_root_spec (t := 4) (by omega) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2) with ⟨hρ1_pos, hρ1_zero, hρ1_lt, _⟩
  have hρ1_lt_725 : smallestPosRoot (sunflowerPoly 4 2 1) < 7 / 25 := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [← heq] at hρ1_zero; linarith
    · linarith [hρ1_lt (7 / 25) (by norm_num) hlt]
  have hth1_gt : (25 / 7 : ℝ) < thetaSun 4 2 1 := by
    unfold thetaSun growthRate
    have hinv := inv_strictAnti₀ hρ1_pos hρ1_lt_725
    norm_num at hinv
    exact hinv
  rcases ThetaSun_spec (t := 4) (c := 2) (by omega) (by omega) with
    ⟨hXne, _, _, hle_all, hXbounds⟩
  have hXeq : XSun 4 2 = {1} := by
    ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hx; have := hXbounds x hx; omega
    · rintro rfl
      rcases hXne with ⟨x', hx'⟩
      have hx'1 : x' = 1 := by have := hXbounds x' hx'; omega
      rw [← hx'1]; exact hx'
  have hTh_eq : ThetaSun 4 2 = thetaSun 4 2 1 := by
    have h1 : (1 : ℕ) ∈ XSun 4 2 := by rw [hXeq]; simp
    simpa using h1.2.symm
  have hTh_gt : (25 / 7 : ℝ) < ThetaSun 4 2 := by rw [hTh_eq]; exact hth1_gt
  refine ⟨?_, hXeq, hTh_gt⟩
  intro W hW
  rcases c2_deg_expand W hW with ⟨hd0, hd1, hd2, hd3⟩
  let e01 := W.w s01; let e02 := W.w s02; let e03 := W.w s03
  let e12 := W.w s12; let e13 := W.w s13; let e23 := W.w s23
  let t0 := W.w tri0; let t1 := W.w tri1; let t2 := W.w tri2; let t3 := W.w tri3
  let x := W.w Finset.univ
  by_cases hsun1 : x = 1 ∧ e01 = 0 ∧ e02 = 0 ∧ e03 = 0 ∧ e12 = 0 ∧ e13 = 0 ∧
      e23 = 0 ∧ t0 = 0 ∧ t1 = 0 ∧ t2 = 0 ∧ t3 = 0
  · rcases hsun1 with ⟨hx, he01, he02, he03, he12, he13, he23, ht0, ht1, ht2, ht3⟩
    have hWsun : isUniformSunflowerWeight W 1 := by
      refine ⟨hx, ?_, ?_⟩
      · intro j; fin_cases j <;> dsimp [e01, e02, e03, e12, e13, e23, t0, t1, t2, t3, x] at * <;> omega
      · intro J hJ1 hJnu
        by_cases hJ0 : J.card = 0
        · rw [Finset.card_eq_zero.mp hJ0]; exact hW.1
        · have hJ2 : 2 ≤ J.card := by omega
          have hJmem : J ∈ ({s01, s02, s03, s12, s13, s23, tri0, tri1, tri2, tri3, Finset.univ} :
              Finset (Finset (Fin 4))) := by
            rw [← shared4_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ2⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hJmem
          rcases hJmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact he01
          · exact he02
          · exact he03
          · exact he12
          · exact he13
          · exact he23
          · exact ht0
          · exact ht1
          · exact ht2
          · exact ht3
          · exact absurd rfl hJnu
    have hrate : weightGrowthRate W = ThetaSun 4 2 := by
      rw [hTh_eq]
      unfold weightGrowthRate thetaSun growthRate smallestPosRoot
      congr 2; ext z
      have hpoly := sigPoly_uniformSunflower (t := 4) (c := 2) (x := 1) (by omega) (by omega) W hWsun z
      simp only [Set.mem_ofPred_eq, hpoly]
      norm_num
    rw [hrate]
    exact ⟨le_rfl, ⟨fun _ => ⟨1, by rw [hXeq]; simp, hWsun⟩, fun _ => rfl⟩⟩
  · -- Non-(x=1-sunflower): extract strict positivity from `checkC2All_true`
    have hcheck := checkC2All_true
    unfold checkC2All at hcheck
    have h1 := (allLe_true_iff _ _).mp hcheck x (by omega)
    have h2 := (allLe_true_iff _ _).mp h1 t0 (by omega)
    have h3 := (allLe_true_iff _ _).mp h2 t1 (by omega)
    have h4 := (allLe_true_iff _ _).mp h3 t2 (by omega)
    have h5 := (allLe_true_iff _ _).mp h4 t3 (by omega)
    have h6 := (allLe_true_iff _ _).mp h5 e01 (by omega)
    have h7 := (allLe_true_iff _ _).mp h6 e02 (by omega)
    have h8 := (allLe_true_iff _ _).mp h7 e03 (by omega)
    have h9 := (allLe_true_iff _ _).mp h8 e12 (by omega)
    have h10 := (allLe_true_iff _ _).mp h9 e13 (by omega)
    have h11 := (allLe_true_iff _ _).mp h10 e23 (by omega)
    have hpos_int : (0 : ℤ) < p4ScaledC2 e01 e02 e03 e12 e13 e23 t0 t1 t2 t3 x := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h11
      rcases h11 with hbad | hgood
      · exfalso; apply hsun1
        exact ⟨hbad.1.1.1.1.1.1.1.1.1.1, hbad.1.1.1.1.1.1.1.1.1.2, hbad.1.1.1.1.1.1.1.1.2,
          hbad.1.1.1.1.1.1.1.2, hbad.1.1.1.1.1.1.2, hbad.1.1.1.1.1.2, hbad.1.1.1.1.2,
          hbad.1.1.1.2, hbad.1.1.2, hbad.1.2, hbad.2⟩
      · exact hgood
    clear hcheck h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    let WR : RealWeightProfile 4 (2 : ℝ) := W.toReal
    have hWR : WR.Valid := W.toReal_valid hW
    have hq_pos : ∀ j : Fin 4, 0 < 1 - WR.w {j} * (7 / 25 : ℝ) := by
      intro j
      have hp_le : W.w {j} ≤ 2 := by
        have hle := Finset.single_le_sum (f := fun J : Finset (Fin 4) => if j ∈ J then W.w J else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ ({j} : Finset (Fin 4)))
        simp only [Finset.mem_singleton_self, ite_true] at hle
        rw [hW.2 j] at hle
        exact hle
      have : WR.w {j} ≤ 2 := by dsimp [WR, WeightProfile.toReal]; exact_mod_cast hp_le
      nlinarith
    have hP4_pos : 0 < sigPoly WR.w (7 / 25) := by
      rw [sigPoly_t4_expand WR.w (7 / 25) (fun j => ne_of_gt (hq_pos j))]
      have hpos_real : (0 : ℝ) < (p4ScaledC2 e01 e02 e03 e12 e13 e23 t0 t1 t2 t3 x : ℝ) := by
        exact_mod_cast hpos_int
      have hscale : (25 : ℝ) ^ 4 * P4Expr WR.w (7 / 25) =
          (p4ScaledC2 e01 e02 e03 e12 e13 e23 t0 t1 t2 t3 x : ℝ) := by
        have hq0_eq : (25 : ℝ) - 7 * (W.w {0} : ℝ) =
            ((25 - 7 * (2 - (e01 + e02 + e03 + t1 + t2 + t3 + x : ℕ) : ℤ) : ℤ) : ℝ) := by
          have hsum : (W.w {0} : ℝ) + ((e01 + e02 + e03 + t1 + t2 + t3 + x : ℕ) : ℝ) = 2 := by
            exact_mod_cast (by omega : W.w {0} + (e01 + e02 + e03 + t1 + t2 + t3 + x) = 2)
          push_cast at hsum ⊢; linarith
        have hq1_eq : (25 : ℝ) - 7 * (W.w {1} : ℝ) =
            ((25 - 7 * (2 - (e01 + e12 + e13 + t0 + t2 + t3 + x : ℕ) : ℤ) : ℤ) : ℝ) := by
          have hsum : (W.w {1} : ℝ) + ((e01 + e12 + e13 + t0 + t2 + t3 + x : ℕ) : ℝ) = 2 := by
            exact_mod_cast (by omega : W.w {1} + (e01 + e12 + e13 + t0 + t2 + t3 + x) = 2)
          push_cast at hsum ⊢; linarith
        have hq2_eq : (25 : ℝ) - 7 * (W.w {2} : ℝ) =
            ((25 - 7 * (2 - (e02 + e12 + e23 + t0 + t1 + t3 + x : ℕ) : ℤ) : ℤ) : ℝ) := by
          have hsum : (W.w {2} : ℝ) + ((e02 + e12 + e23 + t0 + t1 + t3 + x : ℕ) : ℝ) = 2 := by
            exact_mod_cast (by omega : W.w {2} + (e02 + e12 + e23 + t0 + t1 + t3 + x) = 2)
          push_cast at hsum ⊢; linarith
        have hq3_eq : (25 : ℝ) - 7 * (W.w {3} : ℝ) =
            ((25 - 7 * (2 - (e03 + e13 + e23 + t0 + t1 + t2 + x : ℕ) : ℤ) : ℤ) : ℝ) := by
          have hsum : (W.w {3} : ℝ) + ((e03 + e13 + e23 + t0 + t1 + t2 + x : ℕ) : ℝ) = 2 := by
            exact_mod_cast (by omega : W.w {3} + (e03 + e13 + e23 + t0 + t1 + t2 + x) = 2)
          push_cast at hsum ⊢; linarith
        unfold P4Expr p4ScaledC2
        simp only [WR, WeightProfile.toReal, Int.cast_sub, Int.cast_add, Int.cast_mul,
          Int.cast_ofNat, Int.cast_natCast]
        have hq0' : 1 - (W.w {0} : ℝ) * (7 / 25) = ((25 : ℝ) - 7 * (W.w {0} : ℝ)) / 25 := by ring
        have hq1' : 1 - (W.w {1} : ℝ) * (7 / 25) = ((25 : ℝ) - 7 * (W.w {1} : ℝ)) / 25 := by ring
        have hq2' : 1 - (W.w {2} : ℝ) * (7 / 25) = ((25 : ℝ) - 7 * (W.w {2} : ℝ)) / 25 := by ring
        have hq3' : 1 - (W.w {3} : ℝ) * (7 / 25) = ((25 : ℝ) - 7 * (W.w {3} : ℝ)) / 25 := by ring
        rw [hq0', hq1', hq2', hq3', hq0_eq, hq1_eq, hq2_eq, hq3_eq]
        set Q0 : ℝ := ((25 - 7 * (2 - (e01 + e02 + e03 + t1 + t2 + t3 + x : ℕ) : ℤ) : ℤ) : ℝ)
        set Q1 : ℝ := ((25 - 7 * (2 - (e01 + e12 + e13 + t0 + t2 + t3 + x : ℕ) : ℤ) : ℤ) : ℝ)
        set Q2 : ℝ := ((25 - 7 * (2 - (e02 + e12 + e23 + t0 + t1 + t3 + x : ℕ) : ℤ) : ℤ) : ℝ)
        set Q3 : ℝ := ((25 - 7 * (2 - (e03 + e13 + e23 + t0 + t1 + t2 + x : ℕ) : ℤ) : ℤ) : ℝ)
        have hQ0 : (25 : ℝ) - 7 * (2 - ((e01 : ℝ) + e02 + e03 + t1 + t2 + t3 + x)) = Q0 := by
          dsimp [Q0]; push_cast; ring
        have hQ1 : (25 : ℝ) - 7 * (2 - ((e01 : ℝ) + e12 + e13 + t0 + t2 + t3 + x)) = Q1 := by
          dsimp [Q1]; push_cast; ring
        have hQ2 : (25 : ℝ) - 7 * (2 - ((e02 : ℝ) + e12 + e23 + t0 + t1 + t3 + x)) = Q2 := by
          dsimp [Q2]; push_cast; ring
        have hQ3 : (25 : ℝ) - 7 * (2 - ((e03 : ℝ) + e13 + e23 + t0 + t1 + t2 + x)) = Q3 := by
          dsimp [Q3]; push_cast; ring
        simp only [Nat.cast_add] at *
        rw [hQ0, hQ1, hQ2, hQ3]
        dsimp only [e01, e02, e03, e12, e13, e23, t0, t1, t2, t3, x]
        ring
      nlinarith
    have hZ4_pos : 0 < Z4Expr (fun J => WR.w J * (7 / 25) / ∏ j ∈ J, (1 - WR.w {j} * (7 / 25))) := by
      rw [sigPoly_t4_eq_prod_Z4 WR.w (7 / 25) (fun j => ne_of_gt (hq_pos j))] at hP4_pos
      have hprod_pos : 0 < (1 - WR.w {0} * (7 / 25)) * (1 - WR.w {1} * (7 / 25)) *
          (1 - WR.w {2} * (7 / 25)) * (1 - WR.w {3} * (7 / 25)) := by
        have h0 := hq_pos 0; have h1 := hq_pos 1; have h2 := hq_pos 2; have h3 := hq_pos 3
        positivity
      exact pos_of_mul_pos_right hP4_pos (le_of_lt hprod_pos)
    have hy_le1 : ∀ J ∈ ({s01, s02, s03, s12, s13, s23} : Finset (Finset (Fin 4))),
        WR.w J * (7 / 25) / ∏ j ∈ J, (1 - WR.w {j} * (7 / 25)) ≤ 1 := by
      intro J hJ
      have hpair : ∀ (i j : Fin 4), i ≠ j →
          WR.w {i, j} * (7 / 25) / ∏ k ∈ ({i, j} : Finset (Fin 4)), (1 - WR.w {k} * (7 / 25)) ≤ 1 := by
        intro i j hij
        rw [Finset.prod_pair hij]
        rcases edge_price_le_inv_four_sub WR hWR hij (by norm_num : (0 : ℝ) ≤ 7 / 25)
          (by norm_num : (2 : ℝ) * (7 / 25) < 1) with ⟨_, _, hle⟩
        have h25 : 1 / (4 * (1 - (2 : ℝ) * (7 / 25))) ≤ 1 := by norm_num
        exact le_trans hle h25
      simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
      rcases hJ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hpair 0 1 (by decide)
      · exact hpair 0 2 (by decide)
      · exact hpair 0 3 (by decide)
      · exact hpair 1 2 (by decide)
      · exact hpair 1 3 (by decide)
      · exact hpair 2 3 (by decide)
    have hlt_257 : weightGrowthRate W < 25 / 7 := by
      have h := (t4_pos_of_Z4_pos (by norm_num : (0 : ℝ) < 2) WR hWR (by norm_num : (0 : ℝ) < 7 / 25)
        (fun j => by linarith [hq_pos j]) hy_le1 hZ4_pos).2
      norm_num at h
      exact h
    have hstrict : weightGrowthRate W < ThetaSun 4 2 := lt_trans hlt_257 hTh_gt
    refine ⟨le_of_lt hstrict, ?_⟩
    constructor
    · intro heq; exact absurd heq (ne_of_lt hstrict)
    · rintro ⟨x', hx', hsun'⟩
      have hx'1 : x' = 1 := by rw [hXeq] at hx'; exact hx'
      rw [hx'1] at hsun'
      have h0 : ∀ J ∈ ({s01, s02, s03, s12, s13, s23, tri0, tri1, tri2, tri3} :
          Finset (Finset (Fin 4))), W.w J = 0 :=
        fun J hJ => hsun'.2.2 J (nonSun4_meta J hJ).1 (nonSun4_meta J hJ).2
      exfalso; apply hsun1
      refine ⟨hsun'.1, h0 s01 (by simp), h0 s02 (by simp), h0 s03 (by simp),
        h0 s12 (by simp), h0 s13 (by simp), h0 s23 (by simp),
        h0 tri0 (by simp), h0 tri1 (by simp), h0 tri2 (by simp), h0 tri3 (by simp)⟩

end

end ColoringChannels
