module

public import ColoringChannels.T4Regime1
public import ColoringChannels.T4Regime2Data

/-!
# Coloring Channels — Module 4: `t = 4` Regime 2 Exact Certificate & Main Theorem 1 (`ColoringChannels/T4Regime2Cert.lean`)

Completes **Main Theorem 1** (`Conjecture VII.14` for `t = 4`, ALL `c ≥ 2`, with strict uniqueness):
1. Soundness bridge for the pure-`Init` base-5 sparse integer polynomial (`SPoly`) and depth-4
   binary-tree (`Poly9 := T8 (T2 SPoly)`) kernel verifier in `ColoringChannels/T4Regime2Data.lean`.
2. Certified positivity of the 9-variable edge-eliminated lower bound `lbFreeExpr` on Regime 2
   via `remP9_margin_pos_check` (`z_hi = 267 / 500`, zero `native_decide`, zero embedded remainder).
3. Exact edge-elimination complete-the-square identity `P_4 = lb_free + (z^2 / 4) ∑ (S_m - S/3 - (α_m - ᾱ)/z)^2`
   (naming normalized triple weights `tri0_w..tri3_w`, distinct from total shared degrees `r_tot_j = c - p_j`).
4. `S_4` permutation invariance and Regime 1 + Regime 2 + `(4, 2)` stitch proving `MainTheorem1_Prop`.
-/

namespace ColoringChannels

@[expose] public section

open Finset
open Regime2Data

/-! ### 1. Base-5 Sparse Polynomial (`SPoly`) & Depth-4 `Poly9` Soundness Bridge -/

section Poly9Engine

private lemma sumDigits5Aux_zero (k : ℕ) : sumDigits5Aux k 0 = 0 := by
  cases k <;> rfl

private lemma sumDigits5Aux_add :
    ∀ (k a b : ℕ), a < 5 ^ k → b < 5 ^ k → sumDigits5Aux k a + sumDigits5Aux k b < 5 →
      a + b < 5 ^ k ∧ sumDigits5Aux k (a + b) = sumDigits5Aux k a + sumDigits5Aux k b := by
  intro k
  induction k with
  | zero =>
    intro a b ha hb _
    have ha0 : a = 0 := by simp at ha; exact ha
    have hb0 : b = 0 := by simp at hb; exact hb
    subst ha0; subst hb0; simp [sumDigits5Aux]
  | succ k ih =>
    intro a b ha hb hsd
    by_cases ha0 : a = 0
    · subst ha0; simp [sumDigits5Aux_zero, hb]
    by_cases hb0 : b = 0
    · subst hb0; simp [sumDigits5Aux_zero, ha]
    have hab : a + b ≠ 0 := by omega
    have hba : (a == 0) = false := Bool.eq_false_iff.mpr (by simpa using ha0)
    have hbb : (b == 0) = false := Bool.eq_false_iff.mpr (by simpa using hb0)
    have hbab : (a + b == 0) = false := Bool.eq_false_iff.mpr (by simpa using hab)
    simp only [sumDigits5Aux, hba, hbb, hbab, Bool.false_eq_true, ↓reduceIte] at hsd ⊢
    have hmod_lt : a % 5 + b % 5 < 5 := by omega
    have hmod : (a + b) % 5 = a % 5 + b % 5 := by omega
    have hdiv : (a + b) / 5 = a / 5 + b / 5 := by omega
    have ha' : a / 5 < 5 ^ k := by rw [pow_succ'] at ha; omega
    have hb' : b / 5 < 5 ^ k := by rw [pow_succ'] at hb; omega
    obtain ⟨hlt', hsd'⟩ := ih (a / 5) (b / 5) ha' hb' (by omega)
    constructor
    · rw [pow_succ']; omega
    · rw [hmod, hdiv, hsd']; omega

/-- Structurally recursive monomial evaluation over `fuel` base-5 digits starting at variable `idx`. -/
def evalMonom5Aux (v : ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 1
  | fuel + 1, idx, n =>
    if n == 0 then 1 else (v idx) ^ (n % 5) * evalMonom5Aux v fuel (idx + 1) (n / 5)

/-- Evaluate a 9-variable base-5 monomial at `v : ℕ → ℝ`. -/
def evalMonom5 (v : ℕ → ℝ) (m : ℕ) : ℝ :=
  evalMonom5Aux v 9 0 m

private lemma evalMonom5Aux_zero (v : ℕ → ℝ) (fuel idx : ℕ) : evalMonom5Aux v fuel idx 0 = 1 := by
  cases fuel <;> rfl

lemma evalMonom5_zero (v : ℕ → ℝ) : evalMonom5 v 0 = 1 := rfl

private lemma evalMonom5Aux_add (v : ℕ → ℝ) :
    ∀ (fuel idx a b : ℕ), a < 5 ^ fuel → b < 5 ^ fuel →
      sumDigits5Aux fuel a + sumDigits5Aux fuel b < 5 →
      evalMonom5Aux v fuel idx (a + b) =
        evalMonom5Aux v fuel idx a * evalMonom5Aux v fuel idx b := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _; simp [evalMonom5Aux]
  | succ fuel ih =>
    intro idx a b ha hb hsd
    by_cases ha0 : a = 0
    · subst ha0; simp [evalMonom5Aux_zero]
    by_cases hb0 : b = 0
    · subst hb0; simp [evalMonom5Aux_zero]
    have hab : a + b ≠ 0 := by omega
    have hba : (a == 0) = false := Bool.eq_false_iff.mpr (by simpa using ha0)
    have hbb : (b == 0) = false := Bool.eq_false_iff.mpr (by simpa using hb0)
    have hbab : (a + b == 0) = false := Bool.eq_false_iff.mpr (by simpa using hab)
    simp only [sumDigits5Aux, hba, hbb, Bool.false_eq_true, ↓reduceIte] at hsd
    simp only [evalMonom5Aux, hba, hbb, hbab, Bool.false_eq_true, ↓reduceIte]
    have hmod_lt : a % 5 + b % 5 < 5 := by omega
    have hmod : (a + b) % 5 = a % 5 + b % 5 := by omega
    have hdiv : (a + b) / 5 = a / 5 + b / 5 := by omega
    have ha' : a / 5 < 5 ^ fuel := by rw [pow_succ'] at ha; omega
    have hb' : b / 5 < 5 ^ fuel := by rw [pow_succ'] at hb; omega
    rw [hmod, hdiv, ih (idx + 1) (a / 5) (b / 5) ha' hb' (by omega), pow_add]
    ring

private lemma evalMonom5Aux_nonneg {v : ℕ → ℝ} :
    ∀ (fuel idx n : ℕ), (∀ k, idx ≤ k → k < idx + fuel → 0 ≤ v k) →
      0 ≤ evalMonom5Aux v fuel idx n := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; simp [evalMonom5Aux]
  | succ fuel ih =>
    intro idx n hv
    unfold evalMonom5Aux; split_ifs
    · norm_num
    · exact mul_nonneg (pow_nonneg (hv idx (le_refl _) (by omega)) _)
        (ih (idx + 1) (n / 5) (fun k hk1 hk2 => hv k (by omega) (by omega)))

private lemma evalMonom5Aux_le_one {v : ℕ → ℝ} :
    ∀ (fuel idx n : ℕ), (∀ k, idx ≤ k → k < idx + fuel → 0 ≤ v k ∧ v k ≤ 1) →
      evalMonom5Aux v fuel idx n ≤ 1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; simp [evalMonom5Aux]
  | succ fuel ih =>
    intro idx n hv
    unfold evalMonom5Aux; split_ifs
    · norm_num
    · have h0 := hv idx (le_refl _) (by omega)
      have h1 : (v idx) ^ (n % 5) ≤ 1 := pow_le_one₀ h0.1 h0.2
      have h2 : evalMonom5Aux v fuel (idx + 1) (n / 5) ≤ 1 :=
        ih (idx + 1) (n / 5) (fun k hk1 hk2 => hv k (by omega) (by omega))
      have h2nn : 0 ≤ evalMonom5Aux v fuel (idx + 1) (n / 5) :=
        evalMonom5Aux_nonneg fuel (idx + 1) (n / 5) (fun k hk1 hk2 => (hv k (by omega) (by omega)).1)
      nlinarith [pow_nonneg h0.1 (n % 5)]

private lemma evalMonom5Aux_pow_five (v : ℕ → ℝ) :
    ∀ (fuel idx j : ℕ), j < fuel → evalMonom5Aux v fuel idx (5 ^ j) = v (idx + j) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ hj; omega
  | succ fuel ih =>
    intro idx j hj
    cases j with
    | zero => simp [evalMonom5Aux, evalMonom5Aux_zero]
    | succ j' =>
      have hbeq : (5 ^ (j' + 1) == 0) = false := Bool.eq_false_iff.mpr (by simp)
      simp only [evalMonom5Aux, hbeq, Bool.false_eq_true, ↓reduceIte]
      have hmod : 5 ^ (j' + 1) % 5 = 0 := by rw [pow_succ]; omega
      have hdiv : 5 ^ (j' + 1) / 5 = 5 ^ j' := by
        rw [pow_succ, Nat.mul_div_cancel _ (by omega)]
      rw [hmod, hdiv, pow_zero, one_mul, ih (idx + 1) j' (by omega)]
      congr 1; omega

lemma evalMonom5_var (v : ℕ → ℝ) {j : ℕ} (hj : j < 9) : evalMonom5 v (5 ^ j) = v j := by
  have h := evalMonom5Aux_pow_five v 9 0 j hj
  simpa [evalMonom5] using h

lemma evalMonom5_add (v : ℕ → ℝ) {a b : ℕ} (ha : a < 5 ^ 9) (hb : b < 5 ^ 9)
    (hsd : sumDigits5 a + sumDigits5 b < 5) :
    evalMonom5 v (a + b) = evalMonom5 v a * evalMonom5 v b :=
  evalMonom5Aux_add v 9 0 a b ha hb hsd

/-- Evaluate a sparse polynomial at `v : ℕ → ℝ`. -/
def evalPoly (v : ℕ → ℝ) : SPoly → ℝ
  | [] => 0
  | (m, c) :: rest => (c : ℝ) * evalMonom5 v m + evalPoly v rest

/-- Total-degree & 9-variable range bound for all terms in an `SPoly`. -/
def BoundedPoly (d : ℕ) (p : SPoly) : Prop :=
  ∀ t ∈ p, t.1 < 5 ^ 9 ∧ sumDigits5 t.1 ≤ d

private lemma evalPoly_mergeAddGo (v : ℕ → ℝ) (m₁ : ℕ) (c₁ : ℤ) (p' : SPoly)
    (recP : SPoly → SPoly) (hrec : ∀ q, evalPoly v (recP q) = evalPoly v p' + evalPoly v q) :
    ∀ q : SPoly, evalPoly v (mergeAddGo m₁ c₁ p' recP q) =
      (c₁ : ℝ) * evalMonom5 v m₁ + evalPoly v p' + evalPoly v q := by
  intro q
  induction q with
  | nil => simp [mergeAddGo, evalPoly]
  | cons t q' ih =>
    rcases t with ⟨m₂, c₂⟩
    unfold mergeAddGo
    cases h1 : Nat.blt m₁ m₂
    · cases h2 : Nat.beq m₁ m₂
      · simp only [evalPoly, ih]; ring
      · have hm : m₁ = m₂ := Nat.eq_of_beq_eq_true h2
        simp only [evalPoly, hrec, hm]; push_cast; ring
    · simp only [evalPoly, hrec]; ring

lemma evalPoly_mergeAdd (v : ℕ → ℝ) (p q : SPoly) :
    evalPoly v (mergeAdd p q) = evalPoly v p + evalPoly v q := by
  induction p generalizing q with
  | nil => simp [mergeAdd, evalPoly]
  | cons t p' ih =>
    rcases t with ⟨m₁, c₁⟩
    simp only [mergeAdd, evalPoly]
    rw [evalPoly_mergeAddGo v m₁ c₁ p' (mergeAdd p') ih q]

private lemma boundedPoly_mergeAddGo {d : ℕ} {m₁ : ℕ} {c₁ : ℤ} {p' : SPoly}
    {recP : SPoly → SPoly}
    (hm₁ : m₁ < 5 ^ 9 ∧ sumDigits5 m₁ ≤ d) (hp' : BoundedPoly d p')
    (hrec : ∀ q, BoundedPoly d q → BoundedPoly d (recP q)) :
    ∀ q : SPoly, BoundedPoly d q → BoundedPoly d (mergeAddGo m₁ c₁ p' recP q) := by
  intro q hq
  induction q with
  | nil =>
    intro t ht; simp only [mergeAddGo, List.mem_cons] at ht
    rcases ht with rfl | ht; exact hm₁; exact hp' t ht
  | cons u q' ih =>
    rcases u with ⟨m₂, c₂⟩
    have hm₂ : m₂ < 5 ^ 9 ∧ sumDigits5 m₂ ≤ d := hq (m₂, c₂) (List.mem_cons_self ..)
    have hq' : BoundedPoly d q' := fun x hx => hq x (List.mem_cons_of_mem _ hx)
    intro t ht; unfold mergeAddGo at ht
    cases h1 : Nat.blt m₁ m₂ <;> rw [h1] at ht
    · cases h2 : Nat.beq m₁ m₂ <;> rw [h2] at ht
      · rcases List.mem_cons.mp ht with rfl | ht; exact hm₂; exact ih hq' t ht
      · rcases List.mem_cons.mp ht with rfl | ht; exact hm₁; exact hrec q' hq' t ht
    · rcases List.mem_cons.mp ht with rfl | ht; exact hm₁; exact hrec _ hq t ht

lemma boundedPoly_mergeAdd {d : ℕ} {p q : SPoly} (hp : BoundedPoly d p) (hq : BoundedPoly d q) :
    BoundedPoly d (mergeAdd p q) := by
  induction p generalizing q with
  | nil => simpa [mergeAdd] using hq
  | cons t p' ih =>
    rcases t with ⟨m₁, c₁⟩
    exact boundedPoly_mergeAddGo (hp (m₁, c₁) (List.mem_cons_self ..))
      (fun x hx => hp x (List.mem_cons_of_mem _ hx))
      (fun r hr => ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) hr) q hq

private lemma evalPoly_pairMerge (v : ℕ → ℝ) :
    ∀ xs : List SPoly, ((pairMerge xs).map (evalPoly v)).sum = (xs.map (evalPoly v)).sum
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
      simp only [pairMerge, List.map_cons, List.sum_cons, evalPoly_mergeAdd,
        evalPoly_pairMerge v rest]
      ring

private lemma evalPoly_mergeList (v : ℕ → ℝ) :
    ∀ xs : List SPoly, evalPoly v (mergeList xs) = (xs.map (evalPoly v)).sum
  | [] => rfl
  | x :: rest => by
      simp only [mergeList, evalPoly_mergeAdd, evalPoly_mergeList v rest,
        List.map_cons, List.sum_cons]

private lemma evalPoly_redMergeAux (v : ℕ → ℝ) :
    ∀ (fuel : ℕ) (xs : List SPoly),
      evalPoly v (redMergeAux fuel xs) = (xs.map (evalPoly v)).sum
  | 0, xs => evalPoly_mergeList v xs
  | _ + 1, [] => by simp [redMergeAux, evalPoly]
  | _ + 1, [x] => by simp [redMergeAux]
  | fuel + 1, x :: y :: rest => by
      simp only [redMergeAux]
      rw [evalPoly_redMergeAux v fuel (pairMerge (x :: y :: rest)), evalPoly_pairMerge]

lemma evalPoly_redMerge (v : ℕ → ℝ) (xs : List SPoly) :
    evalPoly v (redMerge xs) = (xs.map (evalPoly v)).sum :=
  evalPoly_redMergeAux v 6 xs

private lemma boundedPoly_pairMerge {d : ℕ} :
    ∀ xs : List SPoly, (∀ p ∈ xs, BoundedPoly d p) → ∀ p ∈ pairMerge xs, BoundedPoly d p
  | [], _, _, h => (List.not_mem_nil h).elim
  | [x], hxs, p, hp => by
      simp only [pairMerge, List.mem_singleton] at hp; subst hp
      exact hxs p (List.mem_cons_self ..)
  | x :: y :: rest, hxs, p, hp => by
      simp only [pairMerge, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact boundedPoly_mergeAdd (hxs x (List.mem_cons_self ..))
          (hxs y (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      · exact boundedPoly_pairMerge rest
          (fun q hq => hxs q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))) p hp'

private lemma boundedPoly_mergeList {d : ℕ} :
    ∀ xs : List SPoly, (∀ p ∈ xs, BoundedPoly d p) → BoundedPoly d (mergeList xs)
  | [], _ => fun _ h => (List.not_mem_nil h).elim
  | x :: rest, hxs =>
      boundedPoly_mergeAdd (hxs x (List.mem_cons_self ..))
        (boundedPoly_mergeList rest (fun q hq => hxs q (List.mem_cons_of_mem _ hq)))

private lemma boundedPoly_redMergeAux {d : ℕ} :
    ∀ (fuel : ℕ) (xs : List SPoly),
      (∀ p ∈ xs, BoundedPoly d p) → BoundedPoly d (redMergeAux fuel xs)
  | 0, xs, hxs => boundedPoly_mergeList xs hxs
  | _ + 1, [], _ => fun _ h => (List.not_mem_nil h).elim
  | _ + 1, [x], hxs => hxs x (List.mem_cons_self ..)
  | fuel + 1, x :: y :: rest, hxs =>
      boundedPoly_redMergeAux fuel (pairMerge (x :: y :: rest)) (boundedPoly_pairMerge _ hxs)

lemma boundedPoly_redMerge {d : ℕ} {xs : List SPoly} (hxs : ∀ p ∈ xs, BoundedPoly d p) :
    BoundedPoly d (redMerge xs) :=
  boundedPoly_redMergeAux 6 xs hxs

lemma evalPoly_scalePoly (v : ℕ → ℝ) (k : ℤ) (p : SPoly) :
    evalPoly v (scalePoly k p) = (k : ℝ) * evalPoly v p := by
  by_cases hk : k = 0
  · subst hk; simp [scalePoly, evalPoly]
  · have hbeq : (k == 0) = false := by simp [hk]
    simp only [scalePoly, hbeq, Bool.false_eq_true, ↓reduceIte]
    induction p with
    | nil => simp [evalPoly]
    | cons t rest ih => simp only [List.map_cons, evalPoly, ih]; push_cast; ring

lemma boundedPoly_scalePoly {d : ℕ} (k : ℤ) {p : SPoly} (hp : BoundedPoly d p) :
    BoundedPoly d (scalePoly k p) := by
  unfold scalePoly; split_ifs
  · intro _ h; exact (List.not_mem_nil h).elim
  · intro t ht; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht; exact hp s hs

lemma evalPoly_mulTerm (v : ℕ → ℝ) {d₁ d₂ : ℕ} (hd : d₁ + d₂ < 5)
    {m₀ : ℕ} (hm₀ : m₀ < 5 ^ 9 ∧ sumDigits5 m₀ ≤ d₁) (c₀ : ℤ)
    {p : SPoly} (hp : BoundedPoly d₂ p) :
    evalPoly v (mulTerm m₀ c₀ p) = (c₀ : ℝ) * evalMonom5 v m₀ * evalPoly v p := by
  by_cases hc : c₀ = 0
  · subst hc; simp [mulTerm, evalPoly]
  · have hbeq : (c₀ == 0) = false := by simp [hc]
    simp only [mulTerm, hbeq, Bool.false_eq_true, ↓reduceIte]
    induction p with
    | nil => simp [evalPoly]
    | cons t rest ih =>
      have ht := hp t (List.mem_cons_self ..)
      have hrest : BoundedPoly d₂ rest := fun x hx => hp x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, evalPoly, ih hrest]
      rw [evalMonom5_add v hm₀.1 ht.1 (by omega)]
      push_cast; ring

lemma boundedPoly_mulTerm {d₁ d₂ : ℕ} (hd : d₁ + d₂ < 5)
    {m₀ : ℕ} (hm₀ : m₀ < 5 ^ 9 ∧ sumDigits5 m₀ ≤ d₁) (c₀ : ℤ)
    {p : SPoly} (hp : BoundedPoly d₂ p) :
    BoundedPoly (d₁ + d₂) (mulTerm m₀ c₀ p) := by
  unfold mulTerm; split_ifs
  · intro _ h; exact (List.not_mem_nil h).elim
  · intro t ht; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    have hs' := hp s hs
    obtain ⟨hlt, hsum⟩ := sumDigits5Aux_add 9 m₀ s.1 hm₀.1 hs'.1
      (by have := hm₀.2; have := hs'.2; unfold sumDigits5 at *; omega)
    exact ⟨hlt, by change sumDigits5Aux 9 (m₀ + s.1) ≤ d₁ + d₂
                   have := hm₀.2; have := hs'.2; unfold sumDigits5 at *; omega⟩

lemma evalPoly_mulPoly (v : ℕ → ℝ) {d₁ d₂ : ℕ} (hd : d₁ + d₂ < 5)
    {p q : SPoly} (hp : BoundedPoly d₁ p) (hq : BoundedPoly d₂ q) :
    evalPoly v (mulPoly p q) = evalPoly v p * evalPoly v q := by
  unfold mulPoly
  rw [evalPoly_redMerge]
  induction p with
  | nil => simp [evalPoly]
  | cons t rest ih =>
    simp only [List.map_cons, List.sum_cons, evalPoly]
    rw [ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)),
      evalPoly_mulTerm v hd (hp t (List.mem_cons_self ..)) t.2 hq]
    ring

lemma boundedPoly_mulPoly {d₁ d₂ : ℕ} (hd : d₁ + d₂ < 5)
    {p q : SPoly} (hp : BoundedPoly d₁ p) (hq : BoundedPoly d₂ q) :
    BoundedPoly (d₁ + d₂) (mulPoly p q) := by
  unfold mulPoly
  refine boundedPoly_redMerge (fun r hr => ?_)
  rcases List.mem_map.mp hr with ⟨t, ht, rfl⟩
  exact boundedPoly_mulTerm hd (hp t ht) t.2 hq

def sum2R {α : Type} (f : α → ℝ) : T2 α → ℝ
  | (l, r) => f l + f r

def all2 {α : Type} (P : α → Prop) : T2 α → Prop
  | (l, r) => P l ∧ P r

def evalP9 (v : ℕ → ℝ) : Poly9 → ℝ :=
  sum2R (sum2R (sum2R (sum2R (evalPoly v))))

def BoundedP9 (d : ℕ) : Poly9 → Prop :=
  all2 (all2 (all2 (all2 (BoundedPoly d))))

private lemma sum2R_zip2 {α β γ : Type} {f : γ → ℝ} {fa : α → ℝ} {fb : β → ℝ}
    {g : α → β → γ} (hfg : ∀ a b, f (g a b) = fa a + fb b) :
    ∀ t₁ t₂, sum2R f (zip2 g t₁ t₂) = sum2R fa t₁ + sum2R fb t₂
  | (l₁, r₁), (l₂, r₂) => by simp only [zip2, sum2R, hfg]; ring

private lemma sum2R_map2 {α β : Type} {f : β → ℝ} {fa : α → ℝ} {g : α → β} {k : ℝ}
    (hfg : ∀ a, f (g a) = k * fa a) :
    ∀ t, sum2R f (map2 g t) = k * sum2R fa t
  | (l, r) => by simp only [map2, sum2R, hfg]; ring

private lemma sum2R_map2_of_all2 {α β : Type} {P : α → Prop} {f : β → ℝ} {fa : α → ℝ}
    {g : α → β} {k : ℝ} (hfg : ∀ a, P a → f (g a) = k * fa a) :
    ∀ t, all2 P t → sum2R f (map2 g t) = k * sum2R fa t
  | (l, r), ⟨hl, hr⟩ => by simp only [map2, sum2R, hfg l hl, hfg r hr]; ring

private lemma sum2R_ge_sum2 {α : Type} {m : α → ℤ} {f : α → ℝ}
    (h : ∀ a, ((m a : ℤ) : ℝ) ≤ f a) :
    ∀ t, ((sum2 m t : ℤ) : ℝ) ≤ sum2R f t
  | (l, r) => by
      simp only [sum2, sum2R, Int.cast_add]
      linarith [h l, h r]

lemma evalP9_emptyP9 (v : ℕ → ℝ) : evalP9 v emptyP9 = 0 := by
  simp [evalP9, emptyP9, e3, e2, e1, sum2R, evalPoly]

lemma boundedP9_emptyP9 (d : ℕ) : BoundedP9 d emptyP9 := by
  have hnil : BoundedPoly d [] := fun _ h => (List.not_mem_nil h).elim
  simp [BoundedP9, emptyP9, e3, e2, e1, all2, hnil]

lemma evalP9_addP9 (v : ℕ → ℝ) (a b : Poly9) :
    evalP9 v (addP9 a b) = evalP9 v a + evalP9 v b :=
  sum2R_zip2 (sum2R_zip2 (sum2R_zip2 (sum2R_zip2 (evalPoly_mergeAdd v)))) a b

lemma evalP9_scaleP9 (v : ℕ → ℝ) (k : ℤ) (a : Poly9) :
    evalP9 v (scaleP9 k a) = (k : ℝ) * evalP9 v a :=
  sum2R_map2 (sum2R_map2 (sum2R_map2 (sum2R_map2 (evalPoly_scalePoly v k)))) a

private lemma evalP9_rot8 (v : ℕ → ℝ) (t : Poly9) : evalP9 v (rot8 t) = evalP9 v t := by
  rcases t with ⟨a, b⟩; simp only [rot8, evalP9, sum2R]; ring

private lemma evalP9_rot4 (v : ℕ → ℝ) (t : Poly9) : evalP9 v (rot4 t) = evalP9 v t := by
  rcases t with ⟨⟨a, b⟩, ⟨c, d⟩⟩; simp only [rot4, evalP9, sum2R]; ring

private lemma evalP9_rot2 (v : ℕ → ℝ) (t : Poly9) : evalP9 v (rot2 t) = evalP9 v t := by
  rcases t with ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨⟨e, f⟩, ⟨g, h⟩⟩⟩; simp only [rot2, evalP9, sum2R]; ring

private lemma evalP9_rot1 (v : ℕ → ℝ) (t : Poly9) : evalP9 v (rot1 t) = evalP9 v t := by
  rcases t with ⟨⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩,
    ⟨⟨⟨a8, a9⟩, ⟨a10, a11⟩⟩, ⟨⟨a12, a13⟩, ⟨a14, a15⟩⟩⟩⟩
  simp only [rot1, evalP9, sum2R]; ring

private lemma boundedP9_rot8 {d : ℕ} {t : Poly9} (ht : BoundedP9 d t) : BoundedP9 d (rot8 t) := by
  rcases t with ⟨a, b⟩; simp only [rot8, BoundedP9, all2] at ht ⊢; exact ⟨ht.2, ht.1⟩

private lemma boundedP9_rot4 {d : ℕ} {t : Poly9} (ht : BoundedP9 d t) : BoundedP9 d (rot4 t) := by
  rcases t with ⟨⟨a, b⟩, ⟨c, d⟩⟩; simp only [rot4, BoundedP9, all2] at ht ⊢; tauto

private lemma boundedP9_rot2 {d : ℕ} {t : Poly9} (ht : BoundedP9 d t) : BoundedP9 d (rot2 t) := by
  rcases t with ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨⟨e, f⟩, ⟨g, h⟩⟩⟩; simp only [rot2, BoundedP9, all2] at ht ⊢; tauto

private lemma boundedP9_rot1 {d : ℕ} {t : Poly9} (ht : BoundedP9 d t) : BoundedP9 d (rot1 t) := by
  rcases t with ⟨⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩,
    ⟨⟨⟨a8, a9⟩, ⟨a10, a11⟩⟩, ⟨⟨a12, a13⟩, ⟨a14, a15⟩⟩⟩⟩
  simp only [rot1, BoundedP9, all2] at ht ⊢; tauto

private lemma evalP9_rotR16 (v : ℕ → ℝ) (r : ℕ) (t : Poly9) :
    evalP9 v (rotR16 r t) = evalP9 v t := by
  unfold rotR16
  dsimp only
  split_ifs <;> simp [evalP9_rot1, evalP9_rot2, evalP9_rot4, evalP9_rot8]

private lemma boundedP9_rotR16 {d : ℕ} (r : ℕ) {t : Poly9} (ht : BoundedP9 d t) :
    BoundedP9 d (rotR16 r t) := by
  unfold rotR16
  dsimp only
  split_ifs
  all_goals repeat first | exact ht | apply boundedP9_rot1 | apply boundedP9_rot2 | apply boundedP9_rot4 | apply boundedP9_rot8

lemma evalP9_mulTermP9 (v : ℕ → ℝ) {d₁ d₂ : ℕ} (hd : d₁ + d₂ < 5)
    {m₀ : ℕ} (hm₀ : m₀ < 5 ^ 9 ∧ sumDigits5 m₀ ≤ d₁) (c₀ : ℤ)
    {t : Poly9} (ht : BoundedP9 d₂ t) :
    evalP9 v (mulTermP9 m₀ c₀ t) = (c₀ : ℝ) * evalMonom5 v m₀ * evalP9 v t := by
  by_cases hc : c₀ = 0
  · subst hc; simp [mulTermP9, evalP9_emptyP9]
  · have hbeq : (c₀ == 0) = false := by simp [hc]
    simp only [mulTermP9, hbeq, Bool.false_eq_true, ↓reduceIte]
    have hrot : BoundedP9 d₂ (rotR16 m₀ t) := boundedP9_rotR16 m₀ ht
    have hmap := sum2R_map2_of_all2 (sum2R_map2_of_all2 (sum2R_map2_of_all2
      (sum2R_map2_of_all2 (fun p hp => evalPoly_mulTerm v hd hm₀ c₀ hp)))) (rotR16 m₀ t) hrot
    rw [show evalP9 v (mapP9 (mulTerm m₀ c₀) (rotR16 m₀ t)) =
      ((c₀ : ℝ) * evalMonom5 v m₀) * evalP9 v (rotR16 m₀ t) from hmap, evalP9_rotR16]

private lemma eval_ins2 (v : ℕ → ℝ) (b m : ℕ) (c : ℤ) (t : T2 SPoly) :
    sum2R (evalPoly v) (ins2 b m c t) = (c : ℝ) * evalMonom5 v m + sum2R (evalPoly v) t := by
  rcases t with ⟨l, r⟩; unfold ins2; split_ifs <;>
    simp only [sum2R, evalPoly_mergeAdd, evalPoly] <;> ring

private lemma eval_ins4 (v : ℕ → ℝ) (b m : ℕ) (c : ℤ) (t : T4 SPoly) :
    sum2R (sum2R (evalPoly v)) (ins4 b m c t) =
      (c : ℝ) * evalMonom5 v m + sum2R (sum2R (evalPoly v)) t := by
  rcases t with ⟨l, r⟩; unfold ins4; split_ifs
  · change sum2R (evalPoly v) (ins2 b m c l) + sum2R (evalPoly v) r =
      (c : ℝ) * evalMonom5 v m + (sum2R (evalPoly v) l + sum2R (evalPoly v) r)
    rw [eval_ins2]; ring
  · change sum2R (evalPoly v) l + sum2R (evalPoly v) (ins2 (b - 2) m c r) =
      (c : ℝ) * evalMonom5 v m + (sum2R (evalPoly v) l + sum2R (evalPoly v) r)
    rw [eval_ins2]; ring

private lemma eval_ins8 (v : ℕ → ℝ) (b m : ℕ) (c : ℤ) (t : T8 SPoly) :
    sum2R (sum2R (sum2R (evalPoly v))) (ins8 b m c t) =
      (c : ℝ) * evalMonom5 v m + sum2R (sum2R (sum2R (evalPoly v))) t := by
  rcases t with ⟨l, r⟩; unfold ins8; split_ifs
  · change sum2R (sum2R (evalPoly v)) (ins4 b m c l) + sum2R (sum2R (evalPoly v)) r =
      (c : ℝ) * evalMonom5 v m +
        (sum2R (sum2R (evalPoly v)) l + sum2R (sum2R (evalPoly v)) r)
    rw [eval_ins4]; ring
  · change sum2R (sum2R (evalPoly v)) l + sum2R (sum2R (evalPoly v)) (ins4 (b - 4) m c r) =
      (c : ℝ) * evalMonom5 v m +
        (sum2R (sum2R (evalPoly v)) l + sum2R (sum2R (evalPoly v)) r)
    rw [eval_ins4]; ring

private lemma eval_ins16 (v : ℕ → ℝ) (b m : ℕ) (c : ℤ) (t : Poly9) :
    evalP9 v (ins16 b m c t) = (c : ℝ) * evalMonom5 v m + evalP9 v t := by
  rcases t with ⟨l, r⟩; unfold ins16; split_ifs
  · change sum2R (sum2R (sum2R (evalPoly v))) (ins8 b m c l) +
        sum2R (sum2R (sum2R (evalPoly v))) r =
      (c : ℝ) * evalMonom5 v m +
        (sum2R (sum2R (sum2R (evalPoly v))) l + sum2R (sum2R (sum2R (evalPoly v))) r)
    rw [eval_ins8]; ring
  · change sum2R (sum2R (sum2R (evalPoly v))) l +
        sum2R (sum2R (sum2R (evalPoly v))) (ins8 (b - 8) m c r) =
      (c : ℝ) * evalMonom5 v m +
        (sum2R (sum2R (sum2R (evalPoly v))) l + sum2R (sum2R (sum2R (evalPoly v))) r)
    rw [eval_ins8]; ring

private lemma bounded_ins2 {d : ℕ} (b : ℕ) {m : ℕ} (hm : m < 5 ^ 9 ∧ sumDigits5 m ≤ d) (c : ℤ)
    {t : T2 SPoly} (ht : all2 (BoundedPoly d) t) : all2 (BoundedPoly d) (ins2 b m c t) := by
  have h1 : BoundedPoly d [(m, c)] := fun x hx => by
    simp only [List.mem_singleton] at hx; subst hx; exact hm
  rcases t with ⟨l, r⟩; unfold ins2; split_ifs <;>
    exact ⟨by first | exact boundedPoly_mergeAdd h1 ht.1 | exact ht.1,
           by first | exact boundedPoly_mergeAdd h1 ht.2 | exact ht.2⟩

private lemma bounded_ins4 {d : ℕ} (b : ℕ) {m : ℕ} (hm : m < 5 ^ 9 ∧ sumDigits5 m ≤ d) (c : ℤ)
    {t : T4 SPoly} (ht : all2 (all2 (BoundedPoly d)) t) :
    all2 (all2 (BoundedPoly d)) (ins4 b m c t) := by
  rcases t with ⟨l, r⟩; unfold ins4; split_ifs
  · exact ⟨bounded_ins2 b hm c ht.1, ht.2⟩
  · exact ⟨ht.1, bounded_ins2 (b - 2) hm c ht.2⟩

private lemma bounded_ins8 {d : ℕ} (b : ℕ) {m : ℕ} (hm : m < 5 ^ 9 ∧ sumDigits5 m ≤ d) (c : ℤ)
    {t : T8 SPoly} (ht : all2 (all2 (all2 (BoundedPoly d))) t) :
    all2 (all2 (all2 (BoundedPoly d))) (ins8 b m c t) := by
  rcases t with ⟨l, r⟩; unfold ins8; split_ifs
  · exact ⟨bounded_ins4 b hm c ht.1, ht.2⟩
  · exact ⟨ht.1, bounded_ins4 (b - 4) hm c ht.2⟩

private lemma bounded_ins16 {d : ℕ} (b : ℕ) {m : ℕ} (hm : m < 5 ^ 9 ∧ sumDigits5 m ≤ d) (c : ℤ)
    {t : Poly9} (ht : BoundedP9 d t) : BoundedP9 d (ins16 b m c t) := by
  rcases t with ⟨l, r⟩; unfold ins16; split_ifs
  · exact ⟨bounded_ins8 b hm c ht.1, ht.2⟩
  · exact ⟨ht.1, bounded_ins8 (b - 8) hm c ht.2⟩

private lemma evalP9_ofSPoly_foldl (v : ℕ → ℝ) (p : SPoly) (acc : Poly9) :
    evalP9 v (p.foldl (fun a term => ins16 (term.1 % 16) term.1 term.2 a) acc) =
      evalP9 v acc + evalPoly v p := by
  induction p generalizing acc with
  | nil => simp [evalPoly]
  | cons term rest ih =>
    simp only [List.foldl_cons, evalPoly, ih, eval_ins16]; ring

lemma evalP9_ofSPoly (v : ℕ → ℝ) (p : SPoly) :
    evalP9 v (ofSPoly p) = evalPoly v p := by
  simpa [ofSPoly, evalP9_emptyP9] using evalP9_ofSPoly_foldl v p emptyP9

private lemma boundedP9_ofSPoly_foldl {d : ℕ} {p : SPoly} (hp : BoundedPoly d p)
    {acc : Poly9} (hacc : BoundedP9 d acc) :
    BoundedP9 d (p.foldl (fun a term => ins16 (term.1 % 16) term.1 term.2 a) acc) := by
  induction p generalizing acc with
  | nil => exact hacc
  | cons term rest ih =>
    simp only [List.foldl_cons]
    exact ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
      (bounded_ins16 (term.1 % 16) (hp term (List.mem_cons_self ..)) term.2 hacc)

lemma boundedP9_ofSPoly {d : ℕ} {p : SPoly} (hp : BoundedPoly d p) :
    BoundedP9 d (ofSPoly p) :=
  boundedP9_ofSPoly_foldl hp (boundedP9_emptyP9 d)

private lemma evalP9_pairAddP9 (v : ℕ → ℝ) :
    ∀ xs : List Poly9, ((pairAddP9 xs).map (evalP9 v)).sum = (xs.map (evalP9 v)).sum
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
      simp only [pairAddP9, List.map_cons, List.sum_cons, evalP9_addP9,
        evalP9_pairAddP9 v rest]
      ring

private lemma evalP9_addP9List (v : ℕ → ℝ) :
    ∀ xs : List Poly9, evalP9 v (addP9List xs) = (xs.map (evalP9 v)).sum
  | [] => by simp [addP9List, evalP9_emptyP9]
  | x :: rest => by
      simp only [addP9List, evalP9_addP9, evalP9_addP9List v rest,
        List.map_cons, List.sum_cons]

private lemma evalP9_redP9Aux (v : ℕ → ℝ) :
    ∀ (fuel : ℕ) (xs : List Poly9),
      evalP9 v (redP9Aux fuel xs) = (xs.map (evalP9 v)).sum
  | 0, xs => evalP9_addP9List v xs
  | _ + 1, [] => by simp [redP9Aux, evalP9_emptyP9]
  | _ + 1, [x] => by simp [redP9Aux]
  | fuel + 1, x :: y :: rest => by
      simp only [redP9Aux]
      rw [evalP9_redP9Aux v fuel (pairAddP9 (x :: y :: rest)), evalP9_pairAddP9]

lemma evalP9_redP9 (v : ℕ → ℝ) (xs : List Poly9) :
    evalP9 v (redP9 xs) = (xs.map (evalP9 v)).sum :=
  evalP9_redP9Aux v 7 xs

lemma evalP9_mulSP9 (v : ℕ → ℝ) {d₁ d₂ : ℕ} (hd : d₁ + d₂ < 5)
    {p : SPoly} {t : Poly9} (hp : BoundedPoly d₁ p) (ht : BoundedP9 d₂ t) :
    evalP9 v (mulSP9 p t) = evalPoly v p * evalP9 v t := by
  unfold mulSP9
  rw [evalP9_redP9]
  induction p with
  | nil => simp [evalPoly]
  | cons term rest ih =>
    simp only [List.map_cons, List.sum_cons, evalPoly]
    rw [ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)),
      evalP9_mulTermP9 v hd (hp term (List.mem_cons_self ..)) term.2 ht]
    ring

private lemma evalPoly_ge_margin_leaf {v : ℕ → ℝ} (hv : ∀ k < 9, 0 ≤ v k ∧ v k ≤ 1) :
    ∀ p : SPoly, ((marginLeaf p : ℤ) : ℝ) ≤ evalPoly v p
  | [] => by simp [marginLeaf, evalPoly]
  | (m, c) :: rest => by
    have ih := evalPoly_ge_margin_leaf hv rest
    have hm0 : 0 ≤ evalMonom5 v m :=
      evalMonom5Aux_nonneg 9 0 m (fun k _ hk => (hv k hk).1)
    have hm1 : evalMonom5 v m ≤ 1 :=
      evalMonom5Aux_le_one 9 0 m (fun k _ hk => hv k hk)
    simp only [marginLeaf, evalPoly]
    by_cases hm : m = 0
    · subst hm
      simp only [beq_self_eq_true, ↓reduceIte, evalMonom5_zero]
      push_cast at ih ⊢; linarith
    · have hbeq : (m == 0) = false := by simp [hm]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      by_cases hc : c < 0
      · simp only [hc, ↓reduceIte]
        have hcR : (c : ℝ) < 0 := by exact_mod_cast hc
        push_cast at ih ⊢; nlinarith
      · simp only [hc, ↓reduceIte]
        have hcR : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (not_lt.mp hc)
        push_cast at ih ⊢; nlinarith

lemma evalP9_ge_margin {v : ℕ → ℝ} (hv : ∀ k < 9, 0 ≤ v k ∧ v k ≤ 1) (t : Poly9) :
    ((marginP9 t : ℤ) : ℝ) ≤ evalP9 v t :=
  sum2R_ge_sum2 (sum2R_ge_sum2 (sum2R_ge_sum2 (sum2R_ge_sum2 (evalPoly_ge_margin_leaf hv)))) t

end Poly9Engine

/-! ### 2. Soundness Bridge, Exact Edge-Elimination Identity & Regime 2 Strict Proof -/

section Regime2Soundness

private lemma evalMonom5_1 (v : ℕ → ℝ) : evalMonom5 v 1 = v 0 := by
  simpa using evalMonom5_var v (j := 0) (by omega)
private lemma evalMonom5_5 (v : ℕ → ℝ) : evalMonom5 v 5 = v 1 := by
  simpa using evalMonom5_var v (j := 1) (by omega)
private lemma evalMonom5_25 (v : ℕ → ℝ) : evalMonom5 v 25 = v 2 := by
  simpa using evalMonom5_var v (j := 2) (by omega)
private lemma evalMonom5_125 (v : ℕ → ℝ) : evalMonom5 v 125 = v 3 := by
  simpa using evalMonom5_var v (j := 3) (by omega)
private lemma evalMonom5_625 (v : ℕ → ℝ) : evalMonom5 v 625 = v 4 := by
  simpa using evalMonom5_var v (j := 4) (by omega)
private lemma evalMonom5_3125 (v : ℕ → ℝ) : evalMonom5 v 3125 = v 5 := by
  simpa using evalMonom5_var v (j := 5) (by omega)
private lemma evalMonom5_15625 (v : ℕ → ℝ) : evalMonom5 v 15625 = v 6 := by
  simpa using evalMonom5_var v (j := 6) (by omega)
private lemma evalMonom5_78125 (v : ℕ → ℝ) : evalMonom5 v 78125 = v 7 := by
  simpa using evalMonom5_var v (j := 7) (by omega)
private lemma evalMonom5_390625 (v : ℕ → ℝ) : evalMonom5 v 390625 = v 8 := by
  simpa using evalMonom5_var v (j := 8) (by omega)

private lemma boundedPoly_of_check {d : ℕ} {p : SPoly} (h : checkBoundedPoly d p = true) :
    BoundedPoly d p := by
  intro t ht
  simp only [checkBoundedPoly, List.all_eq_true, decide_eq_true_eq] at h
  exact h t ht

private lemma boundedPoly_formPoly (idx : ℕ) : BoundedPoly 1 (formPoly idx) := by
  by_cases hlt : idx < 19
  · have hall := formPoly_bounded_check
    simp only [List.all_eq_true, List.mem_range] at hall
    exact boundedPoly_of_check (hall idx hlt)
  · have hemp : formPoly idx = [] := by
      rcases idx with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;>
        first | omega | rfl
    rw [hemp]; intro _ h; exact (List.not_mem_nil h).elim

private lemma formMonoCode_spec {f : ℕ} (hf0 : f ≠ 0) (hf10 : f < 10) :
    formPoly f = [(formMonoCode f, 1)] ∧ formMonoCode f < 5 ^ 9 ∧ sumDigits5 (formMonoCode f) ≤ 1 := by
  rcases f with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;>
    first | omega | exact ⟨rfl, by decide, by decide⟩

private lemma boundedPoly_mulByFormLeft {d : ℕ} (hd : 1 + d < 5) (f : ℕ) {p : SPoly}
    (hp : BoundedPoly d p) : BoundedPoly (1 + d) (mulByFormLeft f p) := by
  unfold mulByFormLeft
  by_cases hf0 : f = 0
  · subst hf0
    simp only [beq_self_eq_true, ↓reduceIte]
    exact fun t ht => ⟨(hp t ht).1, by have := (hp t ht).2; omega⟩
  · have hbeq : (f == 0) = false := by simp [hf0]
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    by_cases hf10 : f < 10
    · simp only [hf10, ↓reduceIte]
      obtain ⟨_, hm_lt, hm_sd⟩ := formMonoCode_spec hf0 hf10
      intro t ht
      rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
      have hs' := hp s hs
      obtain ⟨hlt, hsum⟩ := sumDigits5Aux_add 9 (formMonoCode f) s.1 hm_lt hs'.1
        (by unfold sumDigits5 at hm_sd hs'; omega)
      exact ⟨hlt, by change sumDigits5Aux 9 (formMonoCode f + s.1) ≤ 1 + d
                     unfold sumDigits5 at hm_sd hs'; omega⟩
    · simp only [hf10, ↓reduceIte]
      exact boundedPoly_mulPoly hd (boundedPoly_formPoly f) hp

private lemma evalPoly_map_add_monom (v : ℕ → ℝ) {d₁ d₂ : ℕ} (hd : d₁ + d₂ < 5)
    {m₀ : ℕ} (hm₀ : m₀ < 5 ^ 9 ∧ sumDigits5 m₀ ≤ d₁) {p : SPoly} (hp : BoundedPoly d₂ p) :
    evalPoly v (p.map (fun t => (m₀ + t.1, t.2))) = evalMonom5 v m₀ * evalPoly v p := by
  induction p with
  | nil => simp [evalPoly]
  | cons t rest ih =>
    have ht := hp t (List.mem_cons_self ..)
    have hrest : BoundedPoly d₂ rest := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, evalPoly, ih hrest]
    rw [evalMonom5_add v hm₀.1 ht.1 (by omega)]
    ring

private lemma evalPoly_mulByFormLeft (v : ℕ → ℝ) {d : ℕ} (hd : 1 + d < 5) (f : ℕ)
    {p : SPoly} (hp : BoundedPoly d p) :
    evalPoly v (mulByFormLeft f p) = evalPoly v (formPoly f) * evalPoly v p := by
  unfold mulByFormLeft
  by_cases hf0 : f = 0
  · subst hf0
    simp only [beq_self_eq_true, ↓reduceIte, formPoly, evalPoly, evalMonom5_zero, Int.cast_one]
    ring
  · have hbeq : (f == 0) = false := by simp [hf0]
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    by_cases hf10 : f < 10
    · simp only [hf10, ↓reduceIte]
      obtain ⟨hfp, hm_lt, hm_sd⟩ := formMonoCode_spec hf0 hf10
      rw [hfp, evalPoly_map_add_monom v hd ⟨hm_lt, hm_sd⟩ hp]
      simp only [evalPoly, Int.cast_one]; ring
    · simp only [hf10, ↓reduceIte]
      exact evalPoly_mulPoly v hd (boundedPoly_formPoly f) hp

private lemma boundedPoly_evalL4 (l4 : List (ℕ × ℤ)) : BoundedPoly 1 (evalL4 l4) := by
  unfold evalL4
  refine boundedPoly_redMerge (fun r hr => ?_)
  rcases List.mem_map.mp hr with ⟨p, _, rfl⟩
  exact boundedPoly_scalePoly p.2 (boundedPoly_formPoly p.1)

private lemma boundedPoly_evalL3 (l3 : List (ℕ × List (ℕ × ℤ))) : BoundedPoly 2 (evalL3 l3) := by
  unfold evalL3
  refine boundedPoly_redMerge (fun r hr => ?_)
  rcases List.mem_map.mp hr with ⟨p, _, rfl⟩
  exact boundedPoly_mulByFormLeft (by omega) p.1 (boundedPoly_evalL4 p.2)

private lemma boundedPoly_evalL2 (l2 : List (ℕ × List (ℕ × List (ℕ × ℤ)))) :
    BoundedPoly 3 (evalL2 l2) := by
  unfold evalL2
  refine boundedPoly_redMerge (fun r hr => ?_)
  rcases List.mem_map.mp hr with ⟨p, _, rfl⟩
  exact boundedPoly_mulByFormLeft (by omega) p.1 (boundedPoly_evalL3 p.2)

private lemma evalPoly_formPoly_nonneg {v : ℕ → ℝ}
    (hv : ∀ k < 9, 0 ≤ v k)
    (hp0 : 0 ≤ 1 - v 0 - v 5 - v 6 - v 7 - v 8)
    (hp1 : 0 ≤ 1 - v 1 - v 4 - v 6 - v 7 - v 8)
    (hp2 : 0 ≤ 1 - v 2 - v 4 - v 5 - v 7 - v 8)
    (hp3 : 0 ≤ 1 - v 3 - v 4 - v 5 - v 6 - v 8)
    (hd0 : 0 ≤ -v 0 + v 1 + v 2 + v 3)
    (hd1 : 0 ≤ v 0 - v 1 + v 2 + v 3)
    (hd2 : 0 ≤ v 0 + v 1 - v 2 + v 3)
    (hd3 : 0 ≤ v 0 + v 1 + v 2 - v 3)
    (hh0 : 0 ≤ -1 + 2 * v 0 + 2 * v 5 + 2 * v 6 + 2 * v 7 + 2 * v 8) :
    ∀ idx : ℕ, 0 ≤ evalPoly v (formPoly idx) := by
  intro idx
  rcases idx with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;>
    simp only [formPoly, evalPoly, evalMonom5_zero, evalMonom5_1, evalMonom5_5, evalMonom5_25,
      evalMonom5_125, evalMonom5_625, evalMonom5_3125, evalMonom5_15625, evalMonom5_78125,
      evalMonom5_390625, Int.cast_one, Int.cast_neg, Int.cast_ofNat]
  · norm_num
  · linarith [hv 0 (by omega)]
  · linarith [hv 1 (by omega)]
  · linarith [hv 2 (by omega)]
  · linarith [hv 3 (by omega)]
  · linarith [hv 4 (by omega)]
  · linarith [hv 5 (by omega)]
  · linarith [hv 6 (by omega)]
  · linarith [hv 7 (by omega)]
  · linarith [hv 8 (by omega)]
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · norm_num

private lemma evalPoly_evalL4_nonneg {v : ℕ → ℝ} (hf : ∀ i, 0 ≤ evalPoly v (formPoly i))
    (l4 : List (ℕ × ℤ)) (h : checkL4Nonneg l4 = true) : 0 ≤ evalPoly v (evalL4 l4) := by
  unfold evalL4
  rw [evalPoly_redMerge]
  refine List.sum_nonneg (fun x hx => ?_)
  rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
  rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
  simp only [checkL4Nonneg, List.all_eq_true, decide_eq_true_eq] at h
  rw [evalPoly_scalePoly]
  have hc : (0 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast h p hp
  exact mul_nonneg hc (hf p.1)

private lemma evalPoly_evalL3_nonneg {v : ℕ → ℝ} (hf : ∀ i, 0 ≤ evalPoly v (formPoly i))
    (l3 : List (ℕ × List (ℕ × ℤ))) (h : checkL3Nonneg l3 = true) :
    0 ≤ evalPoly v (evalL3 l3) := by
  unfold evalL3
  rw [evalPoly_redMerge]
  refine List.sum_nonneg (fun x hx => ?_)
  rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
  rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
  simp only [checkL3Nonneg, List.all_eq_true] at h
  rw [evalPoly_mulByFormLeft v (by omega) p.1 (boundedPoly_evalL4 p.2)]
  exact mul_nonneg (hf p.1) (evalPoly_evalL4_nonneg hf p.2 (h p hp))

private lemma evalPoly_evalL2_nonneg {v : ℕ → ℝ} (hf : ∀ i, 0 ≤ evalPoly v (formPoly i))
    (l2 : List (ℕ × List (ℕ × List (ℕ × ℤ)))) (h : checkL2Nonneg l2 = true) :
    0 ≤ evalPoly v (evalL2 l2) := by
  unfold evalL2
  rw [evalPoly_redMerge]
  refine List.sum_nonneg (fun x hx => ?_)
  rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
  rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
  simp only [checkL2Nonneg, List.all_eq_true] at h
  rw [evalPoly_mulByFormLeft v (by omega) p.1 (boundedPoly_evalL3 p.2)]
  exact mul_nonneg (hf p.1) (evalPoly_evalL3_nonneg hf p.2 (h p hp))

private lemma evalP9_evalL1One_nonneg {v : ℕ → ℝ} (hf : ∀ i, 0 ≤ evalPoly v (formPoly i))
    (f0 : ℕ) (l2 : List (ℕ × List (ℕ × List (ℕ × ℤ)))) (h : checkL2Nonneg l2 = true) :
    0 ≤ evalP9 v (evalL1One f0 l2) := by
  have hl2_nn : 0 ≤ evalPoly v (evalL2 l2) := evalPoly_evalL2_nonneg hf l2 h
  have hl2_bd : BoundedPoly 3 (evalL2 l2) := boundedPoly_evalL2 l2
  unfold evalL1One
  by_cases hf0 : f0 = 0
  · subst hf0
    simp only [beq_self_eq_true, ↓reduceIte, evalP9_ofSPoly]
    exact hl2_nn
  · have hbeq : (f0 == 0) = false := by simp [hf0]
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    by_cases hf10 : f0 < 10
    · simp only [hf10, ↓reduceIte]
      obtain ⟨hfp, hm_lt, hm_sd⟩ := formMonoCode_spec hf0 hf10
      rw [evalP9_mulTermP9 v (d₁ := 1) (d₂ := 3) (by omega) ⟨hm_lt, hm_sd⟩ 1
        (boundedP9_ofSPoly hl2_bd), evalP9_ofSPoly]
      have hff : evalPoly v (formPoly f0) = (1 : ℤ) * evalMonom5 v (formMonoCode f0) := by
        rw [hfp]; simp [evalPoly]
      rw [← hff]
      exact mul_nonneg (hf f0) hl2_nn
    · simp only [hf10, ↓reduceIte]
      rw [evalP9_mulSP9 v (by omega) (boundedPoly_formPoly f0) (boundedP9_ofSPoly hl2_bd),
        evalP9_ofSPoly]
      exact mul_nonneg (hf f0) hl2_nn

private lemma evalP9_handP9_nonneg {v : ℕ → ℝ}
    (hf : ∀ i, 0 ≤ evalPoly v (formPoly i)) :
    0 ≤ evalP9 v handP9 := by
  unfold handP9
  rw [evalP9_redP9]
  refine List.sum_nonneg (fun x hx => ?_)
  rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
  rcases List.mem_map.mp ht with ⟨p, hp, rfl⟩
  have h1 := handelmanData_nonneg_check
  simp only [checkL1Nonneg, List.all_eq_true] at h1
  exact evalP9_evalL1One_nonneg hf p.1 p.2 (h1 p hp)

private lemma boundedPoly_qPoly (j : ℕ) : BoundedPoly 1 (qPoly j) := by
  unfold qPoly
  exact boundedPoly_mergeAdd
    (boundedPoly_of_check (d := 1) (p := [(0, 500)]) (by rfl))
    (boundedPoly_scalePoly (-267) (boundedPoly_formPoly (10 + j)))

private lemma mem_ofSPoly_eq_snd :
    ∀ l : List (SPoly × Poly9),
      l.map (fun p => ofSPoly p.1) = l.map Prod.snd →
      ∀ p ∈ l, ofSPoly p.1 = p.2
  | [], _, _, h => (List.not_mem_nil h).elim
  | a :: rest, hmap, p, hp => by
      simp only [List.map_cons, List.cons.injEq] at hmap
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hmap.1
      · exact mem_ofSPoly_eq_snd rest hmap.2 p hp'

private lemma evalP9_sosP9_nonneg (v : ℕ → ℝ) : 0 ≤ evalP9 v sosP9 := by
  unfold sosP9
  rw [evalP9_redP9]
  refine List.sum_nonneg (fun x hx => ?_)
  rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
  rcases List.mem_map.mp ht with ⟨p, hp_mem, rfl⟩
  have hchk := sosWTreeList_bounded_check
  simp only [List.all_eq_true] at hchk
  have hw := boundedPoly_of_check (hchk p hp_mem)
  have heq : ofSPoly p.1 = p.2 := mem_ofSPoly_eq_snd sosWTreeList sosWTreeList_eq_check p hp_mem
  rw [← heq, evalP9_mulSP9 v (by omega) hw (boundedP9_ofSPoly hw), evalP9_ofSPoly]
  exact mul_self_nonneg _

/-- Exact 9-variable edge-eliminated lower bound `lb_free(s, tri_w, x; 267/500)`. -/
noncomputable def lbFreeExpr (v : ℕ → ℝ) : ℝ :=
  let s0 := v 0; let s1 := v 1; let s2 := v 2; let s3 := v 3
  let tri0_w := v 4; let tri1_w := v 5; let tri2_w := v 6; let tri3_w := v 7; let x := v 8
  let p0 := 1 - s0 - tri1_w - tri2_w - tri3_w - x
  let p1 := 1 - s1 - tri0_w - tri2_w - tri3_w - x
  let p2 := 1 - s2 - tri0_w - tri1_w - tri3_w - x
  let p3 := 1 - s3 - tri0_w - tri1_w - tri2_w - x
  let z : ℝ := 267 / 500
  let q0 := 1 - z * p0; let q1 := 1 - z * p1; let q2 := 1 - z * p2; let q3 := 1 - z * p3
  let S := (s0 + s1 + s2 + s3) / 2
  let D1 := (s0 + s1 - s2 - s3) / 2
  let D2 := (s0 + s2 - s1 - s3) / 2
  let D3 := (s0 + s3 - s1 - s2) / 2
  let a1 := q2 * q3 + q0 * q1; let a2 := q1 * q3 + q0 * q2; let a3 := q1 * q2 + q0 * q3
  let abar := (a1 + a2 + a3) / 3
  let b1 := q2 * q3 - q0 * q1; let b2 := q1 * q3 - q0 * q2; let b3 := q1 * q2 - q0 * q3
  q0 * q1 * q2 * q3 - z * (tri0_w * q0 + tri1_w * q1 + tri2_w * q2 + tri3_w * q3 + x) -
    (z / 2) * (b1 * D1 + b2 * D2 + b3 * D3) -
    (z ^ 2 / 4) * (D1 ^ 2 + D2 ^ 2 + D3 ^ 2) +
    (z ^ 2 / 12) * S ^ 2 - (z / 2) * abar * S -
    (1 / 4) * ((a1 - abar) ^ 2 + (a2 - abar) ^ 2 + (a3 - abar) ^ 2)

private lemma boundedPoly_diffP (i j : ℕ) : BoundedPoly 1 (diffP i j) :=
  boundedPoly_mergeAdd (boundedPoly_formPoly (10 + i))
    (boundedPoly_scalePoly (-1) (boundedPoly_formPoly (10 + j)))

private lemma evalPoly_form10 (v : ℕ → ℝ) :
    evalPoly v (formPoly 10) = 1 - v 0 - v 5 - v 6 - v 7 - v 8 := by
  simp only [formPoly, evalPoly, evalMonom5_zero, evalMonom5_1, evalMonom5_3125,
    evalMonom5_15625, evalMonom5_78125, evalMonom5_390625, Int.cast_one, Int.cast_neg]
  ring

private lemma evalPoly_form11 (v : ℕ → ℝ) :
    evalPoly v (formPoly 11) = 1 - v 1 - v 4 - v 6 - v 7 - v 8 := by
  simp only [formPoly, evalPoly, evalMonom5_zero, evalMonom5_5, evalMonom5_625,
    evalMonom5_15625, evalMonom5_78125, evalMonom5_390625, Int.cast_one, Int.cast_neg]
  ring

private lemma evalPoly_form12 (v : ℕ → ℝ) :
    evalPoly v (formPoly 12) = 1 - v 2 - v 4 - v 5 - v 7 - v 8 := by
  simp only [formPoly, evalPoly, evalMonom5_zero, evalMonom5_25, evalMonom5_625,
    evalMonom5_3125, evalMonom5_78125, evalMonom5_390625, Int.cast_one, Int.cast_neg]
  ring

private lemma evalPoly_form13 (v : ℕ → ℝ) :
    evalPoly v (formPoly 13) = 1 - v 3 - v 4 - v 5 - v 6 - v 8 := by
  simp only [formPoly, evalPoly, evalMonom5_zero, evalMonom5_125, evalMonom5_625,
    evalMonom5_3125, evalMonom5_15625, evalMonom5_390625, Int.cast_one, Int.cast_neg]
  ring

private lemma evalPoly_qPoly (v : ℕ → ℝ) (j : ℕ) :
    evalPoly v (qPoly j) = 500 - 267 * evalPoly v (formPoly (10 + j)) := by
  unfold qPoly
  rw [evalPoly_mergeAdd, evalPoly_scalePoly]
  simp only [evalPoly, evalMonom5_zero, Int.cast_ofNat, Int.cast_neg]
  ring

private lemma evalPoly_diffP (v : ℕ → ℝ) (i j : ℕ) :
    evalPoly v (diffP i j) = evalPoly v (formPoly (10 + i)) - evalPoly v (formPoly (10 + j)) := by
  unfold diffP
  rw [evalPoly_mergeAdd, evalPoly_scalePoly]
  simp only [Int.cast_neg, Int.cast_one]
  ring

private lemma evalP9_lb4P9_eq (v : ℕ → ℝ) :
    evalP9 v lb4P9 = (4 * 500 ^ 4 : ℝ) * lbFreeExpr v := by
  have htwoS : BoundedPoly 1 [(1, 1), (5, 1), (25, 1), (125, 1)] :=
    boundedPoly_of_check (by rfl)
  have htwoD1 : BoundedPoly 1 [(1, 1), (5, 1), (25, -1), (125, -1)] :=
    boundedPoly_of_check (by rfl)
  have htwoD2 : BoundedPoly 1 [(1, 1), (5, -1), (25, 1), (125, -1)] :=
    boundedPoly_of_check (by rfl)
  have htwoD3 : BoundedPoly 1 [(1, 1), (5, -1), (25, -1), (125, 1)] :=
    boundedPoly_of_check (by rfl)
  have hq0 := boundedPoly_qPoly 0; have hq1 := boundedPoly_qPoly 1
  have hq2 := boundedPoly_qPoly 2; have hq3 := boundedPoly_qPoly 3
  have hq01 := boundedPoly_mulPoly (by omega) hq0 hq1
  have hq02 := boundedPoly_mulPoly (by omega) hq0 hq2
  have hq03 := boundedPoly_mulPoly (by omega) hq0 hq3
  have hq12 := boundedPoly_mulPoly (by omega) hq1 hq2
  have hq13 := boundedPoly_mulPoly (by omega) hq1 hq3
  have hq23 := boundedPoly_mulPoly (by omega) hq2 hq3
  have hb1 := boundedPoly_mergeAdd hq23 (boundedPoly_scalePoly (-1) hq01)
  have hb2 := boundedPoly_mergeAdd hq13 (boundedPoly_scalePoly (-1) hq02)
  have hb3 := boundedPoly_mergeAdd hq12 (boundedPoly_scalePoly (-1) hq03)
  have hasum := boundedPoly_mergeAdd (boundedPoly_mergeAdd (boundedPoly_mergeAdd hq23 hq01)
    (boundedPoly_mergeAdd hq13 hq02)) (boundedPoly_mergeAdd hq12 hq03)
  have hd30 := boundedPoly_mulPoly (by omega) (boundedPoly_diffP 3 0) (boundedPoly_diffP 3 0)
  have hd21 := boundedPoly_mulPoly (by omega) (boundedPoly_diffP 2 1) (boundedPoly_diffP 2 1)
  have hd10 := boundedPoly_mulPoly (by omega) (boundedPoly_diffP 1 0) (boundedPoly_diffP 1 0)
  have hd32 := boundedPoly_mulPoly (by omega) (boundedPoly_diffP 3 2) (boundedPoly_diffP 3 2)
  have hd20 := boundedPoly_mulPoly (by omega) (boundedPoly_diffP 2 0) (boundedPoly_diffP 2 0)
  have hd13 := boundedPoly_mulPoly (by omega) (boundedPoly_diffP 1 3) (boundedPoly_diffP 1 3)
  have hrQ_ev : evalPoly v (mergeAdd (mergeAdd (mulTerm 625 1 (qPoly 0)) (mulTerm 3125 1 (qPoly 1)))
      (mergeAdd (mulTerm 15625 1 (qPoly 2)) (mulTerm 78125 1 (qPoly 3)))) =
      v 4 * evalPoly v (qPoly 0) + v 5 * evalPoly v (qPoly 1) +
        v 6 * evalPoly v (qPoly 2) + v 7 * evalPoly v (qPoly 3) := by
    rw [evalPoly_mergeAdd, evalPoly_mergeAdd, evalPoly_mergeAdd,
      evalPoly_mulTerm v (d₁ := 1) (d₂ := 1) (by omega) (m₀ := 625) (by decide) 1 hq0,
      evalPoly_mulTerm v (d₁ := 1) (d₂ := 1) (by omega) (m₀ := 3125) (by decide) 1 hq1,
      evalPoly_mulTerm v (d₁ := 1) (d₂ := 1) (by omega) (m₀ := 15625) (by decide) 1 hq2,
      evalPoly_mulTerm v (d₁ := 1) (d₂ := 1) (by omega) (m₀ := 78125) (by decide) 1 hq3,
      evalMonom5_625, evalMonom5_3125, evalMonom5_15625, evalMonom5_78125]
    simp only [Int.cast_one, one_mul]
    ring
  have htwoS_ev : evalPoly v [(1, 1), (5, 1), (25, 1), (125, 1)] = v 0 + v 1 + v 2 + v 3 := by
    simp only [evalPoly, evalMonom5_1, evalMonom5_5, evalMonom5_25, evalMonom5_125, Int.cast_one]; ring
  have htwoD1_ev : evalPoly v [(1, 1), (5, 1), (25, -1), (125, -1)] = v 0 + v 1 - v 2 - v 3 := by
    simp only [evalPoly, evalMonom5_1, evalMonom5_5, evalMonom5_25, evalMonom5_125,
      Int.cast_one, Int.cast_neg]; ring
  have htwoD2_ev : evalPoly v [(1, 1), (5, -1), (25, 1), (125, -1)] = v 0 - v 1 + v 2 - v 3 := by
    simp only [evalPoly, evalMonom5_1, evalMonom5_5, evalMonom5_25, evalMonom5_125,
      Int.cast_one, Int.cast_neg]; ring
  have htwoD3_ev : evalPoly v [(1, 1), (5, -1), (25, -1), (125, 1)] = v 0 - v 1 - v 2 + v 3 := by
    simp only [evalPoly, evalMonom5_1, evalMonom5_5, evalMonom5_25, evalMonom5_125,
      Int.cast_one, Int.cast_neg]; ring
  have hx_ev : evalPoly v [(390625, -133500000000)] = -133500000000 * v 8 := by
    simp only [evalPoly, evalMonom5_390625, Int.cast_neg, Int.cast_ofNat]; ring
  unfold lb4P9
  dsimp only
  rw [evalP9_redP9]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [evalP9_mulSP9 v (by omega) (boundedPoly_scalePoly 4 hq01) (boundedP9_ofSPoly hq23),
    evalP9_ofSPoly, evalP9_ofSPoly, evalP9_ofSPoly,
    evalP9_mulSP9 v (by omega) (boundedPoly_scalePoly (-133500) htwoD1) (boundedP9_ofSPoly hb1),
    evalP9_ofSPoly,
    evalP9_mulSP9 v (by omega) (boundedPoly_scalePoly (-133500) htwoD2) (boundedP9_ofSPoly hb2),
    evalP9_ofSPoly,
    evalP9_mulSP9 v (by omega) (boundedPoly_scalePoly (-133500) htwoD3) (boundedP9_ofSPoly hb3),
    evalP9_ofSPoly,
    evalP9_mulSP9 v (by omega) (boundedPoly_scalePoly (-4455562500) htwoD1) (boundedP9_ofSPoly htwoD1),
    evalP9_ofSPoly,
    evalP9_mulSP9 v (by omega) (boundedPoly_scalePoly (-4455562500) htwoD2) (boundedP9_ofSPoly htwoD2),
    evalP9_ofSPoly,
    evalP9_mulSP9 v (by omega) (boundedPoly_scalePoly (-4455562500) htwoD3) (boundedP9_ofSPoly htwoD3),
    evalP9_ofSPoly,
    evalP9_mulSP9 v (by omega) (boundedPoly_scalePoly 1485187500 htwoS) (boundedP9_ofSPoly htwoS),
    evalP9_ofSPoly,
    evalP9_mulSP9 v (by omega) (boundedPoly_scalePoly (-44500) htwoS) (boundedP9_ofSPoly hasum),
    evalP9_ofSPoly,
    evalP9_mulSP9 v (by omega) (boundedPoly_scalePoly (-1694040507) hd30) (boundedP9_ofSPoly hd21),
    evalP9_ofSPoly,
    evalP9_mulSP9 v (by omega) (boundedPoly_scalePoly (-1694040507) hd10) (boundedP9_ofSPoly hd32),
    evalP9_ofSPoly,
    evalP9_mulSP9 v (by omega) (boundedPoly_scalePoly (-1694040507) hd20) (boundedP9_ofSPoly hd13),
    evalP9_ofSPoly]
  rw [evalPoly_scalePoly, evalPoly_scalePoly, evalPoly_scalePoly, evalPoly_scalePoly,
    evalPoly_scalePoly, evalPoly_scalePoly, evalPoly_scalePoly, evalPoly_scalePoly,
    evalPoly_scalePoly, evalPoly_scalePoly, evalPoly_scalePoly, evalPoly_scalePoly,
    evalPoly_scalePoly]
  rw [hrQ_ev, hx_ev, htwoS_ev, htwoD1_ev, htwoD2_ev, htwoD3_ev]
  rw [evalPoly_mergeAdd, evalPoly_mergeAdd, evalPoly_mergeAdd, evalPoly_mergeAdd,
    evalPoly_mergeAdd, evalPoly_mergeAdd, evalPoly_mergeAdd, evalPoly_mergeAdd,
    evalPoly_scalePoly, evalPoly_scalePoly, evalPoly_scalePoly]
  rw [evalPoly_mulPoly v (by omega) hq0 hq1, evalPoly_mulPoly v (by omega) hq0 hq2,
    evalPoly_mulPoly v (by omega) hq0 hq3, evalPoly_mulPoly v (by omega) hq1 hq2,
    evalPoly_mulPoly v (by omega) hq1 hq3, evalPoly_mulPoly v (by omega) hq2 hq3,
    evalPoly_mulPoly v (by omega) (boundedPoly_diffP 3 0) (boundedPoly_diffP 3 0),
    evalPoly_mulPoly v (by omega) (boundedPoly_diffP 2 1) (boundedPoly_diffP 2 1),
    evalPoly_mulPoly v (by omega) (boundedPoly_diffP 1 0) (boundedPoly_diffP 1 0),
    evalPoly_mulPoly v (by omega) (boundedPoly_diffP 3 2) (boundedPoly_diffP 3 2),
    evalPoly_mulPoly v (by omega) (boundedPoly_diffP 2 0) (boundedPoly_diffP 2 0),
    evalPoly_mulPoly v (by omega) (boundedPoly_diffP 1 3) (boundedPoly_diffP 1 3)]
  rw [evalPoly_qPoly, evalPoly_qPoly, evalPoly_qPoly, evalPoly_qPoly,
    evalPoly_diffP, evalPoly_diffP, evalPoly_diffP, evalPoly_diffP, evalPoly_diffP, evalPoly_diffP]
  simp only [Nat.add_zero]
  unfold lbFreeExpr
  dsimp only
  rw [← evalPoly_form10 v, ← evalPoly_form11 v, ← evalPoly_form12 v, ← evalPoly_form13 v]
  set p0 := evalPoly v (formPoly 10)
  set p1 := evalPoly v (formPoly 11)
  set p2 := evalPoly v (formPoly 12)
  set p3 := evalPoly v (formPoly 13)
  push_cast
  ring

/-- **Certified Strict Positivity on Regime 2:** Every 9-tuple `v` satisfying the Regime-2
inequalities satisfies `0 < lbFreeExpr v`. -/
theorem lbFreeExpr_pos_on_regime2 {v : ℕ → ℝ}
    (hv : ∀ k < 9, 0 ≤ v k ∧ v k ≤ 1)
    (hp0 : 0 ≤ 1 - v 0 - v 5 - v 6 - v 7 - v 8)
    (hp1 : 0 ≤ 1 - v 1 - v 4 - v 6 - v 7 - v 8)
    (hp2 : 0 ≤ 1 - v 2 - v 4 - v 5 - v 7 - v 8)
    (hp3 : 0 ≤ 1 - v 3 - v 4 - v 5 - v 6 - v 8)
    (hd0 : 0 ≤ -v 0 + v 1 + v 2 + v 3)
    (hd1 : 0 ≤ v 0 - v 1 + v 2 + v 3)
    (hd2 : 0 ≤ v 0 + v 1 - v 2 + v 3)
    (hd3 : 0 ≤ v 0 + v 1 + v 2 - v 3)
    (hh0 : 0 ≤ -1 + 2 * v 0 + 2 * v 5 + 2 * v 6 + 2 * v 7 + 2 * v 8) :
    0 < lbFreeExpr v := by
  have hmargin_int : (0 : ℤ) < marginP9 remP9 := by
    have h := @of_decide_eq_true _ _ remP9_margin_pos_check
    exact h
  have hge := evalP9_ge_margin hv remP9
  have hf : ∀ idx, 0 ≤ evalPoly v (formPoly idx) :=
    evalPoly_formPoly_nonneg (fun k hk => (hv k hk).1) hp0 hp1 hp2 hp3 hd0 hd1 hd2 hd3 hh0
  have hhand : 0 ≤ evalP9 v handP9 := evalP9_handP9_nonneg hf
  have hsos : 0 ≤ evalP9 v sosP9 := evalP9_sosP9_nonneg v
  have hrem_eq : evalP9 v remP9 =
      (250000 : ℝ) * ((4 * 500 ^ 4 : ℝ) * lbFreeExpr v) -
        (evalP9 v sosP9 + (3906250000 : ℝ) * evalP9 v handP9) := by
    unfold remP9
    rw [evalP9_addP9, evalP9_scaleP9, evalP9_scaleP9, evalP9_addP9, evalP9_scaleP9,
      evalP9_lb4P9_eq]
    push_cast; ring
  have haux : ∀ (m : ℤ) (R S H L : ℝ), (0 : ℤ) < m → ((m : ℤ) : ℝ) ≤ R →
      R = (250000 : ℝ) * ((4 * 500 ^ 4 : ℝ) * L) - (S + (3906250000 : ℝ) * H) →
      0 ≤ S → 0 ≤ H → 0 < L := by
    intro m R S H L hm hle heq hS hH
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hscaled : 0 < (250000 : ℝ) * ((4 * 500 ^ 4 : ℝ) * L) := by linarith only [hmR, hle, heq, hS, hH]
    linarith only [hscaled]
  exact haux (marginP9 remP9) (evalP9 v remP9) (evalP9 v sosP9) (evalP9 v handP9) (lbFreeExpr v)
    hmargin_int hge hrem_eq hsos hhand

/-- **Exact Edge-Elimination Complete-the-Square Identity:** Eliminating the 6 edge variables
`e_{ij}` from `P_4` at `z = 267/500` yields `lbFreeExpr` plus three nonnegative squares. -/
theorem P4_eq_lbFree_add_squares (e01 e02 e03 e12 e13 e23 tri0_w tri1_w tri2_w tri3_w x : ℝ) :
    let s0 := e01 + e02 + e03
    let s1 := e01 + e12 + e13
    let s2 := e02 + e12 + e23
    let s3 := e03 + e13 + e23
    let p0 := 1 - s0 - tri1_w - tri2_w - tri3_w - x
    let p1 := 1 - s1 - tri0_w - tri2_w - tri3_w - x
    let p2 := 1 - s2 - tri0_w - tri1_w - tri3_w - x
    let p3 := 1 - s3 - tri0_w - tri1_w - tri2_w - x
    let z : ℝ := 267 / 500
    let q0 := 1 - z * p0; let q1 := 1 - z * p1; let q2 := 1 - z * p2; let q3 := 1 - z * p3
    let S := (s0 + s1 + s2 + s3) / 2
    let a1 := q2 * q3 + q0 * q1; let a2 := q1 * q3 + q0 * q2; let a3 := q1 * q2 + q0 * q3
    let abar := (a1 + a2 + a3) / 3
    let v : ℕ → ℝ := fun
      | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3
      | 4 => tri0_w | 5 => tri1_w | 6 => tri2_w | 7 => tri3_w | 8 => x | _ => 0
    q0 * q1 * q2 * q3 -
      (e01 * q2 * q3 + e02 * q1 * q3 + e03 * q1 * q2 +
       e12 * q0 * q3 + e13 * q0 * q2 + e23 * q0 * q1) * z +
      (e01 * e23 + e02 * e13 + e03 * e12) * z ^ 2 -
      (tri0_w * q0 + tri1_w * q1 + tri2_w * q2 + tri3_w * q3) * z - x * z =
      lbFreeExpr v +
        (z ^ 2 / 4) *
          (((e01 + e23) - S / 3 - (a1 - abar) / z) ^ 2 +
           ((e02 + e13) - S / 3 - (a2 - abar) / z) ^ 2 +
           ((e03 + e12) - S / 3 - (a3 - abar) / z) ^ 2) := by
  intro s0 s1 s2 s3 p0 p1 p2 p3 z q0 q1 q2 q3 S a1 a2 a3 abar v
  have hv0 : v 0 = s0 := rfl; have hv1 : v 1 = s1 := rfl
  have hv2 : v 2 = s2 := rfl; have hv3 : v 3 = s3 := rfl
  have hv4 : v 4 = tri0_w := rfl; have hv5 : v 5 = tri1_w := rfl
  have hv6 : v 6 = tri2_w := rfl; have hv7 : v 7 = tri3_w := rfl
  have hv8 : v 8 = x := rfl
  unfold lbFreeExpr
  rw [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8]
  dsimp only [s0, s1, s2, s3, p0, p1, p2, p3, z, q0, q1, q2, q3, S, a1, a2, a3, abar]
  ring

private lemma P4_lhs_pos_of_lbFree_pos
    (e01 e02 e03 e12 e13 e23 tri0_w tri1_w tri2_w tri3_w x q0 q1 q2 q3 : ℝ)
    (hq0 : q0 = 1 - (267 / 500 : ℝ) * (1 - (e01 + e02 + e03) - tri1_w - tri2_w - tri3_w - x))
    (hq1 : q1 = 1 - (267 / 500 : ℝ) * (1 - (e01 + e12 + e13) - tri0_w - tri2_w - tri3_w - x))
    (hq2 : q2 = 1 - (267 / 500 : ℝ) * (1 - (e02 + e12 + e23) - tri0_w - tri1_w - tri3_w - x))
    (hq3 : q3 = 1 - (267 / 500 : ℝ) * (1 - (e03 + e13 + e23) - tri0_w - tri1_w - tri2_w - x))
    (v : ℕ → ℝ)
    (hv : v = fun
      | 0 => e01 + e02 + e03 | 1 => e01 + e12 + e13 | 2 => e02 + e12 + e23
      | 3 => e03 + e13 + e23 | 4 => tri0_w | 5 => tri1_w | 6 => tri2_w
      | 7 => tri3_w | 8 => x | _ => 0)
    (hlb : 0 < lbFreeExpr v) :
    0 < q0 * q1 * q2 * q3 -
      (e01 * q2 * q3 + e02 * q1 * q3 + e03 * q1 * q2 +
       e12 * q0 * q3 + e13 * q0 * q2 + e23 * q0 * q1) * (267 / 500) +
      (e01 * e23 + e02 * e13 + e03 * e12) * (267 / 500) ^ 2 -
      (tri0_w * q0 + tri1_w * q1 + tri2_w * q2 + tri3_w * q3) * (267 / 500) -
      x * (267 / 500) := by
  subst hq0; subst hq1; subst hq2; subst hq3; subst hv
  rw [P4_eq_lbFree_add_squares e01 e02 e03 e12 e13 e23 tri0_w tri1_w tri2_w tri3_w x]
  exact add_pos_of_pos_of_nonneg hlb (by positivity)

end Regime2Soundness

/-! ### 3. Regime 2 Strict Theorem, `S_4` Symmetry & `MainTheorem1_Prop` Stitch -/

section MainTheorem1Stitch

private theorem t4_deg_expand {c : ℕ} (W : WeightProfile 4 c) (hW : W.Valid) :
    W.w {0} + W.w s01 + W.w s02 + W.w s03 + W.w tri1 + W.w tri2 + W.w tri3 + W.w Finset.univ = c ∧
    W.w {1} + W.w s01 + W.w s12 + W.w s13 + W.w tri0 + W.w tri2 + W.w tri3 + W.w Finset.univ = c ∧
    W.w {2} + W.w s02 + W.w s12 + W.w s23 + W.w tri0 + W.w tri1 + W.w tri3 + W.w Finset.univ = c ∧
    W.w {3} + W.w s03 + W.w s13 + W.w s23 + W.w tri0 + W.w tri1 + W.w tri2 + W.w Finset.univ = c := by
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

/-- **Regime 2 Strict Theorem (WLOG `j = 0`, `∀ c ≥ 3`):** Every valid `WeightProfile 4 c`
with `c ≤ 2 * (c - W.w {0})` satisfies strict `weightGrowthRate W < ThetaSun 4 c`. -/
theorem t4_regime2_wlog0_strict {c : ℕ} (hc : 3 ≤ c) (W : WeightProfile 4 c) (hW : W.Valid)
    (hreg2 : c ≤ 2 * (c - W.w {0})) :
    weightGrowthRate W < ThetaSun 4 c := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hc_ne : (c : ℝ) ≠ 0 := ne_of_gt hc_pos
  rcases ThetaSun_spec (t := 4) (c := c) (by omega) (by omega) with ⟨_, hTh_gt, _, _, _⟩
  have hTh_pos : 0 < ThetaSun 4 c := lt_trans hc_pos hTh_gt
  have hζ_lt : zetaInt 4 c < 267 / 500 := zetaInt_t4_lt_267_500 hc
  let WR : RealWeightProfile 4 (c : ℝ) := W.toReal
  have hWR : WR.Valid := W.toReal_valid hW
  let z_hi : ℝ := (267 / 500 : ℝ) / (c : ℝ)
  have hz_hi : 0 < z_hi := by dsimp [z_hi]; positivity
  have hcz_hi : (c : ℝ) * z_hi = 267 / 500 := by dsimp [z_hi]; field_simp
  have hz_hi_inv_lt : z_hi⁻¹ < ThetaSun 4 c := by
    unfold zetaInt at hζ_lt
    have h1 : (c : ℝ) < (267 / 500 : ℝ) * ThetaSun 4 c := (div_lt_iff₀ hTh_pos).mp hζ_lt
    have h2 : z_hi⁻¹ = (c : ℝ) * (500 / 267 : ℝ) := by dsimp [z_hi]; field_simp
    rw [h2]; linarith
  rcases t4_deg_expand W hW with ⟨hd0N, hd1N, hd2N, hd3N⟩
  let e01 : ℝ := WR.w s01 / (c : ℝ); let e02 : ℝ := WR.w s02 / (c : ℝ)
  let e03 : ℝ := WR.w s03 / (c : ℝ); let e12 : ℝ := WR.w s12 / (c : ℝ)
  let e13 : ℝ := WR.w s13 / (c : ℝ); let e23 : ℝ := WR.w s23 / (c : ℝ)
  let tri0_w : ℝ := WR.w tri0 / (c : ℝ); let tri1_w : ℝ := WR.w tri1 / (c : ℝ)
  let tri2_w : ℝ := WR.w tri2 / (c : ℝ); let tri3_w : ℝ := WR.w tri3 / (c : ℝ)
  let x : ℝ := WR.w Finset.univ / (c : ℝ)
  let s0 : ℝ := e01 + e02 + e03; let s1 : ℝ := e01 + e12 + e13
  let s2 : ℝ := e02 + e12 + e23; let s3 : ℝ := e03 + e13 + e23
  let p0 : ℝ := WR.w {0} / (c : ℝ); let p1 : ℝ := WR.w {1} / (c : ℝ)
  let p2 : ℝ := WR.w {2} / (c : ℝ); let p3 : ℝ := WR.w {3} / (c : ℝ)
  have he01 : 0 ≤ e01 := div_nonneg (hWR.2.1 s01) (le_of_lt hc_pos)
  have he02 : 0 ≤ e02 := div_nonneg (hWR.2.1 s02) (le_of_lt hc_pos)
  have he03 : 0 ≤ e03 := div_nonneg (hWR.2.1 s03) (le_of_lt hc_pos)
  have he12 : 0 ≤ e12 := div_nonneg (hWR.2.1 s12) (le_of_lt hc_pos)
  have he13 : 0 ≤ e13 := div_nonneg (hWR.2.1 s13) (le_of_lt hc_pos)
  have he23 : 0 ≤ e23 := div_nonneg (hWR.2.1 s23) (le_of_lt hc_pos)
  have ht0 : 0 ≤ tri0_w := div_nonneg (hWR.2.1 tri0) (le_of_lt hc_pos)
  have ht1 : 0 ≤ tri1_w := div_nonneg (hWR.2.1 tri1) (le_of_lt hc_pos)
  have ht2 : 0 ≤ tri2_w := div_nonneg (hWR.2.1 tri2) (le_of_lt hc_pos)
  have ht3 : 0 ≤ tri3_w := div_nonneg (hWR.2.1 tri3) (le_of_lt hc_pos)
  have hx : 0 ≤ x := div_nonneg (hWR.2.1 Finset.univ) (le_of_lt hc_pos)
  have hp0_nn : 0 ≤ p0 := div_nonneg (hWR.2.1 {0}) (le_of_lt hc_pos)
  have hp1_nn : 0 ≤ p1 := div_nonneg (hWR.2.1 {1}) (le_of_lt hc_pos)
  have hp2_nn : 0 ≤ p2 := div_nonneg (hWR.2.1 {2}) (le_of_lt hc_pos)
  have hp3_nn : 0 ≤ p3 := div_nonneg (hWR.2.1 {3}) (le_of_lt hc_pos)
  have hp0_eq : p0 = 1 - s0 - tri1_w - tri2_w - tri3_w - x := by
    have hR : (W.w {0} : ℝ) + W.w s01 + W.w s02 + W.w s03 + W.w tri1 + W.w tri2 + W.w tri3 +
        W.w Finset.univ = (c : ℝ) := by exact_mod_cast hd0N
    dsimp [p0, s0, e01, e02, e03, tri1_w, tri2_w, tri3_w, x, WR, WeightProfile.toReal]
    field_simp [hc_ne]; linarith
  have hp1_eq : p1 = 1 - s1 - tri0_w - tri2_w - tri3_w - x := by
    have hR : (W.w {1} : ℝ) + W.w s01 + W.w s12 + W.w s13 + W.w tri0 + W.w tri2 + W.w tri3 +
        W.w Finset.univ = (c : ℝ) := by exact_mod_cast hd1N
    dsimp [p1, s1, e01, e12, e13, tri0_w, tri2_w, tri3_w, x, WR, WeightProfile.toReal]
    field_simp [hc_ne]; linarith
  have hp2_eq : p2 = 1 - s2 - tri0_w - tri1_w - tri3_w - x := by
    have hR : (W.w {2} : ℝ) + W.w s02 + W.w s12 + W.w s23 + W.w tri0 + W.w tri1 + W.w tri3 +
        W.w Finset.univ = (c : ℝ) := by exact_mod_cast hd2N
    dsimp [p2, s2, e02, e12, e23, tri0_w, tri1_w, tri3_w, x, WR, WeightProfile.toReal]
    field_simp [hc_ne]; linarith
  have hp3_eq : p3 = 1 - s3 - tri0_w - tri1_w - tri2_w - x := by
    have hR : (W.w {3} : ℝ) + W.w s03 + W.w s13 + W.w s23 + W.w tri0 + W.w tri1 + W.w tri2 +
        W.w Finset.univ = (c : ℝ) := by exact_mod_cast hd3N
    dsimp [p3, s3, e03, e13, e23, tri0_w, tri1_w, tri2_w, x, WR, WeightProfile.toReal]
    field_simp [hc_ne]; linarith
  let v : ℕ → ℝ := fun
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3
    | 4 => tri0_w | 5 => tri1_w | 6 => tri2_w | 7 => tri3_w | 8 => x | _ => 0
  have hv0 : v 0 = s0 := rfl; have hv1 : v 1 = s1 := rfl
  have hv2 : v 2 = s2 := rfl; have hv3 : v 3 = s3 := rfl
  have hv4 : v 4 = tri0_w := rfl; have hv5 : v 5 = tri1_w := rfl
  have hv6 : v 6 = tri2_w := rfl; have hv7 : v 7 = tri3_w := rfl
  have hv8 : v 8 = x := rfl
  have hs0_nn : 0 ≤ s0 := by dsimp only [s0]; linarith only [he01, he02, he03]
  have hs1_nn : 0 ≤ s1 := by dsimp only [s1]; linarith only [he01, he12, he13]
  have hs2_nn : 0 ≤ s2 := by dsimp only [s2]; linarith only [he02, he12, he23]
  have hs3_nn : 0 ≤ s3 := by dsimp only [s3]; linarith only [he03, he13, he23]
  have hv : ∀ k < 9, 0 ≤ v k ∧ v k ≤ 1 := by
    intro k hk
    match k with
    | 0 => rw [hv0]; exact ⟨hs0_nn, by linarith only [hp0_eq, hp0_nn, ht1, ht2, ht3, hx]⟩
    | 1 => rw [hv1]; exact ⟨hs1_nn, by linarith only [hp1_eq, hp1_nn, ht0, ht2, ht3, hx]⟩
    | 2 => rw [hv2]; exact ⟨hs2_nn, by linarith only [hp2_eq, hp2_nn, ht0, ht1, ht3, hx]⟩
    | 3 => rw [hv3]; exact ⟨hs3_nn, by linarith only [hp3_eq, hp3_nn, ht0, ht1, ht2, hx]⟩
    | 4 => rw [hv4]; exact ⟨ht0, by linarith only [hp1_eq, hp1_nn, hs1_nn, ht2, ht3, hx]⟩
    | 5 => rw [hv5]; exact ⟨ht1, by linarith only [hp0_eq, hp0_nn, hs0_nn, ht2, ht3, hx]⟩
    | 6 => rw [hv6]; exact ⟨ht2, by linarith only [hp0_eq, hp0_nn, hs0_nn, ht1, ht3, hx]⟩
    | 7 => rw [hv7]; exact ⟨ht3, by linarith only [hp0_eq, hp0_nn, hs0_nn, ht1, ht2, hx]⟩
    | 8 => rw [hv8]; exact ⟨hx, by linarith only [hp0_eq, hp0_nn, hs0_nn, ht1, ht2, ht3]⟩
    | n + 9 => omega
  have hh0 : 0 ≤ -1 + 2 * v 0 + 2 * v 5 + 2 * v 6 + 2 * v 7 + 2 * v 8 := by
    have hw0_le : 2 * W.w {0} ≤ c := by omega
    have hw0R : 2 * (W.w {0} : ℝ) ≤ (c : ℝ) := by exact_mod_cast hw0_le
    have hp0_le_half : 2 * p0 ≤ 1 := by
      dsimp only [p0, WR, WeightProfile.toReal]
      rw [mul_div_assoc', div_le_one hc_pos]
      exact hw0R
    rw [hv0, hv5, hv6, hv7, hv8]; linarith only [hp0_eq, hp0_le_half]
  have hlb_pos : 0 < lbFreeExpr v :=
    lbFreeExpr_pos_on_regime2 hv
      (by rw [hv0, hv5, hv6, hv7, hv8]; linarith only [hp0_eq, hp0_nn])
      (by rw [hv1, hv4, hv6, hv7, hv8]; linarith only [hp1_eq, hp1_nn])
      (by rw [hv2, hv4, hv5, hv7, hv8]; linarith only [hp2_eq, hp2_nn])
      (by rw [hv3, hv4, hv5, hv6, hv8]; linarith only [hp3_eq, hp3_nn])
      (by rw [hv0, hv1, hv2, hv3]; dsimp only [s0, s1, s2, s3]; linarith only [he12, he13, he23])
      (by rw [hv0, hv1, hv2, hv3]; dsimp only [s0, s1, s2, s3]; linarith only [he02, he03, he23])
      (by rw [hv0, hv1, hv2, hv3]; dsimp only [s0, s1, s2, s3]; linarith only [he01, he03, he13])
      (by rw [hv0, hv1, hv2, hv3]; dsimp only [s0, s1, s2, s3]; linarith only [he01, he02, he12])
      hh0
  have hP4_pos : 0 < P4Expr WR.w z_hi := by
    set Q0 := 1 - WR.w {0} * z_hi
    set Q1 := 1 - WR.w {1} * z_hi
    set Q2 := 1 - WR.w {2} * z_hi
    set Q3 := 1 - WR.w {3} * z_hi
    have hq0_eq : Q0 = 1 - (267 / 500 : ℝ) * (1 - (e01 + e02 + e03) - tri1_w - tri2_w - tri3_w - x) := by
      change 1 - WR.w {0} * z_hi = _; rw [← hp0_eq]; dsimp [p0, z_hi]; ring
    have hq1_eq : Q1 = 1 - (267 / 500 : ℝ) * (1 - (e01 + e12 + e13) - tri0_w - tri2_w - tri3_w - x) := by
      change 1 - WR.w {1} * z_hi = _; rw [← hp1_eq]; dsimp [p1, z_hi]; ring
    have hq2_eq : Q2 = 1 - (267 / 500 : ℝ) * (1 - (e02 + e12 + e23) - tri0_w - tri1_w - tri3_w - x) := by
      change 1 - WR.w {2} * z_hi = _; rw [← hp2_eq]; dsimp [p2, z_hi]; ring
    have hq3_eq : Q3 = 1 - (267 / 500 : ℝ) * (1 - (e03 + e13 + e23) - tri0_w - tri1_w - tri2_w - x) := by
      change 1 - WR.w {3} * z_hi = _; rw [← hp3_eq]; dsimp [p3, z_hi]; ring
    have hpos_raw := P4_lhs_pos_of_lbFree_pos e01 e02 e03 e12 e13 e23 tri0_w tri1_w tri2_w tri3_w x
      Q0 Q1 Q2 Q3 hq0_eq hq1_eq hq2_eq hq3_eq v rfl hlb_pos
    have hP4_eq : P4Expr WR.w z_hi =
        Q0 * Q1 * Q2 * Q3 -
        (e01 * Q2 * Q3 + e02 * Q1 * Q3 + e03 * Q1 * Q2 +
         e12 * Q0 * Q3 + e13 * Q0 * Q2 + e23 * Q0 * Q1) * (267 / 500) +
        (e01 * e23 + e02 * e13 + e03 * e12) * (267 / 500) ^ 2 -
        (tri0_w * Q0 + tri1_w * Q1 + tri2_w * Q2 + tri3_w * Q3) * (267 / 500) -
        x * (267 / 500) := by
      unfold P4Expr
      change Q0 * Q1 * Q2 * Q3 -
        (WR.w s01 * Q2 * Q3 + WR.w s02 * Q1 * Q3 + WR.w s03 * Q1 * Q2 +
         WR.w s12 * Q0 * Q3 + WR.w s13 * Q0 * Q2 + WR.w s23 * Q0 * Q1) * z_hi +
        (WR.w s01 * WR.w s23 + WR.w s02 * WR.w s13 + WR.w s03 * WR.w s12) * z_hi ^ 2 -
        (WR.w tri0 * Q0 + WR.w tri1 * Q1 + WR.w tri2 * Q2 + WR.w tri3 * Q3) * z_hi -
        WR.w Finset.univ * z_hi = _
      dsimp only [e01, e02, e03, e12, e13, e23, tri0_w, tri1_w, tri2_w, tri3_w, x, z_hi]
      ring
    rw [hP4_eq]
    exact hpos_raw
  have hq_pos : ∀ j : Fin 4, 0 < 1 - WR.w {j} * z_hi := by
    intro j
    have hp_le : WR.w {j} ≤ (c : ℝ) := by
      have hle := Finset.single_le_sum (f := fun J : Finset (Fin 4) => if j ∈ J then WR.w J else 0)
        (fun J _ => by split_ifs; exact hWR.2.1 J; exact le_rfl) (Finset.mem_univ ({j} : Finset (Fin 4)))
      simp only [Finset.mem_singleton_self, ite_true] at hle
      linarith [hWR.2.2 j]
    have hmul_le : WR.w {j} * z_hi ≤ 267 / 500 := by
      calc WR.w {j} * z_hi ≤ (c : ℝ) * z_hi := mul_le_mul_of_nonneg_right hp_le (le_of_lt hz_hi)
        _ = 267 / 500 := hcz_hi
    linarith
  have hsig_pos : 0 < sigPoly WR.w z_hi := by
    rw [sigPoly_t4_expand WR.w z_hi (fun j => ne_of_gt (hq_pos j))]
    exact hP4_pos
  have hZ4_pos : 0 < Z4Expr (fun J => WR.w J * z_hi / ∏ j ∈ J, (1 - WR.w {j} * z_hi)) := by
    rw [sigPoly_t4_eq_prod_Z4 WR.w z_hi (fun j => ne_of_gt (hq_pos j))] at hsig_pos
    have hprod_pos : 0 < (1 - WR.w {0} * z_hi) * (1 - WR.w {1} * z_hi) *
        (1 - WR.w {2} * z_hi) * (1 - WR.w {3} * z_hi) := by
      have h0 := hq_pos 0; have h1 := hq_pos 1; have h2 := hq_pos 2; have h3 := hq_pos 3
      positivity
    exact pos_of_mul_pos_right hsig_pos (le_of_lt hprod_pos)
  have hy_le1 : ∀ J ∈ ({s01, s02, s03, s12, s13, s23} : Finset (Finset (Fin 4))),
      WR.w J * z_hi / ∏ j ∈ J, (1 - WR.w {j} * z_hi) ≤ 1 := by
    intro J hJ
    have hpair : ∀ (i j : Fin 4), i ≠ j →
        WR.w {i, j} * z_hi / ∏ k ∈ ({i, j} : Finset (Fin 4)), (1 - WR.w {k} * z_hi) ≤ 1 := by
      intro i j hij
      rw [Finset.prod_pair hij]
      exact le_trans (edge_price_le_125_233 WR hWR hij (le_of_lt hz_hi) (le_of_eq hcz_hi))
        (by norm_num)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
    rcases hJ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpair 0 1 (by decide)
    · exact hpair 0 2 (by decide)
    · exact hpair 0 3 (by decide)
    · exact hpair 1 2 (by decide)
    · exact hpair 1 3 (by decide)
    · exact hpair 2 3 (by decide)
  have hlt_zhi : realWeightGrowthRate WR < z_hi⁻¹ :=
    (t4_pos_of_Z4_pos hc_pos WR hWR hz_hi (fun j => by linarith [hq_pos j]) hy_le1 hZ4_pos).2
  exact lt_trans hlt_zhi hz_hi_inv_lt

/-- Permute the coordinate indices of a `WeightProfile t c` by `σ : Equiv.Perm (Fin t)`. -/
def permuteWeight {t c : ℕ} (σ : Equiv.Perm (Fin t)) (W : WeightProfile t c) :
    WeightProfile t c :=
  ⟨fun J => W.w (J.map σ.toEmbedding)⟩

private def finsetMapEquiv {t : ℕ} (σ : Equiv.Perm (Fin t)) :
    Finset (Fin t) ≃ Finset (Fin t) where
  toFun := Finset.map σ.toEmbedding
  invFun := Finset.map σ.symm.toEmbedding
  left_inv J := by
    ext a; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨b, ⟨c, hc, rfl⟩, hba⟩; simp at hba; subst hba; exact hc
    · intro ha; exact ⟨σ a, ⟨a, ha, rfl⟩, by simp⟩
  right_inv J := by
    ext a; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨b, ⟨c, hc, rfl⟩, hba⟩; simp at hba; subst hba; exact hc
    · intro ha; exact ⟨σ.symm a, ⟨a, ha, rfl⟩, by simp⟩

private def famMapEquiv {t : ℕ} (σ : Equiv.Perm (Fin t)) :
    Finset (Finset (Fin t)) ≃ Finset (Finset (Fin t)) where
  toFun := Finset.map (finsetMapEquiv σ).toEmbedding
  invFun := Finset.map (finsetMapEquiv σ.symm).toEmbedding
  left_inv ℱ := by
    ext J; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨K, ⟨L, hL, rfl⟩, hKJ⟩
      have hLJ : L = J := by
        rw [← hKJ]; exact ((finsetMapEquiv σ).left_inv L).symm
      subst hLJ; exact hL
    · intro hJ; exact ⟨finsetMapEquiv σ J, ⟨J, hJ, rfl⟩, (finsetMapEquiv σ).left_inv J⟩
  right_inv ℱ := by
    ext J; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨K, ⟨L, hL, rfl⟩, hKJ⟩
      have hLJ : L = J := by
        rw [← hKJ]; exact ((finsetMapEquiv σ).right_inv L).symm
      subst hLJ; exact hL
    · intro hJ; exact ⟨finsetMapEquiv σ.symm J, ⟨J, hJ, rfl⟩, (finsetMapEquiv σ).right_inv J⟩

theorem permuteWeight_valid {t c : ℕ} (σ : Equiv.Perm (Fin t)) (W : WeightProfile t c)
    (hW : W.Valid) : (permuteWeight σ W).Valid := by
  constructor
  · simp [permuteWeight, hW.1]
  · intro j
    have hsum : ∑ J : Finset (Fin t), (if j ∈ J then W.w (J.map σ.toEmbedding) else 0) =
        ∑ K : Finset (Fin t), (if σ j ∈ K then W.w K else 0) := by
      refine Finset.sum_equiv (finsetMapEquiv σ) (fun _ => by simp) (fun J _ => ?_)
      have hmem : j ∈ J ↔ σ j ∈ finsetMapEquiv σ J := by
        simp [finsetMapEquiv]
      simp only [hmem, finsetMapEquiv, Equiv.coe_fn_mk]; rfl
    simpa [permuteWeight] using hsum.trans (hW.2 (σ j))

theorem sigPoly_permute {t : ℕ} (σ : Equiv.Perm (Fin t)) (w : Finset (Fin t) → ℝ) (z : ℝ) :
    sigPoly (fun J => w (J.map σ.toEmbedding)) z = sigPoly w z := by
  unfold sigPoly sigPolyOn disjointFamiliesOn
  refine Finset.sum_equiv (famMapEquiv σ) (fun ℱ => ?_) (fun ℱ _ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hsub, hdisj⟩
      refine ⟨fun K hK => ?_, ?_⟩
      · rcases Finset.mem_map.mp hK with ⟨J, hJ, rfl⟩
        have hJne := (Finset.mem_filter.mp (hsub hJ)).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          hJne.map (f := σ.toEmbedding)⟩
      · intro K₁ hK₁ K₂ hK₂ hne
        rcases Finset.mem_map.mp hK₁ with ⟨J₁, hJ₁, rfl⟩
        rcases Finset.mem_map.mp hK₂ with ⟨J₂, hJ₂, rfl⟩
        have hJne : J₁ ≠ J₂ := fun h => hne (by rw [h])
        have hd := hdisj J₁ hJ₁ J₂ hJ₂ hJne
        rw [Finset.disjoint_left] at hd ⊢
        intro a ha1 ha2
        rcases Finset.mem_map.mp ha1 with ⟨b1, hb1, rfl⟩
        rcases Finset.mem_map.mp ha2 with ⟨b2, hb2, hbe⟩
        have hb : b1 = b2 := σ.injective hbe.symm
        subst hb; exact hd hb1 hb2
    · rintro ⟨hsub, hdisj⟩
      refine ⟨fun J hJ => ?_, ?_⟩
      · have hK := hsub (Finset.mem_map_of_mem (finsetMapEquiv σ).toEmbedding hJ)
        have hKne := (Finset.mem_filter.mp hK).2
        rcases hKne with ⟨a, ha⟩
        rcases Finset.mem_map.mp ha with ⟨b, hb, _⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ⟨b, hb⟩⟩
      · intro J₁ hJ₁ J₂ hJ₂ hne
        have hK1 := Finset.mem_map_of_mem (finsetMapEquiv σ).toEmbedding hJ₁
        have hK2 := Finset.mem_map_of_mem (finsetMapEquiv σ).toEmbedding hJ₂
        have hKne : finsetMapEquiv σ J₁ ≠ finsetMapEquiv σ J₂ :=
          fun h => hne ((finsetMapEquiv σ).injective h)
        have hd := hdisj _ hK1 _ hK2 hKne
        rw [Finset.disjoint_left] at hd ⊢
        intro a ha1 ha2
        exact hd (Finset.mem_map_of_mem σ.toEmbedding ha1) (Finset.mem_map_of_mem σ.toEmbedding ha2)
  · simp only [famMapEquiv, Equiv.coe_fn_mk, Finset.prod_map]
    rfl

theorem weightGrowthRate_permute {t c : ℕ} (σ : Equiv.Perm (Fin t)) (W : WeightProfile t c) :
    weightGrowthRate (permuteWeight σ W) = weightGrowthRate W := by
  unfold weightGrowthRate growthRate smallestPosRoot
  congr 2; ext z
  have h := sigPoly_permute σ (fun J => (W.w J : ℝ)) z
  simp only [permuteWeight, Set.mem_ofPred_eq, h]

/-- Complete `t = 4, c ≥ 3` theorem combining Regime 1 (`ColoringChannels/T4Regime1.lean`) and
`S_4`-symmetrized Regime 2 (`t4_regime2_wlog0_strict`). -/
theorem t4_c_ge3_complete {c : ℕ} (hc : 3 ≤ c) (W : WeightProfile 4 c) (hW : W.Valid) :
    weightGrowthRate W ≤ ThetaSun 4 c ∧
    (weightGrowthRate W = ThetaSun 4 c ↔ ∃ x ∈ XSun 4 c, isUniformSunflowerWeight W x) := by
  by_cases hreg1 : ∀ j : Fin 4, 2 * (c - W.w {j}) ≤ c
  · exact t4_regime1_strict hc W hW hreg1
  · push Not at hreg1
    rcases hreg1 with ⟨j, hj⟩
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 j
    let W' : WeightProfile 4 c := permuteWeight σ W
    have hW' : W'.Valid := permuteWeight_valid σ W hW
    have h0 : W'.w {0} = W.w {j} := by
      simp [W', permuteWeight, σ]
    have hstrict' : weightGrowthRate W' < ThetaSun 4 c :=
      t4_regime2_wlog0_strict hc W' hW' (by rw [h0]; omega)
    have hstrict : weightGrowthRate W < ThetaSun 4 c := by
      rwa [weightGrowthRate_permute σ W] at hstrict'
    refine ⟨le_of_lt hstrict, ?_⟩
    constructor
    · intro heq; exact absurd heq (ne_of_lt hstrict)
    · rintro ⟨x, hx, hsun⟩
      have hrate : weightGrowthRate W = ThetaSun 4 c := by
        rw [← hx.2]
        unfold weightGrowthRate thetaSun growthRate smallestPosRoot
        congr 2; ext z
        have hpoly := sigPoly_uniformSunflower (t := 4) (c := c) (x := x) (by omega) hx.1 W hsun z
        simp only [Set.mem_ofPred_eq, hpoly]
      exact absurd hrate (ne_of_lt hstrict)

/-- **Main Theorem 1 (`Conjecture VII.14` for `t = 4`, ALL `c ≥ 2` with Strict Uniqueness).** -/
theorem mainTheorem1 : MainTheorem1_Prop := by
  intro c hc
  have hweight : ∀ W : WeightProfile 4 c, W.Valid →
      weightGrowthRate W ≤ ThetaSun 4 c ∧
      (weightGrowthRate W = ThetaSun 4 c ↔ ∃ x ∈ XSun 4 c, isUniformSunflowerWeight W x) := by
    intro W hW
    by_cases hc2 : c = 2
    · subst hc2; exact t4_c2_complete.1 W hW
    · exact t4_c_ge3_complete (by omega) W hW
  have hprof : ∀ q : ℕ, ∀ P : ColoringProfile 4 c q, P.Valid →
      profileGrowthRate P ≤ ThetaSun 4 c ∧
      (profileGrowthRate P = ThetaSun 4 c ↔ ∃ x ∈ XSun 4 c, isUniformSunflowerProfile P x) := by
    intro q P hP
    have hW := hweight P.toWeightProfile (P.toWeightProfile_valid hP)
    rw [P.profileGrowthRate_eq_weightGrowthRate hP]
    exact hW
  have hbdd : BddAbove {r : ℝ | ∃ (q : ℕ) (P : ColoringProfile 4 c q), P.Valid ∧ r = profileGrowthRate P} :=
    ⟨ThetaSun 4 c, by rintro r ⟨q, P, hP, rfl⟩; exact (hprof q P hP).1⟩
  have hTh_eq : ThetaMax 4 c = ThetaSun 4 c :=
    le_antisymm
      (ThetaMax_le_of_forall_le (by omega) hc (fun q P hP => (hprof q P hP).1))
      (ThetaSun_le_ThetaMax (by omega) hc hbdd)
  rcases ThetaSun_spec (t := 4) (c := c) (by omega) hc with ⟨hXne, _, _, _, hXbounds⟩
  exact ⟨hprof, hweight, hTh_eq, hXne, hXbounds⟩

end MainTheorem1Stitch

end

end ColoringChannels
