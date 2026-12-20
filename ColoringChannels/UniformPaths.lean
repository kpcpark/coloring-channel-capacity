module

public import ColoringChannels.Foundation

/-!
# Coloring Channels — Module 7: Spectral Theory of General Uniform Paths (`ColoringChannels/UniformPaths.lean`)

Proves **Main Theorem 3** (`MainTheorem3_Prop`), resolving the general uniform path
row of Section VI / Table I in Bariffi–Cohen–Wachter-Zeh–Yaakobi (`arXiv:2612.27023v1`)
for all `t ≥ 3` and `0 < x ≤ c / 2`:

1. **Zero Hyperbolic Edge State:** Elementary inductive lower bounds on `pathPoly`
   show `pathPoly`, `cyclePoly`, and `uniformPathPoly` are strictly positive across
   the entire hyperbolic band `[0, (√x + √(c - x))⁻²]`.
2. **Chebyshev Representation & Dispersion Curve `Ψ(c, x; φ)`:** On `[0, π / 2)`,
   `Ψ(c, x; φ) = (√x cos φ + √(c - x (1 + sin² φ)))²` is strictly decreasing and
   satisfies `1 - (c - 2 x) Ψ⁻¹ = 2 r cos φ` with `r = √(x / Ψ) ≤ (2 cos φ)⁻¹`
   (equality iff `2 x = c`), yielding exact closed forms for `pathPoly`, `cyclePoly`,
   and `uniformPathPoly`.
3. **Zero-Calculus Secular Uniqueness & `O(1 / t³)` Two-Sided Sandwich:**
   The algebraic identity `4 cos² φ · f((2 cos φ)⁻¹; φ) = sin((t + 3) φ)` locks
   `φ_unip ∈ [π / (t + 3), π / (t + 1))`, and two-variable strict monotonicity of
   `G(r, φ) = (1 + r²) cos φ - 2 r + (1 - r²) sin φ cot(t φ)` gives strict uniqueness
   without derivatives, completing the two-sided sandwich and limit `(√x + √(c - x))²`.
-/

namespace ColoringChannels

@[expose] public section

open scoped Classical

section SpectralBasics

/-! ### 1. Continuity, Evaluation at `0`, and Hyperbolic No-Edge-State Band -/

private lemma pathPoly_continuous (c x : ℝ) : ∀ k : ℕ, Continuous (fun z => pathPoly c x z k)
  | 0 => by simp [pathPoly]; exact continuous_const
  | 1 => by simp [pathPoly]; fun_prop
  | k + 2 => by
      have h1 := pathPoly_continuous c x (k + 1)
      have h0 := pathPoly_continuous c x k
      change Continuous (fun z => (1 - (c - 2 * x) * z) * pathPoly c x z (k + 1) - x * z * pathPoly c x z k)
      fun_prop

private lemma cyclePoly_continuous (t : ℕ) (c x : ℝ) : Continuous (cyclePoly t c x) := by
  unfold cyclePoly
  have ht := pathPoly_continuous c x t
  have ht2 := pathPoly_continuous c x (t - 2)
  fun_prop

private lemma uniformPathPoly_continuous (t : ℕ) (c x : ℝ) : Continuous (uniformPathPoly t c x) := by
  unfold uniformPathPoly
  have ht := pathPoly_continuous c x t
  have ht1 := pathPoly_continuous c x (t - 1)
  have ht2 := pathPoly_continuous c x (t - 2)
  fun_prop

private lemma pathPoly_zero (c x : ℝ) : ∀ k : ℕ, pathPoly c x 0 k = 1
  | 0 => rfl
  | 1 => by simp [pathPoly]
  | k + 2 => by simp [pathPoly, pathPoly_zero c x (k + 1)]

private lemma cyclePoly_zero (t : ℕ) (c x : ℝ) : cyclePoly t c x 0 = 1 := by
  simp [cyclePoly, pathPoly_zero]

private lemma uniformPathPoly_zero (t : ℕ) (c x : ℝ) : uniformPathPoly t c x 0 = 1 := by
  simp [uniformPathPoly, pathPoly_zero]

/-- Elementary inductive lower bound in the hyperbolic region `1 - (c - 2x) z ≥ 2 s`, `x z = s²`. -/
private lemma pathPoly_hyperbolic_lower {c x z s : ℝ} (hs : 0 ≤ s)
    (hxz : x * z = s ^ 2) (ha : 2 * s ≤ 1 - (c - 2 * x) * z) :
    ∀ k : ℕ, ((k : ℝ) + 1) * s ^ k ≤ pathPoly c x z k ∧
      s ^ (k + 1) ≤ pathPoly c x z (k + 1) - s * pathPoly c x z k := by
  intro k
  induction k with
  | zero =>
    simp only [pathPoly, Nat.cast_zero, zero_add, pow_zero, mul_one, pow_one]
    exact ⟨le_rfl, by linarith⟩
  | succ m ih =>
    rcases ih with ⟨ih1, ih2⟩
    have hm1_nn : 0 ≤ pathPoly c x z (m + 1) := by
      have hpos : 0 ≤ ((m : ℝ) + 1) * s ^ m := by positivity
      have hs_pow : 0 ≤ s ^ (m + 1) := pow_nonneg hs _
      nlinarith
    have hstep1 : ((m + 1 : ℕ) : ℝ) + 1 ≤ ((m : ℝ) + 2) := by push_cast; linarith
    have hD_succ : (((m + 1 : ℕ) : ℝ) + 1) * s ^ (m + 1) ≤ pathPoly c x z (m + 1) := by
      have h1 : ((m : ℝ) + 1) * s ^ (m + 1) ≤ s * pathPoly c x z m := by
        have hmul := mul_le_mul_of_nonneg_left ih1 hs
        have hpow : s * (((m : ℝ) + 1) * s ^ m) = ((m : ℝ) + 1) * s ^ (m + 1) := by
          rw [pow_succ]; ring
        linarith
      push_cast; linarith
    have hdiff_succ : s ^ (m + 2) ≤ pathPoly c x z (m + 2) - s * pathPoly c x z (m + 1) := by
      change s ^ (m + 2) ≤
        ((1 - (c - 2 * x) * z) * pathPoly c x z (m + 1) - x * z * pathPoly c x z m) -
          s * pathPoly c x z (m + 1)
      rw [hxz]
      have h1 : s * pathPoly c x z (m + 1) ≤ (1 - (c - 2 * x) * z - s) * pathPoly c x z (m + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) hm1_nn
      have h2 : s ^ (m + 2) ≤ s * (pathPoly c x z (m + 1) - s * pathPoly c x z m) := by
        have := mul_le_mul_of_nonneg_left ih2 hs
        rw [← pow_succ'] at this; exact this
      nlinarith
    exact ⟨hD_succ, hdiff_succ⟩

/-- Zero hyperbolic edge state: all three polynomials are strictly positive on `[0, (√x + √(c-x))⁻²]`. -/
private lemma hyperbolic_band_pos {t : ℕ} (ht : 3 ≤ t) {c x z : ℝ}
    (hx : 0 < x) (h2x : 2 * x ≤ c) (hz0 : 0 ≤ z)
    (hz_le : z ≤ ((Real.sqrt x + Real.sqrt (c - x)) ^ 2)⁻¹) :
    0 < pathPoly c x z t ∧ 0 < cyclePoly t c x z ∧ 0 < uniformPathPoly t c x z := by
  rcases eq_or_lt_of_le hz0 with rfl | hz_pos
  · simp [pathPoly_zero, cyclePoly_zero, uniformPathPoly_zero]
  · have hcx_pos : 0 < c - x := by linarith
    have hsum_pos : 0 < Real.sqrt x + Real.sqrt (c - x) :=
      add_pos (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr hcx_pos)
    set s : ℝ := Real.sqrt (x * z)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hx hz_pos)
    have hs_sq : s ^ 2 = x * z := Real.sq_sqrt (le_of_lt (mul_pos hx hz_pos))
    have hsqrtz_le : Real.sqrt z * (Real.sqrt x + Real.sqrt (c - x)) ≤ 1 := by
      have hsq : (Real.sqrt z * (Real.sqrt x + Real.sqrt (c - x))) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hz_pos), one_pow]
        have h2 := mul_le_mul_of_nonneg_left hz_le (le_of_lt (pow_pos hsum_pos 2))
        rw [mul_inv_cancel₀ (ne_of_gt (pow_pos hsum_pos 2))] at h2
        linarith
      nlinarith [mul_pos (Real.sqrt_pos.mpr hz_pos) hsum_pos]
    have hs_eq : Real.sqrt z * Real.sqrt x = s := by
      dsimp [s]; rw [← Real.sqrt_mul (le_of_lt hz_pos), mul_comm]
    have hs_le_half : s ≤ 1 / 2 := by
      have hle_sqrt : Real.sqrt x ≤ Real.sqrt (c - x) := Real.sqrt_le_sqrt (by linarith)
      have h2s : 2 * s ≤ Real.sqrt z * (Real.sqrt x + Real.sqrt (c - x)) := by
        rw [← hs_eq]; nlinarith [Real.sqrt_nonneg z]
      linarith
    have ha : 2 * s ≤ 1 - (c - 2 * x) * z := by
      have h1 : Real.sqrt z * Real.sqrt (c - x) ≤ 1 - s := by linarith
      have hsq : (Real.sqrt z * Real.sqrt (c - x)) ^ 2 ≤ (1 - s) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, Real.sq_sqrt (le_of_lt hz_pos), Real.sq_sqrt (le_of_lt hcx_pos)] at hsq
      nlinarith [hs_sq]
    have hhyp := pathPoly_hyperbolic_lower (le_of_lt hs_pos) hs_sq.symm ha
    have hDt_pos : 0 < pathPoly c x z t := by
      have h1 := (hhyp t).1
      have h2 : 0 < ((t : ℝ) + 1) * s ^ t := by positivity
      linarith
    have hDt1_pos : 0 < pathPoly c x z (t - 1) := by
      have h1 := (hhyp (t - 1)).1
      have h2 : 0 < (((t - 1 : ℕ) : ℝ) + 1) * s ^ (t - 1) := by positivity
      linarith
    have hDt2_pos : 0 < pathPoly c x z (t - 2) := by
      have h1 := (hhyp (t - 2)).1
      have h2 : 0 < (((t - 2 : ℕ) : ℝ) + 1) * s ^ (t - 2) := by positivity
      linarith
    have hdiff1 : s ^ t ≤ pathPoly c x z t - s * pathPoly c x z (t - 1) := by
      have h := (hhyp (t - 1)).2
      rwa [show t - 1 + 1 = t by omega] at h
    have hdiff2 : s ^ (t - 1) ≤ pathPoly c x z (t - 1) - s * pathPoly c x z (t - 2) := by
      have h := (hhyp (t - 2)).2
      rwa [show t - 2 + 1 = t - 1 by omega] at h
    have hcyc_pos : 0 < cyclePoly t c x z := by
      unfold cyclePoly
      rw [← hs_sq]
      have hmul := mul_le_mul_of_nonneg_left hdiff2 (le_of_lt hs_pos)
      have hst : s * s ^ (t - 1) = s ^ t := by
        have : t = (t - 1) + 1 := by omega
        calc s * s ^ (t - 1) = s ^ ((t - 1) + 1) := by rw [pow_succ, mul_comm]
          _ = s ^ t := by rw [← this]
      have hst_pos : 0 < s ^ t := pow_pos hs_pos t
      nlinarith
    have hunip_pos : 0 < uniformPathPoly t c x z := by
      unfold uniformPathPoly
      rw [← hs_sq]
      have hst_pos : 0 < s ^ t := pow_pos hs_pos t
      have h1m2s : 0 ≤ s * (1 - 2 * s) * pathPoly c x z (t - 1) := by
        have : 0 ≤ 1 - 2 * s := by linarith
        positivity
      have hs4 : 0 < (s ^ 2) ^ 2 * pathPoly c x z (t - 2) := by positivity
      nlinarith
    exact ⟨hDt_pos, hcyc_pos, hunip_pos⟩

/-! ### 2. Dispersion Curve `Ψ(c, x; φ)` and Chebyshev Representations -/

private lemma rad_pos_on_Ico {c x φ : ℝ} (hx : 0 < x) (h2x : 2 * x ≤ c)
    (hφ0 : 0 ≤ φ) (hφ1 : φ < Real.pi / 2) :
    0 < c - x * (1 + Real.sin φ ^ 2) := by
  have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ1⟩
  have hsq : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  nlinarith [sq_pos_of_pos hcos_pos]

private lemma unipSpectralVal_spec {c x φ : ℝ} (hx : 0 < x) (h2x : 2 * x ≤ c)
    (hφ0 : 0 ≤ φ) (hφ1 : φ < Real.pi / 2) :
    0 < unipSpectralVal c x φ ∧
    Real.sqrt (unipSpectralVal c x φ) =
      Real.sqrt x * Real.cos φ + Real.sqrt (c - x * (1 + Real.sin φ ^ 2)) ∧
    4 * x * Real.cos φ ^ 2 ≤ unipSpectralVal c x φ ∧
    (unipSpectralVal c x φ = 4 * x * Real.cos φ ^ 2 ↔ 2 * x = c) := by
  have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ1⟩
  have hrad_pos : 0 < c - x * (1 + Real.sin φ ^ 2) := rad_pos_on_Ico hx h2x hφ0 hφ1
  set A : ℝ := Real.sqrt x * Real.cos φ
  set B : ℝ := Real.sqrt (c - x * (1 + Real.sin φ ^ 2))
  have hA_pos : 0 < A := mul_pos (Real.sqrt_pos.mpr hx) hcos_pos
  have hB_pos : 0 < B := Real.sqrt_pos.mpr hrad_pos
  have hAB_pos : 0 < A + B := add_pos hA_pos hB_pos
  have hPsi_eq : unipSpectralVal c x φ = (A + B) ^ 2 := rfl
  have hPsi_pos : 0 < unipSpectralVal c x φ := by rw [hPsi_eq]; exact sq_pos_of_pos hAB_pos
  have hsqrt_Psi : Real.sqrt (unipSpectralVal c x φ) = A + B := by
    rw [hPsi_eq, Real.sqrt_sq (le_of_lt hAB_pos)]
  have hBA_sq : B ^ 2 - A ^ 2 = c - 2 * x := by
    dsimp [A, B]
    rw [Real.sq_sqrt (le_of_lt hrad_pos), mul_pow, Real.sq_sqrt (le_of_lt hx)]
    nlinarith [Real.sin_sq_add_cos_sq φ]
  have hA_le_B : A ≤ B := by nlinarith
  have h4_le : 4 * x * Real.cos φ ^ 2 ≤ unipSpectralVal c x φ := by
    have h4A : 4 * x * Real.cos φ ^ 2 = (2 * A) ^ 2 := by
      dsimp [A]; rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hx)]; ring
    rw [h4A, hPsi_eq]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h4_iff : unipSpectralVal c x φ = 4 * x * Real.cos φ ^ 2 ↔ 2 * x = c := by
    have h4A : 4 * x * Real.cos φ ^ 2 = (2 * A) ^ 2 := by
      dsimp [A]; rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hx)]; ring
    rw [h4A, hPsi_eq]
    constructor
    · intro heq
      have hAB_eq : A + B = 2 * A := by nlinarith
      have hBA : B = A := by linarith
      nlinarith
    · intro h2xc
      have hBA : B = A := by nlinarith
      rw [hBA]; ring
  exact ⟨hPsi_pos, hsqrt_Psi, h4_le, h4_iff⟩

private lemma unipSpectralVal_continuous (c x : ℝ) : Continuous (unipSpectralVal c x) := by
  unfold unipSpectralVal; fun_prop

private lemma unipSpectralVal_zero {c x : ℝ} :
    unipSpectralVal c x 0 = (Real.sqrt x + Real.sqrt (c - x)) ^ 2 := by
  simp [unipSpectralVal]

private lemma unipSpectralVal_strictAntiOn {c x : ℝ} (hx : 0 < x) (h2x : 2 * x ≤ c) :
    StrictAntiOn (unipSpectralVal c x) (Set.Ico 0 (Real.pi / 2)) := by
  intro φ₁ h1 φ₂ h2 hlt
  have hcos_lt : Real.cos φ₂ < Real.cos φ₁ :=
    Real.cos_lt_cos_of_nonneg_of_le_pi h1.1 (by linarith [h2.2, Real.pi_pos]) hlt
  have hsin_lt : Real.sin φ₁ < Real.sin φ₂ :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [h1.1, Real.pi_pos]) (le_of_lt h2.2) hlt
  have hsin1_nn : 0 ≤ Real.sin φ₁ :=
    Real.sin_nonneg_of_nonneg_of_le_pi h1.1 (by linarith [h1.2, Real.pi_pos])
  have hsin_sq_lt : Real.sin φ₁ ^ 2 < Real.sin φ₂ ^ 2 := by nlinarith
  have hrad_lt : c - x * (1 + Real.sin φ₂ ^ 2) < c - x * (1 + Real.sin φ₁ ^ 2) := by nlinarith
  have hrad2_pos : 0 < c - x * (1 + Real.sin φ₂ ^ 2) := rad_pos_on_Ico hx h2x h2.1 h2.2
  have hsqrt_lt : Real.sqrt (c - x * (1 + Real.sin φ₂ ^ 2)) <
      Real.sqrt (c - x * (1 + Real.sin φ₁ ^ 2)) :=
    Real.sqrt_lt_sqrt (le_of_lt hrad2_pos) hrad_lt
  have hsum_lt : Real.sqrt x * Real.cos φ₂ + Real.sqrt (c - x * (1 + Real.sin φ₂ ^ 2)) <
      Real.sqrt x * Real.cos φ₁ + Real.sqrt (c - x * (1 + Real.sin φ₁ ^ 2)) := by
    have := mul_lt_mul_of_pos_left hcos_lt (Real.sqrt_pos.mpr hx)
    linarith
  have hsum2_pos : 0 < Real.sqrt x * Real.cos φ₂ + Real.sqrt (c - x * (1 + Real.sin φ₂ ^ 2)) :=
    add_pos (mul_pos (Real.sqrt_pos.mpr hx) (Real.cos_pos_of_mem_Ioo ⟨by linarith [h2.1, Real.pi_pos], h2.2⟩))
      (Real.sqrt_pos.mpr hrad2_pos)
  unfold unipSpectralVal
  exact pow_lt_pow_left₀ hsum_lt (le_of_lt hsum2_pos) (by norm_num)

private lemma unipSecularR_spec {c x φ : ℝ} (hx : 0 < x) (h2x : 2 * x ≤ c)
    (hφ0 : 0 ≤ φ) (hφ1 : φ < Real.pi / 2) :
    let z := (unipSpectralVal c x φ)⁻¹
    let r := unipSecularR c x φ
    0 < r ∧
    r ^ 2 = x * z ∧
    1 - (c - 2 * x) * z = 2 * r * Real.cos φ ∧
    r ≤ (2 * Real.cos φ)⁻¹ ∧
    (r = (2 * Real.cos φ)⁻¹ ↔ 2 * x = c) := by
  rcases unipSpectralVal_spec hx h2x hφ0 hφ1 with ⟨hPsi_pos, hsqrt_Psi, h4_le, h4_iff⟩
  have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ1⟩
  have hrad_pos : 0 < c - x * (1 + Real.sin φ ^ 2) := rad_pos_on_Ico hx h2x hφ0 hφ1
  intro z r
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hx hPsi_pos)
  have hr_sq : r ^ 2 = x * z := by
    dsimp [r, z, unipSecularR]
    rw [Real.sq_sqrt (le_of_lt (div_pos hx hPsi_pos)), div_eq_mul_inv]
  have hr_eq : r = Real.sqrt x / Real.sqrt (unipSpectralVal c x φ) := by
    dsimp [r, unipSecularR]; exact Real.sqrt_div (le_of_lt hx) _
  have hlin : 1 - (c - 2 * x) * z = 2 * r * Real.cos φ := by
    set A : ℝ := Real.sqrt x * Real.cos φ
    set B : ℝ := Real.sqrt (c - x * (1 + Real.sin φ ^ 2))
    have hAB_pos : 0 < A + B := by rw [← hsqrt_Psi]; exact Real.sqrt_pos.mpr hPsi_pos
    have hBA_sq : B ^ 2 - A ^ 2 = c - 2 * x := by
      dsimp [A, B]
      rw [Real.sq_sqrt (le_of_lt hrad_pos), mul_pow, Real.sq_sqrt (le_of_lt hx)]
      nlinarith [Real.sin_sq_add_cos_sq φ]
    have hPsi_AB : unipSpectralVal c x φ = (A + B) ^ 2 := rfl
    rw [hr_eq, hsqrt_Psi]
    dsimp [z]
    rw [hPsi_AB]
    have h1 : (c - 2 * x) * ((A + B) ^ 2)⁻¹ = (B - A) / (A + B) := by
      have hfac : B ^ 2 - A ^ 2 = (B - A) * (A + B) := by ring
      rw [← hBA_sq, hfac]
      field_simp [ne_of_gt hAB_pos]
    rw [h1]
    have hA_def : 2 * (Real.sqrt x / (A + B)) * Real.cos φ = 2 * A / (A + B) := by
      dsimp [A]; ring
    rw [hA_def]
    field_simp [ne_of_gt hAB_pos]; ring
  have hr_le : r ≤ (2 * Real.cos φ)⁻¹ := by
    have hsq : r ^ 2 ≤ ((2 * Real.cos φ)⁻¹) ^ 2 := by
      rw [hr_sq, inv_pow]
      dsimp [z]
      rw [show x * (unipSpectralVal c x φ)⁻¹ = x / unipSpectralVal c x φ by ring,
        div_le_iff₀ hPsi_pos]
      have hmul : (2 * Real.cos φ) ^ 2 = 4 * Real.cos φ ^ 2 := by ring
      rw [hmul, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    nlinarith [inv_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 2) hcos_pos)]
  have hr_iff : r = (2 * Real.cos φ)⁻¹ ↔ 2 * x = c := by
    rw [← h4_iff]
    constructor
    · intro heq
      have hsq : r ^ 2 = ((2 * Real.cos φ)⁻¹) ^ 2 := by rw [heq]
      rw [hr_sq, inv_pow] at hsq
      dsimp [z] at hsq
      have h1 : x / unipSpectralVal c x φ = 1 / (4 * Real.cos φ ^ 2) := by
        simpa [div_eq_mul_inv, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using hsq
      have h2 := (div_eq_div_iff (ne_of_gt hPsi_pos) (by positivity)).mp h1
      linarith
    · intro hPsi_eq
      have hsq : r ^ 2 = ((2 * Real.cos φ)⁻¹) ^ 2 := by
        rw [hr_sq, inv_pow]
        dsimp [z]; rw [hPsi_eq]
        field_simp [ne_of_gt hx, ne_of_gt hcos_pos]; ring
      nlinarith [inv_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 2) hcos_pos)]
  exact ⟨hr_pos, hr_sq, hlin, hr_le, hr_iff⟩

private lemma unipSecularR_strictMonoOn {c x : ℝ} (hx : 0 < x) (h2x : 2 * x ≤ c) :
    StrictMonoOn (unipSecularR c x) (Set.Ico 0 (Real.pi / 2)) := by
  intro φ₁ h1 φ₂ h2 hlt
  have hPsi_lt := unipSpectralVal_strictAntiOn hx h2x h1 h2 hlt
  have hPsi2_pos := (unipSpectralVal_spec hx h2x h2.1 h2.2).1
  unfold unipSecularR
  exact Real.sqrt_lt_sqrt (le_of_lt (div_pos hx (lt_trans hPsi2_pos hPsi_lt)))
    (div_lt_div_of_pos_left hx hPsi2_pos hPsi_lt)

/-- Exact Chebyshev sine representation of `pathPoly c x z k`. -/
private lemma pathPoly_mul_sin {c x z r φ : ℝ}
    (ha : 1 - (c - 2 * x) * z = 2 * r * Real.cos φ) (hb : x * z = r ^ 2) :
    ∀ k : ℕ, pathPoly c x z k * Real.sin φ = r ^ k * Real.sin (((k : ℝ) + 1) * φ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [pathPoly]
    | 1 =>
      simp only [pathPoly, ha, Nat.cast_one, pow_one]
      have h2 : (1 + 1 : ℝ) * φ = 2 * φ := by ring
      rw [h2, Real.sin_two_mul]; ring
    | m + 2 =>
      simp only [pathPoly]
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      rw [ha, hb, sub_mul,
        show 2 * r * Real.cos φ * pathPoly c x z (m + 1) * Real.sin φ =
          2 * r * Real.cos φ * (pathPoly c x z (m + 1) * Real.sin φ) by ring, h1,
        show r ^ 2 * pathPoly c x z m * Real.sin φ =
          r ^ 2 * (pathPoly c x z m * Real.sin φ) by ring, h0]
      have htrig : 2 * Real.cos φ * Real.sin ((((m + 1 : ℕ) : ℝ) + 1) * φ) -
          Real.sin (((m : ℝ) + 1) * φ) = Real.sin ((((m + 2 : ℕ) : ℝ) + 1) * φ) := by
        have hadd := Real.sin_add ((((m : ℝ) + 2) * φ)) φ
        have hsub := Real.sin_sub ((((m : ℝ) + 2) * φ)) φ
        have hA : (((m + 1 : ℕ) : ℝ) + 1) * φ = ((m : ℝ) + 2) * φ := by push_cast; ring
        have hB : ((m : ℝ) + 2) * φ + φ = (((m + 2 : ℕ) : ℝ) + 1) * φ := by push_cast; ring
        have hC : ((m : ℝ) + 2) * φ - φ = ((m : ℝ) + 1) * φ := by ring
        rw [hA, ← hB, ← hC, hadd, hsub]; ring
      have hlhs : 2 * r * Real.cos φ * (r ^ (m + 1) * Real.sin ((((m + 1 : ℕ) : ℝ) + 1) * φ)) -
          r ^ 2 * (r ^ m * Real.sin (((m : ℝ) + 1) * φ)) =
          r ^ (m + 2) * (2 * Real.cos φ * Real.sin ((((m + 1 : ℕ) : ℝ) + 1) * φ) -
            Real.sin (((m : ℝ) + 1) * φ)) := by
        rw [pow_succ, pow_succ]; ring
      rw [hlhs, htrig]

/-- Exact cosine representation of `cyclePoly t c x z` on `(0, π / 2)`. -/
private lemma cyclePoly_eq_cos {t : ℕ} (ht : 2 ≤ t) {c x φ : ℝ}
    (hx : 0 < x) (h2x : 2 * x ≤ c) (hφ0 : 0 < φ) (hφ1 : φ < Real.pi / 2) :
    cyclePoly t c x (unipSpectralVal c x φ)⁻¹ =
      2 * (unipSecularR c x φ) ^ t * Real.cos ((t : ℝ) * φ) := by
  rcases unipSecularR_spec hx h2x (le_of_lt hφ0) hφ1 with ⟨_, hr_sq, ha, _, _⟩
  set r := unipSecularR c x φ
  set z := (unipSpectralVal c x φ)⁻¹
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  have hDt := pathPoly_mul_sin ha hr_sq.symm t
  have hDt2 := pathPoly_mul_sin ha hr_sq.symm (t - 2)
  have hmul : cyclePoly t c x z * Real.sin φ =
      2 * r ^ t * Real.cos ((t : ℝ) * φ) * Real.sin φ := by
    unfold cyclePoly
    rw [sub_mul, hDt, mul_assoc, hDt2, ← hr_sq]
    have hpow : r ^ 2 * r ^ (t - 2) = r ^ t := by
      rw [← pow_add, show 2 + (t - 2) = t by omega]
    have hsub_cast : ((t - 2 : ℕ) : ℝ) + 1 = (t : ℝ) - 1 := by
      rw [Nat.cast_sub ht]; push_cast; ring
    rw [hsub_cast]
    have htrig : Real.sin (((t : ℝ) + 1) * φ) - Real.sin (((t : ℝ) - 1) * φ) =
        2 * Real.cos ((t : ℝ) * φ) * Real.sin φ := by
      have h1 := Real.sin_add ((t : ℝ) * φ) φ
      have h2 := Real.sin_sub ((t : ℝ) * φ) φ
      have hA : ((t : ℝ) + 1) * φ = (t : ℝ) * φ + φ := by ring
      have hB : ((t : ℝ) - 1) * φ = (t : ℝ) * φ - φ := by ring
      rw [hA, hB, h1, h2]; ring
    calc r ^ t * Real.sin (((t : ℝ) + 1) * φ) - r ^ 2 * (r ^ (t - 2) * Real.sin (((t : ℝ) - 1) * φ))
        = r ^ t * (Real.sin (((t : ℝ) + 1) * φ) - Real.sin (((t : ℝ) - 1) * φ)) := by
          rw [← mul_assoc, hpow]; ring
      _ = r ^ t * (2 * Real.cos ((t : ℝ) * φ) * Real.sin φ) := by rw [htrig]
      _ = 2 * r ^ t * Real.cos ((t : ℝ) * φ) * Real.sin φ := by ring
  exact mul_right_cancel₀ (ne_of_gt hsin_pos) hmul

/-- Exact trigonometric secular representation of `uniformPathPoly t c x z` on `(0, π / 2)`. -/
private lemma uniformPathPoly_mul_sin {t : ℕ} (ht : 2 ≤ t) {c x φ : ℝ}
    (hx : 0 < x) (h2x : 2 * x ≤ c) (hφ0 : 0 < φ) (hφ1 : φ < Real.pi / 2) :
    uniformPathPoly t c x (unipSpectralVal c x φ)⁻¹ * Real.sin φ =
      (unipSecularR c x φ) ^ t * unipSecularEq t c x φ := by
  rcases unipSecularR_spec hx h2x (le_of_lt hφ0) hφ1 with ⟨_, hr_sq, ha, _, _⟩
  set r := unipSecularR c x φ
  set z := (unipSpectralVal c x φ)⁻¹
  have hDt := pathPoly_mul_sin ha hr_sq.symm t
  have hDt1 := pathPoly_mul_sin ha hr_sq.symm (t - 1)
  have hDt2 := pathPoly_mul_sin ha hr_sq.symm (t - 2)
  unfold uniformPathPoly unipSecularEq
  rw [add_mul, sub_mul, hDt, show 2 * x * z * pathPoly c x z (t - 1) * Real.sin φ =
      2 * (x * z) * (pathPoly c x z (t - 1) * Real.sin φ) by ring, hDt1,
    show (x * z) ^ 2 * pathPoly c x z (t - 2) * Real.sin φ =
      (x * z) ^ 2 * (pathPoly c x z (t - 2) * Real.sin φ) by ring, hDt2, ← hr_sq]
  have h1 : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by rw [Nat.cast_sub (by omega : 1 ≤ t)]; push_cast; ring
  have h2 : ((t - 2 : ℕ) : ℝ) + 1 = (t : ℝ) - 1 := by rw [Nat.cast_sub ht]; push_cast; ring
  have hp1 : r ^ 2 * r ^ (t - 1) = r ^ t * r := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  have hp2 : (r ^ 2) ^ 2 * r ^ (t - 2) = r ^ t * r ^ 2 := by
    rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  rw [h1, h2]
  calc r ^ t * Real.sin (((t : ℝ) + 1) * φ) - 2 * r ^ 2 * (r ^ (t - 1) * Real.sin ((t : ℝ) * φ)) +
        (r ^ 2) ^ 2 * (r ^ (t - 2) * Real.sin (((t : ℝ) - 1) * φ))
      = r ^ t * Real.sin (((t : ℝ) + 1) * φ) - 2 * (r ^ 2 * r ^ (t - 1)) * Real.sin ((t : ℝ) * φ) +
        ((r ^ 2) ^ 2 * r ^ (t - 2)) * Real.sin (((t : ℝ) - 1) * φ) := by ring
    _ = r ^ t * Real.sin (((t : ℝ) + 1) * φ) - 2 * (r ^ t * r) * Real.sin ((t : ℝ) * φ) +
        (r ^ t * r ^ 2) * Real.sin (((t : ℝ) - 1) * φ) := by rw [hp1, hp2]
    _ = r ^ t * (Real.sin (((t : ℝ) + 1) * φ) - 2 * r * Real.sin ((t : ℝ) * φ) +
        r ^ 2 * Real.sin (((t : ℝ) - 1) * φ)) := by ring

end SpectralBasics

/-! ### 3. Root Locations, Zero-Calculus Secular Uniqueness, Sandwich, and Limit -/

section MainTheorem3

/-- Surjectivity of `φ ↦ (Ψ(c, x; φ))⁻¹` onto `((Ψ(0))⁻¹, (Ψ(φ₀))⁻¹]` via IVT. -/
private lemma spectral_inv_surj {c x φ₀ z : ℝ} (hx : 0 < x) (h2x : 2 * x ≤ c)
    (hφ₀0 : 0 < φ₀) (hφ₀1 : φ₀ < Real.pi / 2)
    (hz_gt : (unipSpectralVal c x 0)⁻¹ < z) (hz_lt : z < (unipSpectralVal c x φ₀)⁻¹) :
    ∃ φ : ℝ, 0 < φ ∧ φ < φ₀ ∧ (unipSpectralVal c x φ)⁻¹ = z := by
  have hcont_inv : ContinuousOn (fun φ => (unipSpectralVal c x φ)⁻¹) (Set.Icc 0 φ₀) := by
    refine ContinuousOn.inv₀ (unipSpectralVal_continuous c x).continuousOn ?_
    intro φ hφ
    exact ne_of_gt (unipSpectralVal_spec hx h2x hφ.1 (lt_of_le_of_lt hφ.2 hφ₀1)).1
  have hmem : z ∈ Set.Icc (unipSpectralVal c x 0)⁻¹ (unipSpectralVal c x φ₀)⁻¹ :=
    ⟨le_of_lt hz_gt, le_of_lt hz_lt⟩
  rcases intermediate_value_Icc (le_of_lt hφ₀0) hcont_inv hmem with ⟨φ, ⟨hφ0, hφle⟩, hφeq⟩
  have hφ_pos : 0 < φ := lt_of_le_of_ne hφ0 (fun h => by rw [← h] at hφeq; linarith)
  have hφ_lt : φ < φ₀ := lt_of_le_of_ne hφle (fun h => by rw [h] at hφeq; linarith)
  exact ⟨φ, hφ_pos, hφ_lt, hφeq⟩

private lemma thetaPath_eq {t : ℕ} (ht : 3 ≤ t) {c x : ℝ} (hx : 0 < x) (h2x : 2 * x ≤ c) :
    thetaPath t c x = unipSpectralVal c x (Real.pi / ((t : ℝ) + 1)) := by
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  set φ₀ : ℝ := Real.pi / ((t : ℝ) + 1)
  have hφ₀0 : 0 < φ₀ := div_pos Real.pi_pos ht1_pos
  have hφ₀1 : φ₀ < Real.pi / 2 := by
    dsimp [φ₀]; rw [div_lt_div_iff₀ ht1_pos (by norm_num : (0 : ℝ) < 2)]
    have : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    nlinarith [Real.pi_pos]
  set z₀ : ℝ := (unipSpectralVal c x φ₀)⁻¹
  have hPsi_pos : 0 < unipSpectralVal c x φ₀ := (unipSpectralVal_spec hx h2x (le_of_lt hφ₀0) hφ₀1).1
  have hz₀_pos : 0 < z₀ := inv_pos.mpr hPsi_pos
  have hzero : pathPoly c x z₀ t = 0 := by
    rcases unipSecularR_spec hx h2x (le_of_lt hφ₀0) hφ₀1 with ⟨_, hr_sq, ha, _, _⟩
    have hmul := pathPoly_mul_sin ha hr_sq.symm t
    have hsin_zero : Real.sin (((t : ℝ) + 1) * φ₀) = 0 := by
      dsimp [φ₀]; rw [mul_div_cancel₀ _ (ne_of_gt ht1_pos), Real.sin_pi]
    have hsin_pos : 0 < Real.sin φ₀ := Real.sin_pos_of_pos_of_lt_pi hφ₀0 (by linarith [Real.pi_pos])
    rw [hsin_zero, mul_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (ne_of_gt hsin_pos)
  have hpos_lt : ∀ z, 0 ≤ z → z < z₀ → 0 < pathPoly c x z t := by
    intro z hz0 hzlt
    by_cases hhyp : z ≤ (unipSpectralVal c x 0)⁻¹
    · rw [unipSpectralVal_zero] at hhyp
      exact (hyperbolic_band_pos ht hx h2x hz0 hhyp).1
    · push Not at hhyp
      rcases spectral_inv_surj hx h2x hφ₀0 hφ₀1 hhyp hzlt with ⟨φ, hφ0, hφlt, rfl⟩
      rcases unipSecularR_spec hx h2x (le_of_lt hφ0) (lt_trans hφlt hφ₀1) with ⟨hr0, hr_sq, ha, _, _⟩
      have hmul := pathPoly_mul_sin ha hr_sq.symm t
      have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [hφlt, hφ₀1, Real.pi_pos])
      have harg_pos : 0 < ((t : ℝ) + 1) * φ := mul_pos ht1_pos hφ0
      have harg_lt : ((t : ℝ) + 1) * φ < Real.pi := by
        have := mul_lt_mul_of_pos_left hφlt ht1_pos
        dsimp [φ₀] at this; rwa [mul_div_cancel₀ _ (ne_of_gt ht1_pos)] at this
      have hsin_t1 : 0 < Real.sin (((t : ℝ) + 1) * φ) := Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
      have hrhs_pos : 0 < (unipSecularR c x φ) ^ t * Real.sin (((t : ℝ) + 1) * φ) :=
        mul_pos (pow_pos hr0 t) hsin_t1
      nlinarith
  have hroot_eq : smallestPosRoot (fun z => pathPoly c x z t) = z₀ := by
    rcases smallestPosRoot_spec (pathPoly_continuous c x t)
        (by rw [pathPoly_zero]; norm_num) ⟨z₀, hz₀_pos, le_of_eq hzero⟩ with
      ⟨hρ0, hρzero, hρmin, _⟩
    exact le_antisymm (hρmin z₀ hz₀_pos hzero) (by
      by_contra hlt; push Not at hlt; linarith [hpos_lt _ (le_of_lt hρ0) hlt])
  simp [thetaPath, growthRate, hroot_eq, z₀]

private lemma thetaCycle_eq {t : ℕ} (ht : 3 ≤ t) {c x : ℝ} (hx : 0 < x) (h2x : 2 * x ≤ c) :
    thetaCycle t c x = unipSpectralVal c x (Real.pi / (2 * (t : ℝ))) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  set φ₀ : ℝ := Real.pi / (2 * (t : ℝ))
  have hφ₀0 : 0 < φ₀ := div_pos Real.pi_pos (by linarith)
  have hφ₀1 : φ₀ < Real.pi / 2 := by
    dsimp [φ₀]; rw [div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
    have : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    nlinarith [Real.pi_pos]
  set z₀ : ℝ := (unipSpectralVal c x φ₀)⁻¹
  have hPsi_pos : 0 < unipSpectralVal c x φ₀ := (unipSpectralVal_spec hx h2x (le_of_lt hφ₀0) hφ₀1).1
  have hz₀_pos : 0 < z₀ := inv_pos.mpr hPsi_pos
  have hzero : cyclePoly t c x z₀ = 0 := by
    rw [cyclePoly_eq_cos (by omega) hx h2x hφ₀0 hφ₀1]
    have harg : (t : ℝ) * φ₀ = Real.pi / 2 := by dsimp [φ₀]; field_simp [ne_of_gt ht_pos]
    rw [harg, Real.cos_pi_div_two, mul_zero]
  have hpos_lt : ∀ z, 0 ≤ z → z < z₀ → 0 < cyclePoly t c x z := by
    intro z hz0 hzlt
    by_cases hhyp : z ≤ (unipSpectralVal c x 0)⁻¹
    · rw [unipSpectralVal_zero] at hhyp
      exact (hyperbolic_band_pos ht hx h2x hz0 hhyp).2.1
    · push Not at hhyp
      rcases spectral_inv_surj hx h2x hφ₀0 hφ₀1 hhyp hzlt with ⟨φ, hφ0, hφlt, rfl⟩
      rw [cyclePoly_eq_cos (by omega) hx h2x hφ0 (lt_trans hφlt hφ₀1)]
      have hr0 := (unipSecularR_spec hx h2x (le_of_lt hφ0) (lt_trans hφlt hφ₀1)).1
      have harg_lt : (t : ℝ) * φ < Real.pi / 2 := by
        have := mul_lt_mul_of_pos_left hφlt ht_pos
        have hEq : (t : ℝ) * φ₀ = Real.pi / 2 := by dsimp [φ₀]; field_simp [ne_of_gt ht_pos]
        linarith
      have hcos_pos : 0 < Real.cos ((t : ℝ) * φ) :=
        Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], harg_lt⟩
      exact mul_pos (mul_pos (by norm_num) (pow_pos hr0 t)) hcos_pos
  have hroot_eq : smallestPosRoot (cyclePoly t c x) = z₀ := by
    rcases smallestPosRoot_spec (cyclePoly_continuous t c x)
        (by rw [cyclePoly_zero]; norm_num) ⟨z₀, hz₀_pos, le_of_eq hzero⟩ with
      ⟨hρ0, hρzero, hρmin, _⟩
    exact le_antisymm (hρmin z₀ hz₀_pos hzero) (by
      by_contra hlt; push Not at hlt; linarith [hpos_lt _ (le_of_lt hρ0) hlt])
  simp [thetaCycle, growthRate, hroot_eq, z₀]

/-- Auxiliary quadratic `f(t, φ, r) = sin((t+1)φ) - 2 r sin(t φ) + r² sin((t-1)φ)`. -/
private noncomputable def secularQuad (t : ℕ) (φ r : ℝ) : ℝ :=
  Real.sin (((t : ℝ) + 1) * φ) - 2 * r * Real.sin ((t : ℝ) * φ) + r ^ 2 * Real.sin (((t : ℝ) - 1) * φ)

/-- Key algebraic identity: `4 cos² φ · f(t, φ, (2 cos φ)⁻¹) = sin((t + 3) φ)`. -/
private lemma secularQuad_at_half_sec (t : ℕ) {φ : ℝ} (hcos : Real.cos φ ≠ 0) :
    4 * Real.cos φ ^ 2 * secularQuad t φ (2 * Real.cos φ)⁻¹ = Real.sin (((t : ℝ) + 3) * φ) := by
  unfold secularQuad
  have h1 : 4 * Real.cos φ ^ 2 * (2 * (2 * Real.cos φ)⁻¹ * Real.sin ((t : ℝ) * φ)) =
      4 * Real.cos φ * Real.sin ((t : ℝ) * φ) := by field_simp [hcos]
  have h2 : 4 * Real.cos φ ^ 2 * (((2 * Real.cos φ)⁻¹) ^ 2 * Real.sin (((t : ℝ) - 1) * φ)) =
      Real.sin (((t : ℝ) - 1) * φ) := by field_simp [hcos]; ring
  have hexp : 4 * Real.cos φ ^ 2 * (Real.sin (((t : ℝ) + 1) * φ) -
      2 * (2 * Real.cos φ)⁻¹ * Real.sin ((t : ℝ) * φ) +
      ((2 * Real.cos φ)⁻¹) ^ 2 * Real.sin (((t : ℝ) - 1) * φ)) =
      4 * Real.cos φ ^ 2 * Real.sin (((t : ℝ) + 1) * φ) -
      4 * Real.cos φ * Real.sin ((t : ℝ) * φ) + Real.sin (((t : ℝ) - 1) * φ) := by
    rw [mul_add, mul_sub, h1, h2]
  rw [hexp]
  have hid1 : 2 * Real.cos φ * Real.sin (((t : ℝ) + 1) * φ) =
      Real.sin (((t : ℝ) + 2) * φ) + Real.sin ((t : ℝ) * φ) := by
    have ha := Real.sin_add (((t : ℝ) + 1) * φ) φ
    have hs := Real.sin_sub (((t : ℝ) + 1) * φ) φ
    have hA : ((t : ℝ) + 1) * φ + φ = ((t : ℝ) + 2) * φ := by ring
    have hB : ((t : ℝ) + 1) * φ - φ = (t : ℝ) * φ := by ring
    rw [hA] at ha; rw [hB] at hs; linarith
  have hid2 : 2 * Real.cos φ * Real.sin (((t : ℝ) + 2) * φ) =
      Real.sin (((t : ℝ) + 3) * φ) + Real.sin (((t : ℝ) + 1) * φ) := by
    have ha := Real.sin_add (((t : ℝ) + 2) * φ) φ
    have hs := Real.sin_sub (((t : ℝ) + 2) * φ) φ
    have hA : ((t : ℝ) + 2) * φ + φ = ((t : ℝ) + 3) * φ := by ring
    have hB : ((t : ℝ) + 2) * φ - φ = ((t : ℝ) + 1) * φ := by ring
    rw [hA] at ha; rw [hB] at hs; linarith
  have hid3 : 2 * Real.cos φ * Real.sin ((t : ℝ) * φ) =
      Real.sin (((t : ℝ) + 1) * φ) + Real.sin (((t : ℝ) - 1) * φ) := by
    have ha := Real.sin_add ((t : ℝ) * φ) φ
    have hs := Real.sin_sub ((t : ℝ) * φ) φ
    have hA : (t : ℝ) * φ + φ = ((t : ℝ) + 1) * φ := by ring
    have hB : (t : ℝ) * φ - φ = ((t : ℝ) - 1) * φ := by ring
    rw [hA] at ha; rw [hB] at hs; linarith
  have hstep : 4 * Real.cos φ ^ 2 * Real.sin (((t : ℝ) + 1) * φ) =
      2 * Real.cos φ * (2 * Real.cos φ * Real.sin (((t : ℝ) + 1) * φ)) := by ring
  rw [hstep, hid1, mul_add, hid2]; linarith [hid3]

/-- `r ↦ secularQuad t φ r` is strictly decreasing on `[0, (2 cos φ)⁻¹]` for `0 < φ < π / (t + 1)`. -/
private lemma secularQuad_strictAnti_in_r {t : ℕ} (ht : 3 ≤ t) {φ r₁ r₂ : ℝ}
    (hφ0 : 0 < φ) (hφ1 : φ < Real.pi / ((t : ℝ) + 1))
    (_hr1 : 0 ≤ r₁) (hrlt : r₁ < r₂) (hr2 : r₂ ≤ (2 * Real.cos φ)⁻¹) :
    secularQuad t φ r₂ < secularQuad t φ r₁ := by
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have ht_ge3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hφ_half : φ < Real.pi / 2 := lt_trans hφ1 (by
    rw [div_lt_div_iff₀ ht1_pos (by norm_num : (0 : ℝ) < 2)]; nlinarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ_half⟩
  have ht1φ_lt : ((t : ℝ) + 1) * φ < Real.pi := by
    have := mul_lt_mul_of_pos_left hφ1 ht1_pos
    rwa [mul_div_cancel₀ _ (ne_of_gt ht1_pos)] at this
  have hsin_t1 : 0 < Real.sin (((t : ℝ) + 1) * φ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos ht1_pos hφ0) ht1φ_lt
  have hsin_tm1 : 0 < Real.sin (((t : ℝ) - 1) * φ) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
  have hsum_le : r₁ + r₂ ≤ (Real.cos φ)⁻¹ := by
    have hhalf : (2 * Real.cos φ)⁻¹ + (2 * Real.cos φ)⁻¹ = (Real.cos φ)⁻¹ := by
      field_simp [ne_of_gt hcos_pos]; ring
    linarith
  have htrig : 2 * Real.cos φ * Real.sin ((t : ℝ) * φ) - Real.sin (((t : ℝ) - 1) * φ) =
      Real.sin (((t : ℝ) + 1) * φ) := by
    have ha := Real.sin_add ((t : ℝ) * φ) φ
    have hs := Real.sin_sub ((t : ℝ) * φ) φ
    have hA : (t : ℝ) * φ + φ = ((t : ℝ) + 1) * φ := by ring
    have hB : (t : ℝ) * φ - φ = ((t : ℝ) - 1) * φ := by ring
    rw [hA] at ha; rw [hB] at hs; linarith
  have hfac_pos : 0 < 2 * Real.sin ((t : ℝ) * φ) - (r₁ + r₂) * Real.sin (((t : ℝ) - 1) * φ) := by
    have hmul : (r₁ + r₂) * Real.sin (((t : ℝ) - 1) * φ) ≤ (Real.cos φ)⁻¹ * Real.sin (((t : ℝ) - 1) * φ) :=
      mul_le_mul_of_nonneg_right hsum_le (le_of_lt hsin_tm1)
    have hpos_div : 0 < 2 * Real.sin ((t : ℝ) * φ) - (Real.cos φ)⁻¹ * Real.sin (((t : ℝ) - 1) * φ) := by
      have hEq : Real.cos φ * (2 * Real.sin ((t : ℝ) * φ) - (Real.cos φ)⁻¹ * Real.sin (((t : ℝ) - 1) * φ)) =
          Real.sin (((t : ℝ) + 1) * φ) := by
        rw [mul_sub,
          show Real.cos φ * ((Real.cos φ)⁻¹ * Real.sin (((t : ℝ) - 1) * φ)) =
            (Real.cos φ * (Real.cos φ)⁻¹) * Real.sin (((t : ℝ) - 1) * φ) by ring,
          mul_inv_cancel₀ (ne_of_gt hcos_pos), one_mul]
        linarith
      nlinarith
    linarith
  have hdiff : secularQuad t φ r₁ - secularQuad t φ r₂ =
      (r₂ - r₁) * (2 * Real.sin ((t : ℝ) * φ) - (r₁ + r₂) * Real.sin (((t : ℝ) - 1) * φ)) := by
    unfold secularQuad; ring
  have : 0 < secularQuad t φ r₁ - secularQuad t φ r₂ := by
    rw [hdiff]; exact mul_pos (sub_pos.mpr hrlt) hfac_pos
  linarith

/-- Zero-calculus strict monotonicity of `φ ↦ unipSecularEq t c x φ / sin(t φ)` on `[π/(t+3), π/(t+1))`. -/
private lemma unipSecularDivSin_strictAntiOn {t : ℕ} (ht : 3 ≤ t) {c x : ℝ}
    (hx : 0 < x) (h2x : 2 * x ≤ c) :
    StrictAntiOn (fun φ => unipSecularEq t c x φ / Real.sin ((t : ℝ) * φ))
      (Set.Ico (Real.pi / ((t : ℝ) + 3)) (Real.pi / ((t : ℝ) + 1))) := by
  intro φ₁ h1 φ₂ h2 hlt
  have ht_ge3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by linarith
  have ht3_pos : (0 : ℝ) < (t : ℝ) + 3 := by linarith
  have hφ₁0 : 0 < φ₁ := lt_of_lt_of_le (div_pos Real.pi_pos ht3_pos) h1.1
  have hφ₂0 : 0 < φ₂ := lt_trans hφ₁0 hlt
  have hφ₂_qtr : φ₂ < Real.pi / 4 := lt_of_lt_of_le h2.2 (by
    rw [div_le_div_iff₀ ht1_pos (by norm_num : (0 : ℝ) < 4)]; nlinarith [Real.pi_pos])
  have hφ₁_half : φ₁ < Real.pi / 2 := by linarith [Real.pi_pos]
  have hφ₂_half : φ₂ < Real.pi / 2 := by linarith [Real.pi_pos]
  set r₁ := unipSecularR c x φ₁
  set r₂ := unipSecularR c x φ₂
  rcases unipSecularR_spec hx h2x (le_of_lt hφ₁0) hφ₁_half with ⟨hr₁0, _, _, hr₁_le, _⟩
  rcases unipSecularR_spec hx h2x (le_of_lt hφ₂0) hφ₂_half with ⟨hr₂0, _, _, hr₂_le, _⟩
  have hr_lt : r₁ < r₂ := unipSecularR_strictMonoOn hx h2x ⟨le_of_lt hφ₁0, hφ₁_half⟩ ⟨le_of_lt hφ₂0, hφ₂_half⟩ hlt
  have htφ₁_ge : Real.pi / 2 ≤ (t : ℝ) * φ₁ := by
    have hmul := mul_le_mul_of_nonneg_left h1.1 (le_of_lt ht_pos)
    have hfrac : Real.pi / 2 ≤ (t : ℝ) * (Real.pi / ((t : ℝ) + 3)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) ht3_pos]
      nlinarith [Real.pi_pos]
    linarith
  have htφ₂_lt : (t : ℝ) * φ₂ < Real.pi := by
    have hmul := mul_lt_mul_of_pos_left h2.2 ht_pos
    have hfrac : (t : ℝ) * (Real.pi / ((t : ℝ) + 1)) < Real.pi := by
      rw [← mul_div_assoc, div_lt_iff₀ ht1_pos]; nlinarith [Real.pi_pos]
    linarith
  have hsin_t1 : 0 < Real.sin ((t : ℝ) * φ₁) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by nlinarith)
  have hsin_t2 : 0 < Real.sin ((t : ℝ) * φ₂) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos ht_pos hφ₂0) htφ₂_lt
  -- Step 1: Fix φ₂ and increase r₁ → r₂
  have hstep1 : secularQuad t φ₂ r₂ / Real.sin ((t : ℝ) * φ₂) <
      secularQuad t φ₂ r₁ / Real.sin ((t : ℝ) * φ₂) :=
    div_lt_div_of_pos_right (secularQuad_strictAnti_in_r ht hφ₂0 h2.2 (le_of_lt hr₁0) hr_lt hr₂_le) hsin_t2
  -- Step 2: Fix r₁ and increase φ₁ → φ₂
  have hrewrite : ∀ φ : ℝ, Real.sin ((t : ℝ) * φ) ≠ 0 →
      secularQuad t φ r₁ / Real.sin ((t : ℝ) * φ) =
        (1 + r₁ ^ 2) * Real.cos φ - 2 * r₁ +
          (1 - r₁ ^ 2) * Real.sin φ * (Real.cos ((t : ℝ) * φ) / Real.sin ((t : ℝ) * φ)) := by
    intro φ hsne
    unfold secularQuad
    have ha := Real.sin_add ((t : ℝ) * φ) φ
    have hs := Real.sin_sub ((t : ℝ) * φ) φ
    have hA : ((t : ℝ) + 1) * φ = (t : ℝ) * φ + φ := by ring
    have hB : ((t : ℝ) - 1) * φ = (t : ℝ) * φ - φ := by ring
    rw [hA, hB, ha, hs]
    field_simp [hsne]; ring
  have hstep2 : secularQuad t φ₂ r₁ / Real.sin ((t : ℝ) * φ₂) <
      secularQuad t φ₁ r₁ / Real.sin ((t : ℝ) * φ₁) := by
    rw [hrewrite φ₂ (ne_of_gt hsin_t2), hrewrite φ₁ (ne_of_gt hsin_t1)]
    have hcos_lt : Real.cos φ₂ < Real.cos φ₁ :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (le_of_lt hφ₁0) (by linarith [Real.pi_pos]) hlt
    have hsin_lt : Real.sin φ₁ < Real.sin φ₂ :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (le_of_lt hφ₂_half) hlt
    have hsin1_pos : 0 < Real.sin φ₁ := Real.sin_pos_of_pos_of_lt_pi hφ₁0 (by linarith [Real.pi_pos])
    have hr1_lt1 : r₁ < 1 := by
      have hcos_gt : Real.sqrt 2 / 2 < Real.cos φ₁ := by
        rw [← Real.cos_pi_div_four]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi (le_of_lt hφ₁0) (by linarith [Real.pi_pos]) (lt_trans hlt hφ₂_qtr)
      have h2cos_gt1 : 1 < 2 * Real.cos φ₁ := by
        have : (1 : ℝ) < Real.sqrt 2 := by
          rw [Real.lt_sqrt (by norm_num)]; norm_num
        linarith
      exact lt_of_le_of_lt hr₁_le ((inv_lt_one₀ (by linarith)).mpr h2cos_gt1)
    have h1mr1_pos : 0 < 1 - r₁ ^ 2 := by nlinarith
    have hcot1_le0 : Real.cos ((t : ℝ) * φ₁) / Real.sin ((t : ℝ) * φ₁) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (Real.cos_nonpos_of_pi_div_two_le_of_le htφ₁_ge (by nlinarith [Real.pi_pos]))
        (le_of_lt hsin_t1)
    have hcot_lt : Real.cos ((t : ℝ) * φ₂) / Real.sin ((t : ℝ) * φ₂) <
        Real.cos ((t : ℝ) * φ₁) / Real.sin ((t : ℝ) * φ₁) := by
      have hdiff : Real.cos ((t : ℝ) * φ₁) / Real.sin ((t : ℝ) * φ₁) -
          Real.cos ((t : ℝ) * φ₂) / Real.sin ((t : ℝ) * φ₂) =
          Real.sin ((t : ℝ) * (φ₂ - φ₁)) / (Real.sin ((t : ℝ) * φ₁) * Real.sin ((t : ℝ) * φ₂)) := by
        have hsub := Real.sin_sub ((t : ℝ) * φ₂) ((t : ℝ) * φ₁)
        have harg : (t : ℝ) * φ₂ - (t : ℝ) * φ₁ = (t : ℝ) * (φ₂ - φ₁) := by ring
        rw [← harg, hsub]; field_simp [ne_of_gt hsin_t1, ne_of_gt hsin_t2]
      have harg_pos : 0 < (t : ℝ) * (φ₂ - φ₁) := mul_pos ht_pos (sub_pos.mpr hlt)
      have harg_lt : (t : ℝ) * (φ₂ - φ₁) < Real.pi := by nlinarith [Real.pi_pos]
      have hpos : 0 < Real.sin ((t : ℝ) * (φ₂ - φ₁)) / (Real.sin ((t : ℝ) * φ₁) * Real.sin ((t : ℝ) * φ₂)) :=
        div_pos (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt) (mul_pos hsin_t1 hsin_t2)
      linarith
    have hprod_lt : Real.sin φ₂ * (Real.cos ((t : ℝ) * φ₂) / Real.sin ((t : ℝ) * φ₂)) <
        Real.sin φ₁ * (Real.cos ((t : ℝ) * φ₁) / Real.sin ((t : ℝ) * φ₁)) := by
      nlinarith
    have hterm1 : (1 + r₁ ^ 2) * Real.cos φ₂ < (1 + r₁ ^ 2) * Real.cos φ₁ :=
      mul_lt_mul_of_pos_left hcos_lt (by positivity)
    have hterm3 : (1 - r₁ ^ 2) * Real.sin φ₂ * (Real.cos ((t : ℝ) * φ₂) / Real.sin ((t : ℝ) * φ₂)) <
        (1 - r₁ ^ 2) * Real.sin φ₁ * (Real.cos ((t : ℝ) * φ₁) / Real.sin ((t : ℝ) * φ₁)) := by
      have := mul_lt_mul_of_pos_left hprod_lt h1mr1_pos
      linarith
    linarith
  exact lt_trans hstep1 hstep2

/-- **Main Theorem 3 (Complete Spectral Theory of General Uniform Paths).** -/
theorem mainTheorem3 : MainTheorem3_Prop := by
  have hmain : ∀ t : ℕ, 3 ≤ t → ∀ c x : ℝ, 0 < x → 2 * x ≤ c →
      (∃! φ : ℝ,
        Real.pi / ((t : ℝ) + 3) ≤ φ ∧ φ < Real.pi / ((t : ℝ) + 1) ∧
        unipSecularEq t c x φ = 0) ∧
      (∀ φ : ℝ,
        Real.pi / ((t : ℝ) + 3) ≤ φ → φ < Real.pi / ((t : ℝ) + 1) →
        unipSecularEq t c x φ = 0 →
        thetaUniformPath t c x = unipSpectralVal c x φ ∧
        thetaPath t c x = unipSpectralVal c x (Real.pi / ((t : ℝ) + 1)) ∧
        thetaCycle t c x = unipSpectralVal c x (Real.pi / (2 * (t : ℝ))) ∧
        thetaPath t c x < thetaUniformPath t c x ∧
        thetaUniformPath t c x ≤ unipSpectralVal c x (Real.pi / ((t : ℝ) + 3)) ∧
        (thetaUniformPath t c x = unipSpectralVal c x (Real.pi / ((t : ℝ) + 3)) ↔ 2 * x = c) ∧
        unipSpectralVal c x (Real.pi / ((t : ℝ) + 3)) ≤ thetaCycle t c x ∧
        ((4 ≤ t ∨ 2 * x < c) → thetaUniformPath t c x < thetaCycle t c x)) := by
    intro t ht c x hx h2x
    have ht_ge3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
    have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by linarith
    have ht3_pos : (0 : ℝ) < (t : ℝ) + 3 := by linarith
    set φLo : ℝ := Real.pi / ((t : ℝ) + 3)
    set φHi : ℝ := Real.pi / ((t : ℝ) + 1)
    set φCyc : ℝ := Real.pi / (2 * (t : ℝ))
    have hφLo0 : 0 < φLo := div_pos Real.pi_pos ht3_pos
    have hφLo_lt_Hi : φLo < φHi :=
      div_lt_div_of_pos_left Real.pi_pos ht1_pos (by linarith)
    have hφHi_half : φHi < Real.pi / 2 := by
      dsimp [φHi]; rw [div_lt_div_iff₀ ht1_pos (by norm_num : (0 : ℝ) < 2)]; nlinarith [Real.pi_pos]
    have hφCyc_le_Lo : φCyc ≤ φLo := by
      dsimp [φCyc, φLo]; rw [div_le_div_iff₀ (by linarith) ht3_pos]; nlinarith [Real.pi_pos]
    have hφCyc0 : 0 < φCyc := div_pos Real.pi_pos (by linarith)
    -- Sign of unipSecularEq on (0, φLo), at φLo, and at φHi
    have hpos_below : ∀ φ : ℝ, 0 < φ → φ < φLo → 0 < unipSecularEq t c x φ := by
      intro φ hφ0 hφlt
      have hφ_half : φ < Real.pi / 2 := lt_trans hφlt (lt_trans hφLo_lt_Hi hφHi_half)
      rcases unipSecularR_spec hx h2x (le_of_lt hφ0) hφ_half with ⟨hr0, _, _, hr_le, _⟩
      have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ_half⟩
      have hquad_ge : secularQuad t φ (2 * Real.cos φ)⁻¹ ≤ secularQuad t φ (unipSecularR c x φ) := by
        rcases eq_or_lt_of_le hr_le with heq | hlt
        · rw [heq]
        · exact le_of_lt (secularQuad_strictAnti_in_r ht hφ0 (lt_trans hφlt hφLo_lt_Hi) (le_of_lt hr0) hlt le_rfl)
      have hid := secularQuad_at_half_sec t (ne_of_gt hcos_pos)
      have harg_lt : ((t : ℝ) + 3) * φ < Real.pi := by
        have := mul_lt_mul_of_pos_left hφlt ht3_pos
        dsimp [φLo] at this; rwa [mul_div_cancel₀ _ (ne_of_gt ht3_pos)] at this
      have hsin_pos : 0 < Real.sin (((t : ℝ) + 3) * φ) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos ht3_pos hφ0) harg_lt
      have hhalf_pos : 0 < secularQuad t φ (2 * Real.cos φ)⁻¹ := by
        have h4 : 0 < 4 * Real.cos φ ^ 2 := by positivity
        nlinarith
      exact lt_of_lt_of_le hhalf_pos hquad_ge
    have hLo_nn_iff : 0 ≤ unipSecularEq t c x φLo ∧ (unipSecularEq t c x φLo = 0 ↔ 2 * x = c) := by
      have hφLo_half : φLo < Real.pi / 2 := lt_trans hφLo_lt_Hi hφHi_half
      rcases unipSecularR_spec hx h2x (le_of_lt hφLo0) hφLo_half with ⟨hr0, _, _, hr_le, hr_iff⟩
      have hcos_pos : 0 < Real.cos φLo := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφLo_half⟩
      have hhalf_zero : secularQuad t φLo (2 * Real.cos φLo)⁻¹ = 0 := by
        have hid := secularQuad_at_half_sec t (ne_of_gt hcos_pos)
        have harg : ((t : ℝ) + 3) * φLo = Real.pi := by dsimp [φLo]; field_simp [ne_of_gt ht3_pos]
        rw [harg, Real.sin_pi] at hid
        have h4 : 4 * Real.cos φLo ^ 2 ≠ 0 := by positivity
        exact (mul_eq_zero.mp hid).resolve_left h4
      constructor
      · rcases eq_or_lt_of_le hr_le with heq | hlt
        · change 0 ≤ secularQuad t φLo (unipSecularR c x φLo); rw [heq, hhalf_zero]
        · exact le_of_lt (lt_of_eq_of_lt hhalf_zero.symm
            (secularQuad_strictAnti_in_r ht hφLo0 hφLo_lt_Hi (le_of_lt hr0) hlt le_rfl))
      · rw [← hr_iff]
        constructor
        · intro hzero
          by_contra hne
          have hlt : unipSecularR c x φLo < (2 * Real.cos φLo)⁻¹ := lt_of_le_of_ne hr_le hne
          have hpos := lt_of_eq_of_lt hhalf_zero.symm
            (secularQuad_strictAnti_in_r ht hφLo0 hφLo_lt_Hi (le_of_lt hr0) hlt le_rfl)
          change secularQuad t φLo (unipSecularR c x φLo) = 0 at hzero
          linarith
        · intro heq
          change secularQuad t φLo (unipSecularR c x φLo) = 0; rw [heq, hhalf_zero]
    have hHi_neg : unipSecularEq t c x φHi < 0 := by
      rcases unipSecularR_spec hx h2x (le_of_lt (lt_trans hφLo0 hφLo_lt_Hi)) hφHi_half with
        ⟨hr0, _, _, hr_le, _⟩
      have hcos_pos : 0 < Real.cos φHi :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hφLo0, hφLo_lt_Hi, Real.pi_pos], hφHi_half⟩
      have hsin_pos : 0 < Real.sin φHi :=
        Real.sin_pos_of_pos_of_lt_pi (lt_trans hφLo0 hφLo_lt_Hi) (by linarith [Real.pi_pos])
      have harg_t1 : ((t : ℝ) + 1) * φHi = Real.pi := by dsimp [φHi]; field_simp [ne_of_gt ht1_pos]
      have harg_t : (t : ℝ) * φHi = Real.pi - φHi := by linarith
      have harg_tm1 : ((t : ℝ) - 1) * φHi = Real.pi - 2 * φHi := by linarith
      unfold unipSecularEq
      rw [harg_t1, harg_t, harg_tm1, Real.sin_pi, Real.sin_pi_sub, Real.sin_pi_sub, Real.sin_two_mul]
      have hrcos : unipSecularR c x φHi * Real.cos φHi ≤ 1 / 2 := by
        have hmul := mul_le_mul_of_nonneg_right hr_le (le_of_lt hcos_pos)
        have hEq : (2 * Real.cos φHi)⁻¹ * Real.cos φHi = 1 / 2 := by field_simp [ne_of_gt hcos_pos]
        linarith
      have hfac : (0 : ℝ) - 2 * unipSecularR c x φHi * Real.sin φHi +
          unipSecularR c x φHi ^ 2 * (2 * Real.sin φHi * Real.cos φHi) =
          -(2 * unipSecularR c x φHi * Real.sin φHi * (1 - unipSecularR c x φHi * Real.cos φHi)) := by ring
      rw [hfac]
      have : 0 < 2 * unipSecularR c x φHi * Real.sin φHi * (1 - unipSecularR c x φHi * Real.cos φHi) := by
        nlinarith [mul_pos hr0 hsin_pos]
      linarith
    have hcont_sec : ContinuousOn (unipSecularEq t c x) (Set.Icc φLo φHi) := by
      have hr_cont : ContinuousOn (unipSecularR c x) (Set.Icc φLo φHi) := by
        unfold unipSecularR
        refine ContinuousOn.sqrt (ContinuousOn.div continuousOn_const
          (unipSpectralVal_continuous c x).continuousOn ?_)
        intro φ hφ
        exact ne_of_gt (unipSpectralVal_spec hx h2x (le_trans (le_of_lt hφLo0) hφ.1)
          (lt_of_le_of_lt hφ.2 hφHi_half)).1
      unfold unipSecularEq
      refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) ?_
      · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
      · exact ((continuousOn_const.mul hr_cont).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn)
      · exact ((hr_cont.pow 2).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn)
    have hanti := unipSecularDivSin_strictAntiOn ht hx h2x
    have hsin_t_pos : ∀ φ, φLo ≤ φ → φ < φHi → 0 < Real.sin ((t : ℝ) * φ) := by
      intro φ h1 h2
      have hge : Real.pi / 2 ≤ (t : ℝ) * φ := by
        have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt ht_pos)
        have hfrac : Real.pi / 2 ≤ (t : ℝ) * φLo := by
          dsimp [φLo]; rw [← mul_div_assoc, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) ht3_pos]
          nlinarith [Real.pi_pos]
        linarith
      have hlt : (t : ℝ) * φ < Real.pi := by
        have hmul := mul_lt_mul_of_pos_left h2 ht_pos
        have hfrac : (t : ℝ) * φHi < Real.pi := by
          dsimp [φHi]; rw [← mul_div_assoc, div_lt_iff₀ ht1_pos]; nlinarith [Real.pi_pos]
        linarith
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hlt
    have hexistsUnique : ∃! φ : ℝ, φLo ≤ φ ∧ φ < φHi ∧ unipSecularEq t c x φ = 0 := by
      have hmem : (0 : ℝ) ∈ Set.Icc (unipSecularEq t c x φHi) (unipSecularEq t c x φLo) :=
        ⟨le_of_lt hHi_neg, hLo_nn_iff.1⟩
      rcases intermediate_value_Icc' (le_of_lt hφLo_lt_Hi) hcont_sec hmem with ⟨φstar, ⟨hlo, hhi⟩, hzero⟩
      have hlt_hi : φstar < φHi := lt_of_le_of_ne hhi (fun h => by rw [h] at hzero; linarith)
      refine ⟨φstar, ⟨hlo, hlt_hi, hzero⟩, ?_⟩
      intro φ ⟨h1, h2, h3⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdiv := hanti ⟨h1, h2⟩ ⟨hlo, hlt_hi⟩ hlt
        dsimp only at hdiv; rw [h3, hzero, zero_div, zero_div] at hdiv; exact lt_irrefl 0 hdiv
      · have hdiv := hanti ⟨hlo, hlt_hi⟩ ⟨h1, h2⟩ hgt
        dsimp only at hdiv; rw [h3, hzero, zero_div, zero_div] at hdiv; exact lt_irrefl 0 hdiv
    refine ⟨hexistsUnique, ?_⟩
    intro φ hφ_lo hφ_hi hφ_zero
    have hφ0 : 0 < φ := lt_of_lt_of_le hφLo0 hφ_lo
    have hφ_half : φ < Real.pi / 2 := lt_trans hφ_hi hφHi_half
    set zStar : ℝ := (unipSpectralVal c x φ)⁻¹
    have hPsi_pos : 0 < unipSpectralVal c x φ := (unipSpectralVal_spec hx h2x (le_of_lt hφ0) hφ_half).1
    have hzStar_pos : 0 < zStar := inv_pos.mpr hPsi_pos
    have hunip_zero : uniformPathPoly t c x zStar = 0 := by
      have hmul := uniformPathPoly_mul_sin (t := t) (by omega) hx h2x hφ0 hφ_half
      have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
      rw [hφ_zero, mul_zero] at hmul
      exact (mul_eq_zero.mp hmul).resolve_right (ne_of_gt hsin_pos)
    have hunip_pos_lt : ∀ z, 0 ≤ z → z < zStar → 0 < uniformPathPoly t c x z := by
      intro z hz0 hzlt
      by_cases hhyp : z ≤ (unipSpectralVal c x 0)⁻¹
      · rw [unipSpectralVal_zero] at hhyp
        exact (hyperbolic_band_pos ht hx h2x hz0 hhyp).2.2
      · push Not at hhyp
        rcases spectral_inv_surj hx h2x hφ0 hφ_half hhyp hzlt with ⟨ψ, hψ0, hψlt, rfl⟩
        have hψ_half : ψ < Real.pi / 2 := lt_trans hψlt hφ_half
        have hmul := uniformPathPoly_mul_sin (t := t) (by omega) hx h2x hψ0 hψ_half
        have hsin_pos : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ0 (by linarith [Real.pi_pos])
        have hr_pos := (unipSecularR_spec hx h2x (le_of_lt hψ0) hψ_half).1
        have hsec_pos : 0 < unipSecularEq t c x ψ := by
          by_cases hlo : ψ < φLo
          · exact hpos_below ψ hψ0 hlo
          · push Not at hlo
            have hdiv := hanti ⟨hlo, lt_trans hψlt hφ_hi⟩ ⟨hφ_lo, hφ_hi⟩ hψlt
            dsimp only at hdiv; rw [hφ_zero, zero_div] at hdiv
            have hs := hsin_t_pos ψ hlo (lt_trans hψlt hφ_hi)
            exact (div_pos_iff_of_pos_right hs).mp hdiv
        have hrhs_pos : 0 < (unipSecularR c x ψ) ^ t * unipSecularEq t c x ψ :=
          mul_pos (pow_pos hr_pos t) hsec_pos
        nlinarith
    have hunip_eq : thetaUniformPath t c x = unipSpectralVal c x φ := by
      have hroot_eq : smallestPosRoot (uniformPathPoly t c x) = zStar := by
        rcases smallestPosRoot_spec (uniformPathPoly_continuous t c x)
            (by rw [uniformPathPoly_zero]; norm_num) ⟨zStar, hzStar_pos, le_of_eq hunip_zero⟩ with
          ⟨hρ0, hρzero, hρmin, _⟩
        exact le_antisymm (hρmin zStar hzStar_pos hunip_zero) (by
          by_contra hlt; push Not at hlt; linarith [hunip_pos_lt _ (le_of_lt hρ0) hlt])
      simp [thetaUniformPath, growthRate, hroot_eq, zStar]
    have hpath_eq := thetaPath_eq ht hx h2x
    have hcyc_eq := thetaCycle_eq ht hx h2x
    have hPsi_anti := unipSpectralVal_strictAntiOn hx h2x
    have hpath_lt : thetaPath t c x < thetaUniformPath t c x := by
      rw [hpath_eq, hunip_eq]
      exact hPsi_anti ⟨le_of_lt hφ0, hφ_half⟩ ⟨le_of_lt (lt_trans hφ0 hφ_hi), hφHi_half⟩ hφ_hi
    have hunip_le_Lo : thetaUniformPath t c x ≤ unipSpectralVal c x φLo := by
      rw [hunip_eq]
      rcases eq_or_lt_of_le hφ_lo with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (hPsi_anti ⟨le_of_lt hφLo0, lt_trans hφLo_lt_Hi hφHi_half⟩ ⟨le_of_lt hφ0, hφ_half⟩ hlt)
    have hunip_eq_Lo_iff : thetaUniformPath t c x = unipSpectralVal c x φLo ↔ 2 * x = c := by
      rw [hunip_eq, ← hLo_nn_iff.2]
      constructor
      · intro heq
        have hφ_eq : φ = φLo := by
          by_contra hne
          have hlt : φLo < φ := lt_of_le_of_ne hφ_lo (Ne.symm hne)
          have := hPsi_anti ⟨le_of_lt hφLo0, lt_trans hφLo_lt_Hi hφHi_half⟩ ⟨le_of_lt hφ0, hφ_half⟩ hlt
          linarith
        rwa [← hφ_eq]
      · intro hLo_zero
        have hφ_eq : φ = φLo := by
          rcases hexistsUnique with ⟨_, _, huniq⟩
          have h1 := huniq φ ⟨hφ_lo, hφ_hi, hφ_zero⟩
          have h2 := huniq φLo ⟨le_rfl, hφLo_lt_Hi, hLo_zero⟩
          linarith
        rw [hφ_eq]
    have hLo_le_cyc : unipSpectralVal c x φLo ≤ thetaCycle t c x := by
      rw [hcyc_eq]
      rcases eq_or_lt_of_le hφCyc_le_Lo with heq | hlt
      · change unipSpectralVal c x φLo ≤ unipSpectralVal c x φCyc; rw [heq]
      · exact le_of_lt (hPsi_anti ⟨le_of_lt hφCyc0, lt_trans hlt (lt_trans hφLo_lt_Hi hφHi_half)⟩
          ⟨le_of_lt hφLo0, lt_trans hφLo_lt_Hi hφHi_half⟩ hlt)
    have hstrict_cyc : (4 ≤ t ∨ 2 * x < c) → thetaUniformPath t c x < thetaCycle t c x := by
      rintro (ht4 | hlt_c)
      · have hCyc_lt_Lo : φCyc < φLo := by
          have ht4R : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht4
          dsimp [φCyc, φLo]; rw [div_lt_div_iff₀ (by linarith) ht3_pos]; nlinarith [Real.pi_pos]
        have hLo_lt_cyc : unipSpectralVal c x φLo < thetaCycle t c x := by
          rw [hcyc_eq]
          exact hPsi_anti ⟨le_of_lt hφCyc0, lt_trans hCyc_lt_Lo (lt_trans hφLo_lt_Hi hφHi_half)⟩
            ⟨le_of_lt hφLo0, lt_trans hφLo_lt_Hi hφHi_half⟩ hCyc_lt_Lo
        exact lt_of_le_of_lt hunip_le_Lo hLo_lt_cyc
      · have hne : thetaUniformPath t c x ≠ unipSpectralVal c x φLo := fun h =>
          ne_of_lt hlt_c (hunip_eq_Lo_iff.mp h)
        exact lt_of_lt_of_le (lt_of_le_of_ne hunip_le_Lo hne) hLo_le_cyc
    exact ⟨hunip_eq, hpath_eq, hcyc_eq, hpath_lt, hunip_le_Lo, hunip_eq_Lo_iff, hLo_le_cyc, hstrict_cyc⟩
  refine ⟨hmain, ?_⟩
  -- Asymptotic limit as t → ∞ via squeeze between Ψ(π / (t + 1)) and Ψ(0) = (√x + √(c - x))²
  intro c x hx h2x
  have hpi_zero : Filter.Tendsto (fun t : ℕ => Real.pi / ((t : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  have hlo_tendsto : Filter.Tendsto (fun t : ℕ => unipSpectralVal c x (Real.pi / ((t : ℝ) + 1)))
      Filter.atTop (nhds ((Real.sqrt x + Real.sqrt (c - x)) ^ 2)) := by
    have hcomp := ((unipSpectralVal_continuous c x).tendsto 0).comp hpi_zero
    simpa [Function.comp_def, unipSpectralVal_zero] using hcomp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tendsto tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 3] with t ht
    rcases hmain t ht c x hx h2x with ⟨⟨φ, ⟨h1, h2, h3⟩, _⟩, hspec⟩
    rcases hspec φ h1 h2 h3 with ⟨_, hpath_eq, _, hpath_lt, _, _, _, _⟩
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 3] with t ht
    rcases hmain t ht c x hx h2x with ⟨⟨φ, ⟨h1, h2, h3⟩, _⟩, hspec⟩
    rcases hspec φ h1 h2 h3 with ⟨hunip_eq, _, _, _, _, _, _, _⟩
    have hφ0 : 0 < φ := lt_of_lt_of_le (div_pos Real.pi_pos (by positivity)) h1
    have hφ_half : φ < Real.pi / 2 := lt_trans h2 (by
      have ht3R : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      rw [div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]; nlinarith [Real.pi_pos])
    rw [hunip_eq, ← unipSpectralVal_zero]
    exact le_of_lt (unipSpectralVal_strictAntiOn hx h2x ⟨le_rfl, by positivity⟩ ⟨le_of_lt hφ0, hφ_half⟩ hφ0)

end MainTheorem3

end

end ColoringChannels
