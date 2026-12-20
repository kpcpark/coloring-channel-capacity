module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Capacity, Optimality, and Spectral Theory of Coloring Channels
## Module 0: Proof-Free Formal Specification (`ColoringChannels/Statement.lean`)

Proof-free, Mathlib-only specification module resolving
open problems from Bariffi–Cohen–Wachter-Zeh–Yaakobi, *"Capacity and
Reconstructibility of Coloring Channels"* (`arXiv:2612.27023v1 [cs.IT]`,
16 Dec 2026; 42 pp.; PDF SHA-256 `7335d3d17f1852d998345be5297fb8de9e0560ed1f0a05bd793ef9c7fd319f57`):

### Citation & Convention Sheet (`arXiv:2612.27023v1`)

- **Authors (verbatim from p. 1):** Jessica Bariffi, Tomer Cohen,
  Antonia Wachter-Zeh, and Eitan Yaakobi.
- **Definitions & Known Results Cited:**
  - `Section II` (`sec:preliminaries`), `Definition II.12` (`def:design`),
    `Problem II.13` (`problem:design`): coloring profiles
    `I = (I_1, ..., I_t) ∈ P_c^(t)` of `t` distinct `c`-subsets covering `Σ_q`,
    growth rate `θ_I`, optimum `Θ(t, c)`, optimal family `O(t, c)`.
  - `Theorem IV.13` (`thm:capacity`): `θ_I = 1 / ρ`, where `ρ` is the smallest
    positive root of `P_I(z) = I(G_cov(I), -z)`.
  - `Lemma V.3` (`lm:signature_formula`), `Corollary V.5` (`cor:block_formula`):
    signature weights `w_J` (`∅ ≠ J ⊆ [t]`), private counts `p_j = w_{j}`,
    shared counts `r_j = c - p_j`, signature polynomial
    `P_I(z) = ∑_{J pairwise disjoint} ∏_{J ∈ 𝒥} (-w_J z)`.
  - `Proposition VI.4` (`prop:family_polys`), `Theorem VI.7` (`thm:family_capacities`),
    `Theorem VI.9` (`thm:optimal`), `Corollary VI.10` (`cor:optimal_integer`):
    uniform sunflower `(1 - (c - x) z)^t - x z`, real optimum `Θ_sun^R(t, c)`,
    integer optimum `Θ_sun(t, c)`, paths `D_t(z)`, cycles `D_t(z) - x z D_{t-2}(z)`,
    and uniform paths `D_t(z) - 2 x z D_{t-1}(z) + x^2 z^2 D_{t-2}(z)`.
  - `Lemma VII.4` (`lm:sun_positive`), `Lemma VII.5` (`lm:union_bound`),
    `Theorem VII.6` (`thm:local`), `Theorem VII.9` (`thm:kappa`),
    `Theorem VII.12` (`thm:blocks`), `Theorem VII.13` (`thm:star`),
    `Conjecture VII.14` (`conj:sunflower`), `Section VIII` (`sec:concl`),
    and `Appendix D` (`Lemmas D.1–D.5`).
- **Classical Attributions:** Cartier–Foata (1969) trace monoids; Heilmann–Lieb
  (1972) matching polynomials and Bethe trees; Shearer (1985) and Scott–Sokal
  (2005) exact Lovász Local Lemma threshold; Gubarev (2018, Thm. 8.1 & Cor. 9.1)
  extremal `c = 2` stars; Yu–Schwartz (2026) independent coloring-channel study.

### Headline `∀` Theorem Specifications (Proved in `ColoringChannels/Master.lean`)

1. **`MainTheorem1_Prop` (`Conjecture VII.14` for `t = 4`, ALL `c ≥ 2`):**
   Unconditional resolution of `Θ(4, c) = Θ_sun(4, c)` with strict uniqueness
   `O(4, c) = {uniform sunflowers with x ∈ X_sun(4, c)}` across all `c ≥ 2`
   (including the entire open regime `c ≥ 11` and self-contained `c = 2`).
2. **`MainTheorem2A_Prop` / `MainTheorem2B_Prop` / `MainTheorem2C_Prop`:**
   - **(2A)** Sharpened `(k - 1)` Coloring-Telescoping Split-Shearer Lemma
     replacing `Lemma D.4`'s `(1 - ζ)^{-k}` by `(1 - ζ)^{-(k - 1)}`.
   - **(2B)** Complete resolution of `Section VIII` Open Problem #2:
     `lim_{t → ∞} Θ(t, c) / Θ_sun(t, c) = 1` for every fixed integer `c ≥ 2`,
     with explicit non-asymptotic rates.
   - **(2C)** Sharp universal constants: `Θ(t, c) ≤ 1.461 Θ_sun^R(t, c)`
     (`∀ t ≥ 3, c ≥ 2`), `Θ(t, c) ≤ (1 - (1 + ln t)/t)^{-ln t} Θ_sun^R(t, c)`
     (`∀ t ≥ 25, c ≥ 2`), `Θ(t, c) ≤ 1.473 Θ_sun(t, c)` (`∀ t ≥ 3, c ≥ 3`),
     and self-contained `Θ(t, 2) ≤ 1.542 Θ_sun(t, 2)` (`∀ t ≥ 3`).
3. **`MainTheorem3_Prop` (General Uniform Path Spectral Theory):**
   Zero hyperbolic edge state, unique secular angle `φ ∈ [π/(t+3), π/(t+1))`,
   two-sided closed-form sandwich `θ_path < θ_unip ≤ Ψ(π/(t+3)) ≤ θ_cyc`
   (exact closed-form endpoints formalized in Lean; analytic gap scales as `Θ(1/t^3)`), and
   `lim_{t → ∞} θ_unip(t, c; x) = (√x + √(c - x))^2`.
4. **`MainTheorem4A_Prop` & `MainTheorem4B_Prop`:**
   Universal `∀ t ≥ 3` strict first-order & second-order local optimality of
   the real uniform sunflower in the full `(2^t - t - 1)`-dimensional feasible
   polytope in `ℝ^{2^t - 1}`, and strict non-sunflower inequality upgrade of
   `Theorem VII.12` (under the 3-disjunct boundary criterion) for all `t ≥ 3, c ≥ 3`.

### Explicitly Preserved Open Boundaries

1. Exact equality `Θ(t, c) = Θ_sun(t, c)` (`Conjecture VII.14`) for `t ≥ 5, c ≥ 3`
   (specifically `t = 5, c ≥ 5` and `t ≥ 6, c ≥ 3`).
2. Continuous real-core relaxation `Θ^R(4) = Θ_sun^R(4)` at irrational `z_4^*`.
3. `Section VIII` Open Problems #3 (`1/poly(q)` approximation hardness) and
   #4 (explicit capacity-achieving coloring-channel codes).
4. Degenerate boundary corner in `MainTheorem4B_Prop` (`|J*| = b_sun = t ζ_int(t, c) ∈ ℕ`
   with zero private weights `p_j = 0` on `J*`).

Uses **Mathlib-only imports** and contains **zero** local imports and **zero** proofs
(verified via `scripts/check_axioms.lean`, Tier 0 standalone `.olean` isolation).
-/

namespace ColoringChannels

@[expose] public section

open Finset
open scoped Classical

set_option genInjectivity false
set_option genSizeOfSpec false

/-! ### 1. Coloring Profiles, Covering Graph, and Signature Polynomials -/

/-- A coloring profile `I = (I_1, ..., I_t)` over alphabet `Σ_q = Fin q` (`Definition II.12`). -/
structure ColoringProfile (t c q : ℕ) where
  subsets : Fin t → Finset (Fin q)

/-- Validity predicate for `I ∈ P_c^(t)` (`Definition II.12`):
all `t` subsets have cardinality `c`, are pairwise distinct, and cover `Σ_q`. -/
def ColoringProfile.Valid {t c q : ℕ} (P : ColoringProfile t c q) : Prop :=
  (∀ j : Fin t, (P.subsets j).card = c) ∧
  Function.Injective P.subsets ∧
  (∀ a : Fin q, ∃ j : Fin t, a ∈ P.subsets j)

/-- Independence predicate in the covering graph `G_cov(I)`:
no two distinct vertices in `S` share any color `j : Fin t`. -/
def isIndepInCov {t c q : ℕ} (P : ColoringProfile t c q) (S : Finset (Fin q)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ j : Fin t, ¬(a ∈ P.subsets j ∧ b ∈ P.subsets j)

/-- Exact independence polynomial `I(G_cov(I), -z)` (`Theorem IV.13`). -/
noncomputable def indepPoly {t c q : ℕ} (P : ColoringProfile t c q) (z : ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin q))).filter (isIndepInCov P), (-z) ^ S.card

/-- Signature `J(a) = {j : Fin t | a ∈ I_j}` of an alphabet symbol `a : Fin q`. -/
noncomputable def symbolSig {t c q : ℕ} (P : ColoringProfile t c q) (a : Fin q) : Finset (Fin t) :=
  Finset.univ.filter (fun j : Fin t => a ∈ P.subsets j)

/-- Integer signature weight `w_J(I)` (`Lemma V.3`). -/
noncomputable def sigWeightNat {t c q : ℕ} (P : ColoringProfile t c q) (J : Finset (Fin t)) : ℕ :=
  (Finset.univ.filter (fun a : Fin q => symbolSig P a = J)).card

/-- Real-valued signature weight `w_J(I) : ℝ`. -/
noncomputable def sigWeightReal {t c q : ℕ} (P : ColoringProfile t c q) (J : Finset (Fin t)) : ℝ :=
  (sigWeightNat P J : ℝ)

/-- Integer signature weight profile (`WeightProfile t c`). -/
structure WeightProfile (t c : ℕ) where
  w : Finset (Fin t) → ℕ

/-- Validity predicate for `WeightProfile t c`: `w_∅ = 0` and `∑_{J ∋ j} w_J = c`. -/
def WeightProfile.Valid {t c : ℕ} (W : WeightProfile t c) : Prop :=
  W.w ∅ = 0 ∧
  (∀ j : Fin t, ∑ J : Finset (Fin t), (if j ∈ J then W.w J else 0) = c)

/-- Continuous (real-valued) signature weight profile (`RealWeightProfile t c`). -/
structure RealWeightProfile (t : ℕ) (c : ℝ) where
  w : Finset (Fin t) → ℝ

/-- Validity predicate for `RealWeightProfile t c`: `w_∅ = 0`, `w_J ≥ 0`, `∑_{J ∋ j} w_J = c`. -/
def RealWeightProfile.Valid {t : ℕ} {c : ℝ} (W : RealWeightProfile t c) : Prop :=
  W.w ∅ = 0 ∧
  (∀ J : Finset (Fin t), 0 ≤ W.w J) ∧
  (∀ j : Fin t, ∑ J : Finset (Fin t), (if j ∈ J then W.w J else 0) = c)

/-- Pairwise disjointness of a family of signature subsets. -/
def IsPairwiseDisjoint {t : ℕ} (ℱ : Finset (Finset (Fin t))) : Prop :=
  ∀ J₁ ∈ ℱ, ∀ J₂ ∈ ℱ, J₁ ≠ J₂ → Disjoint J₁ J₂

/-- All nonempty subsets of `Fin t`. -/
def nonemptySubsets (t : ℕ) : Finset (Finset (Fin t)) :=
  Finset.univ.filter (fun J : Finset (Fin t) => J.Nonempty)

/-- Non-sunflower shared signatures `{J ⊆ Fin t | 2 ≤ |J| ≤ t - 1}`. -/
def nonSunSigs (t : ℕ) : Finset (Finset (Fin t)) :=
  Finset.univ.filter (fun J : Finset (Fin t) => 2 ≤ J.card ∧ J.card < t)

/-- Pairwise disjoint families of nonempty subsets contained in `U ⊆ Fin t`. -/
noncomputable def disjointFamiliesOn {t : ℕ} (U : Finset (Fin t)) :
    Finset (Finset (Finset (Fin t))) :=
  (U.powerset.filter Finset.Nonempty).powerset.filter IsPairwiseDisjoint

/-- Pairwise disjoint families of nonempty subsets of `Fin t`. -/
noncomputable def disjointFamilies (t : ℕ) : Finset (Finset (Finset (Fin t))) :=
  disjointFamiliesOn (Finset.univ : Finset (Fin t))

/-- Restricted signature polynomial `P_U^w(z) = ∑_{𝒥 ⊆ P(U)\{∅} disj.} ∏_{J ∈ 𝒥} (-w_J z)`. -/
noncomputable def sigPolyOn {t : ℕ} (w : Finset (Fin t) → ℝ) (U : Finset (Fin t)) (z : ℝ) : ℝ :=
  ∑ ℱ ∈ disjointFamiliesOn U, ∏ J ∈ ℱ, (-w J * z)

/-- Full signature polynomial `P_w(z) = P_{[t]}^w(z)` (`Lemma V.3`). -/
noncomputable def sigPoly {t : ℕ} (w : Finset (Fin t) → ℝ) (z : ℝ) : ℝ :=
  sigPolyOn w Finset.univ z

/-- General-`t` partition function `Z(𝒯, y) = ∑_{𝒥 ⊆ 𝒯 disj.} ∏_{J ∈ 𝒥} (-y_J)` (`Lemma VII.5`). -/
noncomputable def disjointPartition {t : ℕ} (𝒯 : Finset (Finset (Fin t)))
    (y : Finset (Fin t) → ℝ) : ℝ :=
  ∑ ℱ ∈ 𝒯.powerset.filter IsPairwiseDisjoint, ∏ J ∈ ℱ, (-y J)

/-! ### 2. Smallest Positive Root, Growth Rates, and Uniform Sunflowers -/

/-- Smallest positive real root `ρ(f) = inf {z > 0 | f z = 0}`. -/
noncomputable def smallestPosRoot (f : ℝ → ℝ) : ℝ :=
  sInf {z : ℝ | 0 < z ∧ f z = 0}

/-- Growth rate `θ(f) = 1 / ρ(f)` (`Theorem IV.13`). -/
noncomputable def growthRate (f : ℝ → ℝ) : ℝ :=
  (smallestPosRoot f)⁻¹

/-- Growth rate `θ_I` of a coloring profile `P : ColoringProfile t c q`. -/
noncomputable def profileGrowthRate {t c q : ℕ} (P : ColoringProfile t c q) : ℝ :=
  growthRate (indepPoly P)

/-- Growth rate `θ_W` of an integer signature weight profile `W : WeightProfile t c`. -/
noncomputable def weightGrowthRate {t c : ℕ} (W : WeightProfile t c) : ℝ :=
  growthRate (sigPoly (fun J => (W.w J : ℝ)))

/-- Growth rate `θ_W` of a continuous signature weight profile `W : RealWeightProfile t c`. -/
noncomputable def realWeightGrowthRate {t : ℕ} {c : ℝ} (W : RealWeightProfile t c) : ℝ :=
  growthRate (sigPoly W.w)

/-- Uniform sunflower polynomial `P_sun(t, c; x; z) = (1 - (c - x) z)^t - x z`
(`Proposition VI.4`, `Theorem VI.7`). -/
def sunflowerPoly (t : ℕ) (c x z : ℝ) : ℝ :=
  (1 - (c - x) * z) ^ t - x * z

/-- Growth rate `θ_sun(t, c; x)` of the uniform sunflower with core `x`. -/
noncomputable def thetaSun (t : ℕ) (c x : ℝ) : ℝ :=
  growthRate (sunflowerPoly t c x)

/-- Optimal integer uniform sunflower growth rate `Θ_sun(t, c)` (`Corollary VI.10`). -/
noncomputable def ThetaSun (t c : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ x : ℕ, x ≤ c ∧ r = thetaSun t (c : ℝ) (x : ℝ)}

/-- Optimal integer core set `X_sun(t, c)` (`Corollary VI.10`). -/
def XSun (t c : ℕ) : Set ℕ :=
  {x : ℕ | x ≤ c ∧ thetaSun t (c : ℝ) (x : ℝ) = ThetaSun t c}

/-- Global optimal coloring-channel growth rate `Θ(t, c)` (`Definition II.12`). -/
noncomputable def ThetaMax (t c : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (q : ℕ) (P : ColoringProfile t c q), P.Valid ∧ r = profileGrowthRate P}

/-- Predicate characterizing a uniform sunflower coloring profile of core `x`. -/
def isUniformSunflowerProfile {t c q : ℕ} (P : ColoringProfile t c q) (x : ℕ) : Prop :=
  sigWeightNat P Finset.univ = x ∧
  (∀ j : Fin t, sigWeightNat P {j} = c - x) ∧
  (∀ J : Finset (Fin t), J.card ≠ 1 → J ≠ Finset.univ → sigWeightNat P J = 0)

/-- Predicate characterizing a uniform sunflower integer weight profile of core `x`. -/
def isUniformSunflowerWeight {t c : ℕ} (W : WeightProfile t c) (x : ℕ) : Prop :=
  W.w Finset.univ = x ∧
  (∀ j : Fin t, W.w {j} = c - x) ∧
  (∀ J : Finset (Fin t), J.card ≠ 1 → J ≠ Finset.univ → W.w J = 0)

/-- Real optimum parameter `u_t = t^{1 / (t - 1)}` (`Theorem VI.9`). -/
noncomputable def sunU (t : ℕ) : ℝ :=
  (t : ℝ) ^ ((1 : ℝ) / ((t : ℝ) - 1))

/-- Optimal real core size `x_sun^R(t, c) = c / (t u_t - t + 1)` (`Theorem VI.9`). -/
noncomputable def xSunReal (t : ℕ) (c : ℝ) : ℝ :=
  c / ((t : ℝ) * sunU t - (t : ℝ) + 1)

/-- Optimal real uniform sunflower growth rate `Θ_sun^R(t, c)` (`Theorem VI.9`). -/
noncomputable def ThetaSunReal (t : ℕ) (c : ℝ) : ℝ :=
  c * (t : ℝ) * sunU t / ((t : ℝ) * sunU t - (t : ℝ) + 1)

/-- Real normalized root `ζ_t^* = c / Θ_sun^R(t, c)` (`Lemma D.1`). -/
noncomputable def zetaStarReal (t : ℕ) : ℝ :=
  ((t : ℝ) * sunU t - (t : ℝ) + 1) / ((t : ℝ) * sunU t)

/-- Integer normalized root `ζ_int(t, c) = c / Θ_sun(t, c)`. -/
noncomputable def zetaInt (t c : ℕ) : ℝ :=
  (c : ℝ) / ThetaSun t c

/-- Real uniform sunflower signature weight function `w^*_{sun}(t, c)`. -/
noncomputable def realSunWeight (t : ℕ) (c : ℝ) (J : Finset (Fin t)) : ℝ :=
  if J = Finset.univ then xSunReal t c
  else if J.card = 1 then c - xSunReal t c
  else 0

/-- Block-size threshold `b_sun(t, c) = ⌈t c / Θ_sun(t, c)⌉` (`Theorem VII.12`). -/
noncomputable def bSun (t c : ℕ) : ℕ :=
  Nat.ceil ((t : ℝ) * zetaInt t c)

/-! ### 3. Appendix D Local-Criterion Functions & Uniform Path Polynomials -/

/-- Local-criterion kernel `F_b(u, ζ) = (t / b) u ζ / (1 - (1 - u) ζ)^b` (`Lemma D.2`). -/
noncomputable def F_b (t b : ℕ) (u ζ : ℝ) : ℝ :=
  ((t : ℝ) / (b : ℝ)) * (u * ζ) / (1 - (1 - u) * ζ) ^ b

/-- Exact closed-form maximum `M_b(t, ζ) = max_{u ∈ [0, 1]} F_b(u, ζ)` (`Lemma D.2`). -/
noncomputable def M_b (t b : ℕ) (ζ : ℝ) : ℝ :=
  if b ≤ 1 then (t : ℝ) * ζ / (1 - ζ)
  else if (b : ℝ) * ζ ≤ 1 then (t : ℝ) * ζ / (b : ℝ)
  else ((t : ℝ) / ((b : ℝ) ^ 2)) * (((b : ℝ) - 1) / ((b : ℝ) * (1 - ζ))) ^ (b - 1)

/-- Path polynomial recurrence `D_k(z)` (`Proposition VI.4`). -/
def pathPoly (c x z : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1 - (c - 2 * x) * z
  | k + 2 => (1 - (c - 2 * x) * z) * pathPoly c x z (k + 1) - x * z * pathPoly c x z k

/-- Cycle polynomial `P_cyc(t, c; x; z) = D_t(z) - x z D_{t-2}(z)` (`Proposition VI.4`). -/
def cyclePoly (t : ℕ) (c x z : ℝ) : ℝ :=
  pathPoly c x z t - x * z * pathPoly c x z (t - 2)

/-- Uniform path polynomial `P_unip(t, c; x; z) = D_t(z) - 2 x z D_{t-1}(z) + x^2 z^2 D_{t-2}(z)`
(`Proposition VI.4`). -/
def uniformPathPoly (t : ℕ) (c x z : ℝ) : ℝ :=
  pathPoly c x z t - 2 * x * z * pathPoly c x z (t - 1) + (x * z) ^ 2 * pathPoly c x z (t - 2)

/-- Path growth rate `θ_path(t, c; x)`. -/
noncomputable def thetaPath (t : ℕ) (c x : ℝ) : ℝ :=
  growthRate (fun z => pathPoly c x z t)

/-- Cycle growth rate `θ_cyc(t, c; x)`. -/
noncomputable def thetaCycle (t : ℕ) (c x : ℝ) : ℝ :=
  growthRate (cyclePoly t c x)

/-- Uniform path growth rate `θ_unip(t, c; x)` (`Theorem VI.7`). -/
noncomputable def thetaUniformPath (t : ℕ) (c x : ℝ) : ℝ :=
  growthRate (uniformPathPoly t c x)

/-- Exact closed-form spectral dispersion curve `Ψ(c, x; φ) = (√x cos φ + √(c - x(1 + sin^2 φ)))^2`. -/
noncomputable def unipSpectralVal (c x φ : ℝ) : ℝ :=
  (Real.sqrt x * Real.cos φ + Real.sqrt (c - x * (1 + Real.sin φ ^ 2))) ^ 2

/-- Secular ratio `r(φ) = √(x / Ψ(c, x; φ))`. -/
noncomputable def unipSecularR (c x φ : ℝ) : ℝ :=
  Real.sqrt (x / unipSpectralVal c x φ)

/-- Trigonometric secular equation `sin((t+1)φ) - 2 r(φ) sin(t φ) + r(φ)^2 sin((t-1)φ)`. -/
noncomputable def unipSecularEq (t : ℕ) (c x φ : ℝ) : ℝ :=
  Real.sin (((t : ℝ) + 1) * φ) -
  2 * unipSecularR c x φ * Real.sin ((t : ℝ) * φ) +
  (unipSecularR c x φ) ^ 2 * Real.sin (((t : ℝ) - 1) * φ)

/-! ### 4. Foundational & Headline Theorem Specifications (`: Prop`) -/

/-- **Foundation Specification (`Lemma V.3`, `Lemma VII.4`, `Lemma VII.5`, `Lemmas D.1–D.2`):**
Exact covering-graph signature equivalence, smallest positive root existence,
sunflower positivity bounds, general-`t` union bound, and Appendix D maxima. -/
def FoundationSpec_Prop : Prop :=
  (∀ t c q (P : ColoringProfile t c q), P.Valid → ∀ z : ℝ,
    indepPoly P z = sigPoly (sigWeightReal P) z) ∧
  (∀ t : ℕ, 1 ≤ t → ∀ c : ℝ, 0 < c → ∀ W : RealWeightProfile t c, W.Valid →
    0 < smallestPosRoot (sigPoly W.w) ∧
    smallestPosRoot (sigPoly W.w) ≤ c⁻¹ ∧
    sigPoly W.w (smallestPosRoot (sigPoly W.w)) = 0) ∧
  (∀ t c : ℕ, 2 ≤ t → 2 ≤ c →
    (c : ℝ) < ThetaSun t c ∧ ThetaSun t c ≤ ThetaSunReal t (c : ℝ)) ∧
  (∀ t c : ℕ, 2 ≤ t → 2 ≤ c → ∀ x : ℕ, x ≤ c → ∀ z : ℝ,
    0 < z → z < (ThetaSun t c)⁻¹ → (x : ℝ) * z < (1 - ((c : ℝ) - (x : ℝ)) * z) ^ t) ∧
  (∀ t : ℕ, 2 ≤ t → ∀ c : ℝ, 0 < c → ∀ x : ℝ, 0 ≤ x → x ≤ c → ∀ z : ℝ,
    0 < z → z < (ThetaSunReal t c)⁻¹ → x * z < (1 - (c - x) * z) ^ t) ∧
  (∀ t : ℕ, ∀ 𝒯 : Finset (Finset (Fin t)), ∀ y : Finset (Fin t) → ℝ,
    (∀ J ∈ 𝒯, 0 ≤ y J) → (∑ J ∈ 𝒯, y J) ≤ 1 →
    1 - ∑ J ∈ 𝒯, y J ≤ disjointPartition 𝒯 y ∧ disjointPartition 𝒯 y ≤ 1) ∧
  (∀ t : ℕ, 2 ≤ t → zetaStarReal t < (1 + Real.log (t : ℝ)) / (t : ℝ)) ∧
  (∀ t b : ℕ, 2 ≤ b → ∀ u ζ : ℝ, 0 ≤ u → u ≤ 1 → 0 < ζ → ζ < 1 →
    F_b t b u ζ ≤ M_b t b ζ)

/-- **Main Theorem 1 (`Conjecture VII.14` for `t = 4`, ALL `c ≥ 2` with Strict Uniqueness):**
Unconditional full resolution of `Θ(4, c) = Θ_sun(4, c)` and exact extremal
characterization `O(4, c) = {uniform sunflowers with x ∈ X_sun(4, c)}` for all
`c ≥ 2` (conquering the entire infinite open family `t = 4, c ≥ 11`, plus
self-contained `c ∈ [2, 10]` with zero custom axioms — standard axioms only,
no reliance on Gubarev [24]). -/
def MainTheorem1_Prop : Prop :=
  ∀ c : ℕ, 2 ≤ c →
    (∀ q : ℕ, ∀ P : ColoringProfile 4 c q, P.Valid →
      profileGrowthRate P ≤ ThetaSun 4 c ∧
      (profileGrowthRate P = ThetaSun 4 c ↔
        ∃ x ∈ XSun 4 c, isUniformSunflowerProfile P x)) ∧
    (∀ W : WeightProfile 4 c, W.Valid →
      weightGrowthRate W ≤ ThetaSun 4 c ∧
      (weightGrowthRate W = ThetaSun 4 c ↔
        ∃ x ∈ XSun 4 c, isUniformSunflowerWeight W x)) ∧
    ThetaMax 4 c = ThetaSun 4 c ∧
    (XSun 4 c).Nonempty ∧
    (∀ x ∈ XSun 4 c, 1 ≤ x ∧ x ≤ c - 1)

/-- **Main Theorem 2A (Sharpened `(k - 1)` Coloring-Telescoping Split-Shearer Lemma):**
Single-coloring deletion sharpens `Lemma D.4`'s `(1 - ζ)^{-k}` to `(1 - ζ)^{-(k - 1)}`
for every `t ≥ 2` and `1 ≤ k ≤ t - 1`. -/
def MainTheorem2A_Prop : Prop :=
  ∀ t k : ℕ, 2 ≤ t → 1 ≤ k → k ≤ t - 1 → ∀ c : ℝ, 0 < c →
    ∀ W : RealWeightProfile t c, W.Valid → ∀ ζ : ℝ, 0 < ζ → ζ < 1 →
      let smallW : Finset (Fin t) → ℝ := fun J => if J.card ≤ k then W.w J else 0
      (∀ z : ℝ, 0 ≤ z → z ≤ (ζ / c) * (1 - ζ) ^ (k - 1) →
        ∀ U : Finset (Fin t),
          0 < sigPolyOn smallW U z ∧
          (∀ j ∈ U,
            1 - ((∑ J : Finset (Fin t), if j ∈ J then smallW J else 0) / c) * ζ ≤
              sigPolyOn smallW U z / sigPolyOn smallW (U.erase j) z)) ∧
      ((∀ j : Fin t,
          F_b t t ((∑ J : Finset (Fin t), if j ∈ J ∧ k + 1 ≤ J.card then W.w J else 0) / c) ζ ≤ 1) →
        realWeightGrowthRate W ≤
          max (((1 - ζ) ^ (k - 1))⁻¹) (max (M_b t (k + 1) ζ) 1) * (c / ζ))

/-- **Main Theorem 2B (Resolution of `Section VIII` Open Problem #2 — Fixed-`c` Asymptotic
Optimality of Integer-Core Uniform Sunflowers):**
Universal `t ζ_int(t, c)` bounds, explicit non-asymptotic convergence rates, and
`lim_{t → ∞} Θ(t, c) / Θ_sun(t, c) = 1` for every fixed `c ≥ 2`. -/
def MainTheorem2B_Prop : Prop :=
  (∀ t c : ℕ, 3 ≤ t → 2 ≤ c →
    (c : ℝ) - 1 ≤ Real.exp 1 * (1 + Real.log (t : ℝ)) →
    (t : ℝ) * zetaInt t c < ((c : ℝ) / ((c : ℝ) - 1)) * (1 + Real.log (t : ℝ))) ∧
  (∀ t c : ℕ, 3 ≤ t → 3 ≤ c →
    (t : ℝ) * zetaInt t c ≤ (3 / 2 : ℝ) * (1 + Real.log (t : ℝ))) ∧
  (∀ t c : ℕ, 55 ≤ t → 3 ≤ c →
    (t : ℝ) * zetaInt t c ≤ (3 / 2 : ℝ) * Real.log (t : ℝ)) ∧
  (∀ t : ℕ, 3 ≤ t → (t : ℝ) * zetaInt t 2 ≤ 2 * Real.log (t : ℝ)) ∧
  (∀ t c : ℕ, 3 ≤ t → 2 ≤ c →
    (c : ℝ) - 1 ≤ Real.exp 1 * (1 + Real.log (t : ℝ)) →
    let B : ℝ := ((c : ℝ) / ((c : ℝ) - 1)) * (1 + Real.log (t : ℝ))
    (B + 1) * B ≤ (t : ℝ) →
    ThetaMax t c ≤ (1 - B / (t : ℝ)) ^ (-(B - 1)) * ThetaSun t c) ∧
  (∀ t c : ℕ, 81 ≤ t → 3 ≤ c →
    let B : ℝ := (3 / 2 : ℝ) * (1 + Real.log (t : ℝ))
    ThetaMax t c ≤ (1 - B / (t : ℝ)) ^ (-(B - 1)) * ThetaSun t c) ∧
  (∀ t : ℕ, 169 ≤ t →
    let B : ℝ := 2 * (1 + Real.log (t : ℝ))
    ThetaMax t 2 ≤ (1 - B / (t : ℝ)) ^ (-(B - 1)) * ThetaSun t 2) ∧
  (∀ c : ℕ, 2 ≤ c →
    Filter.Tendsto (fun t : ℕ => ThetaMax t c / ThetaSun t c) Filter.atTop (nhds 1))

/-- **Main Theorem 2C (Sharp Non-Asymptotic Universal Constants):**
Tightens `Theorem VII.9` from `1.695` to `1.461` (and asymptotic exponent from
`-(1 + ln t)` to `-ln t`), and establishes uniform integer-core factors `1.473`
(`∀ t ≥ 3, c ≥ 3`) and self-contained `1.542` (`∀ t ≥ 3, c = 2`). -/
def MainTheorem2C_Prop : Prop :=
  (∀ t c : ℕ, 3 ≤ t → 2 ≤ c → ∀ W : RealWeightProfile t (c : ℝ), W.Valid →
    realWeightGrowthRate W ≤ (1461 / 1000 : ℝ) * ThetaSunReal t (c : ℝ)) ∧
  (∀ t c : ℕ, 3 ≤ t → 2 ≤ c →
    ThetaMax t c ≤ (1461 / 1000 : ℝ) * ThetaSunReal t (c : ℝ)) ∧
  (∀ t c : ℕ, 25 ≤ t → 2 ≤ c →
    ThetaMax t c ≤
      (1 - (1 + Real.log (t : ℝ)) / (t : ℝ)) ^ (-Real.log (t : ℝ)) * ThetaSunReal t (c : ℝ)) ∧
  (∀ t c : ℕ, 3 ≤ t → 3 ≤ c →
    ThetaMax t c ≤ (1473 / 1000 : ℝ) * ThetaSun t c) ∧
  (∀ t : ℕ, 3 ≤ t →
    ThetaMax t 2 ≤ (1542 / 1000 : ℝ) * ThetaSun t 2)

/-- **Main Theorem 3 (Complete Spectral Theory of General Uniform Paths):**
Zero hyperbolic edge state, unique secular angle `φ ∈ [π/(t+3), π/(t+1))`,
two-sided closed-form analytic sandwich `θ_path < θ_unip ≤ Ψ(π/(t+3)) ≤ θ_cyc`
(exact closed-form endpoints formalized in Lean; analytic gap scales as `Θ(1/t^3)`),
and exact asymptotic limit `(√x + √(c - x))^2` (`∀ t ≥ 3, 0 < x ≤ c/2`). -/
def MainTheorem3_Prop : Prop :=
  (∀ t : ℕ, 3 ≤ t → ∀ c x : ℝ, 0 < x → 2 * x ≤ c →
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
      ((4 ≤ t ∨ 2 * x < c) → thetaUniformPath t c x < thetaCycle t c x))) ∧
  (∀ c x : ℝ, 0 < x → 2 * x ≤ c →
    Filter.Tendsto (fun t : ℕ => thetaUniformPath t c x) Filter.atTop
      (nhds ((Real.sqrt x + Real.sqrt (c - x)) ^ 2)))

/-- **Main Theorem 4A (Universal `∀ t ≥ 3` Strict Local Optimality of Real Uniform Sunflowers):**
Strict positive first-order slopes for every non-sunflower signature `2 ≤ |J| ≤ t - 1`
plus strict local isolation in the full `(2^t - t - 1)`-dimensional feasible
polytope in `ℝ^{2^t - 1}`. -/
def MainTheorem4A_Prop : Prop :=
  (∀ t k : ℕ, 3 ≤ t → 2 ≤ k → k < t →
    t ^ (k - 1) < k ^ (t - 1) ∧
    ∀ c : ℝ, 0 < c →
      0 < (ThetaSunReal t c)⁻¹ *
        ((k : ℝ) / (t : ℝ) - (t : ℝ) ^ (-(((t - k : ℕ) : ℝ) / ((t - 1 : ℕ) : ℝ))))) ∧
  (∀ t : ℕ, 3 ≤ t → ∀ c : ℝ, 0 < c →
    ∃ ε : ℝ, 0 < ε ∧
      ∀ W : RealWeightProfile t c, W.Valid →
        W.w ≠ realSunWeight t c →
        |W.w Finset.univ - xSunReal t c| + ∑ J ∈ nonSunSigs t, W.w J < ε →
        realWeightGrowthRate W < ThetaSunReal t c)

/-- **Main Theorem 4B (Strict Uniqueness Upgrade of `Theorem VII.12`):**
For every `t ≥ 3, c ≥ 3`, profiles whose shared signatures all have size `≥ b_sun(t, c)`
satisfy `θ ≤ Θ_sun(t, c)`, with strict inequality `< Θ_sun(t, c)` whenever a
non-sunflower shared signature `J*` has `|J*| > b_sun(t, c)`, or `t ζ_int(t, c) < b_sun(t, c)`,
or `∃ j ∈ J*, p_j > 0`. -/
def MainTheorem4B_Prop : Prop :=
  ∀ t c : ℕ, 3 ≤ t → 3 ≤ c →
    (∀ W : WeightProfile t c, W.Valid →
      (∀ J : Finset (Fin t), 2 ≤ J.card → 0 < W.w J → bSun t c ≤ J.card) →
      weightGrowthRate W ≤ ThetaSun t c ∧
      ((∃ Jstar : Finset (Fin t),
          2 ≤ Jstar.card ∧ Jstar.card ≤ t - 1 ∧ 0 < W.w Jstar ∧
          (bSun t c < Jstar.card ∨
           (t : ℝ) * zetaInt t c < (bSun t c : ℝ) ∨
           ∃ j ∈ Jstar, 0 < W.w {j})) →
        weightGrowthRate W < ThetaSun t c)) ∧
    (∀ q : ℕ, ∀ P : ColoringProfile t c q, P.Valid →
      (∀ J : Finset (Fin t), 2 ≤ J.card → 0 < sigWeightNat P J → bSun t c ≤ J.card) →
      profileGrowthRate P ≤ ThetaSun t c ∧
      ((∃ Jstar : Finset (Fin t),
          2 ≤ Jstar.card ∧ Jstar.card ≤ t - 1 ∧ 0 < sigWeightNat P Jstar ∧
          (bSun t c < Jstar.card ∨
           (t : ℝ) * zetaInt t c < (bSun t c : ℝ) ∨
           ∃ j ∈ Jstar, 0 < sigWeightNat P {j})) →
        profileGrowthRate P < ThetaSun t c))

end

end ColoringChannels
