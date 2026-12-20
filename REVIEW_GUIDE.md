# Human Specification Review Guide (`REVIEW_GUIDE.md`)

This guide maps every mathematical definition, side condition, boundary case, and headline theorem
of the accompanying self-contained manuscript (`paper/Main.tex`)—resolving major open problems
from:

> **Primary Source:** Jessica Bariffi, Tomer Cohen, Antonia Wachter-Zeh, and Eitan Yaakobi,
> *Capacity and Reconstructibility of Coloring Channels*
> ([`arXiv:2612.27023v1`](https://arxiv.org/abs/2612.27023), `[cs.IT]`, 16 Dec 2026, 42 pp.;
> `Sec. II`, `Def. II.12`, `Thm. IV.13`, `Lem. V.3`, `Cor. V.5`, `Prop. VI.4`, `Thms. VI.7, VI.9`,
> `Cor. VI.10`, `Lems. VII.4–VII.5`, `Thms. VII.6, VII.8–VII.13`, `Conj. VII.14`, `Sec. VIII`,
> and `App. D` `Lems. D.1–D.5`)

one-to-one onto the **single proof-free Lean 4.36.0 `module` specification file**
[`ColoringChannels/Statement.lean`](ColoringChannels/Statement.lean):

- **File:** `ColoringChannels/Statement.lean`
- **Size:** `505` lines, `27,058` bytes (`≤ 1,000` lines / `≤ 100 KiB` cap)
- **Full SHA-256:** `3f9ea9a40fced5122015f78d894805064ed8be9a63c165c6d18f988f2f95ee80`
- **Imports & Purity:** `9` explicit `public import Mathlib.*` lines (`L3–L11`; `11` direct header imports including Lean 4's `2` implicit `Init` modules), `0` local imports, `0` user theorems/proofs (`6` Lean 4 compiler-auxiliary lemmas filtered by `isCompilerAuxName`, `84` non-internal / `103` total kernel declarations; verified by `scripts/check_axioms.lean` Tier 0 standalone `.olean` isolation).
- **Public Repository:** [`kpcpark/coloring-channel-capacity`](https://github.com/kpcpark/coloring-channel-capacity)
- **Palomar Slim Curation (`palomar` branch):** [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) / [`comparator.json`](comparator.json) isolate seven individual headline theorems (`coloringChannels_mainTheorem1`, `coloringChannels_mainTheorem2A`, `coloringChannels_mainTheorem2B`, `coloringChannels_mainTheorem2C`, `coloringChannels_mainTheorem3`, `coloringChannels_mainTheorem4A`, `coloringChannels_mainTheorem4B`). Outside `comparator.json`, `ColoringChannels/` retains `FoundationSpec`, constructive witnesses `NV1`–`NV5`, and summary bundles with `ColoringChannels/Statement.lean` unmodified (SHA-256 `3f9ea9a40fced5122015f78d894805064ed8be9a63c165c6d18f988f2f95ee80`) and archival `v1.0.0` `paper/Main.pdf` unchanged.

A human referee does **not** need to read the `11,389` lines of downstream proofs across Modules 1–9
to trust logical validity: once the definitions and `: Prop` statements in
`ColoringChannels/Statement.lean` are accepted as faithful to `arXiv:2612.27023v1`, the Lean 4.36.0
kernel, `scripts/check_axioms.lean`, `scripts/specification_checks.lean`, and sequential
`lake env leanchecker -v` replay establish every theorem from the standard Lean axioms
`{propext, Classical.choice, Quot.sound}` alone (no custom axioms, zero `sorry`, zero
`native_decide`, with one disclosed kernel `rfl` evaluation budget `set_option maxRecDepth 2000`
and `set_option maxHeartbeats 8000000` on `ColoringChannels.Regime2Data.remP9_margin_pos_check` in
`ColoringChannels/T4Regime2Data.lean`).

---

## 1. Quick-Reference Audit Commands

```bash
# 1. Fetch prebuilt Mathlib4 v4.36.0 cache (no Mathlib source compilation)
lake exe cache get

# 2. Build all 10 acyclic Lean 4.36 module-header declaration modules + thin root barrel
for mod in Statement Foundation T4Regime1 T4Regime2Data T4Regime2Cert \
           ColoringTelescoping KappaBounds UniformPaths LocalOptAndBlocks Master; do
  lake build "ColoringChannels.$mod"
done
lake build

# 3. Fail-closed Tier 0 (Statement .olean isolation), Tier 1a (27 computable defs),
#    Tier 1b (7 strictly choice-free pure-Init Poly9 defs inside [propext, Quot.sound]),
#    Tier 1c (32 noncomputable spec defs), Tier 2 (78 principal theorems across all 9
#    proof modules), Tier 3 (12 non-exempt .lean files clean of compiler overrides and
#    extended meta/IO/partial/opaque/macro/syntax tokens)
lake env lean scripts/check_axioms.lean

# 4. Machine-checked specification sanity & edge-case checks (zero IO.)
lake env lean scripts/specification_checks.lean

# 5. Independent sequential kernel replay (all 10 declaration modules; thin barrel excluded)
for mod in Statement Foundation T4Regime1 T4Regime2Data T4Regime2Cert \
           ColoringTelescoping KappaBounds UniformPaths LocalOptAndBlocks Master; do
  lake env leanchecker -v "ColoringChannels.$mod"
done

# 6. Pure-stdlib Zero-Float exact Python verification suite (max_abs_error = "0")
PYTHONDONTWRITEBYTECODE=1 pytest verify/test_verify.py -v
```

---

## 2. Compact Notation Table (Aligned with `paper/Main.tex`)

| Symbol | Lean Identifier (`ColoringChannels/Statement.lean`) | Meaning & Domain |
| :--- | :--- | :--- |
| $`\mathbf{I} = (I_1, \dots, I_t) \in \mathcal{P}_c^{(t)},\; I(G_{\mathrm{cov}}, -z)`$ | `ColoringProfile`, `ColoringProfile.Valid`, `isIndepInCov`, `indepPoly` (`L106–L122`) | Coloring profile of $`t`$ distinct $`c`$-subsets covering $`\Sigma_q = \mathrm{Fin}\,q`$ (`Def. II.12`) and exact covering-graph independence polynomial (`Thm. IV.13`) |
| $`w_J,\; W \in \mathcal{W}_c^{(t)},\; W^{\mathbb{R}}`$ | `symbolSig`, `sigWeightNat`, `sigWeightReal`, `WeightProfile`, `WeightProfile.Valid`, `RealWeightProfile`, `RealWeightProfile.Valid` (`L126–L151`) | Symbol signature $`J(a)`$, integer signature weights (`Lem. V.3`), and discrete/continuous signature weight polytopes (`w_∅ = 0`, $`\sum_{J \ni j} w_J = c`$) |
| $`P_U^w(z),\; P_w(z),\; Z(\mathcal{T}; y)`$ | `IsPairwiseDisjoint`, `nonemptySubsets`, `nonSunSigs`, `disjointFamiliesOn`, `disjointFamilies`, `sigPolyOn`, `sigPoly`, `disjointPartition` (`L157–L186`) | Restricted and full signature polynomials (`Lem. V.3`) and general-$`t`$ disjoint-family partition function (`Lem. VII.5`) |
| $`\rho(f),\; \theta_{\mathbf{I}},\; \theta_W`$ | `smallestPosRoot`, `growthRate`, `profileGrowthRate`, `weightGrowthRate`, `realWeightGrowthRate` (`L193–L209`) | Smallest positive real root $`\inf \{z > 0 \mid f(z) = 0\}`$ and growth rate $`\theta = 1/\rho = 2^{\mathcal{C}}`$ (`Thm. IV.13`) |
| $`P_{\mathrm{sun}},\; \Theta_{\mathrm{sun}},\; X_{\mathrm{sun}},\; \Theta(t,c)`$ | `sunflowerPoly`, `thetaSun`, `ThetaSun`, `XSun`, `ThetaMax`, `isUniformSunflowerProfile`, `isUniformSunflowerWeight` (`L214–L240`) | Uniform sunflower polynomial $`(1-(c-x)z)^t - xz`$ (`Prop. VI.4`), integer optimum $`\Theta_{\mathrm{sun}}(t,c)`$ and core set $`X_{\mathrm{sun}}(t,c)`$ (`Cor. VI.10`), global optimum $`\Theta(t,c)`$ (`Def. II.12`) |
| $`u_t,\; x_{\mathrm{sun}}^{\mathbb{R}},\; \Theta_{\mathrm{sun}}^{\mathbb{R}},\; \zeta_t^*,\; \zeta_{\mathrm{int}},\; b_{\mathrm{sun}}`$ | `sunU`, `xSunReal`, `ThetaSunReal`, `zetaStarReal`, `zetaInt`, `realSunWeight`, `bSun` (`L246–L272`) | Real sunflower optimum (`Thm. VI.9`), normalized roots $`\zeta_t^* = c/\Theta_{\mathrm{sun}}^{\mathbb{R}}`$, $`\zeta_{\mathrm{int}} = c/\Theta_{\mathrm{sun}}`$, and block threshold $`b_{\mathrm{sun}} = \lceil t\zeta_{\mathrm{int}}\rceil`$ (`Thm. VII.12`) |
| $`F_b(u, \zeta),\; M_b(t, \zeta)`$ | `F_b`, `M_b` (`L278–L282`) | Appendix D local-criterion kernel $`\frac{t}{b}\frac{u\zeta}{(1-(1-u)\zeta)^b}`$ and closed-form maximum over $`u \in [0, 1]`$ (`Lem. D.2`) |
| $`D_k,\; P_{\mathrm{cyc}},\; P_{\mathrm{unip}},\; \Psi(c, x; \phi),\; r(\phi)`$ | `pathPoly`, `cyclePoly`, `uniformPathPoly`, `thetaPath`, `thetaCycle`, `thetaUniformPath`, `unipSpectralVal`, `unipSecularR`, `unipSecularEq` (`L288–L323`) | Path, cycle, and uniform-path recurrences (`Prop. VI.4`), dispersion curve $`(\sqrt{x}\cos\phi + \sqrt{c - x(1+\sin^2\phi)})^2`$, and trigonometric secular equation |

---

## 3. Three-Column Boundary Sheet (Primary Source & Manuscript ↔ Lean 4 ↔ Exact Side Conditions)

| Mathematical Concept / Source Ref | Lean Identifier (`Module:Line`) | Exact Inequality / Side Condition / Boundary |
| :--- | :--- | :--- |
| **FoundationSpec** (`Lem. V.3`, `Lems. VII.4–VII.5`, `Lems. D.1–D.2`) | `FoundationSpec_Prop` / `coloringChannels_foundationSpec` (`Statement.lean:333–351`; `Foundation.lean:91,325,1122,1364,1490,1869,1899,1973`; `Master.lean:66`) | Valid $`P`$: $`I(G_{\mathrm{cov}}(P), -z) = P_{\mathrm{sig}}(w_P; z)`$; $`0 < \rho(W) \le c^{-1}`$ with $`P_W(\rho) = 0`$; $`c < \Theta_{\mathrm{sun}} \le \Theta_{\mathrm{sun}}^{\mathbb{R}}`$; integer/real `Lem. VII.4`; general-$`t`$ `Lem. VII.5` ($`1 - \sum y_J \le Z \le 1`$); $`\zeta_t^* < (1+\ln t)/t`$; $`F_b \le M_b`$ |
| **Main Thm 1** (`Conjecture VII.14` for $`t = 4, \forall c \ge 2`$ + strict uniqueness) | `MainTheorem1_Prop` / `coloringChannels_mainTheorem1` (`Statement.lean:359–371`; `T4Regime1.lean:254,382,524,954`; `T4Regime2Data.lean:685–699`; `T4Regime2Cert.lean:1072,1111,1201,1489,1518`; `Master.lean:71`) | $`\forall c \ge 2`$: $`\theta_P \le \Theta_{\mathrm{sun}}(4,c)`$ and $`\theta_W \le \Theta_{\mathrm{sun}}(4,c)`$ with equality iff uniform sunflower of core $`x \in X_{\mathrm{sun}}(4,c)`$; $`\Theta(4,c) = \Theta_{\mathrm{sun}}(4,c)`$; $`\emptyset \neq X_{\mathrm{sun}}(4,c) \subseteq [1, c-1]`$. Self-contained `(4,2)` (`139` profiles at $`z = 7/25`$) + $`c \ge 3`$ (`ζ_int < 267/500`, `y_ij ≤ 125/233`, Regime 1 AM-GM, Regime 2 6-edge square completion + `Poly9` `rfl` `NET_MARGIN > 0`) |
| **Main Thm 2A** (Sharpened $`(k-1)`$ Coloring-Telescoping Split-Shearer Lemma) | `MainTheorem2A_Prop` / `coloringChannels_mainTheorem2A` (`Statement.lean:376–389`; `ColoringTelescoping.lean:62,363`; `Master.lean:76`) | $`\forall t \ge 2, 1 \le k \le t-1, c > 0, \zeta \in (0,1)`$, valid $`W`$, $`0 \le z \le (\zeta/c)(1-\zeta)^{k-1}`$: $`P_U^{\le k}(z) > 0`$ and $`1 - (\deg^{\le k}(j)/c)\zeta \le P_U^{\le k}/P_{U\setminus\{j\}}^{\le k}`$; if $`F_t(r_j^{>k}/c, \zeta) \le 1`$ for all $`j`$, then $`\theta_W \le \max((1-\zeta)^{-(k-1)}, M_{k+1}(t,\zeta), 1)\cdot(c/\zeta)`$ |
| **Main Thm 2B** (`Sec. VIII` Open Problem #2: Fixed-$`c`$ Asymptotic Optimality) | `MainTheorem2B_Prop` / `coloringChannels_mainTheorem2B` (`Statement.lean:395–416`; `ColoringTelescoping.lean:747,786,869,963,1166`; `Master.lean:81`) | $`t\zeta_{\mathrm{int}} < \frac{c}{c-1}(1+\ln t)`$ ($`c-1 \le e(1+\ln t)`$), $`\le \frac{3}{2}(1+\ln t)`$ ($`t,c \ge 3`$), $`\le \frac{3}{2}\ln t`$ ($`t \ge 55, c \ge 3`$), $`\le 2\ln t`$ ($`t \ge 3, c=2`$); explicit rates $`\Theta \le (1-B/t)^{-(B-1)}\Theta_{\mathrm{sun}}`$ (`(B+1)B ≤ t`, $`t \ge 81`$ for $`c \ge 3`$, $`t \ge 169`$ for $`c=2`$); $`\forall c \ge 2, \lim_{t\to\infty}\Theta(t,c)/\Theta_{\mathrm{sun}}(t,c) = 1`$ |
| **Main Thm 2C** (Sharp `Thm. VII.9` Constants `1.461`/`-\ln t` & Integer `1.473`/`1.542`) | `MainTheorem2C_Prop` / `coloringChannels_mainTheorem2C` (`Statement.lean:422–433`; `KappaBounds.lean:39,85,136,1487`; `Master.lean:86`) | $`\forall t \ge 3, c \ge 2`$: $`\theta_W \le \frac{1461}{1000}\Theta_{\mathrm{sun}}^{\mathbb{R}}`$ and $`\Theta(t,c) \le \frac{1461}{1000}\Theta_{\mathrm{sun}}^{\mathbb{R}}`$; $`\forall t \ge 25, c \ge 2`$: $`\Theta \le (1-\frac{1+\ln t}{t})^{-\ln t}\Theta_{\mathrm{sun}}^{\mathbb{R}}`$; $`\forall t \ge 3, c \ge 3`$: $`\Theta \le \frac{1473}{1000}\Theta_{\mathrm{sun}}`$; $`\forall t \ge 3`$: self-contained $`\Theta(t,2) \le \frac{1542}{1000}\Theta_{\mathrm{sun}}(t,2)`$ |
| **Main Thm 3** (`Sec. VI` General Uniform-Path Exact Spectral Theory) | `MainTheorem3_Prop` / `coloringChannels_mainTheorem3` (`Statement.lean:440–458`; `UniformPaths.lean:745`; `Master.lean:91`) | $`\forall t \ge 3, 0 < x \le c/2`$: unique secular angle $`\phi \in [\frac{\pi}{t+3}, \frac{\pi}{t+1})`$ with `unipSecularEq = 0`; $`\theta_{\mathrm{path}} = \Psi(\frac{\pi}{t+1}) < \theta_{\mathrm{unip}} = \Psi(\phi) \le \Psi(\frac{\pi}{t+3}) \le \theta_{\mathrm{cyc}} = \Psi(\frac{\pi}{2t})`$ (`=` at $`\frac{\pi}{t+3}`$ iff $`2x = c`$; strict $`< \theta_{\mathrm{cyc}}`$ if $`t \ge 4 \lor 2x < c`$); $`\lim_{t\to\infty}\theta_{\mathrm{unip}} = (\sqrt{x}+\sqrt{c-x})^2`$ |
| **Main Thm 4A** (Universal $`\forall t \ge 3`$ Strict Local Optimality of Real Sunflowers) | `MainTheorem4A_Prop` / `coloringChannels_mainTheorem4A` (`Statement.lean:464–475`; `LocalOptAndBlocks.lean:41,1048`; `Master.lean:96`) | $`\forall t \ge 3, 2 \le k < t`$: $`t^{k-1} < k^{t-1}`$ and positive slope $`(\Theta_{\mathrm{sun}}^{\mathbb{R}})^{-1}(\frac{k}{t} - t^{-\frac{t-k}{t-1}}) > 0`$; $`\forall t \ge 3, c > 0, \exists \varepsilon > 0`$: valid $`W \neq w_{\mathrm{sun}}^{\mathbb{R}}`$ with $`\lvert w_{[t]} - x_{\mathrm{sun}}^{\mathbb{R}}\rvert + \sum_{J \in \mathrm{nonSunSigs}} w_J < \varepsilon \implies \theta_W < \Theta_{\mathrm{sun}}^{\mathbb{R}}(t,c)`$ |
| **Main Thm 4B** (`Thm. VII.12` Strict Non-Sunflower Inequality Upgrade) | `MainTheorem4B_Prop` / `coloringChannels_mainTheorem4B` (`Statement.lean:482–501`; `KappaBounds.lean:1469`; `LocalOptAndBlocks.lean:1640`; `Master.lean:101`) | $`\forall t \ge 3, c \ge 3`$, valid $`W`/`P`$ with all shared $`\lvert J\rvert \ge b_{\mathrm{sun}}(t,c)`$: $`\theta \le \Theta_{\mathrm{sun}}(t,c)`$, and **strict** $`< \Theta_{\mathrm{sun}}(t,c)`$ whenever a non-sunflower shared signature $`J^*`$ has $`\lvert J^*\rvert > b_{\mathrm{sun}}`$, or $`t\zeta_{\mathrm{int}} < b_{\mathrm{sun}}`$, or $`\exists j \in J^*, p_j > 0`$ |
| **Constructive Witness Suite (`NV1`–`NV5`)** | `coloringChannels_nvSuite` (`LocalOptAndBlocks.lean:1656,1717,1728,1771,1877`; `Master.lean:106`) | `NV1` (`(4,11)` open sunflower + strict non-sunflower); `NV2` (`(3,3)` telescoping + `(55,3)` `1.473`/`(3/2)ln 55`); `NV3` (`(3,2,1)` exact `= 3` + `(4,5,1)` strict sandwich); `NV4` (`(5,1)` `5^2 < 3^4` + strict perturbation); `NV5` (`(4,4)` `bSun ≤ 3` + strict block gap) |

---

## 4. Specification Sanity Checks (`SpecSanity`) & Implicit Conventions

Every check below is machine-checked in `ColoringChannels/Master.lean` (`coloringChannels_nvSuite`)
or in [`scripts/specification_checks.lean`](scripts/specification_checks.lean) (executed in CI, zero `IO.`).

### 4.1 Positive Examples & Negative Trap Counterexamples
- **Negative traps & strict obstructions (`scripts/specification_checks.lean` §1):** non-sunflower `(t = 4, c = 11)` weight profile strictly below `ThetaSun 4 11` (`trap_t4_c11_non_sunflower_strictly_suboptimal`); non-sunflower `(t = 4, c = 4)` block profile (`|J*| = 3 ≥ bSun 4 4`) strictly below `ThetaSun 4 4` (`trap_t4_c4_block_strictly_suboptimal`); perturbed `(t = 5, c = 1)` profile strictly below `ThetaSunReal 5 1` (`trap_t5_local_perturbation_strictly_suboptimal`); and strict separation `thetaPath 4 5 1 < thetaUniformPath 4 5 1 < unipSpectralVal 5 1 (π/7) ≤ thetaCycle 4 5 1` (`trap_uniform_path_strictly_between_path_and_cycle`).
- **Positive & worked-example checks (`scripts/specification_checks.lean` §2):** exact `(t = 4, c = 2)` optimality & strict uniqueness (`positive_t4_c2_exact_uniqueness`), exact `(t = 3, c = 2, x = 1)` boundary equality `θ_unip = θ_cyc = 3` at `φ = π/6` (`positive_t3_c2_x1_boundary_equality`), `NV2` telescoping positivity and `(t = 55, c = 3)` bounds (`positive_nv2_telescoping_and_t55_tail`), `5^2 < 3^4` positive slope (`positive_t5_k3_slope_pos`), and all five pure-`Init` `Poly9` Regime-2 kernel `rfl` checks (`positive_regime2_poly9_kernel_checks`).

### 4.2 Dual-Definition & Derived Equivalences
- **Covering-graph independence polynomial vs. signature polynomial (`Lemma V.3`):** `lemma_V_3_indepPoly_eq_sigPoly` (`Foundation.lean:91`).
- **Exact `t = 4` 3-matching expansion:** `sigPoly_t4_eq_prod_Z4` and `sigPoly_t4_expand` (`T4Regime1.lean:182,191`).
- **Exact 6-edge complete-the-square elimination:** `P4_eq_lbFree_add_squares` (`T4Regime2Cert.lean:1111`).
- **Exact `Poly9` bucket equivalence and soundness bridge:** `sosWTreeList_eq_check` (`T4Regime2Data.lean:691`) and `evalP9_ge_margin` (`T4Regime2Cert.lean:630`).

### 4.3 Primary-Source Baseline Reproductions (`arXiv:2612.27023v1`)
- **`Lemma V.3` (Signature formula):** `lemma_V_3_indepPoly_eq_sigPoly` (`Foundation.lean:91`).
- **`Lemma VII.4` (Integer & real sunflower positivity):** `lemma_VII_4_real` and `lemma_VII_4_int` (`Foundation.lean:1364,1490`).
- **`Lemma VII.5` (General-`t` partition union bound):** `lemma_VII_5_disjointPartition` (`Foundation.lean:325`).
- **`Lemmas D.1–D.2` (`ζ_t^* < (1 + ln t)/t` and `F_b ≤ M_b`):** `lemma_D_1_zetaStarReal_lt` and `lemma_D_2_F_b_le_M_b` (`Foundation.lean:1869,1899`).

### 4.4 Condition Mutation Audit Table

| Dropped / Weakened Hypothesis | What Breaks (Concrete Counterexample / Failure) |
| :--- | :--- |
| Drop `2 * x ≤ c` in `MainTheorem3_Prop` | For $`2x > c`$, `c - 2x < 0` flips the sign of `pathPoly` linear term and `c - x(1 + sin^2 φ)` can become negative near $`\phi = \pi/2`$, invalidating `unipSpectralVal` |
| Drop `4 ≤ t ∨ 2 * x < c` in `MainTheorem3_Prop` strict cycle inequality | At $`(t = 3, c = 2, x = 1)`$ (`2x = c`, $`t = 3`$), `NV3` proves exact equality $`\theta_{\mathrm{unip}}(3,2;1) = \Psi(\pi/6) = \theta_{\mathrm{cyc}}(3,2;1) = 3`$ |
| Drop `1 ≤ k` or `k ≤ t - 1` in `MainTheorem2A_Prop` | At $`k = 0`$, `smallW` vanishes identically and $`(k - 1)`$ truncates in $`\mathbb{N}`$; at $`k = t`$, large-signature family $`\mathcal{B}`$ is empty and $`M_{t+1}`$ is vacuous |
| Drop `(c - 1) ≤ e (1 + ln t)` in `MainTheorem2B_Prop` first conjunct | For $`c \gg t`$, $`\zeta_{\mathrm{int}}(t, c) \to \zeta_t^*`$ whereas $`c/(c-1) \to 1`$; the tighter factor $`\frac{c}{c-1}(1+\ln t)`$ relies on the integer-core rounding gap when $`c - 1 \le e(1+\ln t)`$ |
| Drop `W.w ≠ realSunWeight t c` in `MainTheorem4A_Prop` | At $`W = w_{\mathrm{sun}}^{\mathbb{R}}(t,c)`$, `realWeightGrowthRate W = ThetaSunReal t c` (`ThetaSunReal_spec`), violating strict inequality `<` |
| Drop the 3-disjunct boundary criterion in `MainTheorem4B_Prop` | Eliminating the hypothetical degenerate corner $`\lvert J^*\rvert = b_{\mathrm{sun}} = t\zeta_{\mathrm{int}}(t,c) \in \mathbb{N}`$ with $`p_j = 0`$ for all $`j \in J^*`$ is not covered by `Lemma VII.5` alone (Open Boundary #4) |

### 4.5 Implicit Conventions & Edge-Case Notes
1. **Finite `0`-based indexing & exact `sInf`/`sSup` attainment:** Colors are indexed by `Fin t` and alphabet symbols by `Fin q`. Although `smallestPosRoot`, `ThetaSun`, and `ThetaMax` use Lean's `sInf`/`sSup` over `ℝ`, `FoundationSpec_Prop` proves `0 < smallestPosRoot (sigPoly W.w) ≤ c⁻¹` with `sigPoly W.w (smallestPosRoot (sigPoly W.w)) = 0`, and `ThetaSun_spec` proves `XSun t c` is nonempty inside `[1, c - 1]`, ruling out vacuous `0` defaults.
2. **Coloring profiles vs. weight profiles:** `ColoringProfile.Valid` requires pairwise distinct `c`-subsets (`Function.Injective P.subsets`) covering `Σ_q`, matching `Definition II.12` verbatim. Every valid `ColoringProfile` induces a valid `WeightProfile` (`toWeightProfile_valid`), and every uniform sunflower with `1 ≤ x ≤ c - 1` is explicitly realized by `mkUniformSunflowerProfile` (`mkUniformSunflowerProfile_spec`).
3. **Computability & choice-free split (`scripts/check_axioms.lean`):** `ColoringChannels/Statement.lean` exports `22` computable `def`s (plus `5` computable `Poly9` scaling/multiplication/remainder `def`s in `T4Regime2Data.lean` = `27` Tier 1a defs, `!isNoncomputable && !isUnsafe`, standard three axioms) and `32` `noncomputable def`s (Tier 1c, `!isUnsafe`), while `ColoringChannels/T4Regime2Data.lean` exports `7` pure-`Init` computable `Poly9` evaluator/checker `def`s (Tier 1b) that are **strictly choice-free** (`[propext, Quot.sound]`, zero `Classical.choice`).
4. **Trust Base & kernel `rfl` budget disclosure:** All `10` declaration modules build under Lean `4.36.0` + Mathlib `v4.36.0` with zero `sorry`, no custom axioms (standard Lean axioms `{propext, Classical.choice, Quot.sound}` only), and zero `native_decide`. `ColoringChannels/T4Regime2Data.lean` uses **one** explicit kernel `rfl` evaluation budget (`set_option maxRecDepth 2000` and `set_option maxHeartbeats 8000000` on `remP9_margin_pos_check`, `L697–L699`) to evaluate the 9-variable degree-4 `Poly9` integer polynomial identity inside the Lean kernel; the other `9` modules use zero `maxRecDepth` or `maxHeartbeats` overrides.

---

## 5. Manuscript-to-Lean Deviations

Every theorem and formula in `paper/Main.tex` is verified in `ColoringChannels/Master.lean`. The following four transparent presentation-to-Lean conventions are explicitly documented:

1. **Analytic `Θ(1/t^3)` sandwich gap width & hyperbolic-band positivity (`MainTheorem3_Prop`):** `MainTheorem3_Prop` (`ColoringChannels/Statement.lean:440–458`) proves the unique secular angle `φ ∈ [π/(t+3), π/(t+1))`, exact closed-form two-sided sandwich `thetaPath t c x = unipSpectralVal c x (π / (t + 1)) < thetaUniformPath t c x = unipSpectralVal c x φ ≤ unipSpectralVal c x (π / (t + 3)) ≤ thetaCycle t c x = unipSpectralVal c x (π / (2 * t))` (with exact equality criteria), and the limit `(√x + √(c - x))^2`. Explicit hyperbolic-band positivity on `[0, (√x + √(c - x))^{-2}]` is proved inside `ColoringChannels/UniformPaths.lean` (and implied by `θ_unip = Ψ(φ) < (√x + √(c - x))^2`), while the asymptotic scaling `Ψ(π/(t+3)) - Ψ(π/(t+1)) = (4π^2/t^3)(2x + c√(x/(c-x))) + O(t^{-4}) = Θ(t^{-3})` in `paper/Main.tex` is an immediate elementary Taylor corollary of those exact formalized endpoints rather than a separate Big-Theta clause in `MainTheorem3_Prop`.
2. **Self-contained `c = 2` constant `1.542` vs. Gubarev (2018) (`MainTheorem2C_Prop`):** `MainTheorem2C_Prop` (`ColoringChannels/Statement.lean:422–433`) is quantified over integer `t, c` and proves the completely self-contained bound `ThetaMax t 2 ≤ (1542 / 1000) * ThetaSun t 2` for all `t ≥ 3` without assuming Gubarev (2018) / Bariffi et al. `Theorem VII.13` (`Θ(t, 2) = Θ_sun(t, 2)`). In prose, we note that combining our `c ≥ 3` factor `1.473` with `Theorem VII.13` immediately gives `1.473` for all `c ≥ 2`, while keeping the Lean formalization 100% self-contained.
3. **Full `(2^t - t - 1)`-dimensional polytope parameterization & algebraic local optimality (`MainTheorem4A_Prop`):** In `MainTheorem4A_Prop` (`ColoringChannels/Statement.lean:464–475`), Clause 1 certifies `t^(k-1) < k^(t-1)` and strict positivity of the closed-form algebraic first-order slope expression `(Θ_sun^R)^{-1}(k/t - t^{-(t-k)/(t-1)})` without introducing Lean `HasDerivAt` calculus, and Clause 2 states strict local optimality on the `L^1` ball `|W.w Finset.univ - xSunReal t c| + ∑ J ∈ nonSunSigs t, W.w J < ε` over the `1 + (2^t - t - 2) = 2^t - t - 1` shared-signature coordinates. Because `W.Valid` enforces `W.w {j} = c - ∑_{j ∈ J, |J| ≥ 2} W.w J`, these `2^t - t - 1` coordinates uniquely and linearly determine the `t` private coordinates `W.w {j}` across the entire feasible polytope in `ℝ^{2^t - 1}`.
4. **Offline numerical discovery vs. kernel `rfl` certificate (`ColoringChannels/T4Regime2Data.lean`):** Preliminary numerical LP/SDP scripts were used offline solely to discover candidate integer weights for the `t = 4` Regime-2 SOS/Handelman decomposition and are not shipped as proof evidence. The shipped certificate is verified unconditionally inside the Lean 4.36.0 kernel via pure-`Init` `rfl` (`remP9_margin_pos_check` with disclosed `set_option maxRecDepth 2000` and `set_option maxHeartbeats 8000000`) and independently re-verified from `verify/regime2_cert.json` (`SHA-256 = 7fa727b5a166175a00d8124af6d1a5c9635824bfc3e86d76afca02150c779b89`) in 100% pure-stdlib exact `Fraction` arithmetic (`verify/test_verify.py`, `max_abs_error = "0"`).

### Preserved Open Boundaries (Not Claimed)
1. **Conjecture VII.14 for $`t \ge 5, c \ge 3`$** (specifically $`t = 5, c \ge 5`$ and $`t \ge 6, c \ge 3`$): exact global equality $`\Theta(t, c) = \Theta_{\mathrm{sun}}(t, c)`$ remains open beyond our fixed-$`c`$ asymptotic theorem (`MainTheorem2B`), universal `1.473` factor (`MainTheorem2C`), and full-dimensional strict local optimality (`MainTheorem4A`).
2. **Continuous $`t = 4`$ real-core relaxation $`\Theta^{\mathbb{R}}(4) = \Theta_{\mathrm{sun}}^{\mathbb{R}}(4)`$:** `MainTheorem1` resolves all discrete integer capacities $`c \ge 2`$ (via $`\zeta_4^* = 1 - 3 \cdot 4^{-4/3} \approx 0.52753 \le \zeta_{\mathrm{int}}(4, c) < 267/500`$ for $`c \ge 3`$); global optimality over the continuous polytope at the irrational threshold $`\zeta_4^*`$ is not claimed in `MainTheorem1_Prop` and remains open.
3. **`Section VIII` Open Problems #3 and #4:** $`1/\mathrm{poly}(q)`$ approximation hardness of $`\mathcal{C}(q, \mathbf{I})`$ and explicit capacity-achieving coloring-channel codes remain open.
4. **Degenerate corner in `MainTheorem4B`:** eliminating the hypothetical degenerate corner $`\lvert J^*\rvert = b_{\mathrm{sun}} = t\zeta_{\mathrm{int}}(t, c) \in \mathbb{N}`$ with $`p_j = 0`$ on all $`j \in J^*`$ under the 3-disjunct strict non-sunflower criterion remains open.
