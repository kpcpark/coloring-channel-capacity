# Extremal Capacity of Coloring Channels: Full Resolution of the $t = 4$ Sunflower Conjecture, Fixed-`c` Asymptotic Optimality via Coloring-Telescoping Split-Shearer, and Exact Uniform-Path Spectral Theory

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](lean-toolchain)
[![Mathlib4 v4.36.0](https://img.shields.io/badge/Mathlib4-v4.36.0-informational)](lake-manifest.json)
[![Kernel: 0 sorry | standard axioms](https://img.shields.io/badge/Kernel-0%20sorry%20%7C%20standard%20axioms-brightgreen)](scripts/check_axioms.lean)
[![Human Audit: Statement.lean (505 lines)](https://img.shields.io/badge/Human%20Audit-Statement.lean%20(505%20lines)-blueviolet)](ColoringChannels/Statement.lean)
[![Verify CI](https://github.com/kpcpark/coloring-channel-capacity/actions/workflows/verify.yml/badge.svg)](https://github.com/kpcpark/coloring-channel-capacity/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25445470.svg)](https://doi.org/10.5281/zenodo.25445470)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Formally verified in **Lean 4.36.0 + Mathlib4** (`11,894` lines across `10` strictly acyclic Lean 4.36 `module`-header declaration modules plus `24`-line zero-declaration thin root barrel `ColoringChannels.lean` = `11,918` total lines in independent namespace `ColoringChannels`; `123` public / `316` total source theorems; `0` `sorry` placeholders, no custom axioms [standard Lean axioms `{propext, Classical.choice, Quot.sound}` only], `0` `native_decide`, `0` compiler warnings, and one disclosed pure-`Init` kernel `rfl` evaluation budget `set_option maxRecDepth 2000` and `set_option maxHeartbeats 8000000` on `ColoringChannels.Regime2Data.remP9_margin_pos_check` in `ColoringChannels/T4Regime2Data.lean`; fail-closed `scripts/check_axioms.lean` with Tier 0 `.olean` isolation on `ColoringChannels.Statement`, Tier 1a/1b/1c computability & choice-freedom audit across `27` computable defs, `7` strictly choice-free pure-`Init` `Poly9` defs inside `[propext, Quot.sound]`, and `32` noncomputable spec defs, Tier 2 audit across `78` principal theorems spanning all `9` proof modules, Tier 3 extended source guard across all `12` non-exempt `.lean` files, machine-checked `scripts/specification_checks.lean` with zero `IO.`, and required sequential `lake env leanchecker -v` `.olean` replay) paired with a **proof-free human-auditable specification [`ColoringChannels/Statement.lean`](ColoringChannels/Statement.lean) (`505` lines, `27,058` bytes, `9` Mathlib-only public imports; mapped 1:1 to `arXiv:2612.27023v1` in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md))**, a **100% pure Python 3.10+ standard-library Zero-Float** exact verification suite (`verify/verify_coloring_channels.py`, `verify/primitives.py`, `verify/checks.py`, `verify/test_verify.py`, `verify/regime2_cert.json`, `max_abs_error = "0"`), a self-contained full-proof manuscript (`paper/Main.tex`), and structured project metadata (`formalization.yaml` v0.4).

> **Extremal Capacity of Coloring Channels: Full Resolution of the $t = 4$ Sunflower Conjecture, Fixed-`c` Asymptotic Optimality via Coloring-Telescoping Split-Shearer, and Exact Uniform-Path Spectral Theory**
> Yoon-Jong Lee (2026) — Resolving `Conjecture VII.14` ($t = 4, \forall c \ge 2$), `Section VIII Open Problem #2`, and the `Section VI` general uniform-path spectral row while tightening `Theorem VII.9` and upgrading `Theorem VII.12` of Jessica Bariffi, Tomer Cohen, Antonia Wachter-Zeh, and Eitan Yaakobi (*Capacity and Reconstructibility of Coloring Channels*, [`arXiv:2612.27023v1`](https://arxiv.org/abs/2612.27023), `[cs.IT]`, 16 Dec 2026).

- **Zenodo Archive (Concept DOI, all versions):** [`10.5281/zenodo.25445470`](https://doi.org/10.5281/zenodo.25445470)
- **Zenodo Version DOI (`v1.0.0`):** [`10.5281/zenodo.25445471`](https://doi.org/10.5281/zenodo.25445471)
- **Repository:** [`kpcpark/coloring-channel-capacity`](https://github.com/kpcpark/coloring-channel-capacity)
- **Manuscript:** [`paper/Main.pdf`](paper/Main.pdf) ([`paper/Main.tex`](paper/Main.tex); on this `palomar` branch, archival `v1.0.0` `paper/Main.pdf` is preserved unchanged while minor scope clarifications are applied in `paper/Main.tex`, `formalization.yaml`, `README.md`, and `REVIEW_GUIDE.md`)
- **Proof-free specification & audit map:** [`ColoringChannels/Statement.lean`](ColoringChannels/Statement.lean) · [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)
- **Palomar Challenge/Solution pair (`palomar` branch):** [`Challenge.lean`](Challenge.lean) · [`Solution.lean`](Solution.lean) · [`comparator.json`](comparator.json) *(curates seven individual headline theorems `coloringChannels_mainTheorem1` through `coloringChannels_mainTheorem4B`; outside `comparator.json`, `ColoringChannels/` also contains `FoundationSpec`, constructive witnesses `NV1`–`NV5`, and repository-wide summary bundles)*
- **Formalization metadata:** [`formalization.yaml`](formalization.yaml)

---

## What a Human Must Check

Machine checking guarantees that every derivation obeys Lean 4's kernel rules, but human inspection is essential to confirm that the formal definitions faithfully capture coloring profiles $`\mathcal{P}_c^{(t)}`$, the covering-graph independence polynomial $`I(G_{\mathrm{cov}}(\mathbf{I}), -z)`$, growth rates $`\theta_{\mathbf{I}} = 1/\rho`$, uniform sunflower capacities $`\Theta_{\mathrm{sun}}(t, c)`$ and $`\Theta_{\mathrm{sun}}^{\mathbb{R}}(t, c)`$, Appendix D kernels $`F_b, M_b`$, and uniform-path recurrences from `arXiv:2612.27023v1`. Inspect the single proof-free file **[`ColoringChannels/Statement.lean`](ColoringChannels/Statement.lean)** (`505` lines, `27,058` bytes, SHA-256 `3f9ea9a40fced5122015f78d894805064ed8be9a63c165c6d18f988f2f95ee80`) together with **[`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)** (notation table, three-column boundary sheet, specification sanity checks, condition mutation audit table, and Manuscript-to-Lean deviations):

1. **Zero proof code & Mathlib-only isolation (Tier 0 `.olean` check):** `ColoringChannels/Statement.lean` carries a Lean 4.36 `module` header, declares `9` explicit `public import Mathlib.*` lines (`L3–L11`; `11` direct header imports including Lean 4's `2` implicit `Init` entries), `0` local imports (`0` other `ColoringChannels.*` modules), `0` user `theorem`/`lemma`/`example`/`by` proofs (`6` compiler-auxiliary lemmas filtered by `isCompilerAuxName`, `84` non-internal / `103` total declarations).
2. **Primary-source fidelity (`FoundationSpec_Prop`):** `ColoringChannels/Foundation.lean` recovers `Lemma V.3` (covering-graph independence polynomial = signature polynomial), smallest positive root existence $`0 < \rho(W) \le c^{-1}`$, integer and real `Lemma VII.4`, general-`t` `Lemma VII.5` union bound, and `Lemmas D.1–D.2` verbatim before proving the four headline theorems.
3. **Fail-closed kernel, computability, metadata & extended Tier 3 source audit (`scripts/check_axioms.lean` & `.github/workflows/verify.yml`):**
   - **Compile-time specification locks:** definitional equality between `coloringChannels_all_main_specs` (`ColoringChannels/Master.lean`) + all `8` top-level specification theorems and the `: Prop` specs in `ColoringChannels/Statement.lean`.
   - **Tier 0:** standalone `.olean` isolation of `ColoringChannels.Statement` (`trustLevel := 0, loadExts := false`).
   - **Tier 1a (`27` computable defs), Tier 1b (`7` strictly choice-free pure-`Init` `Poly9` defs inside `[propext, Quot.sound]`), & Tier 1c (`32` noncomputable spec defs):** all `66` audited definitions checked `!isUnsafe` (`34` also `!isNoncomputable`) strictly inside standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
   - **Tier 2 (`78` principal theorems):** theorems spanning all `9` proof modules strictly inside `[propext, Classical.choice, Quot.sound]` with `!isUnsafe`.
   - **Tier 3 & Lean 4.36 `module` guard:** verifies Lean 4.36 `module` headers, line/byte caps, zero `unsafe`/`implemented_by`/`extern`/`csimp`, and zero extended forbidden tokens (`partial`/`initialize`/`run_cmd`/`IO.`/`Lean.Elab`/`opaque`/`macro`/`syntax`) across all `12` non-exempt `.lean` files, pure-stdlib `formalization.yaml` v0.4 cross-check, machine-checked `scripts/specification_checks.lean` (zero `IO.`), and required sequential `lake env leanchecker -v` `.olean` replay across all `10` declaration modules.
   - **Trust Base resource budget disclosure:** `ColoringChannels/T4Regime2Data.lean` uses one explicit kernel `rfl` budget (`set_option maxRecDepth 2000` and `set_option maxHeartbeats 8000000` on `remP9_margin_pos_check`, `L697–L699`) to verify the 9-variable degree-4 integer `Poly9` certificate strictly inside the Lean kernel (`0` `native_decide`); the other `9` modules use zero `maxRecDepth` or `maxHeartbeats` overrides.

---

## 1. Summary of Main Results

| Result | Scope & Exact Statement | Lean Spec Theorem |
| :--- | :--- | :--- |
| **FoundationSpec (`arXiv:2612.27023v1` Core Recovery)** | Exact recovery of `Lemma V.3` ($`I(G_{\mathrm{cov}}, -z) = P_{\mathrm{sig}}(w_P; z)`$), $`0 < \rho(W) \le c^{-1}`$, $`c < \Theta_{\mathrm{sun}} \le \Theta_{\mathrm{sun}}^{\mathbb{R}}`$, integer & real `Lemma VII.4`, general-`t` `Lemma VII.5` union bound, and `Lemmas D.1–D.2` ($`\zeta_t^* < (1+\ln t)/t`$, $`F_b \le M_b`$) | `coloringChannels_foundationSpec` (`Master.lean` / `Foundation.lean`) |
| **Main Theorem 1 (`Conjecture VII.14` for $`t = 4, \forall c \ge 2`$ + Strict Uniqueness)** | Unconditional full resolution of $`\Theta(4, c) = \Theta_{\mathrm{sun}}(4, c)`$ and exact uniqueness $`\mathcal{O}(4, c) = \{\text{uniform sunflowers with } x \in X_{\mathrm{sun}}(4, c)\}`$ for **all** $`c \ge 2`$ (conquering all open $`c \ge 11`$ plus self-contained $`c \in [2, 10]`$ without Gubarev 2018) via $`\zeta_{\mathrm{int}}(4,c) < 267/500`$, $`y_{ij} \le 125/233 < 1`$, Regime 1 AM-GM, Regime 2 exact 6-edge square completion + pure-`Init` `Poly9` 4-square / 4-level Horner-Handelman `rfl` certificate ($`\mathrm{NET\_MARGIN} = \frac{20338712632371}{15625000000000000} > 0`$), and `(4, 2)` 139-profile check | `coloringChannels_mainTheorem1` (`Master.lean` / `T4Regime1.lean` / `T4Regime2Data.lean` / `T4Regime2Cert.lean`) |
| **Main Theorems 2A, 2B & 2C (`(k - 1)` Coloring-Telescoping, `Sec. VIII` Open Problem #2 & Sharp Constants)** | **(2A)** Single-coloring deletion sharpens `Lemma D.4` from $`(1-\zeta)^{-k}`$ to $`(1-\zeta)^{-(k-1)}`$; **(2B)** universal $`t\zeta_{\mathrm{int}}`$ bounds and explicit rates proving $`\lim_{t\to\infty}\Theta(t,c)/\Theta_{\mathrm{sun}}(t,c) = 1`$ for every fixed $`c \ge 2`$; **(2C)** tightens `Theorem VII.9` from `1.695` to **`1.461`** ($`\forall t \ge 3, c \ge 2`$) and exponent from $`-(1+\ln t)`$ to **$-\ln t$** ($`t \ge 25`$), plus uniform integer-core factors **`1.473`** ($`\forall t \ge 3, c \ge 3`$) and self-contained **`1.542`** ($`\forall t \ge 3, c = 2`$) | `coloringChannels_mainTheorem2A`, `coloringChannels_mainTheorem2B`, `coloringChannels_mainTheorem2C` (`Master.lean` / `ColoringTelescoping.lean` / `KappaBounds.lean`) |
| **Main Theorem 3 (`Sec. VI` General Uniform-Path Spectral Theory)** | For every $`t \ge 3`$ and $`0 < x \le c/2`$: unique secular angle $`\phi \in [\frac{\pi}{t+3}, \frac{\pi}{t+1})`$ with $`\theta_{\mathrm{unip}} = \Psi(\phi)`$ (ruling out any hyperbolic edge state above $`(\sqrt{x}+\sqrt{c-x})^2`$, proved in `UniformPaths.lean`) via $`4\cos^2\phi \cdot f(\frac{1}{2\cos\phi};\phi) = \sin((t+3)\phi)`$ and derivative-free monotonicity, exact closed-form two-sided sandwich $`\theta_{\mathrm{path}} = \Psi(\frac{\pi}{t+1}) < \theta_{\mathrm{unip}} \le \Psi(\frac{\pi}{t+3}) \le \theta_{\mathrm{cyc}} = \Psi(\frac{\pi}{2t})`$ (analytic gap $`\Theta(1/t^3)`$ outside Lean; equality at $`\frac{\pi}{t+3}`$ iff $`2x = c`$; strict $`< \theta_{\mathrm{cyc}}`$ for $`t \ge 4 \lor 2x < c`$), and exact limit $`(\sqrt{x}+\sqrt{c-x})^2`$ | `coloringChannels_mainTheorem3` (`Master.lean` / `UniformPaths.lean`) |
| **Main Theorems 4A, 4B & `NV1`–`NV5` (Universal Local Optimality & Strict `Thm. VII.12` Upgrade)** | **(4A)** $`t^{k-1} < k^{t-1}`$ ($`2 \le k < t`$), strict positivity of the closed-form algebraic first-order slope factor, second-order $`\delta x^2`$ absorption, and derivative-free Lipschitz telescoping isolating $`w_{\mathrm{sun}}^{\mathbb{R}}(t,c)`$ as a strict local maximizer across the $`(2^t - t - 1)`$-coordinate shared-weight feasible polytope ($`\forall t \ge 3, c > 0`$, proved algebraically without `HasDerivAt`); **(4B)** upgrades `Theorem VII.12` to strict inequality $`\theta < \Theta_{\mathrm{sun}}(t,c)`$ under the 3-disjunct boundary criterion ($`\forall t \ge 3, c \ge 3`$) via strict log-convexity of $`F_b`$, strict Bernoulli, and certified Case-2 $`M_{b_0}(\hat\zeta_t) < 1`$ bounds + constructive witnesses `NV1`–`NV5` (outside `comparator.json`) | `coloringChannels_mainTheorem4A`, `coloringChannels_mainTheorem4B`, `coloringChannels_nvSuite` (`Master.lean` / `LocalOptAndBlocks.lean`) |

---

## 2. Lean-vs-Prose & Transparency Boundaries

Full details are tabulated in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) §5 (`Manuscript-to-Lean Deviations`):

- **Exact formalized endpoints vs. analytic $`\Theta(1/t^3)`$ gap (`MainTheorem3_Prop`):** Lean formalizes the exact two-sided sandwich $`\Psi(\pi/(t+1)) < \theta_{\mathrm{unip}} \le \Psi(\pi/(t+3)) \le \Psi(\pi/(2t))`$ and limit $`(\sqrt{x}+\sqrt{c-x})^2`$; the asymptotic $`\Theta(1/t^3)`$ gap scaling in the manuscript is an elementary Taylor corollary of those exact endpoints.
- **Self-contained $`c = 2`$ factor `1.542` (`MainTheorem2C_Prop`):** Lean proves `ThetaMax t 2 ≤ (1542 / 1000) * ThetaSun t 2` without assuming Gubarev (2018) / `Theorem VII.13` (combining with `Theorem VII.13` immediately gives `1.473` for all $`c \ge 2`$).
- **Kernel `rfl` evaluation budget (`ColoringChannels/T4Regime2Data.lean`):** `remP9_margin_pos_check` (`L697–L699`) explicitly sets `maxRecDepth 2000` and `maxHeartbeats 8000000` to verify the pure-`Init` `Poly9` certificate strictly inside the Lean kernel (`0` `native_decide`); all other `9` modules use zero `maxRecDepth` or `maxHeartbeats` overrides.

---

## 3. Standalone Python Verification Suite & Exploratory Solver Disclosure

The standalone verifier in [`verify/verify_coloring_channels.py`](verify/verify_coloring_channels.py) (with [`verify/primitives.py`](verify/primitives.py), [`verify/checks.py`](verify/checks.py), [`verify/test_verify.py`](verify/test_verify.py), and [`verify/regime2_cert.json`](verify/regime2_cert.json), `7` pytest tests, `< 1s`) uses **100% Python 3.10+ standard library only** under **strict Zero-Float exact arithmetic** (`fractions.Fraction` and arbitrary-precision integers, `0` float literals, `0` true-division `/` operators, `max_abs_error = "0"`; `pytest` is used solely as the optional test runner; see [`verify/requirements.txt`](verify/requirements.txt)).

- **Exploratory solver disclosure:** During preliminary hypothesis discovery (not shipped as proof evidence), numerical LP/SDP optimization scripts were used offline solely to synthesize candidate integer certificate weights for the $`t = 4`$ Regime-2 SOS/Handelman decomposition. Every check in `verify/` is 100% pure-stdlib Zero-Float exact `Fraction` arithmetic (independently re-verifying all `715` Handelman terms and `4` squares against `verify/regime2_cert.json` with `0` monomial discrepancy), and every theorem in the paper is proved unconditionally in the Lean 4.36.0 kernel.

---

## 4. Open Boundaries Preserved

The following **four** questions remain **open** and are not claimed:

1. **`Conjecture VII.14` for $`t \ge 5, c \ge 3`$** (specifically $`t = 5, c \ge 5`$ and $`t \ge 6, c \ge 3`$): exact global equality $`\Theta(t, c) = \Theta_{\mathrm{sun}}(t, c)`$ remains open beyond our fixed-`c` asymptotic theorem (`MainTheorem2B`), universal `1.473` bound (`MainTheorem2C`), and full-dimensional strict local optimality (`MainTheorem4A`).
2. **Continuous $`t = 4`$ real-core relaxation $`\Theta^{\mathbb{R}}(4) = \Theta_{\mathrm{sun}}^{\mathbb{R}}(4)`$:** `MainTheorem1` resolves all discrete integer capacities $`c \ge 2`$ (via $`\zeta_4^* = 1 - 3 \cdot 4^{-4/3} \approx 0.52753 \le \zeta_{\mathrm{int}}(4, c) < 267/500`$ for $`c \ge 3`$); global optimality over the continuous polytope at the irrational threshold $`\zeta_4^*`$ is not claimed and remains open.
3. **`Section VIII` Open Problems #3 and #4:** $`1/\mathrm{poly}(q)`$ approximation hardness of $`\mathcal{C}(q, \mathbf{I})`$ and explicit capacity-achieving coloring-channel codes remain outside our scope.
4. **`MainTheorem4B` degenerate boundary corner:** eliminating the hypothetical degenerate corner $`\lvert J^*\rvert = b_{\mathrm{sun}} = t\zeta_{\mathrm{int}}(t, c) \in \mathbb{N}`$ with zero private weights $`p_j = 0`$ on all $`j \in J^*`$ under the 3-disjunct strict non-sunflower criterion remains open.

---

## 5. Repository Layout

```text
coloring-channel-capacity/
├── ColoringChannels.lean               # Thin 0-declaration root barrel (24L, module header)
├── ColoringChannels/
│   ├── Statement.lean                  # Module 0: Proof-free Mathlib-only spec (505L, 0 user thms)
│   ├── Foundation.lean                 # Module 1: Lem. V.3, Lems. VII.4-5, Lems. D.1-2 (1,994L)
│   ├── T4Regime1.lean                  # Module 2: t = 4 Regime 1, monotonicity & (4, 2) (1,166L)
│   ├── T4Regime2Data.lean              # Module 3: Pure-Init Poly9 kernel cert data (704L; maxRecDepth 2000, maxHeartbeats 8e6)
│   ├── T4Regime2Cert.lean              # Module 4: 6-edge square completion, S_4 stitch & Main Thm 1 (1,547L)
│   ├── ColoringTelescoping.lean        # Module 5: (k - 1) Split-Shearer & Open Problem #2 (1,333L)
│   ├── KappaBounds.lean                # Module 6: 1.461 / -ln t / 1.473 / 1.542 & small-t Case 2 (1,535L)
│   ├── UniformPaths.lean               # Module 7: Derivative-free uniform-path spectral theory (1,008L)
│   ├── LocalOptAndBlocks.lean          # Module 8: Universal local opt, Thm. VII.12 upgrade & NV1-NV5 (1,927L)
│   └── Master.lean                     # Module 9: All 8 top-level specs, NV1-NV5 & summary (175L)
├── scripts/
│   ├── check_axioms.lean               # Fail-closed Tier 0 / 1a / 1b / 1c / 2 / 3 extended audit
│   └── specification_checks.lean       # Machine-checked SpecSanity checks, zero IO.
├── verify/
│   ├── regime2_cert.json               # Self-describing exact integer Regime-2 certificate (47,938B)
│   ├── primitives.py                   # Pure-stdlib Zero-Float exact rational & Sturm primitives
│   ├── checks.py                       # Pure-stdlib Zero-Float theorem & NV1-NV5 verification suites
│   ├── verify_coloring_channels.py     # Standalone CLI exact verifier (max_abs_error = "0")
│   ├── test_verify.py                  # 7 pytest checks incl. Zero-Float AST self-audit
│   └── requirements.txt                # Zero external runtime dependencies
├── paper/
│   ├── Main.tex                        # Self-contained full-proof manuscript
│   └── Main.pdf                        # Compiled manuscript (pdflatex 2-pass, 0 warnings)
├── .github/workflows/verify.yml        # Serial build, module/Tier-3/YAML guards, check_axioms, leanchecker, pytest
├── formalization.yaml                  # Mathlib-initiative v0.4 formalization metadata
├── REVIEW_GUIDE.md                     # Notation, 3-col boundary sheet, SpecSanity, SHA-256 & Deviations
├── CITATION.cff                        # Machine-readable citation metadata
├── lakefile.toml / lake-manifest.json / lean-toolchain
└── LICENSE                             # MIT License
```

---

## AI-Assistance and Methodology Disclosure

In the spirit of full scientific transparency, proof exploration, offline numerical certificate discovery, exact Python verification coding, Lean 4 formalization, and manuscript drafting were predominantly AI-assisted using Google Antigravity under the author's direction. The human author directed problem selection, soundness constraints, line-by-line auditing of `ColoringChannels/Statement.lean` against the rendered PDF of `arXiv:2612.27023v1`, prior-art attribution separating classical foundations (Cartier–Foata 1969, Heilmann–Lieb 1972, Shearer 1985, Scott–Sokal 2005, Handelman 1988, Gubarev 2018, Yu–Schwartz 2026, and Bariffi–Cohen–Wachter-Zeh–Yaakobi 2025/2026), and explicit preservation of Lean-vs-prose and all four open-problem boundaries. All mathematical claims are independently machine-checked by the Lean 4.36.0 kernel against pinned Mathlib4 `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) with zero `sorry`, no custom axioms (standard Lean axioms only), zero `native_decide`, zero compiler overrides, zero meta/IO escape hatches, and one disclosed kernel `rfl` evaluation budget (`maxRecDepth 2000`, `maxHeartbeats 8000000`) in `ColoringChannels/T4Regime2Data.lean`.

---

## Contact

Open to research collaboration, specification reviews, and formal-verification inquiries: kpclee22@gmail.com | ORCID: https://orcid.org/0009-0003-8085-8815
