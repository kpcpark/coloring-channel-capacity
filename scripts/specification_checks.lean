module

public import ColoringChannels

/-!
# Standalone Specification Sanity & Edge-Case Checks (`scripts/specification_checks.lean`)

Machine-checked companion to `REVIEW_GUIDE.md` ("Specification Sanity Checks & Implicit Conventions"),
verifying with zero `IO.` calls:
1. Negative trap counterexamples & strict suboptimality obstructions:
   - Non-sunflower `(t = 4, c = 11)` weight profile strictly below `ThetaSun 4 11`;
   - Non-sunflower `(t = 4, c = 4)` block profile (`|J*| = 3 ≥ bSun 4 4`) strictly below `ThetaSun 4 4`;
   - Non-sunflower local perturbation at `(t = 5, c = 1)` strictly below `ThetaSunReal 5 1`;
   - Strict separation `thetaPath < thetaUniformPath < unipSpectralVal 5 1 (π / 7) ≤ thetaCycle`
     at `(t = 4, c = 5, x = 1)`.
2. Positive & worked-example structural checks matching `NV1`–`NV5`, `(t = 4, c = 2)` exact
   uniqueness, pure-`Init` `Poly9` Regime-2 certificate checks, and exact `(t = 3, c = 2, x = 1)`
   uniform-path boundary equality `thetaUniformPath = thetaCycle = 3`.
3. Direct compile-time specification-lock reproductions for all eight top-level `: Prop`
   specifications and `coloringChannels_all_main_specs` in `ColoringChannels/Master.lean`.
-/

namespace ColoringChannels.SpecChecks

@[expose] public section

/-! ### 1. Negative Trap Counterexamples & Strict Suboptimality Obstructions -/

theorem trap_t4_c11_non_sunflower_strictly_suboptimal :
    ∃ W : WeightProfile 4 11, W.Valid ∧ weightGrowthRate W < ThetaSun 4 11 :=
  nv1_t4_c11_open.2

theorem trap_t4_c4_block_strictly_suboptimal :
    bSun 4 4 ≤ 3 ∧
    ∃ W : WeightProfile 4 4, W.Valid ∧
      (∀ J : Finset (Fin 4), 2 ≤ J.card → 0 < W.w J → bSun 4 4 ≤ J.card) ∧
      weightGrowthRate W < ThetaSun 4 4 :=
  nv5_blocks_strict_witness

theorem trap_t5_local_perturbation_strictly_suboptimal :
    ∃ W : RealWeightProfile 5 1, W.Valid ∧ W.w ≠ realSunWeight 5 1 ∧
      realWeightGrowthRate W < ThetaSunReal 5 1 :=
  nv4_local_opt_witness.2.2

theorem trap_uniform_path_strictly_between_path_and_cycle :
    thetaPath 4 5 1 < thetaUniformPath 4 5 1 ∧
    thetaUniformPath 4 5 1 < unipSpectralVal 5 1 (Real.pi / 7) ∧
    unipSpectralVal 5 1 (Real.pi / 7) ≤ thetaCycle 4 5 1 ∧
    thetaUniformPath 4 5 1 < thetaCycle 4 5 1 :=
  nv3_uniform_path_witnesses.2

/-! ### 2. Positive & Worked-Example Structural Checks -/

theorem positive_t4_c2_exact_uniqueness :
    ThetaMax 4 2 = ThetaSun 4 2 ∧
    (∀ W : WeightProfile 4 2, W.Valid →
      weightGrowthRate W ≤ ThetaSun 4 2 ∧
      (weightGrowthRate W = ThetaSun 4 2 ↔ ∃ x ∈ XSun 4 2, isUniformSunflowerWeight W x)) := by
  rcases coloringChannels_mainTheorem1 2 le_rfl with ⟨_, hW, hMax, _, _⟩
  exact ⟨hMax, hW⟩

theorem positive_t3_c2_x1_boundary_equality :
    unipSecularEq 3 2 1 (Real.pi / 6) = 0 ∧
    thetaUniformPath 3 2 1 = 3 ∧
    thetaCycle 3 2 1 = 3 :=
  nv3_uniform_path_witnesses.1

theorem positive_nv2_telescoping_and_t55_tail :
    (∃ W : RealWeightProfile 3 ((3 : ℕ) : ℝ), W.Valid ∧
      0 < sigPolyOn (fun J => if J.card ≤ 1 then W.w J else 0) Finset.univ (1 / 6 : ℝ)) ∧
    (ThetaSun 55 3 ≤ ThetaMax 55 3 ∧
      ThetaMax 55 3 ≤ (1473 / 1000 : ℝ) * ThetaSun 55 3 ∧
      ((55 : ℕ) : ℝ) * zetaInt 55 3 ≤ (3 / 2 : ℝ) * Real.log ((55 : ℕ) : ℝ)) :=
  nv2_telescoping_and_c3_tail

theorem positive_t5_k3_slope_pos :
    5 ^ 2 < 3 ^ 4 ∧
    0 < (ThetaSunReal 5 1)⁻¹ *
      ((3 : ℝ) / 5 - (5 : ℝ) ^ (-(((5 - 3 : ℕ) : ℝ) / ((5 - 1 : ℕ) : ℝ)))) :=
  ⟨nv4_local_opt_witness.1, nv4_local_opt_witness.2.1⟩

theorem positive_regime2_poly9_kernel_checks :
    (List.range 19).all (fun i => Regime2Data.checkBoundedPoly 1 (Regime2Data.formPoly i)) = true ∧
    Regime2Data.sosWTreeList.all (fun p => Regime2Data.checkBoundedPoly 2 p.1) = true ∧
    Regime2Data.sosWTreeList.map (fun p => Regime2Data.ofSPoly p.1) =
      Regime2Data.sosWTreeList.map Prod.snd ∧
    Regime2Data.checkL1Nonneg Regime2Data.handelmanHornerData = true ∧
    decide ((0 : Int) < Regime2Data.marginP9 Regime2Data.remP9) = true :=
  ⟨Regime2Data.formPoly_bounded_check, Regime2Data.sosWTreeList_bounded_check,
   Regime2Data.sosWTreeList_eq_check, Regime2Data.handelmanData_nonneg_check,
   Regime2Data.remP9_margin_pos_check⟩

/-! ### 3. Direct Specification-Lock Reproductions -/

example : FoundationSpec_Prop := coloringChannels_foundationSpec
example : MainTheorem1_Prop := coloringChannels_mainTheorem1
example : MainTheorem2A_Prop := coloringChannels_mainTheorem2A
example : MainTheorem2B_Prop := coloringChannels_mainTheorem2B
example : MainTheorem2C_Prop := coloringChannels_mainTheorem2C
example : MainTheorem3_Prop := coloringChannels_mainTheorem3
example : MainTheorem4A_Prop := coloringChannels_mainTheorem4A
example : MainTheorem4B_Prop := coloringChannels_mainTheorem4B
example :
    FoundationSpec_Prop ∧ MainTheorem1_Prop ∧ MainTheorem2A_Prop ∧
    MainTheorem2B_Prop ∧ MainTheorem2C_Prop ∧ MainTheorem3_Prop ∧
    MainTheorem4A_Prop ∧ MainTheorem4B_Prop :=
  coloringChannels_all_main_specs

end

end ColoringChannels.SpecChecks

#eval "SPECIFICATION_CHECKS_PASS"
