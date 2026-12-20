module

public import ColoringChannels.Statement
public import Mathlib.Tactic
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Coloring Channels — Module 1: Foundational Infrastructure (`ColoringChannels/Foundation.lean`)

Establishes the shared combinatorial, algebraic, and analytic foundation used across
Modules 2–8:
1. `Lemma V.3` (`lemma_V_3_indepPoly_eq_sigPoly`) and `Corollary V.5` (`sigPoly_eq_prod_mul_disjointPartition`).
2. General-`t` 6-line induction proof of `Lemma VII.5` (`lemma_VII_5_disjointPartition`).
3. Single-coloring deletion (`sigPolyOn_erase`) and Shearer ratio/weight monotonicity
   (`sigPolyOn_shearer_mono`), proving existence and uniqueness of the smallest positive
   root in `(0, 1/c]` for every valid profile.
4. Sunflower root characterization, `Theorem VI.9`, and `Lemma VII.4(1),(2)`.
5. Weighted AM-GM (`prod_le_avg_pow`), `Lemma D.1`, `Lemma D.2`, and `foundationSpec`.
-/

namespace ColoringChannels

@[expose] public section

open Finset
open scoped Classical

/-! ### 1. ColoringProfile ↔ WeightProfile Bridge and `Lemma V.3` -/

/-- Extract the integer signature weight profile from a `ColoringProfile`. -/
noncomputable def ColoringProfile.toWeightProfile {t c q : ℕ}
    (P : ColoringProfile t c q) : WeightProfile t c :=
  ⟨sigWeightNat P⟩

/-- Embed an integer `WeightProfile` into `RealWeightProfile`. -/
def WeightProfile.toReal {t c : ℕ} (W : WeightProfile t c) : RealWeightProfile t (c : ℝ) :=
  ⟨fun J => (W.w J : ℝ)⟩

theorem ColoringProfile.toWeightProfile_valid {t c q : ℕ}
    (P : ColoringProfile t c q) (hP : P.Valid) : P.toWeightProfile.Valid := by
  rcases hP with ⟨hcard, _, hcov⟩
  constructor
  · simp only [ColoringProfile.toWeightProfile, sigWeightNat, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff, Finset.mem_univ, forall_true_left]
    intro a hsig
    rcases hcov a with ⟨j, hj⟩
    have hmem : j ∈ symbolSig P a := by simp [symbolSig, hj]
    rw [hsig] at hmem
    exact Finset.notMem_empty j hmem
  · intro j
    simp only [ColoringProfile.toWeightProfile, sigWeightNat]
    have hfilt : ∑ J : Finset (Fin t),
        (if j ∈ J then (Finset.univ.filter (fun a : Fin q => symbolSig P a = J)).card else 0) =
        ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin t) => j ∈ J),
          (Finset.univ.filter (fun a : Fin q => symbolSig P a = J)).card := by
      rw [Finset.sum_filter]
    rw [hfilt]
    have hfib : (P.subsets j).card =
        ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin t) => j ∈ J),
          ((P.subsets j).filter (fun a : Fin q => symbolSig P a = J)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro a ha
      simp [symbolSig, Finset.mem_coe.mp ha]
    calc
      ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin t) => j ∈ J),
          (Finset.univ.filter (fun a : Fin q => symbolSig P a = J)).card
        = ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin t) => j ∈ J),
            ((P.subsets j).filter (fun a : Fin q => symbolSig P a = J)).card := by
          refine Finset.sum_congr rfl ?_
          intro J hJ
          have hjJ : j ∈ J := (Finset.mem_filter.mp hJ).2
          congr 1
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h
            have hmem : j ∈ symbolSig P a := by rw [h]; exact hjJ
            exact ⟨(Finset.mem_filter.mp hmem).2, h⟩
          · exact And.right
      _ = (P.subsets j).card := hfib.symm
      _ = c := hcard j

theorem WeightProfile.toReal_valid {t c : ℕ} (W : WeightProfile t c) (hW : W.Valid) :
    W.toReal.Valid := by
  rcases hW with ⟨hempty, hdeg⟩
  refine ⟨by simp [WeightProfile.toReal, hempty], fun _ => Nat.cast_nonneg _, ?_⟩
  intro j
  have h := congrArg (fun n : ℕ => (n : ℝ)) (hdeg j)
  simpa [WeightProfile.toReal, apply_ite] using h

theorem lemma_V_3_indepPoly_eq_sigPoly {t c q : ℕ}
    (P : ColoringProfile t c q) (hP : P.Valid) (z : ℝ) :
    indepPoly P z = sigPoly (sigWeightReal P) z := by
  unfold indepPoly sigPoly sigPolyOn
  have hmap : ∀ S ∈ (Finset.univ : Finset (Finset (Fin q))).filter (isIndepInCov P),
      S.image (symbolSig P) ∈ disjointFamiliesOn (Finset.univ : Finset (Fin t)) := by
    intro S hS
    have hind : isIndepInCov P S := (Finset.mem_filter.mp hS).2
    simp only [disjointFamiliesOn, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro J hJ
      rcases Finset.mem_image.mp hJ with ⟨a, _, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.subset_univ _, ?_⟩
      rcases hP.2.2 a with ⟨j, hj⟩
      exact ⟨j, by simp [symbolSig, hj]⟩
    · intro J₁ hJ₁ J₂ hJ₂ hne
      rcases Finset.mem_image.mp hJ₁ with ⟨a, haS, rfl⟩
      rcases Finset.mem_image.mp hJ₂ with ⟨b, hbS, rfl⟩
      have hab : a ≠ b := fun h => hne (by rw [h])
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact hind a haS b hbS hab j
        ⟨(Finset.mem_filter.mp hj1).2, (Finset.mem_filter.mp hj2).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl ?_
  intro ℱ hℱ
  have hℱ_sub : ℱ ⊆ (Finset.univ : Finset (Fin t)).powerset.filter Finset.Nonempty :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hℱ).1
  have hℱ_disj : IsPairwiseDisjoint ℱ := (Finset.mem_filter.mp hℱ).2
  have hcard_eq : ∀ S ∈ ((Finset.univ : Finset (Finset (Fin q))).filter (isIndepInCov P)).filter
      (fun S => S.image (symbolSig P) = ℱ), S.card = ℱ.card := by
    intro S hS
    have hind : isIndepInCov P S := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
    have himg : S.image (symbolSig P) = ℱ := (Finset.mem_filter.mp hS).2
    rw [← himg]
    symm
    apply Finset.card_image_of_injOn
    intro a ha b hb hsig
    by_contra hab
    rcases hP.2.2 a with ⟨j, hj⟩
    have hja : j ∈ symbolSig P a := by simp [symbolSig, hj]
    rw [hsig] at hja
    exact hind a ha b hb hab j ⟨hj, (Finset.mem_filter.mp hja).2⟩
  have hsum_const : ∑ S ∈ ((Finset.univ : Finset (Finset (Fin q))).filter (isIndepInCov P)).filter
      (fun S => S.image (symbolSig P) = ℱ), (-z) ^ S.card =
      ((((Finset.univ : Finset (Finset (Fin q))).filter (isIndepInCov P)).filter
        (fun S => S.image (symbolSig P) = ℱ)).card : ℝ) * (-z) ^ ℱ.card := by
    rw [Finset.sum_congr rfl (fun S hS => by rw [hcard_eq S hS]), Finset.sum_const, nsmul_eq_mul]
  rw [hsum_const]
  have hprod_rhs : ∏ J ∈ ℱ, (-sigWeightReal P J * z) =
      ((∏ J ∈ ℱ, sigWeightNat P J : ℕ) : ℝ) * (-z) ^ ℱ.card := by
    have h1 : ∏ J ∈ ℱ, (-sigWeightReal P J * z) =
        ∏ J ∈ ℱ, (sigWeightReal P J * (-z)) := by
      refine Finset.prod_congr rfl ?_
      intro J _; ring
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const]
    simp [sigWeightReal, Nat.cast_prod]
  rw [hprod_rhs]
  congr 1
  norm_cast
  -- Bijection between independent sets with signature image `ℱ` and `piFinset` of fibers
  let fib : Finset (Fin t) → Finset (Fin q) := fun J =>
    Finset.univ.filter (fun a : Fin q => symbolSig P a = J)
  have hpi_card : (ℱ.pi fib).card = ∏ J ∈ ℱ, sigWeightNat P J := by
    rw [Finset.card_pi]
    rfl
  rw [← hpi_card]
  refine Finset.card_bij
    (fun S _ => fun J (hJ : J ∈ ℱ) =>
      Classical.choose (Finset.mem_image.mp (by
        rename_i hS
        have himg : S.image (symbolSig P) = ℱ := (Finset.mem_filter.mp hS).2
        rw [himg]; exact hJ)))
    ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_pi]
    intro J hJ
    have hspec := Classical.choose_spec (Finset.mem_image.mp (by
      have himg : S.image (symbolSig P) = ℱ := (Finset.mem_filter.mp hS).2
      rw [himg]; exact hJ))
    simp [fib, hspec.2]
  · intro S₁ hS₁ S₂ hS₂ heq
    have h1 := Finset.mem_filter.mp hS₁
    have h2 := Finset.mem_filter.mp hS₂
    have hsub : ∀ {A B : Finset (Fin q)} (hA : isIndepInCov P A) (hAimg : A.image (symbolSig P) = ℱ)
        (hBimg : B.image (symbolSig P) = ℱ)
        (hch : ∀ J (hJ : J ∈ ℱ),
          Classical.choose (Finset.mem_image.mp (by rw [hAimg]; exact hJ)) =
          Classical.choose (Finset.mem_image.mp (by rw [hBimg]; exact hJ))),
        ∀ a ∈ A, a ∈ B := by
      intro A B hA hAimg hBimg hch a ha
      have hJ : symbolSig P a ∈ ℱ := by rw [← hAimg]; exact Finset.mem_image_of_mem _ ha
      have hspecA := Classical.choose_spec (Finset.mem_image.mp (by rw [hAimg]; exact hJ))
      have hspecB := Classical.choose_spec (Finset.mem_image.mp (by rw [hBimg]; exact hJ))
      have haA : Classical.choose (Finset.mem_image.mp (by rw [hAimg]; exact hJ)) = a := by
        by_contra hne
        rcases hP.2.2 a with ⟨j, hj⟩
        have hjA : j ∈ symbolSig P (Classical.choose (Finset.mem_image.mp (by rw [hAimg]; exact hJ))) := by
          rw [hspecA.2]; simp [symbolSig, hj]
        exact hA _ hspecA.1 a ha hne j ⟨(Finset.mem_filter.mp hjA).2, hj⟩
      rw [← haA, hch (symbolSig P a) hJ]
      exact hspecB.1
    have hch12 : ∀ J (hJ : J ∈ ℱ),
        Classical.choose (Finset.mem_image.mp (by rw [h1.2]; exact hJ)) =
        Classical.choose (Finset.mem_image.mp (by rw [h2.2]; exact hJ)) := fun J hJ => by
      simpa using congrFun (congrFun heq J) hJ
    ext a
    exact ⟨hsub (Finset.mem_filter.mp h1.1).2 h1.2 h2.2 hch12 a,
      hsub (Finset.mem_filter.mp h2.1).2 h2.2 h1.2 (fun J hJ => (hch12 J hJ).symm) a⟩
  · intro f hf
    have hf' : ∀ J (hJ : J ∈ ℱ), symbolSig P (f J hJ) = J := fun J hJ => by
      have := Finset.mem_pi.mp hf J hJ
      exact (Finset.mem_filter.mp this).2
    let S : Finset (Fin q) := ℱ.attach.image (fun x => f x.1 x.2)
    have hS_ind : isIndepInCov P S := by
      intro a ha b hb hab j ⟨hja, hjb⟩
      rcases Finset.mem_image.mp ha with ⟨⟨J₁, hJ₁⟩, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨⟨J₂, hJ₂⟩, _, rfl⟩
      have hJne : J₁ ≠ J₂ := fun h => hab (by subst h; rfl)
      have hj1 : j ∈ J₁ := by rw [← hf' J₁ hJ₁]; simp [symbolSig, hja]
      have hj2 : j ∈ J₂ := by rw [← hf' J₂ hJ₂]; simp [symbolSig, hjb]
      exact Finset.disjoint_left.mp (hℱ_disj J₁ hJ₁ J₂ hJ₂ hJne) hj1 hj2
    have hS_img : S.image (symbolSig P) = ℱ := by
      ext J
      simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨J', hJ', rfl⟩, rfl⟩
        rw [hf' J' hJ']; exact hJ'
      · intro hJ
        exact ⟨f J hJ, ⟨J, hJ, rfl⟩, hf' J hJ⟩
    have hS_mem : S ∈ ((Finset.univ : Finset (Finset (Fin q))).filter (isIndepInCov P)).filter
        (fun S => S.image (symbolSig P) = ℱ) := by
      simp [hS_ind, hS_img]
    refine ⟨S, hS_mem, ?_⟩
    funext J hJ
    have hspec := Classical.choose_spec (Finset.mem_image.mp (by rw [hS_img]; exact hJ))
    rcases Finset.mem_image.mp hspec.1 with ⟨⟨J', hJ'⟩, _, heq⟩
    have hJJ' : J' = J := by
      have := hf' J' hJ'
      rw [heq, hspec.2] at this
      exact this.symm
    subst hJJ'
    exact heq.symm

/-! ### 2. General-`t` `Lemma VII.5` and `Corollary V.5` -/

theorem disjointPartition_empty {t : ℕ} (y : Finset (Fin t) → ℝ) :
    disjointPartition (∅ : Finset (Finset (Fin t))) y = 1 := by
  unfold disjointPartition
  have h : ((∅ : Finset (Finset (Fin t))).powerset.filter IsPairwiseDisjoint) = {∅} := by
    ext ℱ
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton,
      and_iff_left_iff_imp]
    rintro rfl
    intro J₁ h1; exact absurd h1 (Finset.notMem_empty _)
  rw [h]
  simp

theorem disjointPartition_insert {t : ℕ} {K : Finset (Fin t)} {𝒯 : Finset (Finset (Fin t))}
    (hK : K ∉ 𝒯) (y : Finset (Fin t) → ℝ) :
    disjointPartition (insert K 𝒯) y =
      disjointPartition 𝒯 y - y K * disjointPartition (𝒯.filter (Disjoint K)) y := by
  unfold disjointPartition
  let A := ((insert K 𝒯).powerset.filter IsPairwiseDisjoint).filter (fun ℱ => K ∉ ℱ)
  let B := ((insert K 𝒯).powerset.filter IsPairwiseDisjoint).filter (fun ℱ => K ∈ ℱ)
  have hsplit : ∑ ℱ ∈ (insert K 𝒯).powerset.filter IsPairwiseDisjoint, ∏ J ∈ ℱ, (-y J) =
      (∑ ℱ ∈ A, ∏ J ∈ ℱ, (-y J)) + (∑ ℱ ∈ B, ∏ J ∈ ℱ, (-y J)) := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun ℱ => K ∉ ℱ)]
    simp [A, B]
  rw [hsplit]
  have hA : A = 𝒯.powerset.filter IsPairwiseDisjoint := by
    ext ℱ
    simp only [A, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hsub, hdisj⟩, hnot⟩
      refine ⟨fun J hJ => ?_, hdisj⟩
      rcases Finset.mem_insert.mp (hsub hJ) with rfl | hmem
      · exact absurd hJ hnot
      · exact hmem
    · rintro ⟨hsub, hdisj⟩
      exact ⟨⟨hsub.trans (Finset.subset_insert K 𝒯), hdisj⟩, fun hmem => hK (hsub hmem)⟩
  have hB : ∑ ℱ ∈ B, ∏ J ∈ ℱ, (-y J) =
      -(y K * ∑ ℱ ∈ (𝒯.filter (Disjoint K)).powerset.filter IsPairwiseDisjoint,
        ∏ J ∈ ℱ, (-y J)) := by
    rw [← neg_mul, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun ℱ _ => insert K ℱ) ?_ ?_ ?_ ?_
    · intro ℱ hℱ
      have h1 := Finset.mem_filter.mp hℱ
      have hsub := Finset.mem_powerset.mp h1.1
      have hdisj := h1.2
      simp only [B, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self K ℱ⟩
      · intro J hJ
        rcases Finset.mem_insert.mp hJ with hJK | hJ'
        · rw [hJK]; exact Finset.mem_insert_self K 𝒯
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp (hsub hJ')).1
      · intro J₁ hJ₁ J₂ hJ₂ hne
        rcases Finset.mem_insert.mp hJ₁ with h1K | h1' <;>
        rcases Finset.mem_insert.mp hJ₂ with h2K | h2'
        · exact absurd (h1K.trans h2K.symm) hne
        · rw [h1K]; exact (Finset.mem_filter.mp (hsub h2')).2
        · rw [h2K]; exact (Finset.mem_filter.mp (hsub h1')).2.symm
        · exact hdisj J₁ h1' J₂ h2' hne
    · intro ℱ₁ hℱ₁ ℱ₂ hℱ₂ heq
      have hK1 : K ∉ ℱ₁ := fun h => hK (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hℱ₁).1 h)).1
      have hK2 : K ∉ ℱ₂ := fun h => hK (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hℱ₂).1 h)).1
      have := congrArg (fun S => S.erase K) heq
      simpa [Finset.erase_insert hK1, Finset.erase_insert hK2] using this
    · intro ℱ hℱ
      have h1 := Finset.mem_filter.mp hℱ
      have h2 := Finset.mem_filter.mp h1.1
      have hsub := Finset.mem_powerset.mp h2.1
      have hdisj := h2.2
      have hKℱ : K ∈ ℱ := h1.2
      refine ⟨ℱ.erase K, ?_, Finset.insert_erase hKℱ⟩
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_⟩
      · intro J hJ
        rcases Finset.mem_erase.mp hJ with ⟨hne, hJℱ⟩
        have hJ𝒯 : J ∈ 𝒯 := by
          rcases Finset.mem_insert.mp (hsub hJℱ) with rfl | hmem
          · exact absurd rfl hne
          · exact hmem
        exact Finset.mem_filter.mpr ⟨hJ𝒯, hdisj K hKℱ J hJℱ hne.symm⟩
      · intro J₁ hJ₁ J₂ hJ₂ hne
        exact hdisj J₁ (Finset.mem_of_mem_erase hJ₁) J₂ (Finset.mem_of_mem_erase hJ₂) hne
    · intro ℱ hℱ
      have hKℱ : K ∉ ℱ := fun h => hK (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hℱ).1 h)).1
      rw [Finset.prod_insert hKℱ]
  rw [hA, hB]
  ring

theorem lemma_VII_5_disjointPartition {t : ℕ}
    (𝒯 : Finset (Finset (Fin t))) (y : Finset (Fin t) → ℝ)
    (hy_nn : ∀ J ∈ 𝒯, 0 ≤ y J) (hy_sum : ∑ J ∈ 𝒯, y J ≤ 1) :
    1 - ∑ J ∈ 𝒯, y J ≤ disjointPartition 𝒯 y ∧ disjointPartition 𝒯 y ≤ 1 := by
  induction hn : 𝒯.card using Nat.strong_induction_on generalizing 𝒯 with
  | ind n ih =>
    rcases Finset.eq_empty_or_nonempty 𝒯 with rfl | ⟨K, hK⟩
    · simp [disjointPartition_empty]
    · let 𝒯' := 𝒯.erase K
      have hK' : K ∉ 𝒯' := Finset.notMem_erase K 𝒯
      have hins : insert K 𝒯' = 𝒯 := Finset.insert_erase hK
      have hcard' : 𝒯'.card < n := by
        rw [← hn]; exact Finset.card_erase_lt_of_mem hK
      have hsub' : 𝒯' ⊆ 𝒯 := Finset.erase_subset K 𝒯
      have hsub'' : 𝒯'.filter (Disjoint K) ⊆ 𝒯' := Finset.filter_subset _ _
      have hcard'' : (𝒯'.filter (Disjoint K)).card < n :=
        lt_of_le_of_lt (Finset.card_le_card hsub'') hcard'
      have hsum' : ∑ J ∈ 𝒯', y J ≤ 1 :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub' (fun J hJ _ => hy_nn J hJ)) hy_sum
      have hsum'' : ∑ J ∈ 𝒯'.filter (Disjoint K), y J ≤ 1 :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg (hsub''.trans hsub')
          (fun J hJ _ => hy_nn J hJ)) hy_sum
      have hIH' := ih 𝒯'.card hcard' 𝒯' (fun J hJ => hy_nn J (hsub' hJ)) hsum' rfl
      have hIH'' := ih (𝒯'.filter (Disjoint K)).card hcard'' (𝒯'.filter (Disjoint K))
        (fun J hJ => hy_nn J (hsub' (hsub'' hJ))) hsum'' rfl
      have hyK : 0 ≤ y K := hy_nn K hK
      have hZ''_nn : 0 ≤ disjointPartition (𝒯'.filter (Disjoint K)) y := by linarith [hIH''.1]
      rw [← hins, disjointPartition_insert hK', Finset.sum_insert hK']
      constructor
      · nlinarith [hIH'.1, hIH''.2]
      · nlinarith [hIH'.2, hZ''_nn]

theorem sigPoly_eq_prod_mul_disjointPartition {t : ℕ}
    (w : Finset (Fin t) → ℝ) (z : ℝ)
    (hq : ∀ j : Fin t, 1 - w {j} * z ≠ 0) :
    let 𝒯 := (Finset.univ : Finset (Finset (Fin t))).filter (fun J => 2 ≤ J.card)
    let y : Finset (Fin t) → ℝ := fun J => w J * z / ∏ j ∈ J, (1 - w {j} * z)
    sigPoly w z = (∏ j : Fin t, (1 - w {j} * z)) * disjointPartition 𝒯 y := by
  intro 𝒯 y
  unfold sigPoly sigPolyOn disjointPartition
  rw [Finset.mul_sum]
  have hmaps : ∀ ℱ ∈ disjointFamiliesOn (Finset.univ : Finset (Fin t)),
      ℱ.filter (fun J => 2 ≤ J.card) ∈ 𝒯.powerset.filter IsPairwiseDisjoint := by
    intro ℱ hℱ
    have hdisj : IsPairwiseDisjoint ℱ := (Finset.mem_filter.mp hℱ).2
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun J hJ => ?_, fun J₁ h1 J₂ h2 hne =>
      hdisj J₁ (Finset.mem_filter.mp h1).1 J₂ (Finset.mem_filter.mp h2).1 hne⟩
    simp [𝒯, (Finset.mem_filter.mp hJ).2]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl ?_
  intro 𝒢 h𝒢
  have h𝒢_sub : 𝒢 ⊆ 𝒯 := Finset.mem_powerset.mp (Finset.mem_filter.mp h𝒢).1
  have h𝒢_disj : IsPairwiseDisjoint 𝒢 := (Finset.mem_filter.mp h𝒢).2
  let U : Finset (Fin t) := Finset.univ \ 𝒢.biUnion id
  have hprod_compl : (∏ j : Fin t, (1 - w {j} * z)) * ∏ J ∈ 𝒢, (-y J) =
      (∏ j ∈ U, (1 - w {j} * z)) * ∏ J ∈ 𝒢, (-w J * z) := by
    have hpart : ∏ j : Fin t, (1 - w {j} * z) =
        (∏ j ∈ U, (1 - w {j} * z)) * ∏ j ∈ 𝒢.biUnion id, (1 - w {j} * z) := by
      rw [← Finset.prod_union disjoint_sdiff_self_left,
        Finset.sdiff_union_of_subset (Finset.subset_univ _)]
    have hbiu : ∏ j ∈ 𝒢.biUnion id, (1 - w {j} * z) =
        ∏ J ∈ 𝒢, ∏ j ∈ J, (1 - w {j} * z) :=
      Finset.prod_biUnion (t := id) (fun J₁ h1 J₂ h2 hne => h𝒢_disj J₁ h1 J₂ h2 hne)
    have hcancel : (∏ J ∈ 𝒢, ∏ j ∈ J, (1 - w {j} * z)) * ∏ J ∈ 𝒢, (-y J) =
        ∏ J ∈ 𝒢, (-w J * z) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl ?_
      intro J _
      have hne : ∏ j ∈ J, (1 - w {j} * z) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hq j)
      simp only [y]
      rw [mul_neg, mul_div_cancel₀ _ hne]
      ring
    rw [hpart, mul_assoc, hbiu, hcancel]
  rw [hprod_compl]
  have hexpand : ∏ j ∈ U, (1 - w {j} * z) = ∑ S ∈ U.powerset, ∏ j ∈ S, (-w {j} * z) := by
    have h1 : ∏ j ∈ U, (1 - w {j} * z) = ∏ j ∈ U, ((-w {j} * z) + 1) := by
      refine Finset.prod_congr rfl ?_; intro j _; ring
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl ?_
    intro S _; simp
  rw [hexpand, Finset.sum_mul]
  symm
  refine Finset.sum_bij (fun S _ => 𝒢 ∪ S.image (fun j => ({j} : Finset (Fin t)))) ?_ ?_ ?_ ?_
  · intro S hS
    have hSU : S ⊆ U := Finset.mem_powerset.mp hS
    simp only [Finset.mem_filter, disjointFamiliesOn, Finset.mem_powerset]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro J hJ
      rcases Finset.mem_union.mp hJ with hJ𝒢 | hJS
      · have h2 : 2 ≤ J.card := (Finset.mem_filter.mp (h𝒢_sub hJ𝒢)).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          Finset.card_pos.mp (by omega)⟩
      · rcases Finset.mem_image.mp hJS with ⟨j, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          Finset.singleton_nonempty j⟩
    · intro J₁ h1 J₂ h2 hne
      rcases Finset.mem_union.mp h1 with h1𝒢 | h1S <;>
      rcases Finset.mem_union.mp h2 with h2𝒢 | h2S
      · exact h𝒢_disj J₁ h1𝒢 J₂ h2𝒢 hne
      · rcases Finset.mem_image.mp h2S with ⟨j, hjS, rfl⟩
        have hjU := Finset.mem_sdiff.mp (hSU hjS)
        exact Finset.disjoint_singleton_right.mpr (fun hj1 => hjU.2 (Finset.mem_biUnion.mpr ⟨J₁, h1𝒢, hj1⟩))
      · rcases Finset.mem_image.mp h1S with ⟨j, hjS, rfl⟩
        have hjU := Finset.mem_sdiff.mp (hSU hjS)
        exact Finset.disjoint_singleton_left.mpr (fun hj2 => hjU.2 (Finset.mem_biUnion.mpr ⟨J₂, h2𝒢, hj2⟩))
      · rcases Finset.mem_image.mp h1S with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp h2S with ⟨j₂, _, rfl⟩
        exact Finset.disjoint_singleton.mpr (fun h => hne (by rw [h]))
    · ext J
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨h𝒢' | ⟨j, _, rfl⟩, h2⟩
        · exact h𝒢'
        · simp at h2
      · intro hJ
        exact ⟨Or.inl hJ, (Finset.mem_filter.mp (h𝒢_sub hJ)).2⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    have hdisjS : ∀ S ⊆ U, Disjoint 𝒢 (S.image (fun j => ({j} : Finset (Fin t)))) := by
      intro S _
      rw [Finset.disjoint_left]
      intro J hJ𝒢 hJS
      rcases Finset.mem_image.mp hJS with ⟨j, _, rfl⟩
      have h2 := (Finset.mem_filter.mp (h𝒢_sub hJ𝒢)).2
      simp at h2
    ext j
    have hmem : ({j} : Finset (Fin t)) ∈ 𝒢 ∪ S₁.image (fun i => {i}) ↔
        ({j} : Finset (Fin t)) ∈ 𝒢 ∪ S₂.image (fun i => {i}) := by rw [heq]
    have hnot𝒢 : ({j} : Finset (Fin t)) ∉ 𝒢 := fun h => by
      have h2 := (Finset.mem_filter.mp (h𝒢_sub h)).2; simp at h2
    simpa [hnot𝒢] using hmem
  · intro ℱ hℱ
    have h1 := Finset.mem_filter.mp hℱ
    have hℱ_mem := h1.1
    have hℱ_eq : ℱ.filter (fun J => 2 ≤ J.card) = 𝒢 := h1.2
    have hℱ_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hℱ_mem).1
    have hℱ_disj := (Finset.mem_filter.mp hℱ_mem).2
    let S : Finset (Fin t) := Finset.univ.filter (fun j : Fin t => ({j} : Finset (Fin t)) ∈ ℱ)
    refine ⟨S, Finset.mem_powerset.mpr ?_, ?_⟩
    · intro j hjS
      have hsing : ({j} : Finset (Fin t)) ∈ ℱ := (Finset.mem_filter.mp hjS).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, ?_⟩
      intro hbiu
      rcases Finset.mem_biUnion.mp hbiu with ⟨J, hJ𝒢, hjJ⟩
      have hJℱ : J ∈ ℱ := by
        rw [← hℱ_eq] at hJ𝒢; exact (Finset.mem_filter.mp hJ𝒢).1
      have hne : ({j} : Finset (Fin t)) ≠ J := by
        intro heq
        have h2 := (Finset.mem_filter.mp (h𝒢_sub hJ𝒢)).2
        rw [← heq] at h2; simp at h2
      exact Finset.disjoint_left.mp (hℱ_disj _ hsing J hJℱ hne) (Finset.mem_singleton_self j) hjJ
    · ext J
      simp only [Finset.mem_union, Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (hJ𝒢 | ⟨j, hjℱ, rfl⟩)
        · rw [← hℱ_eq] at hJ𝒢; exact (Finset.mem_filter.mp hJ𝒢).1
        · exact hjℱ
      · intro hJℱ
        have hne : J.Nonempty := (Finset.mem_filter.mp (hℱ_sub hJℱ)).2
        by_cases h2 : 2 ≤ J.card
        · left; rw [← hℱ_eq]; exact Finset.mem_filter.mpr ⟨hJℱ, h2⟩
        · right
          have hcard1 : J.card = 1 := by
            have hpos := Finset.card_pos.mpr hne; omega
          rcases Finset.card_eq_one.mp hcard1 with ⟨j, rfl⟩
          exact ⟨j, hJℱ, rfl⟩
  · intro S _
    have hdisj : Disjoint 𝒢 (S.image (fun j => ({j} : Finset (Fin t)))) := by
      rw [Finset.disjoint_left]
      intro J hJ𝒢 hJS
      rcases Finset.mem_image.mp hJS with ⟨j, _, rfl⟩
      have h2 := (Finset.mem_filter.mp (h𝒢_sub hJ𝒢)).2; simp at h2
    rw [Finset.prod_union hdisj, Finset.prod_image (fun a _ b _ h => Finset.singleton_injective h),
      mul_comm]

/-! ### 3. Deletion Identity and Shearer Ratio/Weight Monotonicity -/

theorem sigPolyOn_empty {t : ℕ} (w : Finset (Fin t) → ℝ) (z : ℝ) :
    sigPolyOn w ∅ z = 1 := by
  unfold sigPolyOn disjointFamiliesOn
  have h1 : ((∅ : Finset (Fin t)).powerset.filter Finset.Nonempty) = ∅ := by
    ext J; simp
  rw [h1]
  have h2 : ((∅ : Finset (Finset (Fin t))).powerset.filter IsPairwiseDisjoint) = {∅} := by
    ext ℱ
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton,
      and_iff_left_iff_imp]
    rintro rfl
    intro J₁ h1; exact absurd h1 (Finset.notMem_empty _)
  rw [h2]
  simp

theorem sigPolyOn_zero {t : ℕ} (w : Finset (Fin t) → ℝ) (U : Finset (Fin t)) :
    sigPolyOn w U 0 = 1 := by
  unfold sigPolyOn
  rw [Finset.sum_eq_single (∅ : Finset (Finset (Fin t)))]
  · simp
  · intro ℱ _ hne
    rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨J, hJ⟩
    exact Finset.prod_eq_zero hJ (by simp)
  · intro hnot
    exfalso
    exact hnot (by simp [disjointFamiliesOn, IsPairwiseDisjoint])

theorem sigPolyOn_continuous {t : ℕ} (w : Finset (Fin t) → ℝ) (U : Finset (Fin t)) :
    Continuous (sigPolyOn w U) := by
  unfold sigPolyOn
  have hprod : ∀ (ℱ : Finset (Finset (Fin t))),
      Continuous (fun z : ℝ => ∏ J ∈ ℱ, (-w J * z)) := by
    intro ℱ
    induction ℱ using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact continuous_const
    | @insert J ℱ hnot ih =>
      simp only [Finset.prod_insert hnot]
      exact (continuous_const.mul continuous_id).mul ih
  have hsum : ∀ (S : Finset (Finset (Finset (Fin t)))),
      Continuous (fun z : ℝ => ∑ ℱ ∈ S, ∏ J ∈ ℱ, (-w J * z)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuous_const
    | @insert ℱ S hnot ih =>
      simp only [Finset.sum_insert hnot]
      exact (hprod ℱ).add ih
  exact hsum _

theorem sigPolyOn_erase {t : ℕ} (w : Finset (Fin t) → ℝ) {U : Finset (Fin t)}
    (j : Fin t) (z : ℝ) :
    sigPolyOn w U z =
      sigPolyOn w (U.erase j) z -
        ∑ J ∈ U.powerset.filter (fun J => j ∈ J), (w J * z) * sigPolyOn w (U \ J) z := by
  unfold sigPolyOn
  let A := (disjointFamiliesOn U).filter (fun ℱ => ∀ J ∈ ℱ, j ∉ J)
  let B := (disjointFamiliesOn U).filter (fun ℱ => ∃ J ∈ ℱ, j ∈ J)
  have hsplit : ∑ ℱ ∈ disjointFamiliesOn U, ∏ K ∈ ℱ, (-w K * z) =
      (∑ ℱ ∈ A, ∏ K ∈ ℱ, (-w K * z)) + (∑ ℱ ∈ B, ∏ K ∈ ℱ, (-w K * z)) := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun ℱ => ∀ J ∈ ℱ, j ∉ J)]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ℱ
    simp [B]
  rw [hsplit]
  have hA : A = disjointFamiliesOn (U.erase j) := by
    ext ℱ
    simp only [A, disjointFamiliesOn, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hsub, hdisj⟩, hnotj⟩
      refine ⟨fun K hK => ?_, hdisj⟩
      have h1 := Finset.mem_filter.mp (hsub hK)
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, h1.2⟩
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun h => hnotj K hK (h ▸ hx), Finset.mem_powerset.mp h1.1 hx⟩
    · rintro ⟨hsub, hdisj⟩
      refine ⟨⟨fun K hK => ?_, hdisj⟩, fun K hK hmem => ?_⟩
      · have h1 := Finset.mem_filter.mp (hsub hK)
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp h1.1).trans (Finset.erase_subset j U)),
           h1.2⟩
      · have h1 := Finset.mem_powerset.mp (Finset.mem_filter.mp (hsub hK)).1 hmem
        exact (Finset.mem_erase.mp h1).1 rfl
  have hB : ∑ ℱ ∈ B, ∏ K ∈ ℱ, (-w K * z) =
      -(∑ J ∈ U.powerset.filter (fun J => j ∈ J),
        (w J * z) * ∑ ℱ ∈ disjointFamiliesOn (U \ J), ∏ K ∈ ℱ, (-w K * z)) := by
    rw [← Finset.sum_neg_distrib]
    have hrew : ∀ J ∈ U.powerset.filter (fun J => j ∈ J),
        -((w J * z) * ∑ ℱ ∈ disjointFamiliesOn (U \ J), ∏ K ∈ ℱ, (-w K * z)) =
        ∑ ℱ ∈ disjointFamiliesOn (U \ J), (-w J * z) * ∏ K ∈ ℱ, (-w K * z) := by
      intro J _
      rw [← neg_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro ℱ _; ring
    rw [Finset.sum_congr rfl hrew,
      ← Finset.sum_sigma (s := U.powerset.filter (fun J => j ∈ J))
        (t := fun J => disjointFamiliesOn (U \ J))
        (f := fun p => (-w p.1 * z) * ∏ K ∈ p.2, (-w K * z))]
    symm
    refine Finset.sum_bij (fun p _ => insert p.1 p.2) ?_ ?_ ?_ ?_
    · rintro ⟨J, ℱ⟩ hp
      have hJ := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1
      have hℱ := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2
      have hJU : J ⊆ U := Finset.mem_powerset.mp hJ.1
      have hjJ : j ∈ J := hJ.2
      have hℱsub := Finset.mem_powerset.mp hℱ.1
      have hℱdisj := hℱ.2
      simp only [B, disjointFamiliesOn, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨⟨?_, ?_⟩, ⟨J, Finset.mem_insert_self J ℱ, hjJ⟩⟩
      · intro K hK
        rcases Finset.mem_insert.mp hK with rfl | hKℱ
        · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hJU, ⟨j, hjJ⟩⟩
        · have h1 := Finset.mem_filter.mp (hℱsub hKℱ)
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp h1.1).trans Finset.sdiff_subset), h1.2⟩
      · intro K₁ h1 K₂ h2 hne
        rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
        rcases Finset.mem_insert.mp h2 with rfl | h2'
        · exact absurd rfl hne
        · exact Finset.disjoint_of_subset_right (Finset.mem_powerset.mp (Finset.mem_filter.mp (hℱsub h2')).1)
            disjoint_sdiff_self_right
        · exact (Finset.disjoint_of_subset_right (Finset.mem_powerset.mp (Finset.mem_filter.mp (hℱsub h1')).1)
            disjoint_sdiff_self_right).symm
        · exact hℱdisj K₁ h1' K₂ h2' hne
    · rintro ⟨J₁, ℱ₁⟩ hp1 ⟨J₂, ℱ₂⟩ hp2 heq
      have hJ1 := Finset.mem_filter.mp (Finset.mem_sigma.mp hp1).1
      have hJ2 := Finset.mem_filter.mp (Finset.mem_sigma.mp hp2).1
      have hℱ1sub := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp1).2).1
      have hℱ2sub := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp2).2).1
      have hJ12 : J₁ = J₂ := by
        have hmem : J₁ ∈ insert J₂ ℱ₂ := heq ▸ Finset.mem_insert_self J₁ ℱ₁
        rcases Finset.mem_insert.mp hmem with rfl | hmem2
        · rfl
        · exfalso
          have := Finset.mem_powerset.mp (Finset.mem_filter.mp (hℱ2sub hmem2)).1 hJ1.2
          exact (Finset.mem_sdiff.mp this).2 hJ2.2
      subst hJ12
      have hnot1 : J₁ ∉ ℱ₁ := fun h =>
        (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp (hℱ1sub h)).1 hJ1.2)).2 hJ1.2
      have hnot2 : J₁ ∉ ℱ₂ := fun h =>
        (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp (hℱ2sub h)).1 hJ1.2)).2 hJ1.2
      have hℱ12 : ℱ₁ = ℱ₂ := by
        have := congrArg (fun S => S.erase J₁) heq
        simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using this
      subst hℱ12; rfl
    · intro ℱ hℱ
      have h1 := Finset.mem_filter.mp hℱ
      have h2 := Finset.mem_filter.mp h1.1
      have hℱsub := Finset.mem_powerset.mp h2.1
      have hℱdisj := h2.2
      rcases h1.2 with ⟨J, hJℱ, hjJ⟩
      refine ⟨⟨J, ℱ.erase J⟩, ?_, Finset.insert_erase hJℱ⟩
      refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hℱsub hJℱ)).1, hjJ⟩
      · simp only [disjointFamiliesOn, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨fun K hK => ?_, fun K₁ h1 K₂ h2 hne =>
          hℱdisj K₁ (Finset.mem_of_mem_erase h1) K₂ (Finset.mem_of_mem_erase h2) hne⟩
        rcases Finset.mem_erase.mp hK with ⟨hne, hKℱ⟩
        have hK1 := Finset.mem_filter.mp (hℱsub hKℱ)
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hK1.2⟩
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp hK1.1 hx, fun hxJ =>
          Finset.disjoint_left.mp (hℱdisj K hKℱ J hJℱ hne) hx hxJ⟩
    · rintro ⟨J, ℱ⟩ hp
      have hJ := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1
      have hℱsub := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).1
      have hnot : J ∉ ℱ := fun h =>
        (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp (hℱsub h)).1 hJ.2)).2 hJ.2
      rw [Finset.prod_insert hnot]
  rw [hA, hB]
  ring

theorem sigPolyOn_div_erase {t : ℕ} (w : Finset (Fin t) → ℝ) {U : Finset (Fin t)}
    (j : Fin t) (z : ℝ) (hne : sigPolyOn w (U.erase j) z ≠ 0) :
    sigPolyOn w U z / sigPolyOn w (U.erase j) z =
      1 - ∑ J ∈ U.powerset.filter (fun J => j ∈ J),
        (w J * z) * (sigPolyOn w (U \ J) z / sigPolyOn w (U.erase j) z) := by
  rw [sigPolyOn_erase w j z, sub_div, div_self hne, Finset.sum_div]
  congr 1; refine Finset.sum_congr rfl (fun _ _ => by ring)

/-- Core Shearer ratio and weight monotonicity on `sigPolyOn` (`w₁ ≤ w₂`). -/
theorem sigPolyOn_shearer_mono {t : ℕ} {w₁ w₂ : Finset (Fin t) → ℝ}
    (hw₁ : ∀ J, 0 ≤ w₁ J) (hw₁₂ : ∀ J, w₁ J ≤ w₂ J)
    {z : ℝ} (hz : 0 ≤ z) {U : Finset (Fin t)}
    (hpos : ∀ V ⊆ U, 0 < sigPolyOn w₂ V z) :
    (∀ V ⊆ U, 0 < sigPolyOn w₁ V z ∧ sigPolyOn w₂ V z ≤ sigPolyOn w₁ V z) ∧
    (∀ A B, A ⊆ B → B ⊆ U → ∀ j ∈ A,
      sigPolyOn w₂ B z / sigPolyOn w₂ (B.erase j) z ≤
        sigPolyOn w₁ A z / sigPolyOn w₁ (A.erase j) z) := by
  have hmain : ∀ n : ℕ, ∀ B : Finset (Fin t), B.card = n → B ⊆ U →
      (0 < sigPolyOn w₁ B z ∧ sigPolyOn w₂ B z ≤ sigPolyOn w₁ B z) ∧
      (∀ A ⊆ B, ∀ j ∈ A,
        sigPolyOn w₂ B z / sigPolyOn w₂ (B.erase j) z ≤
          sigPolyOn w₁ A z / sigPolyOn w₁ (A.erase j) z) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro B hBn hBU
      have hsub_ih : ∀ V : Finset (Fin t), V ⊂ B →
          (0 < sigPolyOn w₁ V z ∧ sigPolyOn w₂ V z ≤ sigPolyOn w₁ V z) ∧
          (∀ A ⊆ V, ∀ j ∈ A,
            sigPolyOn w₂ V z / sigPolyOn w₂ (V.erase j) z ≤
              sigPolyOn w₁ A z / sigPolyOn w₁ (A.erase j) z) := by
        intro V hVB
        exact ih V.card (hBn ▸ Finset.card_lt_card hVB) V rfl (hVB.1.trans hBU)
      have hratio : ∀ A ⊆ B, ∀ j ∈ A,
          sigPolyOn w₂ B z / sigPolyOn w₂ (B.erase j) z ≤
            sigPolyOn w₁ A z / sigPolyOn w₁ (A.erase j) z := by
        intro A hAB j hjA
        have hjB : j ∈ B := hAB hjA
        have hBe_ss : B.erase j ⊂ B := Finset.erase_ssubset hjB
        have hAe_sub : A.erase j ⊆ B.erase j := Finset.erase_subset_erase j hAB
        have hBe_pos2 : 0 < sigPolyOn w₂ (B.erase j) z := hpos _ (hBe_ss.1.trans hBU)
        have hAe_pos1 : 0 < sigPolyOn w₁ (A.erase j) z := by
          by_cases hEq : A.erase j = B.erase j
          · rw [hEq]; exact (hsub_ih _ hBe_ss).1.1
          · exact (hsub_ih _ (lt_of_le_of_lt hAe_sub hBe_ss)).1.1
        -- Telescope over `K ⊆ A.erase j`
        have htele : ∀ K : Finset (Fin t), K ⊆ A.erase j →
            sigPolyOn w₁ (A.erase j \ K) z / sigPolyOn w₁ (A.erase j) z ≤
              sigPolyOn w₂ (B.erase j \ K) z / sigPolyOn w₂ (B.erase j) z := by
          intro K
          induction K using Finset.induction_on with
          | empty =>
            intro _
            simp [ne_of_gt hAe_pos1, ne_of_gt hBe_pos2]
          | @insert k K' hkK' ihK =>
            intro hKsub
            have hK'sub : K' ⊆ A.erase j := (Finset.subset_insert k K').trans hKsub
            have hkAe : k ∈ A.erase j := hKsub (Finset.mem_insert_self k K')
            have hstep := ihK hK'sub
            let A' := A.erase j \ K'
            let B' := B.erase j \ K'
            have hA'B' : A' ⊆ B' := Finset.sdiff_subset_sdiff hAe_sub (Finset.Subset.refl _)
            have hB'ss : B' ⊂ B := lt_of_le_of_lt Finset.sdiff_subset hBe_ss
            have hkA' : k ∈ A' := Finset.mem_sdiff.mpr ⟨hkAe, hkK'⟩
            have hA'ss : A' ⊂ B := lt_of_le_of_lt hA'B' hB'ss
            have hA'e_ss : A'.erase k ⊂ B := lt_trans (Finset.erase_ssubset hkA') hA'ss
            have hB'e_ss : B'.erase k ⊂ B :=
              lt_trans (Finset.erase_ssubset (hA'B' hkA')) hB'ss
            have hA'pos : 0 < sigPolyOn w₁ A' z := (hsub_ih _ hA'ss).1.1
            have hA'epos : 0 < sigPolyOn w₁ (A'.erase k) z := (hsub_ih _ hA'e_ss).1.1
            have hB'pos : 0 < sigPolyOn w₂ B' z := hpos _ (hB'ss.1.trans hBU)
            have hB'epos : 0 < sigPolyOn w₂ (B'.erase k) z := hpos _ (hB'e_ss.1.trans hBU)
            have hrk : sigPolyOn w₂ B' z / sigPolyOn w₂ (B'.erase k) z ≤
                sigPolyOn w₁ A' z / sigPolyOn w₁ (A'.erase k) z :=
              (hsub_ih _ hB'ss).2 A' hA'B' k hkA'
            have hinv : sigPolyOn w₁ (A'.erase k) z / sigPolyOn w₁ A' z ≤
                sigPolyOn w₂ (B'.erase k) z / sigPolyOn w₂ B' z := by
              rw [div_le_div_iff₀ hA'pos hB'pos]
              have h1 := (div_le_div_iff₀ hB'epos hA'epos).mp hrk
              linarith
            have hAeq : A.erase j \ insert k K' = A'.erase k := Finset.sdiff_insert (A.erase j) K' k
            have hBeq : B.erase j \ insert k K' = B'.erase k := Finset.sdiff_insert (B.erase j) K' k
            rw [hAeq, hBeq]
            have hmul := mul_le_mul hinv hstep
              (div_nonneg (le_of_lt hA'pos) (le_of_lt hAe_pos1))
              (div_nonneg (le_of_lt hB'epos) (le_of_lt hB'pos))
            rw [div_mul_div_cancel₀ (ne_of_gt hA'pos),
              div_mul_div_cancel₀ (ne_of_gt hB'pos)] at hmul
            exact hmul
        rw [sigPolyOn_div_erase w₂ j z (ne_of_gt hBe_pos2),
          sigPolyOn_div_erase w₁ j z (ne_of_gt hAe_pos1)]
        have hsum_le : ∑ J ∈ A.powerset.filter (fun J => j ∈ J),
              (w₁ J * z) * (sigPolyOn w₁ (A \ J) z / sigPolyOn w₁ (A.erase j) z) ≤
            ∑ J ∈ B.powerset.filter (fun J => j ∈ J),
              (w₂ J * z) * (sigPolyOn w₂ (B \ J) z / sigPolyOn w₂ (B.erase j) z) := by
          have hsub_filt : A.powerset.filter (fun J => j ∈ J) ⊆ B.powerset.filter (fun J => j ∈ J) := by
            intro J hJ
            have h1 := Finset.mem_filter.mp hJ
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp h1.1).trans hAB), h1.2⟩
          calc
            ∑ J ∈ A.powerset.filter (fun J => j ∈ J),
                (w₁ J * z) * (sigPolyOn w₁ (A \ J) z / sigPolyOn w₁ (A.erase j) z)
              ≤ ∑ J ∈ A.powerset.filter (fun J => j ∈ J),
                  (w₂ J * z) * (sigPolyOn w₂ (B \ J) z / sigPolyOn w₂ (B.erase j) z) := by
                refine Finset.sum_le_sum ?_
                intro J hJ
                have hJA : J ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
                have hjJ : j ∈ J := (Finset.mem_filter.mp hJ).2
                have hJe_sub : J.erase j ⊆ A.erase j := Finset.erase_subset_erase j hJA
                have hsdiff_er : ∀ S : Finset (Fin t), S \ J = S.erase j \ J.erase j := fun S => by
                  ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
                  constructor
                  · intro h; exact ⟨⟨fun hx => h.2 (hx ▸ hjJ), h.1⟩, fun hx => h.2 hx.2⟩
                  · intro h; refine ⟨h.1.2, fun hx => ?_⟩
                    by_cases hxj : x = j
                    · exact h.1.1 hxj
                    · exact h.2 ⟨hxj, hx⟩
                have hAJ : A \ J = A.erase j \ J.erase j := hsdiff_er A
                have hBJ : B \ J = B.erase j \ J.erase j := hsdiff_er B
                have hrat := htele (J.erase j) hJe_sub
                rw [← hAJ, ← hBJ] at hrat
                have hAJ_ss : A \ J ⊂ B :=
                  lt_of_le_of_lt (by rw [hAJ]; exact Finset.sdiff_subset.trans hAe_sub) hBe_ss
                have hAJ_pos : 0 < sigPolyOn w₁ (A \ J) z := (hsub_ih _ hAJ_ss).1.1
                exact mul_le_mul (mul_le_mul_of_nonneg_right (hw₁₂ J) hz) hrat
                  (div_nonneg (le_of_lt hAJ_pos) (le_of_lt hAe_pos1))
                  (mul_nonneg (le_trans (hw₁ J) (hw₁₂ J)) hz)
            _ ≤ ∑ J ∈ B.powerset.filter (fun J => j ∈ J),
                  (w₂ J * z) * (sigPolyOn w₂ (B \ J) z / sigPolyOn w₂ (B.erase j) z) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg hsub_filt ?_
                intro J _ _
                have hBJ_sub : B \ J ⊆ U := Finset.sdiff_subset.trans hBU
                exact mul_nonneg (mul_nonneg (le_trans (hw₁ J) (hw₁₂ J)) hz)
                  (div_nonneg (le_of_lt (hpos _ hBJ_sub)) (le_of_lt hBe_pos2))
        linarith
      constructor
      · rcases Finset.eq_empty_or_nonempty B with rfl | ⟨j, hjB⟩
        · simp [sigPolyOn_empty]
        · have hBe_ss : B.erase j ⊂ B := Finset.erase_ssubset hjB
          have hBe_ih := (hsub_ih _ hBe_ss).1
          have hBe_pos2 : 0 < sigPolyOn w₂ (B.erase j) z := hpos _ (hBe_ss.1.trans hBU)
          have hB_pos2 : 0 < sigPolyOn w₂ B z := hpos _ hBU
          have hr := hratio B (Finset.Subset.refl B) j hjB
          have hle : sigPolyOn w₂ B z ≤ sigPolyOn w₁ B z := by
            have hL : (sigPolyOn w₂ B z / sigPolyOn w₂ (B.erase j) z) * sigPolyOn w₂ (B.erase j) z =
                sigPolyOn w₂ B z := div_mul_cancel₀ _ (ne_of_gt hBe_pos2)
            have hR : (sigPolyOn w₁ B z / sigPolyOn w₁ (B.erase j) z) * sigPolyOn w₁ (B.erase j) z =
                sigPolyOn w₁ B z := div_mul_cancel₀ _ (ne_of_gt hBe_ih.1)
            have hr_nn : 0 ≤ sigPolyOn w₁ B z / sigPolyOn w₁ (B.erase j) z :=
              le_trans (div_nonneg (le_of_lt hB_pos2) (le_of_lt hBe_pos2)) hr
            have h2 : (sigPolyOn w₂ B z / sigPolyOn w₂ (B.erase j) z) * sigPolyOn w₂ (B.erase j) z ≤
                (sigPolyOn w₁ B z / sigPolyOn w₁ (B.erase j) z) * sigPolyOn w₁ (B.erase j) z :=
              mul_le_mul hr hBe_ih.2 (le_of_lt hBe_pos2) hr_nn
            linarith
          exact ⟨lt_of_lt_of_le hB_pos2 hle, hle⟩
      · exact hratio
  exact ⟨fun V hVU => (hmain V.card V rfl hVU).1,
    fun A B hAB hBU j hjA => (hmain B.card B rfl hBU).2 A hAB j hjA⟩

theorem sigPolyOn_singleton {t : ℕ} (w : Finset (Fin t) → ℝ) (j : Fin t) (z : ℝ) :
    sigPolyOn w {j} z = 1 - w {j} * z := by
  have h := sigPolyOn_erase w (U := {j}) j z
  have he : ({j} : Finset (Fin t)).erase j = ∅ := by simp
  have hf : ({j} : Finset (Fin t)).powerset.filter (fun J => j ∈ J) = {{j}} := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_singleton_iff,
      Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hj⟩
      · exact absurd hj (Finset.notMem_empty _)
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, Finset.mem_singleton_self j⟩
  rw [he, hf, sigPolyOn_empty, Finset.sum_singleton, Finset.sdiff_self, sigPolyOn_empty] at h
  linarith

theorem sigPolyOn_le_of_subset {t : ℕ} {w : Finset (Fin t) → ℝ}
    (hw : ∀ J, 0 ≤ w J) {z : ℝ} (hz : 0 ≤ z) {U V : Finset (Fin t)}
    (hVU : V ⊆ U) (hpos : ∀ W ⊆ U, 0 < sigPolyOn w W z) :
    sigPolyOn w U z ≤ sigPolyOn w V z := by
  have hstep : ∀ A B : Finset (Fin t), A ⊆ B → B ⊆ U →
      sigPolyOn w B z ≤ sigPolyOn w A z := by
    intro A B hAB hBU
    have hd : B = A ∪ (B \ A) := (Finset.union_sdiff_of_subset hAB).symm
    have hK : ∀ K : Finset (Fin t), K ⊆ U → Disjoint A K → A ∪ K ⊆ U →
        sigPolyOn w (A ∪ K) z ≤ sigPolyOn w A z := by
      intro K
      induction K using Finset.induction_on with
      | empty => intro _ _ _; simp
      | @insert k K' hk ih =>
        intro hKU hdisj hAK
        have hknotA : k ∉ A := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self k K')
        have hknot : k ∉ A ∪ K' := by simp [hknotA, hk]
        have hEq : (A ∪ insert k K').erase k = A ∪ K' := by
          rw [Finset.union_insert, Finset.erase_insert hknot]
        have hr := (sigPolyOn_shearer_mono hw (fun _ => le_rfl) hz hpos).2
          {k} (A ∪ insert k K')
          (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ (Finset.mem_insert_self k K')))
          hAK k (Finset.mem_singleton_self k)
        have hsing_e : ({k} : Finset (Fin t)).erase k = ∅ := by simp
        rw [hEq, hsing_e, sigPolyOn_singleton, sigPolyOn_empty, div_one] at hr
        have hAK'_sub : A ∪ K' ⊆ U := by
          intro x hx; exact hAK (by
            rcases Finset.mem_union.mp hx with h | h
            · exact Finset.mem_union_left _ h
            · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h))
        have hpos1 : 0 < sigPolyOn w (A ∪ K') z := hpos _ hAK'_sub
        have hle1 : sigPolyOn w (A ∪ insert k K') z ≤ sigPolyOn w (A ∪ K') z := by
          have h1 : sigPolyOn w (A ∪ insert k K') z / sigPolyOn w (A ∪ K') z ≤ 1 := by
            nlinarith [hw {k}, hz]
          exact (div_le_one hpos1).mp h1
        exact le_trans hle1 (ih ((Finset.subset_insert k K').trans hKU)
          (Finset.disjoint_of_subset_right (Finset.subset_insert k K') hdisj) hAK'_sub)
    rw [hd]
    exact hK (B \ A) (Finset.sdiff_subset.trans hBU) disjoint_sdiff_self_right (hd ▸ hBU)
  exact hstep V U hVU (Finset.Subset.refl U)

theorem sigPolyOn_le_one_sub_deg_mul {t : ℕ} {w : Finset (Fin t) → ℝ}
    (hw : ∀ J, 0 ≤ w J) {z : ℝ} (hz : 0 ≤ z) {U : Finset (Fin t)}
    (j : Fin t) (hpos : ∀ W ⊆ U, 0 < sigPolyOn w W z) :
    sigPolyOn w U z ≤
      (1 - (∑ J ∈ U.powerset.filter (fun J => j ∈ J), w J) * z) * sigPolyOn w (U.erase j) z := by
  rw [sigPolyOn_erase w j z]
  have hsum : (∑ J ∈ U.powerset.filter (fun J => j ∈ J), w J) * z * sigPolyOn w (U.erase j) z ≤
      ∑ J ∈ U.powerset.filter (fun J => j ∈ J), (w J * z) * sigPolyOn w (U \ J) z := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum ?_
    intro J hJ
    have hjJ : j ∈ J := (Finset.mem_filter.mp hJ).2
    have hsub : U \ J ⊆ U.erase j := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxU, hxJ⟩
      exact Finset.mem_erase.mpr ⟨fun h => hxJ (h ▸ hjJ), hxU⟩
    have hle := sigPolyOn_le_of_subset hw hz hsub
      (fun W hW => hpos W (hW.trans (Finset.erase_subset j U)))
    exact mul_le_mul_of_nonneg_left hle (mul_nonneg (hw J) hz)
  linarith

theorem sigPolyOn_pos_of_lt_root {t : ℕ} {w : Finset (Fin t) → ℝ}
    (hw : ∀ J, 0 ≤ w J) {U : Finset (Fin t)} {R : ℝ}
    (hU : ∀ z ∈ Set.Ico 0 R, 0 < sigPolyOn w U z) :
    ∀ V ⊆ U, ∀ z ∈ Set.Ico 0 R, 0 < sigPolyOn w V z := by
  by_contra hnot
  push Not at hnot
  let E : Set ℝ := {z : ℝ | 0 ≤ z ∧ z < R ∧ ∃ V ⊆ U, sigPolyOn w V z ≤ 0}
  have hE_ne : E.Nonempty := by
    rcases hnot with ⟨V, hVU, z, ⟨hz0, hzR⟩, hle⟩
    exact ⟨z, hz0, hzR, V, hVU, hle⟩
  have hE_bdd : BddBelow E := ⟨0, fun _ h => h.1⟩
  let z₀ : ℝ := sInf E
  have hz₀_nn : 0 ≤ z₀ := le_csInf hE_ne (fun _ h => h.1)
  have hz₀_lt : z₀ < R := by
    rcases hE_ne with ⟨z, hzE⟩
    exact lt_of_le_of_lt (csInf_le hE_bdd hzE) hzE.2.1
  -- Some `V₀ ⊆ U` has `sigPolyOn w V₀ z₀ ≤ 0`
  have hexV : ∃ V₀ ⊆ U, sigPolyOn w V₀ z₀ ≤ 0 := by
    by_contra hall
    push Not at hall
    have hopen : ∀ V ∈ U.powerset, ∃ δ > 0, ∀ z, |z - z₀| < δ → 0 < sigPolyOn w V z := by
      intro V hV
      have hposV : 0 < sigPolyOn w V z₀ := hall V (Finset.mem_powerset.mp hV)
      have hcont := Metric.continuousAt_iff.mp
        ((sigPolyOn_continuous w V).continuousAt (x := z₀)) (sigPolyOn w V z₀) hposV
      rcases hcont with ⟨δ, hδ, hδspec⟩
      refine ⟨δ, hδ, fun z hz => ?_⟩
      have hd := hδspec (by simpa [Real.dist_eq] using hz)
      rw [Real.dist_eq, abs_lt] at hd
      linarith
    choose δf hδpos hδspec using hopen
    let δs : Finset ℝ := U.powerset.attach.image (fun p => δf p.1 p.2)
    have hδs_ne : δs.Nonempty := ⟨δf ∅ (Finset.mem_powerset.mpr (Finset.empty_subset U)),
      Finset.mem_image.mpr ⟨⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset U)⟩,
        Finset.mem_attach _ _, rfl⟩⟩
    let δ : ℝ := δs.min' hδs_ne
    have hδ_pos : 0 < δ := by
      rcases Finset.mem_image.mp (Finset.min'_mem δs hδs_ne) with ⟨⟨V, hV⟩, _, hEq⟩
      show 0 < δs.min' hδs_ne
      rw [← hEq]; exact hδpos V hV
    have hle_z₀ : z₀ + δ / 2 ≤ z₀ := by
      refine le_csInf hE_ne ?_
      intro z hzE
      by_contra hlt
      push Not at hlt
      have hz_ge : z₀ ≤ z := csInf_le hE_bdd hzE
      rcases hzE.2.2 with ⟨V, hVU, hle⟩
      have hVmem : V ∈ U.powerset := Finset.mem_powerset.mpr hVU
      have hδle : δ ≤ δf V hVmem :=
        Finset.min'_le δs _ (Finset.mem_image.mpr ⟨⟨V, hVmem⟩, Finset.mem_attach _ _, rfl⟩)
      have habs : |z - z₀| < δf V hVmem := by
        rw [abs_of_nonneg (by linarith)]; linarith
      linarith [hδspec V hVmem z habs]
    linarith
  rcases hexV with ⟨V₀, hV₀U, hV₀le⟩
  have hz₀_pos : 0 < z₀ := by
    by_contra h0
    have hz0 : z₀ = 0 := le_antisymm (not_lt.mp h0) hz₀_nn
    rw [hz0, sigPolyOn_zero] at hV₀le
    linarith
  have hle_lt : ∀ z, 0 ≤ z → z < z₀ → sigPolyOn w U z ≤ sigPolyOn w V₀ z := by
    intro z hz0 hzz₀
    have hpos_all : ∀ W ⊆ U, 0 < sigPolyOn w W z := by
      intro W hWU
      by_contra hWle
      push Not at hWle
      have hzE : z ∈ E := ⟨hz0, lt_trans hzz₀ hz₀_lt, W, hWU, hWle⟩
      linarith [csInf_le hE_bdd hzE]
    exact sigPolyOn_le_of_subset hw hz0 hV₀U hpos_all
  have hUpos : 0 < sigPolyOn w U z₀ := hU z₀ ⟨hz₀_nn, hz₀_lt⟩
  have hdiff_pos : 0 < sigPolyOn w U z₀ - sigPolyOn w V₀ z₀ := by linarith
  have hcont_diff : Continuous (fun z => sigPolyOn w U z - sigPolyOn w V₀ z) :=
    (sigPolyOn_continuous w U).sub (sigPolyOn_continuous w V₀)
  rcases Metric.continuousAt_iff.mp (hcont_diff.continuousAt (x := z₀))
      (sigPolyOn w U z₀ - sigPolyOn w V₀ z₀) hdiff_pos with ⟨δ, hδ, hδspec⟩
  let z' : ℝ := max 0 (z₀ - δ / 2)
  have hz'0 : 0 ≤ z' := le_max_left _ _
  have hz'lt : z' < z₀ := max_lt hz₀_pos (by linarith)
  have habs : |z' - z₀| < δ := by
    rw [abs_of_neg (by linarith)]
    have : z₀ - δ / 2 ≤ z' := le_max_right _ _
    linarith
  have hd := hδspec (by simpa [Real.dist_eq] using habs)
  rw [Real.dist_eq, abs_lt] at hd
  have hle' := hle_lt z' hz'0 hz'lt
  linarith

/-! ### 4. Smallest Positive Root Characterization and Root Existence -/

theorem smallestPosRoot_spec {f : ℝ → ℝ} (hf_cont : Continuous f) (hf0 : 0 < f 0)
    (hneg : ∃ z₁ > 0, f z₁ ≤ 0) :
    0 < smallestPosRoot f ∧
    f (smallestPosRoot f) = 0 ∧
    (∀ z, 0 < z → f z = 0 → smallestPosRoot f ≤ z) ∧
    (∀ z, 0 ≤ z → z < smallestPosRoot f → 0 < f z) := by
  let S : Set ℝ := {z : ℝ | 0 < z ∧ f z = 0}
  have hS_ne : S.Nonempty := by
    rcases hneg with ⟨z₁, hz₁, hfz₁⟩
    have hmem : (0 : ℝ) ∈ Set.Icc (f z₁) (f 0) := ⟨hfz₁, le_of_lt hf0⟩
    rcases intermediate_value_Icc' (le_of_lt hz₁) hf_cont.continuousOn hmem with ⟨r, ⟨hr0, _⟩, hfr⟩
    have hr_pos : 0 < r := lt_of_le_of_ne hr0 (fun h => by rw [← h] at hfr; linarith)
    exact ⟨r, hr_pos, hfr⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ h => le_of_lt h.1⟩
  have hpos : 0 < smallestPosRoot f := by
    rcases Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := 0)) (f 0) hf0 with ⟨δ, hδ, hδspec⟩
    have hδle : δ ≤ sInf S := by
      refine le_csInf hS_ne ?_
      intro z ⟨hz, hfz⟩
      by_contra hlt
      push Not at hlt
      have hd := hδspec (x := z) (by simpa [Real.dist_eq, abs_of_pos hz] using hlt)
      rw [Real.dist_eq, abs_lt] at hd
      linarith
    exact lt_of_lt_of_le hδ hδle
  have hzero : f (smallestPosRoot f) = 0 := by
    have hcl : IsClosed {z : ℝ | f z = 0} := isClosed_eq hf_cont continuous_const
    have hsub : S ⊆ {z : ℝ | f z = 0} := fun _ h => h.2
    have hmem : sInf S ∈ closure S := csInf_mem_closure hS_ne hS_bdd
    exact hcl.closure_subset_iff.mpr hsub hmem
  have hmin : ∀ z, 0 < z → f z = 0 → smallestPosRoot f ≤ z := fun z hz hfz =>
    csInf_le hS_bdd ⟨hz, hfz⟩
  have hlt_pos : ∀ z, 0 ≤ z → z < smallestPosRoot f → 0 < f z := by
    intro z hz0 hzlt
    by_contra hle
    push Not at hle
    have hz_pos : 0 < z := lt_of_le_of_ne hz0 (fun h => by rw [← h] at hle; linarith)
    have hmem : (0 : ℝ) ∈ Set.Icc (f z) (f 0) := ⟨hle, le_of_lt hf0⟩
    rcases intermediate_value_Icc' (le_of_lt hz_pos) hf_cont.continuousOn hmem with ⟨r, ⟨hr0, hrz⟩, hfr⟩
    have hr_pos : 0 < r := lt_of_le_of_ne hr0 (fun h => by rw [← h] at hfr; linarith)
    linarith [hmin r hr_pos hfr]
  exact ⟨hpos, hzero, hmin, hlt_pos⟩

theorem growthRate_lt_of_pos_on_Icc {f : ℝ → ℝ} (hf_cont : Continuous f) (hf0 : 0 < f 0)
    (hneg : ∃ z₁ > 0, f z₁ ≤ 0) {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hpos : ∀ z ∈ Set.Icc 0 θ₀⁻¹, 0 < f z) :
    growthRate f < θ₀ := by
  rcases smallestPosRoot_spec hf_cont hf0 hneg with ⟨hρ_pos, hρ_zero, _, _⟩
  have hlt : θ₀⁻¹ < smallestPosRoot f := by
    by_contra hle
    push Not at hle
    have := hpos (smallestPosRoot f) ⟨le_of_lt hρ_pos, hle⟩
    linarith
  unfold growthRate
  calc
    (smallestPosRoot f)⁻¹ < (θ₀⁻¹)⁻¹ := inv_strictAnti₀ (inv_pos.mpr hθ₀) hlt
    _ = θ₀ := inv_inv θ₀

theorem growthRate_le_of_pos_on_Ico {f : ℝ → ℝ} (hf_cont : Continuous f) (hf0 : 0 < f 0)
    (hneg : ∃ z₁ > 0, f z₁ ≤ 0) {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hpos : ∀ z ∈ Set.Ico 0 θ₀⁻¹, 0 < f z) :
    growthRate f ≤ θ₀ := by
  rcases smallestPosRoot_spec hf_cont hf0 hneg with ⟨hρ_pos, hρ_zero, _, _⟩
  have hle : θ₀⁻¹ ≤ smallestPosRoot f := by
    by_contra hlt
    push Not at hlt
    have := hpos (smallestPosRoot f) ⟨le_of_lt hρ_pos, hlt⟩
    linarith
  unfold growthRate
  calc
    (smallestPosRoot f)⁻¹ ≤ (θ₀⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hθ₀) hle
    _ = θ₀ := inv_inv θ₀

theorem realWeightProfile_has_root_le_inv {t : ℕ} (ht : 1 ≤ t) {c : ℝ} (hc : 0 < c)
    (W : RealWeightProfile t c) (hW : W.Valid) :
    ∃ z ∈ Set.Ioc 0 c⁻¹, sigPoly W.w z = 0 := by
  rcases hW with ⟨_, hw_nn, hdeg⟩
  by_contra hno
  push Not at hno
  have hpos_Icc : ∀ z ∈ Set.Icc 0 c⁻¹, 0 < sigPoly W.w z := by
    intro z ⟨hz0, hzc⟩
    rcases eq_or_lt_of_le hz0 with rfl | hzpos
    · rw [sigPoly, sigPolyOn_zero]; norm_num
    · by_contra hle
      push Not at hle
      have h0 : 0 < sigPoly W.w 0 := by rw [sigPoly, sigPolyOn_zero]; norm_num
      have hmem : (0 : ℝ) ∈ Set.Icc (sigPoly W.w z) (sigPoly W.w 0) := ⟨hle, le_of_lt h0⟩
      rcases intermediate_value_Icc' (le_of_lt hzpos) (sigPolyOn_continuous W.w Finset.univ).continuousOn hmem
        with ⟨r, ⟨hr0, hrz⟩, hfr⟩
      have hfr' : sigPoly W.w r = 0 := hfr
      have hr_pos : 0 < r := lt_of_le_of_ne hr0 (fun h => by rw [← h] at hfr'; linarith)
      exact hno r ⟨hr_pos, le_trans hrz hzc⟩ hfr'
  have hpos_c : 0 < sigPolyOn W.w Finset.univ c⁻¹ :=
    hpos_Icc c⁻¹ ⟨le_of_lt (inv_pos.mpr hc), le_rfl⟩
  rcases Metric.continuousAt_iff.mp ((sigPolyOn_continuous W.w Finset.univ).continuousAt (x := c⁻¹))
      (sigPolyOn W.w Finset.univ c⁻¹) hpos_c with ⟨δ, hδ, hδspec⟩
  have hU : ∀ z ∈ Set.Ico 0 (c⁻¹ + δ), 0 < sigPolyOn W.w Finset.univ z := by
    intro z ⟨hz0, hzlt⟩
    by_cases hle : z ≤ c⁻¹
    · exact hpos_Icc z ⟨hz0, hle⟩
    · push Not at hle
      have habs : |z - c⁻¹| < δ := by rw [abs_of_pos (by linarith)]; linarith
      have hd := hδspec (by simpa [Real.dist_eq] using habs)
      rw [Real.dist_eq, abs_lt] at hd
      linarith
  have hpos_all : ∀ V ⊆ (Finset.univ : Finset (Fin t)), 0 < sigPolyOn W.w V c⁻¹ :=
    fun V hV => sigPolyOn_pos_of_lt_root hw_nn hU V hV c⁻¹
      ⟨le_of_lt (inv_pos.mpr hc), by linarith⟩
  let j0 : Fin t := ⟨0, by omega⟩
  have hle := sigPolyOn_le_one_sub_deg_mul hw_nn (le_of_lt (inv_pos.mpr hc))
    j0 hpos_all
  have hsum_deg : ∑ J ∈ (Finset.univ : Finset (Fin t)).powerset.filter (fun J => j0 ∈ J), W.w J = c := by
    have h1 : (Finset.univ : Finset (Fin t)).powerset = Finset.univ := by ext J; simp
    rw [h1, Finset.sum_filter]
    exact hdeg j0
  rw [hsum_deg, mul_inv_cancel₀ (ne_of_gt hc), sub_self, zero_mul] at hle
  exact not_lt.mpr hle (hpos_all Finset.univ (Finset.Subset.refl _))

theorem realWeightProfile_root_spec {t : ℕ} (ht : 1 ≤ t) {c : ℝ} (hc : 0 < c)
    (W : RealWeightProfile t c) (hW : W.Valid) :
    0 < smallestPosRoot (sigPoly W.w) ∧
    smallestPosRoot (sigPoly W.w) ≤ c⁻¹ ∧
    sigPoly W.w (smallestPosRoot (sigPoly W.w)) = 0 := by
  rcases realWeightProfile_has_root_le_inv ht hc W hW with ⟨r, ⟨hr0, hrc⟩, hfr⟩
  have hcont : Continuous (sigPoly W.w) := sigPolyOn_continuous W.w Finset.univ
  have hf0 : 0 < sigPoly W.w 0 := by rw [sigPoly, sigPolyOn_zero]; norm_num
  rcases smallestPosRoot_spec hcont hf0 ⟨r, hr0, le_of_eq hfr⟩ with ⟨hpos, hzero, hmin, _⟩
  exact ⟨hpos, le_trans (hmin r hr0 hfr) hrc, hzero⟩

theorem ColoringProfile.profileGrowthRate_eq_weightGrowthRate {t c q : ℕ}
    (P : ColoringProfile t c q) (hP : P.Valid) :
    profileGrowthRate P = weightGrowthRate P.toWeightProfile := by
  unfold profileGrowthRate weightGrowthRate growthRate smallestPosRoot
  congr 2
  ext z
  simp only [Set.mem_ofPred_eq, lemma_V_3_indepPoly_eq_sigPoly P hP z,
    ColoringProfile.toWeightProfile]
  exact Iff.rfl

/-! ### 5. Sunflower Root Uniqueness, `Theorem VI.9`, and `Lemma VII.4` -/

theorem pow_ge_tangent_succ (n : ℕ) {y y₀ : ℝ} (hy : 0 ≤ y) (hy₀ : 0 ≤ y₀) :
    y₀ ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * y₀ ^ n * (y - y₀) ≤ y ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hmul : y * (y₀ ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * y₀ ^ k * (y - y₀)) ≤ y * y ^ (k + 1) :=
      mul_le_mul_of_nonneg_left ih hy
    have hsq : 0 ≤ ((k + 1 : ℕ) : ℝ) * y₀ ^ k * (y - y₀) ^ 2 := by positivity
    have hid : y * (y₀ ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * y₀ ^ k * (y - y₀)) =
        y₀ ^ (k + 2) + ((k + 2 : ℕ) : ℝ) * y₀ ^ (k + 1) * (y - y₀) +
          ((k + 1 : ℕ) : ℝ) * y₀ ^ k * (y - y₀) ^ 2 := by
      push_cast; ring
    have hpow : y * y ^ (k + 1) = y ^ (k + 2) := by ring
    linarith

theorem sunflowerPoly_continuous (t : ℕ) (c x : ℝ) : Continuous (sunflowerPoly t c x) := by
  unfold sunflowerPoly
  exact ((continuous_const.sub (continuous_const.mul continuous_id)).pow t).sub
    (continuous_const.mul continuous_id)

theorem sunflowerPoly_zero (t : ℕ) (c x : ℝ) : sunflowerPoly t c x 0 = 1 := by
  simp [sunflowerPoly]

theorem sunflowerPoly_strictAntiOn {t : ℕ} (ht : 1 ≤ t) {c x : ℝ} (hx0 : 0 ≤ x) (hxc : x < c) :
    StrictAntiOn (sunflowerPoly t c x) (Set.Icc 0 (c - x)⁻¹) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  have hcx : 0 < c - x := sub_pos.mpr hxc
  have h1 : 0 ≤ 1 - (c - x) * z₂ := by
    have : (c - x) * z₂ ≤ (c - x) * (c - x)⁻¹ := mul_le_mul_of_nonneg_left hz₂.2 (le_of_lt hcx)
    rw [mul_inv_cancel₀ (ne_of_gt hcx)] at this
    linarith
  have h2 : 1 - (c - x) * z₂ < 1 - (c - x) * z₁ := by nlinarith
  have hpow : (1 - (c - x) * z₂) ^ t < (1 - (c - x) * z₁) ^ t :=
    pow_lt_pow_left₀ h2 h1 (by omega)
  unfold sunflowerPoly
  nlinarith

theorem thetaSun_zero {t : ℕ} (ht : 1 ≤ t) {c : ℝ} (hc : 0 < c) :
    thetaSun t c 0 = c := by
  have hroot : smallestPosRoot (sunflowerPoly t c 0) = c⁻¹ := by
    have hcont := sunflowerPoly_continuous t c 0
    have hf0 : 0 < sunflowerPoly t c 0 0 := by rw [sunflowerPoly_zero]; norm_num
    have hval : sunflowerPoly t c 0 c⁻¹ = 0 := by
      simp [sunflowerPoly, mul_inv_cancel₀ (ne_of_gt hc), zero_pow (by omega : t ≠ 0)]
    rcases smallestPosRoot_spec hcont hf0 ⟨c⁻¹, inv_pos.mpr hc, le_of_eq hval⟩ with
      ⟨hpos, hzero, hmin, _⟩
    have hle : smallestPosRoot (sunflowerPoly t c 0) ≤ c⁻¹ := hmin c⁻¹ (inv_pos.mpr hc) hval
    have hge : c⁻¹ ≤ smallestPosRoot (sunflowerPoly t c 0) := by
      simp only [sunflowerPoly, sub_zero, zero_mul] at hzero
      have h1 : 1 - c * smallestPosRoot (sunflowerPoly t c 0) = 0 := eq_zero_of_pow_eq_zero hzero
      have h2 : smallestPosRoot (sunflowerPoly t c 0) = c⁻¹ := by
        field_simp [ne_of_gt hc] at h1 ⊢; linarith
      exact le_of_eq h2.symm
    exact le_antisymm hle hge
  simp [thetaSun, growthRate, hroot]

theorem thetaSun_self {t : ℕ} {c : ℝ} (hc : 0 < c) :
    thetaSun t c c = c := by
  have hroot : smallestPosRoot (sunflowerPoly t c c) = c⁻¹ := by
    have hcont := sunflowerPoly_continuous t c c
    have hf0 : 0 < sunflowerPoly t c c 0 := by rw [sunflowerPoly_zero]; norm_num
    have hval : sunflowerPoly t c c c⁻¹ = 0 := by
      simp [sunflowerPoly, mul_inv_cancel₀ (ne_of_gt hc)]
    rcases smallestPosRoot_spec hcont hf0 ⟨c⁻¹, inv_pos.mpr hc, le_of_eq hval⟩ with
      ⟨_, hzero, hmin, _⟩
    have hle := hmin c⁻¹ (inv_pos.mpr hc) hval
    simp only [sunflowerPoly, sub_self, zero_mul, sub_zero, one_pow] at hzero
    have heq : smallestPosRoot (sunflowerPoly t c c) = c⁻¹ := by
      field_simp [ne_of_gt hc] at hzero ⊢; linarith
    exact heq
  simp [thetaSun, growthRate, hroot]

theorem sunflowerPoly_root_spec {t : ℕ} (ht : 1 ≤ t) {c x : ℝ} (hc : 0 < c)
    (hx0 : 0 ≤ x) (hxc : x ≤ c) :
    0 < smallestPosRoot (sunflowerPoly t c x) ∧
    sunflowerPoly t c x (smallestPosRoot (sunflowerPoly t c x)) = 0 ∧
    (∀ z, 0 ≤ z → z < smallestPosRoot (sunflowerPoly t c x) → 0 < sunflowerPoly t c x z) ∧
    (x < c → smallestPosRoot (sunflowerPoly t c x) ≤ (c - x)⁻¹) := by
  have hcont := sunflowerPoly_continuous t c x
  have hf0 : 0 < sunflowerPoly t c x 0 := by rw [sunflowerPoly_zero]; norm_num
  rcases eq_or_lt_of_le hxc with rfl | hxlt
  · have hval : sunflowerPoly t x x x⁻¹ = 0 := by
      simp [sunflowerPoly, mul_inv_cancel₀ (ne_of_gt hc)]
    rcases smallestPosRoot_spec hcont hf0 ⟨x⁻¹, inv_pos.mpr hc, le_of_eq hval⟩ with
      ⟨hpos, hzero, _, hlt⟩
    exact ⟨hpos, hzero, hlt, fun h => absurd h (lt_irrefl _)⟩
  · have hcx : 0 < c - x := sub_pos.mpr hxlt
    have hval : sunflowerPoly t c x (c - x)⁻¹ ≤ 0 := by
      simp only [sunflowerPoly, mul_inv_cancel₀ (ne_of_gt hcx), sub_self,
        zero_pow (by omega : t ≠ 0), zero_sub]
      exact neg_nonpos.mpr (mul_nonneg hx0 (le_of_lt (inv_pos.mpr hcx)))
    rcases smallestPosRoot_spec hcont hf0 ⟨(c - x)⁻¹, inv_pos.mpr hcx, hval⟩ with
      ⟨hpos, hzero, hmin, hlt⟩
    refine ⟨hpos, hzero, hlt, fun _ => ?_⟩
    by_contra hgt
    push Not at hgt
    have := hlt (c - x)⁻¹ (le_of_lt (inv_pos.mpr hcx)) hgt
    linarith

theorem thetaSun_gt_c {t : ℕ} (ht : 2 ≤ t) {c x : ℝ} (hx0 : 0 < x) (hxc : x < c) :
    c < thetaSun t c x := by
  have hc : 0 < c := lt_trans hx0 hxc
  have hval : sunflowerPoly t c x c⁻¹ < 0 := by
    have hxc_div : 0 < x / c := div_pos hx0 hc
    have hxc_lt1 : x / c < 1 := (div_lt_one hc).mpr hxc
    have h1 : 1 - (c - x) * c⁻¹ = x / c := by field_simp [ne_of_gt hc]; ring
    have hpow : (x / c) ^ t < x / c := by
      calc
        (x / c) ^ t ≤ (x / c) ^ 2 := pow_le_pow_of_le_one (le_of_lt hxc_div) (le_of_lt hxc_lt1) ht
        _ < x / c := by nlinarith
    unfold sunflowerPoly
    rw [h1]
    have h2 : x * c⁻¹ = x / c := by ring
    linarith
  rcases sunflowerPoly_root_spec (t := t) (by omega) hc (le_of_lt hx0) (le_of_lt hxc) with
    ⟨hpos, hzero, hlt_pos, _⟩
  have hρ_lt : smallestPosRoot (sunflowerPoly t c x) < c⁻¹ := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [← heq] at hzero; linarith
    · linarith [hlt_pos c⁻¹ (le_of_lt (inv_pos.mpr hc)) hlt]
  unfold thetaSun growthRate
  calc
    c = (c⁻¹)⁻¹ := (inv_inv c).symm
    _ < (smallestPosRoot (sunflowerPoly t c x))⁻¹ := inv_strictAnti₀ hpos hρ_lt

theorem sunU_spec {t : ℕ} (ht : 2 ≤ t) :
    1 < sunU t ∧ (sunU t) ^ (t - 1) = (t : ℝ) ∧ 0 < (t : ℝ) * sunU t - (t : ℝ) + 1 := by
  have ht1 : (1 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 1 < t)
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := by linarith
  have htm1_pos : (0 : ℝ) < (t : ℝ) - 1 := by linarith
  have hu_gt1 : 1 < sunU t := by
    unfold sunU
    exact Real.one_lt_rpow ht1 (div_pos one_pos htm1_pos)
  have hu_pow : (sunU t) ^ (t - 1) = (t : ℝ) := by
    unfold sunU
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0]
    have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
    rw [hcast, one_div_mul_cancel (ne_of_gt htm1_pos), Real.rpow_one]
  have hden : 0 < (t : ℝ) * sunU t - (t : ℝ) + 1 := by nlinarith
  exact ⟨hu_gt1, hu_pow, hden⟩

theorem ThetaSunReal_spec {t : ℕ} (ht : 2 ≤ t) {c : ℝ} (hc : 0 < c) :
    0 < xSunReal t c ∧ xSunReal t c < c ∧
    0 < zetaStarReal t ∧ zetaStarReal t < 1 ∧
    c < ThetaSunReal t c ∧
    (ThetaSunReal t c)⁻¹ = zetaStarReal t / c ∧
    sunflowerPoly t c (xSunReal t c) (ThetaSunReal t c)⁻¹ = 0 ∧
    thetaSun t c (xSunReal t c) = ThetaSunReal t c := by
  rcases sunU_spec ht with ⟨hu1, hupow, hden⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hu_pos : 0 < sunU t := by linarith
  have htu_pos : 0 < (t : ℝ) * sunU t := mul_pos ht_pos hu_pos
  have hx_pos : 0 < xSunReal t c := div_pos hc hden
  have hden_gt1 : 1 < (t : ℝ) * sunU t - (t : ℝ) + 1 := by nlinarith
  have hx_lt : xSunReal t c < c := by
    unfold xSunReal
    exact (div_lt_iff₀ hden).mpr (by nlinarith)
  have hz_pos : 0 < zetaStarReal t := div_pos hden htu_pos
  have hz_lt1 : zetaStarReal t < 1 := by
    unfold zetaStarReal
    rw [div_lt_one htu_pos]
    have : (1 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 1 < t)
    linarith
  have hTh_gt : c < ThetaSunReal t c := by
    unfold ThetaSunReal
    rw [lt_div_iff₀ hden]
    have : (1 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 1 < t)
    nlinarith
  have hinv : (ThetaSunReal t c)⁻¹ = zetaStarReal t / c := by
    unfold ThetaSunReal zetaStarReal
    field_simp [ne_of_gt hc, ne_of_gt htu_pos, ne_of_gt hden]
  have h1_sub : 1 - (c - xSunReal t c) * (ThetaSunReal t c)⁻¹ = (sunU t)⁻¹ := by
    unfold xSunReal ThetaSunReal
    field_simp [ne_of_gt hc, ne_of_gt ht_pos, ne_of_gt hu_pos, ne_of_gt hden]
    ring
  have hxz : xSunReal t c * (ThetaSunReal t c)⁻¹ = ((t : ℝ) * sunU t)⁻¹ := by
    unfold xSunReal ThetaSunReal
    field_simp [ne_of_gt hc, ne_of_gt ht_pos, ne_of_gt hu_pos, ne_of_gt hden]
  have hzero : sunflowerPoly t c (xSunReal t c) (ThetaSunReal t c)⁻¹ = 0 := by
    unfold sunflowerPoly
    rw [h1_sub, hxz, inv_pow]
    have hpow_t : (sunU t) ^ t = (t : ℝ) * sunU t := by
      have hts : t = (t - 1) + 1 := by omega
      calc
        (sunU t) ^ t = (sunU t) ^ ((t - 1) + 1) := by rw [← hts]
        _ = (sunU t) ^ (t - 1) * sunU t := pow_succ _ _
        _ = (t : ℝ) * sunU t := by rw [hupow]
    rw [hpow_t, sub_self]
  have hTh_pos : 0 < ThetaSunReal t c := lt_trans hc hTh_gt
  have htheta : thetaSun t c (xSunReal t c) = ThetaSunReal t c := by
    rcases sunflowerPoly_root_spec (t := t) (by omega) hc (le_of_lt hx_pos) (le_of_lt hx_lt) with
      ⟨hρ_pos, hρ_zero, _, hρ_le⟩
    have hinv_le : (ThetaSunReal t c)⁻¹ ≤ (c - xSunReal t c)⁻¹ := by
      have hcx : 0 < c - xSunReal t c := sub_pos.mpr hx_lt
      have h1 : (c - xSunReal t c) * (ThetaSunReal t c)⁻¹ = 1 - (sunU t)⁻¹ := by linarith
      have h2 : (c - xSunReal t c) * (ThetaSunReal t c)⁻¹ ≤ 1 := by
        have : 0 < (sunU t)⁻¹ := inv_pos.mpr hu_pos
        linarith
      calc
        (ThetaSunReal t c)⁻¹ = (c - xSunReal t c)⁻¹ * ((c - xSunReal t c) * (ThetaSunReal t c)⁻¹) := by
          field_simp [ne_of_gt hcx]
        _ ≤ (c - xSunReal t c)⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (le_of_lt (inv_pos.mpr hcx))
        _ = (c - xSunReal t c)⁻¹ := mul_one _
    have hanti := sunflowerPoly_strictAntiOn (t := t) (by omega) (le_of_lt hx_pos) hx_lt
    have hρ_eq : smallestPosRoot (sunflowerPoly t c (xSunReal t c)) = (ThetaSunReal t c)⁻¹ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hanti ⟨le_of_lt hρ_pos, hρ_le hx_lt⟩ ⟨le_of_lt (inv_pos.mpr hTh_pos), hinv_le⟩ hlt
        linarith
      · have := hanti ⟨le_of_lt (inv_pos.mpr hTh_pos), hinv_le⟩ ⟨le_of_lt hρ_pos, hρ_le hx_lt⟩ hgt
        linarith
    simp [thetaSun, growthRate, hρ_eq]
  exact ⟨hx_pos, hx_lt, hz_pos, hz_lt1, hTh_gt, hinv, hzero, htheta⟩

/-- **`Lemma VII.4(2)` (Real Uniform Sunflower Positivity & Optimality):**
At `z^* = (ThetaSunReal t c)⁻¹`, `(1 - (c - x) z^*)^t ≥ x z^*` for all `x ∈ [0, c]`,
and strictly `>` for all `0 < z < z^*`. -/
theorem lemma_VII_4_real {t : ℕ} (ht : 2 ≤ t) {c : ℝ} (hc : 0 < c)
    {x : ℝ} (hx0 : 0 ≤ x) (hxc : x ≤ c) :
    x * (ThetaSunReal t c)⁻¹ ≤ (1 - (c - x) * (ThetaSunReal t c)⁻¹) ^ t ∧
    thetaSun t c x ≤ ThetaSunReal t c ∧
    (∀ z : ℝ, 0 < z → z < (ThetaSunReal t c)⁻¹ → x * z < (1 - (c - x) * z) ^ t) := by
  rcases sunU_spec ht with ⟨hu1, hupow, hden⟩
  rcases ThetaSunReal_spec ht hc with ⟨_, _, hz_pos, hz_lt1, hTh_gt, hinv, hzero, _⟩
  have hTh_pos : 0 < ThetaSunReal t c := lt_trans hc hTh_gt
  have hu_pos : 0 < sunU t := by linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  let zstar : ℝ := (ThetaSunReal t c)⁻¹
  let y₀ : ℝ := (sunU t)⁻¹
  let y : ℝ := 1 - (c - x) * zstar
  have hy₀_pos : 0 < y₀ := inv_pos.mpr hu_pos
  have hy_nn : 0 ≤ y := by
    have : (c - x) * zstar ≤ c * zstar :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (inv_pos.mpr hTh_pos))
    have hcz : c * zstar = zetaStarReal t := by
      show c * (ThetaSunReal t c)⁻¹ = zetaStarReal t; rw [hinv]; field_simp [ne_of_gt hc]
    linarith
  have h1_sub : 1 - (c - xSunReal t c) * zstar = y₀ := by
    show 1 - (c - xSunReal t c) * (ThetaSunReal t c)⁻¹ = (sunU t)⁻¹
    unfold xSunReal ThetaSunReal
    field_simp [ne_of_gt hc, ne_of_gt ht_pos, ne_of_gt hu_pos, ne_of_gt hden]; ring
  have hxzstar : xSunReal t c * zstar = y₀ ^ t := by
    unfold sunflowerPoly at hzero; dsimp [zstar]; rw [← h1_sub]; dsimp [zstar]; linarith
  have hty₀ : (t : ℝ) * y₀ ^ (t - 1) = 1 := by
    show (t : ℝ) * (sunU t)⁻¹ ^ (t - 1) = 1
    rw [inv_pow, hupow, mul_inv_cancel₀ (ne_of_gt ht_pos)]
  have htang := pow_ge_tangent_succ (t - 1) hy_nn (le_of_lt hy₀_pos)
  rw [(by omega : (t - 1) + 1 = t)] at htang
  have hdiff : y - y₀ = (x - xSunReal t c) * zstar := by
    show (1 - (c - x) * zstar) - y₀ = (x - xSunReal t c) * zstar; linarith
  have hat_zstar : x * zstar ≤ (1 - (c - x) * zstar) ^ t := by
    have hcalc : y₀ ^ t + (t : ℝ) * y₀ ^ (t - 1) * (y - y₀) = x * zstar := by
      rw [hty₀, one_mul, hdiff, ← hxzstar]; ring
    linarith
  have hstrict : ∀ z : ℝ, 0 < z → z < zstar → x * z < (1 - (c - x) * z) ^ t := by
    intro z hz0 hzz
    rcases eq_or_lt_of_le hxc with rfl | hxlt
    · simp only [sub_self, zero_mul, sub_zero, one_pow]
      have hcz : x * zstar = zetaStarReal t := by
        show x * (ThetaSunReal t x)⁻¹ = zetaStarReal t
        rw [hinv]; field_simp [ne_of_gt hc]
      nlinarith
    · have hcx : 0 < c - x := sub_pos.mpr hxlt
      have hzstar_le : zstar ≤ (c - x)⁻¹ := by
        have h1 : (c - x) * zstar ≤ 1 := by linarith
        calc
          zstar = (c - x)⁻¹ * ((c - x) * zstar) := by field_simp [ne_of_gt hcx]
          _ ≤ (c - x)⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (le_of_lt (inv_pos.mpr hcx))
          _ = (c - x)⁻¹ := mul_one _
      have hanti := sunflowerPoly_strictAntiOn (t := t) (by omega) hx0 hxlt
      have hlt := hanti ⟨le_of_lt hz0, le_trans (le_of_lt hzz) hzstar_le⟩
        ⟨le_of_lt (inv_pos.mpr hTh_pos), hzstar_le⟩ hzz
      unfold sunflowerPoly at hlt
      linarith
  have htheta_le : thetaSun t c x ≤ ThetaSunReal t c := by
    rcases sunflowerPoly_root_spec (t := t) (by omega) hc hx0 hxc with ⟨hρ_pos, hρ_zero, _, _⟩
    have hρ_ge : zstar ≤ smallestPosRoot (sunflowerPoly t c x) := by
      by_contra hlt
      push Not at hlt
      have h1 := hstrict _ hρ_pos hlt
      have h2 : (1 - (c - x) * smallestPosRoot (sunflowerPoly t c x)) ^ t -
          x * smallestPosRoot (sunflowerPoly t c x) = 0 := hρ_zero
      linarith
    unfold thetaSun growthRate
    calc
      (smallestPosRoot (sunflowerPoly t c x))⁻¹ ≤ zstar⁻¹ :=
        inv_anti₀ (inv_pos.mpr hTh_pos) hρ_ge
      _ = ThetaSunReal t c := inv_inv _
  exact ⟨hat_zstar, htheta_le, hstrict⟩

theorem ThetaSun_spec {t c : ℕ} (ht : 2 ≤ t) (hc : 2 ≤ c) :
    (XSun t c).Nonempty ∧
    (c : ℝ) < ThetaSun t c ∧
    ThetaSun t c ≤ ThetaSunReal t (c : ℝ) ∧
    (∀ x : ℕ, x ≤ c → thetaSun t (c : ℝ) (x : ℝ) ≤ ThetaSun t c) ∧
    (∀ x ∈ XSun t c, 1 ≤ x ∧ x ≤ c - 1) := by
  let S_fin : Finset ℝ := (Finset.range (c + 1)).image (fun x : ℕ => thetaSun t (c : ℝ) (x : ℝ))
  have hS_eq : {r : ℝ | ∃ x : ℕ, x ≤ c ∧ r = thetaSun t (c : ℝ) (x : ℝ)} = (S_fin : Set ℝ) := by
    ext r
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, S_fin, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨x, hxc, rfl⟩; exact ⟨x, by omega, rfl⟩
    · rintro ⟨x, hxc, rfl⟩; exact ⟨x, by omega, rfl⟩
  have hS_ne : S_fin.Nonempty := ⟨thetaSun t (c : ℝ) 0,
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩⟩
  have hsup_eq : ThetaSun t c = S_fin.max' hS_ne := by
    unfold ThetaSun
    rw [hS_eq]
    exact le_antisymm
      (csSup_le (Finset.coe_nonempty.mpr hS_ne) (fun r hr => Finset.le_max' S_fin r hr))
      (le_csSup S_fin.bddAbove (Finset.max'_mem S_fin hS_ne))
  have hle_all : ∀ x : ℕ, x ≤ c → thetaSun t (c : ℝ) (x : ℝ) ≤ ThetaSun t c := by
    intro x hxc
    rw [hsup_eq]
    exact Finset.le_max' S_fin _ (Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr (by omega), rfl⟩)
  have hX_ne : (XSun t c).Nonempty := by
    rcases Finset.mem_image.mp (Finset.max'_mem S_fin hS_ne) with ⟨x, hxr, hxEq⟩
    have hxlt : x < c + 1 := Finset.mem_range.mp hxr
    exact ⟨x, by omega, by rw [hsup_eq, hxEq]⟩
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hTh_gt : (c : ℝ) < ThetaSun t c := by
    have h1 : (c : ℝ) < thetaSun t (c : ℝ) (1 : ℝ) :=
      thetaSun_gt_c ht (by norm_num) (by exact_mod_cast (by omega : 1 < c))
    have h2 : thetaSun t (c : ℝ) ((1 : ℕ) : ℝ) ≤ ThetaSun t c := hle_all 1 (by omega)
    rw [Nat.cast_one] at h2
    exact lt_of_lt_of_le h1 h2
  have hTh_le : ThetaSun t c ≤ ThetaSunReal t (c : ℝ) := by
    rcases hX_ne with ⟨x, hxc, hxEq⟩
    rw [← hxEq]
    exact (lemma_VII_4_real ht hc_pos (Nat.cast_nonneg x) (by exact_mod_cast hxc)).2.1
  have hX_bounds : ∀ x ∈ XSun t c, 1 ≤ x ∧ x ≤ c - 1 := by
    intro x ⟨hxc, hxEq⟩
    have hne0 : x ≠ 0 := by
      rintro rfl
      have := thetaSun_zero (by omega : 1 ≤ t) hc_pos
      simp only [Nat.cast_zero] at hxEq
      linarith
    have hnec : x ≠ c := by
      rintro rfl
      have := thetaSun_self (t := t) hc_pos
      linarith
    omega
  exact ⟨hX_ne, hTh_gt, hTh_le, hle_all, hX_bounds⟩

theorem lemma_VII_4_int {t c : ℕ} (ht : 2 ≤ t) (hc : 2 ≤ c) {x : ℕ} (hxc : x ≤ c) :
    (x : ℝ) * (ThetaSun t c)⁻¹ ≤ (1 - ((c : ℝ) - (x : ℝ)) * (ThetaSun t c)⁻¹) ^ t ∧
    (∀ z : ℝ, 0 < z → z < (ThetaSun t c)⁻¹ → (x : ℝ) * z < (1 - ((c : ℝ) - (x : ℝ)) * z) ^ t) := by
  rcases ThetaSun_spec ht hc with ⟨_, hTh_gt, _, hle_all, _⟩
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hTh_pos : 0 < ThetaSun t c := lt_trans hc_pos hTh_gt
  have hth_le : thetaSun t (c : ℝ) (x : ℝ) ≤ ThetaSun t c := hle_all x hxc
  rcases sunflowerPoly_root_spec (t := t) (by omega) hc_pos (Nat.cast_nonneg x)
    (by exact_mod_cast hxc) with ⟨hρ_pos, hρ_zero, hlt_pos, _⟩
  have hρ_ge : (ThetaSun t c)⁻¹ ≤ smallestPosRoot (sunflowerPoly t (c : ℝ) (x : ℝ)) := by
    have hth_pos : 0 < thetaSun t (c : ℝ) (x : ℝ) := inv_pos.mpr hρ_pos
    have := inv_anti₀ hth_pos hth_le
    simpa [thetaSun, growthRate] using this
  have hstrict : ∀ z : ℝ, 0 < z → z < (ThetaSun t c)⁻¹ →
      (x : ℝ) * z < (1 - ((c : ℝ) - (x : ℝ)) * z) ^ t := by
    intro z hz0 hzz
    have := hlt_pos z (le_of_lt hz0) (lt_of_lt_of_le hzz hρ_ge)
    unfold sunflowerPoly at this
    linarith
  have hnon_strict : (x : ℝ) * (ThetaSun t c)⁻¹ ≤
      (1 - ((c : ℝ) - (x : ℝ)) * (ThetaSun t c)⁻¹) ^ t := by
    rcases eq_or_lt_of_le hρ_ge with heq | hlt
    · rw [heq]
      have h2 : (1 - ((c : ℝ) - (x : ℝ)) * smallestPosRoot (sunflowerPoly t (c : ℝ) (x : ℝ))) ^ t -
          (x : ℝ) * smallestPosRoot (sunflowerPoly t (c : ℝ) (x : ℝ)) = 0 := hρ_zero
      linarith
    · have := hlt_pos (ThetaSun t c)⁻¹ (le_of_lt (inv_pos.mpr hTh_pos)) hlt
      unfold sunflowerPoly at this
      linarith
  exact ⟨hnon_strict, hstrict⟩

/-! ### 6. Uniform Sunflower Realization, AM-GM, `Lemmas D.1–D.2`, and `foundationSpec` -/

theorem sigPoly_uniformSunflower {t c x : ℕ} (ht : 2 ≤ t) (hxc : x ≤ c)
    (W : WeightProfile t c) (hsun : isUniformSunflowerWeight W x) (z : ℝ) :
    sigPoly (fun J => (W.w J : ℝ)) z = sunflowerPoly t (c : ℝ) (x : ℝ) z := by
  rcases hsun with ⟨huniv, hpriv, hzero⟩
  unfold sigPoly sigPolyOn sunflowerPoly
  have hsplit : ∑ ℱ ∈ disjointFamiliesOn (Finset.univ : Finset (Fin t)),
        ∏ J ∈ ℱ, (-(W.w J : ℝ) * z) =
      (∑ ℱ ∈ (disjointFamiliesOn (Finset.univ : Finset (Fin t))).filter
          (fun ℱ => (Finset.univ : Finset (Fin t)) ∈ ℱ), ∏ J ∈ ℱ, (-(W.w J : ℝ) * z)) +
      (∑ ℱ ∈ (disjointFamiliesOn (Finset.univ : Finset (Fin t))).filter
          (fun ℱ => (Finset.univ : Finset (Fin t)) ∉ ℱ), ∏ J ∈ ℱ, (-(W.w J : ℝ) * z)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have h1 : (disjointFamiliesOn (Finset.univ : Finset (Fin t))).filter
      (fun ℱ => (Finset.univ : Finset (Fin t)) ∈ ℱ) = {{Finset.univ}} := by
    ext ℱ
    simp only [disjointFamiliesOn, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hsub, hdisj⟩, huniv_mem⟩
      ext J
      simp only [Finset.mem_singleton]
      constructor
      · intro hJ
        by_contra hne
        have hJne : J.Nonempty := (Finset.mem_filter.mp (hsub hJ)).2
        rcases hJne with ⟨a, ha⟩
        exact Finset.disjoint_left.mp (hdisj J hJ Finset.univ huniv_mem hne) ha (Finset.mem_univ a)
      · rintro rfl; exact huniv_mem
    · rintro rfl
      refine ⟨⟨?_, ?_⟩, Finset.mem_singleton_self _⟩
      · intro J hJ
        rw [Finset.mem_singleton.mp hJ]
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), ?_⟩
        exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      · intro J₁ h1 J₂ h2 hne
        rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2] at hne
        exact absurd rfl hne
  have hterm1 : ∑ ℱ ∈ (disjointFamiliesOn (Finset.univ : Finset (Fin t))).filter
      (fun ℱ => (Finset.univ : Finset (Fin t)) ∈ ℱ), ∏ J ∈ ℱ, (-(W.w J : ℝ) * z) = -(x : ℝ) * z := by
    rw [h1, Finset.sum_singleton, Finset.prod_singleton, huniv]
  have hterm2 : ∑ ℱ ∈ (disjointFamiliesOn (Finset.univ : Finset (Fin t))).filter
      (fun ℱ => (Finset.univ : Finset (Fin t)) ∉ ℱ), ∏ J ∈ ℱ, (-(W.w J : ℝ) * z) =
      (1 - ((c : ℝ) - (x : ℝ)) * z) ^ t := by
    let singleImg : Finset (Fin t) → Finset (Finset (Fin t)) := fun S => S.image (fun j => ({j} : Finset (Fin t)))
    have hsub_single : (Finset.univ : Finset (Fin t)).powerset.image singleImg ⊆
        (disjointFamiliesOn (Finset.univ : Finset (Fin t))).filter
          (fun ℱ => (Finset.univ : Finset (Fin t)) ∉ ℱ) := by
      intro ℱ hℱ
      rcases Finset.mem_image.mp hℱ with ⟨S, _, rfl⟩
      simp only [disjointFamiliesOn, Finset.mem_filter, Finset.mem_powerset, singleImg, Finset.mem_image]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro J hJ
        rcases Finset.mem_image.mp hJ with ⟨j, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          Finset.singleton_nonempty j⟩
      · intro J₁ h1 J₂ h2 hne
        rcases Finset.mem_image.mp h1 with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨j₂, _, rfl⟩
        exact Finset.disjoint_singleton.mpr (fun h => hne (by rw [h]))
      · rintro ⟨j, _, heq⟩
        have hcard := congrArg Finset.card heq
        simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hcard
        omega
    have hsum_eq : ∑ ℱ ∈ (disjointFamiliesOn (Finset.univ : Finset (Fin t))).filter
          (fun ℱ => (Finset.univ : Finset (Fin t)) ∉ ℱ), ∏ J ∈ ℱ, (-(W.w J : ℝ) * z) =
        ∑ ℱ ∈ (Finset.univ : Finset (Fin t)).powerset.image singleImg,
          ∏ J ∈ ℱ, (-(W.w J : ℝ) * z) := by
      symm
      refine Finset.sum_subset hsub_single ?_
      intro ℱ hℱ hnot
      have hnot_all : ∃ J ∈ ℱ, J.card ≠ 1 := by
        by_contra hall
        push Not at hall
        apply hnot
        refine Finset.mem_image.mpr ⟨Finset.univ.filter (fun j : Fin t => ({j} : Finset (Fin t)) ∈ ℱ),
          Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        ext J
        simp only [singleImg, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hJ
          rcases Finset.card_eq_one.mp (hall J hJ) with ⟨j, rfl⟩
          exact ⟨j, hJ, rfl⟩
      rcases hnot_all with ⟨J, hJℱ, hJ1⟩
      have hJnu : J ≠ Finset.univ := fun heq => (Finset.mem_filter.mp hℱ).2 (heq ▸ hJℱ)
      exact Finset.prod_eq_zero hJℱ (by rw [hzero J hJ1 hJnu]; simp)
    rw [hsum_eq, Finset.sum_image]
    · have hexp : (1 - ((c : ℝ) - (x : ℝ)) * z) ^ t =
          ∏ _j : Fin t, (-(((c - x : ℕ) : ℝ) * z) + 1) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_sub hxc]
        congr 1; ring
      rw [hexp, Finset.prod_add]
      refine Finset.sum_congr rfl ?_
      intro S _
      simp only [singleImg, Finset.prod_image (fun a _ b _ h => Finset.singleton_injective h),
        Finset.prod_const_one, mul_one]
      refine Finset.prod_congr rfl ?_
      intro j _
      rw [hpriv j]; ring
    · intro S₁ _ S₂ _ heq
      ext j
      have hmem : ({j} : Finset (Fin t)) ∈ singleImg S₁ ↔ ({j} : Finset (Fin t)) ∈ singleImg S₂ := by
        rw [heq]
      simpa [singleImg] using hmem
  rw [hterm1, hterm2]
  ring

/-- Construct a concrete valid `ColoringProfile` realizing the uniform sunflower `(t, c; x)`
for `2 ≤ t`, `1 ≤ x ≤ c - 1`. -/
noncomputable def mkUniformSunflowerProfile (t c x : ℕ) :
    ColoringProfile t c (x + t * (c - x)) where
  subsets j :=
    Finset.univ.filter (fun a : Fin (x + t * (c - x)) =>
      a.val < x ∨ (x + j.val * (c - x) ≤ a.val ∧ a.val < x + (j.val + 1) * (c - x)))

theorem mkUniformSunflowerProfile_spec {t c x : ℕ} (ht : 2 ≤ t) (hx1 : 1 ≤ x) (hxc : x ≤ c - 1) :
    let P := mkUniformSunflowerProfile t c x
    P.Valid ∧ isUniformSunflowerProfile P x ∧ profileGrowthRate P = thetaSun t (c : ℝ) (x : ℝ) := by
  intro P
  have hcx_pos : 1 ≤ c - x := by omega
  have hq_ge : ∀ j : Fin t, x + (j.val + 1) * (c - x) ≤ x + t * (c - x) := fun j =>
    Nat.add_le_add_left (Nat.mul_le_mul_right (c - x) j.isLt) x
  have hA_card : (Finset.univ.filter (fun a : Fin (x + t * (c - x)) => a.val < x)).card = x := by
    have hbij : (Finset.univ : Finset (Fin x)).card =
        (Finset.univ.filter (fun a : Fin (x + t * (c - x)) => a.val < x)).card := by
      refine Finset.card_bij (fun (k : Fin x) _ => ⟨k.val, by omega⟩) ?_ ?_ ?_
      · intro k _; simp [k.isLt]
      · intro k₁ _ k₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro a ha; exact ⟨⟨a.val, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    simpa using hbij.symm
  have hB_card : ∀ j : Fin t, (Finset.univ.filter (fun a : Fin (x + t * (c - x)) =>
      x + j.val * (c - x) ≤ a.val ∧ a.val < x + (j.val + 1) * (c - x))).card = c - x := by
    intro j
    have hmul : (j.val + 1) * (c - x) = j.val * (c - x) + (c - x) := by ring
    have hbij : (Finset.univ : Finset (Fin (c - x))).card =
        (Finset.univ.filter (fun a : Fin (x + t * (c - x)) =>
          x + j.val * (c - x) ≤ a.val ∧ a.val < x + (j.val + 1) * (c - x))).card := by
      refine Finset.card_bij
        (fun (k : Fin (c - x)) _ => ⟨x + j.val * (c - x) + k.val, by
          have := hq_ge j; have := k.isLt; omega⟩) ?_ ?_ ?_
      · intro k _; have := k.isLt; simp; omega
      · intro k₁ _ k₂ _ heq
        have hval := congrArg Fin.val heq
        exact Fin.ext (by dsimp at hval; omega)
      · intro a ha
        have h1 := (Finset.mem_filter.mp ha).2
        exact ⟨⟨a.val - (x + j.val * (c - x)), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    simpa using hbij.symm
  have hpriv_loc : ∀ a : Fin (x + t * (c - x)), ¬ a.val < x →
      ∃ j : Fin t, x + j.val * (c - x) ≤ a.val ∧ a.val < x + (j.val + 1) * (c - x) := by
    intro a hge
    let qj := (a.val - x) / (c - x)
    have hqj_lt : qj < t := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; have := a.isLt; omega
    have hdiv : (c - x) * qj + (a.val - x) % (c - x) = a.val - x :=
      Nat.div_add_mod (a.val - x) (c - x)
    have hmod : (a.val - x) % (c - x) < c - x := Nat.mod_lt (a.val - x) (by omega)
    have hmul1 : qj * (c - x) = (c - x) * qj := Nat.mul_comm _ _
    have hmul2 : (qj + 1) * (c - x) = qj * (c - x) + (c - x) := by ring
    exact ⟨⟨qj, hqj_lt⟩, by dsimp; omega, by dsimp; omega⟩
  have hP_card : ∀ j : Fin t, (P.subsets j).card = c := by
    intro j
    let A := Finset.univ.filter (fun a : Fin (x + t * (c - x)) => a.val < x)
    let B := Finset.univ.filter (fun a : Fin (x + t * (c - x)) =>
      x + j.val * (c - x) ≤ a.val ∧ a.val < x + (j.val + 1) * (c - x))
    have hunion : P.subsets j = A ∪ B := by ext a; simp [P, mkUniformSunflowerProfile, A, B]
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro a ha hb
      have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2.1; omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, hA_card, hB_card j]; omega
  have hP_inj : Function.Injective P.subsets := by
    intro i j heq
    by_contra hne
    have hval_ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
    have hmuli : (i.val + 1) * (c - x) = i.val * (c - x) + (c - x) := by ring
    let a : Fin (x + t * (c - x)) := ⟨x + i.val * (c - x), by have := hq_ge i; omega⟩
    have hai : a ∈ P.subsets i := by simp [P, mkUniformSunflowerProfile, a]; omega
    have h1 := (Finset.mem_filter.mp (heq ▸ hai)).2
    rcases h1 with hlt | ⟨hlo, hhi⟩
    · dsimp [a] at hlt; omega
    · dsimp [a] at hlo hhi
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have hle : (i.val + 1) * (c - x) ≤ j.val * (c - x) := Nat.mul_le_mul_right (c - x) hlt
        omega
      · have hle : (j.val + 1) * (c - x) ≤ i.val * (c - x) := Nat.mul_le_mul_right (c - x) hgt
        omega
  have hP_cov : ∀ a : Fin (x + t * (c - x)), ∃ j : Fin t, a ∈ P.subsets j := by
    intro a
    by_cases hax : a.val < x
    · exact ⟨⟨0, by omega⟩, by simp [P, mkUniformSunflowerProfile, hax]⟩
    · rcases hpriv_loc a hax with ⟨j, hlo, hhi⟩
      exact ⟨j, by simp [P, mkUniformSunflowerProfile, hlo, hhi]⟩
  have hP_valid : P.Valid := ⟨hP_card, hP_inj, hP_cov⟩
  have hsig_core : ∀ a : Fin (x + t * (c - x)), a.val < x → symbolSig P a = Finset.univ := by
    intro a hax; ext j; simp [symbolSig, P, mkUniformSunflowerProfile, hax]
  have hsig_priv : ∀ (j : Fin t) (a : Fin (x + t * (c - x))),
      x + j.val * (c - x) ≤ a.val → a.val < x + (j.val + 1) * (c - x) → symbolSig P a = {j} := by
    intro j a hlo hhi
    ext i
    simp only [symbolSig, P, mkUniformSunflowerProfile, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton]
    constructor
    · rintro (hlt | ⟨hlo', hhi'⟩)
      · omega
      · by_contra hne
        have hval_ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · have hle : (i.val + 1) * (c - x) ≤ j.val * (c - x) := Nat.mul_le_mul_right (c - x) hlt
          omega
        · have hle : (j.val + 1) * (c - x) ≤ i.val * (c - x) := Nat.mul_le_mul_right (c - x) hgt
          omega
    · rintro rfl; exact Or.inr ⟨hlo, hhi⟩
  have hsun : isUniformSunflowerProfile P x := by
    refine ⟨?_, ?_, ?_⟩
    · unfold sigWeightNat
      have heq : Finset.univ.filter (fun a : Fin (x + t * (c - x)) => symbolSig P a = Finset.univ) =
          Finset.univ.filter (fun a : Fin (x + t * (c - x)) => a.val < x) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h; by_contra hge
          rcases hpriv_loc a hge with ⟨j, hlo, hhi⟩
          have hsp := hsig_priv j a hlo hhi; rw [h] at hsp
          have hcard := congrArg Finset.card hsp
          simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hcard; omega
        · exact hsig_core a
      rw [heq, hA_card]
    · intro j
      unfold sigWeightNat
      have heq : Finset.univ.filter (fun a : Fin (x + t * (c - x)) => symbolSig P a = {j}) =
          Finset.univ.filter (fun a : Fin (x + t * (c - x)) =>
            x + j.val * (c - x) ≤ a.val ∧ a.val < x + (j.val + 1) * (c - x)) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          by_cases hax : a.val < x
          · have h1 := hsig_core a hax; rw [h] at h1
            have hcard := congrArg Finset.card h1
            simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hcard; omega
          · rcases hpriv_loc a hax with ⟨k, hlo, hhi⟩
            have hsp := hsig_priv k a hlo hhi; rw [h] at hsp
            have hjk : j = k := Finset.singleton_injective hsp
            rw [hjk]; exact ⟨hlo, hhi⟩
        · rintro ⟨hlo, hhi⟩; exact hsig_priv j a hlo hhi
      rw [heq, hB_card j]
    · intro J hJ1 hJnu
      unfold sigWeightNat
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a _ hsig
      by_cases hax : a.val < x
      · exact hJnu (hsig.symm.trans (hsig_core a hax))
      · rcases hpriv_loc a hax with ⟨k, hlo, hhi⟩
        have hsp := hsig_priv k a hlo hhi; rw [hsig] at hsp
        exact hJ1 (by rw [hsp]; simp)
  have hrate : profileGrowthRate P = thetaSun t (c : ℝ) (x : ℝ) := by
    rw [P.profileGrowthRate_eq_weightGrowthRate hP_valid]
    unfold weightGrowthRate thetaSun growthRate smallestPosRoot
    congr 2; ext z
    have hpoly := sigPoly_uniformSunflower ht (by omega) P.toWeightProfile hsun z
    simp only [Set.mem_ofPred_eq, hpoly]
  exact ⟨hP_valid, hsun, hrate⟩

theorem ThetaSun_le_ThetaMax {t c : ℕ} (ht : 2 ≤ t) (hc : 2 ≤ c)
    (hbdd : BddAbove {r : ℝ | ∃ (q : ℕ) (P : ColoringProfile t c q), P.Valid ∧ r = profileGrowthRate P}) :
    ThetaSun t c ≤ ThetaMax t c := by
  rcases ThetaSun_spec ht hc with ⟨⟨x, hx⟩, _, _, _, hxb⟩
  rcases hxb x hx with ⟨hx1, hxc⟩
  rcases mkUniformSunflowerProfile_spec ht hx1 hxc with ⟨hPvalid, _, hPrate⟩
  rw [← hx.2, ← hPrate]
  exact le_csSup hbdd ⟨x + t * (c - x), mkUniformSunflowerProfile t c x, hPvalid, rfl⟩

theorem ThetaMax_le_of_forall_le {t c : ℕ} (ht : 2 ≤ t) (hc : 2 ≤ c) {B : ℝ}
    (hB : ∀ (q : ℕ) (P : ColoringProfile t c q), P.Valid → profileGrowthRate P ≤ B) :
    ThetaMax t c ≤ B := by
  rcases mkUniformSunflowerProfile_spec ht (x := 1) (c := c) (le_refl 1) (by omega) with ⟨hPv, _, _⟩
  exact csSup_le ⟨_, _, mkUniformSunflowerProfile t c 1, hPv, rfl⟩
    (by rintro r ⟨q, P, hP, rfl⟩; exact hB q P hP)

/-- Finite AM-GM inequality via `Real.add_one_le_exp` (`∏_{i ∈ s} a_i ≤ ((∑ a_i) / |s|)^|s|`). -/
theorem prod_le_avg_pow {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∏ i ∈ s, a i ≤ ((∑ i ∈ s, a i) / (s.card : ℝ)) ^ s.card := by
  have hsc : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  let M : ℝ := (∑ i ∈ s, a i) / (s.card : ℝ)
  have hM_nn : 0 ≤ M := div_nonneg (Finset.sum_nonneg ha) (le_of_lt hsc)
  rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
  · have hsum0 : ∑ i ∈ s, a i = 0 := by
      have : (∑ i ∈ s, a i) / (s.card : ℝ) = 0 := hM0.symm
      exact (div_eq_zero_iff.mp this).resolve_right (ne_of_gt hsc)
    rcases hs with ⟨i₀, hi₀⟩
    have ha0 : a i₀ = 0 := (Finset.sum_eq_zero_iff_of_nonneg ha).mp hsum0 i₀ hi₀
    rw [Finset.prod_eq_zero hi₀ ha0]
    exact pow_nonneg hM_nn _
  · have hstep : ∏ i ∈ s, (a i / M) ≤ ∏ i ∈ s, Real.exp (a i / M - 1) := by
      have hind : ∀ t' : Finset ι, (∀ i ∈ t', 0 ≤ a i) →
          ∏ i ∈ t', (a i / M) ≤ ∏ i ∈ t', Real.exp (a i / M - 1) := by
        intro t'
        induction t' using Finset.induction_on with
        | empty => intro _; simp
        | @insert i t'' hnot ih =>
          intro ht''
          rw [Finset.prod_insert hnot, Finset.prod_insert hnot]
          refine mul_le_mul ?_ (ih (fun k hk => ht'' k (Finset.mem_insert_of_mem hk)))
            (Finset.prod_nonneg (fun k hk => div_nonneg (ht'' k (Finset.mem_insert_of_mem hk)) (le_of_lt hMpos)))
            (le_of_lt (Real.exp_pos _))
          linarith [Real.add_one_le_exp (a i / M - 1)]
      exact hind s ha
    have hexp : ∏ i ∈ s, Real.exp (a i / M - 1) = 1 := by
      rw [← Real.exp_sum]
      have hzero : ∑ i ∈ s, (a i / M - 1) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, mul_one]
        show (∑ i ∈ s, a i) / ((∑ i ∈ s, a i) / (s.card : ℝ)) - (s.card : ℝ) = 0
        have hsum_pos : 0 < ∑ i ∈ s, a i := by
          have : M * (s.card : ℝ) = ∑ i ∈ s, a i := div_mul_cancel₀ _ (ne_of_gt hsc)
          nlinarith
        field_simp [ne_of_gt hsum_pos, ne_of_gt hsc]
        ring
      rw [hzero, Real.exp_zero]
    have hprod_div : ∏ i ∈ s, (a i / M) = (∏ i ∈ s, a i) / M ^ s.card := by
      rw [Finset.prod_div_distrib, Finset.prod_const]
    rw [hprod_div, hexp] at hstep
    exact (div_le_one (pow_pos hMpos s.card)).mp hstep

theorem amgm_one_sub_pow {b : ℕ} (hb : 2 ≤ b) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y ^ (b - 1) ≤ ((x + ((b : ℝ) - 1) * y) / (b : ℝ)) ^ b := by
  let a : Fin b → ℝ := fun i => if i.val = 0 then x else y
  let i0 : Fin b := ⟨0, by omega⟩
  have hs : (Finset.univ : Finset (Fin b)).Nonempty := ⟨i0, Finset.mem_univ _⟩
  have ha : ∀ i ∈ (Finset.univ : Finset (Fin b)), 0 ≤ a i := fun i _ => by
    by_cases h : i.val = 0 <;> simp [a, h, hx, hy]
  have h0 : a i0 = x := by simp [a, i0]
  have hcongr : ∀ i ∈ Finset.univ.erase i0, a i = y := fun i hi => by
    have hne : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
    simp [a, hne]
  have hprod : ∏ i : Fin b, a i = x * y ^ (b - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i0), h0,
      Finset.prod_congr rfl hcongr, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ i : Fin b, a i = x + ((b : ℝ) - 1) * y := by
    rw [← Finset.add_sum_erase Finset.univ a (Finset.mem_univ i0), h0,
      Finset.sum_congr rfl hcongr, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega)]
    simp
  simpa [hprod, hsum, Finset.card_univ, Fintype.card_fin] using prod_le_avg_pow Finset.univ hs a ha

/-- **`Lemma D.1`:** `ζ_t^* < (1 + ln t) / t` for all `t ≥ 2`. -/
theorem lemma_D_1_zetaStarReal_lt {t : ℕ} (ht : 2 ≤ t) :
    zetaStarReal t < (1 + Real.log (t : ℝ)) / (t : ℝ) := by
  have ht1 : (1 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 1 < t)
  have ht0 : (0 : ℝ) < (t : ℝ) := by linarith
  have htm1 : (0 : ℝ) < (t : ℝ) - 1 := by linarith
  have hlog_pos : 0 < Real.log (t : ℝ) := Real.log_pos ht1
  have hu_exp : sunU t = Real.exp (Real.log (t : ℝ) / ((t : ℝ) - 1)) := by
    unfold sunU
    rw [Real.rpow_def_of_pos ht0]
    ring_nf
  have hne : -(Real.log (t : ℝ) / ((t : ℝ) - 1)) ≠ 0 :=
    neg_ne_zero.mpr (ne_of_gt (div_pos hlog_pos htm1))
  have hexp_lt : -(Real.log (t : ℝ) / ((t : ℝ) - 1)) + 1 <
      Real.exp (-(Real.log (t : ℝ) / ((t : ℝ) - 1))) := Real.add_one_lt_exp hne
  have hinv_u : (sunU t)⁻¹ = Real.exp (-(Real.log (t : ℝ) / ((t : ℝ) - 1))) := by
    rw [hu_exp, Real.exp_neg]
  have hu_pos : 0 < sunU t := by rw [hu_exp]; exact Real.exp_pos _
  have hrewrite : zetaStarReal t = 1 - ((t : ℝ) - 1) / (t : ℝ) * (sunU t)⁻¹ := by
    unfold zetaStarReal
    field_simp [ne_of_gt ht0, ne_of_gt hu_pos]
    ring
  rw [hrewrite, hinv_u]
  have hmul := mul_lt_mul_of_pos_left hexp_lt (div_pos htm1 ht0)
  have hsimp : ((t : ℝ) - 1) / (t : ℝ) * (-(Real.log (t : ℝ) / ((t : ℝ) - 1)) + 1) =
      1 - (1 + Real.log (t : ℝ)) / (t : ℝ) := by
    field_simp [ne_of_gt ht0, ne_of_gt htm1]
    ring
  linarith

/-- **`Lemma D.2`:** `F_b(t, b, u, ζ) ≤ M_b(t, b, ζ)` for all `b ≥ 2, u ∈ [0, 1], ζ ∈ (0, 1)`. -/
theorem lemma_D_2_F_b_le_M_b {t b : ℕ} (hb : 2 ≤ b) {u ζ : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    F_b t b u ζ ≤ M_b t b ζ := by
  have hb_not1 : ¬ b ≤ 1 := by omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hden_pos : 0 < 1 - (1 - u) * ζ := by nlinarith
  unfold F_b M_b
  simp only [hb_not1, ite_false]
  by_cases hbz : (b : ℝ) * ζ ≤ 1
  · simp only [hbz, ite_true]
    have hbern : u ≤ (1 - (1 - u) * ζ) ^ b := by
      have h1 : (-2 : ℝ) ≤ -((1 - u) * ζ) := by nlinarith
      have h2 := one_add_mul_le_pow h1 b
      have h3 : (1 + -((1 - u) * ζ)) = 1 - (1 - u) * ζ := by ring
      rw [h3] at h2
      nlinarith
    have hpow_pos : 0 < (1 - (1 - u) * ζ) ^ b := pow_pos hden_pos b
    rw [div_le_div_iff₀ hpow_pos hb_pos]
    have hlhs : (t : ℝ) / (b : ℝ) * (u * ζ) * (b : ℝ) = (t : ℝ) * u * ζ := by
      field_simp [ne_of_gt hb_pos]
    rw [hlhs]
    have h4 : (t : ℝ) * u * ζ ≤ (t : ℝ) * (1 - (1 - u) * ζ) ^ b * ζ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbern ht_nn) (le_of_lt hζ0)
    linarith
  · simp only [hbz, ite_false]
    have hbm1_pos : (0 : ℝ) < (b : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      linarith
    have h1mζ_pos : 0 < 1 - ζ := sub_pos.mpr hζ1
    have ham := amgm_one_sub_pow hb (mul_nonneg hu0 (le_of_lt hζ0))
      (div_nonneg (le_of_lt h1mζ_pos) (le_of_lt hbm1_pos))
    have havg : (u * ζ + ((b : ℝ) - 1) * ((1 - ζ) / ((b : ℝ) - 1))) / (b : ℝ) =
        (1 - (1 - u) * ζ) / (b : ℝ) := by
      field_simp [ne_of_gt hbm1_pos, ne_of_gt hb_pos]
      ring
    rw [havg] at ham
    rw [div_pow (1 - (1 - u) * ζ) (b : ℝ) b] at ham
    have hpow_pos : 0 < (1 - (1 - u) * ζ) ^ b := pow_pos hden_pos b
    have hcore : u * ζ / (1 - (1 - u) * ζ) ^ b ≤
        (1 / (b : ℝ)) * (((b : ℝ) - 1) / ((b : ℝ) * (1 - ζ))) ^ (b - 1) := by
      have hfactor_pos : 0 < ((1 - ζ) / ((b : ℝ) - 1)) ^ (b - 1) :=
        pow_pos (div_pos h1mζ_pos hbm1_pos) (b - 1)
      have hb_pow_pos : 0 < (b : ℝ) ^ b := pow_pos hb_pos b
      have hmul : u * ζ * (b : ℝ) ^ b * ((1 - ζ) / ((b : ℝ) - 1)) ^ (b - 1) ≤
          (1 - (1 - u) * ζ) ^ b := by linarith [(le_div_iff₀ hb_pow_pos).mp ham]
      have hinv : (((b : ℝ) - 1) / ((b : ℝ) * (1 - ζ))) ^ (b - 1) =
          (((1 - ζ) / ((b : ℝ) - 1)) ^ (b - 1))⁻¹ / (b : ℝ) ^ (b - 1) := by
        rw [← inv_pow]
        have h1 : (((b : ℝ) - 1) / ((b : ℝ) * (1 - ζ))) =
            (((1 - ζ) / ((b : ℝ) - 1))⁻¹) / (b : ℝ) := by
          field_simp [ne_of_gt hbm1_pos, ne_of_gt hb_pos, ne_of_gt h1mζ_pos]
        rw [h1, div_pow]
      have hbb : (b : ℝ) ^ b = (b : ℝ) * (b : ℝ) ^ (b - 1) := by
        have hEq : b = (b - 1) + 1 := by omega
        calc (b : ℝ) ^ b = (b : ℝ) ^ ((b - 1) + 1) := by rw [← hEq]
          _ = (b : ℝ) * (b : ℝ) ^ (b - 1) := by rw [pow_succ, mul_comm]
      rw [hinv, div_le_iff₀ hpow_pos]
      have hbd : 0 < (b : ℝ) ^ (b - 1) := pow_pos hb_pos (b - 1)
      have hrhs_eq : 1 / (b : ℝ) * ((((1 - ζ) / ((b : ℝ) - 1)) ^ (b - 1))⁻¹ / (b : ℝ) ^ (b - 1)) *
          (1 - (1 - u) * ζ) ^ b =
          (1 - (1 - u) * ζ) ^ b / ((b : ℝ) ^ b * ((1 - ζ) / ((b : ℝ) - 1)) ^ (b - 1)) := by
        rw [hbb]; field_simp [ne_of_gt hb_pos, ne_of_gt hbd, ne_of_gt hfactor_pos]
      rw [hrhs_eq, le_div_iff₀ (mul_pos hb_pow_pos hfactor_pos)]
      linarith
    have hmul_t := mul_le_mul_of_nonneg_left hcore (div_nonneg ht_nn (le_of_lt hb_pos))
    have hL : (t : ℝ) / (b : ℝ) * (u * ζ / (1 - (1 - u) * ζ) ^ b) =
        (t : ℝ) / (b : ℝ) * (u * ζ) / (1 - (1 - u) * ζ) ^ b := by ring
    have hR : (t : ℝ) / (b : ℝ) * (1 / (b : ℝ) * (((b : ℝ) - 1) / ((b : ℝ) * (1 - ζ))) ^ (b - 1)) =
        (t : ℝ) / (b : ℝ) ^ 2 * (((b : ℝ) - 1) / ((b : ℝ) * (1 - ζ))) ^ (b - 1) := by
      field_simp [ne_of_gt hb_pos]
    linarith

/-- Full assembly of `FoundationSpec_Prop` (`ColoringChannels/Statement.lean`). -/
theorem foundationSpec : FoundationSpec_Prop := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t c q P hP z; exact lemma_V_3_indepPoly_eq_sigPoly P hP z
  · intro t ht c hc W hW; exact realWeightProfile_root_spec ht hc W hW
  · intro t c ht hc
    rcases ThetaSun_spec ht hc with ⟨_, h1, h2, _, _⟩
    exact ⟨h1, h2⟩
  · intro t c ht hc x hxc z hz0 hzz
    exact (lemma_VII_4_int ht hc hxc).2 z hz0 hzz
  · intro t ht c hc x hx0 hxc z hz0 hzz
    exact (lemma_VII_4_real ht hc hx0 hxc).2.2 z hz0 hzz
  · intro t 𝒯 y hy_nn hy_sum
    exact lemma_VII_5_disjointPartition 𝒯 y hy_nn hy_sum
  · intro t ht; exact lemma_D_1_zetaStarReal_lt ht
  · intro t b hb u ζ hu0 hu1 hζ0 hζ1
    exact lemma_D_2_F_b_le_M_b hb hu0 hu1 hζ0 hζ1

end

end ColoringChannels
