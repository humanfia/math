/-
Copyright (c) 2026 Yury G. Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury G. Kudryashov
-/
-- Adapted from: lean-pool:SardMoreira.
-- LeanPool.SardMoreira, LeanPool/SardMoreira/MainTheorem.lean.

import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Sard.ProductSections

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Sard

open scoped unitInterval NNReal Topology ENNReal Pointwise
open _root_.MeasureTheory _root_.MeasureTheory.Measure MeasureTheory.Measure _root_.Metric
open scoped _root_.MeasureTheory
open scoped Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Sard.WithRPowDist Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Sard.MeasureTheory.Measure

local notation "dim" => Module.finrank ℝ

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k p : ℕ} {α : I}

namespace Moreira2001

open scoped Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Sard.Moreira2001.Chart

theorem hausdorffMeasure_image_piProd_fst_null_of_finrank_eq
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace G] [BorelSpace G]
    [Nontrivial F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E × F → G} {s : Set (E × F)} (hf : ∀ x ∈ s, ContDiffMoreiraHolderAt k α f x) (hk : k ≠ 0)
    (hs : ∀ x ∈ s, dim (fderiv ℝ (Function.prod Prod.fst f) x).range = dim E) :
    μH[sardMoreiraBound (dim E + dim F) k α (dim E)]
      (Function.prod Prod.fst f '' s) = 0 := by
  apply hausdorffMeasure_image_piProd_fst_null_of_fderiv_comp_inr_zero hf hk
  intro x hx
  rw [← ContinuousLinearMap.coe_inj, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.coe_inr, ContinuousLinearMap.toLinearMap_zero,
    ← LinearMap.finrank_range_prod_fst_iff_comp_inr_eq_zero, ← hs x hx]
  suffices fderiv ℝ (Function.prod Prod.fst f) x = .prod (.fst ℝ E F) (fderiv ℝ f x) by
    -- TODO: introduce&use `ContinuousLinearMap.rank`/`mapRank`?
    generalize H : fderiv ℝ (Function.prod Prod.fst f) x = f'
    rw [H] at this
    subst f'
    rfl
  change fderiv ℝ (fun y : E × F => (y.1, f y)) x = _
  rw [DifferentiableAt.fderiv_prodMk (by fun_prop)]
  · change (fderiv ℝ Prod.fst x).prod (fderiv ℝ f x) =
      (ContinuousLinearMap.fst ℝ E F).prod (fderiv ℝ f x)
    rw [fderiv_fst]
  · exact hf _ hx |>.differentiableAt hk

theorem hausdorffMeasure_image_nhdsWithin_null_of_finrank_eq
    [CompleteSpace F] [MeasurableSpace F] [BorelSpace F]
    (hp_dom : p < dim E) (hk : k ≠ 0) {f : E → F} {s : Set E}
    (hf : ∀ x ∈ s, ContDiffMoreiraHolderAt k α f x)
    (hs : ∀ x ∈ s, mapRank (fderiv ℝ f x) = p) {a : E} (ha : a ∈ s) :
    ∃ t ∈ 𝓝[s] a, μH[sardMoreiraBound (dim E) k α p] (f '' t) = 0 := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by grind)
  obtain ⟨Ker, Range, Coker, eDom, eCod, hfin₁, hfin₂, hdimKer, hdimRange, haeDom, hinv,
      hcdmh, hfst⟩ :
      ∃ (Ker : Submodule ℝ E) (Range Coker : Submodule ℝ F)
        (eDom : OpenPartialHomeomorph E (Range × Ker)) (eCod : F ≃L[ℝ] (Range × Coker)),
        FiniteDimensional ℝ Ker ∧ FiniteDimensional ℝ Range ∧
        dim Ker = dim E - p ∧ dim Range = p ∧ a ∈ eDom.source ∧
        (fderiv ℝ eDom a).IsInvertible ∧
        (∀ x ∈ s, ContDiffMoreiraHolderAt k α eDom x) ∧
        (∀ x, (eDom x).1 = (eCod (f x)).1) := by
    have hker : (fderiv ℝ f a).ker.ClosedComplemented := .of_finiteDimensional _
    have hrange : (fderiv ℝ f a).range.ClosedComplemented := .of_finiteDimensional _
    use (fderiv ℝ f a).ker, (fderiv ℝ f a).range, hrange.choose.ker
    have hdf := (hf a ha).contDiffAt.hasStrictFDerivAt_fderiv (by simpa [Nat.one_le_iff_ne_zero])
    set eDom := hdf.implicitToOpenPartialHomeomorphOfComplementedKerRange _ _ hker hrange
    refine ⟨eDom,
      .equivOfRightInverse hrange.choose (Submodule.subtypeL _) hrange.choose_spec,
      inferInstance, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← (fderiv ℝ f a).finrank_range_add_finrank_ker, ← hs a ha, mapRank,
        Nat.add_sub_cancel_left]
    · exact hs a ha
    · simp [eDom]
    · let : CompleteSpace (fderiv ℝ f a).range := hrange.isClosed.completeSpace_coe
      let φ := hdf.implicitFunctionDataOfComplementedKerRange f (fderiv ℝ f a) hker hrange
      have hprod : (↑eDom : E → (fderiv ℝ f a).range × (fderiv ℝ f a).ker) = φ.prodFun := by
        rw [hdf.coe_implicitToOpenPartialHomeomorphOfComplementedKerRange hker hrange]
        funext x
        rw [ImplicitFunctionData.prodFun_apply]
        simp [φ, HasStrictFDerivAt.implicitFunctionDataOfComplementedKerRange]
      rw [hprod]
      simpa [φ, HasStrictFDerivAt.implicitFunctionDataOfComplementedKerRange_pt] using
        φ.isInvertible_fderiv_prodFun
    · intro x hx
      rw [hdf.coe_implicitToOpenPartialHomeomorphOfComplementedKerRange hker hrange]
      exact .prodMk (.comp (ContinuousLinearMap.contDiffMoreiraHolderAt _) (hf x hx) hk)
        (ContinuousLinearMap.contDiffMoreiraHolderAt _)
    · intro x
      rw [show (eDom x).fst = hrange.choose (f x) by
        exact hdf.implicitToOpenPartialHomeomorphOfComplementedKerRange_apply_fst hker hrange x]
      rfl
  have : Nontrivial Ker := by
    apply Module.nontrivial_of_finrank_pos (R := ℝ)
    grind
  set g : (Range × Ker) → Coker := fun x ↦ (eCod <| f <| eDom.symm x).2
  set t := eDom.target ∩ eDom.symm ⁻¹' {x ∈ s | (fderiv ℝ eDom x).IsInvertible}
  have hgt : ∀ x ∈ t, ContDiffMoreiraHolderAt k α g x := by
    intro x hx
    refine .comp .snd (eCod.contDiffMoreiraHolderAt.comp (.comp ?_ ?_ hk) hk) hk
    · exact hf _ hx.2.1
    · exact eDom.contDiffMoreiraHolderAt_symm hx.1 hx.2.2 (hcdmh _ hx.2.1)
  have hg_eqOn : eDom.target.EqOn (Function.prod Prod.fst g) (eCod ∘ f ∘ eDom.symm) := by
    intro x hx
    apply Prod.ext
    · change x.1 = (eCod (f (eDom.symm x))).1
      rw [← hfst, eDom.right_inv hx]
    · rfl
  have hgdim : ∀ x ∈ t, mapRank (fderiv ℝ (Function.prod Prod.fst g) x) = dim Range := by
    intro x hx
    have hd : DifferentiableAt ℝ eDom.symm x :=
      eDom.contDiffMoreiraHolderAt_symm hx.1 hx.2.2 (hcdmh _ hx.2.1) |>.differentiableAt hk
    rw [hdimRange, hg_eqOn.eventuallyEq_of_mem (eDom.open_target.mem_nhds hx.1) |>.fderiv_eq,
      fderiv_comp, eCod.fderiv, mapRank_equiv_left eCod, fderiv_comp,
      mapRank_comp_surjective, hs _ hx.2.1]
    · exact eDom.surjective_fderiv_symm hx.1 hx.2.2
    · exact hf _ hx.2.1 |>.differentiableAt hk
    · exact hd
    · exact eCod.differentiableAt
    · exact hf _ hx.2.1 |>.differentiableAt hk |>.comp _ hd
  refine ⟨eDom.symm '' t, ?_, ?_⟩
  · convert_to eDom.symm '' t ∈ Filter.map eDom.symm (𝓝[t] (eDom a))
    · rw [eDom.nhdsWithin_target_inter (eDom.mapsTo haeDom),
        eDom.symm.map_nhdsWithin_preimage_eq (eDom.mapsTo haeDom),
        Set.ofPred_and, eDom.leftInvOn haeDom, Set.ofPred_mem_eq, nhdsWithin_inter_of_mem']
      apply mem_nhdsWithin_of_mem_nhds
      exact (hcdmh _ ha).contDiffAt.eventually_isInvertible_fderiv hinv (by positivity)
    · exact Filter.image_mem_map self_mem_nhdsWithin
  · have := hausdorffMeasure_image_piProd_fst_null_of_finrank_eq hgt hk hgdim
    rw [hdimKer, hdimRange, Nat.add_sub_cancel' hp_dom.le] at this
    convert (lipschitz_hausdorff_image_null eCod.symm.lipschitzWith (by positivity) this) using 2
    rw [Set.image_image, Set.image_image]
    apply Set.EqOn.image_eq
    intro x hx
    simp only [hg_eqOn hx.1, Function.comp_apply, eCod.symm_apply_apply]

theorem hausdorffMeasure_image_null_of_finrank_eq [MeasurableSpace F] [BorelSpace F]
    [CompleteSpace F] (hp_dom : p < dim E) (hk : k ≠ 0) {f : E → F} {s : Set E}
    (hf : ∀ x ∈ s, ContDiffMoreiraHolderAt k α f x)
    (hs : ∀ x ∈ s, dim (fderiv ℝ f x).range = p) :
    μH[sardMoreiraBound (dim E) k α p] (f '' s) = 0 := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by grind)
  rw [← coe_toOuterMeasure, ← OuterMeasure.comap_apply]
  refine measure_null_of_locally_null _ fun x hx ↦ ?_
  apply hausdorffMeasure_image_nhdsWithin_null_of_finrank_eq <;> assumption

end Moreira2001

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Sard

end
