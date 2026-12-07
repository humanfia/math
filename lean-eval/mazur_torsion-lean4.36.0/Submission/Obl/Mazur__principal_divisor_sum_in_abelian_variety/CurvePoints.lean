import Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety.CurveModel
namespace Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety
open AlgebraicGeometry CategoryTheory TopologicalSpace Order
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
theorem smooth_curve_coheight_le_one {k : Type u} [Field k] [PerfectField k]
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (s : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 s] (y : Y) :
    coheight y ≤ 1 := by
  have hv := Submission.Lib.SmoothCurveExtension.valuationRing_stalk_of_smooth_curve s y
  have : IsDedekindDomain (Y.presheaf.stalk y) :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain _).out 2 3).mp hv
  have h := (Ring.krullDimLE_iff.mp inferInstance : ringKrullDim (Y.presheaf.stalk y) ≤ (1 : ℕ))
  simpa [ringKrullDim_stalk_eq_coheight] using h
private lemma coheight_one_of_ne_generic {Y : Scheme} [IsIntegral Y]
    (hY : ∀ y : Y, coheight y ≤ 1) (y : Y) (hy : y ≠ genericPoint Y) :
    coheight y = 1 := by
  let : PartialOrder Y := specializationOrder Y
  exact le_antisymm (hY y)
      (Order.one_le_iff_pos.mpr (coheight_pos_of_lt_top (lt_of_le_of_ne (show y ≤ genericPoint Y from genericPoint_specializes y) hy)))
private lemma closed_point_of_ne_generic {Y : Scheme} [IsIntegral Y]
    (hY : ∀ y : Y, coheight y ≤ 1) (y : Y) (hy : y ≠ genericPoint Y) :
    IsClosed ({y} : Set Y) := by
  let : PartialOrder Y := specializationOrder Y
  apply closure_subset_iff_isClosed.mp
  intro z hz
  have hzy : z ≤ y := specializes_iff_mem_closure.mpr hz
  change z = y
  by_contra hn
  have h := (coheight_add_one_le (lt_of_le_of_ne hzy hn)).trans (hY z)
  rw [coheight_one_of_ne_generic hY y hy] at h
  norm_num at h
/-- A closed morphism of finite type from a Noetherian integral curve, whose
generic image is not closed, has finite fibers. -/
theorem locallyQuasiFinite_of_curve {W V : Scheme} [IsIntegral W] [NoetherianSpace W]
    (r : W ⟶ V) [LocallyOfFiniteType r] (hr : IsClosedMap r)
    (hW : ∀ w : W, coheight w ≤ 1)
    (hg : ¬ IsClosed ({r (genericPoint W)} : Set V)) : LocallyQuasiFinite r := by
  apply LocallyQuasiFinite.of_finite_preimage_singleton
  intro y
  by_cases hy : IsClosed ({y} : Set V)
  · let D := r ⁻¹' ({y} : Set V)
    have hD : IsClosed D := hy.preimage r.continuous
    have hn : genericPoint W ∉ D := fun h => hg (by rwa [show r (genericPoint W) = y from h])
    have : QuasiSober D := hD.isClosedEmbedding_subtypeVal.quasiSober
    have hn' : closure D ≠ Set.univ := by
      rw [hD.closure_eq]
      exact fun he => hn (he ▸ Set.mem_univ _)
    exact (NoetherianSpace.finite_coheight_one_of_closure_ne_univ hn').subset fun w hw =>
      ⟨hw, coheight_one_of_ne_generic hW w (fun h => hn (h ▸ hw))⟩
  · refine (Set.finite_singleton (genericPoint W)).subset fun w hw => ?_
    by_contra hn
    have h := hr _ (closed_point_of_ne_generic hW w hn)
    rw [Set.image_singleton, show r w = y from hw] at h
    exact hy h
end
end Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety
