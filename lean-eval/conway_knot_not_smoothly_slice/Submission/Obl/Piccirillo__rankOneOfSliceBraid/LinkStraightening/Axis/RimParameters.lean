-- Adapted from this LOT tree, o154/6b16d33 at 6b16d33, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/RimParameters.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SquareClock
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.TileSides

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SquareClock

open Set Filter Metric
open scoped Topology
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies

private theorem complete_arc {J : Set Plane} (j : IsJordanCurve J) (f : ℝ → Plane)
    (cf : ContinuousOn f unitInterval) (fi : InjOn f unitInterval) (sf : f '' unitInterval ⊆ J) :
    ∃ h : ℝ → Plane, IsLoop h ∧ h '' unitInterval = J ∧
      ∀ t ∈ unitInterval, h (t/2) = f t := by
  let A := f '' unitInterval
  have a : IsArcBetween A (f 0) (f 1) := ⟨f,cf,fi,rfl,rfl,rfl⟩
  obtain ⟨B,pair⟩ := TileExchange.complement_arc j a sf
  obtain ⟨g,cg,ig,img,first,last⟩ := pair.snd.reverse
  have meet (z) (hf : z ∈ f '' unitInterval) (hg : z ∈ g '' unitInterval) : z=f 0 ∨ z=f 1 := by
    have mem : z ∈ A ∩ B := ⟨hf,img ▸ hg⟩
    simpa only [mem_insert_iff,mem_singleton_iff] using pair.inter_eq.subset mem
  refine ⟨concatenate f g,IsLoop.concatenate cf fi cg ig first.symm last meet,?_,?_⟩
  · rw [image_concatenate first.symm,img]
    exact pair.union_eq
  · intro t ht
    rw [concatenate_of_le (by linarith [ht.2] : t/2 ≤ 1/2),show 2*(t/2)=t by ring]

/-- Match the full specified parametrizations of two arcs on a Jordan
curve by a homeomorphism of the whole curve. -/
theorem match_jordan_parameters {J : Set Plane} (j : IsJordanCurve J) (f g : ℝ → Plane)
    (cf : ContinuousOn f unitInterval) (fi : InjOn f unitInterval) (sf : f '' unitInterval ⊆ J)
    (cg : ContinuousOn g unitInterval) (gi : InjOn g unitInterval) (sg : g '' unitInterval ⊆ J) :
    ∃ e : J ≃ₜ J, ∀ t (ht : t ∈ unitInterval),
      (e ⟨f t,sf (mem_image_of_mem f ht)⟩ : Plane) = g t := by
  obtain ⟨F,hF,imF,eqF⟩ := complete_arc j f cf fi sf
  obtain ⟨G,hG,imG,eqG⟩ := complete_arc j g cg gi sg
  obtain ⟨e,act⟩ := hF.exists_homeomorph hG
  let E := (Homeomorph.setCongr imF.symm).trans (e.trans (Homeomorph.setCongr imG))
  refine ⟨E,fun t ht => ?_⟩
  have half : t/2 ∈ unitInterval := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have same : (⟨f t,sf (mem_image_of_mem f ht)⟩ : J) =
      ⟨F (t/2),imF ▸ mem_image_of_mem F half⟩ := Subtype.ext (eqF t ht).symm
  rw [same]
  exact (act _ half).trans (eqG t ht)

noncomputable def planeChart : V ≃ₜ Plane := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toHomeomorph

private theorem in_square (x : V) : x ∈ Rim ↔ planeChart x ∈ modelCurve := by
  rw [mem_sphere_zero_iff_norm,square_norm]
  rfl

/-- Every parametrized embedded interval in the rim can be carried to
any other, including its chosen direction and its clock. -/
theorem match_rim_parameters (f g : ℝ → V)
    (cf : ContinuousOn f unitInterval) (fi : InjOn f unitInterval) (sf : MapsTo f unitInterval Rim)
    (cg : ContinuousOn g unitInterval) (gi : InjOn g unitInterval) (sg : MapsTo g unitInterval Rim) :
    ∃ e : Rim ≃ₜ Rim, ∀ t (ht : t ∈ unitInterval), (e ⟨f t,sf ht⟩ : V) = g t := by
  let D : Rim ≃ₜ modelCurve := planeChart.subtype in_square
  obtain ⟨e,act⟩ := match_jordan_parameters isJordanCurve_modelCurve (planeChart ∘ f) (planeChart ∘ g)
    (planeChart.continuous.comp_continuousOn cf) (planeChart.injective.comp_injOn fi)
    (by rintro _ ⟨t,ht,rfl⟩; exact (in_square _).mp (sf ht))
    (planeChart.continuous.comp_continuousOn cg) (planeChart.injective.comp_injOn gi)
    (by rintro _ ⟨t,ht,rfl⟩; exact (in_square _).mp (sg ht))
  refine ⟨(D.trans e).trans D.symm,fun t ht => ?_⟩
  apply planeChart.injective
  change planeChart (planeChart.symm _) = _
  rw [planeChart.apply_symm_apply]
  exact act t ht

/-- At an interior parameter the image of a simple arc is a neighborhood
relative to the square rim. -/
theorem near_in_arc (f : ℝ → V) (cf : ContinuousOn f unitInterval)
    (fi : InjOn f unitInterval) (sf : MapsTo f unitInterval Rim) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ z in 𝓝 (⟨f t,sf (Ioo_subset_Icc_self ht)⟩ : Rim), z.val ∈ f '' unitInterval := by
  let g := planeChart ∘ f
  have ig := planeChart.injective.comp_injOn fi
  have arc : IsArcBetween (g '' unitInterval) (g 0) (g 1) :=
    ⟨g,planeChart.continuous.comp_continuousOn cf,ig,rfl,rfl,rfl⟩
  have inc : g '' unitInterval ⊆ modelCurve := by
    rintro _ ⟨u,hu,rfl⟩
    exact (in_square _).mp (sf hu)
  obtain ⟨B,cut⟩ := TileExchange.complement_arc isJordanCurve_modelCurve arc inc
  have mem := mem_image_of_mem g (Ioo_subset_Icc_self ht)
  have away : g t ∉ B := by
    intro h
    rcases cut.inter_eq.subset (show g t ∈ g '' unitInterval ∩ B from ⟨mem,h⟩) with h | h
    · exact ht.1.ne' (ig (Ioo_subset_Icc_self ht) (by simp) h)
    · exact ht.2.ne (ig (Ioo_subset_Icc_self ht) (by simp) h)
  let P (z : Rim) := planeChart z.val
  have cont : Continuous P := planeChart.continuous.comp continuous_subtype_val
  filter_upwards [(cut.snd.isArc.isClosed.isOpen_compl.preimage cont).mem_nhds away] with z hz
  have zJ := (in_square z.val).mp z.property
  rw [← cut.union_eq] at zJ
  obtain ⟨u,hu,eq⟩ := zJ.resolve_right hz
  exact ⟨u,hu,planeChart.injective eq⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SquareClock
