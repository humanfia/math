import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.MatchedArc
import Mathlib.Topology.Order.IntermediateValue

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut

open Set Function
open Schoenflies (Plane IsArcBetween IsPolygonal)

theorem interval_between_levels {u v l r : ℝ} (uv : u ≤ v) (lr : l < r)
    (f : ℝ → ℝ) (cf : ContinuousOn f (Icc u v)) (low : f u ≤ l) (high : r ≤ f v) :
    ∃ s t : ℝ, s ∈ Icc u v ∧ t ∈ Icc u v ∧ s < t ∧ f s = l ∧ f t = r ∧
      ∀ z ∈ Ioo s t, f z ∈ Ioo l r := by
  let R := Icc u v ∩ f ⁻¹' Ici r
  have cr : IsCompact R := isCompact_Icc.of_isClosed_subset
    (cf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨t,minT⟩ := cr.exists_isLeast ⟨v,⟨right_mem_Icc.mpr uv,high⟩⟩
  have ht : t ∈ Icc u v := minT.1.1
  have before := Icc_subset_Icc (le_refl u) ht.2
  have top : f t = r := by
    obtain ⟨s,st,eq⟩ := intermediate_value_Icc ht.1 (cf.mono before)
      (show r ∈ Icc (f u) (f t) from ⟨low.trans lr.le,minT.1.2⟩)
    exact le_antisymm (minT.2 (show s ∈ R from ⟨before st,eq.ge⟩)) st.2 ▸ eq
  let L := Icc u t ∩ f ⁻¹' Iic l
  have cl : IsCompact L := isCompact_Icc.of_isClosed_subset
    ((cf.mono before).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨s,maxS⟩ := cl.exists_isGreatest ⟨u,⟨left_mem_Icc.mpr ht.1,low⟩⟩
  have hs : s ∈ Icc u t := maxS.1.1
  have st : s < t := lt_of_le_of_ne hs.2 (fun eq => lr.not_ge (top ▸ (eq ▸ maxS.1.2)))
  have bottom : f s = l := by
    have mid := Icc_subset_Icc hs.1 (le_refl t)
    obtain ⟨z,sz,eq⟩ := intermediate_value_Icc st.le (cf.mono (mid.trans before))
      (show l ∈ Icc (f s) (f t) from ⟨maxS.1.2,top ▸ lr.le⟩)
    exact (le_antisymm (maxS.2 (show z ∈ L from ⟨mid sz,eq.le⟩)) sz.1) ▸ eq
  refine ⟨s,t,before hs,ht,st,bottom,top,fun z hz => ⟨?_,?_⟩⟩
  · apply lt_of_not_ge
    intro small
    exact hz.1.not_ge (maxS.2 (show z ∈ L from ⟨⟨hs.1.trans hz.1.le,hz.2.le⟩,small⟩))
  · apply lt_of_not_ge
    intro big
    exact hz.2.not_ge (minT.2 (show z ∈ R from ⟨⟨hs.1.trans hz.1.le,hz.2.le.trans ht.2⟩,big⟩))

/-- A simple polygonal arc reaching from below one cap cut to above the
other contains a simple polygonal subarc touching each cut just at its
corresponding endpoint. -/
theorem trim_polygonal_crossing {C : Set Plane} {a b : Plane} (arc : IsArcBetween C a b)
    (poly : IsPolygonal C) {H : Plane → ℝ} (cont : ContinuousOn H C)
    {l r : ℝ} (lr : l < r) (low : H a ≤ l) (high : ∃ x ∈ C, r ≤ H x) :
    ∃ (S : Set Plane) (x y : Plane), S ⊆ C ∧ IsPolygonal S ∧ IsArcBetween S x y ∧
      H x = l ∧ H y = r ∧ ∀ z ∈ S, z ≠ x → z ≠ y → H z ∈ Ioo l r := by
  obtain ⟨f,cf,inj,image,f0,f1⟩ := arc
  have mapped : MapsTo f (Icc (0:ℝ) 1) C := image_subset_iff.mp image.subset
  have ch : ContinuousOn (H ∘ f) (Icc (0:ℝ) 1) := cont.comp cf mapped
  obtain ⟨z,hz,hzR⟩ := high
  obtain ⟨v,hv,rfl⟩ := image.symm.subset hz
  obtain ⟨s,t,hs,ht,st,first,last,between⟩ := interval_between_levels hv.1 lr (H ∘ f)
    (ch.mono (Icc_subset_Icc le_rfl hv.2)) (show H (f 0) ≤ l from f0 ▸ low) hzR
  have sw : s ∈ (Icc (0:ℝ) 1) := ⟨hs.1,hs.2.trans hv.2⟩
  have tw : t ∈ (Icc (0:ℝ) 1) := ⟨ht.1,ht.2.trans hv.2⟩
  let S := f '' uIcc s t
  have sub : S ⊆ C := (image_mono (Schoenflies.uIcc_subset_I sw tw)).trans image.subset
  have cut : IsArcBetween S (f s) (f t) := Schoenflies.isArcBetween_subarc_of_injOn_I cf inj sw tw st.ne
  have original : IsArcBetween C a b := ⟨f,cf,inj,image,f0,f1⟩
  have finite := Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies.IsArcBetween.isPolygonal_of_subset_arc
    cut original poly sub
  refine ⟨S,f s,f t,sub,finite,cut,first,last,?_⟩
  rintro _ ⟨u,hu,rfl⟩ nleft nright
  rw [uIcc_of_le st.le] at hu
  exact between u ⟨hu.1.lt_of_ne (fun eq => nleft (congrArg f eq.symm)),
    hu.2.lt_of_ne (fun eq => nright (congrArg f eq))⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut
