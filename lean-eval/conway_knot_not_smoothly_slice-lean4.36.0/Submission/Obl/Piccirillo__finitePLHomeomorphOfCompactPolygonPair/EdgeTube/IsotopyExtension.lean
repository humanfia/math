-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/IsotopyExtension.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.Subdivision
import Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube
import Submission.Obl.Piccirillo__productTubeOfEdgeCircle.OpenChart

open Set Metric Filter Function Topology LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

/-- Transport a compact mark along an isotopy of a compact neighborhood. Only
the moving points of the neighborhood need to stay in the prescribed region. -/
theorem transport_embedding_isotopy (H : ℝ → R3 → R3) {C T D U : Set R3}
    (cC : IsCompact C) (cT : IsCompact T) (ct : C ⊆ interior T)
    (cD : IsCompact D) (oU : IsOpen U) (du : D ⊆ U)
    (cont : ContinuousOn (uncurry H) (Icc (0 : ℝ) 1 ×ˢ T))
    (inj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (H t) T)
    (moving : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ T,
      H t x ≠ H s x → H t x ∈ D) :
    ∃ w : R3 ≃ₜ R3, SupportedIn w U ∧ ∀ x ∈ C, w (H 0 x) = H 1 x := by
  classical
  let I := Icc (0 : ℝ) 1
  let P (t s : ℝ) := ∃ w : R3 ≃ₜ R3, SupportedIn w U ∧
    ∀ x ∈ C, w (H t x) = H s x
  have trans {t s q : ℝ} (ht : P t s) (hs : P s q) : P t q := by
    obtain ⟨v,hv,ev⟩ := ht
    obtain ⟨w,hw,ew⟩ := hs
    exact ⟨v.trans w,hv.trans hw,fun x hx => (congrArg w (ev x hx)).trans (ew x hx)⟩
  have symm {t s : ℝ} (ht : P t s) : P s t := by
    obtain ⟨w,⟨K,ck,ku,off⟩,eq⟩ := ht
    exact ⟨w.symm,⟨K,ck,ku,fun x hx => w.symm_apply_eq.mpr (off hx).symm⟩,
      fun x hx => w.symm_apply_eq.mpr (eq x hx).symm⟩
  apply isPreconnected_Icc.induction₂ P _ (fun _ _ _ _ _ _ => trans) (fun _ _ _ _ => symm)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  intro t ht
  have slice (s : ℝ) (hs : s ∈ I) : ContinuousOn (H s) T :=
    cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨hs,hx⟩)
  let Y := H t '' T
  let e := Equiv.Set.imageOfInjOn (H t) T (inj t ht)
  let : CompactSpace T := isCompact_iff_compactSpace.mp cT
  have ce : Continuous e := (continuousOn_iff_continuous_domRestrict.mp (slice t ht)).subtype_mk _
  let g : T ≃ₜ Y := ce.homeoOfEquivCompactToT2
  have gg (x : T) : (g x : R3) = H t x := rfl
  have openImage := Submission.Obl.Piccirillo__productTubeOfEdgeCircle.TubeModel.open_image
    isOpen_interior ((slice t ht).mono interior_subset) ((inj t ht).mono interior_subset)
  have target : H t '' C ⊆ interior Y := (image_mono ct).trans
    (interior_maximal (image_mono interior_subset) openImage)
  have cImg : IsCompact (H t '' C) := cC.image_of_continuousOn
    ((slice t ht).mono (ct.trans interior_subset))
  obtain ⟨δ,hd,extend⟩ := Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube.small_embedding_extension
    cImg target cD oU du
  have uniform := (isCompact_Icc.prod cT).uniformContinuousOn_of_continuous cont
  obtain ⟨η,hη,near⟩ := Metric.uniformContinuousOn_iff.mp uniform δ hd
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hη)] with s hs hst
  let j (y : R3) := if hy : y ∈ Y then H s (g.symm ⟨y,hy⟩) else y
  have onY (y : Y) : j y = H s (g.symm y) := dite_eq_left y.2
  have comp (x : R3) (hx : x ∈ T) : j (H t x) = H s x := by
    rw [← gg ⟨x,hx⟩,onY,g.symm_apply_apply]
  have cj : ContinuousOn j Y := continuousOn_iff_continuous_domRestrict.mpr
    (((continuousOn_iff_continuous_domRestrict.mp (slice s hs)).comp g.symm.continuous).congr
      fun y => (onY y).symm)
  have ij : InjOn j Y := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨z,hz,rfl⟩ he
    rw [comp x hx,comp z hz] at he
    exact congrArg (H t) (inj s hs hx hz he)
  obtain ⟨w,K,cK,ku,off,agree⟩ := extend j cj ij (by
    rintro _ ⟨x,hx,rfl⟩
    rw [comp x hx]
    apply near (s,x) ⟨hs,hx⟩ (t,x) ⟨ht,hx⟩
    simpa only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] using (mem_ball.mp hst)) (by
    rintro _ ⟨x,hx,rfl⟩ moved
    rw [comp x hx] at moved ⊢
    exact ⟨moving t ht s hs x hx moved.symm,moving s hs t ht x hx moved⟩)
  exact ⟨w,⟨K,cK,ku,off⟩,fun x hx =>
    (agree (mem_image_of_mem (H t) hx)).trans (comp x (interior_subset (ct hx)))⟩

/-- It suffices to specify an isotopy of open embeddings near the mark.
The track of the mark outside its stationary open part is the only track
which has to stay inside the region of support. -/
theorem transport_marked_isotopy (H : ℝ → R3 → R3) {C O S U : Set R3}
    (cC : IsCompact C) (oO : IsOpen O) (co : C ⊆ O) (oS : IsOpen S) (oU : IsOpen U)
    (cont : ContinuousOn (uncurry H) (Icc (0 : ℝ) 1 ×ˢ O))
    (inj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (H t) O)
    (fixed : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (H t) (H 0) (O ∩ S))
    (inside : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (H t) (C \ S) U) :
    ∃ w : R3 ≃ₜ R3, SupportedIn w U ∧ ∀ x ∈ C, w (H 0 x) = H 1 x := by
  let I := Icc (0 : ℝ) 1
  obtain ⟨N,oN,hN⟩ := continuousOn_iff'.mp cont U oU
  have nsub : I ×ˢ (C \ S) ⊆ N := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    have mem : (t,x) ∈ (uncurry H) ⁻¹' U ∩ (I ×ˢ O) :=
      ⟨inside t ht hx,ht,co hx.1⟩
    exact (hN ▸ mem).1
  obtain ⟨A,B,_,oB,ia,cb,prod⟩ := generalized_tube_lemma isCompact_Icc
    (cC.diff oS) oN nsub
  have cover : C ⊆ O ∩ (B ∪ S) := by
    intro x hx
    exact ⟨co hx,or_iff_not_imp_right.mpr (fun hs => cb ⟨hx,hs⟩)⟩
  obtain ⟨T,cT,ct,tsub⟩ := exists_compact_between cC (oO.inter (oB.union oS)) cover
  let D := uncurry H '' (I ×ˢ (T \ S))
  have td : T ⊆ O := tsub.trans inter_subset_left
  have cD : IsCompact D := (isCompact_Icc.prod (cT.diff oS)).image_of_continuousOn
    (cont.mono (Set.prod_mono_right (sdiff_subset.trans td)))
  have du : D ⊆ U := by
    rintro _ ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
    have mem : (t,x) ∈ N ∩ (I ×ˢ O) :=
      ⟨prod ⟨ia ht,((tsub hx.1).2.resolve_right hx.2)⟩,ht,td hx.1⟩
    exact (hN.symm ▸ mem).1
  apply transport_embedding_isotopy H cC cT ct cD oU du (cont.mono (Set.prod_mono_right td))
    (fun t ht => (inj t ht).mono td)
  intro t ht s hs x hx moved
  have out : x ∉ S := fun mem =>
    moved ((fixed t ht ⟨td hx,mem⟩).trans (fixed s hs ⟨td hx,mem⟩).symm)
  exact ⟨(t,x),⟨ht,hx,out⟩,rfl⟩

/-- A path of local embeddings starting at the trace of an ambient chart
can be realized by a change in the chart's source. -/
theorem realize_source_isotopy (h : R3 ≃ₜ R3) (H : ℝ → R3 → R3) {C O S U : Set R3}
    (cC : IsCompact C) (oO : IsOpen O) (co : C ⊆ O) (oS : IsOpen S) (oU : IsOpen U)
    (cont : ContinuousOn (uncurry H) (Icc (0 : ℝ) 1 ×ˢ O))
    (inj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (H t) O)
    (fixed : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (H t) (H 0) (O ∩ S))
    (inside : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (H t) (C \ S) (h '' U))
    (start : EqOn (H 0) h C) :
    ∃ w : R3 ≃ₜ R3, SupportedIn w U ∧ EqOn (w.trans h) (H 1) C := by
  obtain ⟨v,⟨K,cK,ku,off⟩,eq⟩ := transport_marked_isotopy H cC oO co oS
    (h.isOpenMap U oU) cont inj fixed inside
  let w := (h.trans v).trans h.symm
  refine ⟨w,⟨h ⁻¹' K,h.isCompact_preimage.mpr cK,?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨y,hy,e⟩ := ku hx
    exact h.injective e ▸ hy
  · intro x hx
    change h.symm (v (h x)) = x
    rw [off hx,id_eq,h.symm_apply_apply]
  · intro x hx
    change h (h.symm (v (h x))) = H 1 x
    rw [h.apply_symm_apply,← start hx,eq x hx]

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
