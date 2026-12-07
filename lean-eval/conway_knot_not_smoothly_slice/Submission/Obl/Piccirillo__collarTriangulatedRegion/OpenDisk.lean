import Submission.Obl.Piccirillo__collarTriangulatedRegion.Sides
import Submission.Obl.Piccirillo__productTubeOfEdgeCircle.OpenChart

namespace Submission.Obl.Piccirillo__collarTriangulatedRegion

open Set Filter LeanEval.KnotTheory
open scoped Topology
noncomputable section

abbrev ModelPlane := EuclideanSpace ℝ (Fin 2)

/-- Planar invariance of domain follows by taking the product with a line. -/
private theorem open_image_plane {U : Set ModelPlane} (hU : IsOpen U) (f : ModelPlane → ModelPlane)
    (hc : ContinuousOn f U) (hi : InjOn f U) : IsOpen (f '' U) := by
  let e := (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := ModelPlane × ℝ) (F := R3)
    (by simp [Module.finrank_prod, ModelPlane, LeanEval.KnotTheory.R3])).toHomeomorph
  let W := U ×ˢ (univ : Set ℝ)
  let g (p : ModelPlane × ℝ) := (f p.1,p.2)
  let G (x : R3) := e (g (e.symm x))
  have hg : ContinuousOn g W :=
    (hc.comp continuous_fst.continuousOn (fun _ (h : _ ∈ W) => h.1)).prodMk continuous_snd.continuousOn
  have hG : ContinuousOn G (e '' W) :=
    e.continuous.comp_continuousOn (hg.comp e.symm.continuous.continuousOn (by
      rintro _ ⟨p,hp,rfl⟩; simpa using hp))
  have inj : InjOn G (e '' W) := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ heq
    apply congrArg e
    have he : g p = g q := by simpa [G] using e.injective heq
    exact Prod.ext (hi hp.1 hq.1 (congrArg Prod.fst he)) (show (g p).2 = (g q).2 from congrArg Prod.snd he)
  have ho := Piccirillo__productTubeOfEdgeCircle.TubeModel.open_image
    (e.isOpenMap W (hU.prod isOpen_univ)) hG inj
  let i (x : ModelPlane) := e (x, (0:ℝ))
  have heq : i ⁻¹' (G '' (e '' W)) = f '' U := by
    ext y
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,hy⟩
      exact ⟨p.1, hp.1, congrArg Prod.fst (e.injective (by simpa [G,i] using hy) : g p = (y,0))⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,⟨(x,0),⟨hx,trivial⟩,rfl⟩,by simp [G,i,g]⟩
  rw [← heq]
  exact ho.preimage (e.continuous.comp (continuous_id.prodMk continuous_const))

/-- A planar disk embedded in a charted surface is relatively open. -/
theorem open_range_disk {M : Type*} [TopologicalSpace M] [ChartedSpace ModelPlane M]
    {U : Set ModelPlane} (hU : IsOpen U) (f : U → M) (hc : Continuous f)
    (hi : Function.Injective f) : IsOpen (range f) := by
  classical
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨u,rfl⟩
  let c := chartAt ModelPlane (f u)
  have hu : f u ∈ c.source := mem_chart_source _ _
  let V := f ⁻¹' c.source
  let W := Subtype.val '' V
  have hW : IsOpen W := hU.isOpenEmbedding_subtypeVal.isOpenMap V (c.open_source.preimage hc)
  have hWU : W ⊆ U := by rintro _ ⟨v,_,rfl⟩; exact v.2
  let d (p : W) : U := ⟨p.1,hWU p.2⟩
  have hd : Continuous d := continuous_subtype_val.subtype_mk _
  have hV (p : W) : f (d p) ∈ c.source := by
    obtain ⟨v,hv,he⟩ := p.2
    have : d p = v := Subtype.ext he.symm
    exact this ▸ hv
  let g (p : ModelPlane) := if hp : p ∈ U then c (f ⟨p,hp⟩) else 0
  have hg (p : W) : g p = c (f (d p)) := dite_eq_left (hWU p.2)
  have hgcont : ContinuousOn g W := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (c.continuousOn.comp_continuous (hc.comp hd) hV).congr (fun p => (hg p).symm)
  have hginj : InjOn g W := by
    intro p hp q hq he
    rw [hg ⟨p,hp⟩,hg ⟨q,hq⟩] at he
    exact congrArg Subtype.val (hi (c.injOn (hV _) (hV _) he))
  have ho := open_image_plane hW g hgcont hginj
  have hWu : (u : ModelPlane) ∈ W := ⟨u,hu,rfl⟩
  have hh : c (f u) ∈ g '' W := ⟨u,hWu,hg ⟨u,hWu⟩⟩
  filter_upwards [c.open_source.mem_nhds hu, c.continuousAt hu (ho.mem_nhds hh)] with y hy hy'
  obtain ⟨p,hp,he⟩ := hy'
  exact ⟨d ⟨p,hp⟩,c.injOn (hV _) hy ((hg ⟨p,hp⟩).symm.trans he)⟩

/-- An ambient PL plane germ contained in a surface already gives its full germ. -/
theorem planeGerm_of_plane_subset {S : Set R3}
    [ChartedSpace ModelPlane S] {x : R3} (e : R3 ≃ₜ Coordinates)
    (he : AffineCharts e) (hx : e x = 0)
    (hsub : ∀ᶠ y in 𝓝 (0 : Coordinates), y.2 = 0 → e.symm y ∈ S) : PlaneGerm S x := by
  obtain ⟨W,hW,hw,h₀⟩ := mem_nhds_iff.mp hsub
  let a := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := ModelPlane) (F := Plane)
    (by simp [ModelPlane, Plane, Module.finrank_prod])
  let i (p : ModelPlane) : Coordinates := (a p,0)
  have hic : Continuous i := a.continuous.prodMk continuous_const
  let U := i ⁻¹' W
  have hU : IsOpen U := hw.preimage hic
  have hu : (0 : ModelPlane) ∈ U := by change (a 0,0) ∈ W; rw [map_zero]; exact h₀
  let f (p : U) : S := ⟨e.symm (i p.1),hW p.2 rfl⟩
  have hf : Continuous f := (e.symm.continuous.comp (hic.comp continuous_subtype_val)).subtype_mk _
  have hfinj : Function.Injective f := by
    intro p q heq
    have hi : i p = i q := e.symm.injective (congrArg Subtype.val heq)
    exact Subtype.ext (a.injective (congrArg Prod.fst hi))
  obtain ⟨V,hV,hVf⟩ := isOpen_induced_iff.mp (open_range_disk hU f hf hfinj)
  have hx' : e.symm 0 = x := e.symm_apply_eq.mpr hx.symm
  have hfx : (f ⟨0,hu⟩ : R3) = x := by change e.symm (a 0,0) = x; rw [map_zero]; exact hx'
  have hxV : x ∈ V := by
    rw [← hfx]
    exact (hVf.symm ▸ (mem_range_self (f := f) ⟨0,hu⟩) : f ⟨0,hu⟩ ∈ Subtype.val ⁻¹' V)
  refine ⟨e,he,hx,?_⟩
  filter_upwards [hsub, (e.symm.continuous.continuousAt (x := 0)) (hV.mem_nhds (hx' ▸ hxV))] with y hy hyV
  refine ⟨fun hS => ?_, hy⟩
  obtain ⟨u,hu'⟩ := (hVf ▸ (hyV : (⟨e.symm y,hS⟩ : S) ∈ Subtype.val ⁻¹' V) :
    (⟨e.symm y,hS⟩ : S) ∈ range f)
  have heq : i u = y := e.symm.injective (congrArg Subtype.val hu')
  exact (congrArg Prod.snd heq).symm


end
end Submission.Obl.Piccirillo__collarTriangulatedRegion
