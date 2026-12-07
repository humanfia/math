-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/ConnectedExterior.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SphereFilling
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.VertexBands

/-! Exterior connectivity for intrinsically parametrized PL balls. -/

open Set Filter Topology Geometry LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

/-- A connected frontier with a connected local exterior at every point separates
a closed region from just one exterior component. -/
theorem preconnected_exterior_of_local {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {P : Set X} (hp : IsClosed P) (hs : IsPreconnected (frontier P))
    (loc : ∀ x ∈ frontier P, ∃ V ∈ 𝓝 x, IsPreconnected (V ∩ Pᶜ)) : IsPreconnected Pᶜ := by
  intro U V hu hv hcover hnu hnv
  by_contra hdis
  let A := Pᶜ ∩ U
  let B := Pᶜ ∩ V
  have aopen : IsOpen A := hp.isOpen_compl.inter hu
  have bopen : IsOpen B := hp.isOpen_compl.inter hv
  have hd : Disjoint A B := disjoint_left.mpr fun x ha hb => hdis ⟨x,ha.1,ha.2,hb.2⟩
  have he : A ∪ B = Pᶜ := by
    ext x
    have hh := @hcover x
    simp only [A,B,mem_union,mem_inter_iff] at *
    tauto
  have fh {C D : Set X} (co' : IsOpen C) (do' : IsOpen D) (hn : Disjoint C D)
      (hc : C ∪ D = Pᶜ) : frontier C ⊆ frontier P := by
    intro x hx
    rw [frontier_eq_closure_inter_closure]
    have hcP : C ⊆ Pᶜ := subset_union_left.trans hc.subset
    refine ⟨subset_closure (by_contra fun hnp => ?_),closure_mono hcP (frontier_subset_closure hx)⟩
    rcases hc.symm.subset hnp with h|h
    · exact hx.2 (co'.interior_eq.symm ▸ h)
    · exact (closure_minimal hn.subset_compl_right do'.isClosed_compl (frontier_subset_closure hx)) h
  have fA := fh aopen bopen hd he
  have fB := fh bopen aopen hd.symm ((union_comm B A).trans he)
  have Aproper : A ≠ univ := fun h =>
    let ⟨z,hz⟩ := hnv
    disjoint_left.mp hd (h.symm.subset (mem_univ z)) hz
  obtain ⟨a,ha⟩ := nonempty_frontier_iff.mpr ⟨hnu,Aproper⟩
  have Bproper : B ≠ univ := fun h =>
    let ⟨z,hz⟩ := hnu
    disjoint_left.mp hd hz (h.symm.subset (mem_univ z))
  obtain ⟨b,hb⟩ := nonempty_frontier_iff.mpr ⟨hnv,Bproper⟩
  have hc : frontier P ⊆ closure A ∪ closure B := by
    rw [← closure_union,he]
    exact frontier_eq_closure_inter_closure (s := P) ▸ inter_subset_right
  obtain ⟨x,hx,hxA,hxB⟩ := isPreconnected_closed_iff.mp hs _ _ isClosed_closure isClosed_closure hc
    ⟨a,fA ha,frontier_subset_closure ha⟩ ⟨b,fB hb,frontier_subset_closure hb⟩
  obtain ⟨W,hw,hW⟩ := loc x hx
  obtain ⟨a,hwA,hA⟩ := mem_closure_iff_nhds.mp hxA _ hw
  obtain ⟨b,hwB,hB⟩ := mem_closure_iff_nhds.mp hxB _ hw
  obtain ⟨y,hy,hyU,hyV⟩ := hW U V hu hv (inter_subset_right.trans hcover)
    ⟨a,⟨hwA,hA.1⟩,hA.2⟩ ⟨b,⟨hwB,hB.1⟩,hB.2⟩
  exact hdis ⟨y,hy.2,hyU,hyV⟩

theorem patch_exterior {P : Set R3} (T : Patch P) {x : R3} (hx : 0 < T.height x)
    {U : Set R3} (hU : U ∈ 𝓝 x) : ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ Pᶜ) := by
  let r := T.radius
  let box := (Ioo (-r) r ×ˢ Ioo (-r) r) ×ˢ Ioo (-r) (2*r)
  have hbox : box = patchBox T.radius := by
    ext z
    simp only [box,patchBox,mem_ofPred_eq,mem_prod,mem_Ioo,abs_lt,r]
    tauto
  let V := T.coord ⁻¹' box
  have ho : IsOpen V := ((isOpen_Ioo.prod isOpen_Ioo).prod isOpen_Ioo).preimage T.coord.continuous
  have hh : max (max |(T.coord x).1.1| |(T.coord x).1.2|) |(T.coord x).2| < r := by
    change 0 < max 0 (r - _) at hx
    exact sub_pos.mp ((lt_max_iff.mp hx).resolve_left (lt_irrefl _))
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := (max_lt_iff.mp hh).imp_left max_lt_iff.mp
  have hv : x ∈ V := ⟨⟨abs_lt.mp h₁,abs_lt.mp h₂⟩,(abs_lt.mp h₃).1,
    lt_trans (abs_lt.mp h₃).2 (by linarith [T.pos])⟩
  have nU : T.coord.symm ⁻¹' U ∈ 𝓝 (T.coord x) :=
    T.coord.symm.continuous.continuousAt (by simpa only [T.coord.symm_apply_apply] using hU)
  have nbox : box ∈ 𝓝 (T.coord x) := ((isOpen_Ioo.prod isOpen_Ioo).prod isOpen_Ioo).mem_nhds hv
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem nbox nU)
  let W := Metric.ball (T.coord x) s
  let low := W ∩ ((Prod.snd : Coordinates → ℝ) ⁻¹' Iio 0)
  have hlow : Convex ℝ low := (convex_ball _ _).inter
    ((convex_Iio (0:ℝ)).affine_preimage (AffineMap.snd : Coordinates →ᵃ[ℝ] ℝ))
  have eq : T.coord ⁻¹' W ∩ Pᶜ = T.coord.symm '' low := by
    ext y
    rw [T.coord.symm.image_eq_preimage_symm]
    change (T.coord y ∈ W ∧ y ∉ P) ↔ T.coord y ∈ W ∧ (T.coord y).2 < 0
    apply and_congr_right
    intro hb
    have ht := T.half (T.coord y) (hbox ▸ (hsub hb).1)
    rw [T.coord.symm_apply_apply] at ht
    exact not_congr ht |>.trans not_le
  refine ⟨T.coord ⁻¹' W,T.coord.continuous.continuousAt (Metric.ball_mem_nhds _ hs),fun y hy => ?_,
    eq ▸ hlow.isPreconnected.image _ T.coord.symm.continuous.continuousOn⟩
  simpa only [mem_preimage,T.coord.symm_apply_apply] using (hsub hy).2

/-- The unbounded exterior of an embedded intrinsic PL ball is connected, without
requiring an ambient extension of its chart. -/
theorem preconnected_ball_exterior {P : Set R3} (b : AffineBasis (Fin 4) ℝ R3)
    (d : solid b ≃ₜ P) (hd : ChartFormulas d) : IsPreconnected Pᶜ := by
  obtain ⟨hc,hr,hat,K,hK,hs⟩ := intrinsic_ball_boundary b d (solid_formulas_iff.mp hd)
  have ht := (finite_range b).isCompact_convexHull ℝ
  let e := onFrontier ht.isClosed hc.isClosed d
  have model : Slicing.Marked b (frontier (solid b)) :=
    ⟨Homeomorph.refl _,.of_ambient Formulas.id (fun _ => rfl)⟩
  let _ : ConnectedSpace (frontier (solid b)) := isConnected_iff_connectedSpace.mp model.connected
  have hf : IsConnected (frontier P) := isConnected_iff_connectedSpace.mpr
    (e.surjective.connectedSpace e.continuous)
  apply preconnected_exterior_of_local hc.isClosed hf.isPreconnected
  intro x hx
  obtain ⟨T,hT⟩ := patch_of_planeGerm hr hx (frontier_planeGerm P K hr hat hK hs x hx)
  obtain ⟨V,hV,_,hc⟩ := patch_exterior T hT (univ_mem (f := 𝓝 x))
  exact ⟨V,hV,hc⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
