-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/BallChart.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Coning
import Submission.Obl.Piccirillo__productTubeOfEdgeCircle.OpenChart

open LeanEval.KnotTheory Set Topology
open Submission.Lib.PolyhedralPairs Submission.Lib.PolyhedralTorus

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

/-- At points of a regular closed image, an inverse formula can always be taken
from an invertible affine piece. The singular pieces cover a nowhere dense set. -/
theorem inverse_formulas {P Q : Set R3} (q : P ≃ₜ Q) (hp : IsCompact P)
    (hreg : closure (interior Q) = Q) (hq : HasAffineFormulas q P) : HasAffineFormulas q.symm Q := by
  classical
  let _ : CompactSpace P := isCompact_iff_compactSpace.mp hp
  let f := fun x : P => (q x).val
  have hc : Continuous f := continuous_subtype_val.comp q.continuous
  let piece (L : R3 →ᵃ[ℝ] R3) := f '' {x : P | f x = L x.val}
  have hclosed (L : R3 →ᵃ[ℝ] R3) : IsClosed (piece L) := ((isClosed_eq hc
      (L.continuous_of_finiteDimensional.comp continuous_subtype_val)).isCompact.image hc).isClosed
  have hsur (L : R3 →ᵃ[ℝ] R3) (h : (interior (piece L)).Nonempty) : Function.Bijective L := by
    have hsub : interior (piece L) ⊆ (L.range : Set R3) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := interior_subset hx
      exact ⟨y, hy.symm⟩
    have htop : L.range = ⊤ := top_unique ((isOpen_interior.affineSpan_eq_top h) ▸ (affineSpan_le.mpr hsub))
    have hs := L.range_eq_top_iff_surjective.mp htop
    exact ⟨L.linear_injective_iff.mp (LinearMap.injective_iff_surjective.mpr
      (L.linear_surjective_iff.mpr hs)), hs⟩
  obtain ⟨F, hF⟩ := hq
  let G := F.filter fun L : R3 →ᵃ[ℝ] R3 => Function.Bijective L
  let B := F.filter fun L : R3 →ᵃ[ℝ] R3 => ¬ Function.Bijective L
  let good := ⋃ L ∈ G, piece L
  let bad := ⋃ L ∈ B, piece L
  have hg : IsClosed good := G.finite_toSet.isClosed_biUnion (fun i _ => hclosed i)
  have hb : IsClosed bad := B.finite_toSet.isClosed_biUnion (fun i _ => hclosed i)
  have hempty : interior bad = ∅ := by
    apply hb.isNowhereDense_iff.mp
    apply IsNowhereDense.biUnion
    intro L hL
    exact (hclosed L).isNowhereDense_iff.mpr <| not_nonempty_iff_eq_empty.mp
      (fun hn => (Finset.mem_filter.mp hL).2 (hsur L hn))
  have hcover : Q ⊆ good ∪ bad := by
    intro y hy
    let z : Q := ⟨y,hy⟩
    let x := q.symm z
    obtain ⟨L, hL, he⟩ := hF x x.2
    have hm : y ∈ piece L := ⟨x, he, congrArg Subtype.val (q.apply_symm_apply z)⟩
    by_cases h : Function.Bijective L
    · exact Or.inl (mem_iUnion₂.mpr ⟨L, Finset.mem_filter.mpr ⟨hL,h⟩, hm⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨L, Finset.mem_filter.mpr ⟨hL,h⟩, hm⟩)
  have hall : Q ⊆ good := by
    have hi := interior_mono hcover
    rw [interior_union_isClosed_of_interior_empty hg hempty] at hi
    rw [← hreg]
    exact closure_minimal (hi.trans interior_subset) hg
  let eqv (i : G) := AffineEquiv.ofBijective (Finset.mem_filter.mp i.2).2
  let inv (i : G) := (eqv i).symm.toAffineMap
  refine ⟨Finset.univ.image inv, ?_⟩
  intro y hy
  obtain ⟨L, hl, x, hx, he⟩ := mem_iUnion₂.mp (hall hy)
  let i : G := ⟨L, hl⟩
  have hxy : q x = y := Subtype.ext he
  refine ⟨inv i, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
  rw [← hxy, q.symm_apply_apply]
  change x.val = (eqv i).symm (f x)
  rw [show f x = eqv i x.val from hx, AffineEquiv.symm_apply_apply]

/-- Invariance of domain takes interior points of a region to interior points of
the target, including when the homeomorphism is only given on the region. -/
theorem map_interior {P Q : Set R3} (q : P ≃ₜ Q) (x : P) (hx : x.val ∈ interior P) :
    (q x).val ∈ interior Q := by
  classical
  let f : R3 → R3 := fun z => if h : z ∈ P then (q ⟨z, h⟩).val else 0
  have he (y : P) : f y = (q y).val := dite_eq_left y.2
  have hc : ContinuousOn f P := continuousOn_iff_continuous_domRestrict.mpr <|
    (continuous_subtype_val.comp q.continuous).congr fun y => (he y).symm
  have hi : InjOn f P := by
    intro u hu v hv huv
    apply congrArg Subtype.val (q.injective (a₁ := ⟨u,hu⟩) (a₂ := ⟨v,hv⟩) (Subtype.ext ?_))
    exact (he ⟨u,hu⟩).symm.trans (huv.trans (he ⟨v,hv⟩))
  have hop := Submission.Obl.Piccirillo__productTubeOfEdgeCircle.TubeModel.open_image
    isOpen_interior (hc.mono interior_subset) (hi.mono interior_subset)
  have hsub : f '' interior P ⊆ Q := by
    rintro _ ⟨y, hy, rfl⟩
    rw [he ⟨y,interior_subset hy⟩]
    exact (q ⟨y,interior_subset hy⟩).2
  rw [← he x]
  exact interior_maximal hsub hop (mem_image_of_mem _ hx)

/-- The boundary restriction of an intrinsic homeomorphism of closed regions. -/
def onFrontier {P Q : Set R3} (hp : IsClosed P) (hq : IsClosed Q) (q : P ≃ₜ Q) :
    frontier P ≃ₜ frontier Q where
  toFun x := let z : P := ⟨x.val, hp.frontier_subset x.2⟩
    ⟨(q z).val, subset_closure (q z).2,
      fun hi => x.2.2 (by simpa only [q.symm_apply_apply] using map_interior q.symm (q z) hi)⟩
  invFun y := let z : Q := ⟨y.val, hq.frontier_subset y.2⟩
    ⟨(q.symm z).val, subset_closure (q.symm z).2,
      fun hi => y.2.2 (by simpa only [q.apply_symm_apply] using map_interior q (q.symm z) hi)⟩
  left_inv x := Subtype.ext (congrArg (fun z : P => z.val) (q.symm_apply_apply ⟨x.val, hp.frontier_subset x.2⟩))
  right_inv y := Subtype.ext (congrArg (fun z : Q => z.val) (q.apply_symm_apply ⟨y.val, hq.frontier_subset y.2⟩))
  continuous_toFun := Continuous.subtype_mk
    (continuous_subtype_val.comp (q.continuous.comp (continuous_inclusion hp.frontier_subset))) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_subtype_val.comp (q.symm.continuous.comp (continuous_inclusion hq.frontier_subset))) _

/-- An intrinsic homeomorphism carries a compact regular closed full-dimensional
region onto another regular closed region. -/
theorem compact_regular_image {P Q : Set R3} (q : P ≃ₜ Q) (hp : IsCompact P)
    (hr : closure (interior P) = P) : IsCompact Q ∧ closure (interior Q) = Q := by
  let _ : CompactSpace P := isCompact_iff_compactSpace.mp hp
  let _ : CompactSpace Q := q.compactSpace
  have hq : IsCompact Q := isCompact_iff_compactSpace.mpr inferInstance
  let S : Set P := Subtype.val ⁻¹' interior P
  have hS : Subtype.val '' S = interior P := Subtype.image_preimage_coe _ _
    |>.trans (inter_eq_right.mpr interior_subset)
  have hs (x : P) : x ∈ closure S := closure_subtype.mpr (hS.symm ▸ hr.symm ▸ x.2)
  let f (x : P) := (q x).val
  have hcont : Continuous f := continuous_subtype_val.comp q.continuous
  have hsub : f '' S ⊆ interior Q := image_subset_iff.mpr fun x hx => map_interior q x hx
  refine ⟨hq, hq.isClosed.closure_interior_subset.antisymm fun y hy => ?_⟩
  let z : Q := ⟨y,hy⟩
  have he : f (q.symm z) = y := congrArg Subtype.val (q.apply_symm_apply z)
  exact he ▸ closure_mono hsub (image_closure_subset_closure_image hcont (mem_image_of_mem f (hs _)))

/-- Mark an intrinsically parametrized PL ball with any prescribed finitely affine
frontier homeomorphism. The boundary data need only be defined on the frontier. -/
theorem mark_ball {t : Fin 4 → R3} (ht : AffineIndependent ℝ t) {Q : Set R3}
    (q : solid t ≃ₜ Q) (hq : HasAffineFormulas q (solid t)) (u : frontier (solid t) ≃ₜ frontier Q)
    (F : Finset (R3 →ᵃ[ℝ] R3)) (hF : ∀ x : frontier (solid t), ∃ L ∈ F, (u x).val = L x.val) :
    ∃ d : solid t ≃ₜ Q,
      (∀ (x : solid t) (hx : x.val ∈ frontier (solid t)), (d x).val = (u ⟨x.val,hx⟩).val) ∧
      HasAffineFormulas d (solid t) := by
  classical
  let B : AffineBasis (Fin 4) ℝ R3 := ⟨t, ht,
    ht.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [R3])⟩
  let D := solid t
  have hD : IsCompact D := (finite_range t).isCompact_convexHull ℝ
  have hc : Convex ℝ D := convex_convexHull ℝ _
  have hb : Finset.univ.centroid ℝ B ∈ interior D := B.centroid_mem_interior_convexHull
  obtain ⟨hQ,hr⟩ := compact_regular_image q hD
    ((hc.closure_interior_eq_closure_of_nonempty_interior ⟨_,hb⟩).trans hD.isClosed.closure_eq)
  obtain ⟨G, hG⟩ := inverse_formulas q hD hr hq
  let f := u.trans (onFrontier hQ.isClosed hD.isClosed q.symm)
  let comp (p : (R3 →ᵃ[ℝ] R3) × (R3 →ᵃ[ℝ] R3)) := p.1.comp p.2
  have hf (x : frontier D) : ∃ L ∈ (G ×ˢ F).image comp, (f x).val = L x.val := by
    let y : Q := ⟨(u x).val, hQ.isClosed.frontier_subset (u x).2⟩
    obtain ⟨L, hl, he⟩ := hF x
    obtain ⟨M, hm, hm'⟩ := hG y y.2
    exact ⟨M.comp L, Finset.mem_image.mpr ⟨(M,L), Finset.mem_product.mpr ⟨hm,hl⟩, rfl⟩,
      hm'.trans (congrArg M he)⟩
  obtain ⟨e, he, E, hE⟩ := cone_tetrahedron ht hD hc hb f _ hf
  obtain ⟨H, hH⟩ := hq
  refine ⟨e.trans q, ?_, (H ×ˢ E).image comp, ?_⟩
  · intro x hx
    let y := u ⟨x.val,hx⟩
    let z : Q := ⟨y.val, hQ.isClosed.frontier_subset y.2⟩
    have heq : e x = q.symm z := Subtype.ext (he x hx)
    exact (congrArg (fun v : D => (q v).val) heq).trans (congrArg Subtype.val (q.apply_symm_apply z))
  · intro x _
    obtain ⟨L, hl, hl'⟩ := hE x x.2
    obtain ⟨M, hm, hm'⟩ := hH (e x) (e x).2
    exact ⟨M.comp L, Finset.mem_image.mpr ⟨(M,L), Finset.mem_product.mpr ⟨hm,hl⟩, rfl⟩,
      hm'.trans (congrArg M hl')⟩

/-- Mark a ball chart with the frontier trace of a given ambient homeomorphism. -/
theorem fill_of_unparameterized_ball (t : Fin 4 → R3) (h : R3 ≃ₜ R3)
    (ht : AffineIndependent ℝ t)
    (hF : ∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ x ∈ frontier (solid t), ∃ L ∈ F, h x = L x)
    (q : solid t ≃ₜ (h '' solid t)) (hq : HasAffineFormulas q (solid t)) :
    ∃ d : solid t ≃ₜ (h '' solid t),
      (∀ x : solid t, x.val ∈ frontier (solid t) → (d x).val = h x) ∧
      HasAffineFormulas d (solid t) := by
  obtain ⟨F,hF⟩ := hF
  let u := (h.image (frontier (solid t))).trans (Homeomorph.setCongr (h.image_frontier (solid t)))
  exact mark_ball ht q hq u F (fun x => hF x.val x.2)

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
