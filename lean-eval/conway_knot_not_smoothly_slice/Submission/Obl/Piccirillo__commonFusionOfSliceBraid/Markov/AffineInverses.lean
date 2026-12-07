-- Adapted from this LOT tree, o088/x0191, 61637cd, Submission/Obl/Piccirillo__plApproximationOnOpenSet/AffineInverse.lean.
import Mathlib

open Set Filter Topology

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- An affine map injective on a set with interior is injective on its entire domain. -/
theorem affine_injective_of_interior {S : Set V} (L : V →ᵃ[ℝ] W)
    (hi : InjOn L S) (hn : (interior S).Nonempty) : Function.Injective L := by
  obtain ⟨x,hx⟩ := hn
  apply L.linear_injective_iff.mp
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  have hc : Continuous (fun t : ℝ => t • v + x) := (continuous_id.smul continuous_const).add continuous_const
  have hn : ∀ᶠ t : ℝ in 𝓝 0, t • v + x ∈ S := by
    apply (hc.tendsto 0).eventually
    simpa using mem_interior_iff_mem_nhds.mp hx
  obtain ⟨t,ht,hv'⟩ := hn.exists_gt
  have he : L (t • v + x) = L x := by
    simpa [hv] using L.map_vadd x (t • v)
  have hz : t • v = 0 := add_right_cancel ((hi hv' (interior_subset hx) he).trans (zero_add x).symm)
  exact (smul_eq_zero.mp hz).resolve_left ht.ne'

private noncomputable def affineLeftInverse (L : V →ᵃ[ℝ] W) : W →ᵃ[ℝ] V :=
  L.linear.leftInverse.toAffineMap.comp (AffineMap.id ℝ W - AffineMap.const ℝ W (L 0))

private theorem affineLeftInverse_apply (L : V →ᵃ[ℝ] W) (hi : Function.Injective L) (x : V) :
    affineLeftInverse L (L x) = x := by
  change L.linear.leftInverse (L x - L 0) = x
  have he : L.linear x = L x - L 0 := by simpa using L.linear_apply_vsub x 0
  rw [← he, LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (L.linear_injective_iff.mpr hi))]

/-- Inverse formulas also exist for an embedded planar disk in three-space.
Only the source needs dense interior in its own model vector space. -/
theorem inverse_formulas_of_closed_source [FiniteDimensional ℝ V] {P : Set V} {Q : Set W}
    (q : P ≃ₜ Q) (hp : IsClosed P) (hr : closure (interior P) = P)
    (F : Finset (V →ᵃ[ℝ] W)) (hf : ∀ x : P, ∃ L ∈ F, (q x).val = L x.val) :
    ∃ G : Finset (W →ᵃ[ℝ] V), ∀ y : Q, ∃ M ∈ G, (q.symm y).val = M y.val := by
  classical
  let S (L : V →ᵃ[ℝ] W) := Subtype.val '' {x : P | (q x).val = L x.val}
  have hclosed (L : V →ᵃ[ℝ] W) : IsClosed (S L) := hp.isClosedEmbedding_subtypeVal.isClosedMap _
    (isClosed_eq (continuous_subtype_val.comp q.continuous)
      (L.continuous_of_finiteDimensional.comp continuous_subtype_val))
  have hinj (L : V →ᵃ[ℝ] W) : InjOn L (S L) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    exact congrArg Subtype.val (q.injective (Subtype.ext (hx.trans (he.trans hy.symm))))
  let good := F.filter fun L : V →ᵃ[ℝ] W => Function.Injective L
  let bad := F.filter fun L : V →ᵃ[ℝ] W => ¬ Function.Injective L
  let A := ⋃ L ∈ good, S L
  let B := ⋃ L ∈ bad, S L
  have ha : IsClosed A := good.finite_toSet.isClosed_biUnion fun i _ => hclosed i
  have hb : IsClosed B := bad.finite_toSet.isClosed_biUnion fun i _ => hclosed i
  have hempty : interior B = ∅ := by
    apply hb.isNowhereDense_iff.mp
    apply IsNowhereDense.biUnion
    intro L hL
    exact (hclosed L).isNowhereDense_iff.mpr <| not_nonempty_iff_eq_empty.mp
      (fun hn => (Finset.mem_filter.mp hL).2 (affine_injective_of_interior L (hinj L) hn))
  have hcover : P ⊆ A ∪ B := by
    intro x hx
    obtain ⟨L,hL,he⟩ := hf ⟨x,hx⟩
    have hm : x ∈ S L := ⟨⟨x,hx⟩,he,rfl⟩
    by_cases hi : Function.Injective L
    · exact Or.inl (mem_iUnion₂.mpr ⟨L,Finset.mem_filter.mpr ⟨hL,hi⟩,hm⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨L,Finset.mem_filter.mpr ⟨hL,hi⟩,hm⟩)
  have hall : P ⊆ A := by
    have hi := interior_mono hcover
    rw [interior_union_isClosed_of_interior_empty ha hempty] at hi
    rw [← hr]
    exact closure_minimal (hi.trans interior_subset) ha
  refine ⟨good.image affineLeftInverse, fun y => ?_⟩
  obtain ⟨L,hL,x,hx,he⟩ := mem_iUnion₂.mp (hall (q.symm y).2)
  have hxy : x = q.symm y := Subtype.ext he
  have hval : y.val = L (q.symm y).val := by
    subst x
    change (q (q.symm y)).val = _ at hx
    simpa only [q.apply_symm_apply] using hx
  exact ⟨_,Finset.mem_image_of_mem _ hL, (affineLeftInverse_apply L (Finset.mem_filter.mp hL).2 _).symm.trans (congrArg _ hval.symm)⟩

theorem inverse_formulas_of_regular_source [FiniteDimensional ℝ V] {P : Set V} {Q : Set W}
    (q : P ≃ₜ Q) (hp : IsCompact P) (hr : closure (interior P) = P)
    (F : Finset (V →ᵃ[ℝ] W)) (hf : ∀ x : P, ∃ L ∈ F, (q x).val = L x.val) :
    ∃ G : Finset (W →ᵃ[ℝ] V), ∀ y : Q, ∃ M ∈ G, (q.symm y).val = M y.val :=
  inverse_formulas_of_closed_source q hp.isClosed hr F hf

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
