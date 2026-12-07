import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.AffineSelection

open Set Function LeanEval.KnotTheory Submission.Lib.PolygonalMoves

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- The tetrahedral definition is equivalent to compact support and pointwise
selection among finitely many affine maps. -/
theorem finitePL_iff_formulas (h : R3 ≃ₜ R3) :
    FinitePL h ↔ (∃ K : Set R3, IsCompact K ∧ EqOn h id Kᶜ) ∧
      ∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ x, ∃ A ∈ F, h x = A x := by
  classical
  constructor
  · rintro ⟨T, hT, hoff⟩
    let K := ⋃ t ∈ T, solid t
    have hext : EqOn h id Kᶜ := fun x hx => hoff x (fun t ht h => hx (mem_iUnion₂_of_mem ht h))
    refine ⟨⟨K, T.finite_toSet.isCompact_biUnion (fun t _ => (finite_range t).isCompact_convexHull ℝ),
      hext⟩, ?_⟩
    choose A hA using fun t : T => (hT t.val t.property).2
    refine ⟨insert (AffineMap.id ℝ R3) (Finset.univ.image A), fun x => ?_⟩
    by_cases hx : x ∈ K
    · obtain ⟨t, ht, hx⟩ := mem_iUnion₂.mp hx
      exact ⟨A ⟨t,ht⟩, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)), hA _ hx⟩
    · exact ⟨_, Finset.mem_insert_self .., hext hx⟩
  · rintro ⟨⟨K,hK,hoff⟩, F, hF⟩
    obtain ⟨b, hb⟩ := exists_enclosing_tetrahedron hK.isBounded
    obtain ⟨T,hU,hT⟩ := affineCoverOn_of_finite_formulas b h h.continuous.continuousOn F (fun x _ => hF x)
    refine ⟨T, hT, fun x hx => hoff (fun hxK => ?_)⟩
    have hxb := interior_subset (hb hxK)
    rw [← hU] at hxb
    obtain ⟨t,ht,hxt⟩ := mem_iUnion₂.mp hxb
    exact hx t ht hxt

theorem finitePL_id : FinitePL (Homeomorph.refl R3) :=
  ⟨∅, by simp, fun _ _ => rfl⟩

/-- Composition preserves the actual compactly supported tetrahedral predicate. -/
theorem finitePL_trans {f g : R3 ≃ₜ R3} (hf : FinitePL f) (hg : FinitePL g) :
    FinitePL (f.trans g) := by
  classical
  obtain ⟨⟨K,hK,hoff⟩, F, hF⟩ := (finitePL_iff_formulas f).mp hf
  obtain ⟨⟨J,hJ,hgoff⟩, G, hG⟩ := (finitePL_iff_formulas g).mp hg
  refine (finitePL_iff_formulas _).mpr ⟨⟨K ∪ J, hK.union hJ, ?_⟩,
    (G ×ˢ F).image (fun p => p.1.comp p.2), ?_⟩
  · intro x hx
    change g (f x) = x
    rw [hoff (fun h => hx (Or.inl h))]
    exact hgoff (fun h => hx (Or.inr h))
  · intro x
    obtain ⟨A,hA,he⟩ := hF x
    obtain ⟨B,hB,hg'⟩ := hG (f x)
    exact ⟨B.comp A, Finset.mem_image_of_mem _ (Finset.mk_mem_product hB hA),
      hg'.trans (congrArg B he)⟩

/-- Agreement with a homeomorphism on a solid tetrahedron forces an affine
map of three-space to have an inverse affine map. -/
theorem bijective_piece (g : R3 ≃ₜ R3) (A : R3 →ᵃ[ℝ] R3) (t : Fin 4 → R3)
    (ht : AffineIndependent ℝ t) (hg : EqOn g A (solid t)) : Bijective A := by
  let b : AffineBasis (Fin 4) ℝ R3 :=
    ⟨t, ht, ht.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [R3])⟩
  have ho := g.isOpenMap _ (isOpen_interior (s := solid t))
  have hne : (g '' interior (solid t)).Nonempty := ⟨_, _, b.centroid_mem_interior_convexHull, rfl⟩
  have hsub : g '' interior (solid t) ⊆ (A.range : Set R3) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,(hg (interior_subset hx)).symm⟩
  have hr : A.range = ⊤ := top_unique (ho.affineSpan_eq_top hne ▸ affineSpan_le.mpr hsub)
  have hs := A.range_eq_top_iff_surjective.mp hr
  exact ⟨A.linear_injective_iff.mp
    (LinearMap.injective_iff_surjective.mpr (A.linear_surjective_iff.mpr hs)), hs⟩

/-- Inverting a finite PL homeomorphism preserves its finite PL certificate. -/
theorem finitePL_symm {g : R3 ≃ₜ R3} (hg : FinitePL g) : FinitePL g.symm := by
  classical
  obtain ⟨⟨K,hK,hKoff⟩, _⟩ := (finitePL_iff_formulas g).mp hg
  obtain ⟨T,hT,hoff⟩ := hg
  choose A hA using fun t : T => (hT t.val t.property).2
  let e (t : T) := AffineEquiv.ofBijective
    (bijective_piece g (A t) t.val (hT t.val t.property).1 (hA t))
  refine (finitePL_iff_formulas _).mpr ⟨⟨K,hK,fun y hy => g.symm_apply_eq.mpr (hKoff hy).symm⟩,
    insert (AffineMap.id ℝ R3) (Finset.univ.image (fun t : T => (e t).symm.toAffineMap)), ?_⟩
  intro y
  by_cases hy : ∃ t ∈ T, g.symm y ∈ solid t
  · obtain ⟨t,ht,hy⟩ := hy
    let j : T := ⟨t,ht⟩
    refine ⟨(e j).symm.toAffineMap, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)), ?_⟩
    change g.symm y = (e j).symm y
    apply (e j).injective
    rw [(e j).apply_symm_apply]
    exact (hA j hy).symm.trans (g.apply_symm_apply y)
  · push Not at hy
    exact ⟨AffineMap.id ℝ R3, Finset.mem_insert_self .., by simpa using (hoff (g.symm y) hy).symm⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
