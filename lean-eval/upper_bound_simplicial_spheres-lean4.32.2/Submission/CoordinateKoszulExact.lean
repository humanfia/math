import Submission.CoordinateKoszulExactCochain

open BigOperators

namespace Submission.Helpers.FaceRing

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {K : PreAbstractSimplicialComplex V}

attribute [local instance] Classical.propDecidable

lemma range_squarefreeComponentBoundary_eq_ker
    (K : PreAbstractSimplicialComplex V)
    {r p : ℕ} (α : Multiset V) (hα : α.Nodup)
    (hcard : α.toFinset.card = p + r + 2)
    (hzero : Subsingleton
      (DehnSommerville.FinitePolyhedron.AugHomology
        (multidegreeInducedComplex K α) (r + 1))) :
    LinearMap.range
        (rawKoszulMultidegreeComponentBoundary K r (p + 1) α) =
      LinearMap.ker
        (rawKoszulMultidegreeComponentBoundary K (r + 1) p α) := by
  let L := multidegreeInducedComplex K α
  let E₀ :=
    squarefreeComponentEquivInducedCochain K α hα
      (show α.toFinset.card = (p + 2) + r by omega)
  let E₁ :=
    squarefreeComponentEquivInducedCochain K α hα
      (show α.toFinset.card = (p + 1) + (r + 1) by omega)
  let E₂ :=
    squarefreeComponentEquivInducedCochain K α hα
      (show α.toFinset.card = p + (r + 2) by omega)
  have hchain :
      LinearMap.range
          (CarrierProto.boundary L (r + 1)) =
        LinearMap.ker
          (CarrierProto.boundary L r) :=
    range_boundary_eq_ker_boundary_of_subsingleton L r hzero
  have hdual :
      LinearMap.range
          (CarrierProto.boundary L r).dualMap =
        LinearMap.ker
          (CarrierProto.boundary L (r + 1)).dualMap :=
    range_dualMap_eq_ker_dualMap_of_exact
      (CarrierProto.boundary L (r + 1))
      (CarrierProto.boundary L r) hchain
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    apply E₂.injective
    rw [map_zero]
    have hy :
        E₁ (rawKoszulMultidegreeComponentBoundary K r (p + 1) α y) ∈
          LinearMap.range
            (CarrierProto.boundary L r).dualMap := by
      refine ⟨E₀ y, ?_⟩
      exact
        (squarefreeComponent_boundary_compatibility K α hα
          (by omega) y).symm
    rw [hdual, LinearMap.mem_ker] at hy
    rw [squarefreeComponent_boundary_compatibility K α hα
      (by omega)]
    exact hy
  · intro x hx
    have hxdual :
        E₁ x ∈ LinearMap.ker
          (CarrierProto.boundary L (r + 1)).dualMap := by
      rw [LinearMap.mem_ker]
      rw [← squarefreeComponent_boundary_compatibility K α hα
        (by omega)]
      rw [LinearMap.mem_ker] at hx
      simp [hx]
    rw [← hdual] at hxdual
    obtain ⟨z, hz⟩ := hxdual
    refine ⟨E₀.symm z, ?_⟩
    apply E₁.injective
    rw [squarefreeComponent_boundary_compatibility K α hα
      (by omega)]
    change
      (CarrierProto.boundary L r).dualMap
          (E₀ (E₀.symm z)) =
        E₁ x
    rw [LinearEquiv.apply_symm_apply]
    exact hz

lemma range_squarefreeComponentBoundary_eq_ker_of_reisner
    (K : PreAbstractSimplicialComplex V) (d : ℕ)
    (hK : DehnSommerville.FinitePolyhedron.HasReisnerVanishing K d)
    {r p : ℕ} (α : Multiset V) (hα : α.Nodup)
    (hcard : α.card = p + r + 2)
    (hp : Fintype.card V - d < p + 1) :
    LinearMap.range
        (rawKoszulMultidegreeComponentBoundary K r (p + 1) α) =
      LinearMap.ker
        (rawKoszulMultidegreeComponentBoundary K (r + 1) p α) := by
  have hsupport : α.toFinset.card = p + r + 2 := by
    rw [Multiset.toFinset_card_of_nodup hα, hcard]
  have hsupportle : p + r + 2 ≤ Fintype.card V := by
    rw [← hsupport]
    exact Finset.card_le_univ _
  apply range_squarefreeComponentBoundary_eq_ker
    K α hα hsupport
  apply DehnSommerville.FinitePolyhedron.augHomology_deleteVerticesAbstract_subsingleton
    K d hK ((Finset.univ : Finset V) \ α.toFinset) (r + 1)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, hsupport]
  omega

lemma range_rawComponentBoundary_eq_ker_of_reisner
    (K : PreAbstractSimplicialComplex V) (d : ℕ)
    (hK : DehnSommerville.FinitePolyhedron.HasReisnerVanishing K d)
    {r p : ℕ} (α : Sym V ((p + 1) + (r + 1)))
    (hp : Fintype.card V - d < p + 1) :
    LinearMap.range
        (rawKoszulMultidegreeComponentBoundary K r (p + 1)
          (α : Multiset V)) =
      LinearMap.ker
        (rawKoszulMultidegreeComponentBoundary K (r + 1) p
          (α : Multiset V)) := by
  by_cases hα : (α : Multiset V).Nodup
  · apply range_squarefreeComponentBoundary_eq_ker_of_reisner
      K d hK (α : Multiset V) hα
    · have hαcard :
          (α : Multiset V).card = (p + 1) + (r + 1) :=
        α.2
      omega
    · exact hp
  · have hrepeated :
        ∃ v, 2 ≤ (α : Multiset V).count v := by
      rw [Multiset.nodup_iff_count_le_one] at hα
      push Not at hα
      exact hα
    obtain ⟨v, hv⟩ := hrepeated
    exact range_repeatedComponentBoundary_eq_ker
      K (α : Multiset V) v hv

/-- Reisner vanishing makes the coordinate Koszul complex exact above the
codimension of the complex. -/
lemma range_coordinateBigradedBoundary_eq_ker_of_reisner
    (K : PreAbstractSimplicialComplex V) (d : ℕ)
    (hK : DehnSommerville.FinitePolyhedron.HasReisnerVanishing K d)
    {r p : ℕ} (hp : Fintype.card V - d < p + 1) :
    LinearMap.range
        (bigradedKoszulBoundary K coordinateCoefficients r (p + 1)) =
      LinearMap.ker
        (bigradedKoszulBoundary K coordinateCoefficients (r + 1) p) := by
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    exact bigradedKoszulBoundary_sq
      K coordinateCoefficients r p y
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    let xα : ∀ α : Sym V ((p + 1) + (r + 1)),
        RawKoszulMultidegreeComponent K (r + 1) (p + 1)
          (α : Multiset V) :=
      fun α =>
        ⟨rawKoszulMultidegreeProjection K (r + 1) (p + 1)
            (α : Multiset V) x,
          (mem_rawKoszulMultidegreeComponent_iff
            K (r + 1) (p + 1) (α : Multiset V) _).2
            (rawKoszulMultidegreeProjection_idem
              K (r + 1) (p + 1) (α : Multiset V) x)⟩
    have hxα :
        ∀ α : Sym V ((p + 1) + (r + 1)),
          xα α ∈ LinearMap.ker
            (rawKoszulMultidegreeComponentBoundary K (r + 1) p
              (α : Multiset V)) := by
      intro α
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      change
        bigradedKoszulBoundary K coordinateCoefficients (r + 1) p
            (rawKoszulMultidegreeProjection K (r + 1) (p + 1)
              (α : Multiset V) x) = 0
      rw [← rawKoszulMultidegreeProjection_boundary, hx, map_zero]
    have hpre :
        ∀ α : Sym V ((p + 1) + (r + 1)),
          ∃ y :
              RawKoszulMultidegreeComponent K r (p + 2)
                (α : Multiset V),
            rawKoszulMultidegreeComponentBoundary K r (p + 1)
                (α : Multiset V) y = xα α := by
      intro α
      have hexact :=
        range_rawComponentBoundary_eq_ker_of_reisner
          K d hK α hp
      have hxmem := hxα α
      rw [← hexact] at hxmem
      exact hxmem
    let yα : ∀ α : Sym V ((p + 1) + (r + 1)),
        RawKoszulMultidegreeComponent K r (p + 2)
          (α : Multiset V) :=
      fun α => (hpre α).choose
    let y : BigradedKoszulTerm (ι := V) K r (p + 2) :=
      ∑ α : Sym V ((p + 1) + (r + 1)), (yα α).1
    refine ⟨y, ?_⟩
    change
      bigradedKoszulBoundary K coordinateCoefficients r (p + 1)
          (∑ α : Sym V ((p + 1) + (r + 1)), (yα α).1) =
        x
    rw [map_sum]
    have hyα :
        ∀ α : Sym V ((p + 1) + (r + 1)),
          bigradedKoszulBoundary K coordinateCoefficients r (p + 1)
              (yα α).1 =
            rawKoszulMultidegreeProjection K (r + 1) (p + 1)
              (α : Multiset V) x := by
      intro α
      have hchosen := (hpre α).choose_spec
      exact congrArg Subtype.val hchosen
    simp_rw [hyα]
    exact sum_rawKoszulMultidegreeProjection K (r + 1) (p + 1) x

end

end Submission.Helpers.FaceRing
