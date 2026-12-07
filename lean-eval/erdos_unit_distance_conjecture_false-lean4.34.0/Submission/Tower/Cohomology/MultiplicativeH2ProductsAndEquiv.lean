import Submission.Tower.Cohomology.MultiplicativeH2Coboundary

/-!
# Product and equivariance operations on multiplicative degree-two cochains

This file records the elementary cochain calculations needed to combine
degree-two primitives in a binary product and transport them through an
equivariant multiplicative equivalence.
-/

namespace Submission.Tower.Cohomology

variable {G M N : Type*}
    [Group G] [CommGroup M] [CommGroup N]
    [MulDistribMulAction G M] [MulDistribMulAction G N]

/-- If every two-cocycle in each factor is a coboundary, then the same is true
in their binary product. -/
theorem isMulCoboundary₂_prod_of_factors
    (c : G × G → M × N)
    (hc : groupCohomology.IsMulCocycle₂ c)
    (hM : ∀ (d : G × G → M),
      groupCohomology.IsMulCocycle₂ d →
        groupCohomology.IsMulCoboundary₂ d)
    (hN : ∀ (d : G × G → N),
      groupCohomology.IsMulCocycle₂ d →
        groupCohomology.IsMulCoboundary₂ d) :
    groupCohomology.IsMulCoboundary₂ c := by
  have hcM : groupCohomology.IsMulCocycle₂
      (fun gh => (c gh).1) := by
    intro g h j
    exact congrArg Prod.fst (hc g h j)
  have hcN : groupCohomology.IsMulCocycle₂
      (fun gh => (c gh).2) := by
    intro g h j
    exact congrArg Prod.snd (hc g h j)
  obtain ⟨bM, hbM⟩ := hM _ hcM
  obtain ⟨bN, hbN⟩ := hN _ hcN
  refine ⟨fun g => (bM g, bN g), ?_⟩
  intro g h
  apply Prod.ext
  · exact hbM g h
  · exact hbN g h

/-- An equivariant multiplicative equivalence maps multiplicative
two-cocycles to multiplicative two-cocycles. -/
theorem isMulCocycle₂_map_equivariant_mulEquiv
    (e : M ≃* N)
    (hequiv : ∀ (g : G) (x : M), e (g • x) = g • e x)
    (c : G × G → M) (hc : groupCohomology.IsMulCocycle₂ c) :
    groupCohomology.IsMulCocycle₂ (fun gh => e (c gh)) := by
  intro g h j
  calc
    e (c (g * h, j)) * e (c (g, h)) =
        e (c (g * h, j) * c (g, h)) := (e.map_mul _ _).symm
    _ = e (g • c (h, j) * c (g, h * j)) := congrArg e (hc g h j)
    _ = e (g • c (h, j)) * e (c (g, h * j)) := e.map_mul _ _
    _ = g • e (c (h, j)) * e (c (g, h * j)) := by
      rw [hequiv]

/-- If the image of a two-cochain under an equivariant multiplicative
equivalence is a coboundary, then the original cochain is a coboundary. -/
theorem isMulCoboundary₂_of_map_equivariant_mulEquiv
    (e : M ≃* N)
    (hequiv : ∀ (g : G) (x : M), e (g • x) = g • e x)
    (c : G × G → M)
    (hc : groupCohomology.IsMulCoboundary₂ (fun gh => e (c gh))) :
    groupCohomology.IsMulCoboundary₂ c := by
  obtain ⟨b, hb⟩ := hc
  refine ⟨fun g => e.symm (b g), ?_⟩
  intro g h
  apply e.injective
  rw [e.map_mul, e.map_div, hequiv]
  simp only [MulEquiv.apply_symm_apply]
  exact hb g h

end Submission.Tower.Cohomology
