import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Explicit multiplicative coboundaries from categorical degree-two vanishing

Mathlib defines finite group cohomology categorically, while the Kummer
adjustment later in the tower argument consumes an explicit multiplicative
two-coboundary.  This file supplies the small conversion between those APIs.
-/

namespace Submission.Tower.Cohomology

open CategoryTheory Limits

variable {G M : Type} [Group G] [CommGroup M]
  [MulDistribMulAction G M]

/-- If degree-two cohomology of a multiplicative module is zero, every
multiplicative two-cocycle is an explicit multiplicative two-coboundary. -/
theorem isMulCoboundary₂_of_hTwo_isZero
    (c : G × G → M) (hc : groupCohomology.IsMulCocycle₂ c)
    (hzero : IsZero
      (groupCohomology (Rep.ofMulDistribMulAction G M) 2)) :
    groupCohomology.IsMulCoboundary₂ c := by
  let z := groupCohomology.cocyclesOfIsMulCocycle₂ hc
  have hs : Subsingleton
      (groupCohomology (Rep.ofMulDistribMulAction G M) 2) :=
    ModuleCat.subsingleton_of_isZero hzero
  have hz : groupCohomology.H2π (Rep.ofMulDistribMulAction G M) z = 0 :=
    @Subsingleton.elim _ hs _ _
  have hmem : (z : G × G → Additive M) ∈
      groupCohomology.coboundaries₂
        (Rep.ofMulDistribMulAction G M) :=
    (groupCohomology.H2π_eq_zero_iff z).1 hz
  have hcb :=
    groupCohomology.isMulCoboundary₂_of_mem_coboundaries₂
      (M := M) (z : G × G → Additive M) hmem
  change groupCohomology.IsMulCoboundary₂ c
  convert hcb using 1
  funext p
  rfl

end Submission.Tower.Cohomology
