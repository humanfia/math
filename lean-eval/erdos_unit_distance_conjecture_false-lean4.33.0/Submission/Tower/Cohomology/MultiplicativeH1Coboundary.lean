import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Explicit multiplicative coboundaries from categorical degree-one vanishing

The idèle-class descent argument is most naturally stated with explicit
multiplicative cocycles, while inflation--restriction produces categorical
vanishing of `H¹`.  This file supplies the conversion between those APIs.
-/

namespace Submission.Tower.Cohomology

open CategoryTheory Limits

variable {G M : Type} [Group G] [CommGroup M]
  [MulDistribMulAction G M]

/-- If degree-one cohomology of a multiplicative module is zero, every
multiplicative one-cocycle is an explicit multiplicative one-coboundary. -/
theorem isMulCoboundary₁_of_hOne_isZero
    (f : G → M) (hf : groupCohomology.IsMulCocycle₁ f)
    (hzero : IsZero
      (groupCohomology (Rep.ofMulDistribMulAction G M) 1)) :
    groupCohomology.IsMulCoboundary₁ f := by
  let z := groupCohomology.cocyclesOfIsMulCocycle₁ hf
  have hs : Subsingleton
      (groupCohomology (Rep.ofMulDistribMulAction G M) 1) :=
    ModuleCat.subsingleton_of_isZero hzero
  have hz : groupCohomology.H1π (Rep.ofMulDistribMulAction G M) z = 0 :=
    @Subsingleton.elim _ hs _ _
  have hmem : (z : G → Additive M) ∈
      groupCohomology.coboundaries₁
        (Rep.ofMulDistribMulAction G M) :=
    (groupCohomology.H1π_eq_zero_iff z).1 hz
  have hcb :=
    groupCohomology.isMulCoboundary₁_of_mem_coboundaries₁
      (M := M) (z : G → Additive M) hmem
  change groupCohomology.IsMulCoboundary₁ f
  convert hcb using 1
  funext g
  rfl

end Submission.Tower.Cohomology
