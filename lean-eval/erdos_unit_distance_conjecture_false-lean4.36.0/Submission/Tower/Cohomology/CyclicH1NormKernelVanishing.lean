import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic

/-!
# Cyclic degree-one cohomology from the norm kernel

This file packages the cyclic `H¹` calculation used by the idèle-class
formation induction.  Its arithmetic input is exactly that every element in
the norm kernel is a `(σ - 1)`-difference.
-/

namespace Submission.Tower.Cohomology

open CategoryTheory Limits

universe u

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]

/-- For a cyclic representation, containment of the norm kernel in the
range of `ρ(g) - 1` forces `H¹` to vanish. -/
theorem hOne_isZero_of_normKernel_le_generatorSub_range
    (A : Rep k G) (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hkernel :
      LinearMap.ker A.norm.asHom.hom.toLinearMap ≤
        LinearMap.range
          (Rep.applyAsHom A g - 𝟙 A).hom.toLinearMap) :
    IsZero (groupCohomology A 1) := by
  let S := Rep.FiniteCyclicGroup.subCompNormHom A g
  have hexact : S.Exact := by
    rw [ShortComplex.moduleCat_exact_iff_ker_sub_range]
    exact hkernel
  have hhomology : IsZero S.homology :=
    (S.exact_iff_isZero_homology).1 hexact
  exact hhomology.of_iso
    (Rep.FiniteCyclicGroup.groupCohomologyIsoOdd A g hg 1 (by decide))

end Submission.Tower.Cohomology
