import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic

/-!
# Cyclic even cohomology from norm surjectivity

For a finite cyclic group, positive even cohomology is the quotient of the
invariants by the representation norm.  This file packages the consequence
needed for integer units in an unramified local extension: a surjective norm
forces degree-two cohomology to vanish.
-/

namespace Submission.Tower.Cohomology

open CategoryTheory Limits

set_option linter.style.haveILetI false

universe u

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]

/-- If the norm of a finite cyclic representation is surjective, all of its
positive even group cohomology vanishes. -/
theorem even_cohomology_isZero_of_norm_surjective
    (A : Rep k G) (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hnorm : Function.Surjective A.norm.asHom.hom)
    (i : ℕ) [NeZero i] (hi : Even i) :
    IsZero (groupCohomology A i) := by
  let S := Rep.FiniteCyclicGroup.normHomCompSub A g
  haveI : Epi S.f := by
    rw [ModuleCat.epi_iff_surjective]
    exact hnorm
  have hgzero : S.g = 0 := by
    rw [← cancel_epi S.f, S.zero, comp_zero]
  have hexact : S.Exact := (S.exact_iff_epi hgzero).2 inferInstance
  have hhomology : IsZero S.homology :=
    (S.exact_iff_isZero_homology).1 hexact
  exact hhomology.of_iso
    (Rep.FiniteCyclicGroup.groupCohomologyIsoEven A g hg i hi)

/-- For a finite cyclic group, it is enough that the norm be surjective onto
the invariant elements.  This is the exact hypothesis supplied by local
norm-surjectivity: the norm need not be surjective onto the whole module. -/
theorem even_cohomology_isZero_of_invariant_norm_surjective
    (A : Rep k G) (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hnorm : ∀ y : A, (∀ q : G, A.ρ q y = y) →
      ∃ x : A, A.norm.asHom.hom x = y)
    (i : ℕ) [NeZero i] (hi : Even i) :
    IsZero (groupCohomology A i) := by
  let S := Rep.FiniteCyclicGroup.normHomCompSub A g
  have hexact : S.Exact := by
    rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    apply le_antisymm
    · exact LinearMap.range_le_ker_iff.mpr
        (ModuleCat.hom_ext_iff.mp S.zero)
    · intro y hy
      have hgen : A.ρ g y = y := by
        simpa [S, Rep.FiniteCyclicGroup.normHomCompSub, Rep.sub_hom,
          Rep.applyAsHom_apply, sub_eq_zero] using hy
      have hyinv : y ∈ A.ρ.invariants :=
        (Representation.mem_invariants_iff_of_forall_mem_zpowers A.ρ g hg y).2 hgen
      obtain ⟨x, hx⟩ := hnorm y hyinv
      exact ⟨x, hx⟩
  have hhomology : IsZero S.homology :=
    (S.exact_iff_isZero_homology).1 hexact
  exact hhomology.of_iso
    (Rep.FiniteCyclicGroup.groupCohomologyIsoEven A g hg i hi)

/-- Degree-two specialization of
`even_cohomology_isZero_of_norm_surjective`. -/
theorem hTwo_isZero_of_cyclic_norm_surjective
    (A : Rep k G) (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hnorm : Function.Surjective A.norm.asHom.hom) :
    IsZero (groupCohomology A 2) :=
  even_cohomology_isZero_of_norm_surjective A g hg hnorm 2 (by decide)

/-! The multiplicative form used for local integer-unit groups.  It is stated
in universe zero because `Rep.ofMulDistribMulAction` has coefficient ring
`ℤ : Type` and pinned Mathlib's finite-cyclic comparison places the ring and
acting group in the same universe.  All number fields in this development
and their finite Galois groups live in that universe. -/

variable {G₀ M : Type} [CommGroup G₀] [Fintype G₀]
  [CommGroup M] [MulDistribMulAction G₀ M]

/-- A surjective multiplicative orbit norm forces degree-two cohomology of
the associated additive `ℤ`-representation to vanish. -/
theorem hTwo_isZero_of_cyclic_multiplicative_norm_surjective
    (g : G₀) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hnorm : Function.Surjective (fun x : M => ∏ q : G₀, q • x)) :
    IsZero (groupCohomology (Rep.ofMulDistribMulAction G₀ M) 2) := by
  apply hTwo_isZero_of_cyclic_norm_surjective _ g hg
  intro y
  obtain ⟨x, hx⟩ := hnorm y.toMul
  refine ⟨Additive.ofMul x, ?_⟩
  apply Additive.ext
  change
    Additive.toMul
        ((Representation.ofMulDistribMulAction G₀ M).norm
          (Additive.ofMul x)) = y.toMul
  simpa using hx

/-- The exact multiplicative form for local units: every invariant element is
an orbit norm.  This kills degree-two cohomology without requiring the orbit
norm to hit non-invariant elements. -/
theorem hTwo_isZero_of_cyclic_invariant_multiplicative_norm_surjective
    (g : G₀) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hnorm : ∀ y : M, (∀ q : G₀, q • y = y) →
      ∃ x : M, ∏ q : G₀, q • x = y) :
    IsZero (groupCohomology (Rep.ofMulDistribMulAction G₀ M) 2) := by
  apply even_cohomology_isZero_of_invariant_norm_surjective _ g hg _ 2 (by decide)
  intro y hy
  let y' : Additive M := Rep.toAdditive y
  obtain ⟨x, hx⟩ := hnorm y'.toMul (fun q => by
    have h := congrArg
      (Rep.toAdditive (M := G₀) (G := M)).toAddMonoidHom (hy q)
    change Additive.ofMul (q • y'.toMul) = y' at h
    exact congrArg Additive.toMul h)
  refine ⟨Additive.ofMul x, ?_⟩
  apply Additive.ext
  change
    Additive.toMul
        ((Representation.ofMulDistribMulAction G₀ M).norm
          (Additive.ofMul x)) = y'.toMul
  simpa using hx

end Submission.Tower.Cohomology
