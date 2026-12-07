import Submission.ShafarevichKoch.CoprimeTate
import Submission.ShafarevichKoch.UnitTate

/-!
# Degree-zero Tate cohomology as the concrete unit-norm quotient

For the natural Galois representation on algebraic-integer units, degree-zero
Tate cohomology is the quotient of the base-field units by norms from the top
field.  This file packages the identification against the exact
`unitNormImage` used by the cubic unit bound.
-/

namespace Submission.ShafarevichKoch

open CategoryTheory

noncomputable section

variable (F L : Type)
  [Field F] [Field L] [NumberField F] [NumberField L]
  [Algebra F L] [IsGalois F L]

/-- A base unit mapped to its degree-zero Tate class. -/
def unitToTateH0 : FieldUnits F →*
    Multiplicative (tateCohomology (integerUnitRep F L) 0) :=
  let f : Additive (FieldUnits F) →+
      tateCohomology (integerUnitRep F L) 0 :=
    (tateH0π (integerUnitRep F L)).hom.toAddMonoidHom.comp
      (baseUnitToInvariant F L)
  f.toMultiplicative

@[simp]
theorem unitToTateH0_apply (u : FieldUnits F) :
    (unitToTateH0 F L u).toAdd =
      tateH0π (integerUnitRep F L)
        (baseUnitToInvariant F L (Additive.ofMul u)) := by
  rfl

theorem unitToTateH0_surjective :
    Function.Surjective (unitToTateH0 F L) := by
  intro z
  obtain ⟨y, hy⟩ :=
    (ModuleCat.epi_iff_surjective (tateH0π (integerUnitRep F L))).1
      inferInstance z.toAdd
  obtain ⟨u, hu⟩ := (baseUnitToInvariant_bijective F L).2 y
  refine ⟨u.toMul, ?_⟩
  change (unitToTateH0 F L u.toMul).toAdd = z.toAdd
  rw [unitToTateH0_apply]
  change tateH0π (integerUnitRep F L) (baseUnitToInvariant F L u) = z.toAdd
  rw [hu, hy]

/-- The kernel of the map from base units to degree-zero Tate cohomology is
exactly the image of the number-field unit norm. -/
theorem unitToTateH0_ker :
    (unitToTateH0 F L).ker = unitNormImage F L := by
  ext u
  rw [MonoidHom.mem_ker]
  constructor
  · intro hu
    have hu0 : tateH0π (integerUnitRep F L)
        (baseUnitToInvariant F L (Additive.ofMul u)) = 0 := by
      have h := congrArg Multiplicative.toAdd hu
      simpa only [unitToTateH0_apply, toAdd_one] using h
    rw [tateH0π_eq_zero_iff] at hu0
    change (baseUnitToInvariant F L (Additive.ofMul u)).1 ∈
      LinearMap.range (integerUnitRep F L).ρ.norm at hu0
    obtain ⟨y, hy⟩ := hu0
    apply MonoidHom.mem_range.mpr
    refine ⟨y.toMul, ?_⟩
    apply baseUnitMap_injective F L
    have h := (integerUnitRep_norm_eq_unitNorm F L y).symm.trans
      (congrArg Additive.toMul hy)
    exact h
  · intro hu
    obtain ⟨v, hv⟩ := MonoidHom.mem_range.mp hu
    have hnorm : Additive.toMul
        ((integerUnitRep F L).ρ.norm (Additive.ofMul v)) =
          baseUnitMap F L u :=
      (integerUnitRep_norm_eq_unitNorm F L (Additive.ofMul v)).trans
        (congrArg (baseUnitMap F L) hv)
    have hu0 : tateH0π (integerUnitRep F L)
        (baseUnitToInvariant F L (Additive.ofMul u)) = 0 := by
      rw [tateH0π_eq_zero_iff]
      change (baseUnitToInvariant F L (Additive.ofMul u)).1 ∈
        LinearMap.range (integerUnitRep F L).ρ.norm
      refine ⟨(show integerUnitRep F L from Additive.ofMul v), ?_⟩
      apply Additive.ext
      exact hnorm
    have hmul := congrArg Multiplicative.ofAdd hu0
    change Multiplicative.ofAdd
      (tateH0π (integerUnitRep F L)
        (baseUnitToInvariant F L (Additive.ofMul u))) = 1
    simpa only [ofAdd_zero] using hmul

/-- Multiplicative form of the concrete unit-norm quotient identification. -/
def unitNormQuotientTateMulEquiv :
    UnitQuotient F (unitNormImage F L) ≃*
      Multiplicative (tateCohomology (integerUnitRep F L) 0) :=
  (QuotientGroup.quotientMulEquivOfEq (unitToTateH0_ker F L).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (unitToTateH0 F L) (unitToTateH0_surjective F L))

/-- The accepted proof's concrete endpoint
`E_F / N_{L/F}(E_L) ≃ Ĥ⁰(G,E_L)`. -/
def unitNormQuotientTateAddEquiv :
    Additive (UnitQuotient F (unitNormImage F L)) ≃+
      tateCohomology (integerUnitRep F L) 0 :=
  (unitNormQuotientTateMulEquiv F L).toAdditive.trans
    (AddEquiv.additiveMultiplicative
      (tateCohomology (integerUnitRep F L) 0))

end


end Submission.ShafarevichKoch
