import Submission.External.CFT.AbstractClassFieldTheory.Reciprocity.IntermediateExtension
import Submission.External.CFT.AbstractClassFieldTheory.Reciprocity.FieldRepresentation
import Submission.Tower.Cohomology.ClassFormationCyclicHOne
import Submission.Tower.Cohomology.HOneInflationRestrictionVanishing
import Submission.Tower.FiniteTopologicalRank

set_option linter.style.haveILetI false

/-!
# Degree-one vanishing for finite p-group stages of a class formation

This file supplies the intermediate-field representation transports needed
to iterate cyclic class-formation vanishing through inflation--restriction.
-/

namespace Submission.Tower.Cohomology

open CategoryTheory Limits
open ClassFormation KummerTheory CyclicCohomology

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

namespace ClassFormationPGroupHOne

variable {K : ClosedSubgroup G}

/-- Restricting the fixed representation for `L/K` to the subgroup cut out
by an intermediate field gives the fixed representation for `L/M`. -/
noncomputable def lowerFixedAddEquiv
    (A : Rep ℤ G) (L : FiniteGaloisSubextension K)
    (S : Subgroup L.extensionQuotient) :
    (extensionFixedRepresentation A
        (L.intermediateField S) L.field
        (L.field_le_intermediateField S)
        (L.extensionSubgroup_over_intermediate_normal S)).V ≃+
      (Rep.res S.subtype
        (extensionFixedRepresentation A K L.field L.below L.normal)).V :=
  ((extensionFixedRepresentationEquiv A
      (L.intermediateField S) L.field
      (L.field_le_intermediateField S)
      (L.extensionSubgroup_over_intermediate_normal S)).trans
    (extensionFixedRepresentationEquiv A K L.field L.below L.normal).symm)

/-- The lower fixed-module equivalence intertwines the canonical
`Gal(L/M) ≃ S` actions. -/
theorem lowerFixedAddEquiv_comm
    (A : Rep ℤ G) (L : FiniteGaloisSubextension K)
    (S : Subgroup L.extensionQuotient)
    (q : (L.lowerFiniteGalois S).extensionQuotient)
    (x : (extensionFixedRepresentation A
      (L.intermediateField S) L.field
      (L.field_le_intermediateField S)
      (L.extensionSubgroup_over_intermediate_normal S)).V) :
    lowerFixedAddEquiv A L S
        ((extensionFixedRepresentation A
          (L.intermediateField S) L.field
          (L.field_le_intermediateField S)
          (L.extensionSubgroup_over_intermediate_normal S)).ρ q x) =
      (Rep.res S.subtype
        (extensionFixedRepresentation A K L.field L.below L.normal)).ρ
          (L.lowerQuotientEquiv S q)
          (lowerFixedAddEquiv A L S x) := by
  refine (L.lowerFiniteGalois S).extensionQuotient_inductionOn
    (motive := fun q' =>
      lowerFixedAddEquiv A L S
          ((extensionFixedRepresentation A
            (L.intermediateField S) L.field
            (L.field_le_intermediateField S)
            (L.extensionSubgroup_over_intermediate_normal S)).ρ q' x) =
        (Rep.res S.subtype
          (extensionFixedRepresentation A K L.field L.below L.normal)).ρ
            (L.lowerQuotientEquiv S q')
            (lowerFixedAddEquiv A L S x)) q ?_
  intro m
  apply Subtype.ext
  rw [L.lowerQuotientEquiv_mk]
  rfl

/-- Cohomology transport for the lower intermediate extension. -/
noncomputable def lowerHOneIso
    (A : Rep ℤ G) (L : FiniteGaloisSubextension K)
    (S : Subgroup L.extensionQuotient) :
    groupCohomology
        (extensionFixedRepresentation A
          (L.intermediateField S) L.field
          (L.field_le_intermediateField S)
          (L.extensionSubgroup_over_intermediate_normal S)) 1 ≅
      groupCohomology
        (Rep.res S.subtype
          (extensionFixedRepresentation A K L.field L.below L.normal)) 1 := by
  let e := (lowerFixedAddEquiv A L S).toIntLinearEquiv
    (modM := (extensionFixedRepresentation A
      (L.intermediateField S) L.field
      (L.field_le_intermediateField S)
      (L.extensionSubgroup_over_intermediate_normal S)).hV2)
    (modM₂ := (Rep.res S.subtype
      (extensionFixedRepresentation A K L.field L.below L.normal)).hV2)
  apply groupCohomology.mapIso
    (L.lowerQuotientEquiv S) e
  intro q
  apply DFunLike.ext _ _
  intro x
  change
    lowerFixedAddEquiv A L S
        ((extensionFixedRepresentation A
          (L.intermediateField S) L.field
          (L.field_le_intermediateField S)
          (L.extensionSubgroup_over_intermediate_normal S)).ρ q x) =
      (Rep.res S.subtype
        (extensionFixedRepresentation A K L.field L.below L.normal)).ρ
          (L.lowerQuotientEquiv S q)
          (lowerFixedAddEquiv A L S x)
  exact lowerFixedAddEquiv_comm A L S q x

/-- Taking `S`-invariants in the fixed representation for `L/K` gives the
fixed representation for the upper intermediate extension `M/K`. -/
noncomputable def upperFixedAddEquiv
    (A : Rep ℤ G) (L : FiniteGaloisSubextension K)
    (S : Subgroup L.extensionQuotient) [S.Normal] :
    ((extensionFixedRepresentation A K L.field L.below L.normal).quotientToInvariants S).V ≃+
      (extensionFixedRepresentation A K (L.intermediateField S)
        (L.intermediateField_le_base S)
        (L.intermediateField_normal S inferInstance)).V := by
  let Full := extensionFixedRepresentation A K L.field L.below L.normal
  let Upper := extensionFixedRepresentation A K (L.intermediateField S)
    (L.intermediateField_le_base S)
    (L.intermediateField_normal S inferInstance)
  let eFull := extensionFixedRepresentationEquiv
    A K L.field L.below L.normal
  let eUpper := extensionFixedRepresentationEquiv
    A K (L.intermediateField S) (L.intermediateField_le_base S)
      (L.intermediateField_normal S inferInstance)
  refine
    { toFun := fun x => eUpper.symm ⟨x.1.1, ?_⟩
      invFun := fun y => ?_
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_ }
  · intro m
    let k : K.toSubgroup :=
      ⟨m.1, L.intermediateField_le_base S m.property⟩
    have hkInter : k ∈ L.intermediateSubgroup S := by
      rw [← L.extensionSubgroup_intermediateField_eq S]
      exact m.property
    have hkS : L.extensionQuotientMk k ∈ S :=
      (L.mem_intermediateSubgroup_iff S k).1 hkInter
    let s : S := ⟨L.extensionQuotientMk k, hkS⟩
    have hx := congrArg (fun z : Full.V => z.1) (x.2 s)
    change A.ρ k.1 x.1.1 = x.1.1 at hx
    exact hx
  · let aM := eUpper y
    let aL := fixedFieldInclusion A (L.intermediateField S) L.field
      (L.field_le_intermediateField S) aM
    let z : Full.V := eFull.symm aL
    refine ⟨z, ?_⟩
    intro s
    have hfix : ∀ q : L.extensionQuotient, q ∈ S → Full.ρ q z = z := by
      intro q hq
      refine L.extensionQuotient_inductionOn
        (motive := fun q' => q' ∈ S → Full.ρ q' z = z) q ?_ hq
      intro k hk
      have hkInter : k ∈ L.intermediateSubgroup S :=
        (L.mem_intermediateSubgroup_iff S k).2 hk
      let m : (L.intermediateField S).toSubgroup :=
        ⟨k.1, ⟨k, hkInter, rfl⟩⟩
      apply Subtype.ext
      change A.ρ k.1 aM.1 = aM.1
      exact aM.2 m
    exact hfix s.1 s.2
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    rfl
  · intro y
    apply Subtype.ext
    rfl
  · intro x y
    apply Subtype.ext
    rfl

/-- The upper fixed-module equivalence intertwines the third-isomorphism
`G(L/K)/S ≃ G(M/K)` actions. -/
theorem upperFixedAddEquiv_comm
    (A : Rep ℤ G) (L : FiniteGaloisSubextension K)
    (S : Subgroup L.extensionQuotient) [S.Normal]
    (q : L.upperQuotient S)
    (x : ((extensionFixedRepresentation A K L.field L.below L.normal
      ).quotientToInvariants S).V) :
    upperFixedAddEquiv A L S
        (((extensionFixedRepresentation A K L.field L.below L.normal
          ).quotientToInvariants S).ρ q x) =
      (extensionFixedRepresentation A K (L.intermediateField S)
        (L.intermediateField_le_base S)
        (L.intermediateField_normal S inferInstance)).ρ
          (L.upperQuotientEquiv S q)
          (upperFixedAddEquiv A L S x) := by
  refine QuotientGroup.induction_on q ?_
  intro q'
  refine L.extensionQuotient_inductionOn
    (motive := fun q'' =>
      upperFixedAddEquiv A L S
          (((extensionFixedRepresentation A K L.field L.below L.normal
            ).quotientToInvariants S).ρ (L.upperQuotientMk S q'') x) =
        (extensionFixedRepresentation A K (L.intermediateField S)
          (L.intermediateField_le_base S)
          (L.intermediateField_normal S inferInstance)).ρ
            (L.upperQuotientEquiv S (L.upperQuotientMk S q''))
            (upperFixedAddEquiv A L S x)) q' ?_
  intro k
  apply Subtype.ext
  rw [L.upperQuotientEquiv_mk_mk]
  rfl

/-- Cohomology transport for the upper intermediate extension. -/
noncomputable def upperHOneIso
    (A : Rep ℤ G) (L : FiniteGaloisSubextension K)
    (S : Subgroup L.extensionQuotient) [S.Normal] :
    groupCohomology
        ((extensionFixedRepresentation A K L.field L.below L.normal
          ).quotientToInvariants S) 1 ≅
      groupCohomology
        (extensionFixedRepresentation A K (L.intermediateField S)
          (L.intermediateField_le_base S)
          (L.intermediateField_normal S inferInstance)) 1 := by
  let e := (upperFixedAddEquiv A L S).toIntLinearEquiv
    (modM := ((extensionFixedRepresentation A K L.field L.below L.normal
      ).quotientToInvariants S).hV2)
    (modM₂ := (extensionFixedRepresentation A K (L.intermediateField S)
      (L.intermediateField_le_base S)
      (L.intermediateField_normal S inferInstance)).hV2)
  apply groupCohomology.mapIso
    (L.upperQuotientEquiv S) e
  intro q
  apply DFunLike.ext _ _
  intro x
  change
    upperFixedAddEquiv A L S
        (((extensionFixedRepresentation A K L.field L.below L.normal
          ).quotientToInvariants S).ρ q x) =
      (extensionFixedRepresentation A K (L.intermediateField S)
        (L.intermediateField_le_base S)
        (L.intermediateField_normal S inferInstance)).ρ
          (L.upperQuotientEquiv S q)
          (upperFixedAddEquiv A L S x)
  exact upperFixedAddEquiv_comm A L S q x

omit [IsTopologicalGroup G] in
/-- The cyclic class-formation axiom, repackaged for an arbitrary finite
Galois-subextension bundle whose quotient is known to be cyclic. -/
theorem hOne_isZero_of_classFieldAxiom_isCyclic
    (A : Rep ℤ G) (hcf : SatisfiesClassFieldAxiom A)
    (K₀ : FiniteAbstractField G)
    (L : FiniteGaloisSubextension K₀.field)
    (hcyclic : IsCyclic L.extensionQuotient) :
    IsZero (groupCohomology
      (extensionFixedRepresentation A K₀.field L.field L.below L.normal) 1) := by
  letI : IsCyclic L.extensionQuotient := hcyclic
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := L.extensionQuotient)
  let E : FiniteCyclicSubextension K₀ :=
    { field := L.field
      below := L.below
      normal := L.normal
      finite := L.finite
      generator := g
      generates := hg }
  simpa [E, FiniteCyclicSubextension.fixedRepresentation] using
    hOne_isZero_of_classFieldAxiom_cyclic A hcf K₀ E

/-- A proper subgroup of a finite group has strictly smaller cardinality. -/
private theorem subgroup_card_lt_of_ne_top
    {Q : Type*} [Group Q] [Finite Q]
    (S : Subgroup Q) (hS : S ≠ ⊤) :
    Nat.card S < Nat.card Q := by
  letI := Fintype.ofFinite Q
  letI := Fintype.ofFinite S
  simpa only [Nat.card_eq_fintype_card] using
    (Fintype.card_lt_of_injective_not_surjective
      S.subtype S.subtype_injective (by
        intro hsurj
        apply hS
        rw [eq_top_iff]
        intro q _
        obtain ⟨s, hs⟩ := hsurj q
        rw [← hs]
        exact s.property))

/-- A class formation has vanishing degree-one cohomology at every finite
Galois stage whose Galois group is a finite `p`-group. -/
theorem hOne_isZero_of_classFieldAxiom_pGroup
    (p : ℕ) [Fact p.Prime]
    (A : Rep ℤ G) (hcf : SatisfiesClassFieldAxiom A)
    (K₀ : FiniteAbstractField G)
    (L : FiniteGaloisSubextension K₀.field)
    (hP : IsPGroup p L.extensionQuotient) :
    IsZero (groupCohomology
      (extensionFixedRepresentation A K₀.field L.field L.below L.normal) 1) := by
  classical
  letI : Finite L.extensionQuotient := L.finite
  by_cases hcyclic : IsCyclic L.extensionQuotient
  · exact hOne_isZero_of_classFieldAxiom_isCyclic A hcf K₀ L hcyclic
  have hnotSubsingleton : ¬ Subsingleton L.extensionQuotient := by
    intro hsub
    letI : Subsingleton L.extensionQuotient := hsub
    exact hcyclic inferInstance
  letI : Nontrivial L.extensionQuotient :=
    not_subsingleton_iff_nontrivial.mp hnotSubsingleton
  obtain ⟨S, hScoatom, _⟩ :=
    FiniteTopologicalRank.finite_group_exists_coatom_over
      (⊥ : Subgroup L.extensionQuotient) (by exact bot_lt_top)
  letI hSnormal : S.Normal :=
    FiniteTopologicalRank.IsPGroup.coatom_normal p hP S hScoatom
  have hSneTop : S ≠ ⊤ := hScoatom.1
  let M := L.intermediateField S
  let N := L.lowerFiniteGalois S
  let U := L.intermediateFiniteGalois S hSnormal
  letI hMfinite : Finite (K₀.field.toSubgroup ⧸
      extensionSubgroup K₀.field M (L.intermediateField_le_base S)) :=
    L.intermediateField_finite S
  letI hMabsolute : Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G) M (le_baseField M)) :=
    FiniteGaloisSubextension.finite_extension_trans
      (L.intermediateField_le_base S) (le_baseField K₀.field)
  let MF : FiniteAbstractField G := ⟨M, hMabsolute⟩
  have hNP : IsPGroup p N.extensionQuotient :=
    (hP.to_subgroup S).of_equiv (L.lowerQuotientEquiv S).symm
  have hNcard : Nat.card N.extensionQuotient <
      Nat.card L.extensionQuotient := by
    calc
      Nat.card N.extensionQuotient = Nat.card S :=
        Nat.card_congr (L.lowerQuotientEquiv S).toEquiv
      _ < Nat.card L.extensionQuotient :=
        subgroup_card_lt_of_ne_top S hSneTop
  have hUpperCard : Nat.card (L.upperQuotient S) = p := by
    change Nat.card (L.extensionQuotient ⧸ S) = p
    exact (Subgroup.index_eq_card S).symm.trans
      (FiniteTopologicalRank.IsPGroup.coatom_index_eq_p p hP S hScoatom)
  have hUpperCyclic : IsCyclic (L.upperQuotient S) :=
    isCyclic_of_prime_card hUpperCard
  have hUCyclic : IsCyclic U.extensionQuotient :=
    (L.upperQuotientEquiv S).isCyclic.1 hUpperCyclic
  have hUpper : IsZero (groupCohomology
      (extensionFixedRepresentation A K₀.field U.field U.below U.normal) 1) :=
    hOne_isZero_of_classFieldAxiom_isCyclic A hcf K₀ U hUCyclic
  have hLower : IsZero (groupCohomology
      (extensionFixedRepresentation A MF.field N.field N.below N.normal) 1) :=
    hOne_isZero_of_classFieldAxiom_pGroup p A hcf MF N hNP
  let Full := extensionFixedRepresentation A K₀.field L.field L.below L.normal
  have hquotient : IsZero
      (groupCohomology (Full.quotientToInvariants S) 1) :=
    hUpper.of_iso (upperHOneIso A L S)
  have hsubgroup : IsZero
      (groupCohomology (Rep.res S.subtype Full) 1) :=
    hLower.of_iso (lowerHOneIso A L S).symm
  exact hOne_isZero_of_normal Full S hquotient hsubgroup
termination_by Nat.card L.extensionQuotient
decreasing_by assumption

end ClassFormationPGroupHOne

end Submission.Tower.Cohomology
