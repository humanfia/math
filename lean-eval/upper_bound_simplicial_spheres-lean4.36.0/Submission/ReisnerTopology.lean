import Submission.SphereHomology

namespace Submission.Helpers.DehnSommerville

open LeanEval.Combinatorics.UpperBoundSimplicialSpheresProblem
open CarrierProto

noncomputable section

namespace FinitePolyhedron

variable {V : Type*} [Fintype V] [LinearOrder V]

local instance reisnerTopologyDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-! ### Abstract deletions and links

These complexes put the relative-chain argument used in Reisner's criterion
on the same finite vertex type as the sphere.  As throughout the augmented
chain development, the empty face is supplied separately in degree zero, so
the `faces` field below contains only nonempty faces.
-/

/-- The faces of `K` which do not contain all of `σ`. -/
def faceDeletionAbstract (K : PreAbstractSimplicialComplex V)
    (σ : Finset V) : PreAbstractSimplicialComplex V where
  faces := {τ | τ ∈ K.faces ∧ ¬σ ⊆ τ}
  isRelLowerSet_faces := by
    intro τ hτ
    refine ⟨(K.isRelLowerSet_faces hτ.1).1, ?_⟩
    intro υ hυτ hυne
    refine ⟨(K.isRelLowerSet_faces hτ.1).2 hυτ hυne, ?_⟩
    intro hσυ
    exact hτ.2 (hσυ.trans hυτ)

omit [Fintype V] [LinearOrder V] in
@[simp]
lemma mem_faceDeletionAbstract_faces
    (K : PreAbstractSimplicialComplex V) (σ τ : Finset V) :
    τ ∈ (faceDeletionAbstract K σ).faces ↔
      τ ∈ K.faces ∧ ¬σ ⊆ τ :=
  Iff.rfl

/-- The abstract link of `σ`.  Its nonempty faces are precisely the
nonempty faces disjoint from `σ` whose union with `σ` is a face of `K`. -/
def faceLinkAbstract (K : PreAbstractSimplicialComplex V)
    (σ : Finset V) : PreAbstractSimplicialComplex V where
  faces := {τ | τ.Nonempty ∧ Disjoint σ τ ∧ σ ∪ τ ∈ K.faces}
  isRelLowerSet_faces := by
    intro τ hτ
    refine ⟨hτ.1, ?_⟩
    intro υ hυτ hυne
    refine ⟨hυne, hτ.2.1.mono_right hυτ, ?_⟩
    apply (K.isRelLowerSet_faces hτ.2.2).2
    · exact Finset.union_subset_union_right hυτ
    · exact hυne.mono Finset.subset_union_right

omit [Fintype V] [LinearOrder V] in
@[simp]
lemma mem_faceLinkAbstract_faces
    (K : PreAbstractSimplicialComplex V) (σ τ : Finset V) :
    τ ∈ (faceLinkAbstract K σ).faces ↔
      τ.Nonempty ∧ Disjoint σ τ ∧ σ ∪ τ ∈ K.faces :=
  Iff.rfl

omit [Fintype V] [LinearOrder V] in
lemma faceLinkAbstract_disjoint
    {K : PreAbstractSimplicialComplex V} {σ : Finset V} {r : ℕ}
    (τ : AugFace (faceLinkAbstract K σ) r) :
    Disjoint σ τ.1.1 := by
  by_cases hr : r = 0
  · have hτempty : τ.1.1 = ∅ := Finset.card_eq_zero.mp (hr ▸ τ.1.2)
    simp [hτempty]
  · exact (mem_faceLinkAbstract_faces K σ τ.1.1).mp
      (τ.2.resolve_left hr) |>.2.1

omit [Fintype V] [LinearOrder V] in
lemma faceLinkAbstract_union_mem
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    (hσ : σ ∈ K.faces) {r : ℕ}
    (τ : AugFace (faceLinkAbstract K σ) r) :
    σ ∪ τ.1.1 ∈ K.faces := by
  by_cases hr : r = 0
  · have hτempty : τ.1.1 = ∅ := Finset.card_eq_zero.mp (hr ▸ τ.1.2)
    simpa [hτempty] using hσ
  · exact (mem_faceLinkAbstract_faces K σ τ.1.1).mp
      (τ.2.resolve_left hr) |>.2.2

omit [Fintype V] [LinearOrder V] in
lemma faceLinkAbstract_union_card
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {q r : ℕ} (hσcard : σ.card = q)
    (τ : AugFace (faceLinkAbstract K σ) r) :
    (σ ∪ τ.1.1).card = q + r := by
  rw [Finset.card_union_of_disjoint (faceLinkAbstract_disjoint τ),
    hσcard, τ.1.2]

/-- Joining a link face to `σ` gives the corresponding augmented face of
the original complex. -/
def joinLinkAugFace
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {q r : ℕ} (hσ : σ ∈ K.faces) (hσcard : σ.card = q)
    (τ : AugFace (faceLinkAbstract K σ) r) :
    AugFace K (q + r) :=
  ⟨⟨σ ∪ τ.1.1, faceLinkAbstract_union_card hσcard τ⟩,
    Or.inr (faceLinkAbstract_union_mem hσ τ)⟩

omit [Fintype V] [LinearOrder V] in
@[simp]
lemma joinLinkAugFace_coe
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {q r : ℕ} (hσ : σ ∈ K.faces) (hσcard : σ.card = q)
    (τ : AugFace (faceLinkAbstract K σ) r) :
    (joinLinkAugFace hσ hσcard τ).1.1 = σ ∪ τ.1.1 :=
  rfl

omit [Fintype V] [LinearOrder V] in
lemma joinLinkAugFace_injective
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {q r : ℕ} (hσ : σ ∈ K.faces) (hσcard : σ.card = q) :
    Function.Injective (joinLinkAugFace hσ hσcard :
      AugFace (faceLinkAbstract K σ) r → AugFace K (q + r)) := by
  intro τ υ h
  apply Subtype.ext
  apply Subtype.ext
  have hunion := congrArg
    (fun z : AugFace K (q + r) => z.1.1) h
  change σ ∪ τ.1.1 = σ ∪ υ.1.1 at hunion
  ext x
  have hxunion := Finset.ext_iff.mp hunion x
  by_cases hxσ : x ∈ σ
  · have hxτ : x ∉ τ.1.1 :=
      (Finset.disjoint_left.mp (faceLinkAbstract_disjoint τ)) hxσ
    have hxυ : x ∉ υ.1.1 :=
      (Finset.disjoint_left.mp (faceLinkAbstract_disjoint υ)) hxσ
    simp [hxτ, hxυ]
  · simpa [hxσ] using hxunion

/-! ### Joining chains

The scalar below is the orientation correction between the ordered exterior
bases of `σ`, `τ`, and their disjoint union.  Defining the chain map with this
correction lets all subsequent boundary identities be proved in the exterior
algebra rather than by comparing positions in two unrelated finite orders.
-/

def linkJoinSign
    {K : PreAbstractSimplicialComplex V} (σ : Finset V)
    {r : ℕ} (τ : AugFace (faceLinkAbstract K σ) r) : ℚ :=
  (((Set.powersetCard.permOfDisjoint
    (s := (⟨σ, rfl⟩ : Set.powersetCard V σ.card))
    (t := τ.1) (faceLinkAbstract_disjoint τ)).sign : ℤ) : ℚ)

omit [Fintype V] in
lemma linkJoinSign_ne_zero
    {K : PreAbstractSimplicialComplex V} (σ : Finset V)
    {r : ℕ} (τ : AugFace (faceLinkAbstract K σ) r) :
    linkJoinSign σ τ ≠ 0 := by
  simp [linkJoinSign]

noncomputable def joinLinkBasis
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {q r : ℕ} (hσ : σ ∈ K.faces) (hσcard : σ.card = q)
    (τ : AugFace (faceLinkAbstract K σ) r) :
    Chain K (q + r) :=
  linkJoinSign σ τ •
    Finsupp.single (joinLinkAugFace hσ hσcard τ) 1

noncomputable def joinLinkChain
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {q r : ℕ} (hσ : σ ∈ K.faces) (hσcard : σ.card = q) :
    Chain (faceLinkAbstract K σ) r →ₗ[ℚ] Chain K (q + r) :=
  Finsupp.linearCombination ℚ (joinLinkBasis hσ hσcard)

omit [Fintype V] in
lemma chainToPower_joinLinkBasis
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {q r : ℕ} (hσ : σ ∈ K.faces) (hσcard : σ.card = q)
    (τ : AugFace (faceLinkAbstract K σ) r) :
    ((chainToPower K (q + r) (joinLinkBasis hσ hσcard τ) :
        ⋀[ℚ]^(q + r) (VertexModule (V := V))) :
      Exterior (V := V)) =
      Finsupp.basisSingleOne.ExteriorAlgebra σ *
        ((chainToPower (faceLinkAbstract K σ) r
            (Finsupp.single τ 1) :
          ⋀[ℚ]^r (VertexModule (V := V))) :
        Exterior (V := V)) := by
  subst q
  rw [joinLinkBasis, map_smul]
  change linkJoinSign σ τ •
      ((chainToPower K (σ.card + r)
          (Finsupp.single (joinLinkAugFace hσ rfl τ) 1) :
        ⋀[ℚ]^(σ.card + r) (VertexModule (V := V))) :
        Exterior (V := V)) = _
  rw [chainToPower_single_exteriorBasis,
    chainToPower_single_exteriorBasis]
  let σp : Set.powersetCard V σ.card := ⟨σ, rfl⟩
  have hmul := ExteriorAlgebra.basis_mul_of_disjoint
    (R := ℚ) (b := Finsupp.basisSingleOne) σp τ.1
      (faceLinkAbstract_disjoint τ)
  have hunion :
      (joinLinkAugFace hσ rfl τ).1 =
        Set.powersetCard.disjUnion
          (s := σp) (t := τ.1)
          (faceLinkAbstract_disjoint τ) := by
    apply Subtype.ext
    simp only [joinLinkAugFace_coe, Set.powersetCard.coe_disjUnion,
      Finset.disjUnion_eq_union]
    exact congrArg (· ∪ τ.1.1) (by rfl : σ = σp.1)
  rw [hunion]
  simpa [linkJoinSign, σp, Units.smul_def, Algebra.smul_def] using hmul.symm

omit [Fintype V] in
lemma chainToPower_joinLinkChain
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {q r : ℕ} (hσ : σ ∈ K.faces) (hσcard : σ.card = q)
    (x : Chain (faceLinkAbstract K σ) r) :
    ((chainToPower K (q + r)
        (joinLinkChain hσ hσcard x) :
      ⋀[ℚ]^(q + r) (VertexModule (V := V))) :
      Exterior (V := V)) =
      Finsupp.basisSingleOne.ExteriorAlgebra σ *
        ((chainToPower (faceLinkAbstract K σ) r x :
          ⋀[ℚ]^r (VertexModule (V := V))) :
        Exterior (V := V)) := by
  induction x using Finsupp.induction with
  | zero =>
      simp [joinLinkChain]
  | single_add τ a x hτ ha ih =>
      have hsingle :
          ((chainToPower K (q + r)
              (joinLinkChain hσ hσcard (Finsupp.single τ a)) :
            ⋀[ℚ]^(q + r) (VertexModule (V := V))) :
            Exterior (V := V)) =
          Finsupp.basisSingleOne.ExteriorAlgebra σ *
            ((chainToPower (faceLinkAbstract K σ) r
                (Finsupp.single τ a) :
              ⋀[ℚ]^r (VertexModule (V := V))) :
              Exterior (V := V)) := by
        rw [show Finsupp.single τ a = a • Finsupp.single τ 1 by simp]
        simp only [map_smul, Submodule.coe_smul]
        rw [Algebra.mul_smul_comm]
        congr 1
        rw [joinLinkChain, Finsupp.linearCombination_single, one_smul]
        exact chainToPower_joinLinkBasis hσ hσcard τ
      simpa only [map_add, Submodule.coe_add, mul_add] using
        congrArg₂ (fun u v : Exterior (V := V) => u + v) hsingle ih

/-! The augmented boundary is a graded derivation.  Mathlib exposes the
one-generator rule for Clifford contraction; this finite-product form is the
version needed for a whole joined face. -/

omit [Fintype V] [LinearOrder V] in
lemma contractLeft_ιMulti_mul
    (d : Module.Dual ℚ (VertexModule (V := V))) :
    ∀ (q : ℕ) (v : Fin q → VertexModule (V := V))
      (x : Exterior (V := V)),
      CliffordAlgebra.contractLeft d
          (ExteriorAlgebra.ιMulti ℚ q v * x) =
        CliffordAlgebra.contractLeft d
            (ExteriorAlgebra.ιMulti ℚ q v) * x +
          ((-1 : ℚ) ^ q) •
            (ExteriorAlgebra.ιMulti ℚ q v *
              CliffordAlgebra.contractLeft d x) := by
  intro q
  induction q with
  | zero =>
      intro v x
      simp [ExteriorAlgebra.ιMulti_zero_apply,
        CliffordAlgebra.contractLeft_one]
  | succ q ih =>
      intro v x
      rw [ExteriorAlgebra.ιMulti_succ_apply, mul_assoc,
        CliffordAlgebra.contractLeft_ι_mul,
        ih (Matrix.vecTail v) x,
        CliffordAlgebra.contractLeft_ι_mul, pow_succ]
      simp only [Algebra.smul_def]
      norm_num
      have hcomm :
          ExteriorAlgebra.ι ℚ (v 0) *
              ((-1 : Exterior (V := V)) ^ q) =
            ((-1 : Exterior (V := V)) ^ q) *
              ExteriorAlgebra.ι ℚ (v 0) := by
        exact ((Commute.neg_one_right
          (ExteriorAlgebra.ι ℚ (v 0))).pow_right q).eq
      have hmove :
          ExteriorAlgebra.ι ℚ (v 0) *
              (((-1 : Exterior (V := V)) ^ q) *
                (ExteriorAlgebra.ιMulti ℚ q (Matrix.vecTail v) *
                  CliffordAlgebra.contractLeft d x)) =
            ((-1 : Exterior (V := V)) ^ q) *
              (ExteriorAlgebra.ι ℚ (v 0) *
                (ExteriorAlgebra.ιMulti ℚ q (Matrix.vecTail v) *
                  CliffordAlgebra.contractLeft d x)) := by
        rw [← mul_assoc, hcomm, mul_assoc]
      rw [mul_add, hmove]
      noncomm_ring

omit [Fintype V] in
lemma contractLeft_exteriorBasis_mul
    (d : Module.Dual ℚ (VertexModule (V := V)))
    (σ : Finset V) (x : Exterior (V := V)) :
    CliffordAlgebra.contractLeft d
        (Finsupp.basisSingleOne.ExteriorAlgebra σ * x) =
      CliffordAlgebra.contractLeft d
          (Finsupp.basisSingleOne.ExteriorAlgebra σ) * x +
        ((-1 : ℚ) ^ σ.card) •
          (Finsupp.basisSingleOne.ExteriorAlgebra σ *
            CliffordAlgebra.contractLeft d x) := by
  rw [ExteriorAlgebra.basis_apply_ofCard
    (R := ℚ) (b := Finsupp.basisSingleOne) (s_card := rfl)]
  exact contractLeft_ιMulti_mul d σ.card
    (Finsupp.basisSingleOne ∘
      Set.powersetCard.ofFinEmbEquiv.symm
        (Set.powersetCard.ofCard rfl)) x

/-- The part of the boundary of a joined chain obtained by deleting vertices
of `σ`.  Every basis face in this chain belongs to the face deletion. -/
noncomputable def joinBoundaryFrontier
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {q : ℕ} (hσ : σ ∈ K.faces) (hσcard : σ.card = q)
    (r : ℕ) (x : Chain (faceLinkAbstract K σ) (r + 1)) :
    Chain K (q + r) :=
  boundary K (q + r) (joinLinkChain hσ hσcard x) -
    ((-1 : ℚ) ^ q) •
      joinLinkChain hσ hσcard
        (boundary (faceLinkAbstract K σ) r x)

omit [Fintype V] in
lemma chainToPower_joinBoundaryFrontier
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {q : ℕ} (hσ : σ ∈ K.faces) (hσcard : σ.card = q)
    (r : ℕ) (x : Chain (faceLinkAbstract K σ) (r + 1)) :
    ((chainToPower K (q + r)
        (joinBoundaryFrontier hσ hσcard r x) :
      ⋀[ℚ]^(q + r) (VertexModule (V := V))) :
      Exterior (V := V)) =
      CliffordAlgebra.contractLeft (augmentation (V := V))
          (Finsupp.basisSingleOne.ExteriorAlgebra σ) *
        ((chainToPower (faceLinkAbstract K σ) (r + 1) x :
          ⋀[ℚ]^(r + 1) (VertexModule (V := V))) :
        Exterior (V := V)) := by
  rw [joinBoundaryFrontier, map_sub, map_smul]
  have houter := congrArg Subtype.val
    (chainToPower_boundary K (q + r)
      (joinLinkChain hσ hσcard x))
  have hinner := congrArg Subtype.val
    (chainToPower_boundary (faceLinkAbstract K σ) r x)
  change
    (((chainToPower K (q + r)
        (boundary K (q + r) (joinLinkChain hσ hσcard x)) :
      ⋀[ℚ]^(q + r) (VertexModule (V := V))) :
      Exterior (V := V))) =
      CliffordAlgebra.contractLeft (augmentation (V := V))
        (((chainToPower K (q + (r + 1))
          (joinLinkChain hσ hσcard x) :
        ⋀[ℚ]^(q + (r + 1)) (VertexModule (V := V))) :
        Exterior (V := V))) at houter
  change
    (((chainToPower (faceLinkAbstract K σ) r
        (boundary (faceLinkAbstract K σ) r x) :
      ⋀[ℚ]^r (VertexModule (V := V))) :
      Exterior (V := V))) =
      CliffordAlgebra.contractLeft (augmentation (V := V))
        (((chainToPower (faceLinkAbstract K σ) (r + 1) x :
          ⋀[ℚ]^(r + 1) (VertexModule (V := V))) :
          Exterior (V := V))) at hinner
  rw [chainToPower_joinLinkChain
    (q := q) (r := r + 1) hσ hσcard] at houter
  change
    (((chainToPower K (q + r)
        (boundary K (q + r) (joinLinkChain hσ hσcard x)) :
      ⋀[ℚ]^(q + r) (VertexModule (V := V))) :
      Exterior (V := V))) -
      ((-1 : ℚ) ^ q) •
        (((chainToPower K (q + r)
            (joinLinkChain hσ hσcard
              (boundary (faceLinkAbstract K σ) r x)) :
          ⋀[ℚ]^(q + r) (VertexModule (V := V))) :
          Exterior (V := V))) = _
  rw [chainToPower_joinLinkChain
    (q := q) (r := r) hσ hσcard]
  rw [houter, hinner]
  have hderiv := contractLeft_exteriorBasis_mul
    (augmentation (V := V)) σ
    (((chainToPower (faceLinkAbstract K σ) (r + 1) x :
      ⋀[ℚ]^(r + 1) (VertexModule (V := V))) :
      Exterior (V := V)))
  rw [hσcard] at hderiv
  rw [hderiv]
  module

/-! ### Chains in a face deletion -/

def AvoidsFace (σ : Finset V) {K : PreAbstractSimplicialComplex V}
    {n : ℕ} (s : AugFace K n) : Prop :=
  ¬σ ⊆ s.1.1

omit [Fintype V] in
lemma avoidsFace_faceDrop
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {n : ℕ} {s : AugFace K (n + 1)}
    (hs : AvoidsFace σ s) (i : Fin (n + 1)) :
    AvoidsFace σ (faceDrop s i) := by
  intro hσ
  exact hs (hσ.trans (faceDrop_subset s i))

omit [Fintype V] in
lemma goodSupported_boundary_avoids
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {n : ℕ} {x : Chain K (n + 1)}
    (hx : GoodSupported (AvoidsFace σ) x) :
    GoodSupported (AvoidsFace σ) (boundary K n x) := by
  induction x using Finsupp.induction with
  | zero =>
      simp [goodSupported_zero]
  | single_add s a x hs ha ih =>
      have hxs : x s = 0 := by
        by_contra h
        exact hs (Finsupp.mem_support_iff.mpr h)
      have hsa : s ∈ (Finsupp.single s a + x).support := by
        rw [Finsupp.mem_support_iff]
        simp [hxs, ha]
      have hsavoid : AvoidsFace σ s := hx s hsa
      have hxavoid : GoodSupported (AvoidsFace σ) x := by
        intro t ht
        apply hx t
        rw [Finsupp.mem_support_iff] at ht ⊢
        have hts : t ≠ s := by
          intro h
          subst t
          exact hs (Finsupp.mem_support_iff.mpr ht)
        simp [hts, ht]
      rw [map_add]
      apply goodSupported_add
      · rw [show Finsupp.single s a = a • Finsupp.single s 1 by simp,
          map_smul]
        apply goodSupported_smul
        rw [show boundary K n (Finsupp.single s 1) =
          boundaryBasis n s by simp [boundary]]
        rw [boundaryBasis]
        apply goodSupported_sum
        intro i _
        apply goodSupported_smul
        intro t ht
        rw [Finsupp.mem_support_iff] at ht
        have hteq : t = faceDrop s i := by
          by_contra hne
          simp [hne] at ht
        subst t
        exact avoidsFace_faceDrop hsavoid i
      · exact ih hxavoid

/-- Forget that an augmented face belongs to the face deletion. -/
def deletionAugFaceInclusion
    {K : PreAbstractSimplicialComplex V} {σ : Finset V} {n : ℕ}
    (s : AugFace (faceDeletionAbstract K σ) n) : AugFace K n :=
  ⟨s.1, by
    rcases s.2 with hn | hs
    · exact Or.inl hn
    · exact Or.inr
        ((mem_faceDeletionAbstract_faces K σ s.1.1).mp hs).1⟩

omit [Fintype V] [LinearOrder V] in
lemma deletionAugFaceInclusion_injective
    {K : PreAbstractSimplicialComplex V} {σ : Finset V} {n : ℕ} :
    Function.Injective
      (deletionAugFaceInclusion :
        AugFace (faceDeletionAbstract K σ) n → AugFace K n) := by
  intro s t h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun u : AugFace K n => u.1.1) h

omit [Fintype V] [LinearOrder V] in
lemma deletionAugFaceInclusion_avoids
    {K : PreAbstractSimplicialComplex V} {σ : Finset V} {n : ℕ}
    (hσne : σ.Nonempty)
    (s : AugFace (faceDeletionAbstract K σ) n) :
    AvoidsFace σ (deletionAugFaceInclusion s) := by
  by_cases hn : n = 0
  · have hsEmpty : s.1.1 = ∅ :=
      Finset.card_eq_zero.mp (hn ▸ s.1.2)
    intro hσ
    change σ ⊆ s.1.1 at hσ
    rw [hsEmpty] at hσ
    exact hσne.ne_empty (Finset.subset_empty.mp hσ)
  · exact (mem_faceDeletionAbstract_faces K σ s.1.1).mp
      (s.2.resolve_left hn) |>.2

/-- Regard chains of the abstract face deletion as chains of the original
complex.  Since both complexes use the same ordered vertex type, this is a
literal oriented-basis inclusion. -/
noncomputable def deletionChainInclusion
    {K : PreAbstractSimplicialComplex V} (σ : Finset V) (n : ℕ) :
    Chain (faceDeletionAbstract K σ) n →ₗ[ℚ] Chain K n :=
  Finsupp.lmapDomain ℚ ℚ
    (deletionAugFaceInclusion :
      AugFace (faceDeletionAbstract K σ) n → AugFace K n)

omit [Fintype V] [LinearOrder V] in
lemma deletionChainInclusion_single
    {K : PreAbstractSimplicialComplex V} {σ : Finset V} {n : ℕ}
    (s : AugFace (faceDeletionAbstract K σ) n) (a : ℚ) :
    deletionChainInclusion σ n (Finsupp.single s a) =
      Finsupp.single (deletionAugFaceInclusion s) a := by
  simp [deletionChainInclusion]

omit [Fintype V] in
lemma chainToPower_deletionChainInclusion
    {K : PreAbstractSimplicialComplex V} (σ : Finset V) (n : ℕ)
    (x : Chain (faceDeletionAbstract K σ) n) :
    chainToPower K n (deletionChainInclusion σ n x) =
      chainToPower (faceDeletionAbstract K σ) n x := by
  induction x using Finsupp.induction with
  | zero =>
      simp [deletionChainInclusion]
  | single_add s a x hs ha ih =>
      simp only [map_add, ih]
      congr 1
      rw [deletionChainInclusion_single]
      rw [show Finsupp.single s a = a • Finsupp.single s 1 by simp,
        show Finsupp.single (deletionAugFaceInclusion s) a =
          a • Finsupp.single (deletionAugFaceInclusion s) 1 by simp]
      simp only [map_smul]
      congr 1
      apply Subtype.ext
      rw [chainToPower_single_exteriorBasis,
        chainToPower_single_exteriorBasis]
      rfl

omit [Fintype V] in
lemma deletionChainInclusion_boundary
    {K : PreAbstractSimplicialComplex V} (σ : Finset V)
    (n : ℕ) (x : Chain (faceDeletionAbstract K σ) (n + 1)) :
    deletionChainInclusion σ n
        (boundary (faceDeletionAbstract K σ) n x) =
      boundary K n (deletionChainInclusion σ (n + 1) x) := by
  apply chainToPower_injective K n
  rw [chainToPower_deletionChainInclusion,
    chainToPower_boundary, chainToPower_boundary,
    chainToPower_deletionChainInclusion]

omit [Fintype V] in
lemma deletionChainInclusion_injective
    {K : PreAbstractSimplicialComplex V} (σ : Finset V) (n : ℕ) :
    Function.Injective (deletionChainInclusion (K := K) σ n) := by
  intro x y hxy
  apply chainToPower_injective (faceDeletionAbstract K σ) n
  rw [← chainToPower_deletionChainInclusion σ n x,
    ← chainToPower_deletionChainInclusion σ n y, hxy]

omit [Fintype V] [LinearOrder V] in
lemma deletionChainInclusion_goodSupported
    {K : PreAbstractSimplicialComplex V} (σ : Finset V)
    (hσne : σ.Nonempty) (n : ℕ)
    (x : Chain (faceDeletionAbstract K σ) n) :
    GoodSupported (AvoidsFace σ)
      (deletionChainInclusion σ n x) := by
  induction x using Finsupp.induction with
  | zero =>
      simp [deletionChainInclusion, goodSupported_zero]
  | single_add s a x hs ha ih =>
      rw [map_add]
      apply goodSupported_add
      · rw [deletionChainInclusion_single]
        intro t ht
        rw [Finsupp.mem_support_iff] at ht
        have hteq : t = deletionAugFaceInclusion s := by
          by_contra hne
          simp [hne] at ht
        subst t
        exact deletionAugFaceInclusion_avoids hσne s
      · exact ih

def augFaceToDeletion
    {K : PreAbstractSimplicialComplex V} {σ : Finset V} {n : ℕ}
    (s : AugFace K n) (hs : AvoidsFace σ s) :
    AugFace (faceDeletionAbstract K σ) n :=
  ⟨s.1, by
    rcases s.2 with hn | hface
    · exact Or.inl hn
    · exact Or.inr
        ((mem_faceDeletionAbstract_faces K σ s.1.1).mpr
          ⟨hface, hs⟩)⟩

omit [Fintype V] [LinearOrder V] in
@[simp]
lemma deletionAugFaceInclusion_augFaceToDeletion
    {K : PreAbstractSimplicialComplex V} {σ : Finset V} {n : ℕ}
    (s : AugFace K n) (hs : AvoidsFace σ s) :
    deletionAugFaceInclusion (augFaceToDeletion s hs) = s := by
  apply Subtype.ext
  rfl

omit [Fintype V] [LinearOrder V] in
lemma exists_deletionChain_preimage
    {K : PreAbstractSimplicialComplex V} {σ : Finset V} {n : ℕ}
    {x : Chain K n} (hx : GoodSupported (AvoidsFace σ) x) :
    ∃ y : Chain (faceDeletionAbstract K σ) n,
      deletionChainInclusion σ n y = x := by
  induction x using Finsupp.induction with
  | zero =>
      exact ⟨0, by simp [deletionChainInclusion]⟩
  | single_add s a x hs ha ih =>
      have hxs : x s = 0 := by
        by_contra h
        exact hs (Finsupp.mem_support_iff.mpr h)
      have hsa : s ∈ (Finsupp.single s a + x).support := by
        rw [Finsupp.mem_support_iff]
        simp [hxs, ha]
      have hsavoid : AvoidsFace σ s := hx s hsa
      have hxavoid : GoodSupported (AvoidsFace σ) x := by
        intro t ht
        apply hx t
        rw [Finsupp.mem_support_iff] at ht ⊢
        have hts : t ≠ s := by
          intro h
          subst t
          exact hs (Finsupp.mem_support_iff.mpr ht)
        simp [hts, ht]
      obtain ⟨y, hy⟩ := ih hxavoid
      refine ⟨Finsupp.single (augFaceToDeletion s hsavoid) a + y, ?_⟩
      rw [map_add, deletionChainInclusion_single,
        deletionAugFaceInclusion_augFaceToDeletion, hy]

omit [Fintype V] in
/-- A cycle supported in a face deletion can be filled there whenever the
corresponding augmented homology group vanishes. -/
lemma exists_avoiding_boundary_of_deletionHomology_eq_zero
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    (hσne : σ.Nonempty) (n : ℕ) (x : Chain K n)
    (hxcycle : x ∈ augCycles K n)
    (hxavoid : GoodSupported (AvoidsFace σ) x)
    (hzero :
      ∀ z : AugHomology (faceDeletionAbstract K σ) n, z = 0) :
    ∃ y : Chain K (n + 1),
      boundary K n y = x ∧
        GoodSupported (AvoidsFace σ) y := by
  obtain ⟨xD, hxD⟩ := exists_deletionChain_preimage hxavoid
  have hxDcycle : xD ∈ augCycles (faceDeletionAbstract K σ) n := by
    cases n with
    | zero =>
        exact Submodule.mem_top
    | succ n =>
        change boundary (faceDeletionAbstract K σ) n xD = 0
        apply deletionChainInclusion_injective (K := K) σ n
        rw [map_zero, deletionChainInclusion_boundary, hxD]
        exact hxcycle
  let z : augCycles (faceDeletionAbstract K σ) n := ⟨xD, hxDcycle⟩
  have hz :
      (Submodule.Quotient.mk z :
        AugHomology (faceDeletionAbstract K σ) n) = 0 :=
    hzero _
  have hzmem :=
    (Submodule.Quotient.eq
      (augBoundariesInCycles (faceDeletionAbstract K σ) n)).mp hz
  have hxDboundary :
      xD ∈ augBoundaries (faceDeletionAbstract K σ) n := by
    change z.1 ∈ augBoundaries (faceDeletionAbstract K σ) n
    change (z - 0 : augCycles (faceDeletionAbstract K σ) n).1 ∈
      augBoundaries (faceDeletionAbstract K σ) n at hzmem
    simpa using hzmem
  obtain ⟨yD, hyD⟩ := hxDboundary
  refine ⟨deletionChainInclusion σ (n + 1) yD, ?_, ?_⟩
  · rw [← deletionChainInclusion_boundary, hyD, hxD]
  · exact deletionChainInclusion_goodSupported σ hσne (n + 1) yD

/-! ### Removing unused ambient vertices

A pre-abstract complex may be presented on a finite type containing elements
which are not vertices of any face.  Its augmented chains are unchanged after
restricting to the active vertex subtype.  The carrier proof below records
this without imposing an artificial equivalence of the two ambient types.
-/

def ActiveVertex (K : PreAbstractSimplicialComplex V) :=
  {v : V // ({v} : Finset V) ∈ K.faces}

noncomputable instance activeVertexFintype
    (K : PreAbstractSimplicialComplex V) :
    Fintype (ActiveVertex K) :=
  inferInstanceAs (Fintype {v : V // ({v} : Finset V) ∈ K.faces})

instance activeVertexLinearOrder
    (K : PreAbstractSimplicialComplex V) :
    LinearOrder (ActiveVertex K) :=
  inferInstanceAs (LinearOrder {v : V // ({v} : Finset V) ∈ K.faces})

def activeVertexEmbedding (K : PreAbstractSimplicialComplex V) :
    ActiveVertex K ↪ V :=
  ⟨Subtype.val, Subtype.val_injective⟩

def activeComplex (K : PreAbstractSimplicialComplex V) :
    PreAbstractSimplicialComplex (ActiveVertex K) where
  faces := {s | s.map (activeVertexEmbedding K) ∈ K.faces}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨Finset.map_nonempty.mp (K.isRelLowerSet_faces hs).1, ?_⟩
    intro t hts htne
    apply (K.isRelLowerSet_faces hs).2
    · exact Finset.map_subset_map.mpr hts
    · exact Finset.map_nonempty.mpr htne

omit [Fintype V] [LinearOrder V] in
@[simp]
lemma mem_activeComplex_faces
    (K : PreAbstractSimplicialComplex V)
    (s : Finset (ActiveVertex K)) :
    s ∈ (activeComplex K).faces ↔
      s.map (activeVertexEmbedding K) ∈ K.faces :=
  Iff.rfl

def activeVertexOfFace
    (K : PreAbstractSimplicialComplex V) (F : ComplexFace K)
    (v : F.1) : ActiveVertex K :=
  ⟨v.1, (K.isRelLowerSet_faces F.2).2
    (Finset.singleton_subset_iff.mpr v.2)
    (Finset.singleton_nonempty v.1)⟩

omit [Fintype V] [LinearOrder V] in
lemma activeVertexOfFace_injective
    (K : PreAbstractSimplicialComplex V) (F : ComplexFace K) :
    Function.Injective (activeVertexOfFace K F) := by
  intro v w h
  apply Subtype.ext
  exact congrArg (fun u : ActiveVertex K => u.1) h

def liftActiveFace
    (K : PreAbstractSimplicialComplex V) (F : ComplexFace K) :
    Finset (ActiveVertex K) :=
  F.1.attach.map
    ⟨activeVertexOfFace K F, activeVertexOfFace_injective K F⟩

omit [Fintype V] [LinearOrder V] in
lemma map_liftActiveFace
    (K : PreAbstractSimplicialComplex V) (F : ComplexFace K) :
    (liftActiveFace K F).map (activeVertexEmbedding K) = F.1 := by
  ext v
  simp only [liftActiveFace, Finset.map_map, Finset.mem_map, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨u, rfl⟩
    exact u.2
  · intro hv
    exact ⟨⟨v, hv⟩, rfl⟩

omit [Fintype V] [LinearOrder V] in
lemma liftActiveFace_mem
    (K : PreAbstractSimplicialComplex V) (F : ComplexFace K) :
    liftActiveFace K F ∈ (activeComplex K).faces := by
  rw [mem_activeComplex_faces, map_liftActiveFace]
  exact F.2

noncomputable def activeForwardCarrier
    (K : PreAbstractSimplicialComplex V) :
    FaceCarrier K (activeComplex K) where
  face := fun F => ⟨liftActiveFace K F, liftActiveFace_mem K F⟩
  mono := by
    intro F G hFG
    apply Finset.map_subset_map.mp
    rw [map_liftActiveFace, map_liftActiveFace]
    exact hFG

noncomputable def activeBackwardCarrier
    (K : PreAbstractSimplicialComplex V) :
    FaceCarrier (activeComplex K) K where
  face := fun F =>
    ⟨F.1.map (activeVertexEmbedding K),
      (mem_activeComplex_faces K F.1).mp F.2⟩
  mono := by
    intro F G hFG
    exact Finset.map_subset_map.mpr hFG

noncomputable def activeForwardChainMap
    (K : PreAbstractSimplicialComplex V) :
    AugChainMap K (activeComplex K) :=
  carriedAugChainMap (activeForwardCarrier K)

noncomputable def activeBackwardChainMap
    (K : PreAbstractSimplicialComplex V) :
    AugChainMap (activeComplex K) K :=
  carriedAugChainMap (activeBackwardCarrier K)

noncomputable def activeChainHomotopyEquiv
    (K : PreAbstractSimplicialComplex V) :
    AugChainHomotopyEquiv K (activeComplex K) := by
  let A := activeForwardCarrier K
  let B := activeBackwardCarrier K
  let f := activeForwardChainMap K
  let g := activeBackwardChainMap K
  have hgf : CarriedBy (identityFaceCarrier K) (g.comp f) := by
    apply carriedBy_monoCarrier (A := faceCarrierComp B A)
    · intro F v hv
      change v ∈
        (liftActiveFace K F).map (activeVertexEmbedding K) at hv
      rw [map_liftActiveFace] at hv
      exact hv
    · exact carriedBy_comp (carriedAugChainMap_carriedBy A)
        (carriedAugChainMap_carriedBy B)
  have hfg :
      CarriedBy (identityFaceCarrier (activeComplex K)) (f.comp g) := by
    apply carriedBy_monoCarrier (A := faceCarrierComp A B)
    · intro F v hv
      have hvmap : (activeVertexEmbedding K) v ∈
        (liftActiveFace K
          ⟨F.1.map (activeVertexEmbedding K),
            (mem_activeComplex_faces K F.1).mp F.2⟩).map
          (activeVertexEmbedding K) :=
        Finset.mem_map.mpr ⟨v, hv, rfl⟩
      rw [map_liftActiveFace] at hvmap
      obtain ⟨u, hu, huv⟩ := Finset.mem_map.mp hvmap
      have huv' : u = v := (activeVertexEmbedding K).injective huv
      subst u
      simpa [identityFaceCarrier] using hu
    · exact carriedBy_comp (carriedAugChainMap_carriedBy B)
        (carriedAugChainMap_carriedBy A)
  exact
    { hom := f
      inv := g
      inv_hom := carrierHomotopy (identityFaceCarrier K) _ _ hgf
        (identityAugChainMap_carriedBy K)
      hom_inv :=
        carrierHomotopy (identityFaceCarrier (activeComplex K)) _ _ hfg
          (identityAugChainMap_carriedBy (activeComplex K)) }

/-! ### The abstract and geometric models of a sphere face deletion -/

def activeDeletionGeometricVertex
    {d : ℕ} (X : FiniteSimplicialSphere d)
    (τ : Finset (Vertex X))
    (v : ActiveVertex (faceDeletionAbstract (vertexComplex X) τ)) :
    GeometricVertex
      (originalDeletionFiniteComplex X
        (τ.map (vertexEmbedding X))) := by
  let D := originalDeletionComplex X (τ.map (vertexEmbedding X))
  refine ⟨v.1.1, ?_⟩
  change v.1.1 ∈ D.vertices
  rw [Geometry.SimplicialComplex.vertices_eq]
  refine Set.mem_iUnion.mpr
    ⟨({v.1.1} : Finset (EuclideanSpace ℝ (Fin d))), ?_⟩
  refine Set.mem_iUnion.mpr ⟨?_, Finset.mem_singleton_self v.1.1⟩
  apply mem_originalDeletionComplex_faces.mpr
  have hvdel :=
    (mem_faceDeletionAbstract_faces (vertexComplex X) τ {v.1}).mp v.2
  refine ⟨?_, ?_⟩
  · simpa [vertexEmbedding] using
      (mem_vertexComplex_faces (X := X)).mp hvdel.1
  · intro hsub
    apply hvdel.2
    intro u hu
    have hu' :
        vertexEmbedding X u ∈
          ({v.1.1} : Finset (EuclideanSpace ℝ (Fin d))) :=
      hsub (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
    rw [Finset.mem_singleton] at hu' ⊢
    apply Subtype.ext
    simpa [vertexEmbedding] using hu'

lemma activeDeletionGeometricVertex_injective
    {d : ℕ} (X : FiniteSimplicialSphere d)
    (τ : Finset (Vertex X)) :
    Function.Injective (activeDeletionGeometricVertex X τ) := by
  intro v w h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg
    (fun u : GeometricVertex
      (originalDeletionFiniteComplex X
        (τ.map (vertexEmbedding X))) => u.1) h

lemma activeDeletionGeometricVertex_surjective
    {d : ℕ} (X : FiniteSimplicialSphere d)
    (τ : Finset (Vertex X)) :
    Function.Surjective (activeDeletionGeometricVertex X τ) := by
  intro w
  let D := originalDeletionComplex X (τ.map (vertexEmbedding X))
  have hwvertex : w.1 ∈ D.vertices := w.2
  rw [Geometry.SimplicialComplex.vertices_eq] at hwvertex
  obtain ⟨G, hGface, hwG⟩ := Set.mem_iUnion₂.mp hwvertex
  have hsingleton :
      ({w.1} : Finset (EuclideanSpace ℝ (Fin d))) ∈ D.faces :=
    D.down_closed hGface
      (Finset.singleton_subset_iff.mpr hwG)
      (Finset.singleton_nonempty w.1)
  have hprops :=
    (mem_originalDeletionComplex_faces (X := X)
      (σ := τ.map (vertexEmbedding X)) (G := {w.1})).mp hsingleton
  let v : Vertex X := ⟨w.1, by
    change w.1 ∈ X.K.vertices
    rw [Geometry.SimplicialComplex.vertices_eq]
    exact Set.mem_iUnion₂_of_mem hprops.1
      (Finset.mem_singleton_self w.1)⟩
  have hvdel :
      ({v} : Finset (Vertex X)) ∈
        (faceDeletionAbstract (vertexComplex X) τ).faces := by
    apply (mem_faceDeletionAbstract_faces
      (vertexComplex X) τ {v}).mpr
    refine ⟨?_, ?_⟩
    · apply (mem_vertexComplex_faces (X := X)).mpr
      simpa [v, vertexEmbedding] using hprops.1
    · intro hsub
      apply hprops.2
      intro y hy
      rw [Finset.mem_singleton]
      obtain ⟨u, hu, huy⟩ := Finset.mem_map.mp hy
      have huv : u = v := Finset.mem_singleton.mp (hsub hu)
      calc
        y = vertexEmbedding X u := huy.symm
        _ = vertexEmbedding X v := congrArg (vertexEmbedding X) huv
        _ = w.1 := by rfl
  let v' : ActiveVertex
      (faceDeletionAbstract (vertexComplex X) τ) :=
    ⟨v, hvdel⟩
  refine ⟨v', ?_⟩
  apply Subtype.ext
  change v.1 = w.1
  rfl

noncomputable def activeDeletionVertexEquiv
    {d : ℕ} (X : FiniteSimplicialSphere d)
    (τ : Finset (Vertex X)) :
    ActiveVertex (faceDeletionAbstract (vertexComplex X) τ) ≃
      GeometricVertex
        (originalDeletionFiniteComplex X
          (τ.map (vertexEmbedding X))) :=
  Equiv.ofBijective (activeDeletionGeometricVertex X τ)
    ⟨activeDeletionGeometricVertex_injective X τ,
      activeDeletionGeometricVertex_surjective X τ⟩

@[simp]
lemma activeDeletionVertexEquiv_coe
    {d : ℕ} (X : FiniteSimplicialSphere d)
    (τ : Finset (Vertex X))
    (v : ActiveVertex (faceDeletionAbstract (vertexComplex X) τ)) :
    (activeDeletionVertexEquiv X τ v).1 = v.1.1 := by
  rfl

lemma image_activeDeletionVertexEquiv_mem_faces_iff
    {d : ℕ} (X : FiniteSimplicialSphere d)
    (τ : Finset (Vertex X))
    (s : Finset
      (ActiveVertex (faceDeletionAbstract (vertexComplex X) τ))) :
    s.map (activeDeletionVertexEquiv X τ).toEmbedding ∈
        (abstractComplex
          (originalDeletionFiniteComplex X
            (τ.map (vertexEmbedding X)))).faces ↔
      s ∈
        (activeComplex
          (faceDeletionAbstract (vertexComplex X) τ)).faces := by
  rw [mem_abstractComplex_faces, mem_activeComplex_faces]
  have hmap :
      (s.map (activeDeletionVertexEquiv X τ).toEmbedding).map
          (geometricVertexEmbedding
            (originalDeletionFiniteComplex X
              (τ.map (vertexEmbedding X)))) =
        (s.map
          (activeVertexEmbedding
            (faceDeletionAbstract (vertexComplex X) τ))).map
          (vertexEmbedding X) := by
    ext x
    constructor
    · intro hx
      obtain ⟨w, hw, hwx⟩ := Finset.mem_map.mp hx
      obtain ⟨v, hv, hvw⟩ := Finset.mem_map.mp hw
      apply Finset.mem_map.mpr
      refine ⟨v.1,
        Finset.mem_map.mpr ⟨v, hv, rfl⟩, ?_⟩
      rw [← hwx, ← hvw]
      change v.1.1 = (activeDeletionVertexEquiv X τ v).1
      exact (activeDeletionVertexEquiv_coe X τ v).symm
    · intro hx
      obtain ⟨v, hv, hvx⟩ := Finset.mem_map.mp hx
      obtain ⟨w, hw, hwv⟩ := Finset.mem_map.mp hv
      apply Finset.mem_map.mpr
      refine ⟨activeDeletionVertexEquiv X τ w,
        Finset.mem_map.mpr ⟨w, hw, rfl⟩, ?_⟩
      rw [← hvx, ← hwv]
      change (activeDeletionVertexEquiv X τ w).1 = w.1.1
      exact activeDeletionVertexEquiv_coe X τ w
  rw [hmap]
  change
    (s.map
      (activeVertexEmbedding
        (faceDeletionAbstract (vertexComplex X) τ))).map
        (vertexEmbedding X) ∈
      (originalDeletionComplex X
        (τ.map (vertexEmbedding X))).faces ↔
      s.map
        (activeVertexEmbedding
          (faceDeletionAbstract (vertexComplex X) τ)) ∈
        (faceDeletionAbstract (vertexComplex X) τ).faces
  rw [mem_originalDeletionComplex_faces,
    mem_faceDeletionAbstract_faces, mem_vertexComplex_faces]
  simp only [Finset.map_subset_map]

noncomputable def activeDeletionRelabelEquiv
    {d : ℕ} (X : FiniteSimplicialSphere d)
    (τ : Finset (Vertex X)) :
    AugChainHomotopyEquiv
      (activeComplex
        (faceDeletionAbstract (vertexComplex X) τ))
      (abstractComplex
        (originalDeletionFiniteComplex X
          (τ.map (vertexEmbedding X)))) :=
  relabelChainHomotopyEquiv
    (activeComplex
      (faceDeletionAbstract (vertexComplex X) τ))
    (originalDeletionFiniteComplex X
      (τ.map (vertexEmbedding X)))
    (activeDeletionVertexEquiv X τ)
    (image_activeDeletionVertexEquiv_mem_faces_iff X τ)

lemma augHomology_finrank_faceDeletion_eq_zero
    {d n : ℕ} (X : FiniteSimplicialSphere d)
    (τ : Finset (Vertex X)) (hτ : τ ∈ (vertexComplex X).faces) :
    Module.finrank ℚ
      (AugHomology
        (faceDeletionAbstract (vertexComplex X) τ) n) = 0 := by
  have hactive :
      Module.finrank ℚ
          (AugHomology
            (faceDeletionAbstract (vertexComplex X) τ) n) =
        Module.finrank ℚ
          (AugHomology
            (activeComplex
              (faceDeletionAbstract (vertexComplex X) τ)) n) :=
    augHomology_finrank_eq_of_chainHomotopyEquiv
      (activeChainHomotopyEquiv
        (faceDeletionAbstract (vertexComplex X) τ)) n
  have hgeometric :
      Module.finrank ℚ
          (AugHomology
            (activeComplex
              (faceDeletionAbstract (vertexComplex X) τ)) n) =
        Module.finrank ℚ
          (AugHomology
            (abstractComplex
              (originalDeletionFiniteComplex X
                (τ.map (vertexEmbedding X)))) n) :=
    augHomology_finrank_eq_of_chainHomotopyEquiv
      (activeDeletionRelabelEquiv X τ) n
  rw [hactive, hgeometric]
  apply augHomology_finrank_originalDeletion_eq_zero
  exact hτ

lemma augHomology_faceDeletion_eq_zero
    {d n : ℕ} (X : FiniteSimplicialSphere d)
    (τ : Finset (Vertex X)) (hτ : τ ∈ (vertexComplex X).faces)
    (z : AugHomology
      (faceDeletionAbstract (vertexComplex X) τ) n) :
    z = 0 := by
  exact finrank_zero_iff_forall_zero.mp
    (augHomology_finrank_faceDeletion_eq_zero X τ hτ) z

omit [Fintype V] in
lemma exists_boundary_of_augHomology_eq_zero
    {K : PreAbstractSimplicialComplex V} (n : ℕ) (x : Chain K n)
    (hxcycle : x ∈ augCycles K n)
    (hzero : ∀ z : AugHomology K n, z = 0) :
    ∃ y : Chain K (n + 1), boundary K n y = x := by
  let z : augCycles K n := ⟨x, hxcycle⟩
  have hz :
      (Submodule.Quotient.mk z : AugHomology K n) = 0 :=
    hzero _
  have hzmem :=
    (Submodule.Quotient.eq (augBoundariesInCycles K n)).mp hz
  have hxboundary : x ∈ augBoundaries K n := by
    change z.1 ∈ augBoundaries K n
    change (z - 0 : augCycles K n).1 ∈ augBoundaries K n at hzmem
    simpa using hzmem
  exact hxboundary

lemma exists_boundary_in_vertexComplex
    {d n : ℕ} (X : FiniteSimplicialSphere d) (hn : n < d)
    (x : Chain (vertexComplex X) n)
    (hxcycle : x ∈ augCycles (vertexComplex X) n) :
    ∃ y : Chain (vertexComplex X) (n + 1),
      boundary (vertexComplex X) n y = x := by
  apply exists_boundary_of_augHomology_eq_zero n x hxcycle
  exact finrank_zero_iff_forall_zero.mp
    (augHomology_finrank_vertexComplex_eq_zero X hn)

lemma exists_avoiding_boundary_in_vertexComplex
    {d n : ℕ} (X : FiniteSimplicialSphere d)
    (τ : Finset (Vertex X)) (hτ : τ ∈ (vertexComplex X).faces)
    (x : Chain (vertexComplex X) n)
    (hxcycle : x ∈ augCycles (vertexComplex X) n)
    (hxavoid : GoodSupported (AvoidsFace τ) x) :
    ∃ y : Chain (vertexComplex X) (n + 1),
      boundary (vertexComplex X) n y = x ∧
        GoodSupported (AvoidsFace τ) y := by
  apply exists_avoiding_boundary_of_deletionHomology_eq_zero
    ((vertexComplex X).isRelLowerSet_faces hτ).1 n x
    hxcycle hxavoid
  exact augHomology_faceDeletion_eq_zero X τ hτ

/-! ### An explicit model for the deletion-supported frontier -/

def augFaceOfFace
    {K : PreAbstractSimplicialComplex V} (F : ComplexFace K) :
    AugFace K F.1.card :=
  ⟨⟨F.1, rfl⟩, Or.inr F.2⟩

omit [Fintype V] [LinearOrder V] in
lemma augFaceOfFace_coe
    {K : PreAbstractSimplicialComplex V} (F : ComplexFace K) :
    (augFaceOfFace F).1.1 = F.1 :=
  rfl

omit [Fintype V] [LinearOrder V] in
lemma subface_link_disjoint
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {p r : ℕ} (a : AugFace K p) (ha : a.1.1 ⊆ σ)
    (τ : AugFace (faceLinkAbstract K σ) r) :
    Disjoint a.1.1 τ.1.1 :=
  (faceLinkAbstract_disjoint τ).mono_left ha

omit [Fintype V] [LinearOrder V] in
lemma subface_link_union_card
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {p r : ℕ} (a : AugFace K p) (ha : a.1.1 ⊆ σ)
    (τ : AugFace (faceLinkAbstract K σ) r) :
    (a.1.1 ∪ τ.1.1).card = p + r := by
  rw [Finset.card_union_of_disjoint
    (subface_link_disjoint a ha τ), a.1.2, τ.1.2]

def unionSubfaceLinkAugFace
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {p r : ℕ} (hσ : σ ∈ K.faces)
    (a : AugFace K p) (ha : a.1.1 ⊆ σ)
    (τ : AugFace (faceLinkAbstract K σ) r) :
    AugFace K (p + r) := by
  let u : Set.powersetCard V (p + r) :=
    ⟨a.1.1 ∪ τ.1.1, subface_link_union_card a ha τ⟩
  refine ⟨u, ?_⟩
  by_cases hzero : p + r = 0
  · exact Or.inl hzero
  · apply Or.inr
    apply (K.isRelLowerSet_faces
      (faceLinkAbstract_union_mem hσ τ)).2
    · exact Finset.union_subset_union ha Finset.Subset.rfl
    · apply Finset.card_pos.mp
      rw [subface_link_union_card a ha τ]
      exact Nat.pos_of_ne_zero hzero

omit [Fintype V] [LinearOrder V] in
@[simp]
lemma unionSubfaceLinkAugFace_coe
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {p r : ℕ} (hσ : σ ∈ K.faces)
    (a : AugFace K p) (ha : a.1.1 ⊆ σ)
    (τ : AugFace (faceLinkAbstract K σ) r) :
    (unionSubfaceLinkAugFace hσ a ha τ).1.1 =
      a.1.1 ∪ τ.1.1 :=
  rfl

def subfaceLinkUnionSign
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {p r : ℕ} (a : AugFace K p) (ha : a.1.1 ⊆ σ)
  (τ : AugFace (faceLinkAbstract K σ) r) : ℚ :=
  (((Set.powersetCard.permOfDisjoint
    (s := a.1) (t := τ.1)
    (subface_link_disjoint a ha τ)).sign : ℤ) : ℚ)

noncomputable def unionSubfaceLinkBasis
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {p r : ℕ} (hσ : σ ∈ K.faces)
    (a : AugFace K p) (ha : a.1.1 ⊆ σ)
    (τ : AugFace (faceLinkAbstract K σ) r) :
    Chain K (p + r) :=
  subfaceLinkUnionSign a ha τ •
    Finsupp.single (unionSubfaceLinkAugFace hσ a ha τ) 1

omit [Fintype V] in
lemma chainToPower_unionSubfaceLinkBasis
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {p r : ℕ} (hσ : σ ∈ K.faces)
    (a : AugFace K p) (ha : a.1.1 ⊆ σ)
    (τ : AugFace (faceLinkAbstract K σ) r) :
    ((chainToPower K (p + r)
        (unionSubfaceLinkBasis hσ a ha τ) :
      ⋀[ℚ]^(p + r) (VertexModule (V := V))) :
      Exterior (V := V)) =
      (((chainToPower K p (Finsupp.single a 1) :
        ⋀[ℚ]^p (VertexModule (V := V))) :
        Exterior (V := V))) *
      (((chainToPower (faceLinkAbstract K σ) r
          (Finsupp.single τ 1) :
        ⋀[ℚ]^r (VertexModule (V := V))) :
        Exterior (V := V))) := by
  rw [unionSubfaceLinkBasis, map_smul]
  change subfaceLinkUnionSign a ha τ •
      (((chainToPower K (p + r)
          (Finsupp.single
            (unionSubfaceLinkAugFace hσ a ha τ) 1) :
        ⋀[ℚ]^(p + r) (VertexModule (V := V))) :
        Exterior (V := V))) = _
  rw [chainToPower_single_exteriorBasis,
    chainToPower_single_exteriorBasis,
    chainToPower_single_exteriorBasis]
  have hmul := ExteriorAlgebra.basis_mul_of_disjoint
    (R := ℚ) (b := Finsupp.basisSingleOne) a.1 τ.1
      (subface_link_disjoint a ha τ)
  have hunion :
      (unionSubfaceLinkAugFace hσ a ha τ).1 =
        Set.powersetCard.disjUnion
          (s := a.1) (t := τ.1)
          (subface_link_disjoint a ha τ) := by
    apply Subtype.ext
    ext v
    simp [unionSubfaceLinkAugFace]
  rw [hunion]
  simpa [subfaceLinkUnionSign, Units.smul_def,
    Algebra.smul_def] using hmul.symm

omit [Fintype V] [LinearOrder V] in
lemma unionSubfaceLinkAugFace_avoids_of_card_succ
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {p r : ℕ} (hσ : σ ∈ K.faces) (hσcard : σ.card = p + 1)
    (a : AugFace K p) (ha : a.1.1 ⊆ σ)
    (τ : AugFace (faceLinkAbstract K σ) r) :
    AvoidsFace σ (unionSubfaceLinkAugFace hσ a ha τ) := by
  intro hcontains
  have hσa : σ ⊆ a.1.1 := by
    intro v hvσ
    have hvunion : v ∈ a.1.1 ∪ τ.1.1 := hcontains hvσ
    rw [Finset.mem_union] at hvunion
    rcases hvunion with hva | hvτ
    · exact hva
    · exact False.elim
        ((Finset.disjoint_left.mp (faceLinkAbstract_disjoint τ))
          hvσ hvτ)
  have hEq : a.1.1 = σ := Finset.Subset.antisymm ha hσa
  have hcard := congrArg Finset.card hEq
  rw [a.1.2, hσcard] at hcard
  omega

noncomputable def unionSupportedLinkBasis
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {p r : ℕ} (hσ : σ ∈ K.faces)
    (τ : AugFace (faceLinkAbstract K σ) r)
    (a : AugFace K p) : Chain K (p + r) := by
  classical
  by_cases ha : a.1.1 ⊆ σ
  · exact unionSubfaceLinkBasis hσ a ha τ
  · exact 0

noncomputable def unionSupportedLinkChain
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {p r : ℕ} (hσ : σ ∈ K.faces)
    (τ : AugFace (faceLinkAbstract K σ) r) :
    Chain K p →ₗ[ℚ] Chain K (p + r) :=
  Finsupp.linearCombination ℚ (unionSupportedLinkBasis hσ τ)

omit [Fintype V] in
lemma chainToPower_unionSupportedLinkChain
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {p r : ℕ} (hσ : σ ∈ K.faces)
    (τ : AugFace (faceLinkAbstract K σ) r)
    (x : Chain K p) (hx : SupportedIn σ x) :
    ((chainToPower K (p + r)
        (unionSupportedLinkChain hσ τ x) :
      ⋀[ℚ]^(p + r) (VertexModule (V := V))) :
      Exterior (V := V)) =
      (((chainToPower K p x :
        ⋀[ℚ]^p (VertexModule (V := V))) :
        Exterior (V := V))) *
      (((chainToPower (faceLinkAbstract K σ) r
          (Finsupp.single τ 1) :
        ⋀[ℚ]^r (VertexModule (V := V))) :
        Exterior (V := V))) := by
  induction x using Finsupp.induction with
  | zero =>
      simp [unionSupportedLinkChain]
  | single_add a c x ha hc ih =>
      have hxa : x a = 0 := by
        by_contra h
        exact ha (Finsupp.mem_support_iff.mpr h)
      have hac : a ∈ (Finsupp.single a c + x).support := by
        rw [Finsupp.mem_support_iff]
        simp [hxa, hc]
      have haσ : a.1.1 ⊆ σ := hx a hac
      have hxσ : SupportedIn σ x := by
        intro b hb
        apply hx b
        rw [Finsupp.mem_support_iff] at hb ⊢
        have hba : b ≠ a := by
          intro h
          subst b
          exact ha (Finsupp.mem_support_iff.mpr hb)
        simp [hba, hb]
      simp only [map_add]
      change
        ((((chainToPower K (p + r)
            (unionSupportedLinkChain hσ τ (Finsupp.single a c)) :
          ⋀[ℚ]^(p + r) (VertexModule (V := V))) :
          Exterior (V := V))) +
          (((chainToPower K (p + r)
            (unionSupportedLinkChain hσ τ x) :
          ⋀[ℚ]^(p + r) (VertexModule (V := V))) :
          Exterior (V := V))) =
        ((((chainToPower K p (Finsupp.single a c) :
          ⋀[ℚ]^p (VertexModule (V := V))) :
          Exterior (V := V))) +
          (((chainToPower K p x :
            ⋀[ℚ]^p (VertexModule (V := V))) :
            Exterior (V := V)))) *
          (((chainToPower (faceLinkAbstract K σ) r
              (Finsupp.single τ 1) :
            ⋀[ℚ]^r (VertexModule (V := V))) :
            Exterior (V := V))))
      rw [ih hxσ, add_mul]
      congr 1
      rw [show Finsupp.single a c = c • Finsupp.single a 1 by simp]
      simp only [map_smul]
      change c •
          (((chainToPower K (p + r)
              (unionSupportedLinkChain hσ τ
                (Finsupp.single a 1)) :
            ⋀[ℚ]^(p + r) (VertexModule (V := V))) :
            Exterior (V := V))) =
        (c •
          (((chainToPower K p (Finsupp.single a 1) :
            ⋀[ℚ]^p (VertexModule (V := V))) :
            Exterior (V := V)))) * _
      rw [Algebra.smul_mul_assoc]
      congr 1
      rw [unionSupportedLinkChain,
        Finsupp.linearCombination_single, one_smul,
        unionSupportedLinkBasis]
      simp only [dif_pos haσ]
      exact chainToPower_unionSubfaceLinkBasis hσ a haσ τ

omit [Fintype V] in
lemma unionSupportedLinkChain_goodSupported
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {p r : ℕ} (hσ : σ ∈ K.faces) (hσcard : σ.card = p + 1)
    (τ : AugFace (faceLinkAbstract K σ) r)
    (x : Chain K p) (hx : SupportedIn σ x) :
    GoodSupported (AvoidsFace σ)
      (unionSupportedLinkChain hσ τ x) := by
  induction x using Finsupp.induction with
  | zero =>
      simp [unionSupportedLinkChain, goodSupported_zero]
  | single_add a c x ha hc ih =>
      have hxa : x a = 0 := by
        by_contra h
        exact ha (Finsupp.mem_support_iff.mpr h)
      have hac : a ∈ (Finsupp.single a c + x).support := by
        rw [Finsupp.mem_support_iff]
        simp [hxa, hc]
      have haσ : a.1.1 ⊆ σ := hx a hac
      have hxσ : SupportedIn σ x := by
        intro b hb
        apply hx b
        rw [Finsupp.mem_support_iff] at hb ⊢
        have hba : b ≠ a := by
          intro h
          subst b
          exact ha (Finsupp.mem_support_iff.mpr hb)
        simp [hba, hb]
      rw [map_add]
      apply goodSupported_add
      · rw [show Finsupp.single a c = c • Finsupp.single a 1 by simp,
          map_smul]
        apply goodSupported_smul
        rw [unionSupportedLinkChain,
          Finsupp.linearCombination_single, one_smul,
          unionSupportedLinkBasis]
        simp only [dif_pos haσ]
        intro b hb
        rw [Finsupp.mem_support_iff] at hb
        have hbeq :
            b = unionSubfaceLinkAugFace hσ a haσ τ := by
          by_contra hne
          simp [unionSubfaceLinkBasis, hne] at hb
        subst b
        exact unionSubfaceLinkAugFace_avoids_of_card_succ
          hσ hσcard a haσ τ
      · exact ih hxσ

def augFaceOfSpecifiedFace
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {q : ℕ} (hσ : σ ∈ K.faces) (hσcard : σ.card = q) :
    AugFace K q :=
  ⟨⟨σ, hσcard⟩, Or.inr hσ⟩

omit [Fintype V] [LinearOrder V] in
@[simp]
lemma augFaceOfSpecifiedFace_coe
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {q : ℕ} (hσ : σ ∈ K.faces) (hσcard : σ.card = q) :
    (augFaceOfSpecifiedFace hσ hσcard).1.1 = σ :=
  rfl

omit [Fintype V] [LinearOrder V] in
lemma frontierDegree_eq (p r : ℕ) :
    p + (r + 1) = (p + 1) + r := by
  omega

omit [Fintype V] in
lemma chainToPower_transport
    {K : PreAbstractSimplicialComplex V} {n m : ℕ}
    (h : n = m) (x : Chain K n) :
    ((chainToPower K m (h ▸ x) :
        ⋀[ℚ]^m (VertexModule (V := V))) :
      Exterior (V := V)) =
      ((chainToPower K n x :
          ⋀[ℚ]^n (VertexModule (V := V))) :
        Exterior (V := V)) := by
  subst m
  rfl

omit [Fintype V] [LinearOrder V] in
lemma goodSupported_avoids_transport
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {n m : ℕ} (h : n = m) (x : Chain K n)
    (hx : GoodSupported (AvoidsFace σ) x) :
    GoodSupported (AvoidsFace σ) (h ▸ x) := by
  subst m
  exact hx

omit [Fintype V] in
lemma boundary_specifiedFace_supported
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {p : ℕ} (hσ : σ ∈ K.faces) (hσcard : σ.card = p + 1) :
    SupportedIn σ
      (boundary K p
        (Finsupp.single (augFaceOfSpecifiedFace hσ hσcard) 1)) := by
  rw [show boundary K p
      (Finsupp.single (augFaceOfSpecifiedFace hσ hσcard) 1) =
    boundaryBasis p (augFaceOfSpecifiedFace hσ hσcard) by
      simp [boundary]]
  rw [boundaryBasis]
  apply Finset.sum_induction _
    (SupportedIn (K := K) (n := p) σ)
    (fun _ _ => supportedIn_add) (supportedIn_zero _)
  intro i _
  apply supportedIn_smul
  intro t ht
  rw [Finsupp.mem_support_iff] at ht
  have hteq :
      t = faceDrop (augFaceOfSpecifiedFace hσ hσcard) i := by
    by_contra hne
    simp [hne] at ht
  subst t
  exact (faceDrop_subset (augFaceOfSpecifiedFace hσ hσcard) i).trans
    (by
      intro v hv
      exact hv)

noncomputable def explicitFrontierBasis
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {p r : ℕ} (hσ : σ ∈ K.faces) (hσcard : σ.card = p + 1)
    (τ : AugFace (faceLinkAbstract K σ) (r + 1)) :
    Chain K ((p + 1) + r) := by
  exact (frontierDegree_eq p r) ▸
    unionSupportedLinkChain hσ τ
      (boundary K p
        (Finsupp.single
          (augFaceOfSpecifiedFace hσ hσcard) 1))

noncomputable def explicitFrontierChain
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {p r : ℕ} (hσ : σ ∈ K.faces) (hσcard : σ.card = p + 1) :
    Chain (faceLinkAbstract K σ) (r + 1) →ₗ[ℚ]
      Chain K ((p + 1) + r) :=
  Finsupp.linearCombination ℚ
    (explicitFrontierBasis hσ hσcard)

omit [Fintype V] in
lemma chainToPower_explicitFrontierBasis
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {p r : ℕ} (hσ : σ ∈ K.faces) (hσcard : σ.card = p + 1)
    (τ : AugFace (faceLinkAbstract K σ) (r + 1)) :
    ((chainToPower K ((p + 1) + r)
        (explicitFrontierBasis hσ hσcard τ) :
      ⋀[ℚ]^((p + 1) + r) (VertexModule (V := V))) :
      Exterior (V := V)) =
      CliffordAlgebra.contractLeft (augmentation (V := V))
          (Finsupp.basisSingleOne.ExteriorAlgebra σ) *
        (((chainToPower (faceLinkAbstract K σ) (r + 1)
            (Finsupp.single τ 1) :
          ⋀[ℚ]^(r + 1) (VertexModule (V := V))) :
          Exterior (V := V))) := by
  rw [explicitFrontierBasis]
  rw [chainToPower_transport]
  have hunion := chainToPower_unionSupportedLinkChain
    hσ τ
    (boundary K p
      (Finsupp.single
        (augFaceOfSpecifiedFace hσ hσcard) 1))
    (boundary_specifiedFace_supported hσ hσcard)
  have hboundary := congrArg Subtype.val
    (chainToPower_boundary K p
      (Finsupp.single
        (augFaceOfSpecifiedFace hσ hσcard) 1))
  change
    (((chainToPower K p
        (boundary K p
          (Finsupp.single
            (augFaceOfSpecifiedFace hσ hσcard) 1)) :
      ⋀[ℚ]^p (VertexModule (V := V))) :
      Exterior (V := V))) =
      CliffordAlgebra.contractLeft (augmentation (V := V))
        (((chainToPower K (p + 1)
          (Finsupp.single
            (augFaceOfSpecifiedFace hσ hσcard) 1) :
        ⋀[ℚ]^(p + 1) (VertexModule (V := V))) :
        Exterior (V := V))) at hboundary
  rw [chainToPower_single_exteriorBasis] at hboundary
  simpa only [Nat.succ_add, Nat.add_succ, Nat.add_assoc,
    augFaceOfSpecifiedFace_coe] using
    (hunion.trans (congrArg
      (fun z : Exterior (V := V) =>
        z *
          (((chainToPower (faceLinkAbstract K σ) (r + 1)
            (Finsupp.single τ 1) :
            ⋀[ℚ]^(r + 1) (VertexModule (V := V))) :
            Exterior (V := V))))
      hboundary))

omit [Fintype V] in
lemma chainToPower_explicitFrontierChain
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {p r : ℕ} (hσ : σ ∈ K.faces) (hσcard : σ.card = p + 1)
    (x : Chain (faceLinkAbstract K σ) (r + 1)) :
    ((chainToPower K ((p + 1) + r)
        (explicitFrontierChain hσ hσcard x) :
      ⋀[ℚ]^((p + 1) + r) (VertexModule (V := V))) :
      Exterior (V := V)) =
      CliffordAlgebra.contractLeft (augmentation (V := V))
          (Finsupp.basisSingleOne.ExteriorAlgebra σ) *
        (((chainToPower (faceLinkAbstract K σ) (r + 1) x :
          ⋀[ℚ]^(r + 1) (VertexModule (V := V))) :
          Exterior (V := V))) := by
  induction x using Finsupp.induction with
  | zero =>
      simp [explicitFrontierChain]
  | single_add τ a x hτ ha ih =>
      simp only [map_add]
      change
        ((((chainToPower K ((p + 1) + r)
            (explicitFrontierChain hσ hσcard
              (Finsupp.single τ a)) :
          ⋀[ℚ]^((p + 1) + r) (VertexModule (V := V))) :
          Exterior (V := V))) +
          (((chainToPower K ((p + 1) + r)
            (explicitFrontierChain hσ hσcard x) :
          ⋀[ℚ]^((p + 1) + r) (VertexModule (V := V))) :
          Exterior (V := V))) =
        CliffordAlgebra.contractLeft (augmentation (V := V))
            (Finsupp.basisSingleOne.ExteriorAlgebra σ) *
          ((((chainToPower (faceLinkAbstract K σ) (r + 1)
              (Finsupp.single τ a) :
            ⋀[ℚ]^(r + 1) (VertexModule (V := V))) :
            Exterior (V := V))) +
            (((chainToPower (faceLinkAbstract K σ) (r + 1) x :
              ⋀[ℚ]^(r + 1) (VertexModule (V := V))) :
              Exterior (V := V)))))
      rw [ih, mul_add]
      congr 1
      rw [show Finsupp.single τ a = a • Finsupp.single τ 1 by simp]
      simp only [map_smul]
      change a •
          (((chainToPower K ((p + 1) + r)
              (explicitFrontierChain hσ hσcard
                (Finsupp.single τ 1)) :
            ⋀[ℚ]^((p + 1) + r) (VertexModule (V := V))) :
            Exterior (V := V))) =
        _ * (a •
          (((chainToPower (faceLinkAbstract K σ) (r + 1)
              (Finsupp.single τ 1) :
            ⋀[ℚ]^(r + 1) (VertexModule (V := V))) :
            Exterior (V := V))))
      rw [Algebra.mul_smul_comm]
      congr 1
      rw [explicitFrontierChain,
        Finsupp.linearCombination_single, one_smul]
      exact chainToPower_explicitFrontierBasis hσ hσcard τ

omit [Fintype V] in
lemma explicitFrontierChain_goodSupported
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {p r : ℕ} (hσ : σ ∈ K.faces) (hσcard : σ.card = p + 1)
    (x : Chain (faceLinkAbstract K σ) (r + 1)) :
    GoodSupported (AvoidsFace σ)
      (explicitFrontierChain hσ hσcard x) := by
  induction x using Finsupp.induction with
  | zero =>
      simp [explicitFrontierChain, goodSupported_zero]
  | single_add τ a x hτ ha ih =>
      rw [map_add]
      apply goodSupported_add
      · rw [show Finsupp.single τ a = a • Finsupp.single τ 1 by simp,
          map_smul]
        apply goodSupported_smul
        rw [explicitFrontierChain,
          Finsupp.linearCombination_single, one_smul,
          explicitFrontierBasis]
        apply goodSupported_avoids_transport (frontierDegree_eq p r)
        exact unionSupportedLinkChain_goodSupported
          hσ hσcard τ _
            (boundary_specifiedFace_supported hσ hσcard)
      · exact ih

omit [Fintype V] in
lemma explicitFrontierChain_eq_joinBoundaryFrontier
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {p r : ℕ} (hσ : σ ∈ K.faces) (hσcard : σ.card = p + 1)
    (x : Chain (faceLinkAbstract K σ) (r + 1)) :
    explicitFrontierChain hσ hσcard x =
      joinBoundaryFrontier hσ hσcard r x := by
  apply chainToPower_injective K ((p + 1) + r)
  apply Subtype.ext
  rw [chainToPower_explicitFrontierChain,
    chainToPower_joinBoundaryFrontier]

omit [Fintype V] in
lemma joinBoundaryFrontier_goodSupported
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {p r : ℕ} (hσ : σ ∈ K.faces) (hσcard : σ.card = p + 1)
    (x : Chain (faceLinkAbstract K σ) (r + 1)) :
    GoodSupported (AvoidsFace σ)
      (joinBoundaryFrontier hσ hσcard r x) := by
  rw [← explicitFrontierChain_eq_joinBoundaryFrontier
    hσ hσcard x]
  exact explicitFrontierChain_goodSupported hσ hσcard x

/-! ### Splitting an ambient chain along a face

Every basis face in degree `q + r` either avoids `σ`, or is uniquely the
union of `σ` and an augmented `r`-face of the link.  The following lemmas
record this basis decomposition, including the orientation scalar used by
`joinLinkChain`.
-/

def removeJoinedAugFace
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {q r : ℕ} (_hσ : σ ∈ K.faces) (hσcard : σ.card = q)
    (t : AugFace K (q + r)) (ht : σ ⊆ t.1.1) :
    AugFace (faceLinkAbstract K σ) r := by
  have hcard : (t.1.1 \ σ).card = r := by
    rw [Finset.card_sdiff_of_subset ht, t.1.2, hσcard]
    omega
  refine ⟨⟨t.1.1 \ σ, hcard⟩, ?_⟩
  by_cases hr : r = 0
  · exact Or.inl hr
  · apply Or.inr
    apply (mem_faceLinkAbstract_faces K σ (t.1.1 \ σ)).mpr
    refine ⟨?_, ?_, ?_⟩
    · exact Finset.card_pos.mp (by rw [hcard]; omega)
    · rw [Finset.disjoint_left]
      intro v hvσ hvdiff
      exact (Finset.mem_sdiff.mp hvdiff).2 hvσ
    · rw [Finset.union_sdiff_of_subset ht]
      exact t.2.resolve_left (by omega)

omit [Fintype V] [LinearOrder V] in
lemma joinLinkAugFace_removeJoinedAugFace
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {q r : ℕ} (hσ : σ ∈ K.faces) (hσcard : σ.card = q)
    (t : AugFace K (q + r)) (ht : σ ⊆ t.1.1) :
    joinLinkAugFace hσ hσcard
        (removeJoinedAugFace hσ hσcard t ht) = t := by
  apply Subtype.ext
  apply Subtype.ext
  change σ ∪ (t.1.1 \ σ) = t.1.1
  exact Finset.union_sdiff_of_subset ht

omit [Fintype V] in
lemma joinLinkChain_single
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {q r : ℕ} (hσ : σ ∈ K.faces) (hσcard : σ.card = q)
    (t : AugFace (faceLinkAbstract K σ) r) (a : ℚ) :
    joinLinkChain hσ hσcard (Finsupp.single t a) =
      Finsupp.single (joinLinkAugFace hσ hσcard t)
        (linkJoinSign σ t * a) := by
  rw [show Finsupp.single t a = a • Finsupp.single t 1 by simp,
    map_smul, joinLinkChain, Finsupp.linearCombination_single, one_smul,
    joinLinkBasis, smul_smul]
  ext u
  by_cases hu : u = joinLinkAugFace hσ hσcard t
  · subst u
    simp [mul_comm]
  · simp [hu]

omit [Fintype V] in
lemma joinLinkChain_apply_joinLinkAugFace
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {q r : ℕ} (hσ : σ ∈ K.faces) (hσcard : σ.card = q)
    (x : Chain (faceLinkAbstract K σ) r)
    (t : AugFace (faceLinkAbstract K σ) r) :
    joinLinkChain hσ hσcard x (joinLinkAugFace hσ hσcard t) =
      linkJoinSign σ t * x t := by
  induction x using Finsupp.induction with
  | zero =>
      simp
  | single_add u a x hu ha ih =>
      rw [map_add, Finsupp.add_apply, ih, joinLinkChain_single]
      by_cases hut : u = t
      · subst u
        simp
        ring
      · have hjne :
            joinLinkAugFace hσ hσcard u ≠
              joinLinkAugFace hσ hσcard t :=
          fun h => hut (joinLinkAugFace_injective hσ hσcard h)
        simp [hut, hjne]

omit [Fintype V] in
lemma joinLinkChain_injective
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {q r : ℕ} (hσ : σ ∈ K.faces) (hσcard : σ.card = q) :
    Function.Injective
      (joinLinkChain hσ hσcard :
        Chain (faceLinkAbstract K σ) r → Chain K (q + r)) := by
  intro x y hxy
  ext t
  have ht := DFunLike.congr_fun hxy (joinLinkAugFace hσ hσcard t)
  rw [joinLinkChain_apply_joinLinkAugFace,
    joinLinkChain_apply_joinLinkAugFace] at ht
  exact mul_left_cancel₀ (linkJoinSign_ne_zero σ t) ht

def ContainsFace (σ : Finset V)
    {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (s : AugFace K n) : Prop :=
  σ ⊆ s.1.1

omit [Fintype V] in
lemma joinLinkChain_goodSupported_contains
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {q r : ℕ} (hσ : σ ∈ K.faces) (hσcard : σ.card = q)
    (x : Chain (faceLinkAbstract K σ) r) :
    GoodSupported (ContainsFace σ)
      (joinLinkChain hσ hσcard x) := by
  induction x using Finsupp.induction with
  | zero =>
      simp [goodSupported_zero]
  | single_add t a x ht ha ih =>
      rw [map_add]
      apply goodSupported_add
      · rw [joinLinkChain_single]
        intro u hu
        rw [Finsupp.mem_support_iff] at hu
        have hueq : u = joinLinkAugFace hσ hσcard t := by
          by_contra hne
          simp [hne] at hu
        subst u
        exact Finset.subset_union_left
      · exact ih

omit [Fintype V] [LinearOrder V] in
lemma eq_zero_of_goodSupported_contains_and_avoids
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {n : ℕ} {x : Chain K n}
    (hcontains : GoodSupported (ContainsFace σ) x)
    (havoids : GoodSupported (AvoidsFace σ) x) :
    x = 0 := by
  ext t
  by_contra ht
  have htsupp : t ∈ x.support := Finsupp.mem_support_iff.mpr ht
  exact (havoids t htsupp) (hcontains t htsupp)

omit [Fintype V] in
lemma joinLinkChain_eq_zero_of_goodSupported_avoids
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {q r : ℕ} (hσ : σ ∈ K.faces) (hσcard : σ.card = q)
    (x : Chain (faceLinkAbstract K σ) r)
    (havoids : GoodSupported (AvoidsFace σ)
      (joinLinkChain hσ hσcard x)) :
    x = 0 := by
  apply joinLinkChain_injective hσ hσcard
  rw [map_zero]
  exact eq_zero_of_goodSupported_contains_and_avoids
    (joinLinkChain_goodSupported_contains hσ hσcard x) havoids

omit [Fintype V] in
lemma exists_joinLinkChain_add_avoiding
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {q r : ℕ} (hσ : σ ∈ K.faces) (hσcard : σ.card = q)
    (b : Chain K (q + r)) :
    ∃ c : Chain (faceLinkAbstract K σ) r,
      ∃ a : Chain K (q + r),
        b = joinLinkChain hσ hσcard c + a ∧
          GoodSupported (AvoidsFace σ) a := by
  induction b using Finsupp.induction with
  | zero =>
      exact ⟨0, 0, by simp, goodSupported_zero _⟩
  | single_add t z b ht hz ih =>
      obtain ⟨c, a, hdecomp, ha⟩ := ih
      by_cases htcontains : σ ⊆ t.1.1
      · let u := removeJoinedAugFace hσ hσcard t htcontains
        let w : ℚ := z / linkJoinSign σ u
        refine ⟨Finsupp.single u w + c, a, ?_, ha⟩
        have hsingle :
            joinLinkChain hσ hσcard (Finsupp.single u w) =
              Finsupp.single t z := by
          rw [joinLinkChain_single,
            joinLinkAugFace_removeJoinedAugFace]
          ext v
          by_cases hvt : v = t
          · subst v
            simp [w]
            field_simp [linkJoinSign_ne_zero σ u]
          · simp [hvt]
        rw [map_add, hsingle, hdecomp]
        abel
      · refine ⟨c, Finsupp.single t z + a, ?_, ?_⟩
        · rw [hdecomp]
          abel
        · apply goodSupported_add
          · intro u hu
            rw [Finsupp.mem_support_iff] at hu
            have hueq : u = t := by
              by_contra hne
              simp [hne] at hu
            subst u
            exact htcontains
          · exact ha

omit [Fintype V] in
lemma boundary_mem_augCycles
    {K : PreAbstractSimplicialComplex V} (n : ℕ)
    (x : Chain K (n + 1)) :
    boundary K n x ∈ augCycles K n := by
  cases n with
  | zero =>
      exact Submodule.mem_top
  | succ n =>
      change boundary K n (boundary K (n + 1) x) = 0
      exact boundary_sq K n x

omit [Fintype V] [LinearOrder V] in
lemma goodSupported_avoids_of_supported_card_succ
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {p : ℕ} (hσcard : σ.card = p + 1)
    (x : Chain K p) (hx : SupportedIn σ x) :
    GoodSupported (AvoidsFace σ) x := by
  intro t ht hσt
  have htσ := hx t ht
  have heq : t.1.1 = σ := Finset.Subset.antisymm htσ hσt
  have hcard := congrArg Finset.card heq
  rw [t.1.2, hσcard] at hcard
  omega

omit [Fintype V] [LinearOrder V] in
lemma chain_zero_eq_smul_single_empty
    (K : PreAbstractSimplicialComplex V) (x : Chain K 0) :
    x = x (emptyAugFace K) • Finsupp.single (emptyAugFace K) 1 := by
  ext t
  rw [augFace_zero_eq K t]
  simp

omit [Fintype V] in
lemma boundary_joinLinkChain_zero_goodSupported
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {p : ℕ} (hσ : σ ∈ K.faces) (hσcard : σ.card = p + 1)
    (x : Chain (faceLinkAbstract K σ) 0) :
    GoodSupported (AvoidsFace σ)
      (boundary K p (joinLinkChain hσ hσcard x)) := by
  rw [chain_zero_eq_smul_single_empty
    (faceLinkAbstract K σ) x, map_smul, map_smul]
  apply goodSupported_smul
  rw [joinLinkChain_single]
  rw [show
    Finsupp.single
        (joinLinkAugFace hσ hσcard
          (emptyAugFace (faceLinkAbstract K σ)))
        (linkJoinSign σ (emptyAugFace (faceLinkAbstract K σ)) * 1) =
      linkJoinSign σ (emptyAugFace (faceLinkAbstract K σ)) •
        Finsupp.single
          (joinLinkAugFace hσ hσcard
            (emptyAugFace (faceLinkAbstract K σ))) 1 by
      simp, map_smul]
  apply goodSupported_smul
  apply goodSupported_avoids_of_supported_card_succ hσcard
  have hempty :
      (emptyAugFace (faceLinkAbstract K σ)).1.1 = ∅ :=
    Finset.card_eq_zero.mp (emptyAugFace (faceLinkAbstract K σ)).1.2
  have hjoin :
      joinLinkAugFace hσ hσcard
          (emptyAugFace (faceLinkAbstract K σ)) =
        augFaceOfSpecifiedFace hσ hσcard := by
    apply Subtype.ext
    apply Subtype.ext
    change σ ∪
        (emptyAugFace (faceLinkAbstract K σ)).1.1 = σ
    simp [hempty]
  rw [hjoin]
  exact boundary_specifiedFace_supported hσ hσcard

lemma exists_link_boundary_of_cycle_succ
    {d p r : ℕ} (X : FiniteSimplicialSphere d)
    (σ : Finset (Vertex X)) (hσ : σ ∈ (vertexComplex X).faces)
    (hσcard : σ.card = p + 1)
    (hdim : (p + 1) + (r + 1) < d)
    (x : Chain (faceLinkAbstract (vertexComplex X) σ) (r + 1))
    (hxcycle :
      boundary (faceLinkAbstract (vertexComplex X) σ) r x = 0) :
    ∃ y : Chain (faceLinkAbstract (vertexComplex X) σ) (r + 2),
      boundary (faceLinkAbstract (vertexComplex X) σ) (r + 1) y = x := by
  let K := vertexComplex X
  let frontier : Chain K ((p + 1) + r) :=
    joinBoundaryFrontier hσ hσcard r x
  have hfrontier :
      frontier =
        boundary K ((p + 1) + r)
          (joinLinkChain hσ hσcard x) := by
    simp [frontier, K, joinBoundaryFrontier, hxcycle]
  have hfrontierCycle :
      frontier ∈ augCycles K ((p + 1) + r) := by
    rw [hfrontier]
    exact boundary_mem_augCycles ((p + 1) + r)
      (joinLinkChain hσ hσcard x)
  have hfrontierAvoid :
      GoodSupported (AvoidsFace σ) frontier := by
    exact joinBoundaryFrontier_goodSupported hσ hσcard x
  obtain ⟨a, haBoundary, haAvoid⟩ :=
    exists_avoiding_boundary_in_vertexComplex X σ hσ frontier
      hfrontierCycle hfrontierAvoid
  let z : Chain K ((p + 1) + r + 1) :=
    joinLinkChain hσ hσcard x - a
  have hzCycle :
      z ∈ augCycles K ((p + 1) + r + 1) := by
    change boundary K ((p + 1) + r) z = 0
    dsimp only [z]
    rw [map_sub, ← hfrontier, haBoundary, sub_self]
  obtain ⟨b, hbBoundary⟩ :
      ∃ b : Chain K ((p + 1) + (r + 2)),
        boundary K ((p + 1) + (r + 1)) b = z := by
    simpa only [Nat.add_assoc, Nat.add_succ, Nat.succ_add] using
      (exists_boundary_in_vertexComplex X (by omega) z hzCycle)
  obtain ⟨c, a', hbDecomp, ha'Avoid⟩ :
      ∃ c : Chain (faceLinkAbstract K σ) (r + 2),
        ∃ a' : Chain K ((p + 1) + (r + 2)),
          b = joinLinkChain hσ hσcard c + a' ∧
            GoodSupported (AvoidsFace σ) a' := by
    exact exists_joinLinkChain_add_avoiding hσ hσcard b
  have hjoinBoundary :
      boundary K ((p + 1) + (r + 1))
          (joinLinkChain hσ hσcard c) =
        joinBoundaryFrontier hσ hσcard (r + 1) c +
          ((-1 : ℚ) ^ (p + 1)) •
            joinLinkChain hσ hσcard
              (boundary (faceLinkAbstract K σ) (r + 1) c) := by
    rw [joinBoundaryFrontier]
    module
  have hbExpanded :
      boundary K ((p + 1) + (r + 1)) b =
        boundary K ((p + 1) + (r + 1))
            (joinLinkChain hσ hσcard c) +
          boundary K ((p + 1) + (r + 1)) a' := by
    rw [hbDecomp, map_add]
  have hmain :
      joinLinkChain hσ hσcard
          (((-1 : ℚ) ^ (p + 1)) •
              boundary (faceLinkAbstract K σ) (r + 1) c - x) =
        -(joinBoundaryFrontier hσ hσcard (r + 1) c +
            boundary K ((p + 1) + (r + 1)) a' + a) := by
    rw [map_sub, map_smul]
    change boundary K ((p + 1) + (r + 1)) b = z at hbBoundary
    dsimp only [z] at hbBoundary
    rw [hbExpanded, hjoinBoundary] at hbBoundary
    have hx := (eq_sub_iff_add_eq).mp hbBoundary
    rw [← hx]
    abel
  have hrightAvoid :
      GoodSupported (AvoidsFace σ)
        (-(joinBoundaryFrontier hσ hσcard (r + 1) c +
            boundary K ((p + 1) + (r + 1)) a' + a)) := by
    rw [← neg_one_smul ℚ]
    apply goodSupported_smul
    apply goodSupported_add
    · apply goodSupported_add
      · exact joinBoundaryFrontier_goodSupported hσ hσcard c
      · exact goodSupported_boundary_avoids ha'Avoid
    · exact haAvoid
  have huZero :
      ((-1 : ℚ) ^ (p + 1)) •
          boundary (faceLinkAbstract K σ) (r + 1) c - x = 0 := by
    apply joinLinkChain_eq_zero_of_goodSupported_avoids hσ hσcard
    rw [hmain]
    exact hrightAvoid
  refine ⟨((-1 : ℚ) ^ (p + 1)) • c, ?_⟩
  rw [map_smul]
  exact sub_eq_zero.mp huZero

lemma exists_link_boundary_of_cycle_zero
    {d p : ℕ} (X : FiniteSimplicialSphere d)
    (σ : Finset (Vertex X)) (hσ : σ ∈ (vertexComplex X).faces)
    (hσcard : σ.card = p + 1) (hdim : p + 1 < d)
    (x : Chain (faceLinkAbstract (vertexComplex X) σ) 0) :
    ∃ y : Chain (faceLinkAbstract (vertexComplex X) σ) 1,
      boundary (faceLinkAbstract (vertexComplex X) σ) 0 y = x := by
  let K := vertexComplex X
  let frontier : Chain K p :=
    boundary K p (joinLinkChain hσ hσcard x)
  have hfrontierCycle : frontier ∈ augCycles K p := by
    exact boundary_mem_augCycles p (joinLinkChain hσ hσcard x)
  have hfrontierAvoid :
      GoodSupported (AvoidsFace σ) frontier := by
    exact boundary_joinLinkChain_zero_goodSupported hσ hσcard x
  obtain ⟨a, haBoundary, haAvoid⟩ :=
    exists_avoiding_boundary_in_vertexComplex X σ hσ frontier
      hfrontierCycle hfrontierAvoid
  let z : Chain K (p + 1) := joinLinkChain hσ hσcard x - a
  have hzCycle : z ∈ augCycles K (p + 1) := by
    change boundary K p z = 0
    dsimp only [z]
    rw [map_sub, haBoundary]
    change frontier - frontier = 0
    exact sub_self frontier
  obtain ⟨b, hbBoundary⟩ :=
    exists_boundary_in_vertexComplex X hdim z hzCycle
  obtain ⟨c, a', hbDecomp, ha'Avoid⟩ :
      ∃ c : Chain (faceLinkAbstract K σ) 1,
        ∃ a' : Chain K ((p + 1) + 1),
          b = joinLinkChain hσ hσcard c + a' ∧
            GoodSupported (AvoidsFace σ) a' := by
    exact exists_joinLinkChain_add_avoiding hσ hσcard b
  have hjoinBoundary :
      boundary K (p + 1) (joinLinkChain hσ hσcard c) =
        joinBoundaryFrontier hσ hσcard 0 c +
          ((-1 : ℚ) ^ (p + 1)) •
            joinLinkChain hσ hσcard
              (boundary (faceLinkAbstract K σ) 0 c) := by
    rw [joinBoundaryFrontier]
    module
  have hbExpanded :
      boundary K (p + 1) b =
        boundary K (p + 1) (joinLinkChain hσ hσcard c) +
          boundary K (p + 1) a' := by
    rw [hbDecomp, map_add]
  have hmain :
      joinLinkChain hσ hσcard
          (((-1 : ℚ) ^ (p + 1)) •
              boundary (faceLinkAbstract K σ) 0 c - x) =
        -(joinBoundaryFrontier hσ hσcard 0 c +
            boundary K (p + 1) a' + a) := by
    rw [map_sub, map_smul]
    change boundary K (p + 1) b = z at hbBoundary
    dsimp only [z] at hbBoundary
    rw [hbExpanded, hjoinBoundary] at hbBoundary
    have hx := (eq_sub_iff_add_eq).mp hbBoundary
    rw [← hx]
    abel
  have hrightAvoid :
      GoodSupported (AvoidsFace σ)
        (-(joinBoundaryFrontier hσ hσcard 0 c +
            boundary K (p + 1) a' + a)) := by
    rw [← neg_one_smul ℚ]
    apply goodSupported_smul
    apply goodSupported_add
    · apply goodSupported_add
      · exact joinBoundaryFrontier_goodSupported hσ hσcard c
      · exact goodSupported_boundary_avoids ha'Avoid
    · exact haAvoid
  have huZero :
      ((-1 : ℚ) ^ (p + 1)) •
          boundary (faceLinkAbstract K σ) 0 c - x = 0 := by
    apply joinLinkChain_eq_zero_of_goodSupported_avoids hσ hσcard
    rw [hmain]
    exact hrightAvoid
  refine ⟨((-1 : ℚ) ^ (p + 1)) • c, ?_⟩
  rw [map_smul]
  exact sub_eq_zero.mp huZero

lemma augHomology_faceLink_subsingleton
    {d p n : ℕ} (X : FiniteSimplicialSphere d)
    (σ : Finset (Vertex X)) (hσ : σ ∈ (vertexComplex X).faces)
    (hσcard : σ.card = p + 1)
    (hdim : (p + 1) + n < d) :
    Subsingleton
      (AugHomology (faceLinkAbstract (vertexComplex X) σ) n) := by
  apply Submodule.Quotient.subsingleton_iff.mpr
  apply top_unique
  intro z _
  change z.1 ∈
    augBoundaries (faceLinkAbstract (vertexComplex X) σ) n
  cases n with
  | zero =>
      obtain ⟨y, hy⟩ :=
        exists_link_boundary_of_cycle_zero X σ hσ hσcard
          (by omega) z.1
      exact ⟨y, hy⟩
  | succ r =>
      have hzcycle :
          boundary (faceLinkAbstract (vertexComplex X) σ) r z.1 = 0 :=
        z.2
      obtain ⟨y, hy⟩ :=
        exists_link_boundary_of_cycle_succ X σ hσ hσcard
          (by omega) z.1 hzcycle
      exact ⟨y, hy⟩

/-- The degree range appearing in Reisner's criterion, stated in the
cardinality indexing used by the augmented chain model.  The first component
is the empty-face case; the second is the corresponding assertion for every
nonempty face link. -/
def HasReisnerVanishing
    (K : PreAbstractSimplicialComplex V) (d : ℕ) : Prop :=
  (∀ n, n < d → Subsingleton (AugHomology K n)) ∧
    ∀ (p : ℕ) (σ : Finset V), σ ∈ K.faces →
      σ.card = p + 1 →
      ∀ n, (p + 1) + n < d →
        Subsingleton (AugHomology (faceLinkAbstract K σ) n)

/-- A finite geometric simplicial sphere satisfies the full link-homology
vanishing range required by Reisner's criterion. -/
lemma vertexComplex_hasReisnerVanishing
    {d : ℕ} (X : FiniteSimplicialSphere d) :
    HasReisnerVanishing (vertexComplex X) d := by
  constructor
  · intro n hn
    constructor
    intro x y
    have hz := finrank_zero_iff_forall_zero.mp
      (augHomology_finrank_vertexComplex_eq_zero X hn)
    rw [hz x, hz y]
  · intro p σ hσ hσcard n hdim
    exact augHomology_faceLink_subsingleton X σ hσ hσcard hdim

end FinitePolyhedron

end

end Submission.Helpers.DehnSommerville
