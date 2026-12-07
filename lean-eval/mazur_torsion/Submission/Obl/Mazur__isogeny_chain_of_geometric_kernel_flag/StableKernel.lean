import Mathlib
import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.QuotientComparison
import Submission.Lib.PrimaryHeckeDescent
import Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.SubgroupImage
namespace Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag
namespace StableKernel
open AlgebraicGeometry CategoryTheory Limits MonObj IsLocalRing
open Submission.Lib.PointedAlbanese Submission.Lib.GeometricDivisors
open Submission.Lib.PrimeEisensteinQuotient Submission.Lib.PrimaryHeckeDescent
noncomputable section
abbrev Ω := AlgebraicClosure ℚ
/-- Embeddings of one residue field into the algebraic closure of ℚ are conjugate. -/
theorem conjugate_embeddings {E : Type} [Field E] (i j : E →+* Ω) :
    ∃ σ : Galois, σ.toRingHom.comp i = j := by
  have : CharZero E := i.charZero
  let f := i.toRatAlgHom
  let g := j.toRatAlgHom
  let e' := f.equivFieldRange.symm.trans g.equivFieldRange
  refine ⟨e'.liftNormal Ω, RingHom.ext fun x ↦ ?_⟩
  exact (e'.liftNormal_commutes Ω (f.equivFieldRange x)).trans
    (congrArg Subtype.val (congrArg g.equivFieldRange (f.equivFieldRange.symm_apply_apply x)))
/-- The underlying scheme point indexes the Galois orbit of a geometric point. -/
theorem conjugate_of_same_point {X : Scheme} {a b : Spec (.of Ω) ⟶ X}
    (h : a (closedPoint Ω) = b (closedPoint Ω)) :
    ∃ σ : Galois, Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ a = b := by
  obtain ⟨⟨x, f⟩, rfl⟩ := (X.SpecToEquivOfField Ω).symm.surjective a
  obtain ⟨⟨y, g⟩, rfl⟩ := (X.SpecToEquivOfField Ω).symm.surjective b
  change (Spec.map f ≫ X.fromSpecResidueField x) _ = (Spec.map g ≫ X.fromSpecResidueField y) _ at h
  change X.fromSpecResidueField x _ = X.fromSpecResidueField y _ at h
  rw [Scheme.fromSpecResidueField_apply, Scheme.fromSpecResidueField_apply] at h
  subst y
  obtain ⟨σ, he⟩ := conjugate_embeddings f.hom g.hom
  refine ⟨σ, ?_⟩
  change _ ≫ Spec.map f ≫ X.fromSpecResidueField x = Spec.map g ≫ _
  rw [← Category.assoc, ← Spec.map_comp]
  exact congrArg (fun v ↦ Spec.map v ≫ X.fromSpecResidueField x) (CommRingCat.hom_ext he)
/-- The geometric points of any stable subset of a finite rational scheme
are exactly the points of a clopen subscheme. -/
theorem stable_open (X : Over baseQ) [IsFinite X.hom] (S : Set (Points X))
    (stable : ∀ (σ : Galois) (a b : Points X), a ∈ S →
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ a.left = b.left → b ∈ S) :
    ∃ U : X.left.Opens, IsClosed (U : Set X.left) ∧ ∀ a : Points X,
      a.left (closedPoint Ω) ∈ U ↔ a ∈ S := by
  have : DiscreteTopology X.left := isDiscrete_univ_iff.mp (by
    simpa only [Set.preimage_univ] using X.hom.isDiscrete_preimage
      (isDiscrete_univ_iff.mpr (inferInstanceAs (DiscreteTopology (Spec (.of ℚ))))))
  let W := (fun a : Points X ↦ a.left (closedPoint Ω)) '' S
  refine ⟨⟨W, isOpen_discrete W⟩, isClosed_discrete W, fun a ↦ ⟨?_, fun h ↦ ⟨a,h,rfl⟩⟩⟩
  rintro ⟨b, hb, eq⟩
  obtain ⟨σ, hσ⟩ := conjugate_of_same_point eq
  exact stable σ b a hb hσ
open CartesianMonoidalCategory MonoidalCategory GrpObj
open Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.GenericImage
/-- A finite étale subobject whose geometric points form a subgroup
inherits the group law over ℚ. -/
theorem group_of_subgroup_points {A : AbelianScheme baseQ} {H : Over baseQ}
    (i : H ⟶ A.group.X) [IsClosedImmersion i.left] [Etale H.hom]
    (V : AddSubgroup (geometricGroup A))
    (hi : ∀ x : geometricGroup A, x ∈ V ↔ ∃ y : Points H, y ≫ i = x.toMul) :
    ∃ _ : GrpObj H, IsCommMonObj H ∧ IsMonHom i := by
  have := A.commutative
  have : Mono i := Over.mono_of_mono_left _
  have : LocallyOfFiniteType (𝟙_ (Over baseQ)).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 _))
  have : IsReduced (𝟙_ (Over baseQ)).left := inferInstanceAs (IsReduced baseQ)
  have : Smooth (H ⊗ H).hom := inferInstanceAs (Smooth (pullback.fst H.hom H.hom ≫ H.hom))
  have : IsReduced H.left := Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.reduced_of_smooth_field H.hom
  have : IsReduced (H ⊗ H).left := Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.reduced_of_smooth_field (H ⊗ H).hom
  have mem (x : Points H) : Additive.ofMul (x ≫ i) ∈ V := (hi _).mpr ⟨x,rfl⟩
  obtain ⟨e,he⟩ := factor_closed_of_geometric_points i η[A.group.X] (by
    intro x
    rw [isTerminalTensorUnit.hom_ext x (toUnit _)]
    exact (hi 0).mp V.zero_mem)
  obtain ⟨v,hv⟩ := factor_closed_of_geometric_points i i⁻¹ (by
    intro x
    rw [comp_inv]
    exact (hi _).mp (V.neg_mem (mem x)))
  obtain ⟨m,hm⟩ := factor_closed_of_geometric_points i ((fst H H ≫ i) * (snd H H ≫ i)) (by
    intro x
    rw [comp_mul, ← Category.assoc, ← Category.assoc]
    exact (hi _).mp (V.add_mem (mem _) (mem _)))
  exact grpObj_of_operations i e m v he hm hv
/-- A Galois-stable subgroup inside a finite étale isogeny kernel is
the geometric group of a closed finite étale subgroup scheme of the source. -/
theorem exists_clopen_subgroup {A B : AbelianScheme baseQ} (h : A.group ⟶ B.group)
    [IsFinite h.hom.hom.left] [Etale h.hom.hom.left]
    (V : AddSubgroup (geometricGroup A)) (hV : V ≤ (onPoints h).ker)
    (stable : ∀ σ : Galois, ∀ x ∈ V, galois A σ x ∈ V) :
    ∃ (H : Grp (Over baseQ)) (i : H ⟶ A.group) (u : H.X ⟶ pullback h.hom.hom η[B.group.X]),
      u ≫ pullback.fst _ _ = i.hom.hom ∧ IsOpenImmersion u.left ∧ IsClosedImmersion u.left ∧
      IsFinite H.X.hom ∧ Etale H.X.hom ∧ IsClosedImmersion i.hom.hom.left ∧
      ∀ x : geometricGroup A, x ∈ V ↔ ∃ y : Points H.X, y ≫ i.hom.hom = x.toMul := by
  let K := pullback h.hom.hom η[B.group.X]
  let j : K ⟶ A.group.X := pullback.fst _ _
  have sq := (IsPullback.of_hasPullback h.hom.hom η[B.group.X]).map (Over.forget baseQ)
  have hs : ((Over.forget baseQ).map (pullback.snd h.hom.hom η[B.group.X])) = K.hom := by
    change (pullback.snd h.hom.hom η[B.group.X]).left = _
    simpa using (pullback.snd h.hom.hom η[B.group.X]).w
  rw [hs] at sq
  have : IsFinite K.hom := MorphismProperty.of_isPullback (P := @IsFinite) sq ‹IsFinite h.hom.hom.left›
  have : Etale K.hom := MorphismProperty.of_isPullback (P := @Etale) sq ‹Etale h.hom.hom.left›
  have := B.proper
  have : IsClosedImmersion j.left := MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq.flip (inferInstanceAs (IsClosedImmersion η[B.group.X].left))
  let S : Set (Points K) := {x | Additive.ofMul (x ≫ j) ∈ V}
  obtain ⟨U, hc, hU⟩ := stable_open K S (by
    intro σ a b ha eq
    apply (show Additive.ofMul (b ≫ j) = galois A σ (Additive.ofMul (a ≫ j)) from ?_) ▸ stable σ _ ha
    apply Over.OverMorphism.ext
    exact (congrArg (· ≫ j.left) eq.symm).trans (Category.assoc ..))
  let H : Over baseQ := Over.mk (U.ι ≫ K.hom)
  let u : H ⟶ K := Over.homMk U.ι
  let i := u ≫ j
  have : IsClosedImmersion U.ι := IsClosedImmersion.of_isPreimmersion _ (U.range_ι ▸ hc)
  have : IsFinite H.hom := inferInstanceAs (IsFinite (U.ι ≫ K.hom))
  have : Etale H.hom := inferInstanceAs (Etale (U.ι ≫ K.hom))
  have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion (U.ι ≫ j.left))
  have image (x : geometricGroup A) : x ∈ V ↔ ∃ y : Points H, y ≫ i = x.toMul := by
    constructor
    · intro hx
      let a : Points K := pullback.lift x.toMul (toUnit _) (hV hx)
      have ha : a ≫ j = x.toMul := pullback.lift_fst ..
      have hm : a.left (closedPoint Ω) ∈ U := (hU a).mpr (by change Additive.ofMul (a ≫ j) ∈ V; rwa [ha])
      have hr : Set.range a.left ⊆ Set.range U.ι := by
        rw [U.range_ι]
        rintro _ ⟨z,rfl⟩
        obtain rfl : z = closedPoint Ω := Subsingleton.elim (α := Spec (.of Ω)) _ _
        exact hm
      let b := IsOpenImmersion.lift U.ι a.left hr
      have hb : b ≫ U.ι = a.left := IsOpenImmersion.lift_fac .. 
      let y : Points H := Over.homMk b (by change b ≫ U.ι ≫ K.hom = _; rw [← Category.assoc, hb, a.w])
      have hy : y ≫ u = a := Over.OverMorphism.ext hb
      exact ⟨y, (Category.assoc ..).symm.trans ((congrArg (· ≫ j) hy).trans ha)⟩
    · rintro ⟨y,hy⟩
      have hu : (y ≫ u).left (closedPoint Ω) ∈ U := (y.left (closedPoint Ω)).property
      have hm := (hU _).mp hu
      change Additive.ofMul ((y ≫ u) ≫ j) ∈ V at hm
      rw [Category.assoc, show u ≫ j = i from rfl, hy] at hm
      exact hm
  obtain ⟨g,hc',hi⟩ := group_of_subgroup_points i V image
  let := g
  exact ⟨Grp.mk H, Grp.homMk i, u, rfl, inferInstanceAs (IsOpenImmersion U.ι),
    inferInstanceAs (IsClosedImmersion U.ι), ‹_›, ‹_›, ‹_›, image⟩
end
end StableKernel
end Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag
