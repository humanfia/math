import Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag.ClopenRelation
import Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag.StableKernel
import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.GroupQuotient
namespace Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag
namespace CosetQuotient
open AlgebraicGeometry CategoryTheory Limits CartesianMonoidalCategory MonObj GrpObj
open Submission.Lib.PointedAlbanese Submission.Lib.GeometricDivisors
open Submission.Lib.PrimeEisensteinQuotient Submission.Lib.PrimaryHeckeDescent
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {A B : AbelianScheme baseQ}
private abbrev Related {T X Y : Scheme} {q : X ⟶ Y} (U : Set ↥(pullback q q)) (a b : T ⟶ X) :=
  ∃ w : a ≫ q = b ≫ q, Set.range (pullback.lift a b w) ⊆ U
/-- The cosets of a clopen subgroup of a kernel define a clopen
relation on the fiber square, with the same interpretation on every scheme. -/
theorem coset_locus (h : A.group ⟶ B.group) {H : Grp (Over baseQ)} (i : H ⟶ A.group)
    (j : H.X ⟶ pullback h.hom.hom η[B.group.X])
    (hi : j ≫ pullback.fst _ _ = i.hom.hom) [IsOpenImmersion j.left] [IsClosedImmersion j.left] :
    ∃ U : Set ↥(pullback h.hom.hom.left h.hom.hom.left), IsClopen U ∧
      ∀ (W : Over baseQ) (x y : W ⟶ A.group.X), Related U x.left y.left ↔
        ∃ z : W ⟶ H.X, z ≫ i.hom.hom = x / y := by
  let f := h.hom.hom
  let q := f.left
  let K := pullback f η[B.group.X]
  let k : K ⟶ A.group.X := pullback.fst _ _
  let D : Over baseQ := Over.mk (pullback.fst q q ≫ A.group.X.hom)
  let a : D ⟶ A.group.X := Over.homMk (pullback.fst q q)
  let b : D ⟶ A.group.X := Over.homMk (pullback.snd q q) (by
    change pullback.snd q q ≫ A.group.X.hom = pullback.fst q q ≫ A.group.X.hom
    rw [← f.w, ← Category.assoc, ← Category.assoc, pullback.condition])
  have ab : a ≫ f = b ≫ f := Over.OverMorphism.ext (pullback.condition (f := q) (g := q))
  have hd : (a/b) ≫ f = toUnit D ≫ η[B.group.X] := by rw [div_comp, ab, div_self']; rfl
  let d : D ⟶ K := pullback.lift (a/b) (toUnit _) hd
  have dk : d ≫ k = a/b := pullback.lift_fst ..
  let U := d.left ⁻¹' Set.range j.left
  refine ⟨U, ⟨j.left.isClosedEmbedding.isClosed_range.preimage d.left.continuous,
    j.left.isOpenEmbedding.isOpen_range.preimage d.left.continuous⟩, fun W x y ↦ ?_⟩
  have lift_iff (w : x.left ≫ q = y.left ≫ q) :
      Set.range (pullback.lift x.left y.left w) ⊆ U ↔ ∃ z : W ⟶ H.X, z ≫ i.hom.hom = x/y := by
    let l : W ⟶ D := Over.homMk (pullback.lift x.left y.left w) (by
      change _ ≫ pullback.fst q q ≫ A.group.X.hom = _
      rw [pullback.lift_fst_assoc, x.w])
    have la : l ≫ a = x := Over.OverMorphism.ext (pullback.lift_fst ..)
    have lb : l ≫ b = y := Over.OverMorphism.ext (pullback.lift_snd ..)
    have hl : (l ≫ d) ≫ k = x/y := by rw [Category.assoc, dk, comp_div, la, lb]
    constructor
    · intro hU
      have hrange : Set.range (l ≫ d).left ⊆ Set.range j.left := by
        rintro _ ⟨z,rfl⟩
        exact hU (Set.mem_range_self z)
      let s := IsOpenImmersion.lift j.left (l ≫ d).left hrange
      have hs : s ≫ j.left = (l ≫ d).left := IsOpenImmersion.lift_fac .. 
      let z : W ⟶ H.X := Over.homMk s (by rw [← j.w, ← Category.assoc, hs, (l ≫ d).w])
      have hz : z ≫ j = l ≫ d := Over.OverMorphism.ext hs
      exact ⟨z, by rw [← hi, ← Category.assoc, hz]; exact hl⟩
    · rintro ⟨z,hz⟩
      have hk : (z ≫ j) ≫ k = (l ≫ d) ≫ k := by rw [Category.assoc, show j ≫ k = _ from hi,hz,hl]
      have eq : z ≫ j = l ≫ d := (cancel_mono k).mp hk
      rintro _ ⟨v,rfl⟩
      exact ⟨z.left v,congrArg (fun m : W ⟶ K ↦ m.left v) eq⟩
  constructor
  · rintro ⟨w,hw⟩
    exact (lift_iff w).mp hw
  · rintro ⟨z,hz⟩
    have zero : i.hom.hom ≫ f = 1 := by
      rw [← hi, Category.assoc, pullback.condition]
      simp only [one_eq_one,comp_one]
    have w : x ≫ f = y ≫ f := by
      apply div_eq_one.mp
      rw [← div_comp, ← hz, Category.assoc, zero, comp_one]
    exact ⟨congrArg Over.Hom.left w, (lift_iff (congrArg Over.Hom.left w)).mpr ⟨z,hz⟩⟩
private theorem field_base_unique {E : Type} [Field E] (a b : Spec (.of E) ⟶ baseQ) : a = b := by
  rw [← Spec.map_preimage a, ← Spec.map_preimage b]
  exact congrArg Spec.map (CommRingCat.hom_ext (Subsingleton.elim ..))
private theorem equivalence_cosets (h : A.group ⟶ B.group) {H : Grp (Over baseQ)} (i : H ⟶ A.group)
    {U : Set ↥(pullback h.hom.hom.left h.hom.hom.left)}
    (key : ∀ (W : Over baseQ) (x y : W ⟶ A.group.X), Related U x.left y.left ↔
      ∃ z : W ⟶ H.X, z ≫ i.hom.hom = x / y) (E : Type) [Field E] :
    Equivalence (ClopenRelation.Holds (E := E) U) := by
  classical
  by_cases hw : Nonempty (Spec (.of E) ⟶ A.group.X.left)
  · let W := Over.mk (hw.some ≫ A.group.X.hom)
    let lift (x : Spec (.of E) ⟶ A.group.X.left) : W ⟶ A.group.X :=
      Over.homMk x (field_base_unique _ _)
    let S := (IsMonHom.monoidHom i.hom.hom W).range
    have rel (x y : Spec (.of E) ⟶ A.group.X.left) :
        ClopenRelation.Holds U x y ↔ lift x / lift y ∈ S := by
      refine Iff.trans ?_ (key W (lift x) (lift y))
      apply exists_congr
      intro w
      refine ⟨fun hm _ ⟨z,ez⟩ ↦ ?_, fun he ↦ he (Set.mem_range_self _)⟩
      obtain rfl : z = IsLocalRing.closedPoint E := Subsingleton.elim (α := Spec (.of E)) _ _
      exact ez ▸ hm
    refine ⟨fun x ↦ (rel x x).mpr (by rw [div_self']; exact S.one_mem), ?_, ?_⟩
    · intro x y hxy
      exact (rel y x).mpr (by simpa only [inv_div] using S.inv_mem ((rel x y).mp hxy))
    · intro x y z hxy hyz
      exact (rel x z).mpr (by simpa only [div_mul_div_cancel] using S.mul_mem ((rel x y).mp hxy) ((rel y z).mp hyz))
  · exact ⟨fun x ↦ (hw ⟨x⟩).elim, fun {x} ↦ (hw ⟨x⟩).elim, fun {x} ↦ (hw ⟨x⟩).elim⟩
open MonoidalCategory
open Submission.Obl.Mazur__abelian_hom_connected_finite_factor
open Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
private theorem commutative_quotient {S : Scheme} {G Q : Over S} [GrpObj G] [GrpObj Q] [IsCommMonObj G]
    (u : G ⟶ Q) [IsMonHom u] [Flat u.left] [Surjective u.left] : IsCommMonObj Q := by
  have : Flat (u ⊗ₘ u).left := MorphismProperty.pullbackMap (P := @Flat) ‹_› ‹_› u.w.symm u.w.symm
  have : Surjective (u ⊗ₘ u).left := MorphismProperty.pullbackMap (P := @Surjective) ‹_› ‹_› u.w.symm u.w.symm
  have := Flat.epi_of_flat_of_surjective (u ⊗ₘ u).left
  have := Over.epi_of_epi_left (u ⊗ₘ u)
  constructor
  apply (cancel_epi (u ⊗ₘ u)).mp
  rw [BraidedCategory.braiding_naturality_assoc, ← IsMonHom.mul_hom, ← Category.assoc,
    IsCommMonObj.mul_comm]
/-- Every Galois-stable subgroup of the geometric kernel of a finite étale
isogeny is exactly the kernel of an intermediate rational abelian isogeny. -/
theorem exists_isogeny (h : A.group ⟶ B.group) [IsFinite h.hom.hom.left] [Etale h.hom.hom.left]
    [Surjective h.hom.hom.left] (V : AddSubgroup (geometricGroup A)) (hV : V ≤ (onPoints h).ker)
    (stable : ∀ σ : Galois, ∀ x ∈ V, galois A σ x ∈ V) :
    ∃ (C : AbelianScheme baseQ) (u : A.group ⟶ C.group) (v : C.group ⟶ B.group),
      u ≫ v = h ∧ IsFinite u.hom.hom.left ∧ Etale u.hom.hom.left ∧ Surjective u.hom.hom.left ∧
      IsFinite v.hom.hom.left ∧ Etale v.hom.hom.left ∧ Surjective v.hom.hom.left ∧
      (onPoints u).ker = V := by
  have := A.commutative
  have := B.smooth
  have := B.proper
  have := A.connected
  have := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme A
  have := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme B
  have := GeometricallyIntegral.isIntegral_of_subsingleton A.group.X.hom
  have := GeometricallyIntegral.isIntegral_of_subsingleton B.group.X.hom
  let K := B.group.X.left.functionField
  have : CharZero K := by
    let a : ℚ →+* K := (Spec.preimage (B.group.X.left.fromSpecStalk (genericPoint _) ≫ B.group.X.hom)).hom
    let := a.toAlgebra
    exact charZero_of_injective_algebraMap (R := ℚ) a.injective
  obtain ⟨H,i,j,hi,hj,hj',_,_,hclosed,image⟩ := StableKernel.exists_clopen_subgroup h V hV stable
  obtain ⟨U,hU,coset⟩ := coset_locus h i j hi
  obtain ⟨Z,u,v,hu,hf,he,hs,hfv,hev,eq⟩ := ClopenRelation.quotient_on_schemes h.hom.hom.left
    B.group.X.hom U hU (equivalence_cosets h i coset)
  let Q := Over.mk (v ≫ B.group.X.hom)
  let π : A.group.X ⟶ Q := Over.homMk u (by change u ≫ v ≫ B.group.X.hom = _; rw [← Category.assoc, hu, h.hom.hom.w])
  let m : Q ⟶ B.group.X := Over.homMk v
  have hπ : π ≫ m = h.hom.hom := Over.OverMorphism.ext hu
  have := Over.mono_of_mono_left i.hom.hom
  have cosets (W : Over baseQ) (a b : W ⟶ A.group.X) :
      a ≫ π = b ≫ π ↔ ∃ z : W ⟶ H.X, z ≫ i.hom.hom = a/b := by
    refine Iff.trans ?_ ((eq _ _ _).trans (coset W a b))
    exact ⟨congrArg Over.Hom.left, fun e ↦ Over.OverMorphism.ext e⟩
  have : Flat π.left := inferInstanceAs (Flat u)
  have : Surjective π.left := hs
  have : QuasiCompact π.left := inferInstanceAs (QuasiCompact u)
  obtain ⟨group,hπmon,_⟩ := quotient_group_of_cosets i π cosets
  let := group
  have : GeometricallyConnected (u ≫ Q.hom) := π.w ▸ A.connected
  let C : AbelianScheme baseQ := {
    group := Grp.mk Q
    commutative := commutative_quotient π
    smooth := inferInstanceAs (Smooth (v ≫ B.group.X.hom))
    proper := inferInstanceAs (IsProper (v ≫ B.group.X.hom))
    connected := geometricallyConnected_of_comp u Q.hom }
  have : IsMonHom m := Submission.Lib.AbelianRigidity.isMonHom_of_pointed_abelianScheme (A := C) (B := B) m
    (by change η[Q] ≫ m = _; rw [← IsMonHom.one_hom π, Category.assoc,hπ, IsMonHom.one_hom])
  have : Surjective (u ≫ v) := hu ▸ inferInstanceAs (Surjective h.hom.hom.left)
  have : Surjective v := ⟨Function.Surjective.of_comp (show Function.Surjective (v ∘ u) from (u ≫ v).surjective)⟩
  refine ⟨C,Grp.homMk π,Grp.homMk m,Grp.hom_ext _ _ hπ,hf,he,hs,hfv,hev,‹Surjective v›,?_⟩
  ext x
  change x.toMul ≫ π = 1 ↔ x ∈ V
  rw [image x]
  simpa only [one_comp,div_one] using cosets (Over.mk (geometricPoint ℚ)) x.toMul 1
end
end CosetQuotient
end Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag
