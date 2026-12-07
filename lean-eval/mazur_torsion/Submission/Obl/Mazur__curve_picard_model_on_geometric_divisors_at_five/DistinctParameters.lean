import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.TupleLocus
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ReducedTuple
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ParameterPoints
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.TupleLocus
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TopologicalSpace
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal
open Submission.Lib.AbelDegreeSpecialization Submission.Lib.AbelFiberDegree
open HilbertChart FrameSections
open scoped TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {k B : Type u} [Field k] [CommRing B] [Algebra k B]
def sectionOfAlg (v : B →ₐ[k] k) : 𝟙_ _ ⟶ affineTest k B :=
  Over.homMk (Spec.map (CommRingCat.ofHom v.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp,← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext v.comp_algebraMap))
theorem sectionOfAlg_surj : Function.Surjective (sectionOfAlg (k := k) (B := B)) := by
  intro g
  obtain ⟨f,hf⟩ := Spec.map_surjective g.left
  have h : CommRingCat.ofHom (algebraMap k B) ≫ f = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_id,hf]
    exact g.w
  let v : B →ₐ[k] k := ⟨f.hom,fun z => congr($(h) z)⟩
  exact ⟨v,Over.OverMorphism.ext hf⟩
def valueSection {n : ℕ} (b : B) (i : Fin n) :
    Γ((tuple (affineTest k B) n).left,⊤) :=
  ((Scheme.ΓSpecIso (.of B)).inv ≫ (coordinate (affineTest k B) i).left.appTop) b
def distinctValues (b : B) (n : ℕ) : (tuple (affineTest k B) n).left.Opens :=
  ⨅ ij : {ij : Fin n × Fin n // ij.1 ≠ ij.2}, (tuple (affineTest k B) n).left.basicOpen
    (valueSection b ij.val.1 - valueSection b ij.val.2)
theorem valueSection_eval {n : ℕ} (b : B) (v : Fin n → (B →ₐ[k] k)) (i : Fin n) :
    (Scheme.ΓSpecIso (.of k)).hom ((Pi.lift (fun j => sectionOfAlg (v j))).left.appTop (valueSection b i)) =
      v i b := by
  let g := Pi.lift fun j => sectionOfAlg (v j)
  have hi : g.left ≫ (coordinate (affineTest k B) i).left = (sectionOfAlg (v i)).left :=
    congrArg Over.Hom.left (Pi.lift_comp_π _ i)
  change (((Scheme.ΓSpecIso (.of B)).inv ≫ ((g.left ≫ (coordinate _ i).left).appTop) ≫
    (Scheme.ΓSpecIso (.of k)).hom) b) = _
  rw [hi]
  change (((Scheme.ΓSpecIso (.of B)).inv ≫ (Spec.map _).appTop ≫ (Scheme.ΓSpecIso (.of k)).hom) b) = _
  rw [← Category.assoc,← Scheme.ΓSpecIso_inv_naturality]
  simp
theorem mem_distinctValues {n : ℕ} (b : B) (v : Fin n → (B →ₐ[k] k)) :
    (Pi.lift (fun j => sectionOfAlg (v j))).left (IsLocalRing.closedPoint k) ∈ distinctValues b n ↔
      Function.Injective (fun i => v i b) := by
  classical
  let V := affineTest k B
  let g := Pi.lift fun j => sectionOfAlg (v j)
  let I := {ij : Fin n × Fin n // ij.1 ≠ ij.2}
  let U (ij : I) := (tuple V n).left.basicOpen (valueSection b ij.val.1 - valueSection b ij.val.2)
  have pair (ij : I) : g.left (IsLocalRing.closedPoint k) ∈ U ij ↔ v ij.val.1 b ≠ v ij.val.2 b := by
    change IsLocalRing.closedPoint k ∈ g.left ⁻¹ᵁ (tuple V n).left.basicOpen _ ↔ _
    rw [Scheme.preimage_basicOpen_top]
    change IsLocalRing.closedPoint k ∈ (Spec (.of k)).basicOpen _ ↔ _
    rw [basicOpen_eq_of_affine']
    change _ ∉ IsLocalRing.maximalIdeal k ↔ _
    rw [IsLocalRing.maximalIdeal_eq_bot,Submodule.mem_bot,map_sub,map_sub,valueSection_eval,valueSection_eval,sub_eq_zero]
  change g.left (IsLocalRing.closedPoint k) ∈ (↑(iInf U) : Set _) ↔ _
  rw [Opens.coe_iInf,Set.mem_iInter]
  simp only [SetLike.mem_coe]
  constructor
  · intro h i j he
    by_contra hn
    exact (pair ⟨(i,j),hn⟩).mp (h _) he
  · intro h ij
    exact (pair ij).mpr (h.ne ij.property)
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] [Algebra R k]
  {C : Over (Spec (.of R))} (W : AffineOpen C A)
def affineFiberInclusion : affineTest k (k ⊗[R] A) ⟶ curve C k :=
  Over.homMk (W.intoCurve k) W.intoCurve_snd
theorem inChart_tuple {n : ℕ} (y : Fin n → (k ⊗[R] A →ₐ[k] k)) :
    Pi.lift (fun i => sectionOfAlg (y i)) ≫ tupleMap (affineFiberInclusion W) n =
      geometricTuple C k (fun i => W.curvePointOf (y i)) := by
  apply Pi.hom_ext
  intro i
  rw [Category.assoc,tupleMap,Pi.map_π,← Category.assoc,Pi.lift_comp_π,geometricTuple,Pi.lift_comp_π]
  apply Over.OverMorphism.ext
  change _ = (fiberPointEquiv C (t k) ((fiberPointEquiv C (t k)).symm _)).val
  rw [Equiv.apply_symm_apply]
  rfl
variable [IsAlgClosed k] [GeometricallyIntegral C.hom] [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom]
  (P : PencilCover C.hom) (d : Picard.Group (C ⊗ C).left) (hd : IsPointClass C d) (a : A)
include hd in
theorem exists_distinct_good
    (hvalues : ∀ n, ∃ y : Fin n → (k ⊗[R] A →ₐ[k] k), Function.Injective (parameterValue a y)) :
    ∃ (n : ℕ) (y : Fin n → (k ⊗[R] A →ₐ[k] k)), Function.Injective (parameterValue a y) ∧
      classGood (pencilOn P k)
        (fiberClass C (t k) (.ofAdd (OrderedDivisor.ofTuple fun i => W.curvePointOf (y i))))⁻¹ 1 := by
  classical
  obtain ⟨n,hn⟩ := dense_good_tuples C P d hd k
  let V := affineTest k (k ⊗[R] A)
  let j := tupleMap (affineFiberInclusion W (k := k)) n
  have : IsOpenImmersion (affineFiberInclusion W (k := k)).left := W.open_intoCurve
  have : IsOpenImmersion j.left := tupleMap_openImmersion _ _
  let U := distinctValues (k := k) ((1 : k) ⊗ₜ[R] a) n
  obtain ⟨z,hz⟩ := hvalues n
  have hu : Nonempty (j.left ''ᵁ U) := ⟨_,_,(mem_distinctValues _ z).mpr hz,rfl⟩
  obtain ⟨v,hw,hgood⟩ := hn _ hu
  let f := geometricTuple C k v
  obtain ⟨x,hx,he⟩ := hw
  have hr : Set.range f.left ⊆ Set.range j.left := by
    rintro _ ⟨s,rfl⟩
    exact ⟨x,Subsingleton.elim (IsLocalRing.closedPoint k) s ▸ he⟩
  let g := PicardDescent.lift j f hr
  have ge : g ≫ j = f := PicardDescent.lift_fac .. 
  choose y hy using fun i : Fin n => sectionOfAlg_surj (g ≫ coordinate V i)
  have gy : Pi.lift (fun i => sectionOfAlg (y i)) = g := by
    apply Pi.hom_ext
    intro i
    exact (Pi.lift_comp_π _ i).trans (hy i)
  have e : (Pi.lift (fun i => sectionOfAlg (y i))).left (IsLocalRing.closedPoint k) = x := by
    rw [gy]
    exact j.left.isOpenEmbedding.injective (congr($(ge) |>.left (IsLocalRing.closedPoint k)) |>.trans he.symm)
  refine ⟨n,y,(mem_distinctValues _ y).mp (e.symm ▸ hx),?_⟩
  apply (goodOpen_spec C P d hd k _).mp
  rw [← inChart_tuple W,gy,ge]
  exact (goodOpen_spec C P d hd k _).mpr hgood
variable [IsNoetherianRing R] [Algebra.FiniteType R A]
omit [IsAlgClosed k] [GeometricallyIntegral C.hom] [SmoothOfRelativeDimension 1 C.hom] in
theorem nonspecialOpen_field {n : ℕ} (a : A) (hu : (Polynomial.aeval (R := R) a).toRingHom.FormallyUnramified)
    (hf : (Polynomial.aeval (R := R) a).toRingHom.Flat) (p : Point R (powers a n) k)
    (hg : classGood (pencilOn P k) (W.lineClass hu hf p)⁻¹ 1) :
    W.nonspecialOpen P hu hf p = ⊤ := by
  let l := (W.lineClass hu hf p)⁻¹
  have hv : fiberGood P (𝟙 (affineTest R k)) l 1 := by
    unfold fiberGood
    simpa only [whiskerLeft_id,Over.id_left,Picard.pull_id_apply] using hg
  have hn := (affineNonspecial_spec P (𝟙 (affineTest R k)) l 1).mpr hv
  have he : QuotientGroup.mk (W.dualFrames hu hf p) = (QuotientGroup.mk (classFrames l) : Picard.Group _) :=
    (classFrames_class l).symm
  apply top_unique
  intro x _
  change NonspecialAt (pencilOn P k) (W.dualFrames hu hf p) 1 x
  apply (nonspecial_congr (pencilOn P k) he 1 x).mpr
  exact Subsingleton.elim (IsLocalRing.closedPoint k) x ▸ hn
include hd in
/-- The nonspecial divisor charts meet every geometric fiber on which the
affine coordinate attains arbitrarily many different values. -/
theorem exists_parameterPoint (hu : (Polynomial.aeval (R := R) a).toRingHom.FormallyUnramified)
    (hf : (Polynomial.aeval (R := R) a).toRingHom.Flat)
    (hvalues : ∀ n, ∃ y : Fin n → (k ⊗[R] A →ₐ[k] k), Function.Injective (parameterValue a y)) :
    ∃ n : ℕ, Nonempty (affineTest R k ⟶ W.parameterSpace (n := n) P hu hf) := by
  obtain ⟨n,y,hy,hgood⟩ := exists_distinct_good W P d hd a hvalues
  let p := reducedTuplePoint a y hy
  have hp := nonspecialOpen_field W P a hu hf p (by
    rw [show W.lineClass hu hf p = _ from reducedTuplePoint_class a y hy W hu hf]
    exact hgood)
  obtain ⟨f,_⟩ := (W.lift_iff P hu hf p).mpr hp
  exact ⟨n,⟨f⟩⟩
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.TupleLocus
