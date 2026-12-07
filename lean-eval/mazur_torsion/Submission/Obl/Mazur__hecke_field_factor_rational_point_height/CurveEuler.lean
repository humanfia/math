import Submission.Obl.Mazur__hecke_field_factor_rational_point_height.EulerIndex
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FamilyLocus
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.DegreeClass
namespace Submission.Obl.Mazur__hecke_field_factor_rational_point_height.CurveEuler
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace MonoidalCategory CartesianMonoidalCategory
open Submission.Lib.CurvePicard Submission.Lib.FiniteProjectiveLineFiber
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open FrameSections HilbertChart
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
theorem congr_frames {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)}
    (P : PencilCover p) {e f : Frames X}
    (he : (QuotientGroup.mk e : Picard.Group X) = QuotientGroup.mk f) :
    (differential P e).index = (differential P f).index := by
  obtain ⟨c,hc⟩ := QuotientGroup.eq_iff_div_mem.mp he
  have h (U : X.Opens) : ChangeOn e f c⁻¹ U := by
    intro x
    convert hc x.val using 1
    change e.val x.val * c⁻¹ / f.val x.val = (e.val x.val / f.val x.val) / c
    simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  let v := changeEquiv p (h (P.l.U ⊓ P.r.U))
  let w := (changeEquiv p (h P.l.U)).prodCongr (changeEquiv p (h P.r.U))
  have comm : (differential P f).comp w.toLinearMap = v.toLinearMap.comp (differential P e) := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    funext y
    let b := ((c y.val)⁻¹).val
    let l := z.1.val ⟨y.val,y.prop.1⟩
    let r := z.2.val ⟨y.val,y.prop.2⟩
    change l*b + -(r*b) = (l + -r)*b
    ring
  have hi := ChartComplex.index_square (differential_finiteModel P e).indexData
    (differential_finiteModel P f).indexData (ChartComplex.indexData_equiv w)
    (ChartComplex.indexData_equiv v) comm
  simpa using hi
theorem baseChange_index {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    {X Y : Scheme.{u}} {p : X ⟶ Spec (.of R)} {q : Y ⟶ Spec (.of K)} {f : Y ⟶ X}
    (H : IsPullback f q p (baseMap R K)) (P : PencilCover p) (e : Frames X) :
    (differential (P.baseChange H) (pullFrames f e)).index =
      ((differential P e).baseChange K).index := by
  let N (U : X.Opens) := overSections q (pullFrames f e) (f ⁻¹ᵁ U)
  let Rmod (U : X.Opens) : Module R (N U) := Module.compHom _ (algebraMap R K)
  let u (U : X.Opens) : letI := Rmod U; overSections p e U →ₗ[R] N U :=
    sectionMapOver p q f H.w e U
  let U := P.l.U
  let V := P.r.U
  let Z := U ⊓ V
  let := Rmod U
  let := Rmod V
  let := Rmod Z
  have : IsScalarTower R K (N U) := IsScalarTower.of_compHom ..
  have : IsScalarTower R K (N V) := IsScalarTower.of_compHom ..
  have : IsScalarTower R K (N Z) := IsScalarTower.of_compHom ..
  let d' : (N U × N V) →ₗ[K] N Z := differential (P.baseChange H) (pullFrames f e)
  apply EulerIndex.index_of_baseChange (differential P e) (differential_finiteModel P e)
    d' ((u U).prodMap (u V)) (u Z)
  · intro z
    apply Subtype.ext
    funext y
    change _ + -_ = (f.stalkMap y.val).hom (_ + -_)
    rw [map_add, map_neg]
    rfl
  · exact IsBaseChange.prodMap _ _ (isBaseChange_sectionMapOver p q f H e P.l.affine)
      (isBaseChange_sectionMapOver p q f H e P.r.affine)
  · exact isBaseChange_sectionMapOver p q f H e (by
      change IsAffineOpen (P.l.U ⊓ P.r.U)
      rw [P.left_basic]
      exact P.l.affine.basicOpen P.l.a)
variable {R : Type u} [CommRing R] {C : Over (Spec (.of R))} (P : PencilCover C.hom)
def classIndex {K : Type u} [Field K] {X : Scheme.{u}} {p : X ⟶ Spec (.of K)}
    (Q : PencilCover p) (L : Picard.Group X) : ℤ :=
  (differential Q (classFrames L)).index
variable {T : Over (Spec (.of R))}
def fiberIndex {K : Type u} [Field K] [Algebra R K] (a : affineTest R K ⟶ T)
    (L : Picard.Group (C ⊗ T).left) : ℤ :=
  classIndex (pencilOn P K) (Picard.pull (C ◁ a).left L)
theorem fiberIndex_comp {U : Over (Spec (.of R))} {K : Type u} [Field K] [Algebra R K]
    (a : affineTest R K ⟶ U) (j : U ⟶ T) (L : Picard.Group (C ⊗ T).left) :
    fiberIndex P (a ≫ j) L = fiberIndex P a (Picard.pull (C ◁ j).left L) := by
  rw [fiberIndex,fiberIndex,← Picard.pull_comp_apply,← Over.comp_left,← whiskerLeft_comp]
theorem affine_constant {A : Type u} [CommRing A] [IsDomain A] [Algebra R A]
    (L : Picard.Group (C ⊗ affineTest R A).left) :
    ∃ i : ℤ, ∀ (K : Type u) [Field K] [Algebra R K] (a : affineTest R K ⟶ affineTest R A),
      fiberIndex P a L = i := by
  let e := classFrames L
  let Q := pencilOn P A
  obtain ⟨i,hi⟩ := EulerIndex.constant (differential Q e) (differential_finiteModel Q e)
  refine ⟨i,fun K _ _ a ↦ ?_⟩
  obtain ⟨φ,hφ⟩ := Spec.map_surjective a.left
  let := φ.hom.toAlgebra
  have H : IsPullback (C ◁ a).left (PicardDescent.proj C (affineTest R K))
      (PicardDescent.proj C (affineTest R A)) (baseMap A K) := by
    rw [show baseMap A K = a.left from hφ]
    exact (PicardDescent.whisker_square C a).flip
  have opens (U : C.left.Opens) :
      (C ◁ a).left ⁻¹ᵁ ((pullback.fst C.hom (affineTest R A).hom) ⁻¹ᵁ U) =
        (pullback.fst C.hom (affineTest R K).hom) ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage,Over.whiskerLeft_left_fst]
  let e' := pullFrames (C ◁ a).left e
  have he : QuotientGroup.mk e' = Picard.pull (C ◁ a).left L :=
    congrArg (Picard.pull (C ◁ a).left) (classFrames_class L)
  change (differential (pencilOn P K) _).index = i
  rw [congr_frames (pencilOn P K) ((classFrames_class _).trans he.symm)]
  have hp : (differential (Q.baseChange H) e').index = (differential (pencilOn P K) e').index := by
    have h₁ : (Q.baseChange H).l.U = (pencilOn P K).l.U := opens _
    have h₂ : (Q.baseChange H).r.U = (pencilOn P K).r.U := opens _
    unfold differential
    rw [h₁,h₂]
  exact hp.symm.trans ((baseChange_index H Q e).trans (hi K))
/-- The indices on two arbitrary field sections coincide, since each
section shares an integral affine parameter chart with the generic point. -/
theorem constant [IsIntegral T.left] (L : Picard.Group (C ⊗ T).left) :
    ∃ i : ℤ, ∀ (K : Type u) [Field K] [Algebra R K] (a : affineTest R K ⟶ T),
      fiberIndex P a L = i := by
  let η := genericPoint T.left
  let F := T.left.residueField η
  let g := T.left.fromSpecResidueField η
  let := (Spec.preimage (g ≫ T.hom)).hom.toAlgebra
  let γ : affineTest R F ⟶ T := Over.homMk g (Spec.map_preimage _).symm
  refine ⟨fiberIndex P γ L,fun K _ _ a ↦ ?_⟩
  have : Subsingleton (affineTest R K).left := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  let x := a.left (IsLocalRing.closedPoint K)
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  have : Nonempty U := ⟨x,hx⟩
  let := openScalars T.hom U
  let j := chartTest T ⟨U,hU⟩
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion hU.fromSpec)
  have him : Set.range j.left = U := hU.range_fromSpec
  have ha : Set.range a.left ⊆ Set.range j.left := by
    rw [him]
    rintro _ ⟨z,rfl⟩
    obtain rfl : z = IsLocalRing.closedPoint K := Subsingleton.elim _ _
    exact hx
  have hg : Set.range γ.left ⊆ Set.range j.left := by
    rw [him]
    rintro _ ⟨z,rfl⟩
    change T.left.fromSpecResidueField η z ∈ U
    rw [Scheme.fromSpecResidueField_apply]
    exact (genericPoint_specializes x).mem_open U.isOpen hx
  let a' := PicardDescent.lift j a ha
  let γ' := PicardDescent.lift j γ hg
  obtain ⟨i,hi⟩ := affine_constant P (Picard.pull (C ◁ j).left L)
  calc
    fiberIndex P a L = fiberIndex P (a' ≫ j) L :=
      congrArg (fun b ↦ fiberIndex P b L) (PicardDescent.lift_fac j a ha).symm
    _ = i := (fiberIndex_comp P a' j L).trans (hi K a')
    _ = fiberIndex P (γ' ≫ j) L := (hi F γ').symm.trans (fiberIndex_comp P γ' j L).symm
    _ = fiberIndex P γ L := congrArg (fun b ↦ fiberIndex P b L) (PicardDescent.lift_fac j γ hg)
variable [GeometricallyIntegral C.hom] [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom]
theorem geometric_degree_zero {K : Type u} [Field K] [Algebra R K] [IsAlgClosed K]
    (L : Picard.Group (C ⊗ affineTest R K).left)
    (h : classIndex (pencilOn P K) L = classIndex (pencilOn P K) 1) :
    L ∈ degreeZeroClasses C (affineTest R K).hom := by
  let t := (affineTest R K).hom
  let X := pullback C.hom t
  let π := pullback.snd C.hom t
  have : IsIntegral X := fiberIntegral C t
  have : IsLocallyNoetherian X := fiberLocallyNoetherian C t
  have : AlgebraicGeometry.IsNoetherian X := fiberNoetherian C t
  let hd := dvr_curve_point π
  obtain ⟨D,hD⟩ := CurveDivisors.lineClass_surjective hd L
  let Q := pencilOn P K
  have hx : weilEuler hd D.toAdd Q = classIndex Q L :=
    congr_frames Q ((weilFrames_class hd D.toAdd).trans (hD.trans (classFrames_class L).symm))
  have h₀ : weilEuler hd 0 Q = classIndex Q 1 :=
    congr_frames Q ((weilFrames_class hd 0).trans
      ((CurveDivisors.lineClass hd).map_one.trans (classFrames_class (1 : Picard.Group X)).symm))
  have hz : DegreeClass.total D.toAdd = 0 := by
    have he := euler_degree hd D.toAdd Q
    rw [hx,h₀,h] at he
    change classIndex Q 1 = classIndex Q 1 - DegreeClass.total D.toAdd at he
    omega
  let e := Finsupp.domCongr (M := ℤ) (pointsEquiv C t)
  let d := e.symm D.toAdd
  have hed : e d = D.toAdd := e.apply_symm_apply _
  refine ⟨Multiplicative.ofAdd d,?_,?_⟩
  · change DegreeClass.total d = 0
    rw [← DegreeClass.total_domCongr (pointsEquiv C t) d]
    exact (congrArg DegreeClass.total hed).trans hz
  · change CurveDivisors.lineClass hd (.ofAdd (e d)) = L
    rw [hed]
    exact hD
include P in
/-- An integral parameter scheme and a single trivial geometric fiber
suffice to put a rigidified family in the relative degree-zero Picard group. -/
theorem relative_of_trivial_fiber [IsIntegral T.left]
    (c : Over.mk (𝟙 _) ⟶ C) (L : Picard.Group (C ⊗ T).left)
    (hc : Picard.pull (RelativePicard.mark c T).left L = 1)
    {F : Type u} [Field F] [Algebra R F] (b : affineTest R F ⟶ T)
    (hb : Picard.pull (C ◁ b).left L = 1) : L ∈ RelativePicard.classes c T := by
  obtain ⟨i,hi⟩ := constant P L
  obtain ⟨j,hj⟩ := constant P (1 : Picard.Group (C ⊗ T).left)
  have eq : i = j := by
    rw [← hi F b,← hj F b,fiberIndex,fiberIndex,hb,map_one]
  refine ⟨hc, fun K _ _ t a ↦ ?_⟩
  obtain ⟨φ,rfl⟩ := Spec.map_surjective t
  let := φ.hom.toAlgebra
  let a' : affineTest R K ⟶ T := a
  have he := (hi K a').trans (eq.trans (hj K a').symm)
  apply geometric_degree_zero P (Picard.pull (C ◁ a').left L)
  simpa only [fiberIndex,map_one] using he
end
end Submission.Obl.Mazur__hecke_field_factor_rational_point_height.CurveEuler
