import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PencilBaseChange
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {X Y : Scheme.{u}} {p : X ⟶ Spec (.of R)} {q : Y ⟶ Spec (.of S)} {f : Y ⟶ X}
  (H : IsPullback f q p (baseMap R S)) (C : PencilCover p) (e : Frames X)
def overSections (p : X ⟶ Spec (.of R)) (e : Frames X) (U : X.Opens) : ModuleCat R :=
  letI := sectionScalars p e U
  ModuleCat.of R (sections e U)
abbrev differential : (overSections p e C.l.U × overSections p e C.r.U) →ₗ[R]
    overSections p e (C.l.U ⊓ C.r.U) := sectionDiff p e C.l.U C.r.U
abbrev kernelEquiv : overSections p e ⊤ ≃ₗ[R] (differential C e).ker := globalKernelEquiv p e C.cover
def Good (m : ℕ) : Prop :=
  Function.Surjective (differential C e) ∧ Module.finrank R (overSections p e ⊤) = m
def NonspecialAt (m : ℕ) (x : PrimeSpectrum R) : Prop :=
  let d := (differential C e).baseChange x.asIdeal.ResidueField
  Function.Surjective d ∧ Module.finrank x.asIdeal.ResidueField d.ker = m
theorem differential_finiteModel : ChartComplex.FiniteModel (differential C e) := finite_model_of_pencil e C
theorem isOpen_nonspecialAt (m : ℕ) : IsOpen {x | NonspecialAt C e m x} :=
  (differential_finiteModel C e).isOpen m
abbrev globalsMap :
    letI := Module.compHom (overSections q (pullFrames f e) ⊤) (algebraMap R S)
    overSections p e ⊤ →ₗ[R] overSections q (pullFrames f e) ⊤ :=
  sectionMapOver p q f H.w e ⊤
/-- The same cohomology calculation controls every affine base change. -/
theorem compare_differentials :
    letI := Module.compHom (overSections q (pullFrames f e) ⊤) (algebraMap R S)
    letI : IsScalarTower R S (overSections q (pullFrames f e) ⊤) := IsScalarTower.of_compHom ..
    let d := differential C e
    let d' := differential (C.baseChange H) (pullFrames f e)
    (Function.Surjective (d.baseChange S) ↔ Function.Surjective d') ∧
      Nonempty ((d.baseChange S).ker ≃ₗ[S] overSections q (pullFrames f e) ⊤) ∧
      (Function.Surjective d → IsBaseChange S (globalsMap H e)) := by
  let e' := pullFrames f e
  let U := C.l.U
  let V := C.r.U
  let Z := U ⊓ V
  let d := differential C e
  let N (T : X.Opens) := overSections q e' (f ⁻¹ᵁ T)
  let d' : (N U × N V) →ₗ[S] N Z := differential (C.baseChange H) e'
  let mR (T : X.Opens) : Module R (N T) := Module.compHom (N T) (algebraMap R S)
  let hT (T : X.Opens) : letI := mR T; IsScalarTower R S (N T) :=
    letI := mR T
    IsScalarTower.of_compHom ..
  let u (T : X.Opens) : letI := mR T; overSections p e T →ₗ[R] N T :=
    sectionMapOver p q f H.w e T
  let := mR U
  let := mR V
  let := mR Z
  let := mR ⊤
  have := hT U
  have := hT V
  have := hT Z
  have := hT ⊤
  have bu := isBaseChange_sectionMapOver p q f H e C.l.affine
  have bv := isBaseChange_sectionMapOver p q f H e C.r.affine
  have bz := isBaseChange_sectionMapOver p q f H e
    (C.left_basic ▸ C.l.affine.basicOpen C.l.a)
  let i := (u U).prodMap (u V)
  have hi : IsBaseChange S i := IsBaseChange.prodMap _ _ bu bv
  have hw : ∀ a, d' (i a) = u Z (d a) := by
    intro a
    apply Subtype.ext
    funext z
    change _ + -_ = (f.stalkMap z.val).hom (_ + -_)
    rw [map_add,map_neg]
    rfl
  refine ⟨ChartComplex.surjective_baseChange_iff d d' i (u Z) hw hi bz,
    ⟨(ChartComplex.equivFiberKernel d d' i (u Z) hw hi bz).trans (kernelEquiv (C.baseChange H) e').symm⟩,?_⟩
  intro hd
  have := (differential_finiteModel C e).target_projective
  obtain ⟨s,hs⟩ := d.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hd)
  let := Module.compHom (overSections q (pullFrames f e) ⊤) (algebraMap R S)
  have : IsScalarTower R S (overSections q (pullFrames f e) ⊤) := IsScalarTower.of_compHom ..
  have hkernel := (ChartComplex.split_baseChange d d' i (u Z) hw hi bz s hs).2
  let eK : overSections q (pullFrames f e) ⊤ ≃ₗ[S] d'.ker := kernelEquiv (C.baseChange H) e'
  exact (IsBaseChange.iff_of_equiv_comm (kernelEquiv C e) eK
    (f := globalsMap H e) (f' := ChartComplex.kernelMap d d' i (u Z) hw) (by ext x : 1; rfl)).mpr hkernel
theorem good_iff_baseChange (m : ℕ) :
    Good (C.baseChange H) (pullFrames f e) m ↔
      Function.Surjective ((differential C e).baseChange S) ∧
      Module.finrank S ((differential C e).baseChange S).ker = m := by
  obtain ⟨hs,⟨k⟩,_⟩ := compare_differentials H C e
  exact and_congr hs.symm (by rw [k.finrank_eq])
/-- Global sections on an affine in the nonspecial locus are finite
projective of constant rank. -/
theorem global_nonspecial {m : ℕ} (h : ∀ x, NonspecialAt C e m x) :
    Function.Surjective (differential C e) ∧ Module.Finite R (overSections p e ⊤) ∧
    Module.Projective R (overSections p e ⊤) ∧
    ∀ x : PrimeSpectrum R, Module.rankAtStalk (overSections p e ⊤) x = m := by
  obtain ⟨⟨s,hs⟩,hf,hp,hr⟩ := (differential_finiteModel C e).kernel h
  let k := kernelEquiv C e
  have hs' : Function.Surjective (differential C e) :=
    fun x => ⟨s x,DFunLike.congr_fun hs x⟩
  refine ⟨hs',Module.Finite.equiv k.symm,Module.Projective.of_equiv k.symm,fun x => ?_⟩
  rw [Module.rankAtStalk_eq_of_equiv k,hr]
theorem baseChange_nonspecial {m : ℕ} (h : ∀ x, NonspecialAt C e m x) :
    letI := Module.compHom (overSections q (pullFrames f e) ⊤) (algebraMap R S)
    letI : IsScalarTower R S (overSections q (pullFrames f e) ⊤) := IsScalarTower.of_compHom ..
    IsBaseChange S (globalsMap H e) := (compare_differentials H C e).2.2 (global_nonspecial C e h).1
/-- The open fiber condition is equivalent to the conditions on sections
and their obstruction on the residue curve itself. -/
theorem good_residue (x : PrimeSpectrum R) {Y : Scheme.{u}}
    {q : Y ⟶ Spec (.of x.asIdeal.ResidueField)} {f : Y ⟶ X}
    (H : IsPullback f q p (baseMap R x.asIdeal.ResidueField)) (m : ℕ) :
    Good (C.baseChange H) (pullFrames f e) m ↔ NonspecialAt C e m x := good_iff_baseChange H C e m
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
