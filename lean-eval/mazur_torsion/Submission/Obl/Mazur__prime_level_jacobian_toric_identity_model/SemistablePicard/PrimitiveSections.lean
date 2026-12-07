import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.FrameReduction
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.TensorProduct.Quotient
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.CurveCohomology
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.PrimitiveSections
open CategoryTheory AlgebraicGeometry Limits IsLocalRing
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open FrameSections TensorProduct
open scoped TensorProduct Pointwise
noncomputable section
universe u
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module R V] [Module R W]
  (d : V →ₗ[R] W)
private theorem finite_kernel (H : ChartComplex.FiniteModel d) : Module.Finite R d.ker := by
  obtain ⟨n,h,g,hg,hf,_⟩ := H.augmentation
  let f : d.ker →ₗ[R] (d.coprod h).ker := {
    toFun x := ⟨(x.val,0), by simp⟩
    map_add' _ _ := by ext <;> simp
    map_smul' _ _ := by ext <;> simp }
  exact Module.Finite.of_injective f (fun _ _ he ↦ Subtype.ext (congrArg (fun z : (d.coprod h).ker ↦ z.val.1) he))
/-- A nonzero generic kernel gives a kernel vector primitive even in the
ambient module. The projective overlap is torsion-free, so dividing a cycle
by a uniformizer still gives a cycle. -/
theorem primitive (H : ChartComplex.FiniteModel d) (F : Type u) [Field F] [Algebra R F]
    [IsFractionRing R F] [Nontrivial (d.baseChange F).ker] (π : R) (hπ : Irreducible π) :
    ∃ x : d.ker, ∀ y : V, x.val ≠ π • y := by
  have E : F ⊗[R] d.ker ≃ₗ[F] (d.baseChange F).ker := LinearMap.tensorKerEquiv F F d
  have : Nontrivial d.ker := by
    by_contra! hs
    have : Subsingleton (F ⊗[R] d.ker) := inferInstance
    exact (not_subsingleton ((d.baseChange F).ker)) (E.surjective.subsingleton)
  have := finite_kernel d H
  have : Module.Projective R W := H.target_projective
  have hJ : maximalIdeal R ≤ (Module.annihilator R d.ker).jacobson :=
    (jacobson_eq_maximalIdeal (R := R) (I := ⊥) bot_ne_top) ▸ Ideal.jacobson_mono bot_le
  have hne := Submodule.top_ne_pointwise_smul_of_mem_jacobson_annihilator (M := d.ker)
    (hJ ((mem_maximalIdeal π).mpr hπ.not_isUnit))
  obtain ⟨z,_,hz⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hne.symm)
  refine ⟨z,fun y h ↦ hz ?_⟩
  have hz' : π • d y = 0 := by simp [← map_smul, ← h]
  have hy := (smul_eq_zero.mp hz').resolve_left hπ.ne_zero
  exact ⟨⟨y,hy⟩, Submodule.mem_top, Subtype.ext h.symm⟩
variable {X Y Z : Scheme.{u}} (p : X ⟶ Spec (.of R)) (P : PencilCover p)
  {F : Type u} [Field F] [Algebra R F] [IsFractionRing R F]
  {g : Y ⟶ Spec (.of F)} {j : Y ⟶ X} (G : IsPullback j g p (baseMap R F))
  {r : Z ⟶ Spec (.of (ResidueField R))} {i : Z ⟶ X} (S : IsPullback i r p (baseMap R (ResidueField R)))
include P G S in
/-- Nonzero generic sections on a proper pencil specialize to a nonzero section
after a suitable choice of integral lattice vector. -/
theorem exists_nonzero_reduction (e : Frames X) [Nontrivial (overSections g (pullFrames j e) ⊤)] :
    ∃ s : sections e ⊤, pullSections i e ⊤ s ≠ 0 := by
  let D := differential P e
  let E := (compare_differentials G P e).2.1.some
  have : Nontrivial (D.baseChange F).ker := E.symm.injective.nontrivial
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨z,hz⟩ := primitive D (differential_finiteModel P e) F π hπ
  let s := (kernelEquiv P e).symm z
  have eq : (kernelEquiv P e) s = z := (kernelEquiv P e).apply_symm_apply z
  have hl : restriction e (le_top : P.l.U ≤ ⊤) s = z.val.1 := congrArg (fun t : D.ker ↦ t.val.1) eq
  have hr : restriction e (le_top : P.r.U ≤ ⊤) s = z.val.2 := congrArg (fun t : D.ker ↦ t.val.2) eq
  refine ⟨s, fun hs ↦ ?_⟩
  have hzero (U : X.Opens) : pullSections i e U (restriction e le_top s) = 0 := by
    apply Subtype.ext
    funext y
    exact congrArg (fun w : sections (pullFrames i e) (i ⁻¹ᵁ ⊤) ↦ w.val ⟨y.val,trivial⟩) hs
  have u := hzero P.l.U
  have v := hzero P.r.U
  rw [hl] at u
  rw [hr] at v
  obtain ⟨a,ha⟩ := ((FrameReduction.affine_criterion p r i S e P.l.affine π hπ.maximalIdeal_eq).2 _).mp u
  obtain ⟨b,hb⟩ := ((FrameReduction.affine_criterion p r i S e P.r.affine π hπ.maximalIdeal_eq).2 _).mp v
  exact hz (a,b) (Prod.ext ha hb)
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.PrimitiveSections
