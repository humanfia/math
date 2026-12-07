import Submission.Obl.Mazur__hecke_translate_unramified_stalk.SpecialSlope
import Submission.Lib.GroupHomExtension
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk
open AlgebraicGeometry CategoryTheory Limits MonObj IsLocalRing
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese Submission.Lib.CuspCotangentMap
open Submission.Lib.CuspVelocity Submission.Lib.AbelSumDetection
open Submission.Lib.AbelSumDetection.SpecialChart
open Submission.Obl.Mazur__cotangent_expansion_injective_of_smooth_sum.SpecialSeries
open scoped DifferentialThickening
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {p : ℕ} [Fact p.Prime] {A : AbelianScheme base} (a : chart p ⟶ A.group.X)
private abbrev Dp := DifferentialThickening.Thickening k (B p)
private abbrev constMap := DifferentialThickening.constant k (B p)
private abbrev moveMap := DifferentialThickening.moving k (B p)
private abbrev redMap := DifferentialThickening.reduce k (B p)
private abbrev cuspScalarMap := (algebraMap k (B p)).comp r
private abbrev diskDiff := differentialPoint a r (germ p) (baseHom_ext ..)
private theorem diskDiff_eq_one (hz : ∀ u, invariantExpansion a u = 0) :
    diskDiff a = 1 := by
  let δ := diskDiff a
  let v := germValue (origin A) δ.left (differentialPoint_center a r (germ p) (baseHom_ext ..))
  have hv (u) : (v u).snd = 0 := specialSlope_injective p
    ((slope_form_of_zero a u (hz u)).trans (map_zero (slope p)).symm)
  let σ := (constMap (p := p)).comp (redMap (p := p))
  have he : CommRingCat.ofHom v ≫ CommRingCat.ofHom σ = CommRingCat.ofHom v := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro u
    change σ (v u) = v u
    exact TrivSqZeroExt.ext (x := σ (v u)) (y := v u) rfl (hv u).symm
  have hvSpec : Spec.map (CommRingCat.ofHom v) ≫ A.group.X.left.fromSpecStalk (origin A) = δ.left :=
    spec_germValue ..
  have hzSpec : Spec.map (CommRingCat.ofHom σ) ≫ δ.left = δ.left := by
    rw [← hvSpec, ← Category.assoc, ← Spec.map_comp, he]
  have hr : Spec.map (CommRingCat.ofHom (redMap (p := p))) ≫ δ.left =
      (1 : testSpec (cuspScalarMap (p := p)) ⟶ A.group.X).left :=
    congrArg Over.Hom.left (differentialPoint_reduce a r (germ p) (baseHom_ext ..))
  apply Over.OverMorphism.ext
  change δ.left = _
  rw [← hzSpec]
  change Spec.map (CommRingCat.ofHom (redMap (p := p)) ≫ CommRingCat.ofHom (constMap (p := p))) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, hr]
  change Spec.map (CommRingCat.ofHom (constMap (p := p))) ≫
    Spec.map (CommRingCat.ofHom (cuspScalarMap (p := p))) ≫ η[A.group.X].left =
    Spec.map (CommRingCat.ofHom (infinitesimalBase (A := B p) r)) ≫ η[A.group.X].left
  rw [← Category.assoc, ← Spec.map_comp]
  rfl
/-- Testing the complete translated tangent vector on all origin germs detects
the usual relative differential on the special cusp stalk. -/
theorem quotient_stalk_differential_zero (hz : ∀ u, invariantExpansion a u = 0) :
    let f := ((Over.pullback i).map a).left
    ∀ b, KaehlerDifferential.D k (B p) ((f.stalkMap (c p)) b) = 0 := by
  let f := ((Over.pullback i).map a).left
  let y := f (c p)
  let s := (U p).left.fromSpecStalk (c p)
  let t := pullback.fst A.group.X.hom i
  let v := moveMap (p := p)
  let w := constMap (p := p)
  have hv : Spec.map (CommRingCat.ofHom v) ≫ s ≫ f =
      Spec.map (CommRingCat.ofHom w) ≫ s ≫ f := by
    have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ residue_surjective
    have : IsClosedImmersion t := inferInstanceAs (IsClosedImmersion (pullback.fst _ i))
    apply (cancel_mono t).mp
    have sq := (Submission.Lib.GroupHomExtension.base_change_square i a).w
    have gspec : Spec.map (CommRingCat.ofHom (germ p)) = s ≫ pullback.fst (chart p).hom i :=
      Spec.map_preimage _
    have h := congrArg Over.Hom.left (div_eq_one.mp (diskDiff_eq_one a hz))
    change Spec.map (CommRingCat.ofHom (germ p) ≫ CommRingCat.ofHom v) ≫ a.left =
      Spec.map (CommRingCat.ofHom (germ p) ≫ CommRingCat.ofHom w) ≫ a.left at h
    simpa only [Spec.map_comp, gspec, Category.assoc, sq, f, s, t] using h
  have eq (g : B p →+* Dp (p := p)) : Spec.map (CommRingCat.ofHom g) ≫ s ≫ f =
      Spec.map (f.stalkMap (c p) ≫ CommRingCat.ofHom g) ≫
        ((Over.pullback i).obj A.group.X).left.fromSpecStalk y := by
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk]
  rw [eq, eq] at hv
  have he := Spec.map_inj.mp ((cancel_mono _).mp hv)
  change ∀ b, KaehlerDifferential.D k (B p) (f.stalkMap (c p) b) = 0
  intro b
  exact congrArg (fun m : ((Over.pullback i).obj A.group.X).left.presheaf.stalk y ⟶
      CommRingCat.of (Dp (p := p)) ↦ (m b).snd) he
/-- The generic stalk is a localization in an affine chart around the image
of a given point. Vanishing of a pulled-back differential at that point
therefore implies vanishing on every germ at the generic image. -/
theorem generic_differential_zero_of_stalk {X Y : Scheme.{0}} [IsIntegral X] (f : X ⟶ Y) (x : X)
    {K : Type} [Field K] [Algebra K (X.presheaf.stalk x)] [Algebra K X.functionField]
    [IsScalarTower K (X.presheaf.stalk x) X.functionField]
    (h : ∀ s, KaehlerDifferential.D K (X.presheaf.stalk x) (f.stalkMap x s) = 0) :
    ∀ s, KaehlerDifferential.D K X.functionField (f.stalkMap (genericPoint X) s) = 0 := by
  let z := genericPoint X
  obtain ⟨W, hW, hx, -⟩ := exists_isAffineOpen_mem_and_subset (show f x ∈ (⊤ : Y.Opens) from trivial)
  have hz : f z ∈ W := ((genericPoint_specializes x).map f.continuous).mem_open W.isOpen hx
  let st := Y.presheaf.stalk (f z)
  let T := DifferentialThickening.Thickening K X.functionField
  let φ : st →+* T := (DifferentialThickening.moving K X.functionField).comp (f.stalkMap z).hom
  let ψ : st →+* T := (DifferentialThickening.constant K X.functionField).comp (f.stalkMap z).hom
  have he : φ = ψ := by
    let P := (hW.primeIdealOf ⟨f z, hz⟩).asIdeal.primeCompl
    let := TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨f z, hz⟩ : W)
    have : IsLocalization P st := hW.isLocalization_stalk _
    apply IsLocalization.ringHom_ext P
    ext1 a
    let t := (f.app W) a
    have hs (y : X) (hy : f y ∈ W) : f.stalkMap y (Y.presheaf.germ W (f y) hy a) =
        X.presheaf.germ (f ⁻¹ᵁ W) y hy t :=
      congrArg (fun m : Γ(Y, W) ⟶ X.presheaf.stalk y ↦ m a) (f.germ_stalkMap W y hy)
    have : Nonempty (f ⁻¹ᵁ W) := ⟨x,hx⟩
    have eq : f.stalkMap z (Y.presheaf.germ W (f z) hz a) =
        algebraMap (X.presheaf.stalk x) X.functionField (f.stalkMap x (Y.presheaf.germ W (f x) hx a)) := by
      rw [hs, hs]
      exact (X.algebraMap_germ_eq_germToFunctionField hx t).symm
    apply TrivSqZeroExt.ext
    · rfl
    · change KaehlerDifferential.D K X.functionField (f.stalkMap z (Y.presheaf.germ W (f z) hz a)) = 0
      rw [eq, ← KaehlerDifferential.map_D K K (X.presheaf.stalk x) X.functionField, h, map_zero]
  exact fun s ↦ congrArg TrivSqZeroExt.snd (RingHom.congr_fun he s)
end
end Submission.Obl.Mazur__hecke_translate_unramified_stalk
