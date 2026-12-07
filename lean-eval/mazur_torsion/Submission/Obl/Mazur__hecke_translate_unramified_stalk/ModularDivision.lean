import Submission.Obl.Mazur__hecke_translate_unramified_stalk.DivisionModel
import Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedFunctions
import Submission.Obl.Mazur__hecke_translate_unramified_stalk.TorsorExpansion
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk.FrobeniusTorsor
open AlgebraicGeometry CategoryTheory Limits IsLocalRing TensorProduct
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Lib.PrimeChartCompactification.ChartModel
open Submission.Lib.FiniteProjectiveLineFiber Submission.Lib.PrimeChartFiniteJ
open Submission.Lib.PrimeChartNormalization
open Submission.Lib.AbelSumDetection.SpecialChart
open Submission.Obl.Mazur__prime_level_chart_compactification
open Submission.Obl.Mazur__normalized_finite_j_open_smooth
open Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five (sectionMap ker_closed_fiber_app)
open OverlapPowers
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra FiniteOverring.ring FiniteOverring.alg
  FiniteOverring.finite FiniteOverring.free
set_option backward.isDefEq.respectTransparency false
variable (p : ℕ) [Fact p.Prime]
/-- The compactification used for the two affine charts is the smooth proper
model with geometrically integral fibers. -/
theorem modular_model_properties (hp : 13 < p) : SmoothOfRelativeDimension 1 (curve p).hom ∧
    IsProper (curve p).hom ∧ GeometricallyIntegral (curve p).hom := by
  have h := smooth_of_finiteJ_of_cusps p
    (Submission.Mazur.normalized_finite_j_open_smooth p hp)
    (Submission.Mazur.prime_chart_smooth_at_cusps p Fact.out hp)
  have := SmoothOfRelativeDimension.smooth 1 (curve p).hom
  have := separated_curve p
  have := universallyClosed_curve p
  have hp' : IsProper (curve p).hom := {}
  have := integral_curve p
  let c := infinity p ≫ inclusion p
  let f : curve p ⟶ Over.mk (structureMap BaseRing) := Over.homMk (projection p) rfl
  have hc : ConnectedSpace (pullback (curve p).hom specialPoint : Scheme) :=
    Submission.Mazur.connected_closed_fiber_of_finite_projective_line_cover
    (curve p) f (finite_projection p) (isIso_appTop_of_section (curve p) c) c
  have hspecial := integral_of_connected_smooth_curve (pullback.snd (curve p).hom specialPoint)
  have : IsIntegral (pullback (curve p).hom (Spec.map (CommRingCat.ofHom
      (algebraMap BaseRing (ResidueField BaseRing))))) :=
    hspecial
  have := openImmersion_inclusion p
  have := baseRing_isDiscreteValuationRing
  exact ⟨h, hp', geometricallyIntegral_of_dvr_fibers ℚ _ (geometricallyIntegral_generic_model p)
    (geometricallyIntegral_modelFiber_of_integral _ p (inclusion p))⟩
private theorem chart_projection :
    (inclusion p).left ≫ projection p =
      Spec.map (CommRingCat.ofHom (polyToChart p).toRingHom) ≫ affineChart BaseRing := by
  have := proper_structureMap BaseRing
  have := quasiSeparatedSpace_of_quasiSeparated (structureMap BaseRing)
  have : IsAffine (chart p).left := inferInstanceAs (IsAffine (Spec (.of (chartAlgebra p))))
  have : QuasiCompact (toProjectiveLine p) := by
    have : QuasiCompact (toProjectiveLine p ≫ structureMap BaseRing) := by
      rw [toLine_over_base]
      exact inferInstanceAs (QuasiCompact (Spec.map _))
    exact QuasiCompact.of_comp _ (structureMap BaseRing)
  exact (Scheme.Hom.toNormalization_fromNormalization (toProjectiveLine p)).trans (toLine_factor p)
/-- The projective line over the integral base is reduced, as seen on its two
polynomial charts. -/
private theorem reduced_line (R : Type) [CommRing R] [IsDomain R] : IsReduced (Proj (grading R)) := by
  apply +allowSynthFailures isReduced_of_isReduced_stalk
  intro x
  obtain ⟨a, ha⟩ : ∃ a : Fin 2, x ∈ coordOpen R a := (mem_coordinate_open R x).elim
    (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)
  have U := coordAffine R a
  have E : Nonempty (Γ(Proj (grading R), coordOpen R a) ≃+* Polynomial R) := by
    fin_cases a
    · exact ⟨coordSectionsEquiv R (finiteLineEquiv R)⟩
    · exact ⟨coordSectionsEquiv R (affineEquiv R)⟩
  have : IsDomain Γ(Proj (grading R), coordOpen R a) := E.some.injective.isDomain E.some
  obtain ⟨y,rfl⟩ := U.range_fromSpec.ge ha
  exact isReduced_of_injective _ (asIso (U.fromSpec.stalkMap y)).commRingCatIsoToRingEquiv.injective
private theorem dominant_projection : IsSchemeTheoreticallyDominant (projection p) := by
  let R := BaseRing
  let L := Proj (grading R)
  have := reduced_line R
  have : IsOpenImmersion (affineChart R) := openImmersion_affineChart R
  let P := affineChart R (⊥ : PrimeSpectrum (Polynomial R))
  let z : ProjectiveSpectrum (grading R) := ⟨⊥,Ideal.isPrime_bot,fun h => P.not_irrelevant_le (h.trans bot_le)⟩
  have hz : IsGenericPoint z Set.univ := by
    rw [isGenericPoint_def, Set.eq_univ_iff_forall]
    exact fun x => (ProjectiveSpectrum.le_iff_mem_closure _ z x).mp
      (show z.asHomogeneousIdeal ≤ x.asHomogeneousIdeal from bot_le)
  have : PreirreducibleSpace L := ⟨hz.isIrreducible.isPreirreducible⟩
  have : IsDominant (affineChart R) := ⟨(affineChart R).isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace _⟩
  have hi : Function.Injective (polyToChart p) :=
    (Subalgebra.inclusion_injective (line_le_chart p)).comp reciprocalLineEquiv.injective
  have : IsDominant (Spec.map (CommRingCat.ofHom (polyToChart p).toRingHom)) := by
    constructor
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    exact ((RingHom.injective_iff_ker_eq_bot _).mp hi).le.trans bot_le
  have : IsDominant ((inclusion p).left ≫ projection p) := by rw [chart_projection]; infer_instance
  have := IsDominant.of_comp (inclusion p).left (projection p)
  exact IsSchemeTheoreticallyDominant.of_isDominant _
private theorem maximalIdeal_five : maximalIdeal BaseRing = Ideal.span {(5 : BaseRing)} := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let v := Rat.padicValuation 5
  have hv : v (5 : ℚ) = WithZero.exp (-1 : ℤ) := Rat.padicValuation_self 5
  have : v.IsNontrivial := ⟨5, hv ▸ WithZero.exp_ne_zero, by
    rw [hv, ← WithZero.exp_zero, ne_eq, WithZero.exp_injective.eq_iff]; decide⟩
  apply Valuation.IsUniformizer.is_generator (v := v)
  rw [Valuation.IsUniformizer.iff, Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
    (Rat.surjective_padicValuation 5)]
  exact hv
/-- The closed-fiber test on the integral division cover of the canonical
modular curve. The points of the marked finite fiber project to the cusp. -/
theorem modular_division_overring (hp : 13 < p) (J : AbelianScheme base)
    (b : curve p ⟶ J.group.X) (hb : IsAlbanese (infinity p ≫ inclusion p) J b)
    {B : Type} [CommRing B] [Algebra BaseRing B] [Module.Finite BaseRing B] [Module.Free BaseRing B]
    (ε : B →ₐ[BaseRing] BaseRing)
    (u : Spec (.of B) ⟶ (division J b 5).left)
    (hu : u ≫ (pullback.fst b (power J 5)).left =
      Spec.map (CommRingCat.ofHom (algebraMap BaseRing B)) ≫ (infinity p ≫ inclusion p).left)
    (v : Spec (.of (k ⊗[BaseRing] B)) ⟶ pullback (division J b 5).hom i)
    (hsq : v ≫ pullback.fst (division J b 5).hom i = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : B →ₐ[BaseRing] k ⊗[BaseRing] B).toRingHom) ≫ u)
    {ι : Type*} [Finite ι] (φ : ι → k ⊗[BaseRing] B) (χ : ι → k)
    (hχ : ∀ n x, (1:k) ⊗ₜ[BaseRing] x = φ n → r (ε x) = χ n)
    (hext : ∀ n, ∃ z : Γ(pullback (division J b 5).hom i, ⊤),
      (Scheme.ΓSpecIso (.of (k ⊗[BaseRing] B))).hom (v.appTop z) = φ n) :
    ∃ D : FiniteOverring BaseRing B, ∀ n,
      Algebra.TensorProduct.map (AlgHom.id k k) D.inclusion (φ n) =
        algebraMap k (k ⊗[BaseRing] D.carrier) (χ n) := by
  obtain ⟨hs,hp',hgi⟩ := modular_model_properties p hp
  let Y := division J b 5
  let pr := pullback.fst b (power J 5)
  let m := pr.left ≫ projection p
  have := integral_curve p
  have := division_integral J b (infinity p ≫ inclusion p) hb
  obtain ⟨hf,hl,hsur⟩ := division_projection_properties J b
  have := finite_projection p
  have : IsSchemeTheoreticallyDominant pr.left := IsSchemeTheoreticallyDominant.of_isDominant _
  have := dominant_projection p
  have hm : m ≫ structureMap BaseRing = Y.hom := by
    change (pr.left ≫ projection p) ≫ _ = _
    rw [Category.assoc]; exact pr.w
  have : IsIso (m ≫ structureMap BaseRing).appTop := hm ▸ division_constants J b _ hb
  have hbase : u ≫ m ≫ structureMap BaseRing = Spec.map (CommRingCat.ofHom (algebraMap BaseRing B)) := by
    change u ≫ (pr.left ≫ projection p) ≫ _ = _
    rw [Category.assoc, ← Category.assoc u, hu, Category.assoc]
    change _ ≫ (infinity p ≫ inclusion p).left ≫ (curve p).hom = _
    rw [(infinity p ≫ inclusion p).w]; exact Category.comp_id _
  have hchart : ⊤ ≤ u ⁻¹ᵁ (m ⁻¹ᵁ coordOpen BaseRing 1) := by
    intro x _
    change ((u ≫ pr.left) ≫ projection p) x ∈ coordOpen BaseRing 1
    rw [hu, Category.assoc, Over.comp_left, Category.assoc, chart_projection]
    apply (range_affineChart BaseRing).le
    exact Set.mem_range_self _
  have := baseRing_isDiscreteValuationRing
  have := cusp_residue_char
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom r) residue_surjective
  apply overring_of_extending_functions m ε u hbase hchart (pullback.fst Y.hom i) _ v hsq φ χ hχ hext
  intro W hW
  calc
    _ = (maximalIdeal BaseRing).map (sectionMap Y.hom W).hom :=
      ker_closed_fiber_app (maximalIdeal BaseRing) Y.hom hW
    _ = _ := by rw [maximalIdeal_five, Ideal.map_span, Set.image_singleton, map_ofNat]
end
end Submission.Obl.Mazur__hecke_translate_unramified_stalk.FrobeniusTorsor
