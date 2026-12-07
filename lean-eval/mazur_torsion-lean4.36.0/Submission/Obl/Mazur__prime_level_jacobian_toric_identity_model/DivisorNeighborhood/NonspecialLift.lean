import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood.WittJet
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood.FiberIdeal
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.NonspecialParameters
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FamilyLocus
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory IsLocalRing Polynomial
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction (specialMark)
open FrameSections HilbertChart LevelCrossings SemistablePicard NodalCurve
open scoped TensorProduct
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2000] Ring.toIntAlgebra AddCommGroup.toIntModule
attribute [local instance 2100] Algebra.toModule
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [IsLocalRing R] (D : LiftedJet p R)
abbrev LiftedJet.openChart := localizedOpen p R D.s
abbrev LiftedJet.specialPoint := D.integralPoint.map _ (Ideal.Quotient.mkₐ R (maximalIdeal R))
local notation "k" => ResidueField R
private theorem marked_closed (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {Q : K[X]}
    (e : finiteOrder p K ≃ₐ[K] polynomialGluing p Q) (t : K) :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom (branchValue p e t)) ≫ (finiteMark p K).left) := by
  have := proper_fiber p K
  let l := (componentMap p Q false).comp e.toAlgHom
  have hi : (Spec.map (CommRingCat.ofHom (branchValue p e t)) ≫ (finiteMark p K).left) ≫ (fiber p K).hom = 𝟙 _ := by
    rw [Category.assoc,(finiteMark p K).w]
    change Spec.map _ ≫ Spec.map _ = _
    rw [←Spec.map_comp,←Spec.map_id]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    change (l (algebraMap K (finiteOrder p K) r)).eval t = r
    rw [l.commutes]
    exact eval_C
  exact isClosedImmersion_of_comp_eq_id (fiber p K).hom _ hi
set_option maxHeartbeats 600000 in
theorem LiftedJet.specialIdeal :
    (D.openChart.ideal D.specialPoint).comap (fiberTestIso p R k).hom = D.pointIdeal^(D.Q.natDegree-1) := by
  let f := branchValue p D.chart D.t
  have := marked_closed p D.chart D.t
  have hc : Function.Surjective (algebraMap R k) := IsLocalRing.residue_surjective
  have hm (z : finiteOrder p R) : (1:k) ⊗ₜ[R] (algebraMap _ (Localization.Away D.s) z) ∈ D.specialPoint.ideal ↔
      orderReduction p (algebraMap R k) z ∈ (RingHom.ker f)^(D.Q.natDegree-1) := D.reduction_ideal z
  have h := fiber_ideal_power (R := R) («k» := k) p hc D.s (n := D.Q.natDegree-1) D.specialPoint f hm
  exact h.trans (congrArg (· ^ (D.Q.natDegree-1)) D.point_eq.symm)
theorem LiftedJet.unramified :
    (aeval (R := R) (localizedParameter p R D.s)).toRingHom.FormallyUnramified :=
  RingHom.Etale.formallyUnramified _ (localized_parameter_etale p D.s D.etale)
theorem LiftedJet.flat : (aeval (R := R) (localizedParameter p R D.s)).toRingHom.Flat :=
  (RingHom.Etale.iff_flat_and_formallyUnramified.mp (localized_parameter_etale p D.s D.etale)).1
private theorem fiberTest_preimage (p : ℕ) (R K : Type) [CommRing R] [Field K] [Algebra R K] (U : (model p).left.Opens) :
    (fiberTestIso p R K).hom ⁻¹ᵁ
        (pullback.fst (fiber p R).hom (affineTest R K).hom ⁻¹ᵁ (pullback.fst (model p).hom (baseMap ℤ R) ⁻¹ᵁ U)) =
      pullback.fst (model p).hom (baseMap ℤ K) ⁻¹ᵁ U := by
  let f := pullback.fst (fiber p R).hom (affineTest R K).hom
  let g := pullback.fst (model p).hom (baseMap ℤ R)
  let t := pullback.fst (model p).hom (baseMap ℤ K)
  let E := fiberTestIso p R K
  have he : E.hom ≫ f = ModularAdicPicard.change p (algebraMap R K) :=
    (modular_change_cartesian p (algebraMap R K)).isoPullback_hom_fst
  have e : E.hom ≫ f ≫ g = t := by rw [←Category.assoc,he]; exact pullback.lift_fst ..
  exact (show E.hom ⁻¹ᵁ (f ⁻¹ᵁ (g ⁻¹ᵁ U)) = (E.hom ≫ f ≫ g) ⁻¹ᵁ U by simp only [Scheme.Hom.comp_preimage]).trans
    (congrArg (fun m ↦ m ⁻¹ᵁ U) e)
theorem LiftedJet.finiteType : Algebra.FiniteType R (Localization.Away D.s) := by
  have : Algebra.FinitePresentation R (Localization.Away D.s) := (smooth_localized_parameter p D.s D.etale).finitePresentation
  exact Algebra.FiniteType.of_finitePresentation
variable [IsNoetherianRing R]
local instance : IsProper (fiber p R).hom := proper_fiber p R
attribute [local instance 3000] LiftedJet.finiteType
set_option maxHeartbeats 800000 in
theorem LiftedJet.nonspecial_special :
    D.openChart.nonspecialOpen (modular_pencil p R) D.unramified D.flat D.specialPoint = ⊤ := by
  let C := fiber p R
  let P := modular_pencil p R
  let T := affineTest R k
  let W := D.openChart
  let x := D.specialPoint
  let E := fiberTestIso p R k
  let F := W.dualFrames D.unramified D.flat x
  let n := D.Q.natDegree-1
  let G := (CartierIdeal.presentation D.pointIdeal D.cartier).frames⁻¹^n
  have hI := D.specialIdeal
  have hc : CartierIdeal.IsCartier ((W.ideal x).comap E.hom) := hI ▸ isCartier_pow D.pointIdeal D.cartier n
  have hline : Picard.pull E.hom (W.lineClass D.unramified D.flat x) =
      (CartierIdeal.lineClass D.pointIdeal D.cartier)^n := by
    have e := CartierIdeal.pull_lineClass (W.ideal x) (W.isCartier D.unramified D.flat x) E.hom hc
    change Picard.pull E.hom (CartierIdeal.lineClass _ _) = _
    refine e.trans ?_
    apply Eq.trans _ (lineClass_pow D.pointIdeal D.cartier n)
    congr 1
  have hframe : (QuotientGroup.mk (pullFrames E.hom F) : Picard.Group _) = QuotientGroup.mk G := by
    change Picard.pull E.hom (W.lineClass D.unramified D.flat x)⁻¹ = _
    rw [map_inv,hline]
    exact (inv_pow (CartierIdeal.lineClass D.pointIdeal D.cartier) n).symm
  have equalId : baseMap k k = 𝟙 _ := by rw [←Spec.map_id]; rfl
  let H : IsPullback E.hom (fiber p k).hom (PicardDescent.proj C T) (baseMap k k) := by
    rw [equalId]
    apply IsPullback.of_horiz_isIso
    constructor
    rw [Category.comp_id]
    exact (modular_change_cartesian p (algebraMap R k)).isoPullback_hom_snd
  have hg := (good_congr (fiber p k).hom (modular_pencil p k) hframe 1).mpr D.nonspecial
  have hp := (good_opens ((testCover P k).baseChange H) (modular_pencil p k)
    (fiberTest_preimage p R k _) (fiberTest_preimage p R k _) (pullFrames E.hom F) 1).mpr hg
  apply top_unique
  intro z _
  change NonspecialAt (testCover P k) F 1 z
  have hz : z = FieldConditions.kernelPoint k k := @Subsingleton.elim (PrimeSpectrum k) inferInstance _ _
  rw [hz]
  exact (FieldConditions.good_at_point H (testCover P k) F 1).mp hp
set_option maxHeartbeats 600000 in
theorem LiftedJet.nonspecial_integral :
    D.openChart.nonspecialOpen (modular_pencil p R) D.unramified D.flat D.integralPoint = ⊤ := by
  let U := D.openChart.nonspecialOpen (modular_pencil p R) D.unramified D.flat D.integralPoint
  let r := Ideal.Quotient.mkₐ R (maximalIdeal R)
  have hr : (testMap r).left ⁻¹ᵁ U = ⊤ :=
    (D.openChart.nonspecialOpen_map (modular_pencil p R) D.unramified D.flat D.integralPoint r).symm.trans D.nonspecial_special
  have hc : closedPoint R ∈ U := by
    have hz := hr.ge (show closedPoint k ∈ ⊤ from trivial)
    change PrimeSpectrum.comap (residue R) (closedPoint k) ∈ U at hz
    rwa [comap_closedPoint] at hz
  exact Scheme.preimage_eq_top_of_closedPoint_mem (𝟙 _) hc
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood
