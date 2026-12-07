import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood.NonspecialLift
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood.CuspAvoidance
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood.Translate
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalDivisorChart
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood
open AlgebraicGeometry CategoryTheory Limits Opposite
open Submission.Lib.SplitToricReduction
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open HilbertChart FrameSections NodalPicardFunctor NodalCurve SemistablePicard
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra AddCommGroup.toIntModule
attribute [local instance 2100] Algebra.toModule
set_option backward.isDefEq.respectTransparency false
abbrev fullWittPicard (p : ℕ) [Fact p.Prime] :=
  functor (sectionOver p (wittRing p)) (NodalDivisorChart.full (fiber p (wittRing p)))
set_option maxHeartbeats 800000 in
/-- The identity class belongs to a smooth representable open subfunctor
over W, for every prime level. -/
theorem witt_identity_chart (p : ℕ) [Fact p.Prime] :
    ∃ H : OpenChart (OpenChart.underlying (fullWittPicard p)), Smooth H.space.hom ∧
      ∃ σ : Over.mk (𝟙 (Spec (.of (wittRing p)))) ⟶ H.space, (fullWittPicard p).map σ.op H.value = 1 := by
  let R := wittRing p
  let C := fiber p R
  let c := sectionOver p R
  let P := modular_pencil p R
  obtain ⟨D⟩ := witt_jet p
  let W := D.openChart
  let n := D.Q.natDegree-1
  have := proper_fiber p R
  have : Algebra.Smooth R (Localization.Away D.s) := smooth_localized_parameter p D.s D.etale
  have : Algebra.FiniteType (wittRing p) (Localization.Away D.s) := D.finiteType
  let scalar : UniversallyScalar C := fun T ↦
    modular_witt_functions p T.hom _ _ (IsPullback.of_hasPullback C.hom T.hom)
  have hm := localizedOpen_avoids p R D.s
  have hl := localizedOpen_left p R D.s
  let H := NodalDivisorChart.chart W P D.unramified D.flat c hm hl (n := n) scalar
  have hs := NodalDivisorChart.chart_smooth W P D.unramified D.flat c hm hl (n := n) scalar
  obtain ⟨f,_⟩ := (W.lift_iff P D.unramified D.flat D.integralPoint).mpr D.nonspecial_integral
  have e : (affineTest R R).hom = 𝟙 (Spec (.of R)) := Spec.map_id (.of R)
  let j : Over.mk (𝟙 (Spec (.of R))) ⟶ affineTest R R := Over.homMk (𝟙 _) ((Category.id_comp _).trans e)
  exact translate_to_identity (fullWittPicard p) H hs (j ≫ f)
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood
