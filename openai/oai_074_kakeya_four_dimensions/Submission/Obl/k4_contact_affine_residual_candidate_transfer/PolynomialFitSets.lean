import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

namespace Submission.Obl.k4_contact_affine_residual_candidate_transfer

open Set MeasureTheory MvPolynomial

/-- Full-time polynomial fit conditions are closed in the trajectory
coefficients. The tested time set may be arbitrary. -/
theorem isClosed_full_polynomial_fit {B : Type*} [TopologicalSpace B]
    (x : B → ℝ → Fin 4 → ℝ) (hx : ∀ t, Continuous (fun b => x b t))
    (Q : MvPolynomial (Fin 4) ℝ) (H a : ℝ) (I : Set ℝ) :
    IsClosed {b | ∀ t ∈ I,
      |eval (x b t) Q| ≤ H * a ∧
      |eval (x b t) (pderiv 3 Q)| ≤ H ∧
      |eval (x b t) (pderiv 3 (pderiv 3 Q))| ≤ H / a} := by
  simp only [ofPred_forall, ofPred_and]
  apply isClosed_iInter
  intro t
  apply isClosed_iInter
  intro _
  exact (isClosed_le ((MvPolynomial.continuous_eval Q).comp (hx t)).abs continuous_const).inter
    ((isClosed_le ((MvPolynomial.continuous_eval (pderiv 3 Q)).comp (hx t)).abs continuous_const).inter
      (isClosed_le ((MvPolynomial.continuous_eval (pderiv 3 (pderiv 3 Q))).comp (hx t)).abs
        continuous_const))

/-- Pull back the closed full-time fit set through the original measurable
coefficient map. No countable-time replacement is required. -/
theorem measurableSet_full_polynomial_fit {α B : Type*} [MeasurableSpace α]
    [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
    (b : α → B) (hb : Measurable b)
    (x : B → ℝ → Fin 4 → ℝ) (hx : ∀ t, Continuous (fun c => x c t))
    (Q : MvPolynomial (Fin 4) ℝ) (H a : ℝ) (I : Set ℝ) :
    MeasurableSet {l | ∀ t ∈ I,
      |eval (x (b l) t) Q| ≤ H * a ∧
      |eval (x (b l) t) (pderiv 3 Q)| ≤ H ∧
      |eval (x (b l) t) (pderiv 3 (pderiv 3 Q))| ≤ H / a} :=
  hb (isClosed_full_polynomial_fit x hx Q H a I).measurableSet

/-- The whole candidate event is measurable on the original incidence
space, including its full-block fit and observed-time derivative floor. -/
theorem measurableSet_polynomial_candidate {α B : Type*} [MeasurableSpace α]
    [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
    (b : α → B) (hb : Measurable b)
    (x : B → ℝ → Fin 4 → ℝ) (hx : ∀ t, Continuous (fun c => x c t))
    (hxt : Measurable (fun p : B × ℝ => x p.1 p.2))
    (A : Set α) (hA : MeasurableSet A) (I : Set ℝ) (hI : MeasurableSet I)
    (Q : MvPolynomial (Fin 4) ℝ) (H a β : ℝ) :
    MeasurableSet {p : α × ℝ | p.1 ∈ A ∧ p.2 ∈ I ∧
      (∀ t ∈ I, |eval (x (b p.1) t) Q| ≤ H * a ∧
        |eval (x (b p.1) t) (pderiv 3 Q)| ≤ H ∧
        |eval (x (b p.1) t) (pderiv 3 (pderiv 3 Q))| ≤ H / a) ∧
      β ≤ |eval (x (b p.1) p.2) (pderiv 3 Q)|} := by
  have hfull := measurableSet_full_polynomial_fit b hb x hx Q H a I
  have hx' : Measurable (fun p : α × ℝ => x (b p.1) p.2) :=
    hxt.comp ((hb.comp measurable_fst).prodMk measurable_snd)
  have hder : Measurable (fun p : α × ℝ => eval (x (b p.1) p.2) (pderiv 3 Q)) :=
    (MvPolynomial.continuous_eval (pderiv 3 Q)).measurable.comp hx'
  have hderAbs : Measurable (fun p : α × ℝ => |eval (x (b p.1) p.2) (pderiv 3 Q)|) :=
    (continuous_id.abs : Continuous (fun z : ℝ => |z|)).measurable.comp hder
  exact (measurable_fst hA).inter ((measurable_snd hI).inter
    ((measurable_fst hfull).inter (measurableSet_le measurable_const hderAbs)))

end Submission.Obl.k4_contact_affine_residual_candidate_transfer
