import Submission.Obl.br3_ren_wang.WeightedChart.UniformImageLaw
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Incidence

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
  (IΩ incPairs mem_incPairs card_incPairs unif incLaw lineLab pointLab lab)
open scoped Classical

/-- The chart point/line codes are functions of their geometric
coordinates alone. Their information on the OLD dominated atom law is
exactly the information of the genuine new natural configuration. -/
theorem chart_information_pullback {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω) (pt ln : Ω → Plane)
    (Q : Finset Plane) (W : Plane → Finset Plane) (m : ℕ)
    [Nonempty (IΩ Q W)]
    (hcard : ∀ y ∈ Q, (W y).card = m)
    (himage : incPairs Q W ⊆ univ.image (fun ω => (pt ω, ln ω)))
    (hpush : ∀ y l : Plane, fiberMass q (fun ω => (pt ω, ln ω)) (y, l) =
      if y ∈ Q ∧ l ∈ W y then 1 / ((m : ℝ) * Q.card) else 0) :
    mutualInformation (tableMeasure q)
      (fun ω => Function.invFun (fun e : IΩ Q W => e.1.2) (ln ω))
      (fun ω => Function.invFun (fun e : IΩ Q W => e.1.1) (pt ω)) =
      mutualInformation (incLaw Q W m) (lineLab Q W) (pointLab Q W) := by
  have hpush' : ∀ e : Plane × Plane, fiberMass q (fun ω => (pt ω, ln ω)) e =
      if e ∈ incPairs Q W then 1 / ((incPairs Q W).card : ℝ) else 0 := by
    intro e
    have hh := hpush e.1 e.2
    simpa only [mem_incPairs, card_incPairs hcard, Nat.cast_mul, mul_comm] using hh
  have hh := uniform_image_mutualInformation q hq (fun ω => (pt ω, ln ω)) (incPairs Q W)
    (by
      intro e he
      simpa only [Finset.mem_image] using himage he)
    (by
      intro e
      have he := hpush' e
      by_cases h : e ∈ incPairs Q W <;> simpa only [h, ite_true, ite_false] using he)
    (fun e : Plane × Plane => Function.invFun (fun v : IΩ Q W => v.1.2) e.2)
    (fun e : Plane × Plane => Function.invFun (fun v : IΩ Q W => v.1.1) e.1)
  have hlineEq : lineLab Q W =
      (fun e : IΩ Q W => Function.invFun (fun v : IΩ Q W => v.1.2) e.1.2) := rfl
  have hpointEq : pointLab Q W =
      (fun e : IΩ Q W => Function.invFun (fun v : IΩ Q W => v.1.1) e.1.1) := rfl
  rw [hlineEq, hpointEq, incLaw]
  simpa only [Function.comp_def, card_incPairs hcard, Nat.cast_mul, unif] using hh

end Submission.Obl.br3_ren_wang.WeightedChart
