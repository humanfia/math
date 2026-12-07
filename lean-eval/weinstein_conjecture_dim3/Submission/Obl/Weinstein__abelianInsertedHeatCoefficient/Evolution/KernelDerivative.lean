-- Adapted from this LOT tree, o008/x0024 at ccf3df7, Submission/Obl/Weinstein__fixedDegreeCriticalFamily/KernelDerivative.lean.
import Mathlib

namespace Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.KernelDerivative

open MeasureTheory Set Filter
open scoped Topology Interval

noncomputable section

/-- On a compact spatial domain, jointly continuous time derivatives of all
point evaluations give the derivative of the kernel in uniform norm. -/
theorem hasDerivAt {X V : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (K dK : ℝ → C(X,V))
    (hc : ContinuousOn (Function.uncurry fun s x => dK s x) (Ioi (0:ℝ) ×ˢ univ))
    (hd : ∀ s > 0, ∀ x, HasDerivAt (fun q => K q x) (dK s x) s) {t : ℝ} (ht : 0 < t) :
    HasDerivAt K (dK t) t := by
  have hcont := ContinuousMap.continuousOn_of_continuousOn_uncurry dK hc
  let a := t/2
  have ha : 0 < a := half_pos ht
  have hat : a < t := half_lt_self ht
  have hI (s : ℝ) (hs : a ≤ s) : IntervalIntegrable dK volume a s :=
    (hcont.mono (show uIcc a s ⊆ Ioi 0 by rw [uIcc_of_le hs]; exact fun p hp => ha.trans_le hp.1)).intervalIntegrable
  have hT := intervalIntegral.integral_hasDerivAt_right (hI t hat.le)
    (hcont.stronglyMeasurableAtFilter isOpen_Ioi t ht) ((hcont t ht).continuousAt (Ioi_mem_nhds ht))
  apply (hT.const_add (K a)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hat] with s hs
  apply ContinuousMap.ext
  intro x
  have hEv := (ContinuousMap.evalCLM ℝ x : C(X,V) →L[ℝ] V).intervalIntegral_comp_comm (hI s hs.le)
  have hcon : ContinuousOn (fun q => dK q x) (uIcc a s) := by
    apply ((ContinuousMap.evalCLM ℝ x : C(X,V) →L[ℝ] V).continuous).comp_continuousOn
    exact hcont.mono (by rw [uIcc_of_le hs.le]; exact fun p hp => ha.trans_le hp.1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun q => K q x)
    (f' := fun q => dK q x) (a := a) (b := s)
    (fun p hp => hd p (ha.trans_le ((uIcc_of_le hs.le) ▸ hp).1) x) hcon.intervalIntegrable
  change K s x = K a x + (∫ q in a..s, dK q) x
  have hval : (∫ q in a..s, dK q) x = ∫ q in a..s, dK q x := hEv.symm
  rw [hval,hftc,add_sub_cancel]

end
end Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.KernelDerivative
