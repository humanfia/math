import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PreclassCatalog
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.UnifiedPacketGraph

/-! The preclass cut catalog and actual cell supplier use the SAME graphs
and the SAME gradient coordinate/amplitude on every retained safe core. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set Metric
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing

set_option autoImplicit false
noncomputable section

theorem packetCoreGraph_eq_originalGraphTest {W : ℕ} (p : OriginalPath W)
    (N : ℝ) (B : Fin W → ℝ) (b : Fin p.C) :
    packetCoreGraph p b N (B (p.world b)) = originalGraphTest p N B b := rfl

theorem packetCoreSign_eq_originalGraphSign {W : ℕ} (p : OriginalPath W)
    (N : ℝ) (B : Fin W → ℝ) (b : Fin p.C) (s : Bool) (z : Incidence)
    (hs : nativeRootSign (p.test b) (B (p.world b)) (point z.1 z.2) = boolSign s) :
    packetCoreSign p b N (B (p.world b)) z = originalGraphSign p N B b s := by
  classical
  change (if originalLowCurvature p N B b then nativeRootSign (p.test b) (B (p.world b))
    (point z.1 z.2) else 1) = (if originalLowCurvature p N B b then boolSign s else 1)
  rw [hs]

theorem preclassCoreTest_eq_packetCoreGraph {W : ℕ} (p : OriginalPath W)
    (N : ℝ) (B : Fin W → ℝ) (b : Fin p.C) (r t : ℝ) (i : RefinedMark r t)
    (hsafe : DiscPosOn (packetCoreGraph p b N (B (p.world b)))
      (refinedCoreCenter r t i) (2 * (r * t))) :
    preclassCoreTest p N B b r t i = packetCoreGraph p b N (B (p.world b)) := by
  change safeCoreTest (originalGraphTest p N B b) (refinedCoreCenter r t i) (r * t) = _
  rw [← packetCoreGraph_eq_originalGraphTest]
  exact safeCoreTest_eq _ _ _ hsafe

def SignalGradientData.transport {f g : Base → ℝ} (G : SignalGradientData f)
    (h : f = g) : SignalGradientData g where
  coordinate := G.coordinate
  anchor := G.anchor
  amplitude := G.amplitude
  anchor_mem := G.anchor_mem
  amplitude_nonneg := G.amplitude_nonneg
  anchor_value := by rw [← h]; exact G.anchor_value
  partial_bound := by rw [← h]; exact G.partial_bound
  derivative_bound := by rw [← h]; exact G.derivative_bound

theorem SignalGradientData.transport_amplitude {f g : Base → ℝ} (G : SignalGradientData f)
    (h : f = g) : (G.transport h).amplitude = G.amplitude := by
  cases h
  rfl

theorem SignalGradientData.transport_coordinate {f g : Base → ℝ} (G : SignalGradientData f)
    (h : f = g) : (G.transport h).coordinate = G.coordinate := by
  cases h
  rfl

/-- The cut's preselected maximal gradient, returned on the actual safe
graph. Its scalar amplitude and coordinate are preserved exactly. -/
def actualPreclassGradient {W : ℕ} (p : OriginalPath W) (a : AtlasData p)
    (N : ℝ) (B : Fin W → ℝ) (b : Fin p.C) (v : Fin a.n)
    (hQ : (p.test b).totalDegree ≤ 2) (hP : (a.rulingResidual v).totalDegree ≤ 2)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (i : RefinedMark r t)
    (hsafe : DiscPosOn (packetCoreGraph p b N (B (p.world b)))
      (refinedCoreCenter r t i) (2 * (r * t))) :
    SignalGradientData (coreSheetSignal (packetCoreGraph p b N (B (p.world b)))
      (unitNativeTest p b 1 (a.rulingResidual v)) (refinedCoreCenter r t i) (r * t)
      (preclassCoreSign p N B b r t i)) :=
  (preclassGradient p a N B b v hQ hP hr ht i).transport
    (congrArg (fun Q => coreSheetSignal Q (unitNativeTest p b 1 (a.rulingResidual v))
      (refinedCoreCenter r t i) (r * t) (preclassCoreSign p N B b r t i))
      (preclassCoreTest_eq_packetCoreGraph p N B b r t i hsafe))

theorem actualPreclassGradient_amplitude {W : ℕ} (p : OriginalPath W) (a : AtlasData p)
    (N : ℝ) (B : Fin W → ℝ) (b : Fin p.C) (v : Fin a.n)
    (hQ : (p.test b).totalDegree ≤ 2) (hP : (a.rulingResidual v).totalDegree ≤ 2)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (i : RefinedMark r t)
    (hsafe : DiscPosOn (packetCoreGraph p b N (B (p.world b)))
      (refinedCoreCenter r t i) (2 * (r * t))) :
    (actualPreclassGradient p a N B b v hQ hP hr ht i hsafe).amplitude =
      (preclassGradient p a N B b v hQ hP hr ht i).amplitude :=
  SignalGradientData.transport_amplitude _ _

theorem actualPreclassGradient_coordinate {W : ℕ} (p : OriginalPath W) (a : AtlasData p)
    (N : ℝ) (B : Fin W → ℝ) (b : Fin p.C) (v : Fin a.n)
    (hQ : (p.test b).totalDegree ≤ 2) (hP : (a.rulingResidual v).totalDegree ≤ 2)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (i : RefinedMark r t)
    (hsafe : DiscPosOn (packetCoreGraph p b N (B (p.world b)))
      (refinedCoreCenter r t i) (2 * (r * t))) :
    (actualPreclassGradient p a N B b v hQ hP hr ht i hsafe).coordinate =
      (preclassGradient p a N B b v hQ hP hr ht i).coordinate :=
  SignalGradientData.transport_coordinate _ _

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
