import Submission.Obl.Surgery__localizedTetrahedronTori.CylinderPeriod
import Submission.Obl.Surgery__localizedTetrahedronTori.PatchNaturality
import Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalCorrection

/-! The period comparison for a cylinder built by wrapping the physical
pair map and its twelve ordered source weights. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels.Selection
open PairMapPolar ClockPeriod PhysicalSurgerySystem LinkedSpines Set Filter Function Topology
open Submission.Lib TetrahedronIntegral TetrahedronTorus TetrahedronLocalization MeasureTheory
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open scoped ContDiff
noncomputable section

def reorient (H : PairChart → E × E) (l : Leaf) (w : PairChart) : E × E :=
  if l.1 then H w else (H w).swap

def cylinderPotential (S : PhysicalSurgerySystem.System) (H : PairChart → E × E) (c : Leaf → PairChart → ℝ)
    (z : PairChart) : PairChart [⋀^Fin 2]→L[ℝ] ℝ :=
  ∑ l : Leaf, c l z • Prism.pull (reorient H l)
    (GlobalPrimitives.potential S.disk (positive S.stationary S.moving) l.2) z

variable {S : PhysicalSurgerySystem.System} (F : Selection S) (W : Weights S) (a b : Bool)
    (g : FiberCoordinates) (H : PairChart → E × E) (c : Leaf → PairChart → ℝ)

private theorem strip_nhds {z : PairChart} (hz : z.1.2 ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ w : PairChart in 𝓝 z, w.1.2 ∈ Ioo (0:ℝ) 1 :=
  (isOpen_Ioo.preimage (continuous_snd.comp continuous_fst)).mem_nhds hz

theorem cylinderPotential_eq {z : PairChart} (hc : ∀ l, c l z = W.coefficient a b l (cylinderPair g z))
    (hH : H =ᶠ[𝓝 z] F.physicalPair a b ∘ cylinderPair g) :
    cylinderPotential S H c z = Prism.pull (cylinderPair g) (F.correctionPotential W a b) z := by
  rw [F.pull_correctionPotential W a b ((smooth_cylinderPair g).differentiable (by simp) _)]
  apply Finset.sum_congr rfl
  intro l _
  rw [hc l]
  apply congrArg (_ • ·)
  have he : reorient H l =ᶠ[𝓝 z] F.ordered a b l ∘ cylinderPair g := by
    filter_upwards [hH] with v hv
    simp only [reorient,ordered,comp_apply] at *
    rw [hv]
  simp only [Prism.pull,he.eq_of_nhds,he.fderiv_eq]

/-- These two comparisons of values on the open fundamental strip give
the complete pulled-back three-form there, including both base slots. -/
theorem cylinder_agrees (hs : ContDiff ℝ ∞ H) (hdiag : ∀ q x, (H (q,x,x)).1 = (H (q,x,x)).2)
    (hd : ∀ z : PairChart, z.2.1 ≠ z.2.2 → (H z).1 ≠ (H z).2)
    (he : ∀ z : PairChart, z.1.2 ∈ Ioo (0:ℝ) 1 → H z = F.physicalPair a b (cylinderPair g z))
    (hc : ∀ l (z : PairChart), z.1.2 ∈ Ioo (0:ℝ) 1 → c l z = W.coefficient a b l (cylinderPair g z)) :
    AgreesOnStrip g (patched H (extDeriv (cylinderPotential S H c))) (F.corrected a b (F.correctionPotential W a b)) := by
  have hg {z : PairChart} (hz : z.1.2 ∈ Ioo (0:ℝ) 1) : H =ᶠ[𝓝 z] F.physicalPair a b ∘ cylinderPair g :=
    (strip_nhds hz).mono fun w hw ↦ he w hw
  intro z hz hn
  have hp : cylinderPotential S H c =ᶠ[𝓝 z] Prism.pull (cylinderPair g) (F.correctionPotential W a b) :=
    (strip_nhds hz).mono fun w hw ↦ F.cylinderPotential_eq W a b g H c (fun l ↦ hc l w hw) (hg hw)
  have hgap : gap H =ᶠ[𝓝 z] gap (F.physicalPair a b) ∘ cylinderPair g :=
    (hg hz).mono fun _ hw ↦ congrArg (fun p : E × E ↦ p.2-p.1) hw
  rw [interior_patched hs hdiag hd _ hn,
    F.corrected_trace a b _ (smooth_cylinderPair g).contDiffAt ((g.map z.1).injective.ne hn)
      (F.smooth_correctionPotential W a b).contDiffAt]
  exact congrArg₂ (· + ·) (map_germ hgap DiskAngular.normalizedAngular) hp.extDeriv_eq

end
end Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels.Selection
