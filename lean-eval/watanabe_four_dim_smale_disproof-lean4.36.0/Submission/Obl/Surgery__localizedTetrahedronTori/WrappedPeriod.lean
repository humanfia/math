import Submission.Obl.Surgery__localizedTetrahedronTori.CylinderCorrection
import Submission.Obl.Surgery__localizedTetrahedronTori.InstalledSquare
import Submission.Obl.Surgery__localizedTetrahedronTori.PolarLocality

/-! The full and labelled integrals of the periodic two-point data used
for the physical cylinder, written directly with the actual vertical
return isotopy and the same ordered weights as on the square. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels.Selection
open PairMapPolar ClockPeriod PhysicalSurgerySystem LinkedSpines Function Set Filter Topology
open Submission.Lib TetrahedronIntegral TetrahedronLocalization TetrahedronTorus MeasureTheory
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open scoped ContDiff Manifold
noncomputable section

variable {S : PhysicalSurgerySystem.System} (F : Selection S) (W : Weights S) (a b : Bool)

def inverseGauge (S : PhysicalSurgerySystem.System) (a b : Bool) : FiberCoordinates :=
  (FiberCoordinates.ofIsotopy (returnIsotopy S a b 3 (by decide))).symm

def wrappedInputs (S : PhysicalSurgerySystem.System) (a b : Bool) (z : PairChart) : PairChart :=
  let k := endClock (Int.fract z.1.2)
  let h := ((returnIsotopy S a b 3 (by decide)).path k).symm
  ((z.1.1,k),h z.2.1,h z.2.2)

theorem wrappedInputs_open {z : PairChart} (hz : z.1.2 ∈ Ioo (0:ℝ) 1) :
    wrappedInputs S a b z = cylinderPair (inverseGauge S a b) z := by
  rw [inverseGauge,cylinderPair_isotopy _ _ hz]
  have he : Int.fract z.1.2 = z.1.2 := by
    simp [Int.fract,Int.floor_eq_zero_iff.mpr ⟨hz.1.le,hz.2⟩]
  simp only [wrappedInputs,he]

def wrappedMap : PairChart → E × E := F.physicalPair a b ∘ wrappedInputs S a b

def wrappedWeight (l : Leaf) : PairChart → ℝ := W.coefficient a b l ∘ wrappedInputs S a b

def wrappedForm := patched (F.wrappedMap a b) (extDeriv (cylinderPotential S (F.wrappedMap a b) (wrappedWeight W a b)))

theorem wrapped_agrees : AgreesOnStrip (inverseGauge S a b) (F.wrappedForm W a b) (F.installed W a b) := by
  let g := inverseGauge S a b
  let H := F.physicalPair a b ∘ cylinderPair g
  let K := F.wrappedMap a b
  let c := wrappedWeight W a b
  let D := extDeriv (cylinderPotential S K c)
  let U : Set Base := Prod.snd ⁻¹' Ioo (0:ℝ) 1
  have ho : IsOpen U := isOpen_Ioo.preimage continuous_snd
  have eqH (z : PairChart) (hz : z.1 ∈ U) : K z = H z :=
    congrArg (F.physicalPair a b) (wrappedInputs_open a b hz)
  have eqc (l : Leaf) (z : PairChart) (hz : z.1 ∈ U) : c l z = W.coefficient a b l (cylinderPair g z) :=
    congrArg (W.coefficient a b l) (wrappedInputs_open a b hz)
  have germ {z : PairChart} (hz : z.1 ∈ U) : K =ᶠ[𝓝 z] H := by
    filter_upwards [(ho.preimage continuous_fst).mem_nhds hz] with w hw using eqH w hw
  have hs : ContDiff ℝ ∞ H := (F.smooth_physicalPair a b).comp (smooth_cylinderPair g)
  have hdiag (q : Base) (x : E) : (H (q,x,x)).1 = (H (q,x,x)).2 := rfl
  have hd (w : PairChart) (hw : w.2.1 ≠ w.2.2) : (H w).1 ≠ (H w).2 :=
    F.physical_distinct a b (cylinderPair g w).1 ((g.map w.1).injective.ne hw)
  intro z hz hn
  have hp : cylinderPotential S K c =ᶠ[𝓝 z] Prism.pull (cylinderPair g) (F.correctionPotential W a b) := by
    filter_upwards [(ho.preimage continuous_fst).mem_nhds (show z.1 ∈ U from hz)] with w hw
    exact F.cylinderPotential_eq W a b g K c (fun l ↦ eqc l w hw) (germ hw)
  change interior (patched K D) z = pull (cylinderPair g) (interior (F.corrected a b (F.correctionPotential W a b))) z
  rw [interior_patched_base ho eqH _ (show z.1 ∈ U from hz),interior_patched hs hdiag hd _ hn,
    F.corrected_trace a b _ (smooth_cylinderPair g).contDiffAt ((g.map z.1).injective.ne hn)
      (F.smooth_correctionPotential W a b).contDiffAt]
  exact congrArg₂ (· + ·) rfl hp.extDeriv_eq

theorem wrapped_period : (∫ z in configurations, density (F.wrappedForm W a b) z) =
    ∫ z in configurations, density (F.installed W a b) z :=
  period_strip (F.wrapped_agrees W a b)

def wrappedRegions (S : PhysicalSurgerySystem.System) (a b : Bool) (U : Regions) : Regions :=
  fiberRegions (inverseGauge S a b) (clockRegions U)

theorem wrapped_labelled (U : Regions) (π : Equiv.Perm (Fin 4)) :
    (∫ z in chamber (wrappedRegions S a b U).piece π, density (F.wrappedForm W a b) z) =
      ∫ z in chamber U.piece π, density (F.installed W a b) z :=
  labelled_strip (F.wrapped_agrees W a b) U π

end
end Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels.Selection
