-- Adapted from this LOT tree, o070/x0171 at deb4397, LowMarkObservation.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.MarkedApplication

/-! Marked low orbits give the literal finite-block critical observations. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FiniteMorseApproximation Submission.Lib.IsolatedRampIndex.FiniteIsolation
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open Submission.Lib.CoulombTrialData Submission.Lib.MonopoleCurve
open InvariantMorse MorseIndex CappedProfile HarmonicWall StabilizedIndex Set
open scoped Manifold ContDiff Gradient
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

set_option maxHeartbeats 1400000

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))
  {Q : Type*} [Fintype Q] (r : Q → ℝ) (hr : ∀ q, 1 ≤ r q) (L η : ℝ) (n : ℕ)

local notation "C" => spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock)
local notation "e" => coordinates g n
local notation "w" => wallCoordinates g n
local notation "Ht" => trialHeight g n

local notation "T" => fun n : ℕ => ℝ × Coeff (realModes g n) (complexModes g n)

variable {A R κ : ℝ} (p : Transition A R κ)
  (b : ℝ × Coeff (realModes g n) (complexModes g n)) (B outer : ℝ) {B₀ : ℝ} (hB₀ : 0 ≤ B₀)

local notation "P" => markedFamily g h r hr L η n p b hB₀ (graphBlock g n B outer)
local notation "μ" => markWeight L η
local notation "e₀" => coordinates g n
local notation "s₀" => split (realModes g n) (complexModes g n)

set_option maxHeartbeats 3000000 in
theorem low_mark_observation (hn : 2 ≤ n) (j : Option Q) (t : unitInterval) (good : t ∈ (P).good)
    {S U J V δ τ ε μ₀ : ℝ} (hA : 0 < A) (hμ₀ : 0 < μ₀) (weight : μ₀ ≤ μ t)
    (hR : V + (J+|referenceOffset g 0 1|) < μ₀*R) (hupper : V + (J+|referenceOffset g 0 1|) < 4*A/3)
    (force : |μ t| + 4*κ ≤ Real.sqrt δ/4) (hess : 2*|μ t| + ε ≤ δ)
    (small : ∀ d : C n, ‖windowGraph g n d‖ ≤ B →
      |physicalMorse g n b d| ≤ τ ∧ ‖∇ (physicalMorse g n b) d‖ ≤ τ ∧
      ‖fderiv ℝ (∇ (physicalMorse g n b)) d‖ ≤ ε)
    (accuracy : MarkEstimate g (endpointForm h j) (endpointCoupling r j) n B S U J τ δ)
    (x : (P).Space) (low : (P).LowCritical L V (t,endpointTime r hr j) x) :
    let i := (t,endpointTime r hr j)
    let h' := endpointForm h j
    let r' := endpointCoupling r j
    regularOrbit ((P).action L i) x ∧ (x.2 = 0 → x = markedOrigin g hn r') ∧
      ∃ u : Configuration I M, (x.2 = 0 ↔ u.spinor = 0) ∧
        StationaryTrial g h' r' S U δ n u (relativeDegree P L i x) ∧
        |(P).base i.2 x + (referenceOffset g h' r' - endpointOffset g h r j) - criticalValue g h' r' u| ≤ δ := by
  classical
  intro i h' r'
  obtain ⟨z,rfl⟩ := (w).surjective x
  let d := z.snd
  let y := e₀ d
  let k := endpointOffset g h r j
  let f := correctedMark g h' n r' (μ t) b
  let F := stabilized p (fun v => markBase g h' n r' b k v + μ t * markHeight g n v) (markHeight g n)
  have act : (P).action L i = F := markedFamily_action g h r hr L η n p b hB₀ _ t j
  have split_eq : s₀ (w z) = (z.fst,y) := split_coordinates e₀ z
  have spin_eq : (w z).2 = y.2 := congrArg (fun v => v.2.2) split_eq
  have inside : z ∈ graphBlock g n B outer := (w).injective.mem_set_image.mp low.1
  have hd : ‖windowGraph g n d‖ ≤ B := inside.1
  have crit : critical F (w z) := act ▸ low.2.1
  have lowF : F (w z) ≤ V := act ▸ low.2.2
  have rpos : 1 ≤ r' := by cases j with
                            | none => exact le_rfl
                            | some j => exact hr j
  let q := (μ t + (z.fst+2)*deriv p.k (trialHeight g n d)) • harmonicGradient g n d
  let m := physicalMorse g n b
  have eqn : physicalGradient g h' n (r',d)+q+∇ m d = 0 :=
    marked_wall_equation g h' p n r' (μ t) b k z crit
  obtain ⟨pure,bound⟩ := marked_wall_force g p n (μ t) z inside.2.2
  obtain ⟨mv,mg,mH⟩ := small d hd
  obtain ⟨floor,error,trial⟩ := accuracy d q (∇ m d) (m d) hd pure (bound.trans force) mg mv eqn
  let a₀ := physicalAction g h' n (r',d)+referenceOffset g h' r'+m d
  change |a₀| ≤ J at floor
  change |a₀ - criticalValue g h' r' (fieldConfig g h' r' d.val)| ≤ δ at error
  have normal : markBase g h' n r' b k y = a₀+(k-referenceOffset g h' r') :=
    unmarked_form_value g h r n j b d
  have diff : |k-referenceOffset g h' r'| ≤ |referenceOffset g 0 1| := endpoint_offset_distance g h r j
  have below : -(J+|referenceOffset g 0 1|) ≤ markBase g h' n r' b k y := by
    rw [normal]
    linarith only [(abs_le.mp floor).1,(abs_le.mp diff).1]
  have hs : (-2:ℝ) ≤ (s₀ (w z)).1 := by rw [split_eq]; exact inside.2.2.1
  have hm : -(J+|referenceOffset g 0 1|) ≤ markBase g h' n r' b k (s₀ (w z)).2 := by rw [split_eq]; exact below
  obtain ⟨_,scalar,val,cf,idx,reg⟩ := classify_mark g h' p hA hμ₀ weight n r' b k (w z) hs hm hR hupper crit lowF
  change F (w z) = f (s₀ (w z)).2 + k at val
  change critical f (s₀ (w z)).2 at cf
  change index F (w z) = index f (s₀ (w z)).2 at idx
  change regularOrbit f (s₀ (w z)).2 → regularOrbit F (w z) at reg
  rw [split_eq] at cf idx reg val
  have red : regularOrbit f y := good j y cf
  have rF : regularOrbit ((P).action L i) (w z) := act ▸ reg red
  have uniq (fixed : (w z).2 = 0) : w z = markedOrigin g hn r' := by
    apply markedOrigin_unique g h' hn r' (μ t) (hμ₀.trans_le weight) b _ scalar fixed
    rw [split_eq]
    exact cf
  refine ⟨rF,uniq,fieldConfig g h' r' d.val,spin_eq ▸ fieldConfig_fixed g h' (by linarith : 0 < r') n d,?_,?_⟩
  · apply trial
    have idg : relativeDegree P L i (w z) =
        (referenceIndex g n : ℤ) - (if y.2 = 0 then 0 else 1) - index f y := by
      have count : index ((P).action L i) (w z) = index f y :=
        (congrArg (fun v : (P).Space → ℝ => index v (w z)) act).trans idx
      unfold relativeDegree
      change ((referenceIndex g n : ℤ) - (if (w z).2 = 0 then 0 else 1)) - ↑(index ((P).action L i) (w z)) = _
      by_cases hs : y.2 = 0
      · have hz : (w z).2 = 0 := spin_eq.trans hs
        simp only [hs,hz,ite_true,count]
      · have hz : (w z).2 ≠ 0 := fun h => hs (spin_eq.symm.trans h)
        simp only [hs,hz,ite_false,count]
    rw [idg]
    exact unmarked_corrected_band g h' (by linarith : 0 < r') n (μ t) δ b d red
      ((add_le_add le_rfl mH).trans hess)
  · have penalty : (P).penalty L t (w z) = μ t * markHeight g n y := by
      change Real.exp (L*((t:ℝ)-1))*(η*Ht ((w).symm (w z)).snd) =
        (η*Real.exp (L*((t:ℝ)-1)))*Ht ((e₀).symm (e₀ d))
      rw [(w).symm_apply_apply,(e₀).symm_apply_apply]
      ring
    have total := congrFun act (w z)
    change (P).base i.2 (w z) + (P).penalty L t (w z) = F (w z) at total
    have point := congrFun (markBase_value g h' n r' (μ t) b k) y
    change markBase g h' n r' b k y + μ t * markHeight g n y = f y + k at point
    change F (w z) = f y+k at val
    have normalized : (P).base i.2 (w z) + (referenceOffset g h' r' - k) = a₀ := by
      rw [penalty,val,← point] at total
      linarith only [total,normal]
    rw [normalized]
    exact error

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
