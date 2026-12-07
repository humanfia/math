import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeCoreJets
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.CriticalSourceCut
import Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.SheetClassWindow
import Submission.Obl.k4_physical_parent_potential_candidates.GraphPointwiseConic

/-!
# One actual maximal gradient scale, chosen before every intercept class

Compactness selects a first partial, its anchor and its maximal amplitude on the native
core. The same amplitude bounds the whole signal gradient and drives the ORIGINAL-reference
critical-region deletion. Every intercept class uses this one choice.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set Metric
open Submission.Obl.k4_physical_parent_potential_candidates
open Submission.Obl.k4_physical_parent_potential_candidates.FubiniJets
open Submission.Obl.k4_physical_parent_potential_candidates.FubiniHessian
open Submission.Obl.k4_physical_parent_potential_candidates.Analytic
open Submission.Obl.k4_approximate_conic_taylor_decomposition
open scoped ContDiff

noncomputable section

def signalPartial (f : Base → ℝ) (i : Fin 3) (x : Base) : ℝ :=
  jet f 1 (fun _ => i) x

/-- The true first derivative norm is controlled by its three coordinate values. -/
theorem signal_gradient_norm_le (f : Base → ℝ) (x : Base) {G : ℝ} (hG : 0 ≤ G)
    (hpartial : ∀ i : Fin 3, |signalPartial f i x| ≤ G) :
    ‖fderiv ℝ f x‖ ≤ 3 * G := by
  have hb (α : Fin 1 → Fin 3) :
      |iteratedFDeriv ℝ 1 f x (fun k => e3 (α k))| ≤ G := by
    have hh := hpartial (α 0)
    change |iteratedFDeriv ℝ 1 f x (fun _ => basis (α 0))| ≤ G at hh
    convert hh using 1
    congr 2
    funext k
    fin_cases k
    exact (basis_eq_e3 _).symm
  have hh := norm_le_of_basis (iteratedFDeriv ℝ 1 f x) hG hb
  simpa only [norm_iteratedFDeriv_one, pow_one] using hh

structure SignalGradientData (f : Base → ℝ) where
  coordinate : Fin 3
  anchor : Base
  amplitude : ℝ
  anchor_mem : anchor ∈ closedBall (0 : Base) 1
  amplitude_nonneg : 0 ≤ amplitude
  anchor_value : |signalPartial f coordinate anchor| = amplitude
  partial_bound : ∀ i : Fin 3, ∀ x ∈ closedBall (0 : Base) 1, |signalPartial f i x| ≤ amplitude
  derivative_bound : ∀ x ∈ closedBall (0 : Base) 1, ‖fderiv ℝ f x‖ ≤ 3 * amplitude

/-- The maximal coordinate and its anchor are MANUFACTURED from the actual smooth signal.
They depend only on the pair/core signal, before an intercept class is chosen. -/
theorem exists_signal_gradient_data (f : Base → ℝ)
    (hf : ContDiffOn ℝ ∞ f (ball (0 : Base) 4)) : Nonempty (SignalGradientData f) := by
  classical
  have hcont (i : Fin 3) : ContinuousOn (signalPartial f i) (closedBall (0 : Base) 1) :=
    (contDiffOn_jet isOpen_ball hf (M := 0) (by simp) (fun _ : Fin 1 => i)).continuousOn.mono
      (closedBall_subset_ball (by norm_num : (1 : ℝ) < 4))
  have hmax (i : Fin 3) : ∃ x ∈ closedBall (0 : Base) 1,
      ∀ y ∈ closedBall (0 : Base) 1, |signalPartial f i y| ≤ |signalPartial f i x| := by
    obtain ⟨x, hx, hm⟩ := (isCompact_closedBall (0 : Base) 1).exists_isMaxOn
      ⟨0, by simp⟩ (hcont i).abs
    exact ⟨x, hx, fun y hy => hm hy⟩
  choose point hpoint hpointmax using hmax
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun j => |signalPartial f j (point j)|) (by simp)
  have hbound (j : Fin 3) (x : Base) (hx : x ∈ closedBall (0 : Base) 1) :
      |signalPartial f j x| ≤ |signalPartial f i (point i)| :=
    (hpointmax j x hx).trans (hi j (Finset.mem_univ _))
  exact ⟨{
    coordinate := i
    anchor := point i
    amplitude := |signalPartial f i (point i)|
    anchor_mem := hpoint i
    amplitude_nonneg := abs_nonneg _
    anchor_value := rfl
    partial_bound := hbound
    derivative_bound := fun x hx => signal_gradient_norm_le f x (abs_nonneg _) (fun j => hbound j x hx)
  }⟩

/-- The actual safe native signal supplies its maximal-gradient data internally. -/
theorem exists_native_signal_gradient {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.test b).totalDegree ≤ 2) (B : ℝ) (c : Base) {r σ : ℝ}
    (hr : 0 < r) (hσ : σ ^ 2 = 1)
    (hpos : Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing.DiscPosOn
      (unitNativeTest p b B (p.test b)) c (2 * r))
    (S : Poly) (hS : S.totalDegree ≤ 2) (lam : ℝ) (hlam : lam ≠ 0) :
    Nonempty (SignalGradientData (fun x => quarterNativeSignal p b B σ S c r x / lam)) := by
  have hext := (quarterNativeSignal_first_extensions p b hQ B c hr hσ hpos S hS lam hlam).1
  have hex : HasRealExtension 578 (fun x => quarterNativeSignal p b B σ S c r x / lam) := hext
  exact exists_signal_gradient_data _ hex.contDiffOn

/-- The selected true gradient amplitude controls oscillation on the entire core. -/
theorem SignalGradientData.oscillation {f : Base → ℝ} (g : SignalGradientData f)
    (hf : ∀ x ∈ closedBall (0 : Base) 1, DifferentiableAt ℝ f x)
    {x y : Base} (hx : x ∈ closedBall (0 : Base) 1) (hy : y ∈ closedBall (0 : Base) 1) :
    |f y - f x| ≤ 6 * g.amplitude := by
  have hh := Convex.norm_image_sub_le_of_norm_fderiv_le hf g.derivative_bound
    (convex_closedBall (0 : Base) 1) hx hy
  have hx' : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
  have hy' : ‖y‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hy
  have hdist : ‖y - x‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  have hh' : |f y - f x| ≤ 3 * g.amplitude * ‖y - x‖ := by
    simpa only [Real.norm_eq_abs] using hh
  exact hh'.trans ((mul_le_mul_of_nonneg_left hdist (mul_nonneg (by norm_num) g.amplitude_nonneg)).trans_eq (by ring))

/-- A positive maximal gradient excludes its critical region at cost `cap/A` against the
SAME reference. No normalized intercept-class mass or future prior enters this estimate. -/
theorem SignalGradientData.original_critical_mass_le {X : Type*} [MeasurableSpace X]
    {D J : ℕ} (hjet : JetBound D J) {f : Base → ℝ} (g : SignalGradientData f)
    (hG : 0 < g.amplitude)
    (hext : AlgebraicExtension D (signalPartial f g.coordinate))
    (μ : Measure X) (base : X → Base) (hbase : Measurable base) (cap ref : ENNReal)
    (hcap : μ.map base ≤ (cap * ref) • volume) {A : ℝ} (hA : 2 ≤ A) :
    μ {z | base z ∈ closedBall (0 : Base) 1 ∧
      |signalPartial f g.coordinate (base z)| ≤ g.amplitude / (2 * A ^ J)} ≤
      cap * ref * ENNReal.ofReal A⁻¹ := by
  have hpow : 0 < A ^ J := pow_pos (by linarith) _
  have hanchor : A ^ J * (g.amplitude / (2 * A ^ J)) <
      |signalPartial f g.coordinate g.anchor| := by
    rw [g.anchor_value]
    have heq : A ^ J * (g.amplitude / (2 * A ^ J)) = g.amplitude / 2 := by field_simp
    rw [heq]
    linarith
  exact original_reference_sublevel_mass_le hjet hext μ base hbase cap ref hcap hA
    (by positivity) (closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2) g.anchor_mem) hanchor

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
