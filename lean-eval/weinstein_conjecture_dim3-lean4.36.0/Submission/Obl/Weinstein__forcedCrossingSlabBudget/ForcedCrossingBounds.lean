-- Adapted from this LOT tree, o060/x0157 at 85118ab, ForcedCrossingBounds.lean.
import Submission.Lib.CoulombTrialData
import Submission.Obl.Weinstein__forcedCrossingSlabBudget.MagneticGauge
import Submission.Obl.Weinstein__forcedCrossingSlabBudget.CylinderEnergy

/-! # Uniform spinor and kinetic bounds for forced Coulomb crossings -/

noncomputable section
namespace Submission.Obl.Weinstein__forcedCrossingSlabBudget

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.FloerContinuationData Submission.Lib.FiniteMorseApproximation
open Submission.Lib.CoulombTrialData
open MeasureTheory Filter Set
open scoped Manifold ContDiff Topology Interval

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M))

private theorem ramp_deriv_zero {p q : ℝ} {ρ : ℝ → ℝ} (hρ : UnitRamp p q ρ)
    {t : ℝ} (ht : t < 0 ∨ 1 < t) : deriv ρ t = 0 := by
  rcases ht with ht|ht
  · have e : ρ =ᶠ[𝓝 t] fun _ => p := (eventually_le_nhds ht).mono fun s hs => hρ.2.1 s hs
    simpa only [deriv_const] using e.deriv_eq
  · have e : ρ =ᶠ[𝓝 t] fun _ => q := (eventually_ge_nhds ht).mono fun s hs => hρ.2.2.1 s hs
    simpa only [deriv_const] using e.deriv_eq

/-- A forced crossing whose action drop has a fixed upper bound gives a
physical gain at the same error. The kinetic bound is uniform in the absolute
action levels, the length of the measured slab and the magnetic error. -/
theorem forced_crossing_gain (p q D : ℝ) :
    ∃ K ≥ (0:ℝ), ∀ (ρ : ℝ → ℝ), UnitRamp p q ρ → ∀ l v δ : ℝ,
      0 ≤ δ → δ ≤ 1 → l-v ≤ D → ForcedCrossing g h ρ δ l v →
      ∃ b ∈ approximateGains g h ρ K δ, v ≤ l+b := by
  let L := max |p| |q|
  have hp : |p| ≤ L := le_max_left ..
  have hq : |q| ≤ L := le_max_right ..
  have hL := (abs_nonneg p).trans hp
  obtain ⟨S₀,cap⟩ := MagneticGauge.temporal_bound g h (3*(L+1))
  let S := max 0 S₀
  have hS : 0 ≤ S := le_max_left ..
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  obtain ⟨K,hK,est⟩ := Cylinder.bounded_gain_of_rates g h (H₀ := max 0 D) hL hS hp hq
  refine ⟨K,hS.trans hK,?_⟩
  intro ρ hρ l v δ hδ hδ₁ hdrop cross
  obtain ⟨B,Φ,A,hB,hΦ,mag,dir,low,high,rate⟩ := cross
  let W : Cylinder I M := ⟨B,Φ,hB,hΦ⟩
  have hmag (t x j) : |W.connectionDefect g h ρ t x j| ≤ δ := mag t x j
  have hdir (t x) : W.spinorDefect g t x = 0 := dir t x
  let F (t : ℝ) (x : M) (j : Fin 3) := ρ t*g.frame.components a x j-W.connectionDefect g h ρ t x j
  have forc (t : ℝ) (x : M) : ∑ j, |F t x j| ≤ 3*(L+1) := by
    have hrl : |ρ t| ≤ L := abs_le.mpr ⟨(le_min (abs_le.mp hp).1 (abs_le.mp hq).1).trans
      (hρ.2.2.2 t).1.1,(hρ.2.2.2 t).1.2.trans (max_le (abs_le.mp hp).2 (abs_le.mp hq).2)⟩
    have each (j : Fin 3) : |F t x j| ≤ L+1 := by
      have hj := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => sq_nonneg (g.frame.components a x i))
        (Finset.mem_univ j)
      rw [g.unit x] at hj
      have hcomp := (sq_le_one_iff_abs_le_one _).mp hj
      apply (abs_sub _ _).trans
      rw [abs_mul]
      exact add_le_add ((mul_le_mul hrl hcomp (abs_nonneg _) hL).trans_eq (mul_one L)) ((hmag ..).trans hδ₁)
    calc
      _ ≤ ∑ _ : Fin 3, (L+1) := Finset.sum_le_sum fun j _ => each j
      _ = _ := by
        simp
        ring
  have hspin := cap F B Φ forc hB hΦ (fun t x j => by
    change W.β t x j = -W.curlB g t x j + moment j (Φ (t,x))/2-F t x j+g.frame.curl (g.frame.components h) x j
    dsimp only [F,Cylinder.connectionDefect]
    ring) (fun t x => eq_neg_of_add_eq_zero_left (dir t x))
  have hA : Differentiable ℝ A := fun t => (rate t).choose_spec.1.differentiableAt
  have loss (t : ℝ) : deriv A t ≤ W.work g ρ t-W.kinetic g t := by
    obtain ⟨d,hd,hl⟩ := rate t
    rw [hd.deriv]
    exact hl.trans_eq (W.action_rate_eq g ρ t)
  have ends (t : ℝ) (ht : t < 0 ∨ 1 < t) : deriv A t+W.kinetic g t ≤ 0 := by
    have h := loss t
    rw [Cylinder.work,ramp_deriv_zero hρ ht,zero_div,zero_mul] at h
    linarith
  obtain ⟨left,right,hl,hr,hleft,hright⟩ := limits_of_end_bounds hA
    (fun t ht => by linarith only [ends t ht,W.kinetic_nonneg g t]) low high
  have hshift (t : ℝ) : deriv (fun s => A s-l) t = deriv A t := ((hA t).hasDerivAt.sub_const l).deriv
  obtain ⟨b,hb,cmp⟩ := est W ρ (fun s => A s-l) (left-l) (right-l) 0 δ hρ
    (fun z => (hspin z.1 z.2).trans (le_max_right ..))
    (fun t x j => by rw [min_eq_right hδ₁]; exact hmag t x j)
    (fun t x => by rw [hdir,norm_zero]; exact hδ)
    ((sub_nonpos.mpr hleft).trans (le_max_left ..)) (by linarith only [hright,hdrop,le_max_right 0 D])
    zero_le_one (hA.sub_const l) (hl.sub_const l) (hr.sub_const l)
    (fun t ht => by rw [hshift]; exact ends t ht)
    (fun t _ => by rw [hshift]; linarith only [loss t])
  exact ⟨b,hb,by linarith only [hleft,hright,cmp]⟩

end Submission.Obl.Weinstein__forcedCrossingSlabBudget
