import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.MarkedBlockSequence

/-! Selection of a wall, a raw graph ball, and a simultaneous marked perturbation
in the order of the physical accuracy requests. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.CoulombGalerkin (Marked)
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity (couplingTest)
open InvariantMorse HarmonicWall Filter
open scoped Manifold ContDiff
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))
  {F : Finset ℚ} (hr : ∀ q : ↥F, 1 ≤ (q.val : ℝ))

local notation "rs" => (fun q : ↥F => ((Subtype.val q : ℚ) : ℝ))
local notation "H₀" => (‖couplingTest g‖ ^ 2 / 4)

set_option maxHeartbeats 2000000 in
theorem select_marked_windows :
    ∃ S Href : ℝ, 0 ≤ S ∧ 0 ≤ Href ∧ ∀ C D L V δ τ : ℝ,
      1 ≤ C → 0 ≤ D → 0 < L → 0 < V → 0 < δ → δ ≤ 1 → 0 < τ →
      ∃ η A U : ℝ, 0 < η ∧ η ≤ τ ∧ 5 ≤ A ∧ 0 < U ∧
        ∀ κ : ℝ, 0 < κ → ∃ (σ : ℝ) (p : Transition A U σ) (B₀ : ℝ),
          σ ≤ κ ∧ 0 ≤ B₀ ∧ ∀ B ≥ B₀, ∃ (R : ℝ) (n₀ : ℕ), 0 ≤ R ∧
            ∀ n ≥ n₀, ∀ b > (0:ℝ), ∃ m : ℝ × Coeff (realModes g n) (complexModes g n),
              smallOnGraph g n m B b ∧
                Marked g h (markedBlockFamily g h rs hr L η n p m B (p.outer+D))
                  L V Href C S R δ n := by
  obtain ⟨S,hS,J,_,est⟩ := cofinal_mark_estimates g h rs hr
  have contact_pos := contact_norm_pos g
  have href : 0 < H₀ := by positivity
  refine ⟨S,H₀,hS,href.le,?_⟩
  intro C D L V δ τ hC hD hL hV hδ δle hτ
  let reserve := max V (H₀+C+1) + (J+|referenceOffset g 0 1|)
  obtain ⟨w⟩ := marked_wall_parameters (bound := reserve) hL.le href hδ hD hτ
  have amplitude : w.η ≤ τ := by linarith only [w.magnetic_force,w.slope_pos]
  refine ⟨w.η,w.A,w.R,w.weight_pos,amplitude,w.high,zero_lt_one.trans w.radius,?_⟩
  intro κ hκ
  let σ := min κ w.κ
  have pos : 0 < σ := lt_min hκ w.slope_pos
  have hA : 0 < w.A := (by norm_num : (0:ℝ) < 5).trans_le w.high
  obtain ⟨p⟩ := transition w.A w.R hA pos
  have raw_nonneg : 0 ≤ centerRadius g := norm_nonneg _
  refine ⟨σ,p,centerRadius g,min_le_left _ _,raw_nonneg,?_⟩
  intro B hB
  obtain ⟨R,hR,hR_est⟩ := est ⟨B,raw_nonneg.trans hB⟩
  obtain ⟨u,hu,uniform⟩ := hR_est δ hδ δle
  obtain ⟨n₁,hn₁⟩ := eventually_atTop.1 uniform
  refine ⟨R,max 2 n₁,hR,?_⟩
  intro n hn b hb
  have hn2 := (le_max_left 2 n₁).trans hn
  let ε := min b (min u (δ/2))
  have hε : 0 < ε := lt_min hb (lt_min hu (half_pos hδ))
  have εb : ε ≤ b := min_le_left _ _
  have εu : ε ≤ u := (min_le_right _ _).trans (min_le_left _ _)
  have εδ : ε ≤ δ/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨m,small,full⟩ := choose_physical_window g h rs L w.η (B := B) hn2 w.weight_pos hε
  refine ⟨m,fun d hd => ?_,?_⟩
  · obtain ⟨v,dv,ddv⟩ := small d hd
    exact ⟨v.trans εb,dv.trans εb,ddv.trans εb⟩
  · have lower := mul_pos w.weight_pos (Real.exp_pos (-L))
    have weights := markWeight_range hL.le w.weight_pos.le
    have ab (t : unitInterval) : |markWeight L w.η t| ≤ w.η := by
      rw [abs_of_nonneg (lower.le.trans (weights t).1)]
      exact (weights t).2
    apply marked_stationary g h hr L w.η n p m B (p.outer+D) (graphCut_nonneg B) hn2 hA w.radius
      (by linarith only [w.radius,p.outer_gt,hD]) hB hV.le lower (fun t => (weights t).1)
      w.inner_bound w.scalar_bound (ε := ε) (τ := u)
    · intro t
      linarith only [ab t,w.stationary_force,(min_le_right κ w.κ : σ ≤ w.κ)]
    · intro t
      linarith only [ab t,εδ,w.hessian]
    · exact fun t => (weights t).2.trans w.reference
    · intro d hd
      obtain ⟨v,dv,ddv⟩ := small d hd
      exact ⟨v.trans εu,dv.trans εu,ddv⟩
    · exact hn₁ n ((le_max_right 2 n₁).trans hn)
    · exact full

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
