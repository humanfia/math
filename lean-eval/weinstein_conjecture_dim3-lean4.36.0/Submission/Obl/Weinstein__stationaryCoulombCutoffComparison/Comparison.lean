import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.RawCompact
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.GaugeDistance

/-! Combining compactness in normalized gauge with arbitrarily large cutoffs in a fixed raw ball. -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.CoulombTrialData Submission.Lib.MonopoleCurve
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration
open Submission.Obl.Weinstein__spatialDefectActionApproximation
open CoulombAction EndpointGrade MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local instance : IsFiniteMeasure g.vol :=
  Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
local instance : Fact (1 ≤ (4 : ENNReal)) := ⟨by norm_num⟩

/-- The tolerance is uniform on the smooth gauge orbit. Each gauge has its own cutoff. -/
def OrbitComparison (r : ℝ) : Prop :=
  ∀ (w : Configuration I M) (sw : Solves g h r w), ∃ j : ℤ, HasGrading g r w j ∧
    ∃ ε > (0 : ℝ), ∀ {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q), (∀ x, q x * star (q x) = 1) →
      ∃ b : ℕ, ∀ {k : ℕ}, b ≤ k → ∀ {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor),
      ∀ {δ : ℝ} {z : ℤ}, 0 < δ → δ ≤ ε →
      coefficientDistance g sw.1 r (TrialGauge.smooth hq hu) r ≤ ε →
      degreeBand g r u k δ z → |z-j| ≤ (windowRank g r w 1 1 : ℤ)+2 ∧
        (w.spinor ≠ 0 → inGap g r w 1 0 → z = j)

private def tol (n : ℕ) : ℝ := 1/(n+1 : ℝ)

private theorem tol_pos (n : ℕ) : 0 < tol n := by unfold tol; positivity

private theorem tol_le_one (n : ℕ) : tol n ≤ 1 :=
  (div_le_one (by positivity : (0:ℝ) < n+1)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))

private theorem tol_zero : Tendsto tol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

variable [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)]

/-- The normalized compactness theorem bounds actions uniformly once the defect is small. -/
private theorem small_actions {r : ℝ} (hr : 0 < r) (S : ℝ) :
    ∃ b : ℕ, ∀ (R δ : ℝ) (k : ℕ) (u : Configuration I M) (z : ℤ),
      0 < δ → δ ≤ tol b → StationaryTrial g h r S R δ k u z → |criticalValue g h r u| ≤ b := by
  by_contra! bad
  choose R δ k u z pos small tr large using bad
  obtain ⟨w,_,φ,m,_,_,_,_,_,val,_⟩ := trial_subsequence g h hr tr
    (fun n => (small n).trans (tol_le_one n)) (squeeze_zero (fun n => (pos n).le) small tol_zero)
  obtain ⟨b,hb⟩ := exists_nat_gt (|criticalValue g h r w| + 1)
  obtain ⟨n,hn,close⟩ := ((eventually_ge_atTop b).and
    (val.abs.eventually (gt_mem_nhds (lt_add_one _)))).exists
  exact (not_lt_of_ge (by exact_mod_cast (hn.trans (m.id_le n)) : (b:ℝ) ≤ φ n))
    (((large (φ n)).trans close).trans hb)

/-- Compactness on each raw ball puts one cutoff threshold after the choice of its radius. -/
theorem comparison_of_orbit {r S τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) (orbit : OrbitComparison g h r) :
    ∃ (η : ℝ) (N : ℝ → ℕ), 0 < η ∧ ∀ (R δ : ℝ) (k : ℕ),
      0 ≤ R → 0 < δ → δ ≤ η → N R ≤ k → ∀ u z,
        StationaryTrial g h r S R δ k u z → StationaryComparison g h r τ u z := by
  classical
  obtain ⟨b,ab⟩ := small_actions g h hr S
  let η (n : ℕ) := min (tol n) (tol b)
  have pos (n) : 0 < η n := lt_min (tol_pos _) (tol_pos _)
  have fine : Tendsto η atTop (𝓝 0) := squeeze_zero (fun n => (pos n).le) (fun _ => min_le_left ..) tol_zero
  let good (n : ℕ) (R : ℝ) (B : ℕ) := ∀ (δ : ℝ) (k : ℕ), 0 ≤ R → 0 < δ → δ ≤ η n → B ≤ k →
    ∀ u z, StationaryTrial g h r S R δ k u z → StationaryComparison g h r τ u z
  by_contra no
  have fail (n : ℕ) : ∃ R, ∀ B, ¬ good n R B := by
    by_contra! all
    choose N hN using all
    exact no ⟨η n,N,pos n,fun R => hN R⟩
  choose R fails using fail
  have witnesses (n t : ℕ) : ∃ (δ : ℝ) (k : ℕ), 0 ≤ R n ∧ 0 < δ ∧ δ ≤ η n ∧ t ≤ k ∧
      ∃ u z, StationaryTrial g h r S (R n) δ k u z ∧ ¬ StationaryComparison g h r τ u z := by
    have f := fails n t
    simp only [good,not_forall] at f
    obtain ⟨d,k,hR,hd,he,hk,u,z,tr,bad⟩ := f
    exact ⟨d,k,hR,hd,he,hk,u,z,tr,bad⟩
  choose δ k radius positive small late u z tr bad using witnesses
  let a (n t : ℕ) := criticalValue g h r (u n t)
  have cap (n t) : |a n t| ≤ (b : ℝ) :=
    ab _ _ _ _ _ (positive n t) ((small n t).trans (min_le_right ..)) (tr n t)
  choose i anchor using fun n => row_anchor g r (R n) (u n) (fun t => (tr n t).smooth)
    (fun t => (tr n t).size) (a n) (cap n) (pos n)
  let rep (n : ℕ) := u n (i n)
  have limδ : Tendsto (fun n => δ n (i n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => (positive n _).le) (fun n => small n _) fine
  obtain ⟨w,sw,φ,m,q,hq,unit,sm,coef,val,fixed⟩ := trial_subsequence g h hr (fun n => tr n (i n))
    (fun n => (small n _).trans ((min_le_left ..).trans (tol_le_one n))) limδ
  obtain ⟨j,hj,ε,hε,spec⟩ := orbit w sw
  have δsmall := (fine.comp m.tendsto_atTop).eventually (gt_mem_nhds (half_pos hε))
  have asmall := (fine.comp m.tendsto_atTop).eventually (gt_mem_nhds (half_pos hτ))
  have csmall := coef.eventually (gt_mem_nhds (half_pos hε))
  have vsmall := (Metric.tendsto_atTop.mp val) (τ/2) (half_pos hτ)
  obtain ⟨v,hv⟩ := vsmall
  obtain ⟨n,fixn,δn,an,cn,vn⟩ := (fixed.and (δsmall.and (asmall.and (csmall.and (eventually_ge_atTop v))))).exists
  let N := φ n
  change η N < ε/2 at δn
  change η N < τ/2 at an
  obtain ⟨B,cmp⟩ := spec (hq n) (unit n)
  obtain ⟨t,ht,distraw,actionraw,fixedraw⟩ := anchor N B
  apply bad N t
  have cg := TrialGauge.distance g (hq n) (unit n) (tr N (i N)).smooth r (tr N t).smooth r
  have close : coefficientDistance g sw.1 r (TrialGauge.smooth (hq n) (tr N t).smooth) r ≤ ε := by
    rw [← cg] at distraw
    rw [distance_states g h] at distraw cn ⊢
    exact ((dist_triangle _ _ _).trans (add_le_add distraw cn.le)).trans (by linarith only [δn])
  obtain ⟨grade,regular⟩ := cmp (ht.trans (late N t)) (tr N t).smooth (positive N t)
    (by exact (small N t).trans (δn.le.trans (half_le_self hε.le))) close (tr N t).band
  refine ⟨w,j,sw,hj,fun hx => fixn (fixedraw hx),grade,regular,?_⟩
  have va := hv n vn
  rw [Real.dist_eq] at va
  change |a N (i N) - criticalValue g h r w| < τ/2 at va
  have distval : |a N t - criticalValue g h r w| ≤
      |a N t - a N (i N)| + |a N (i N) - criticalValue g h r w| := abs_sub_le ..
  exact distval.trans (by linarith only [actionraw,an,va])

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison
