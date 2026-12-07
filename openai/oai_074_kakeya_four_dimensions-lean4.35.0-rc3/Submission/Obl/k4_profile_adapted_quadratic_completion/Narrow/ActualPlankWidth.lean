import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ActualPlankFamily
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ClockMenus
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PlankDensityMenus
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AnalyticListWidth
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.RulingRoots
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ActualClassPinning
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.FineCellCertificates

/-!
# Terminal lists and the frozen width for the actual plank family

Each chart of the actual family (`ClassPlankLabel`) carries:
* its original clock window;
* the lifted frame fit `≤ 2` (by `Frame.frame_lift` from the normalized fit);
* the band of its own class polynomial (`groupResidual`);
* the hidden floor `B / N^α` of the original atlas.
So `PlankDensityMenus.terminal_lists_of_quadratic_planks` applies to any measurable retained
parts `E i` of the charts of one world and one clock bin. `ClockMenus` joins the bins at a cost
of two. `AnalyticListWidth.width_of_measurable_lists` then gives the frozen width.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set MvPolynomial
open Submission.Lib.K4XInterface
open Submission.Lib.K4ChartLifting (Frame Trajectory)
open Submission.Lib.K4ContinuousPlanks Submission.Lib.K4FinitePlankAtlases
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
  (OriginalPath AtlasData Incidence originalPlankFrame originalClockLength_pos)
open scoped ENNReal

noncomputable section
set_option autoImplicit false

/-- The physical cell of a normalized incidence is the T1 cell of its native line at the
normalized time: the bridge from `fineCellFlag` to T1's visited-cell premise. -/
theorem actualBaseCell_normInc (F : Frame) (D : ℕ) (l : Trajectory) (t : ℝ) :
    Submission.Obl.k4_initial_horizon_bound.actualBaseCell D physicalStart physicalVelocity
        (F.normInc (l, t)) =
      Submission.Obl.k4_initial_horizon_bound.actualBaseCell D (nativePlankStart F)
        (nativePlankSpeed F) (l, (t - F.t₀) / F.q) := by
  have hs : physicalStart (F.normTraj l) = nativePlankStart F l := by
    ext i
    fin_cases i <;> simp [physicalStart, nativePlankStart, gy, gx]
  have hv : physicalVelocity (F.normTraj l) = nativePlankSpeed F l := by
    ext i
    fin_cases i <;> simp [physicalVelocity, nativePlankSpeed, gv]
  simp only [Submission.Obl.k4_initial_horizon_bound.actualBaseCell, Frame.normInc, hs, hv]

section Source

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {Ev : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν Ev B f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid N L ω ν Ev B m s Ξ Mf Df 2 α e H)
    {width : ℝ} {D : ℕ} {Sl : Finset (Fin a.n × ℤ)}
    (family : (l : Sl) → ClassPlankGeometry p a width D l.val.1 l.val.2)

/-- The lifted frame matrix of a chart. -/
def classPlankMatrix (i : ClassPlankLabel Sl family) : Matrix (Fin 2) (Fin 2) ℝ :=
  (originalPlankFrame p (a.original i.1.val.1)).D * (family i.1).matrix i.2

/-- The lifted frame center of a chart. -/
def classPlankCenter (i : ClassPlankLabel Sl family) : Plane :=
  (originalPlankFrame p (a.original i.1.val.1)).liftCenter ((family i.1).center i.2)
    ((family i.1).speed i.2)

/-- The lifted frame speed of a chart. -/
def classPlankSpeed (i : ClassPlankLabel Sl family) : Plane :=
  (originalPlankFrame p (a.original i.1.val.1)).liftSpeed ((family i.1).speed i.2)

include ha in
/-- Chart incidences lie in the original clock window of their packet. -/
theorem classPlankIncidences_time (i : ClassPlankLabel Sl family) (z : Incidence)
    (hz : z ∈ classPlankIncidences family i) :
    z.2 ∈ Icc ((p.bin (a.original i.1.val.1) : ℝ) / (2 : ℝ) ^ p.T a.level)
      (((p.bin (a.original i.1.val.1) : ℝ) + 1) / (2 : ℝ) ^ p.T a.level) :=
  ((ha.2.2.2.2.2.2.2.2.1 i.1.val.1).2.1.2.2.2.2.2.2.2.2.2.2.1 z hz.1).2.2.1

include hp in
theorem classPlankMatrix_det_ne (i : ClassPlankLabel Sl family) :
    (classPlankMatrix family i).det ≠ 0 := by
  have hκ : 0 < 4 * p.κ := by linarith [hp.one_le_slack]
  rw [classPlankMatrix, Matrix.det_mul]
  refine mul_ne_zero ?_ ((family i.1).det_ne i.2)
  change (((4 * p.κ) • p.frame (a.original i.1.val.1)).det) ≠ 0
  rw [Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hκ.ne') (hp.chart _).1

include hp ha in
/-- **Lifted frame fit.** Every chart incidence fits its lifted frame within `2`. -/
theorem classPlankIncidences_frame (i : ClassPlankLabel Sl family) (z : Incidence)
    (hz : z ∈ classPlankIncidences family i) :
    ‖Matrix.toEuclideanLin (classPlankMatrix family i)⁻¹
      (gy z.1 z.2 - classPlankCenter family i - z.2 • classPlankSpeed family i)‖ ≤ 2 := by
  set F := originalPlankFrame p (a.original i.1.val.1) with hF
  have hv := ha.2.2.2.2.2.2.2.2.1 i.1.val.1
  have hκ : 0 < 4 * p.κ := by linarith [hp.one_le_slack]
  have hq : 0 < F.q := originalClockLength_pos p (a.original i.1.val.1)
  have hD : IsUnit F.D.det := by
    apply isUnit_iff_ne_zero.mpr
    change (((4 * p.κ) • p.frame (a.original i.1.val.1)).det) ≠ 0
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hκ.ne') (hp.chart _).1
  have hclock : F.t₀ = (p.bin (a.original i.1.val.1) : ℝ) / (2 : ℝ) ^ p.T a.level := by
    change (p.bin (a.original i.1.val.1) : ℝ) / (2 : ℝ) ^ p.T (p.lev (a.original i.1.val.1)) = _
    rw [hv.1]
  have hscale : F.q = ((2 : ℝ) ^ p.T a.level)⁻¹ := by
    change ((2 : ℝ) ^ p.T (p.lev (a.original i.1.val.1)))⁻¹ = _
    rw [hv.1]
  have ht := classPlankIncidences_time ha family i z hz
  have hτ : (z.2 - F.t₀) / F.q ∈ Icc (0 : ℝ) 1 := by
    rw [hclock, hscale]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ p.T a.level := by positivity
    constructor
    · rw [div_nonneg_iff]
      left
      refine ⟨?_, by positivity⟩
      linarith [ht.1]
    · rw [div_le_one (by positivity)]
      have h1 : z.2 ≤ ((p.bin (a.original i.1.val.1) : ℝ) + 1) / (2 : ℝ) ^ p.T a.level := ht.2
      have h3 : ((p.bin (a.original i.1.val.1) : ℝ) + 1) / (2 : ℝ) ^ p.T a.level =
          (p.bin (a.original i.1.val.1) : ℝ) / (2 : ℝ) ^ p.T a.level + ((2 : ℝ) ^ p.T a.level)⁻¹ := by
        field_simp
      linarith
  have hlift := F.frame_lift hq.ne' hD ((family i.1).matrix i.2) ((family i.1).center i.2)
    ((family i.1).speed i.2) z.1 z.2
  change ‖Matrix.toEuclideanLin (F.D * (family i.1).matrix i.2)⁻¹
    (Submission.Lib.K4ChartLifting.planarPoint z.1 z.2 -
      F.liftCenter ((family i.1).center i.2) ((family i.1).speed i.2) -
      z.2 • F.liftSpeed ((family i.1).speed i.2))‖ ≤ 2
  rw [hlift]
  have hfit := (family i.1).fits i.2 z.1 hz.2 _ hτ
  have htrace := nativePlankTrace F z.1 ((z.2 - F.t₀) / F.q)
  change ‖Matrix.toEuclideanLin ((family i.1).matrix i.2)⁻¹
    (gy (F.normTraj z.1) ((z.2 - F.t₀) / F.q) - (family i.1).center i.2 -
      ((z.2 - F.t₀) / F.q) • (family i.1).speed i.2)‖ ≤ 2
  rw [htrace]
  exact hfit

include ha in
/-- **Class band.** Chart incidences lie in the band of their class polynomial. -/
theorem classPlankIncidences_class_fit (hw : 0 < width) (i : ClassPlankLabel Sl family)
    (z : Incidence) (hz : z ∈ classPlankIncidences family i) :
    |eval (gx z.1 z.2) (a.groupResidual i.1.val.1 width i.1.val.2)| ≤
      N ^ α * OriginalSource.delta N (p.r a.level + e * (Real.log ((2 : ℝ) ^ p.T a.level) /
        Real.log N)) + width / 2 :=
  ha.groupResidual_counted_fit i.1.val.1 z hz.1 hw i.1.val.2 hz.2.1.2

include ha in
/-- **Hidden floor.** The class polynomial has the hidden derivative of the original test, whose
floor on the atlas's counted incidences is `B / N^α`. -/
theorem classPlankIncidences_hidden (i : ClassPlankLabel Sl family) (z : Incidence)
    (hz : z ∈ classPlankIncidences family i) :
    B (p.world (a.original i.1.val.1)) / N ^ α ≤
      |eval (gx z.1 z.2) (pderiv (3 : Fin 4) (a.groupResidual i.1.val.1 width i.1.val.2))| := by
  rw [AtlasData.groupResidual, OriginalSource.residualTest,
    Submission.Lib.K4ContactNormalization.pderiv_baseCalibratedTest]
  exact ((ha.2.2.2.2.2.2.2.2.1 i.1.val.1).2.1.2.2.2.2.2.2.2.2.2.2.1 z hz.1).2.2.2

include hp ha in
/-- `classPlankFamily_charts` in the notation of the width premise. -/
theorem classPlankFamily_charts' (hN : 2 ≤ N) (hσ : σ ≤ 1) (hw : 0 < width)
    {MT MH MP : ℕ} (hT : (2 : ℝ) ^ p.T a.level ≤ N ^ MT)
    (hmesh : (D : ℝ) ≤ N ^ MH) (hn : ∀ l, ((family l).n : ℝ) ≤ N ^ MP)
    {κout : ℝ} (hslack : N ^ α ≤ κout) (hsize : 64 * p.κ ^ 2 ≤ κout)
    (hB : ∀ w, 0 < B w) (i : ClassPlankLabel Sl family) :
    gchart N (plankOutputExponent Mp Mf MT MH MP) (max Df 2) κout (p.T a.level)
      (p.bin (a.original i.1.val.1) : ℝ) (p.r a.level) (B (p.world (a.original i.1.val.1)))
      (Ev (p.world (a.original i.1.val.1))) (classPlankCenter family i)
      (classPlankSpeed family i) (classPlankMatrix family i) (p.test (a.original i.1.val.1))
      (classPlankAssignment family i) (classPlankIncidences family i) True :=
  classPlankFamily_charts hp ha family hN hσ hw hT hmesh hn hslack hsize hB i

end Source

/-- The charts of one world and one clock bin. -/
abbrev BinCharts {W : ℕ} {p : OriginalPath W} {a : AtlasData p} {width : ℝ} {D : ℕ}
    {Sl : Finset (Fin a.n × ℤ)} (family : (l : Sl) → ClassPlankGeometry p a width D l.val.1 l.val.2)
    (w : Fin W) (b : ℕ) : Type :=
  {i : ClassPlankLabel Sl family // p.world (a.original i.1.val.1) = w ∧ p.bin (a.original i.1.val.1) = b}

section Lists

variable {d : OriginalSource.ProblemData} {S₀ η : ℝ} (hd : d.Valid S₀ η)
    {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α e H)
    {width : ℝ} {D : ℕ} {Sl : Finset (Fin a.n × ℤ)}
    (family : (l : Sl) → ClassPlankGeometry p a width D l.val.1 l.val.2)

include ha in
/-- On chart incidences the world law is the unrestricted original law. -/
theorem incidenceMeasure_of_subset_classPlank (i : ClassPlankLabel Sl family) {X : Set Incidence}
    (hX : X ⊆ classPlankIncidences family i) :
    d.incidenceMeasure k (p.world (a.original i.1.val.1)) X =
      ((d.ν k (p.world (a.original i.1.val.1))).prod volume) X := by
  apply Measure.restrict_eq_self
  intro z hz
  exact ((ha.2.2.2.2.2.2.2.2.1 i.1.val.1).2.1.2.2.2.2.2.2.2.2.2.2.1 z (hX hz).1).1

include hp ha in
theorem classPlank_bin_lt (i : ClassPlankLabel Sl family) :
    p.bin (a.original i.1.val.1) < 2 ^ p.T a.level := by
  have hj := hp.label_bin (a.original i.1.val.1)
  rw [(ha.2.2.2.2.2.2.2.2.1 i.1.val.1).1] at hj
  exact hj

include hd hp ha in
/-- **Lists for one clock bin of one world.** -/
theorem actual_bin_plank_lists (hw : 0 < width) (w : Fin (d.W k)) (b : Fin (2 ^ p.T a.level))
    {rc U : ℝ} (hrc0 : 0 ≤ rc) (hrcL : rc ≤ d.L) (hU : d.N k ^ α ≤ U)
    (hfitU : d.N k ^ α * OriginalSource.delta (d.N k) (p.r a.level + e *
        (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log (d.N k))) + width / 2 ≤
      U * OriginalSource.delta (d.N k) rc)
    (E : ClassPlankLabel Sl family → Set Incidence) (hEm : ∀ i, MeasurableSet (E i))
    (hEsub : ∀ i, E i ⊆ classPlankIncidences family i)
    (floor ceiling ρ ε : ℝ≥0∞) (hfloor0 : floor ≠ 0) (hfloorTop : floor ≠ ⊤)
    (hmass : ∀ i, p.world (a.original i.1.val.1) = w →
      ρ * ENNReal.ofReal (|(classPlankMatrix family i).det| * ((2 : ℝ) ^ p.T a.level)⁻¹) ≤
        d.incidenceMeasure k w (E i))
    (hscale : floor * (ENNReal.ofReal (16 * (1 + U ^ 2)) * ENNReal.ofReal (Real.pi * 2 ^ 2)) ≤
      ε * ρ)
    (hcap : ∀ i, p.world (a.original i.1.val.1) = w → ∀ z ∈ E i,
      d.g k w rc (gobs (d.B k w) (gδ (d.N k) rc) z) ≤ ceiling) :
    ∃ lstb : (EuclideanSpace ℝ (Fin 3) × ℤ) → Finset (BinCharts family w b.val),
      (∀ j, MeasurableSet {o | j ∈ lstb o}) ∧
      (∀ o, ((lstb o).card : ℝ≥0∞) ≤ ceiling / floor) ∧
      (∑ j : BinCharts family w b.val, d.incidenceMeasure k w (E j.1)) ≤
        (∑ j : BinCharts family w b.val, d.incidenceMeasure k w
          {z | z ∈ E j.1 ∧ j ∈ lstb (gobs (d.B k w) (gδ (d.N k) d.L) z)}) +
          ε * ∑ j : BinCharts family w b.val, d.incidenceMeasure k w (E j.1) := by
  classical
  obtain ⟨M, D', hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  have hfin : IsFiniteMeasure (d.incidenceMeasure k w) :=
    OriginalSource.isFiniteMeasure_incidenceMeasure hd w
  have hN1 : 1 ≤ d.N k := by linarith [hd.1 k]
  have hB : 0 < d.B k w := ((hdata k).2.2.2.1 w).2.1
  have hNα : 0 < d.N k ^ α := Real.rpow_pos_of_pos (by linarith [hd.1 k]) α
  have hU0 : 0 < U := hNα.trans_le hU
  have hg := hd.2.2.2.2.2.2.2.2.2.1 k w rc hrc0 hrcL
  have hdisj : Pairwise (fun j j' : BinCharts family w b.val => Disjoint (E j.1) (E j'.1)) := by
    intro j j' hjj
    have hne : j.1 ≠ j'.1 := fun h => hjj (Subtype.ext h)
    have hdis := classPlankAssignment_disjoint ha family j.1 j'.1 hne (j.2.1.trans j'.2.1.symm)
      (j.2.2.trans j'.2.2.symm)
    exact hdis.preimage Prod.fst |>.mono (fun z hz => (hEsub _ hz).2) (fun z hz => (hEsub _ hz).2)
  have hsource : ∀ (j : BinCharts family w b.val) z, z ∈ E j.1 →
      z.2 ∈ Icc ((b.val : ℝ) / (2 : ℝ) ^ p.T a.level) (((b.val : ℝ) + 1) / (2 : ℝ) ^ p.T a.level) ∧
      ‖Matrix.toEuclideanLin (classPlankMatrix family j.1)⁻¹
        (gy z.1 z.2 - classPlankCenter family j.1 - z.2 • classPlankSpeed family j.1)‖ ≤ 2 ∧
      |eval (gx z.1 z.2) (a.groupResidual j.1.1.val.1 width j.1.1.val.2)| ≤
        U * gδ (d.N k) rc ∧
      d.B k w / U ≤ |eval (gx z.1 z.2)
        (pderiv (3 : Fin 4) (a.groupResidual j.1.1.val.1 width j.1.1.val.2))| := by
    intro j z hz
    have hzc := hEsub j.1 hz
    refine ⟨?_, classPlankIncidences_frame hp ha family j.1 z hzc,
      (classPlankIncidences_class_fit ha family hw j.1 z hzc).trans hfitU, ?_⟩
    · have ht := classPlankIncidences_time ha family j.1 z hzc
      rw [j.2.2] at ht
      exact ht
    · have hh := classPlankIncidences_hidden ha family j.1 z hzc
      rw [j.2.1] at hh
      exact (div_le_div_of_nonneg_left hB.le hNα hU).trans hh
  have hmass' : ∀ (j : BinCharts family w b.val),
      ρ * ENNReal.ofReal (|(classPlankMatrix family j.1).det| *
        (((b.val : ℝ) + 1) / (2 : ℝ) ^ p.T a.level - (b.val : ℝ) / (2 : ℝ) ^ p.T a.level)) ≤
        d.incidenceMeasure k w (E j.1) := by
    intro j
    have hlen : ((b.val : ℝ) + 1) / (2 : ℝ) ^ p.T a.level - (b.val : ℝ) / (2 : ℝ) ^ p.T a.level =
        ((2 : ℝ) ^ p.T a.level)⁻¹ := by
      field_simp
      ring
    rw [hlen]
    exact hmass j.1 j.2.1
  have hmap : (d.incidenceMeasure k w).map (gobs (d.B k w) (gδ (d.N k) rc)) =
      (volume.prod Measure.count).withDensity (d.g k w rc) := hg.2
  have key := OriginalSource.terminal_lists_of_quadratic_planks (ι := BinCharts family w b.val)
    (d.incidenceMeasure k w)
    hN1 hrc0 hrcL hB hU0 (K := 2) (by norm_num) (d.g k w rc) hg.1 hmap
    (fun j => E j.1) (fun j => hEm j.1) hdisj
    (fun j => a.groupResidual j.1.1.val.1 width j.1.1.val.2)
    (fun j => ha.groupResidual_degree _ _ _)
    (fun j => classPlankCenter family j.1) (fun j => classPlankSpeed family j.1)
    (fun j => classPlankMatrix family j.1) (fun j => classPlankMatrix_det_ne hp family j.1)
    hsource floor ceiling ρ ε hfloor0 hfloorTop hmass' hscale
    (fun j z hz => hcap j.1 j.2.1 z hz)
  obtain ⟨lstb, hm, hc, hmass2⟩ := key
  exact ⟨lstb, hm, hc, hmass2⟩

include hd hp ha in
/-- **Lists for one world.** The bins are joined by the clock menu, at a cost of two. -/
theorem actual_world_plank_lists (hw : 0 < width) (w : Fin (d.W k))
    {rc U Kl : ℝ} (hrc0 : 0 ≤ rc) (hrcL : rc ≤ d.L) (hU : d.N k ^ α ≤ U)
    (hfitU : d.N k ^ α * OriginalSource.delta (d.N k) (p.r a.level + e *
        (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log (d.N k))) + width / 2 ≤
      U * OriginalSource.delta (d.N k) rc)
    (E : ClassPlankLabel Sl family → Set Incidence) (hEm : ∀ i, MeasurableSet (E i))
    (hEsub : ∀ i, E i ⊆ classPlankIncidences family i)
    (floor ceiling ρ ε : ℝ≥0∞) (hfloor0 : floor ≠ 0) (hfloorTop : floor ≠ ⊤)
    (hKl : 0 ≤ Kl) (hcf : ceiling / floor ≤ ENNReal.ofReal Kl)
    (hmass : ∀ i, p.world (a.original i.1.val.1) = w →
      ρ * ENNReal.ofReal (|(classPlankMatrix family i).det| * ((2 : ℝ) ^ p.T a.level)⁻¹) ≤
        d.incidenceMeasure k w (E i))
    (hscale : floor * (ENNReal.ofReal (16 * (1 + U ^ 2)) * ENNReal.ofReal (Real.pi * 2 ^ 2)) ≤
      ε * ρ)
    (hcap : ∀ i, p.world (a.original i.1.val.1) = w → ∀ z ∈ E i,
      d.g k w rc (gobs (d.B k w) (gδ (d.N k) rc) z) ≤ ceiling) :
    ∃ lst : (EuclideanSpace ℝ (Fin 3) × ℤ) → Finset (ClassPlankLabel Sl family),
      (∀ i, MeasurableSet {o | i ∈ lst o}) ∧
      (∀ o, ((lst o).card : ℝ) ≤ 2 * Kl) ∧
      (∑ i ∈ Finset.univ.filter
          (fun i : ClassPlankLabel Sl family => p.world (a.original i.1.val.1) = w),
          d.incidenceMeasure k w (E i)) ≤
        (∑ i ∈ Finset.univ.filter
          (fun i : ClassPlankLabel Sl family => p.world (a.original i.1.val.1) = w),
          d.incidenceMeasure k w {z | z ∈ E i ∧ i ∈ lst (gobs (d.B k w) (gδ (d.N k) d.L) z)}) +
        ε * ∑ i ∈ Finset.univ.filter
          (fun i : ClassPlankLabel Sl family => p.world (a.original i.1.val.1) = w),
          d.incidenceMeasure k w (E i) := by
  classical
  have hper := fun b : Fin (2 ^ p.T a.level) => actual_bin_plank_lists hd hp ha family hw w b
    hrc0 hrcL hU hfitU E hEm hEsub floor ceiling ρ ε hfloor0 hfloorTop hmass hscale hcap
  choose lstb hlm hlc hlmass using hper
  let menus : Fin (2 ^ p.T a.level) → (EuclideanSpace ℝ (Fin 3) × ℤ) →
      Finset (ClassPlankLabel Sl family) := fun b o =>
    (lstb b o).map (Function.Embedding.subtype _)
  let time : EuclideanSpace ℝ (Fin 3) × ℤ → ℝ := fun o => o.1 0
  have htime : Measurable time :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous.measurable.comp measurable_fst
  let S := Finset.univ.filter
    (fun i : ClassPlankLabel Sl family => p.world (a.original i.1.val.1) = w)
  let binOf : ClassPlankLabel Sl family → Fin (2 ^ p.T a.level) := fun i =>
    ⟨p.bin (a.original i.1.val.1), classPlank_bin_lt hp ha family i⟩
  have hregroup : ∀ g : ClassPlankLabel Sl family → ℝ≥0∞,
      ∑ b : Fin (2 ^ p.T a.level), ∑ j : BinCharts family w b.val, g j.1 = ∑ i ∈ S, g i := by
    intro g
    rw [← Finset.sum_fiberwise S binOf g]
    refine Finset.sum_congr rfl fun b _ => ?_
    symm
    apply Finset.sum_subtype
    intro x
    simp only [S, binOf, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
  refine ⟨clockMenu (p.T a.level) time menus, ?_, ?_, ?_⟩
  · intro i
    apply clockMenu_measurable _ time htime menus
    intro b i
    by_cases hi : p.world (a.original i.1.val.1) = w ∧ p.bin (a.original i.1.val.1) = b.val
    · have heq : {o | i ∈ menus b o} = {o | (⟨i, hi⟩ : BinCharts family w b.val) ∈ lstb b o} := by
        ext o
        simp only [menus, mem_ofPred_eq, Finset.mem_map, Function.Embedding.coe_subtype]
        constructor
        · rintro ⟨j, hj, rfl⟩
          exact hj
        · intro h
          exact ⟨_, h, rfl⟩
      rw [heq]
      exact hlm b _
    · have heq : {o | i ∈ menus b o} = ∅ := by
        ext o
        simp only [menus, mem_ofPred_eq, Finset.mem_map, Function.Embedding.coe_subtype,
          mem_empty_iff_false, iff_false, not_exists, not_and]
        intro j _ hj
        exact hi (hj ▸ j.2)
      rw [heq]
      exact MeasurableSet.empty
  · intro o
    apply clockMenu_card _ time menus hKl
    intro b o
    rw [Finset.card_map]
    have h1 := (hlc b o).trans hcf
    rw [← ENNReal.ofReal_natCast] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hKl).mp h1
  · calc ∑ i ∈ S, d.incidenceMeasure k w (E i)
        = ∑ b : Fin (2 ^ p.T a.level), ∑ j : BinCharts family w b.val,
            d.incidenceMeasure k w (E j.1) := (hregroup _).symm
      _ ≤ ∑ b : Fin (2 ^ p.T a.level), ((∑ j : BinCharts family w b.val,
            d.incidenceMeasure k w {z | z ∈ E j.1 ∧
              j.1 ∈ clockMenu (p.T a.level) time menus (gobs (d.B k w) (gδ (d.N k) d.L) z)}) +
            ε * ∑ j : BinCharts family w b.val, d.incidenceMeasure k w (E j.1)) := by
          refine Finset.sum_le_sum fun b _ => (hlmass b).trans (add_le_add ?_ le_rfl)
          refine Finset.sum_le_sum fun j _ => measure_mono ?_
          rintro z ⟨hz, hj⟩
          refine ⟨hz, mem_clockMenu time menus b _ ?_ (Finset.mem_map_of_mem _ hj)⟩
          have ht := classPlankIncidences_time ha family j.1 z (hEsub _ hz)
          rw [j.2.2] at ht
          exact ht
      _ = (∑ b : Fin (2 ^ p.T a.level), ∑ j : BinCharts family w b.val,
            d.incidenceMeasure k w {z | z ∈ E j.1 ∧
              j.1 ∈ clockMenu (p.T a.level) time menus (gobs (d.B k w) (gδ (d.N k) d.L) z)}) +
            ε * ∑ b : Fin (2 ^ p.T a.level), ∑ j : BinCharts family w b.val,
              d.incidenceMeasure k w (E j.1) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = _ := by
          rw [hregroup (fun i => d.incidenceMeasure k w {z | z ∈ E i ∧
              i ∈ clockMenu (p.T a.level) time menus (gobs (d.B k w) (gδ (d.N k) d.L) z)}),
            hregroup (fun i => d.incidenceMeasure k w (E i))]

include hd hp ha in
/-- **Lists for all worlds.** The world-weighted retained mass is listed up to the fraction `ε`. -/
theorem actual_plank_lists (hw : 0 < width)
    {rc U Kl : ℝ} (hrc0 : 0 ≤ rc) (hrcL : rc ≤ d.L) (hU : d.N k ^ α ≤ U)
    (hfitU : d.N k ^ α * OriginalSource.delta (d.N k) (p.r a.level + e *
        (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log (d.N k))) + width / 2 ≤
      U * OriginalSource.delta (d.N k) rc)
    (E : ClassPlankLabel Sl family → Set Incidence) (hEm : ∀ i, MeasurableSet (E i))
    (hEsub : ∀ i, E i ⊆ classPlankIncidences family i)
    (floor ceiling ρ ε : ℝ≥0∞) (hfloor0 : floor ≠ 0) (hfloorTop : floor ≠ ⊤)
    (hKl : 0 ≤ Kl) (hcf : ceiling / floor ≤ ENNReal.ofReal Kl)
    (hmass : ∀ i, ρ * ENNReal.ofReal (|(classPlankMatrix family i).det| *
      ((2 : ℝ) ^ p.T a.level)⁻¹) ≤ d.incidenceMeasure k (p.world (a.original i.1.val.1)) (E i))
    (hscale : floor * (ENNReal.ofReal (16 * (1 + U ^ 2)) * ENNReal.ofReal (Real.pi * 2 ^ 2)) ≤
      ε * ρ)
    (hcap : ∀ i, ∀ z ∈ E i, d.g k (p.world (a.original i.1.val.1)) rc
      (gobs (d.B k (p.world (a.original i.1.val.1))) (gδ (d.N k) rc) z) ≤ ceiling) :
    ∃ lst : Fin (d.W k) → (EuclideanSpace ℝ (Fin 3) × ℤ) → Finset (ClassPlankLabel Sl family),
      (∀ w i, MeasurableSet {o | i ∈ lst w o}) ∧
      (∀ w o, ((lst w o).card : ℝ) ≤ 2 * Kl) ∧
      (∑ i, ENNReal.ofReal (d.ω k (p.world (a.original i.1.val.1))) *
          d.incidenceMeasure k (p.world (a.original i.1.val.1)) (E i)) ≤
        (∑ i, ENNReal.ofReal (d.ω k (p.world (a.original i.1.val.1))) *
          d.incidenceMeasure k (p.world (a.original i.1.val.1))
            {z | z ∈ E i ∧ i ∈ lst (p.world (a.original i.1.val.1))
              (gobs (d.B k (p.world (a.original i.1.val.1))) (gδ (d.N k) d.L) z)}) +
        ε * ∑ i, ENNReal.ofReal (d.ω k (p.world (a.original i.1.val.1))) *
          d.incidenceMeasure k (p.world (a.original i.1.val.1)) (E i) := by
  classical
  have hper := fun w : Fin (d.W k) => actual_world_plank_lists hd hp ha family hw w hrc0 hrcL hU
    hfitU E hEm hEsub floor ceiling ρ ε hfloor0 hfloorTop hKl hcf
    (fun i hi => hi ▸ hmass i) hscale (fun i hi => hi ▸ hcap i)
  choose lst hlm hlc hlmass using hper
  refine ⟨lst, hlm, hlc, ?_⟩
  let wOf : ClassPlankLabel Sl family → Fin (d.W k) := fun i => p.world (a.original i.1.val.1)
  have hregroup : ∀ g : ClassPlankLabel Sl family → ℝ≥0∞,
      ∑ i, ENNReal.ofReal (d.ω k (wOf i)) * g i =
        ∑ w : Fin (d.W k), ENNReal.ofReal (d.ω k w) *
          ∑ i ∈ Finset.univ.filter (fun i : ClassPlankLabel Sl family => wOf i = w), g i := by
    intro g
    rw [← Finset.sum_fiberwise Finset.univ wOf]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
  have h1 := hregroup (fun i => d.incidenceMeasure k (wOf i) (E i))
  have h2 := hregroup (fun i => d.incidenceMeasure k (wOf i)
    {z | z ∈ E i ∧ i ∈ lst (wOf i) (gobs (d.B k (wOf i)) (gδ (d.N k) d.L) z)})
  have hw1 : ∀ w : Fin (d.W k),
      ∑ i ∈ Finset.univ.filter (fun i : ClassPlankLabel Sl family => wOf i = w),
        d.incidenceMeasure k (wOf i) (E i) =
      ∑ i ∈ Finset.univ.filter (fun i : ClassPlankLabel Sl family => wOf i = w),
        d.incidenceMeasure k w (E i) := fun w =>
    Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  have hw2 : ∀ w : Fin (d.W k),
      ∑ i ∈ Finset.univ.filter (fun i : ClassPlankLabel Sl family => wOf i = w),
        d.incidenceMeasure k (wOf i)
          {z | z ∈ E i ∧ i ∈ lst (wOf i) (gobs (d.B k (wOf i)) (gδ (d.N k) d.L) z)} =
      ∑ i ∈ Finset.univ.filter (fun i : ClassPlankLabel Sl family => wOf i = w),
        d.incidenceMeasure k w {z | z ∈ E i ∧ i ∈ lst w (gobs (d.B k w) (gδ (d.N k) d.L) z)} :=
    fun w => Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  change ∑ i, ENNReal.ofReal (d.ω k (wOf i)) * d.incidenceMeasure k (wOf i) (E i) ≤
    (∑ i, ENNReal.ofReal (d.ω k (wOf i)) * d.incidenceMeasure k (wOf i)
      {z | z ∈ E i ∧ i ∈ lst (wOf i) (gobs (d.B k (wOf i)) (gδ (d.N k) d.L) z)}) +
    ε * ∑ i, ENNReal.ofReal (d.ω k (wOf i)) * d.incidenceMeasure k (wOf i) (E i)
  rw [h1, h2]
  simp only [hw1, hw2]
  calc ∑ w : Fin (d.W k), ENNReal.ofReal (d.ω k w) *
        ∑ i ∈ Finset.univ.filter (fun i : ClassPlankLabel Sl family => wOf i = w),
          d.incidenceMeasure k w (E i)
      ≤ ∑ w : Fin (d.W k), ENNReal.ofReal (d.ω k w) *
        ((∑ i ∈ Finset.univ.filter (fun i : ClassPlankLabel Sl family => wOf i = w),
          d.incidenceMeasure k w {z | z ∈ E i ∧ i ∈ lst w (gobs (d.B k w) (gδ (d.N k) d.L) z)}) +
        ε * ∑ i ∈ Finset.univ.filter (fun i : ClassPlankLabel Sl family => wOf i = w),
          d.incidenceMeasure k w (E i)) :=
        Finset.sum_le_sum fun w _ => mul_le_mul' le_rfl (hlmass w)
    _ = _ := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        ring

end Lists

open Submission.Obl.k4_original_observation_atlas_encoding (temperedLaw) in
/-- The literal problem has a tempered prior law at every index, with one fixed format. -/
theorem temperedLaw_of_valid {d : OriginalSource.ProblemData} {S₀ η : ℝ} (hd : d.Valid S₀ η) :
    ∃ Mν Dν : ℕ, ∀ k, temperedLaw (d.N k) Mν Dν (d.W k) (d.ω k) (d.ν k) (d.B k) := by
  obtain ⟨M, D, hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  refine ⟨M, D, fun k => ⟨(hdata k).1, (hdata k).2.1, (hdata k).2.2.1, fun w => ?_⟩⟩
  obtain ⟨hprob, hB, hBu, hBi, -, -, hfmt, -⟩ := (hdata k).2.2.2.1 w
  exact ⟨hprob, hB, hBu, hBi, hfmt⟩

/-- Half of a mass is listed when all but the fraction `ε ≤ 1/2` is. -/
theorem half_le_of_le_add_mul {T X ε : ℝ≥0∞} (hT : T ≠ ⊤) (hε : ε ≤ 1 / 2)
    (h : T ≤ X + ε * T) : T / 2 ≤ X := by
  have h2 : ε * T ≤ T / 2 := by
    calc ε * T ≤ (1 / 2) * T := mul_le_mul' hε le_rfl
      _ = T / 2 := by rw [one_div, mul_comm, div_eq_mul_inv]
  have h3 : T ≤ X + T / 2 := h.trans (add_le_add le_rfl h2)
  rw [← ENNReal.sub_half hT]
  exact tsub_le_iff_right.mpr h3

open Submission.Obl.k4_original_observation_atlas_encoding (temperedLaw) in
/-- **The frozen width from the actual plank family.** The output format `(M', D')` is fixed by the
chart format `(M, Dfmt)` and the prior format, before the tolerance `τ`. For each `τ`, at large
`N`, the actual family gives the frozen width once:
* its charts are formatted at `(M, Dfmt)` with slack `N^ε` and have the full determinant gain;
* its retained parts `E i` meet the list premises of `actual_plank_lists` with `2 Kl ≤ N^ε`;
* the world-weighted retained mass is at least `2 N^(-ε)`. -/
theorem width_of_actual_plank_family (L : ℝ) (hL : 0 < L) (Mν Dν M Dfmt : ℕ) :
    ∃ M' D' : ℕ, M ≤ M' ∧ Dfmt ≤ D' ∧ ∀ τ : ℝ, 0 < τ → ∃ N₀ : ℝ, 2 ≤ N₀ ∧
    ∀ {d : OriginalSource.ProblemData} {S₀ η : ℝ}, d.Valid S₀ η → d.L = L → ∀ {k : ℕ},
    N₀ ≤ d.N k → temperedLaw (d.N k) Mν Dν (d.W k) (d.ω k) (d.ν k) (d.B k) →
    ∀ {m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ},
    p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp →
    ∀ {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ} {H : Fin (d.W k) → Set Incidence},
    a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α e H →
    ∀ {width : ℝ} {D : ℕ} {Sl : Finset (Fin a.n × ℤ)}
      (family : (l : Sl) → ClassPlankGeometry p a width D l.val.1 l.val.2) (ε : ℝ),
    0 < ε → ε ≤ τ / 4 → ε ≤ 1 / 8 → p.r a.level + 2 * Ξ * d.L ≤ d.L →
    (Fintype.card (ClassPlankLabel Sl family) : ℝ) ≤ d.N k ^ M →
    (∀ i : ClassPlankLabel Sl family, gchart (d.N k) M Dfmt (d.N k ^ ε) (p.T a.level)
      (p.bin (a.original i.1.val.1) : ℝ) (p.r a.level) (d.B k (p.world (a.original i.1.val.1)))
      (d.E k (p.world (a.original i.1.val.1))) (classPlankCenter family i)
      (classPlankSpeed family i) (classPlankMatrix family i) (p.test (a.original i.1.val.1))
      (classPlankAssignment family i) (classPlankIncidences family i) True) →
    (∀ i : ClassPlankLabel Sl family, |(classPlankMatrix family i).det| * (4 : ℝ) ^ p.T a.level ≤
      d.N k ^ (-(p.nw a.level + Ξ * d.L))) →
    0 < width → ∀ {rc U Kl : ℝ}, 0 ≤ rc → rc ≤ d.L → d.N k ^ α ≤ U →
    d.N k ^ α * OriginalSource.delta (d.N k) (p.r a.level + e *
        (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log (d.N k))) + width / 2 ≤
      U * OriginalSource.delta (d.N k) rc →
    ∀ (E : ClassPlankLabel Sl family → Set Incidence), (∀ i, MeasurableSet (E i)) →
    (∀ i, E i ⊆ classPlankIncidences family i) →
    ∀ (floor ceiling ρ εm : ℝ≥0∞), floor ≠ 0 → floor ≠ ⊤ → 0 ≤ Kl →
    ceiling / floor ≤ ENNReal.ofReal Kl → 2 * Kl ≤ d.N k ^ ε → εm ≤ 1 / 2 →
    (∀ i, ρ * ENNReal.ofReal (|(classPlankMatrix family i).det| *
      ((2 : ℝ) ^ p.T a.level)⁻¹) ≤ d.incidenceMeasure k (p.world (a.original i.1.val.1)) (E i)) →
    floor * (ENNReal.ofReal (16 * (1 + U ^ 2)) * ENNReal.ofReal (Real.pi * 2 ^ 2)) ≤ εm * ρ →
    (∀ i, ∀ z ∈ E i, d.g k (p.world (a.original i.1.val.1)) rc
      (gobs (d.B k (p.world (a.original i.1.val.1))) (gδ (d.N k) rc) z) ≤ ceiling) →
    ENNReal.ofReal (2 * d.N k ^ (-ε)) ≤ ∑ i, ENNReal.ofReal (d.ω k (p.world (a.original i.1.val.1))) *
      d.incidenceMeasure k (p.world (a.original i.1.val.1)) (E i) →
    ∀ Mi Di : ℕ, M' ≤ Mi → D' ≤ Di →
    OriginalSource.Width (d.N k) d.L (d.W k) (d.ω k) (d.ν k) (d.E k) (d.B k) m p.r p.T p.nw Ξ
      Mi Di τ := by
  obtain ⟨M', D', hM, hD, hwidth⟩ := OriginalSource.width_of_measurable_lists L hL Mν Dν M Dfmt
  refine ⟨M', D', hM, hD, fun τ hτ => ?_⟩
  obtain ⟨N₀, hN₀, hN⟩ := hwidth τ hτ
  refine ⟨N₀, hN₀, ?_⟩
  intro d S₀ η hd hdL k hNk htemp m Mp Dp p κ₁ δ₀ σp s hp a Ξ Mf Df α e H ha width D Sl family
    ε hε hετ hε8 hroom hcount hchart hdet hw rc U Kl hrc0 hrcL hU hfitU E hEm hEsub
    floor ceiling ρ εm hfloor0 hfloorTop hKl hcf hKlε hεm hmass hscale hcap htotal Mi Di hMi hDi
  classical
  subst hdL
  obtain ⟨lst, hlm, hlc, hlmass⟩ := actual_plank_lists hd hp ha family hw hrc0 hrcL hU hfitU E hEm
    hEsub floor ceiling ρ εm hfloor0 hfloorTop hKl hcf hmass hscale hcap
  let eq := Fintype.equivFin (ClassPlankLabel Sl family)
  let C₂ := Fintype.card (ClassPlankLabel Sl family)
  let wOf : ClassPlankLabel Sl family → Fin (d.W k) := fun i => p.world (a.original i.1.val.1)
  let γ₂ : Fin C₂ → Fin (d.W k) := fun b => wOf (eq.symm b)
  let j₂ : Fin C₂ → Fin (2 ^ p.T a.level) := fun b =>
    ⟨p.bin (a.original (eq.symm b).1.val.1), classPlank_bin_lt hp ha family _⟩
  let lst₂ : Fin (d.W k) → (EuclideanSpace ℝ (Fin 3) × ℤ) → Finset (Fin C₂) := fun w o =>
    (lst w o).map eq.toEmbedding
  have hfinT : (∑ i, ENNReal.ofReal (d.ω k (wOf i)) * d.incidenceMeasure k (wOf i) (E i)) ≠ ⊤ := by
    refine ENNReal.sum_ne_top.mpr fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    have := OriginalSource.isFiniteMeasure_incidenceMeasure hd (wOf i)
    exact measure_ne_top _ _
  have hhalf := half_le_of_le_add_mul hfinT hεm hlmass
  refine hN (d.N k) hNk (d.W k) (d.ω k) (d.ν k) (d.B k) (d.E k) htemp m p.r p.T p.nw Ξ a.level
    ha.1 hroom ε C₂ γ₂ j₂ (fun b => classPlankCenter family (eq.symm b))
    (fun b => classPlankSpeed family (eq.symm b)) (fun b => classPlankMatrix family (eq.symm b))
    (fun b => p.test (a.original (eq.symm b).1.val.1))
    (fun b => classPlankAssignment family (eq.symm b))
    (fun b => classPlankIncidences family (eq.symm b)) lst₂ hε hετ hε8 hcount ?_ ?_ ?_
    (fun b => hchart (eq.symm b)) (fun b => hdet (eq.symm b)) ?_ Mi Di hMi hDi
  · intro b b' hbb hw' hj'
    refine classPlankAssignment_disjoint ha family (eq.symm b) (eq.symm b')
      (fun h => hbb (eq.symm.injective h)) hw' ?_
    exact congrArg Fin.val hj'
  · intro w o
    simp only [lst₂, Finset.card_map]
    exact (hlc w o).trans hKlε
  · intro w b
    simp only [lst₂, Finset.mem_map_equiv]
    exact hlm w (eq.symm b)
  · calc ENNReal.ofReal (d.N k ^ (-ε))
        ≤ (∑ i, ENNReal.ofReal (d.ω k (wOf i)) * d.incidenceMeasure k (wOf i) (E i)) / 2 := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
          refine le_trans (le_of_eq ?_) htotal
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, mul_comm]
      _ ≤ ∑ i, ENNReal.ofReal (d.ω k (wOf i)) * d.incidenceMeasure k (wOf i)
            {z | z ∈ E i ∧ i ∈ lst (wOf i) (gobs (d.B k (wOf i)) (gδ (d.N k) d.L) z)} := hhalf
      _ ≤ ∑ i, ENNReal.ofReal (d.ω k (wOf i)) * ((d.ν k (wOf i)).prod volume)
            {z | z ∈ classPlankIncidences family i ∧
              eq i ∈ lst₂ (wOf i) (gobs (d.B k (wOf i)) (gδ (d.N k) d.L) z)} := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul' le_rfl ?_
          refine (Measure.restrict_le_self _).trans (measure_mono ?_)
          rintro z ⟨hz, hzl⟩
          refine ⟨hEsub i hz, ?_⟩
          simp only [lst₂, Finset.mem_map_equiv, Equiv.symm_apply_apply]
          exact hzl
      _ = ∑ b : Fin C₂, ENNReal.ofReal (d.ω k (γ₂ b)) * ((d.ν k (γ₂ b)).prod volume)
            {z | z ∈ classPlankIncidences family (eq.symm b) ∧
              b ∈ lst₂ (γ₂ b) (gobs (d.B k (γ₂ b)) (gδ (d.N k) d.L) z)} := by
          rw [← eq.sum_comp]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [γ₂, Equiv.symm_apply_apply]

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
