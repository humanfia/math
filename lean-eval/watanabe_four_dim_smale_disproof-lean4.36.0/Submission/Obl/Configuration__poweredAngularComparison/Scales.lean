import Submission.Obl.Configuration__poweredAngularComparison.ChartMeasure
import Submission.Lib.SectorCutoffIntegration

/-! Logarithmic cutoff scales in Cartesian coordinates and in the ordered gap charts. -/

namespace Submission.Obl.Configuration__poweredAngularComparison.GapSector

open Set Filter MeasureTheory
open Submission.Lib.TetrahedronIntegral Submission.Lib.GraphCutoffFlux
open scoped ContDiff Topology BigOperators

noncomputable section

abbrev Scale := Fin 6 ⊕ Fin 4

def edgeLeft : Fin 6 → Fin 4 := ![0,0,0,1,1,2]
def edgeRight : Fin 6 → Fin 4 := ![1,2,3,2,3,3]

def source : Scale → Fin 5 := Sum.elim (fun e ↦ (edgeLeft e).succ) (fun _ ↦ 0)
def target : Scale → Fin 5 := Sum.elim (fun e ↦ (edgeRight e).succ) Fin.succ

theorem source_ne_target (j : Scale) : source j ≠ target j := by
  cases j with
  | inl e => fin_cases e <;> decide
  | inr v => exact Fin.succ_ne_zero v |>.symm

def point (m : ℕ) (v : Fin 5) (x : Coords (m+16)) : E :=
  WithLp.toLp 2 fun d ↦ axis m x d v

@[simp] theorem point_zero (m : ℕ) (x : Coords (m+16)) : point m 0 x = 0 := rfl

theorem smooth_point (m : ℕ) (v : Fin 5) : ContDiff ℝ ∞ (point m v) := by
  apply (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro d
  cases v using Fin.cases with
  | zero => exact contDiff_const
  | succ i => exact contDiff_apply ℝ _ _

theorem point_chart (m : ℕ) (O : Order) (v : Fin 5) (x : Coords (m+16)) :
    point m v (chart m O x) = position O v (ratios m x) := by
  cases v using Fin.cases with
  | zero => simp
  | succ i => ext d; exact chart_spatial .. 

def chord (m : ℕ) (j : Scale) (x : Coords (m+16)) := point m (target j) x - point m (source j) x

theorem smooth_chord (m : ℕ) (j : Scale) : ContDiff ℝ ∞ (chord m j) :=
  (smooth_point m _).sub (smooth_point m _)

def hyp (a b : ℝ) := Real.sqrt (a ^ 2 + b ^ 2)

theorem hyp_pos {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : 0 < hyp a b := by
  apply Real.sqrt_pos.mpr
  rcases h with h | h
  · positivity
  · positivity

private theorem hyp_div {a b : ℝ} (hb : 0 < b) : hyp 1 (a/b) = hyp b a / b := by
  unfold hyp
  rw [show 1 ^ 2 + (a / b) ^ 2 = (b ^ 2 + a ^ 2) / b ^ 2 by field_simp,
    Real.sqrt_div (by positivity : 0 ≤ b ^ 2 + a ^ 2), Real.sqrt_sq hb.le]

/-- Each scale goes to zero at precisely the end to be cut off. On finite
vertices the inverse-radius scale is smooth even at the origin. -/
def scale (m : ℕ) (j : Scale) (x : Coords (m+16)) : ℝ :=
  let d := ‖chord m j x‖
  Sum.elim (fun _ ↦ d) (fun _ ↦ 1) j / hyp 1 d

def cutoffFactor (l : ℕ) (a : ℝ) : ℝ :=
  if 0 < a then Real.smoothTransition (l + Real.log a) else 0

def cutoff (m l : ℕ) (x : Coords (m+16)) : ℝ :=
  ∏ j : Scale, cutoffFactor l (scale m j x)

def peakIndex (O : Order) (j : Scale) := peak O (source j) (target j)

def upLevel (O : Order) (j : Scale) := segment (peakIndex O j) (O.rank none)
def downLevel (O : Order) (j : Scale) := segment (O.rank none) (peakIndex O j)
def edgeUnit (O : Order) (j : Scale) := unitVector O (source j) (target j)

def lengthNumerator (O : Order) (j : Scale) (s : Ratios) := upLevel O j s * ‖edgeUnit O j s‖
def hypotenuse (O : Order) (j : Scale) (s : Ratios) :=
  hyp (downLevel O j s) (lengthNumerator O j s)

theorem hypotenuse_pos (O : Order) (j : Scale) {s : Ratios} (hs : ∀ k, 0 ≤ s k) :
    0 < hypotenuse O j s := by
  apply hyp_pos
  rcases le_total (peakIndex O j) (O.rank none) with h | h
  · left; simp [downLevel, segment_empty h]
  · right
    simpa [lengthNumerator, upLevel, segment_empty h, edgeUnit] using unitVector_ne O (source_ne_target j) hs

def radialInterval (O : Order) (j : Scale) : Finset (Fin 16) :=
  j.elim (fun _ ↦ interval (peakIndex O j) (O.rank none)) (fun _ ↦ interval (O.rank none) (peakIndex O j))

def slots (m : ℕ) (O : Order) (j : Scale) : Finset (Fin (m+16)) :=
  (radialInterval O j).map (Fin.natAddEmb m)

def logRemainder (m : ℕ) (O : Order) (j : Scale) (x : Coords (m+16)) : ℝ :=
  let s := ratios m x
  Real.log ((j.elim (fun _ ↦ ‖edgeUnit O j s‖) (fun _ ↦ 1)) / hypotenuse O j s)

theorem smoothAt_logRemainder (m : ℕ) (O : Order) (j : Scale) {x : Coords (m+16)}
    (hx : ∀ k, 0 ≤ ratios m x k) : ContDiffAt ℝ ∞ (logRemainder m O j) x := by
  let s := ratios m x
  have hu := unitVector_ne O (source_ne_target j) hx
  have hnorm := (contDiffAt_norm (n := ∞) ℝ hu).comp s (smooth_unitVector O _ _).contDiffAt
  have hb := (smooth_segment (O.rank none) (peakIndex O j)).contDiffAt (x := s) (𝕜 := ℝ)
  have ha := ((smooth_segment (peakIndex O j) (O.rank none)).contDiffAt.mul hnorm)
  have hc : ContDiffAt ℝ ∞ (hypotenuse O j) s :=
    ((hb.pow 2).add (ha.pow 2)).sqrt (Real.sqrt_pos.mp (hypotenuse_pos O j hx)).ne'
  have hd := (hypotenuse_pos O j hx).ne'
  suffices h : ContDiffAt ℝ ∞ (fun y : Ratios ↦ Real.log ((j.elim (fun _ ↦ ‖edgeUnit O j y‖)
      (fun _ ↦ 1)) / hypotenuse O j y)) s by exact h.comp (g := fun y : Ratios ↦ Real.log ((j.elim (fun _ ↦ ‖edgeUnit O j y‖)
      (fun _ ↦ (1 : ℝ))) / hypotenuse O j y)) x (smooth_ratios m).contDiffAt
  cases j with
  | inl e => exact (hnorm.div hc hd).log (div_ne_zero (norm_ne_zero_iff.mpr hu) hd)
  | inr v => exact (contDiffAt_const.div hc hd).log (div_ne_zero one_ne_zero hd)

theorem norm_chord_chart (m : ℕ) (O : Order) (j : Scale) {x : Coords (m+16)} (hx : ∀ i, 0 < ratios m x i) :
    ‖chord m j (chart m O x)‖ = lengthNumerator O j (ratios m x) / downLevel O j (ratios m x) := by
  rw [chord, point_chart, point_chart, position_sub O _ _ hx, norm_smul,
    Real.norm_of_nonneg (level_pos hx _ _).le]
  change (_ / _) * _ = _ * _ / _
  simp only [upLevel, downLevel, edgeUnit, peakIndex]
  ring

theorem chord_chart_ne (m : ℕ) (O : Order) (j : Scale) {x : Coords (m+16)} (hx : ∀ i, 0 < ratios m x i) :
    chord m j (chart m O x) ≠ 0 := by
  rw [chord, point_chart, point_chart, position_sub O _ _ hx]
  exact smul_ne_zero (level_pos hx _ _).ne' (unitVector_ne O (source_ne_target j) (fun i ↦ (hx i).le))

theorem scale_chart (m : ℕ) (O : Order) (j : Scale) {x : Coords (m+16)} (hx : ∀ i, 0 < ratios m x i) :
    scale m j (chart m O x) =
      (∏ i ∈ radialInterval O j, ratios m x i) *
        (j.elim (fun _ ↦ ‖edgeUnit O j (ratios m x)‖) (fun _ ↦ 1) / hypotenuse O j (ratios m x)) := by
  let s := ratios m x
  have h : 0 < downLevel O j s := segment_pos hx _ _
  have hd : downLevel O j s ≠ 0 := h.ne'
  have hc := (hypotenuse_pos O j (fun i ↦ (hx i).le)).ne'
  unfold scale
  dsimp only
  rw [norm_chord_chart m O j hx, hyp_div h]
  change j.elim (fun _ ↦ lengthNumerator O j s / downLevel O j s) (fun _ ↦ 1) /
    (hypotenuse O j s / downLevel O j s) = _
  cases j with
  | inl e =>
    change (_ / _) / (_ / _) = upLevel O _ s * (_ / _)
    unfold lengthNumerator
    dsimp only [s, Sum.elim_inl, Sum.elim_inr] at *
    field_simp [hd, hc]
  | inr v =>
    change 1 / (_ / _) = downLevel O _ s * (1 / _)
    dsimp only [s, Sum.elim_inl, Sum.elim_inr] at *
    field_simp [hd, hc]

theorem sectorLog_chart (m : ℕ) (O : Order) (j : Scale) {x : Coords (m+16)} (hx : ∀ i, 0 < ratios m x i) :
    sectorLog (slots m O j) (logRemainder m O j) x = Real.log (scale m j (chart m O x)) := by
  rw [scale_chart m O j hx]
  have hp := Finset.prod_pos (s := radialInterval O j) (fun k _ ↦ hx k)
  have hq : (j.elim (fun _ ↦ ‖edgeUnit O j (ratios m x)‖) (fun _ ↦ (1 : ℝ))) ≠ 0 := by
    cases j with
    | inl e => exact norm_ne_zero_iff.mpr (unitVector_ne O (source_ne_target _) fun k ↦ (hx k).le)
    | inr v => exact one_ne_zero
  rw [Real.log_mul hp.ne' (div_ne_zero hq (hypotenuse_pos O j (fun k ↦ (hx k).le)).ne')]
  simp only [slots, sectorLog, Finset.sum_map, Real.log_prod (fun k _ ↦ (hx k).ne'), logRemainder]
  exact add_comm _ _

theorem cutoff_chart (m l : ℕ) (O : Order) : EqOn
    (fun x ↦ ∏ j : Scale, logCut l (slots m O j) (logRemainder m O j) x)
    (cutoff m l ∘ chart m O) (box m) := by
  intro x hx
  have hp (k) := ((mem_box.mp hx).2 k).1
  change (∏ j : Scale, logCut l (slots m O j) (logRemainder m O j) x) = ∏ j : Scale, cutoffFactor l (scale m j (chart m O x))
  apply Finset.prod_congr rfl
  intro j _
  have hn := norm_pos_iff.mpr (chord_chart_ne m O j hp)
  have hd : 0 < scale m j (chart m O x) := by
    apply div_pos _ (hyp_pos (Or.inl one_ne_zero))
    cases j with
    | inl e => exact hn
    | inr v => exact zero_lt_one
  simp only [logCut, sectorLog_chart m O j hp, cutoffFactor, hd, ite_true]

def regular (m : ℕ) (x : Coords (m+16)) := ∀ e : Fin 6, chord m (.inl e) x ≠ 0

theorem regular_chart (m : ℕ) (O : Order) {x : Coords (m+16)} (hx : ∀ i, 0 < ratios m x i) :
    regular m (chart m O x) := fun _ ↦ chord_chart_ne m O _ hx

theorem scale_pos {m : ℕ} {x : Coords (m+16)} (hx : regular m x) (j : Scale) :
    0 < scale m j x := by
  apply div_pos _ (hyp_pos (Or.inl one_ne_zero))
  cases j with
  | inl e => exact norm_pos_iff.mpr (hx e)
  | inr _ => exact zero_lt_one

theorem continuous_scale (m : ℕ) (j : Scale) : Continuous (scale m j) := by
  have h := (smooth_chord m j).continuous.norm
  have hd : Continuous (fun x ↦ hyp 1 (‖chord m j x‖)) :=
    Real.continuous_sqrt.comp (continuous_const.add (h.pow 2))
  apply Continuous.div _ hd (fun _ ↦ (hyp_pos (Or.inl one_ne_zero)).ne')
  cases j with
  | inl e => exact h
  | inr _ => exact continuous_const

theorem smoothAt_scale {m : ℕ} {x : Coords (m+16)} (hx : regular m x) (j : Scale) :
    ContDiffAt ℝ ∞ (scale m j) x := by
  have h := smooth_chord m j
  have hd : ContDiffAt ℝ ∞ (fun y ↦ hyp 1 (‖chord m j y‖)) x :=
    (contDiffAt_const.add (h.contDiffAt.norm_sq ℝ)).sqrt (by positivity)
  apply ContDiffAt.div _ hd (hyp_pos (Or.inl one_ne_zero)).ne'
  cases j with
  | inl e => exact (contDiffAt_norm ℝ (hx e)).comp x h.contDiffAt
  | inr _ => exact contDiffAt_const

theorem cutoffFactor_zero (l : ℕ) {a : ℝ} (ha : a < Real.exp (-(l : ℝ))) : cutoffFactor l a = 0 := by
  unfold cutoffFactor
  split_ifs with h
  · have := (Real.log_lt_iff_lt_exp h).mpr ha
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · rfl

theorem smooth_cutoffFactor (l : ℕ) : ContDiff ℝ ∞ (cutoffFactor l) := by
  rw [contDiff_iff_contDiffAt]
  intro a
  by_cases ha : 0 < a
  · have h : cutoffFactor l =ᶠ[𝓝 a] fun y ↦ Real.smoothTransition (l + Real.log y) :=
      (lt_mem_nhds ha).mono fun y hy ↦ ite_eq_left hy
    exact (Real.smoothTransition.contDiffAt.comp a
      (contDiffAt_const.add (Real.contDiffAt_log.mpr ha.ne'))).congr_of_eventuallyEq h
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      ((gt_mem_nhds ((le_of_not_gt ha).trans_lt (Real.exp_pos _))).mono fun _ hy ↦ cutoffFactor_zero l hy)

private theorem prod_cutoff_zero_near {n : ℕ} (l : ℕ) (f : Scale → Coords n → ℝ)
    (j : Scale) {x : Coords n} (hf : ContinuousAt (f j) x) (hh : f j x = 0) :
    (fun y ↦ ∏ k, cutoffFactor l (f k y)) =ᶠ[𝓝 x] 0 := by
  have hlt : f j x < Real.exp (-(l:ℝ)) := by rw [hh]; exact Real.exp_pos _
  apply (hf.eventually_lt (g := fun _ ↦ Real.exp (-(l:ℝ))) continuousAt_const hlt).mono
  intro y hy
  exact Finset.prod_eq_zero (f := fun k ↦ cutoffFactor l (f k y)) (Finset.mem_univ j) (cutoffFactor_zero l hy)

theorem cutoff_zero_near {m : ℕ} (l : ℕ) {x : Coords (m+16)} (hx : ¬regular m x) :
    cutoff m l =ᶠ[𝓝 x] 0 := by
  obtain ⟨e,he⟩ : ∃ e : Fin 6, chord m (.inl e) x = 0 := by simpa only [regular, not_forall, not_ne_iff] using hx
  apply prod_cutoff_zero_near l (scale m) (.inl e) (continuous_scale m _).continuousAt
  change ‖chord m (.inl e) x‖ / hyp 1 ‖chord m (.inl e) x‖ = 0
  rw [he, norm_zero, zero_div]

theorem smooth_cutoff (m l : ℕ) : ContDiff ℝ ∞ (cutoff m l) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : regular m x
  · exact contDiffAt_prod (f := fun j y ↦ cutoffFactor l (scale m j y)) (fun j _ ↦ (smooth_cutoffFactor l).contDiffAt.comp x (smoothAt_scale hx j))
  · exact contDiffAt_const.congr_of_eventuallyEq (cutoff_zero_near l hx)

theorem cutoff_zero_far {m : ℕ} (l : ℕ) {x : Coords (m+16)} {i : Fin 16}
    (hx : Real.exp l < |ratios m x i|) : cutoff m l x = 0 := by
  obtain ⟨⟨v,d⟩,rfl⟩ := (finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).surjective i
  let P := point m v.succ x
  have hcoord : |ratios m x (finProdFinEquiv (v,d))| ≤ ‖P‖ :=
    PiLp.norm_apply_le (p := 2) P d
  have hlen : chord m (.inr v) x = P := by simp [chord, source, target, P]
  have hl : Real.exp l < hyp 1 ‖P‖ := by
    apply (hx.trans_le hcoord).trans_le
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by linarith)
  apply Finset.prod_eq_zero (Finset.mem_univ (.inr v))
  apply cutoffFactor_zero
  rw [scale, hlen, Real.exp_neg]
  simpa only [Sum.elim_inr, one_div] using one_div_lt_one_div_of_lt (Real.exp_pos _) hl

end
end Submission.Obl.Configuration__poweredAngularComparison.GapSector
