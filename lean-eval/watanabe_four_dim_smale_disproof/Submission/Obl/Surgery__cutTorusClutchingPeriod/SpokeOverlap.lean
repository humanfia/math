import Submission.Obl.Surgery__cutTorusClutchingPeriod.RadialCylinder
import Submission.Obl.Surgery__cutTorusClutchingPeriod.SpokeIntegral

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Spoke

open Submission.Lib TetrahedronIntegral TetrahedronTorus NormedSpace Set Filter Topology
open Submission.Obl.Configuration__existsClutchingPropagator
open scoped ContDiff

noncomputable section

def panel (b : Bool) : Base → Base := if b then high else low

theorem smooth_panel (b : Bool) : ContDiff ℝ ∞ (panel b) := by
  cases b
  · exact smooth_low
  · exact smooth_high

theorem panel_mem (b : Bool) (q : Base) : panel b q ∈ square := by
  cases b
  · exact low_mem _
  · exact high_mem _

def valid (b : Bool) (q : Base) : Prop := if b then 3/8 < q.1 else q.1 < 5/8

theorem open_valid (b : Bool) : IsOpen {q : Base | valid b q} := by
  cases b
  · exact isOpen_lt continuous_fst continuous_const
  · exact isOpen_lt continuous_const continuous_fst

theorem exists_valid (q : Base) : ∃ b, valid b q := by
  by_cases h : 3/8 < q.1
  · exact ⟨true,h⟩
  · exact ⟨false,show q.1 < 5/8 by linarith⟩

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

def blend (q : Base) (u v : W) : W := (1-mix q.1) • u + mix q.1 • v

theorem blend_eq {b : Bool} {q : Base} (hv : valid b q) {u v : W}
    (h : 1/4 < q.1 → q.1 < 3/4 → u = v) :
    blend q u v = if b then v else u := by
  have hs (e : u = v) : blend q u v = v := by
    rw [blend,e,← add_smul]
    module
  cases b with
  | false =>
    change q.1 < 5/8 at hv
    by_cases h₀ : q.1 ≤ 3/8
    · simp [blend,mix_zero h₀]
    · have eq := h (by linarith) (by linarith)
      exact (hs eq).trans eq.symm
  | true =>
    change 3/8 < q.1 at hv
    by_cases h₁ : 5/8 ≤ q.1
    · simp [blend,mix_one h₁]
    · exact hs (h (by linarith) (by linarith))

theorem overlap {q : Base} (hl : 1/4 < q.1) (hr : q.1 < 3/4) :
    high =ᶠ[𝓝 q] low ∨
    high =ᶠ[𝓝 q] (fun w ↦ low w + (0,1)) ∨
    (low =ᶠ[𝓝 q] fun _ ↦ (0,0)) ∧ high =ᶠ[𝓝 q] (fun w ↦ (0,angle w.2)) := by
  have hb : ∀ᶠ w : Base in 𝓝 q, down w.1 = 0 ∧ up w.1 = 0 := by
    filter_upwards [continuous_fst.continuousAt.eventually_const_lt hl,
      continuous_fst.continuousAt.eventually_lt_const hr] with w h₁ h₂ using
      ⟨down_zero h₁.le,up_zero h₂.le⟩
  by_cases h₀ : q.2 < 3/8
  · left
    filter_upwards [hb,continuous_snd.continuousAt.eventually_lt_const h₀] with w hw ht
    simp [low,high,radius,hw.1,hw.2,angle_zero ht.le]
  by_cases h₁ : 5/8 < q.2
  · right; left
    filter_upwards [hb,continuous_snd.continuousAt.eventually_const_lt h₁] with w hw ht
    simp [low,high,radius,hw.1,hw.2,angle_one ht.le]
  right; right
  have ht : ∀ᶠ w : Base in 𝓝 q, pulse w.2 = 1 := by
    filter_upwards [continuous_snd.continuousAt.eventually_const_lt (show 1/4 < q.2 by linarith),
      continuous_snd.continuousAt.eventually_lt_const (show q.2 < 3/4 by linarith)] with w h₁ h₂ using
      pulse_center h₁.le h₂.le
  constructor <;> filter_upwards [hb,ht] with w hw hp <;> simp [low,high,radius,hw.1,hw.2,hp]

variable {Y Z : Type*}

theorem value_overlap {v : Base × Y → Z} (hp : ∀ s x, Function.Periodic (fun t ↦ v ((s,t),x)) 1)
    (hc : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, v ((0,t),x) = v ((0,0),x)) {q : Base} (x : Y)
    (hl : 1/4 < q.1) (hr : q.1 < 3/4) : v (low q,x) = v (high q,x) := by
  rcases overlap hl hr with h|h|⟨h₁,h₂⟩
  · rw [h.self_of_nhds]
  · rw [h.self_of_nhds]
    simpa [low] using (hp (radius down q) x 0).symm
  · rw [h₁.self_of_nhds,h₂.self_of_nhds]
    exact (hc _ (angle_mem _) x).symm

theorem pull_shift {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (η : ThreeForm Y) (f : X → Y) (a : Y)
    (hp : ∀ y, η (y+a) = η y) (x : X) :
    pull (fun y ↦ f y+a) η x = pull f η x := by
  rw [pull,pull,hp,fderiv_add_const]

def sideInsert (a : ℝ) (z : ℝ × E × E) : PairChart := ((a,z.1),z.2)
def timeAt (f : Base → ℝ) (z : PairChart) : ℝ × E × E := (f z.1,z.2)
def diff : PairChart → E := fun z ↦ z.2.2-z.2.1

theorem smooth_sideInsert (a : ℝ) : ContDiff ℝ ∞ (sideInsert a) := by unfold sideInsert; fun_prop
theorem smooth_timeAt {f : Base → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (timeAt f) :=
  (hf.comp contDiff_fst).prodMk contDiff_snd

variable {T : CutTorus} (D : RadialCylinder T)

theorem trace_center {f : Base → ℝ} (hf : ContDiff ℝ ∞ f) {z : PairChart}
    (ht : f z.1 ∈ Icc 0 1) (hd : z.2.1 ≠ z.2.2) :
    pull (liftBase (fun q ↦ (0,f q))) (interior D.form) z =
      pull diff DiskAngular.normalizedAngular z := by
  let g (w : ℝ × E × E) := w.2.2-w.2.1
  have hg : ContDiff ℝ ∞ g := by dsimp [g]; fun_prop
  have h := D.center (timeAt f z) ht hd
  have d := (smooth_timeAt hf).differentiable (by simp) z
  exact (pull_compose (interior D.form) d ((smooth_sideInsert 0).differentiable (by simp) _)).symm.trans
    ((pull_eq_at (timeAt f) (β := pull g DiskAngular.normalizedAngular) h).trans
      (pull_compose _ d (hg.differentiable (by simp) _)))

theorem interior_periodic (z : PairChart) :
    interior D.form (z+(((0,1),0):PairChart)) = interior D.form z := by
  have he : ∀ w : PairChart, pairPolar (w+(((0,1),0):PairChart)) =
      pairPolar w + (((0,1),0):PolarChart) := by
    intro w
    simp [pairPolar,Prod.mk_add_mk]
  have hv : ∀ y : PolarChart, D.form (y+(((0,1),0):PolarChart)) = D.form y := by
    rintro ⟨⟨s,t⟩,v⟩
    simpa [Prod.mk_add_mk] using D.periodic_form s v.1 v.2.1 v.2.2 t
  have hd' := congrArg (fun F : PairChart → PolarChart ↦ fderiv ℝ F z) (funext he)
  rw [fderiv_comp_add_right,fderiv_add_const] at hd'
  change pull pairPolar D.form _ = pull pairPolar D.form z
  simp only [pull,he,hv,hd']

theorem lift_germ [TopologicalSpace Y] {h g : Base → Base} {z : Base × Y}
    (he : h =ᶠ[𝓝 z.1] g) : liftBase h =ᶠ[𝓝 z] (liftBase g : Base × Y → Base × Y) := by
  filter_upwards [he.comp_tendsto (continuous_fst.continuousAt (x := z))] with w hw
  exact Prod.ext hw rfl

theorem pull_base_germ {h g : Base → Base} {z : PairChart}
    (he : h =ᶠ[𝓝 z.1] g) (η : ThreeForm PairChart) :
    pull (liftBase h) η z = pull (liftBase g) η z := by
  have h := lift_germ (z := z) he
  simp only [pull,h.self_of_nhds,h.fderiv_eq]

theorem pair_overlap {z : PairChart} (hl : 1/4 < z.1.1) (hr : z.1.1 < 3/4)
    (hd : z.2.1 ≠ z.2.2) :
    pull (liftBase low) (interior D.form) z = pull (liftBase high) (interior D.form) z := by
  rcases overlap hl hr with h|h|⟨h₁,h₂⟩
  · exact (pull_base_germ h _).symm
  · rw [pull_base_germ h]
    have he : (liftBase (fun q ↦ low q+(0,1)) : PairChart → PairChart) =
        fun w ↦ liftBase low w + (((0,1),0):PairChart) := by funext w; simp [liftBase]
    rw [he,pull_shift _ _ _ (interior_periodic D)]
  · rw [pull_base_germ h₁, pull_base_germ h₂,
      trace_center D (f := fun _ ↦ 0) contDiff_const (left_mem_Icc.mpr zero_le_one) hd,
      trace_center D (f := fun q ↦ angle q.2) (smooth_angle.comp contDiff_snd) (angle_mem _) hd]

end
end Submission.Obl.Surgery__cutTorusClutchingPeriod.Spoke
