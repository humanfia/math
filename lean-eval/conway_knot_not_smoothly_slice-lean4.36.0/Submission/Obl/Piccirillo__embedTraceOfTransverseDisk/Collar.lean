import Submission.Lib.TraceGluing
import Submission.Lib.SliceHandle

namespace Submission.Obl.Piccirillo__embedTraceOfTransverseDisk

open Submission.Lib.KnotTrace LeanEval.KnotTheory Set Filter Function Topology

noncomputable section

section

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Smoothness and full column rank at a point. -/
def ImmersionAt (f : E → F) (x : E) : Prop :=
  ContDiffAt ℝ (⊤ : ℕ∞) f x ∧ Injective (fderiv ℝ f x)

theorem ImmersionAt.comp {f : E → F} {g : F → G} {x : E}
    (hg : ImmersionAt g (f x)) (hf : ImmersionAt f x) : ImmersionAt (g ∘ f) x := by
  refine ⟨hg.1.comp x hf.1, ?_⟩
  rw [fderiv_comp _ (hg.1.differentiableAt (by decide)) (hf.1.differentiableAt (by decide))]
  exact hg.2.comp hf.2

theorem ImmersionAt.congr {f g : E → F} {x : E} (hf : ImmersionAt f x) (he : g =ᶠ[𝓝 x] f) :
    ImmersionAt g x := by
  exact ⟨hf.1.congr_of_eventuallyEq he, he.fderiv_eq (𝕜 := ℝ) ▸ hf.2⟩

theorem immersionAt_of_leftInverse {f : E → F} {g : F → E} {x : E}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) (hg : DifferentiableAt ℝ g (f x))
    (hgf : LeftInverse g f) : ImmersionAt f x := by
  have hder := fderiv_comp x hg (hf.differentiableAt (by decide))
  rw [hgf.comp_eq_id, fderiv_id] at hder
  have hi : Injective ((fderiv ℝ g (f x)).comp (fderiv ℝ f x)) :=
    hder ▸ injective_id
  exact ⟨hf, fun _ _ he => hi (congrArg (fderiv ℝ g (f x)) he)⟩

end

theorem radius_continuous : Continuous radius := by unfold radius; fun_prop

theorem sq_radius (p : Plane) : radius p ^ 2 = p.1 ^ 2 + p.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem radius_smul {c : ℝ} (hc : 0 ≤ c) (p : Plane) : radius (c • p) = c * radius p := by
  change Real.sqrt ((c * p.1)^2 + (c * p.2)^2) = c * radius p
  rw [mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  rfl

theorem mem_disk2_radius {p : Plane} : p ∈ disk2 ↔ radius p ≤ 1 := by
  change p.1^2 + p.2^2 ≤ 1 ↔ radius p ≤ 1
  have hn : 0 ≤ radius p := Real.sqrt_nonneg _
  constructor <;> intro h <;> nlinarith [sq_radius p]

theorem mem_circle1_radius {p : Plane} : p ∈ circle1 ↔ radius p = 1 := by
  change p.1^2 + p.2^2 = 1 ↔ radius p = 1
  have hn : 0 ≤ radius p := Real.sqrt_nonneg _
  constructor <;> intro h <;> nlinarith [sq_radius p]

theorem norm_le_radius (p : Plane) : ‖p‖ ≤ radius p := by
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  have hn : 0 ≤ radius p := Real.sqrt_nonneg _
  constructor <;> apply abs_le.mpr <;> constructor <;>
    nlinarith only [sq_radius p, sq_nonneg p.1, sq_nonneg p.2, hn]

theorem radius_smooth {p : Plane} (hp : 0 < radius p) : ContDiffAt ℝ (⊤ : ℕ∞) radius p := by
  exact (Real.contDiffAt_sqrt (Real.sqrt_pos.mp hp).ne').comp p
    (show ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Plane => q.1^2 + q.2^2) p by fun_prop)

/-- Enlarge a collared thin handle to the entire prescribed open handle.
The inner piece sits above height one third. Below it a long product collar
expands the fibers, attaining their given size before the attaching overlap. -/
theorem exists_handle_of_thin_collar {J : Knot} {tube : Plane × Plane → R3}
    (hz : IsZeroFraming J tube) {A : Plane × Plane → FourSpace} {ε : ℝ} (hε : 0 < ε)
    (hi : InjOn A (disk2 ×ˢ Metric.ball 0 ε))
    (hA : ∀ z ∈ disk2 ×ˢ Metric.ball 0 ε, ImmersionAt A z ∧ 0 ≤ (A z).2)
    (hboundary : ∀ p ∈ circle1, ∀ w ∈ Metric.ball 0 ε,
      A =ᶠ[𝓝 (p,w)] attach tube) :
    ∃ H : Plane × Plane → FourSpace, ContDiffOn ℝ (⊤ : ℕ∞) H twoHandle ∧ InjOn H twoHandle ∧
      (∀ p ∈ twoHandle, Injective (fderiv ℝ H p)) ∧
      ∀ a ∈ zeroHandle, ∀ p ∈ twoHandle, a = H p ↔ p ∈ overlap ∧ a = attach tube p := by
  let c := min 1 (ε / 2)
  have hc : 0 < c := lt_min zero_lt_one (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcε : c < ε := (min_le_right _ _).trans_lt (by linarith)
  let w (r : ℝ) := c + (1-c) * Real.smoothTransition (4*r-3)
  have wpos (r : ℝ) : 0 < w r := add_pos_of_pos_of_nonneg hc
    (mul_nonneg (sub_nonneg.mpr hc1) (Real.smoothTransition.nonneg _))
  have wle (r : ℝ) : w r ≤ 1 := by
    dsimp [w]
    linarith [mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one (4*r-3)) (sub_nonneg.mpr hc1)]
  have win (r : ℝ) (hr : r ≤ 3/4) : w r = c := by
    simp [w, Real.smoothTransition.zero_of_nonpos (show 4*r-3 ≤ 0 by linarith)]
  have wout (r : ℝ) (hr : 1 ≤ r) : w r = 1 := by
    simp [w, Real.smoothTransition.one_of_one_le (show 1 ≤ 4*r-3 by linarith)]
  have ws : ContDiff ℝ (⊤ : ℕ∞) w := contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (by fun_prop)))
  let rad (z : Plane × Plane) := radius z.1
  have radC : Continuous rad := radius_continuous.comp continuous_fst
  let scale (z : Plane × Plane) : Plane × Plane := ((3/2 : ℝ) • z.1, c • z.2)
  let unscale (z : Plane × Plane) : Plane × Plane := ((2/3 : ℝ) • z.1, c⁻¹ • z.2)
  have scaleL : LeftInverse unscale scale := by
    intro z
    simp [scale, unscale, smul_smul, hc.ne']
  have scaleS : ContDiff ℝ (⊤ : ℕ∞) scale := by dsimp [scale]; fun_prop
  have scaleI (z) : ImmersionAt scale z := immersionAt_of_leftInverse scaleS.contDiffAt
    (g := unscale) (by dsimp [unscale]; fun_prop) scaleL
  let liftH (a : FourSpace) : FourSpace := (a.1, (1 + 2 * a.2)/3)
  let lowerH (a : FourSpace) : FourSpace := (a.1, (3 * a.2 - 1)/2)
  have liftL : LeftInverse lowerH liftH := by intro a; dsimp [lowerH,liftH]; congr 1; ring
  have liftI (a) : ImmersionAt liftH a := immersionAt_of_leftInverse
    (by dsimp [liftH]; fun_prop) (g := lowerH) (by dsimp [lowerH]; fun_prop) liftL
  let W (z : Plane × Plane) : Plane × Plane := (z.1, w (rad z) • z.2)
  let Wi (z : Plane × Plane) : Plane × Plane := (z.1, (w (rad z))⁻¹ • z.2)
  have WL : LeftInverse Wi W := by intro z; simp [W, Wi, rad, smul_smul, (wpos _).ne']
  have WI {z : Plane × Plane} (h : 0 < rad z) : ImmersionAt W z := by
    have sm := ws.contDiffAt.comp z ((radius_smooth h).comp z contDiffAt_fst)
    refine immersionAt_of_leftInverse (contDiffAt_fst.prodMk (sm.smul contDiffAt_snd))
      (g := Wi) ?_ WL
    have sm' := ws.contDiffAt.comp (W z) ((radius_smooth (p := (W z).1) h).comp (W z) contDiffAt_fst)
    exact (contDiffAt_fst.prodMk ((sm'.inv (wpos _).ne').smul contDiffAt_snd)).differentiableAt
      (by decide)
  let I := liftH ∘ A ∘ scale
  let O := attach tube ∘ W
  let H (p : Plane × Plane) := if rad p ≤ 2/3 then I p else O p
  let collar : Set (Plane × Plane) := {p | 1/2 < radius p.1 ∧ radius p.1 < 2 ∧ radius p.2 < 2}
  have collarOpen : IsOpen collar := by
    change IsOpen ({z | 1/2 < rad z} ∩ ({z | rad z < 2} ∩ {z | radius z.2 < 2}))
    exact (isOpen_lt continuous_const radC).inter ((isOpen_lt radC continuous_const).inter
      (isOpen_lt (radius_continuous.comp continuous_snd) continuous_const))
  obtain ⟨os, oi, orank, _⟩ := hz
  have Wmem {z : Plane × Plane} (h : z ∈ twoHandle) (hr : 1/2 < rad z) : W z ∈ collar := by
    refine ⟨hr, h.1, ?_⟩
    change radius (w (rad z) • z.2) < 2
    rw [radius_smul (wpos _).le]
    calc _ ≤ 1 * radius z.2 := mul_le_mul_of_nonneg_right (wle _) (Real.sqrt_nonneg _)
         _ < 2 := by rw [one_mul]; exact h.2.trans (by norm_num)
  have innerMem {z : Plane × Plane} (hz : z ∈ twoHandle) (hr : rad z ≤ 2/3) :
      scale z ∈ disk2 ×ˢ Metric.ball 0 ε := by
    constructor
    · apply mem_disk2_radius.mpr
      change radius ((3/2 : ℝ) • z.1) ≤ 1
      rw [radius_smul (by norm_num)]
      change radius z.1 ≤ _ at hr
      linarith
    · rw [Metric.mem_ball, dist_zero_right]
      change ‖c • z.2‖ < ε
      rw [norm_smul, Real.norm_of_nonneg hc.le]
      exact (mul_lt_of_lt_one_right hc ((norm_le_radius _).trans_lt hz.2)).trans hcε
  have Ireg {z} (hz : z ∈ twoHandle) (hr : rad z ≤ 2/3) : ImmersionAt I z :=
    (liftI _).comp (((hA _ (innerMem hz hr)).1).comp (scaleI z))
  have Oreg {z} (hz : z ∈ twoHandle) (hr : 1/2 < rad z) : ImmersionAt O z :=
    ImmersionAt.comp ⟨os.contDiffAt (collarOpen.mem_nhds (Wmem hz hr)), orank _ (Wmem hz hr)⟩
      (WI (lt_trans (by norm_num) hr))
  have collarId (p : Plane × Plane) (hp : rad p ≤ 3/4) :
      liftH (attach tube (scale p)) = O p := by
    change (tube ((radius ((3/2 : ℝ) • p.1))⁻¹ • ((3/2 : ℝ) • p.1), c • p.2),
      (1 + 2 * (1 - radius ((3/2 : ℝ) • p.1)))/3) =
      (tube ((rad p)⁻¹ • p.1,w (rad p) • p.2),1-rad p)
    rw [radius_smul (by norm_num), win _ hp, smul_smul, mul_inv_rev]
    norm_num [rad, mul_assoc]
    ring
  have Hreg (p) (hp : p ∈ twoHandle) : ImmersionAt H p := by
    rcases lt_trichotomy (rad p) (2/3) with hl | he | hg
    · apply (Ireg hp hl.le).congr
      filter_upwards [radC.continuousAt.eventually_lt_const hl] with y hy
      simp [H, hy.le]
    · have hcirc : (scale p).1 ∈ circle1 := by
        apply mem_circle1_radius.mpr
        change radius ((3/2 : ℝ) • p.1) = 1
        rw [radius_smul (by norm_num), ← show rad p = radius p.1 from rfl, he]
        norm_num
      have eqA := (hboundary _ hcirc _ (innerMem hp he.le).2).comp_tendsto
        (scaleS.continuous.continuousAt (x := p))
      apply (Oreg hp (by rw [he]; norm_num)).congr
      filter_upwards [eqA, radC.continuousAt.eventually_lt_const (show rad p < 3/4 by linarith)] with y hy hy'
      by_cases hi : rad y ≤ 2/3
      · change (if rad y ≤ 2/3 then I y else O y) = _
        rw [ite_eq_left hi]
        exact (congrArg liftH hy).trans (collarId y hy'.le)
      · simp [H, hi]
    · apply (Oreg hp (by linarith)).congr
      filter_upwards [radC.continuousAt.eventually_const_lt hg] with y hy
      simp [H, hy.not_ge]
  have Iheight {p} (hp : p ∈ twoHandle) (hr : rad p ≤ 2/3) : 1/3 ≤ (I p).2 := by
    change 1/3 ≤ (1 + 2 * (A (scale p)).2) / 3
    linarith [(hA _ (innerMem hp hr)).2]
  have Oheight (p) : (O p).2 = 1-rad p := rfl
  refine ⟨H, fun p hp => (Hreg p hp).1.contDiffWithinAt, ?_, fun p hp => (Hreg p hp).2, ?_⟩
  · intro p hp q hq e
    by_cases h₁ : rad p ≤ 2/3 <;> by_cases h₂ : rad q ≤ 2/3
    · simp only [H, ite_eq_left h₁, ite_eq_left h₂] at e
      exact scaleL.injective (hi (innerMem hp h₁) (innerMem hq h₂) (liftL.injective e))
    · simp only [H, ite_eq_left h₁, ite_eq_right h₂] at e
      linarith [Iheight hp h₁, congrArg Prod.snd e, Oheight q]
    · simp only [H, ite_eq_right h₁, ite_eq_left h₂] at e
      linarith [Iheight hq h₂, congrArg Prod.snd e, Oheight p]
    · simp only [H, ite_eq_right h₁, ite_eq_right h₂] at e
      exact WL.injective (oi (Wmem hp (by linarith)) (Wmem hq (by linarith)) e)
  · intro a ha p hp
    have ha' : a.2 < 0 := ha
    have hover (hr : 1 < rad p) : H p = attach tube p := by
      have hfalse : ¬ rad p ≤ 2/3 := by linarith
      simp [H,hfalse,O,W,wout _ hr.le]
    constructor
    · intro e
      have neg : (H p).2 < 0 := e ▸ ha'
      have hr : 1 < rad p := by
        by_cases hi : rad p ≤ 2/3
        · simp only [H, ite_eq_left hi] at neg
          linarith [Iheight hp hi]
        · simp only [H, ite_eq_right hi, Oheight] at neg
          linarith
      exact ⟨⟨hp,hr⟩,e.trans (hover hr)⟩
    · rintro ⟨ho,rfl⟩
      exact (hover ho.2).symm

end

end Submission.Obl.Piccirillo__embedTraceOfTransverseDisk
