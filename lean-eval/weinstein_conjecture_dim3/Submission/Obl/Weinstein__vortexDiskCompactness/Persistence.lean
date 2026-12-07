import Submission.Obl.Weinstein__vortexDiskCompactness.Annulus
import Submission.Obl.Weinstein__vortexDiskCompactness.Freezing
import Submission.Obl.Weinstein__vortexDiskCompactness.Selection

namespace Submission.Obl.Weinstein__vortexDiskCompactness

open Submission.Lib.MonopoleVortices Metric Set Function Filter
open scoped Topology ContDiff NNReal

variable {r : ℕ → ℝ} {u : ℕ → ℂ → ℂ}

/-- A sequence of deficit points converging in the inner closed disk cannot
have zero-free perturbations on a neighborhood of fixed radius. -/
theorem no_bad_sequence (h : SliceData r u) (hr : LargeScale r) {d : ℝ} {N : ℕ}
    (hd : 0 < d) (hpack : PackBound r u d N) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    {i : ℕ → ℕ} (hi : Tendsto i atTop atTop) {c : ℕ → ℂ} {x : ℂ} (hx : ‖x‖ ≤ 1/4)
    (hc : Tendsto c atTop (𝓝 x)) (hcd : ∀ n, c n ∈ disk)
    (hdef : ∀ n, ‖u (i n) (c n)‖ ≤ 1-δ) (g : ℕ → ℂ → ℂ)
    (hg : ∀ n, ContinuousOn (g n) disk)
    (hclose : ∀ n z, z ∈ disk → ‖g n z-u (i n) z‖ ≤ 1/4)
    (hnz : ∀ n z, z ∈ disk → dist z (c n) < ε → g n z ≠ 0) : False := by
  let L := frame (h.e x) (h.f x)
  have hxd : x ∈ disk := mem_ball_zero_iff.mpr (by linarith)
  obtain ⟨κ,hκ,hκL⟩ := L.toLinearMap.injective_iff_antilipschitz.mp
    (frame_injective (h.orient x hxd))
  have hκ' : 0 < (κ:ℝ) := by exact_mod_cast hκ
  let C := h.variationConstant
  have hC : 0 < C := h.variationConstant_pos
  let q := δ/(2*(1+C*‖L‖))
  have hq : 0 < q := by dsimp only [q]; positivity
  have hcost : C*‖L‖*q ≤ δ/2 := by
    have hqeq : q * (2*(1+C*‖L‖)) = δ := div_mul_cancel₀ _ (by positivity)
    linarith
  let m := (δ/8)*q^2/4
  have hm : 0 < m := by dsimp only [m]; positivity
  let B := Real.log 2 - Real.log (1/2)
  have hB : 0 ≤ B := sub_nonneg.mpr (Real.log_le_log (by norm_num) (by norm_num))
  let H := Real.exp ((B+1)/m)
  have hH : 1 ≤ H := Real.one_le_exp (by positivity)
  have hwide : B < m * Real.log H := by
    rw [show Real.log H = (B+1)/m from Real.log_exp _]
    field_simp; linarith
  obtain ⟨R,hR,hselect⟩ := free_annulus N (d := (κ:ℝ)*(2*d)) hq (by positivity) hH
  let η := m/(1+R^2+2*R)
  have hη : 0 < η := by dsimp only [η]; positivity
  have hbudget : η*(R^2+2*R) ≤ m := by
    have heq : η*(1+R^2+2*R) = m := div_mul_cancel₀ _ (by positivity)
    linarith
  let s (n : ℕ) := Real.sqrt (r (i n))
  have hs (n) : 0 < s n := Real.sqrt_pos.mpr (by linarith [hr.1 (i n)])
  have hrt := hr.2.comp hi
  have hst : Tendsto s atTop atTop := Real.tendsto_sqrt_atTop.comp hrt
  have hK := h.pos
  have hctrl := eventually_placed_mem hs hst hc L R
    (frameControl_mem_nhds h hx (show 0 < η/(4*h.K) by positivity))
  have hKr := hrt.const_div_atTop h.K
  have hKs := hst.const_div_atTop h.K
  suffices hf : ∀ᶠ _ in (atTop : Filter ℕ), False by exact hf.exists.elim (fun _ ↦ id)
  filter_upwards [hctrl, eventually_placed_dist hs hst c L R hε,
    hKr.eventually_lt_const (by norm_num : (0:ℝ)<1), hKr.eventually_lt_const (show 0 < η/8 by positivity),
    hKs.eventually_lt_const (show 0 < δ/4 by positivity), hKs.eventually_lt_const (show 0 < η/8 by positivity)]
    with n hM hdist hKr₁ hKrη hKsδ hKsη
  let T := (s n)⁻¹ • L
  let P := place (c n) T
  let A := formPull (c n) T (h.A (i n))
  let U := u (i n) ∘ P
  have hmapped : MapsTo P (ball 0 R) disk := fun _ hw ↦ (hM hw).mem
  have hpt (w) (hw : w ∈ ball (0 : ℂ) R) :
      ‖U w‖ ≤ 2 ∧ ‖cov A U w 1 + Complex.I*cov A U w Complex.I‖ ≤ η ∧
      curv A w 1 Complex.I ≤ η ∧ (‖w‖ ≤ q → curv A w 1 Complex.I ≤ -(δ/8)) :=
    scaled_point_estimates h hr (i n) (c := c n) (x := x) (z := w) (hcd n) hxd hδ hη
      (hdef n) hcost hKr₁.le hKrη.le hKsη.le hKsδ.le (hM hw)
  obtain ⟨a,hqa,habR,hfree⟩ := hselect U (scaled_pack_obstruction hd hpack hκ hκL (c n) R (hs n)
    (fun w hw ↦ (hM hw).inner))
  have ha := hq.trans_le hqa
  have hab : a ≤ H*a := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hH ha.le
  have hu : ContDiffOn ℝ ∞ U (ball 0 R) :=
    (h.smoothU (i n)).comp (place_smooth (c n) T).contDiffOn hmapped
  have hA : ContDiffOn ℝ ∞ A (ball 0 R) := formPull_smooth (h.smoothA _) hmapped
  have hcir (ρ) (hρ : ρ ∈ Icc a (H*a)) : circulation A ρ + 2*η*ρ ≤ -m :=
    flux_from_core hq.le (hqa.trans hρ.1) (hρ.2.trans_lt habR) hη.le (k := δ/8)
      (by dsimp only [m]; linarith) hbudget hA (fun w hw ↦ (hpt w hw).2.2.1)
      (fun w hw ↦ (hpt w hw).2.2.2)
  have hlog := annulus_log_bound ha hab habR hu hA (g := g n ∘ P)
    ((hg n).comp (place_smooth (c n) T).continuous.continuousOn hmapped)
    (fun w hw ↦ hnz n _ (hmapped hw) (hdist w hw))
    (fun w hw ↦ hclose n _ (hmapped hw)) hfree
    (fun w hw ↦ (hpt w hw).1) (fun w hw ↦ (hpt w hw).2.1) hcir
  rw [mul_div_cancel_right₀ _ ha.ne'] at hlog
  exact hwide.not_ge hlog

end Submission.Obl.Weinstein__vortexDiskCompactness
