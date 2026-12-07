import Submission.Lib.RibbonMovieCharts
import Submission.Lib.BranchedCoverSheets.SheetCharts
import Submission.Lib.TraceGluing

namespace Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion

open Submission.Lib.RibbonSurface Function Filter Set Metric
open scoped ContDiff Topology

/-- In a signed-square chart the center is the only nearby critical point.
Only one derivative of the coordinate chart is needed away from the center. -/
theorem critical_in_signed_chart {h : Plane → ℝ} {p : Plane} {φ : Plane → Plane} {s : ℝ}
    (sign : s ≠ 0) (center : φ p = 0) (smooth : ContDiffAt ℝ ∞ φ p)
    (rank : Bijective (fderiv ℝ φ p))
    (form : ∀ᶠ x in 𝓝 p, h x = h p - (φ x).1 ^ 2 + s * (φ x).2 ^ 2) :
    ∀ᶠ x in 𝓝 p, fderiv ℝ h x = 0 ↔ x = p := by
  let Q (y : Plane) := h p - y.1 ^ 2 + s * y.2 ^ 2
  have dQ (y v : Plane) : fderiv ℝ Q y v = -(2 * y.1 * v.1) + s * (2 * y.2 * v.2) := by
    have d := (((hasFDerivAt_fst (𝕜 := ℝ) (p := y)).pow 2).const_sub (h p)).add
      (((hasFDerivAt_snd (𝕜 := ℝ) (p := y)).pow 2).const_mul s)
    rw [show fderiv ℝ Q y = _ from d.fderiv]
    simp
  have smoothQ : ContDiff ℝ ∞ Q := by dsimp [Q]; fun_prop
  obtain ⟨L,_,inv⟩ := Submission.Lib.TraceGluing.local_left_inverse smooth rank.1
  have nearRank := (smooth.continuousAt_fderiv (by decide))
    (ContinuousLinearMap.isOpen_injective.mem_nhds rank.1)
  have first : ContDiffAt ℝ 1 φ p := smooth.of_le (by decide)
  have germ : h =ᶠ[𝓝 p] Q ∘ φ := form
  filter_upwards [nearRank,first.eventually (by decide),germ.eventuallyEq_nhds,inv]
    with x hi sx he hx
  have onto : Surjective (fderiv ℝ φ x) :=
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ φ x).toLinearMap)).mp hi
  have diff := ((smoothQ.differentiable (by decide) (φ x)).hasFDerivAt.comp x
    (sx.differentiableAt (by decide)).hasFDerivAt).congr_of_eventuallyEq he
  constructor
  · intro z
    have zero (v : Plane) : fderiv ℝ Q (φ x) v = 0 := by
      obtain ⟨w,rfl⟩ := onto v
      change ((fderiv ℝ Q (φ x)).comp (fderiv ℝ φ x)) w = 0
      rw [← diff.fderiv,z]
      rfl
    have z₁ := zero (1,0)
    have z₂ := zero (0,1)
    rw [dQ] at z₁ z₂
    simp at z₁ z₂
    have eq : φ x = 0 := Prod.ext z₁ (z₂.resolve_left sign)
    exact hx.symm.trans ((congrArg L (eq.trans center.symm)).trans inv.self_of_nhds)
  · rintro rfl
    rw [diff.fderiv]
    apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ Q (φ x) (fderiv ℝ φ x v) = 0
    simp [dQ,center]

/-- Compactness upgrades uniqueness on the central fiber and local isolation in
the source to a gap in the entire set of critical values. -/
theorem critical_value_gap {h : Plane → ℝ} {D : Set Plane} {p : Plane}
    (compact : IsCompact D) (smooth : ContDiff ℝ ∞ h)
    (only : ∀ x ∈ D, h x = h p → fderiv ℝ h x = 0 → x = p)
    (isolated : ∀ᶠ x in 𝓝 p, fderiv ℝ h x = 0 → x = p) :
    ∃ δ > 0, ∀ x ∈ D, |h x - h p| < δ → fderiv ℝ h x = 0 → x = p := by
  obtain ⟨U,sub,oU,hpU⟩ := _root_.mem_nhds_iff.mp isolated
  let C := (D \ U) ∩ {x | fderiv ℝ h x = 0}
  have cC : IsCompact C := (compact.diff oU).inter_right
    (isClosed_eq (smooth.continuous_fderiv (by decide)) continuous_const)
  have misses : h p ∉ h '' C := by
    rintro ⟨x,⟨⟨hx,hout⟩,hc⟩,he⟩
    exact hout (only x hx he hc ▸ hpU)
  obtain ⟨δ, pos, away⟩ := Metric.mem_nhds_iff.mp
    ((cC.image smooth.continuous).isClosed.isOpen_compl.mem_nhds misses)
  refine ⟨δ,pos,fun x hx near hc => ?_⟩
  by_cases inU : x ∈ U
  · exact sub inU hc
  · exact (away (show h x ∈ ball (h p) δ from near) ⟨x,⟨⟨hx,inU⟩,hc⟩,rfl⟩).elim

/-- A symmetric positive-height slab isolating the saddle, with its two
boundary levels regular on the entire perforated disk. -/
theorem isolating_slab {d : ℕ} {h : Plane → ℝ} (hs : ContDiff ℝ ∞ h)
    {p : Plane} (height : 0 < h p)
    (only : ∀ x ∈ domain d, h x = h p → fderiv ℝ h x = 0 → x = p)
    {φ : Plane → Plane} (center : φ p = 0) (smooth : ContDiffAt ℝ ∞ φ p)
    (rank : Bijective (fderiv ℝ φ p))
    (form : ∀ᶠ x in 𝓝 p, h x = h p - (φ x).1 ^ 2 + (φ x).2 ^ 2)
    {ε : ℝ} (positive : 0 < ε) :
    ∃ r ∈ Ioo (0 : ℝ) ε, 0 < h p - r ∧
      ∀ x ∈ domain d, h x ∈ Icc (h p - r) (h p + r) →
        (fderiv ℝ h x = 0 ↔ x = p) := by
  have chart := critical_in_signed_chart (s := 1) one_ne_zero center smooth rank
    (by simpa only [one_mul] using form)
  obtain ⟨δ,hδ,gap⟩ := critical_value_gap (Submission.Lib.BranchedCoverSheets.domain_compact d) hs
    only (chart.mono fun _ e => e.mp)
  obtain ⟨r,hr,limit⟩ := exists_between (lt_min (lt_min positive height) hδ)
  refine ⟨r,⟨hr,lt_of_lt_of_le limit ((min_le_left ..).trans (min_le_left ..))⟩,?_,?_⟩
  · exact sub_pos.mpr (limit.trans_le ((min_le_left ..).trans (min_le_right ..)))
  · intro x hx inSlab
    refine ⟨gap x hx ?_,fun eq => eq ▸ chart.self_of_nhds.mpr rfl⟩
    have small : r < δ := limit.trans_le (min_le_right ..)
    exact abs_lt.mpr ⟨by linarith [inSlab.1],by linarith [inSlab.2]⟩

end Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion
