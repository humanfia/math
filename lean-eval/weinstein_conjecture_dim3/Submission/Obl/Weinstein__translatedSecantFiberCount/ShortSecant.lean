import Mathlib

/-! # Short secants in a coordinate chart -/

open Set Filter Function MeasureTheory
open scoped ContDiff Topology Interval

namespace Submission.Obl.Weinstein__translatedSecantFiberCount

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The derivative averaged along a short segment. Its value at scale zero is the
velocity, with no division by the scale. -/
noncomputable def shortSecant (f : E → F) (q : ℝ × (E × E)) : F :=
  ∫ u : ℝ in 0..1, fderiv ℝ f (q.2.1 + u • (q.1 • q.2.2)) q.2.2

theorem shortSecant_zero (f : E → F) (p : E × E) :
    shortSecant f (0, p) = fderiv ℝ f p.1 p.2 := by
  simp [shortSecant]

private theorem segment_point_mem {B : Set E} (hc : Convex ℝ B) {z b : E} {t u : ℝ}
    (hz : z ∈ B) (hend : z + t • b ∈ B) (hu : u ∈ uIcc 0 1) :
    z + u • (t • b) ∈ B := by
  simpa only [add_sub_cancel_left] using hc.add_smul_sub_mem hz hend (by simpa using hu)

/-- In any convex coordinate neighborhood, rescaling the averaged derivative gives the
unscaled difference of endpoint values. -/
theorem smul_shortSecant {B : Set E} (ho : IsOpen B) (hc : Convex ℝ B) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f B) (z b : E) (t : ℝ) (hz : z ∈ B) (hend : z + t • b ∈ B) :
    t • shortSecant f (t, z, b) = f (z + t • b) - f z := by
  have hpath (u : ℝ) (hu : u ∈ uIcc 0 1) := segment_point_mem hc hz hend hu
  have hlin (u : ℝ) : HasDerivAt (fun w : ℝ => z + w • (t • b)) (t • b) u := by
    simpa using ((hasDerivAt_id u).smul_const (t • b)).const_add z
  let path (w : ℝ) := z + w • (t • b)
  have hd (u : ℝ) (hu : u ∈ uIcc 0 1) :
      HasDerivAt (f ∘ path) (t • fderiv ℝ f (path u) b) u := by
    have h := (hf.contDiffAt (ho.mem_nhds (hpath u hu))).differentiableAt (by simp)
    simpa [map_smul] using (h.hasFDerivAt.comp_hasDerivAt u (hlin u))
  have hcont : ContinuousOn (fun u => t • fderiv ℝ f (path u) b) (uIcc 0 1) := by
    have hD := (hf.fderiv_of_isOpen ho (m := 1) (by simp)).continuousOn
    have hp : Continuous path := by dsimp [path]; fun_prop
    exact continuousOn_const.smul ((hD.comp hp.continuousOn hpath).clm_apply continuousOn_const)
  simpa [shortSecant, path, intervalIntegral.integral_smul] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable

omit [CompleteSpace F] in
/-- Short secants depend smoothly on scale, position and tangent direction, including
scale zero. -/
theorem contDiffOn_shortSecant {B : Set E} (ho : IsOpen B) (hc : Convex ℝ B) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f B) :
    ContDiffOn ℝ ∞ (shortSecant f)
      {q : ℝ × (E × E) | q.2.1 ∈ B ∧ q.2.1 + q.1 • q.2.2 ∈ B} := by
  let S := {q : ℝ × (E × E) | q.2.1 ∈ B ∧ q.2.1 + q.1 • q.2.2 ∈ B}
  have hS : IsOpen S := (ho.preimage (continuous_fst.comp continuous_snd)).inter
    (ho.preimage ((continuous_fst.comp continuous_snd).add
      (continuous_fst.smul (continuous_snd.comp continuous_snd))))
  let P (w : (ℝ × (E × E)) × ℝ) := w.1.2.1 + w.2 • (w.1.1 • w.1.2.2)
  have hp : ContDiff ℝ ∞ P := by dsimp [P]; fun_prop
  have hmap : MapsTo P (S ×ˢ uIcc 0 1) B := fun w hw =>
    segment_point_mem hc hw.1.1 hw.1.2 hw.2
  apply ContDiffOn.parametric_intervalIntegral hS
  exact ((hf.fderiv_of_isOpen ho (m := ∞) (by simp)).comp hp.contDiffOn hmap).clm_apply
    ((contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).contDiffOn)

variable [CompleteSpace E]

/-- A regular solution at scale zero gives a unique nearby branch of solutions.
The differential in the position and direction variables remains invertible. -/
theorem shortSecant_branch {B : Set E} (ho : IsOpen B) (hc : Convex ℝ B) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f B) (p : E × E) (ha : p.1 ∈ B)
    (hreg : (fderiv ℝ (fun z : E × E => fderiv ℝ f z.1 z.2) p).IsInvertible) :
    ∃ b : ℝ → E × E, b 0 = p ∧ ContDiffAt ℝ ∞ b 0 ∧
      (∀ᶠ t in 𝓝 0, shortSecant f (t, b t) = fderiv ℝ f p.1 p.2) ∧
      (∀ᶠ z in 𝓝 ((0 : ℝ), p), shortSecant f z = fderiv ℝ f p.1 p.2 ↔ b z.1 = z.2) ∧
      ∀ᶠ z in 𝓝 ((0 : ℝ), p), (fderiv ℝ (fun w => shortSecant f (z.1, w)) z.2).IsInvertible := by
  let H := shortSecant f
  let S := {q : ℝ × (E × E) | q.2.1 ∈ B ∧ q.2.1 + q.1 • q.2.2 ∈ B}
  have hs : IsOpen S := (ho.preimage (continuous_fst.comp continuous_snd)).inter
    (ho.preimage ((continuous_fst.comp continuous_snd).add
      (continuous_fst.smul (continuous_snd.comp continuous_snd))))
  have hmem : ((0 : ℝ), p) ∈ S := ⟨ha, by simpa using ha⟩
  have smooth (z : ℝ × (E × E)) (hz : z ∈ S) : ContDiffAt ℝ ∞ H z :=
    (contDiffOn_shortSecant ho hc hf).contDiffAt (hs.mem_nhds hz)
  have slice (z : ℝ × (E × E)) (hz : z ∈ S) :
      fderiv ℝ (fun w => H (z.1, w)) z.2 =
        fderiv ℝ H z ∘L ContinuousLinearMap.inr ℝ ℝ (E × E) := by
    have hd := ((smooth z hz).differentiableAt (by simp)).hasFDerivAt
    have hinc := hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2
    exact (hd.comp z.2 hinc).fderiv
  have h0 := smooth _ hmem
  have hinv : (fderiv ℝ H (0, p) ∘L ContinuousLinearMap.inr ℝ ℝ (E × E)).IsInvertible := by
    rw [← slice _ hmem]
    simpa only [H, shortSecant_zero] using hreg
  let hpos : (∞ : ℕ∞ω) ≠ 0 := by simp
  refine ⟨h0.implicitFunction hpos hinv, h0.implicitFunction_apply_self hpos hinv,
    h0.contDiffAt_implicitFunction hpos hinv, ?_, ?_, ?_⟩
  · simpa only [H, shortSecant_zero] using h0.eventually_apply_implicitFunction hpos hinv
  · simpa only [H, shortSecant_zero] using h0.eventually_apply_eq_iff_implicitFunction hpos hinv
  · have hcont : ContinuousAt (fun z => fderiv ℝ H z ∘L ContinuousLinearMap.inr ℝ ℝ (E × E))
        ((0 : ℝ), p) := (h0.continuousAt_fderiv hpos).clm_comp continuousAt_const
    filter_upwards [hcont hinv.eventually_nhds, hs.mem_nhds hmem] with z hz hzs
    rwa [slice z hzs]

end Submission.Obl.Weinstein__translatedSecantFiberCount
