-- Adapted from this LOT tree, o008/x0023 at cdadef8, ChartAxes.lean.
import Submission.Obl.Weinstein__hessianSpectralWindows.FrameGeometry
import Submission.Lib.MovingDirac
import Submission.Lib.FramedWeitzenbock.FrameCalculus

/-! # A lifted oriented contact frame in a Reeb chart -/

noncomputable section

namespace Submission.Obl.Weinstein__hessianSpectralWindows.ChartAxes

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Lib.FramedMonopole Submission.Lib.SpinorFrame Submission.Lib.ReebFlow
open Set Filter Metric
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

local notation "IB" => 𝓘(ℝ, BoxSpace)

def reference (f : Frame I M) (e : BoxSpace → M) (j : Fin 3) : BoxSpace → BoxSpace :=
  VectorField.mpullback IB I e (f.vec j)

def rotated (z : BoxSpace → Spinor) (V : Fin 3 → BoxSpace → BoxSpace) (i : Fin 3) (p : BoxSpace) :
    BoxSpace := ∑ j, axes (z p) i j • V j p

theorem reference_push (f : Frame I M) {e : OpenPartialHomeomorph BoxSpace M}
    (he : SmoothChart I e) {p : BoxSpace} (hp : p ∈ closedBall 0 2) (j : Fin 3) :
    mfderiv IB I e p (reference f e j p) = f.vec j (e p) :=
  (reebChart_invertible he hp).self_apply_inverse _

theorem reference_smoothAt (f : Frame I M) {e : OpenPartialHomeomorph BoxSpace M}
    (he : SmoothChart I e) {p : BoxSpace} (hp : p ∈ closedBall 0 2) (j : Fin 3) :
    ContDiffAt ℝ ∞ (reference f e j) p := by
  have hv := ((f.vec j).contMDiff (e p)).mpullback_vectorField_preimage
    (he p hp).2.1 (reebChart_invertible he hp) (by simp)
  exact ((contMDiff_snd_tangentBundle_modelSpace BoxSpace IB (n := ∞)).contMDiffAt.comp p hv).contDiffAt

theorem rotated_smoothAt {z : BoxSpace → Spinor} {V : Fin 3 → BoxSpace → BoxSpace} {p : BoxSpace}
    (hz : ContDiffAt ℝ ∞ z p) (hV : ∀ j, ContDiffAt ℝ ∞ (V j) p) (i : Fin 3) :
    ContDiffAt ℝ ∞ (rotated z V i) p :=
  ContDiffAt.sum fun j _ => (((smooth_axes i j).contDiffAt.comp p hz).smul (hV j))

theorem rotated_push (f : Frame I M) (z : BoxSpace → Spinor) {e : OpenPartialHomeomorph BoxSpace M}
    (he : SmoothChart I e) {p : BoxSpace} (hp : p ∈ closedBall 0 2) (i : Fin 3) :
    mfderiv IB I e p (rotated z (reference f e) i p) = frameVector f (e p) (axes (z p) i) := by
  let D : BoxSpace →L[ℝ] E := mfderiv IB I e p
  change D (∑ j, axes (z p) i j • reference f e j p) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  exact congrArg (axes (z p) i j • ·) (reference_push f he hp j)

theorem smooth_christoffel [CompleteSpace E] (f : Frame I M) (i j k : Fin 3) :
    ContMDiff I 𝓘(ℝ) ∞ (f.christoffel i j k) := by
  delta Frame.christoffel
  exact ((((Submission.Lib.FramedWeitzenbock.frame_bracket_smooth f i j k).sub (Submission.Lib.FramedWeitzenbock.frame_bracket_smooth f j k i)).add (Submission.Lib.FramedWeitzenbock.frame_bracket_smooth f k i j))).div_const 2

theorem smooth_curl [CompleteSpace E] (f : Frame I M) (h : OneForm I (M := M)) (j : Fin 3) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => f.curl (f.components h) x j) := by
  have hd (i k : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (f.deriv i (fun y => f.components h y k)) :=
    Submission.Lib.FramedWeitzenbock.frame_deriv_smooth f (contMDiff_oneForm_apply h (f.vec k)) i
  exact ((hd _ _).sub (hd _ _)).sub (ContMDiff.sum fun k _ =>
    (Submission.Lib.FramedWeitzenbock.frame_bracket_smooth f _ _ k).mul (contMDiff_oneForm_apply h (f.vec k)))

/-- A unit spin lift exists throughout the closed double chart. -/
theorem chart_lift [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
    (g : Background a c) {e : OpenPartialHomeomorph BoxSpace M} (he : SmoothChart I e) :
    ∃ z : BoxSpace → Spinor, ∀ p ∈ closedBall 0 2,
      ContDiffAt ℝ ∞ z p ∧ realPair (z p) (z p) = 1 ∧
      ∀ j, moment j (z p) = g.frame.components a (e p) j := by
  apply smooth_unit_spinor_lift (by norm_num) (fun p => g.frame.components a (e p))
  · intro p hp
    exact contDiffAt_pi.mpr fun j =>
      (((contMDiff_oneForm_apply a (g.frame.vec j) (e p)).comp p (he p hp).2.1)).contDiffAt
  · exact fun p _ => g.unit (e p)

variable [FiniteDimensional ℝ E] [T2Space M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {da : TwoForm I (M := M)} {R : ∀ x : M, TangentSpace I x}
  {c : BoxCover I M} {e : OpenPartialHomeomorph BoxSpace M} {τ : ℝ}
  {z : BoxSpace → Spinor}

theorem rotated_time [Fact (Module.finrank ℝ E = 3)] (g : Background a c)
    (ha : IsContactForm3 I a da) (hR : IsReebVectorField I a da R) (he : ReebChart I R τ e)
    (hτ : τ ≠ 0) {p : BoxSpace} (hp : p ∈ wideBox)
    (hz : ∀ j, moment j (z p) = g.frame.components a (e p) j) :
    rotated z (reference g.frame e) 0 p = (τ⁻¹, 0) := by
  have hk : axes (z p) 0 = g.frame.components a (e p) := funext hz
  have h := rotated_push g.frame z he.1 (ball_subset_closedBall hp) 0
  rw [hk, ← congrFun (reeb_eq_frameVector g ha hR) (e p), ← mfderiv_reebChart_time he hτ hp] at h
  exact (reebChart_invertible he.1 (ball_subset_closedBall hp)).injective h

omit [MeasurableSpace M] in
/-- A cyclic curvature component in the rotated orthonormal frame. -/
theorem rotated_twoForm (f : Frame I M) (he : SmoothChart I e) {p : BoxSpace}
    (hp : p ∈ closedBall 0 2) (hz : realPair (z p) (z p) = 1)
    {P : OneForm I (M := M)} {F : TwoForm I (M := M)} (hF : IsExteriorDerivative I P F) (i : Fin 3) :
    let D := mfderiv IB I e p
    let U := rotated z (reference f e)
    F (e p) (D (U (i+1) p)) (D (U (i+2) p)) = ∑ j, axes (z p) i j * f.magnetic F (e p) j := by
  dsimp only
  rw [rotated_push f z he hp, rotated_push f z he hp, frame_twoForm_cross f hF]
  simp only [axes_cross, hz, one_mul]

/-- An alternating two-form killing the time vector is a multiple of disk area. -/
theorem horizontal_twoForm (T : BoxSpace →L[ℝ] BoxSpace →L[ℝ] ℝ)
    (ha : ∀ v w, T v w = -T w v) (ht : ∀ v, T (1,0) v = 0) (v w : BoxSpace) :
    T v w = area v.2 w.2 * T (0,1) (0,Complex.I) := by
  let t : BoxSpace := (1,0)
  let x : BoxSpace := (0,1)
  let y : BoxSpace := (0,Complex.I)
  have hdec (p : BoxSpace) : p = p.1 • t + p.2.re • x + p.2.im • y := by
    apply Prod.ext
    · simp [t, x, y]
    · apply Complex.ext <;> simp [t, x, y]
  have h₁ (v : BoxSpace) : T v t = 0 := by rw [ha, ht, neg_zero]
  have h₀ (v : BoxSpace) : T t v = 0 := ht v
  have h₂ (v : BoxSpace) : T v v = 0 := by linarith only [ha v v]
  calc
    T v w = T (v.1 • t + v.2.re • x + v.2.im • y) (w.1 • t + w.2.re • x + w.2.im • y) :=
      congrArg₂ (fun a b => T a b) (hdec v) (hdec w)
    _ = _ := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h₁, h₀, h₂, ha y x]
      change _ = _ * T x y
      delta area
      ring

theorem rotated_area_ne_zero (g : Background a c) (ha : IsContactForm3 I a da)
    (hR : IsReebVectorField I a da R) (he : ReebChart I R τ e) (hτ : τ ≠ 0)
    {p : BoxSpace} (hp : p ∈ wideBox) (hz : realPair (z p) (z p) = 1)
    (hm : ∀ j, moment j (z p) = g.frame.components a (e p) j) :
    let U := rotated z (reference g.frame e)
    area (U 1 p).2 (U 2 p).2 ≠ 0 := by
  let D : BoxSpace →L[ℝ] E := mfderiv IB I e p
  let F : E →L[ℝ] E →L[ℝ] ℝ := da (e p)
  let T := F.bilinearComp D D
  let U := rotated z (reference g.frame e)
  have ht (v : BoxSpace) : T (1,0) v = 0 := by
    have h := (hR (e p)).2 (D v)
    rw [← mfderiv_reebChart_time he hτ hp] at h
    have heq : ((τ⁻¹, 0) : BoxSpace) = τ⁻¹ • ((1,0) : BoxSpace) := by simp
    change F (D (τ⁻¹,0)) (D v) = 0 at h
    simp only [heq, map_smul, smul_apply, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hτ)
  have hvol := horizontal_twoForm T (fun v w => exteriorDerivative_skew ha.1 (e p) (D v) (D w)) ht (U 1 p) (U 2 p)
  have heq : T (U 1 p) (U 2 p) = 2 := by
    have h := rotated_twoForm g.frame he.1 (ball_subset_closedBall hp) hz ha.1 0
    change T (U 1 p) (U 2 p) = _ at h
    rw [h]
    change ∑ j, moment j (z p) * g.frame.magnetic da (e p) j = _
    simp_rw [hm, frame_magnetic_curl g.frame ha.1, g.adapted]
    calc
      _ = 2 * (∑ j, (g.frame.components a (e p) j)^2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [g.unit]; ring
  change area (U 1 p).2 (U 2 p).2 ≠ 0
  intro hzero
  rw [hzero, zero_mul, heq] at hvol
  norm_num at hvol

/-- The transverse orientation of a smooth frame has a fixed sign on the double box. -/
theorem area_sign {X Y : BoxSpace → BoxSpace}
    (hX : ContDiffOn ℝ ∞ X wideBox) (hY : ContDiffOn ℝ ∞ Y wideBox)
    (hne : ∀ p ∈ wideBox, area (X p).2 (Y p).2 ≠ 0) :
    (∀ p ∈ wideBox, 0 < area (X p).2 (Y p).2) ∨
      (∀ p ∈ wideBox, area (X p).2 (Y p).2 < 0) := by
  let d := fun p => area (X p).2 (Y p).2
  have hc : ContinuousOn d wideBox := by
    apply ContinuousOn.sub <;> apply ContinuousOn.mul
    · exact Complex.continuous_re.comp_continuousOn hX.continuousOn.snd
    · exact Complex.continuous_im.comp_continuousOn hY.continuousOn.snd
    · exact Complex.continuous_im.comp_continuousOn hX.continuousOn.snd
    · exact Complex.continuous_re.comp_continuousOn hY.continuousOn.snd
  have h0 : (0 : BoxSpace) ∈ wideBox := mem_ball_self (by norm_num)
  have hsep {p q : BoxSpace} (hp : p ∈ wideBox) (hq : q ∈ wideBox)
      (hn : d p ≤ 0) (hm : 0 ≤ d q) : False := by
    obtain ⟨b,hb,heq⟩ := (convex_ball (0 : BoxSpace) 2).isPreconnected.intermediate_value hp hq hc
      (show 0 ∈ Icc (d p) (d q) from ⟨hn,hm⟩)
    exact hne b hb heq
  by_cases h : 0 ≤ d 0
  · exact Or.inl fun p hp => lt_of_not_ge fun hn => hsep hp h0 hn h
  · exact Or.inr fun p hp => lt_of_not_ge fun hm => hsep h0 hp (le_of_not_ge h) hm

end Submission.Obl.Weinstein__hessianSpectralWindows.ChartAxes
