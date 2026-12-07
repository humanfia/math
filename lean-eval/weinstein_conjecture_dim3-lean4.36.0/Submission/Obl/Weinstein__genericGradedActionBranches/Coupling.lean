import Submission.Lib.FramedWeitzenbock.FrameCalculus
import Submission.Obl.Weinstein__framedPrimitivePairing.FramedEnergy
import Submission.Obl.Weinstein__framedPrimitivePairing.FramedVolume

/-! # Translation of the coupling by an exact curvature perturbation -/

noncomputable section

namespace Submission.Obl.Weinstein__genericGradedActionBranches

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.FramedWeitzenbock Submission.Lib.SpinorFrame
open MeasureTheory
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

def rescale (r s : ℝ) (u : Configuration I M) : Configuration I M :=
  { u with spinor := (Real.sqrt r / Real.sqrt s) • u.spinor }

variable {f : Frame I M}

theorem deriv_const_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k : ℝ) {v : M → V} (hv : ContMDiff I 𝓘(ℝ,V) ∞ v) (j : Fin 3) (x : M) :
    f.deriv j (fun y => k • v y) x = k • f.deriv j v x :=
  frame_deriv_linear f (k • ContinuousLinearMap.id ℝ V) hv j x

private theorem cliff_smul (j : Fin 3) (k : ℝ) (v : Spinor) :
    cliff j (k • v) = k • cliff j v := by
  simpa only [ContinuousLinearMap.coe_restrictScalars', cliffL_apply] using
    map_smul ((cliffL j).restrictScalars ℝ) k v

theorem dirac_const_smul (b : M → Fin 3 → ℝ) (k : ℝ) {v : M → Spinor}
    (hv : ContMDiff I 𝓘(ℝ,Spinor) ∞ v) (x : M) :
    f.dirac b (k • v) x = k • f.dirac b v x := by
  unfold Frame.dirac
  simp only [Finset.smul_sum, Pi.smul_apply]
  congr 1
  ext1 j
  rw [← cliff_smul, smul_add, smul_add, Finset.smul_sum]
  have hD := deriv_const_smul (f := f) k hv j x
  change f.deriv j (k • v) x = _ at hD
  rw [hD, smul_comm (Complex.I * _) k]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [cliff_smul, cliff_smul, smul_comm _ k]

theorem curl_add_smul [CompleteSpace E] (h a : OneForm I (M := M)) (k : ℝ) (x : M) (j : Fin 3) :
    f.curl (f.components (h + k • a)) x j =
      f.curl (f.components h) x j + k * f.curl (f.components a) x j := by
  have hs (P : OneForm I (M := M)) (i : Fin 3) :
      ContMDiff I 𝓘(ℝ) ∞ (fun y => f.components P y i) :=
    Submission.Lib.ReebFlow.contMDiff_oneForm_apply P (f.vec i)
  have hD (i l : Fin 3) :
      f.deriv i (fun y => f.components (h + k • a) y l) x =
        f.deriv i (fun y => f.components h y l) x +
        k * f.deriv i (fun y => f.components a y l) x := by
    change f.deriv i (fun y => f.components h y l + k • f.components a y l) x = _
    have hk : ContMDiff I 𝓘(ℝ) ∞ (fun y => k • f.components a y l) :=
      (k • ContinuousLinearMap.id ℝ ℝ).contDiff.contMDiff.comp (hs a l)
    rw [frame_deriv_add f (hs h l) hk, deriv_const_smul k (hs a l)]
    rfl
  unfold Frame.curl
  rw [hD, hD]
  have hs' (i : Fin 3) :
      f.bracket (j+1) (j+2) i x * f.components (h+k • a) x i =
        f.bracket (j+1) (j+2) i x * f.components h x i +
        k * (f.bracket (j+1) (j+2) i x * f.components a x i) := by
    change _ * (f.components h x i + k * f.components a x i) = _
    ring
  simp_rw [hs']
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

variable [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

theorem solves_rescale [CompleteSpace E] {h : OneForm I (M := M)} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) {u : Configuration I M} (hu : Solves g h r u) :
    Solves g (h + ((s-r)/2) • a) s (rescale r s u) := by
  refine ⟨((Real.sqrt r / Real.sqrt s) • ContinuousLinearMap.id ℝ Spinor).contDiff.contMDiff.comp hu.1, hu.2.1, fun x => ?_, fun x j => ?_⟩
  · change g.frame.dirac (g.frame.components u.potential) ((Real.sqrt r / Real.sqrt s) • u.spinor) x = 0
    rw [dirac_const_smul _ _ hu.1, hu.2.2.1, smul_zero]
  · change g.frame.magnetic u.curvature x j = s * (moment j ((Real.sqrt r / Real.sqrt s) • u.spinor x) - g.frame.components a x j) + _
    rw [hu.2.2.2, moment_real_smul, div_pow, Real.sq_sqrt hr.le, Real.sq_sqrt hs.le,
      curl_add_smul, g.adapted]
    field_simp [hs.ne']
    ring

omit [MeasurableSpace M] in
theorem rescale_inverse {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (u : Configuration I M) :
    rescale s r (rescale r s u) = u := by
  cases u with
  | mk B F ψ =>
    simp [rescale, smul_smul, (Real.sqrt_pos.mpr hr).ne',
      (Real.sqrt_pos.mpr hs).ne']

omit [MeasurableSpace M] in
theorem spinor_rescale_ne {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {u : Configuration I M}
    (hu : u.spinor ≠ 0) : (rescale r s u).spinor ≠ 0 :=
  smul_ne_zero (div_ne_zero (Real.sqrt_pos.mpr hr).ne' (Real.sqrt_pos.mpr hs).ne') hu

/-- The straight Hessian path uses the physical spinor and is identical after rescaling. -/
theorem hessian_rescale {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (u : Configuration I M)
    (t : ℝ) (v : M → Variation) (x : M) :
    hessian g s (rescale r s u) t v x = hessian g r u t v x := by
  have h : (t * Real.sqrt (2*s)) * (Real.sqrt r / Real.sqrt s) = t * Real.sqrt (2*r) := by
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ)), Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ))]
    field_simp [(Real.sqrt_pos.mpr hs).ne']
  simp only [hessian, rescale, Pi.smul_apply, smul_smul, h]

theorem eigen_rescale {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (u : Configuration I M) (t e : ℝ)
    (v : M → Variation) : Eigen g s (rescale r s u) t e v ↔ Eigen g r u t e v := by
  simp only [Eigen, hessian_rescale g hr hs]

theorem inGap_rescale {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (u : Configuration I M)
    (t e : ℝ) : inGap g s (rescale r s u) t e ↔ inGap g r u t e := by
  simp only [inGap, eigen_rescale g hr hs]

theorem hasGrading_rescale {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (u : Configuration I M)
    (d : ℤ) : HasGrading g s (rescale r s u) d ↔ HasGrading g r u d := by
  have hRank (t w : ℝ) : windowRank g s (rescale r s u) t w = windowRank g r u t w := by
    unfold windowRank
    have eq : {v | ∃ e ∈ Set.Ico 0 w, Eigen g s (rescale r s u) t e v} =
        {v | ∃ e ∈ Set.Ico 0 w, Eigen g r u t e v} := by
      ext v
      simp only [Set.mem_ofPred_eq, eigen_rescale g hr hs]
    rw [eq]
  simp only [HasGrading, inGap_rescale g hr hs, hRank]


open Submission.Obl.Weinstein__framedPrimitivePairing

/-- The action of the rescaled solution is the original action at the translated coupling. -/
theorem action_rescale [FiniteDimensional ℝ E] [BorelSpace M] [CompactSpace M]
    (h : OneForm I (M := M)) (r s : ℝ) (u : Configuration I M) :
    (charge g (h + ((s-r)/2) • a) (rescale r s u) - s * energy g 0 (rescale r s u)) / 2 =
      (charge g h u - r * energy g 0 u) / 2 := by
  let := framed_volume_finite g
  let k := (s-r)/2
  let dot (P : OneForm I (M := M)) (x : M) :=
    ∑ j, g.frame.components P x j * g.frame.magnetic u.curvature x j
  have hint (P : OneForm I (M := M)) : Integrable (dot P) g.vol :=
    (continuous_finsetSum _ fun j _ => (continuous_frame_component g P j).mul
      (continuous_frame_magnetic g u.curvature j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (x : M) : dot (h + k • a) x = dot h x + k * dot a x := by
    dsimp only [dot]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change (g.frame.components h x j + k * g.frame.components a x j) * _ = _
    ring
  have hp : pairing g (h+k • a) u.curvature =
      pairing g h u.curvature + k * pairing g a u.curvature := by
    change (∫ x, dot (h+k • a) x ∂g.vol) = (∫ x, dot h x ∂g.vol) + k * ∫ x, dot a x ∂g.vol
    simp_rw [he]
    rw [integral_add (hint h) ((hint a).const_mul k), integral_const_mul]
  change (pairing g u.potential u.curvature - 2 * pairing g (h+k • a) u.curvature -
    s * (0 - pairing g a u.curvature))/2 = _
  rw [hp]
  unfold charge energy
  dsimp only [k]
  ring

end Submission.Obl.Weinstein__genericGradedActionBranches
