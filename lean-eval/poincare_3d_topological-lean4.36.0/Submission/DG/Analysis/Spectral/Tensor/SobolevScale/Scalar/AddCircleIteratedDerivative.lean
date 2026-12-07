-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Scalar/AddCircleFiniteRegularity.lean, DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Scalar/AddCircleIteratedDerivative.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.UniformSpace.UniformApproximation
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleClassicalDerivative

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Scalar/AddCircleFiniteRegularity.lean ======
section


noncomputable section
open scoped Manifold ContDiff Topology
namespace AddCircle
open DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

private theorem hasDerivAt_scalarH1ToContinuous_of_order
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n : ℕ} (hn : 1 ≤ n)
    (u : TensorHs g 0 0 ((n : ℝ) + 1)) (x : ℝ) :
    HasDerivAt
      (fun t : ℝ => scalarH1ToContinuous g
        (tensorHsInclusion (by norm_num : (1 : ℝ) ≤ (n : ℝ) + 1) u)
        (t : AddCircle (1 : ℝ)))
      (scalarH1ToContinuous g
        (tensorHsInclusion (by exact_mod_cast hn)
          (parameterDerivativeHs g n u)) (x : AddCircle (1 : ℝ))) x := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := hasDerivAt_scalarH1ToContinuous g
    (tensorHsInclusion (by norm_num; linarith : ((1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 1) u) x
  have hder := parameterDerivativeHs_tensorHsInclusion g (n := 1) (m := n)
    hn u
  rw [hder, ← tensorHsInclusion_trans_apply] at h
  simpa only [← tensorHsInclusion_trans_apply] using h

theorem contDiff_scalarH1ToContinuous
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (n : ℕ) (u : TensorHs g 0 0 ((n : ℝ) + 1)) :
    ContDiff ℝ n (fun t : ℝ => scalarH1ToContinuous g
      (tensorHsInclusion (by norm_num : (1 : ℝ) ≤ (n : ℝ) + 1) u)
      (t : AddCircle (1 : ℝ))) := by
  induction n with
  | zero =>
      apply contDiff_zero.mpr
      exact (scalarH1ToContinuous g
        (tensorHsInclusion (by norm_num) u)).continuous.comp
        (AddCircle.continuous_mk' 1)
  | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨?_, ?_, ?_⟩
      · intro x
        exact (hasDerivAt_scalarH1ToContinuous_of_order g (by omega) u x).differentiableAt
      · norm_num
      · have hderiv : deriv (fun t : ℝ => scalarH1ToContinuous g
          (tensorHsInclusion (by norm_num; positivity : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1) u)
          (t : AddCircle (1 : ℝ))) =
          (fun t : ℝ => scalarH1ToContinuous g
            (tensorHsInclusion (by exact_mod_cast (show 1 ≤ n + 1 by omega))
              (parameterDerivativeHs g (n + 1) u))
            (t : AddCircle (1 : ℝ))) := by
            funext x
            exact (hasDerivAt_scalarH1ToContinuous_of_order g (by omega) u x).deriv
        rw [hderiv]
        have h := ih (tensorHsInclusion
          (by norm_num : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ))
          (parameterDerivativeHs g (n + 1) u))
        simpa only [← tensorHsInclusion_trans_apply] using h

theorem deriv_scalarH1ToContinuous
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n : ℕ} (hn : 1 ≤ n) (u : TensorHs g 0 0 ((n : ℝ) + 1)) :
    deriv (fun t : ℝ => scalarH1ToContinuous g
      (tensorHsInclusion (by norm_num : (1 : ℝ) ≤ (n : ℝ) + 1) u)
      (t : AddCircle (1 : ℝ))) =
      (fun t : ℝ => scalarH1ToContinuous g
        (tensorHsInclusion (by exact_mod_cast hn)
          (parameterDerivativeHs g n u)) (t : AddCircle (1 : ℝ))) := by
  funext x
  exact (hasDerivAt_scalarH1ToContinuous_of_order g hn u x).deriv

theorem contDiff_scalarH1PiToContinuous {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (n : ℕ) (u : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 1))) :
    ContDiff ℝ n (fun t : ℝ => scalarH1PiToContinuous g
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by norm_num : (1 : ℝ) ≤ (n : ℝ) + 1)) u)
      (t : AddCircle (1 : ℝ))) := by
  apply contDiff_pi.mpr
  intro i
  exact contDiff_scalarH1ToContinuous g n (u i)

theorem deriv_scalarH1PiToContinuous {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n : ℕ} (hn : 1 ≤ n)
    (u : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 1))) :
    deriv (fun t : ℝ => scalarH1PiToContinuous g
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by norm_num : (1 : ℝ) ≤ (n : ℝ) + 1)) u)
      (t : AddCircle (1 : ℝ))) =
      (fun t : ℝ => scalarH1PiToContinuous g
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
          tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by exact_mod_cast hn)) (parameterDerivativeHsPi g n u))
        (t : AddCircle (1 : ℝ))) := by
  funext x
  apply HasDerivAt.deriv
  apply hasDerivAt_pi.mpr
  intro i
  exact hasDerivAt_scalarH1ToContinuous_of_order g hn (u i) x

theorem tendstoUniformly_iteratedDeriv_scalarH1ToContinuous
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (n : ℕ) {α : Type*} {l : Filter α}
    {U : α → TensorHs g 0 0 ((n : ℝ) + 1)}
    {u : TensorHs g 0 0 ((n : ℝ) + 1)} (h : Filter.Tendsto U l (𝓝 u)) :
    TendstoUniformly
      (fun a => iteratedDeriv n (fun t : ℝ => scalarH1ToContinuous g
        (tensorHsInclusion (by norm_num : (1 : ℝ) ≤ (n : ℝ) + 1) (U a))
        (t : AddCircle (1 : ℝ))))
      (iteratedDeriv n (fun t : ℝ => scalarH1ToContinuous g
        (tensorHsInclusion (by norm_num : (1 : ℝ) ≤ (n : ℝ) + 1) u)
        (t : AddCircle (1 : ℝ)))) l := by
  induction n with
  | zero =>
      simp only [iteratedDeriv_zero]
      exact (ContinuousMap.tendsto_iff_tendstoUniformly.mp
        (((scalarH1ToContinuous g).continuous.comp
          (tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by norm_num : (1 : ℝ) ≤ (0 : ℕ) + 1)).continuous).tendsto u |>.comp h)).comp
          (fun t : ℝ => (t : AddCircle (1 : ℝ)))
  | succ n ih =>
      simp only [iteratedDeriv_succ', deriv_scalarH1ToContinuous g (show 1 ≤ n + 1 by omega)]
      let L := (tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ))).comp
          (parameterDerivativeHs g (n + 1))
      have hL := (L.continuous.tendsto u).comp h
      have hrec := ih hL
      simpa only [Function.comp_apply, L, ContinuousLinearMap.comp_apply,
        ← tensorHsInclusion_trans_apply] using hrec

theorem tendstoUniformly_iteratedDeriv_scalarH1PiToContinuous {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (n : ℕ) {α : Type*} {l : Filter α}
    {U : α → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 1))}
    {u : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 1))}
    (h : Filter.Tendsto U l (𝓝 u)) :
    TendstoUniformly
      (fun a => iteratedDeriv n (fun t : ℝ => scalarH1PiToContinuous g
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
          tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by norm_num : (1 : ℝ) ≤ (n : ℝ) + 1)) (U a))
        (t : AddCircle (1 : ℝ))))
      (iteratedDeriv n (fun t : ℝ => scalarH1PiToContinuous g
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
          tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by norm_num : (1 : ℝ) ≤ (n : ℝ) + 1)) u)
        (t : AddCircle (1 : ℝ)))) l := by
  induction n with
  | zero =>
      simp only [iteratedDeriv_zero]
      exact (ContinuousMap.tendsto_iff_tendstoUniformly.mp
        (((scalarH1PiToContinuous g).continuous.comp
          (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
            tensorHsInclusion (g := g) (r := 0) (s := 0)
              (by norm_num : (1 : ℝ) ≤ (0 : ℕ) + 1))).continuous).tendsto u |>.comp h)).comp
          (fun t : ℝ => (t : AddCircle (1 : ℝ)))
  | succ n ih =>
      simp only [iteratedDeriv_succ', deriv_scalarH1PiToContinuous g (show 1 ≤ n + 1 by omega)]
      let L := (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by norm_num : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ)))).comp
            (parameterDerivativeHsPi g (n + 1))
      have hL := (L.continuous.tendsto u).comp h
      have hrec := ih hL
      have heq (v : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((n + 1 : ℕ) : ℝ) + 1))) :
          ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
            tensorHsInclusion (g := g) (r := 0) (s := 0)
              (by norm_num : (1 : ℝ) ≤ (n : ℝ) + 1)) (L v) =
          ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
            tensorHsInclusion (g := g) (r := 0) (s := 0)
              (by exact_mod_cast (show 1 ≤ n + 1 by omega)))
            (parameterDerivativeHsPi g (n + 1) v) := by
        apply PiLp.ext
        intro i
        simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.piLpMap_apply]
        exact (tensorHsInclusion_trans_apply (by norm_num) (by norm_num) _).symm
      simpa only [Function.comp_apply, heq] using hrec

theorem continuous_iteratedDeriv_scalarH1ToContinuous
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    Continuous (fun p : TensorHs g 0 0 ((n : ℝ) + 1) × ℝ =>
      iteratedDeriv n (fun t : ℝ => scalarH1ToContinuous g
        (tensorHsInclusion (by norm_num : (1 : ℝ) ≤ (n : ℝ) + 1) p.1)
        (t : AddCircle (1 : ℝ))) p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (tendstoUniformly_iteratedDeriv_scalarH1ToContinuous g n
    (continuous_fst.tendsto p)).tendsto_comp
      ((contDiff_scalarH1ToContinuous g n p.1).continuous_iteratedDeriv' n).continuousAt
      (continuous_snd.tendsto p)

theorem continuous_iteratedDeriv_scalarH1PiToContinuous {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    Continuous (fun p : (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 1))) × ℝ =>
      iteratedDeriv n (fun t : ℝ => scalarH1PiToContinuous g
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
          tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by norm_num : (1 : ℝ) ≤ (n : ℝ) + 1)) p.1)
        (t : AddCircle (1 : ℝ))) p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (tendstoUniformly_iteratedDeriv_scalarH1PiToContinuous g n
    (continuous_fst.tendsto p)).tendsto_comp
      ((contDiff_scalarH1PiToContinuous g n p.1).continuous_iteratedDeriv' n).continuousAt
      (continuous_snd.tendsto p)


theorem contDiff_and_continuousOn_iteratedDeriv_scalarH1PiToContinuous
    {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (n : ℕ) {s : Set X}
    (u : X → PiLp 2 (fun _ : ι => TensorHs g 0 0 1))
    (w : X → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 1)))
    (hw : ContinuousOn w s)
    (hwu : ∀ t ∈ s, ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : (1 : ℝ) ≤ (n : ℝ) + 1)) (w t) = u t) :
    let f := fun t (x : ℝ) => scalarH1PiToContinuous g (u t)
      (x : AddCircle (1 : ℝ))
    (∀ t ∈ s, ContDiff ℝ n (f t)) ∧
      ContinuousOn (fun p : X × ℝ => iteratedDeriv n (f p.1) p.2)
        (s ×ˢ Set.univ) := by
  intro f
  have hf (t : X) (ht : t ∈ s) : f t = fun x : ℝ =>
      scalarH1PiToContinuous g
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
          tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by norm_num : (1 : ℝ) ≤ (n : ℝ) + 1)) (w t))
        (x : AddCircle (1 : ℝ)) := by
    rw [hwu t ht]
  constructor
  · intro t ht
    rw [hf t ht]
    exact contDiff_scalarH1PiToContinuous g n (w t)
  · have hW : ContinuousOn (fun p : X × ℝ => (w p.1, p.2))
        (s ×ˢ Set.univ) :=
      (hw.comp (s := s ×ˢ Set.univ) continuousOn_fst (fun _ h => h.1)).prodMk continuousOn_snd
    have h := (continuous_iteratedDeriv_scalarH1PiToContinuous g n).comp_continuousOn hW
    apply h.congr
    intro p hp
    dsimp only [Function.comp_apply]
    rw [hf p.1 hp.1]

end AddCircle
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Scalar/AddCircleFiniteRegularity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Scalar/AddCircleIteratedDerivative.lean ======
section


noncomputable section
open scoped Manifold ContDiff
namespace AddCircle
open DifferentialGeometry
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

def iteratedParameterDerivativeHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (n : ℕ) : (k : ℕ) →
      TensorHs g 0 0 ((n + k : ℕ) : ℝ) →L[ℝ] TensorHs g 0 0 (n : ℝ)
  | 0 => ContinuousLinearMap.id ℝ _
  | k + 1 => (iteratedParameterDerivativeHs g n k).comp
      ((parameterDerivativeHs g (n + k)).comp
        (tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by push_cast; linarith :
            ((n + k : ℕ) : ℝ) + 1 ≤ ((n + (k + 1) : ℕ) : ℝ))))

@[simp] theorem iteratedParameterDerivativeHs_zero
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    iteratedParameterDerivativeHs g n 0 = ContinuousLinearMap.id ℝ _ := rfl

theorem iteratedParameterDerivativeHs_succ_apply
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n k : ℕ)
    (u : TensorHs g 0 0 ((n + (k + 1) : ℕ) : ℝ)) :
    iteratedParameterDerivativeHs g n (k + 1) u =
      iteratedParameterDerivativeHs g n k
        (parameterDerivativeHs g (n + k)
          (tensorHsInclusion (by push_cast; linarith :
            ((n + k : ℕ) : ℝ) + 1 ≤ ((n + (k + 1) : ℕ) : ℝ)) u)) := rfl

theorem iteratedParameterDerivativeHs_apply_ccTensorToHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n k : ℕ)
    (S : SmoothCcTensor g 0 0) :
    iteratedParameterDerivativeHs g n k (ccTensorToHs g 0 ((n + k : ℕ) : ℝ) S) =
      ccTensorToHs g 0 (n : ℝ) ((parameterDerivativeCcTensor g)^[k] S) := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
      simp only [iteratedParameterDerivativeHs_succ_apply,
        tensorHsInclusion_ccTensorToHs, parameterDerivativeHs_apply_ccTensorToHs,
        ih, Function.iterate_succ_apply]

theorem iteratedParameterDerivativeHs_tensorHsInclusion
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n m : ℕ} (h : n ≤ m) (k : ℕ)
    (u : TensorHs g 0 0 ((m + k : ℕ) : ℝ)) :
    iteratedParameterDerivativeHs g n k
        (tensorHsInclusion (by exact_mod_cast Nat.add_le_add_right h k :
          ((n + k : ℕ) : ℝ) ≤ ((m + k : ℕ) : ℝ)) u) =
      tensorHsInclusion (by exact_mod_cast h : (n : ℝ) ≤ (m : ℝ))
        (iteratedParameterDerivativeHs g m k u) := by
  let L := (iteratedParameterDerivativeHs g n k).comp
    (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast Nat.add_le_add_right h k :
        ((n + k : ℕ) : ℝ) ≤ ((m + k : ℕ) : ℝ)))
  let R := (tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by exact_mod_cast h : (n : ℝ) ≤ (m : ℝ))).comp
      (iteratedParameterDerivativeHs g m k)
  have heq : (L : _ → _) = R :=
    (ccToHsLin_dense g 0 (by positivity : (0 : ℝ) ≤ ((m + k : ℕ) : ℝ))).equalizer
      L.continuous R.continuous (by
        funext S
        simp only [L, R, Function.comp_apply, ContinuousLinearMap.comp_apply,
          ccToHsLin_apply, tensorHsInclusion_ccTensorToHs,
          iteratedParameterDerivativeHs_apply_ccTensorToHs])
  exact congrFun heq u

theorem parameterDerivativeHs_iteratedParameterDerivativeHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n k : ℕ)
    (u : TensorHs g 0 0 ((n + (k + 1) : ℕ) : ℝ)) :
    parameterDerivativeHs g n
        (tensorHsInclusion (by push_cast; rfl : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ))
          (iteratedParameterDerivativeHs g (n + 1) k
            (tensorHsInclusion (by push_cast; linarith :
              ((n + 1 + k : ℕ) : ℝ) ≤ ((n + (k + 1) : ℕ) : ℝ)) u))) =
      iteratedParameterDerivativeHs g n (k + 1) u := by
  let L := (parameterDerivativeHs g n).comp
    ((tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; rfl : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ))).comp
        ((iteratedParameterDerivativeHs g (n + 1) k).comp
          (tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by push_cast; linarith :
              ((n + 1 + k : ℕ) : ℝ) ≤ ((n + (k + 1) : ℕ) : ℝ)))))
  let R := iteratedParameterDerivativeHs g n (k + 1)
  have heq : (L : _ → _) = R :=
    (ccToHsLin_dense g 0 (by positivity :
      (0 : ℝ) ≤ ((n + (k + 1) : ℕ) : ℝ))).equalizer L.continuous R.continuous (by
        funext S
        simp only [L, R, Function.comp_apply, ContinuousLinearMap.comp_apply,
          ccToHsLin_apply, tensorHsInclusion_ccTensorToHs,
          iteratedParameterDerivativeHs_apply_ccTensorToHs,
          parameterDerivativeHs_apply_ccTensorToHs, Function.iterate_succ_apply'])
  exact congrFun heq u

theorem parameterSecondDerivativeHs_iteratedParameterDerivativeHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n k : ℕ)
    (u : TensorHs g 0 0 ((n + (k + 2) : ℕ) : ℝ)) :
    parameterSecondDerivativeHs g n
        (tensorHsInclusion (by push_cast; rfl : (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ))
          (iteratedParameterDerivativeHs g (n + 2) k
            (tensorHsInclusion (by push_cast; linarith :
              ((n + 2 + k : ℕ) : ℝ) ≤ ((n + (k + 2) : ℕ) : ℝ)) u))) =
      iteratedParameterDerivativeHs g n (k + 2) u := by
  let L := (parameterSecondDerivativeHs g n).comp
    ((tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; rfl : (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ))).comp
        ((iteratedParameterDerivativeHs g (n + 2) k).comp
          (tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by push_cast; linarith :
              ((n + 2 + k : ℕ) : ℝ) ≤ ((n + (k + 2) : ℕ) : ℝ)))))
  let R := iteratedParameterDerivativeHs g n (k + 2)
  have heq : (L : _ → _) = R :=
    (ccToHsLin_dense g 0 (by positivity :
      (0 : ℝ) ≤ ((n + (k + 2) : ℕ) : ℝ))).equalizer L.continuous R.continuous (by
        funext S
        simp only [L, R, Function.comp_apply, ContinuousLinearMap.comp_apply,
          ccToHsLin_apply, tensorHsInclusion_ccTensorToHs,
          iteratedParameterDerivativeHs_apply_ccTensorToHs,
          parameterSecondDerivativeHs_apply_ccTensorToHs, Function.iterate_succ_apply'])
  exact congrFun heq u

theorem scalarH1ToContinuous_iteratedParameterDerivativeHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    (u : TensorHs g 0 0 ((n + k : ℕ) : ℝ)) :
    (fun x : ℝ => scalarH1ToContinuous g
      (tensorHsInclusion (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ))
        (iteratedParameterDerivativeHs g n k u)) (x : AddCircle (1 : ℝ))) =
      iteratedDeriv k (fun x : ℝ => scalarH1ToContinuous g
        (tensorHsInclusion (by exact_mod_cast (show 1 ≤ n + k by omega) :
          (1 : ℝ) ≤ ((n + k : ℕ) : ℝ)) u) (x : AddCircle (1 : ℝ))) := by
  induction k with
  | zero =>
      simp only [iteratedDeriv_zero, iteratedParameterDerivativeHs_zero,
        ContinuousLinearMap.id_apply]
  | succ k ih =>
      let U := tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; linarith :
          ((n + k : ℕ) : ℝ) + 1 ≤ ((n + (k + 1) : ℕ) : ℝ)) u
      let v := parameterDerivativeHs g (n + k) U
      have hder := deriv_scalarH1ToContinuous g (show 1 ≤ n + k by omega) U
      have hrec := ih v
      rw [iteratedDeriv_succ']
      rw [show (fun x : ℝ => scalarH1ToContinuous g
          (tensorHsInclusion (by exact_mod_cast (show 1 ≤ n + (k + 1) by omega) :
            (1 : ℝ) ≤ ((n + (k + 1) : ℕ) : ℝ)) u) (x : AddCircle (1 : ℝ))) =
          (fun x : ℝ => scalarH1ToContinuous g
            (tensorHsInclusion (by
              have hn0 : (0 : ℝ) ≤ ((n + k : ℕ) : ℝ) := Nat.cast_nonneg _
              linarith : (1 : ℝ) ≤ ((n + k : ℕ) : ℝ) + 1) U)
              (x : AddCircle (1 : ℝ))) by
            simp only [U, ← tensorHsInclusion_trans_apply]]
      rw [hder]
      exact hrec


end AddCircle

end

noncomputable section
open scoped Manifold ContDiff
namespace AddCircle
open DifferentialGeometry
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

theorem iteratedParameterDerivativeHs_parameterSecondDerivativeHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n k : ℕ)
    (u : TensorHs g 0 0 (((n + k : ℕ) : ℝ) + 2)) :
    iteratedParameterDerivativeHs g n k (parameterSecondDerivativeHs g (n + k) u) =
      parameterSecondDerivativeHs g n
        (tensorHsInclusion (by push_cast; rfl : (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ))
          (iteratedParameterDerivativeHs g (n + 2) k
            (tensorHsInclusion (by push_cast; linarith :
              ((n + 2 + k : ℕ) : ℝ) ≤ ((n + k : ℕ) : ℝ) + 2) u))) := by
  let L := (iteratedParameterDerivativeHs g n k).comp
    (parameterSecondDerivativeHs g (n + k))
  let R := (parameterSecondDerivativeHs g n).comp
    ((tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; rfl : (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ))).comp
        ((iteratedParameterDerivativeHs g (n + 2) k).comp
          (tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by push_cast; linarith :
              ((n + 2 + k : ℕ) : ℝ) ≤ ((n + k : ℕ) : ℝ) + 2))))
  have heq : (L : _ → _) = R :=
    (ccToHsLin_dense g 0 (by positivity :
      (0 : ℝ) ≤ ((n + k : ℕ) : ℝ) + 2)).equalizer L.continuous R.continuous (by
        funext S
        simp only [L, R, Function.comp_apply, ContinuousLinearMap.comp_apply,
          ccToHsLin_apply, tensorHsInclusion_ccTensorToHs,
          iteratedParameterDerivativeHs_apply_ccTensorToHs,
          parameterSecondDerivativeHs_apply_ccTensorToHs]
        apply congrArg (ccTensorToHs g 0 (n : ℝ))
        calc
          _ = (parameterDerivativeCcTensor g)^[k + 2] S := by
            simp only [Function.iterate_succ_apply]
          _ = _ := by simp only [Function.iterate_succ_apply']
    )
  exact congrFun heq u

end AddCircle
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Scalar/AddCircleIteratedDerivative.lean ======
