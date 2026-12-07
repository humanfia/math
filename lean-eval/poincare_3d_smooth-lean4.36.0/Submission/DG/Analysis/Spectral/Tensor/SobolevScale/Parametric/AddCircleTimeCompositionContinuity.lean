-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Scalar/AddCircleFirstJet.lean, DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/AddCircleTimeComposition.lean, DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/AddCircleTimeTameComposition.lean, DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/AddCircleTimeCompositionContinuity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleClassicalDerivative
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Parametric.AddCircleLpCompositionContinuity
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Parametric.TimeComposition
import Submission.DG.Analysis.Integration.Lp.PiLp
import Submission.DG.Analysis.Parabolic.TimeSobolev.Bochner.AffineMajorant
import Submission.DG.Analysis.Parabolic.TimeSobolev.Bochner.L2
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Scalar/AddCircleFirstJet.lean ======
section


noncomputable section
open scoped Manifold ContDiff

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Integral.L2

variable {ι : Type*}
private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

def firstJetHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 1)) →L[ℝ]
      PiLp 2 (fun _ : ι ⊕ ι => TensorHs g 0 0 (n : ℝ)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ⊕ ι => TensorHs g 0 0 (n : ℝ))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => match j with
      | .inl i =>
          (tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)).comp
              (PiLp.proj 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 1)) i)
      | .inr i =>
          (parameterDerivativeHs g n).comp
            (PiLp.proj 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 1)) i))

@[simp] theorem firstJetHs_inl
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (u : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 1))) (i : ι) :
    firstJetHs g n u (.inl i) =
      tensorHsInclusion (show (n : ℝ) ≤ (n : ℝ) + 1 by linarith) (u i) := rfl

@[simp] theorem firstJetHs_inr
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (u : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 1))) (i : ι) :
    firstJetHs g n u (.inr i) = parameterDerivativeHs g n (u i) := rfl

theorem firstJetHs_injective
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    Function.Injective (firstJetHs (ι := ι) g n) := by
  intro u v huv
  apply PiLp.ext
  intro i
  exact tensorHsInclusion_injective (show (n : ℝ) ≤ (n : ℝ) + 1 by linarith)
    (congrArg (fun w => w (.inl i)) huv)

theorem firstJetHs_apply_ccTensorToHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (S : ι → SmoothCcTensor g 0 0) :
    firstJetHs g n (WithLp.toLp 2 (fun i => ccTensorToHs g 0 ((n : ℝ) + 1) (S i))) =
      WithLp.toLp 2 (fun j => ccTensorToHs g 0 (n : ℝ)
        (Sum.elim S (fun i => parameterDerivativeCcTensor g (S i)) j)) := by
  apply PiLp.ext
  intro j
  cases j with
  | inl i =>
    change tensorHsInclusion (show (n : ℝ) ≤ (n : ℝ) + 1 by linarith)
      (ccTensorToHs g 0 ((n : ℝ) + 1) (S i)) = ccTensorToHs g 0 (n : ℝ) (S i)
    rw [tensorHsInclusion_ccTensorToHs]
  | inr i => exact parameterDerivativeHs_apply_ccTensorToHs g n (S i)

theorem firstJetHs_comp_tensorHsInclusion
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {n m : ℕ} (h : n ≤ m) :
    (firstJetHs (ι := ι) g n).comp
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
          tensorHsInclusion (g := g) (r := 0) (s := 0)
            (show (n : ℝ) + 1 ≤ (m : ℝ) + 1 by exact_mod_cast Nat.add_le_add_right h 1))) =
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι ⊕ ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (show (n : ℝ) ≤ (m : ℝ) by exact_mod_cast h))).comp
            (firstJetHs g m) := by
  apply ContinuousLinearMap.ext
  intro u
  apply PiLp.ext
  intro j
  cases j with
  | inl i =>
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.piLpMap_apply,
      firstJetHs_inl]
    apply TensorHs.ext
    rfl
  | inr i => exact parameterDerivativeHs_tensorHsInclusion g h (u i)

end AddCircle
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Scalar/AddCircleFirstJet.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/AddCircleTimeComposition.lean ======
section


noncomputable section
open scoped Manifold ContDiff NNReal ENNReal

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Integral.L2

variable {ι : Type*} [Fintype ι]
private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

private def timeCoordinate
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (σ : ℝ) :
    ℝ × PiLp 2 (fun _ : ι => TensorHs g 0 0 σ) →L[ℝ]
      PiLp 2 (fun _ : Option ι => TensorHs g 0 0 σ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option ι => TensorHs g 0 0 σ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => match j with
      | none => ((ContinuousLinearMap.id ℝ ℝ).smulRight
          (ccTensorToHs g 0 σ (scalarCc g 1))).comp (ContinuousLinearMap.fst ℝ ℝ _)
      | some i => (PiLp.proj 2 (fun _ : ι => TensorHs g 0 0 σ) i).comp
        (ContinuousLinearMap.snd ℝ ℝ _))

private theorem timeCoordinate_eval
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (σ : ℝ) (hσ : 1 ≤ σ)
    (p : ℝ × PiLp 2 (fun _ : ι => TensorHs g 0 0 σ)) (x : AddCircle (1 : ℝ)) :
    scalarH1PiToContinuous g
      (ContinuousLinearMap.piLpMap 2 (fun _ : Option ι => tensorHsInclusion (g := g) (r := 0) (s := 0) hσ)
        (timeCoordinate g σ p)) x = fun j => match j with
          | none => p.1
          | some i => scalarH1ToContinuous g (tensorHsInclusion hσ (p.2 i)) x := by
  funext j
  cases j with
  | none =>
    change scalarH1ToContinuous g (tensorHsInclusion hσ (p.1 • ccTensorToHs g 0 σ (scalarCc g 1))) x = _
    rw [map_smul, tensorHsInclusion_ccTensorToHs, map_smul, scalarH1ToContinuous_one]
    simp only [ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]
  | some i => rfl

private theorem exists_scalar_time_composition_on_ball
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    (F : (Option ι → ℝ) → ℝ) {U : Set (Option ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U)
    (t0 : ℝ) (u0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1)))
    (hu0 : Set.range (fun x : AddCircle (1 : ℝ) => fun j => match j with
      | none => t0
      | some i => scalarH1ToContinuous g
        (tensorHsInclusion (by norm_num : (1 : ℝ) ≤ (k : ℝ) + 1) (u0 i)) x) ⊆ U) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ (k : ℝ) + 1)
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ≥0,
      ∃ N : Metric.ball (t0, u0) δ → TensorHs g 0 0 ((k : ℝ) + 1),
        LipschitzWith C N ∧
        (∀ p ∈ Metric.ball (t0, u0) δ,
          Set.range (fun x : AddCircle (1 : ℝ) => fun j => match j with
            | none => p.1
            | some i => scalarH1ToContinuous g (J (p.2 i)) x) ⊆ U) ∧
        ∀ p x, scalarH1ToContinuous g (J (N p)) x =
          F (fun j => match j with
            | none => p.1.1
            | some i => scalarH1ToContinuous g (J (p.1.2 i)) x) := by
  intro J
  have hbase : Set.range (scalarH1PiToContinuous g
      (ContinuousLinearMap.piLpMap 2 (fun _ : Option ι => J)
        (timeCoordinate g ((k : ℝ) + 1) (t0, u0)))) ⊆ U := by
    rintro z ⟨x, rfl⟩
    rw [timeCoordinate_eval]
    exact hu0 (Set.mem_range_self x)
  obtain ⟨r, hr, C, N, hN, hRange, hNe, _⟩ := exists_scalarHs_composition_on_ball
    g k F hF hU (timeCoordinate g ((k : ℝ) + 1) (t0, u0)) hbase
  have hnear : ∀ᶠ p in nhds (t0, u0),
      timeCoordinate g ((k : ℝ) + 1) p ∈
        Metric.ball (timeCoordinate g ((k : ℝ) + 1) (t0, u0)) r :=
    (timeCoordinate g ((k : ℝ) + 1)).continuous.continuousAt.eventually
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  obtain ⟨δ, hδ, hmap⟩ := Metric.eventually_nhds_iff.mp hnear
  let A : Metric.ball (t0, u0) δ →
      Metric.ball (timeCoordinate g ((k : ℝ) + 1) (t0, u0)) r :=
    fun p => ⟨timeCoordinate g ((k : ℝ) + 1) p, hmap p.2⟩
  have hA : LipschitzWith ‖timeCoordinate (ι := ι) g ((k : ℝ) + 1)‖₊ A := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    exact (timeCoordinate (ι := ι) g ((k : ℝ) + 1)).dist_le_opNorm p.1 q.1
  refine ⟨δ, hδ, C * ‖timeCoordinate (ι := ι) g ((k : ℝ) + 1)‖₊,
    fun p => N (A p), hN.comp hA, ?_, ?_⟩
  · intro p hp
    rintro z ⟨x, rfl⟩
    have h := hRange _ (hmap hp) (Set.mem_range_self x)
    simpa only [timeCoordinate_eval] using h
  · intro p x
    rw [hNe, timeCoordinate_eval]

theorem exists_scalarHs_time_composition_on_closedBall
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    (F : (Option ι → ℝ) → ℝ) {U : Set (Option ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U)
    (t0 : ℝ) (u0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1)))
    (hu0 : Set.range (fun x : AddCircle (1 : ℝ) => fun j => match j with
      | none => t0
      | some i => scalarH1ToContinuous g
        (tensorHsInclusion (by norm_num : (1 : ℝ) ≤ (k : ℝ) + 1) (u0 i)) x) ⊆ U) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ (k : ℝ) + 1)
    ∃ R : ℝ, 0 < R ∧ ∃ C : ℝ≥0,
      ∃ N : ℝ → Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1))) R →
        TensorHs g 0 0 ((k : ℝ) + 1),
      LipschitzWith C (fun p : ℝ × Metric.closedBall
        (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1))) R => N p.1 p.2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) R,
        ∀ u ∈ Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1))) R,
        Set.range (fun x : AddCircle (1 : ℝ) => fun j => match j with
          | none => t0 + t
          | some i => scalarH1ToContinuous g (J (u0 i + u i)) x) ⊆ U) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) R, ∀ u x,
        scalarH1ToContinuous g (J (N t u)) x = F (fun j => match j with
          | none => t0 + t
          | some i => scalarH1ToContinuous g (J (u0 i + u.1 i)) x) := by
  intro J
  obtain ⟨δ, hδ, C, N, hN, hRange, hNe⟩ := exists_scalar_time_composition_on_ball g k F hF hU t0 u0 hu0
  let R := δ / 2
  have hR : 0 < R := half_pos hδ
  let S := Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1))) R
  have hmap (p : ℝ × S) :
      (t0 + (Set.projIcc 0 R hR.le p.1 : ℝ), u0 + p.2.1) ∈ Metric.ball (t0, u0) δ := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · have hc := (Set.projIcc 0 R hR.le p.1).2
      simp only [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hc.1]
      exact hc.2.trans_lt (half_lt_self hδ)
    · have hu := p.2.2
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      rw [dist_eq_norm, add_sub_cancel_left]
      exact hu.trans_lt (half_lt_self hδ)
  let A : ℝ × S → Metric.ball (t0, u0) δ := fun p => ⟨_, hmap p⟩
  have hA : LipschitzWith 1 A := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    change dist (t0 + (Set.projIcc 0 R hR.le p.1 : ℝ), u0 + p.2.1)
      (t0 + (Set.projIcc 0 R hR.le q.1 : ℝ), u0 + q.2.1) ≤ (1 : ℝ) * dist p q
    rw [one_mul, Prod.dist_eq, Prod.dist_eq, dist_add_left, dist_add_left]
    apply max_le_max
    · simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq] using
        (LipschitzWith.projIcc hR.le).dist_le_mul p.1 q.1
    · exact le_rfl
  refine ⟨R, hR, C, fun t u => N (A (t,u)), ?_, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro p q
    exact (hN.dist_le_mul (A p) (A q)).trans
      (mul_le_mul_of_nonneg_left (by simpa only [NNReal.coe_one, one_mul] using hA.dist_le_mul p q) C.coe_nonneg)
  · intro t ht u hu
    have h := hRange _ (hmap (t, ⟨u, hu⟩))
    simpa only [Set.projIcc_of_mem hR.le ht, PiLp.add_apply] using h
  · intro t ht u x
    rw [hNe]
    congr 1
    funext j
    cases j with
    | none =>
        change t0 + (Set.projIcc 0 R hR.le t : ℝ) = t0 + t
        rw [Set.projIcc_of_mem hR.le ht]
    | some i => rfl


theorem exists_vectorHs_time_composition_on_closedBall
    {κ : Type*} [Fintype κ]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    (F : (Option ι → ℝ) → (κ → ℝ)) {U : Set (Option ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U)
    (t0 : ℝ) (u0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1)))
    (hu0 : Set.range (fun x : AddCircle (1 : ℝ) => fun j => match j with
      | none => t0
      | some i => scalarH1ToContinuous g
        (tensorHsInclusion (by norm_num : (1 : ℝ) ≤ (k : ℝ) + 1) (u0 i)) x) ⊆ U) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ (k : ℝ) + 1)
    ∃ R : ℝ, 0 < R ∧ ∃ C : ℝ≥0,
      ∃ N : ℝ → Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1))) R →
        PiLp 2 (fun _ : κ => TensorHs g 0 0 ((k : ℝ) + 1)),
      LipschitzWith C (fun p : ℝ × Metric.closedBall
        (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1))) R => N p.1 p.2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) R,
        ∀ u ∈ Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1))) R,
        Set.range (fun x : AddCircle (1 : ℝ) => fun j => match j with
          | none => t0 + t
          | some i => scalarH1ToContinuous g (J (u0 i + u i)) x) ⊆ U) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) R, ∀ u x i,
        scalarH1ToContinuous g (J (N t u i)) x = F (fun j => match j with
          | none => t0 + t
          | some i => scalarH1ToContinuous g (J (u0 i + u.1 i)) x) i := by
  intro J
  classical
  let Fj : Option (κ) → (Option ι → ℝ) → ℝ := fun j => match j with
    | none => fun _ => 0
    | some k => fun z => F z k
  have hFj (j : Option (κ)) : ContDiffOn ℝ ∞ (Fj j) U := by
    cases j with
    | none => exact contDiffOn_const
    | some k => exact contDiffOn_pi.mp hF k
  have hs (j : Option (κ)) := exists_scalarHs_time_composition_on_closedBall
    g k (Fj j) (hFj j) hU t0 u0 hu0
  choose r hr C Nj hNj hRange hEval using hs
  let R := (Finset.univ : Finset (Option (κ))).inf' Finset.univ_nonempty r
  have hR : 0 < R := (Finset.lt_inf'_iff Finset.univ_nonempty).2 (fun j _ => hr j)
  have hRle (j : Option (κ)) : R ≤ r j := Finset.inf'_le r (Finset.mem_univ j)
  let S := Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1))) R
  let incl (j : Option (κ)) : S → Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1))) (r j) :=
    fun u => ⟨u.1, (Metric.closedBall_subset_closedBall (hRle j)) u.2⟩
  let K : ℝ≥0 := Finset.univ.sup C
  have hCle (j : Option (κ)) : C j ≤ K := Finset.le_sup (Finset.mem_univ j)
  let f : ℝ × S → κ → TensorHs g 0 0 ((k : ℝ) + 1) := fun p j => Nj (some j) p.1 (incl (some j) p.2)
  have hf : LipschitzWith K f := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg K.coe_nonneg dist_nonneg)).2
    intro j
    have h := (hNj (some j)).dist_le_mul (p.1, incl (some j) p.2) (q.1, incl (some j) q.2)
    change dist (f p j) (f q j) ≤ (C (some j) : ℝ) * dist p q at h
    simpa only [Pi.sub_apply, dist_eq_norm] using h.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (hCle (some j))) dist_nonneg)
  let N : ℝ → S → PiLp 2 (fun _ : κ => TensorHs g 0 0 ((k : ℝ) + 1)) :=
    fun t u => WithLp.toLp 2 (f (t, u))
  have hN := (PiLp.lipschitzWith_toLp 2 (fun _ : κ => TensorHs g 0 0 ((k : ℝ) + 1))).comp hf
  refine ⟨R, hR, _, N, hN, ?_, ?_⟩
  · intro t ht u hu
    exact hRange none t ⟨ht.1, ht.2.trans (hRle none)⟩ u
      ((Metric.closedBall_subset_closedBall (hRle none)) hu)
  · intro t ht u x j
    exact hEval (some j) t ⟨ht.1, ht.2.trans (hRle (some j))⟩ (incl (some j) u) x


theorem exists_scalar_vectorHs_time_composition_on_closedBall
    {κ : Type*} [Fintype κ]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    (F : (Option ι → ℝ) → ℝ) (G : (Option ι → ℝ) → (κ → ℝ)) {U : Set (Option ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U) (hU : IsOpen U)
    (t0 : ℝ) (u0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1)))
    (hu0 : Set.range (fun x : AddCircle (1 : ℝ) => fun j => match j with
      | none => t0
      | some i => scalarH1ToContinuous g
        (tensorHsInclusion (by norm_num : (1 : ℝ) ≤ (k : ℝ) + 1) (u0 i)) x) ⊆ U) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ (k : ℝ) + 1)
    ∃ R : ℝ, 0 < R ∧ ∃ Cα CB : ℝ≥0,
      ∃ α : ℝ → Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1))) R →
        TensorHs g 0 0 ((k : ℝ) + 1),
      ∃ B : ℝ → Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1))) R →
        PiLp 2 (fun _ : κ => TensorHs g 0 0 ((k : ℝ) + 1)),
      LipschitzWith Cα (fun p : ℝ × Metric.closedBall
        (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1))) R => α p.1 p.2) ∧
      LipschitzWith CB (fun p : ℝ × Metric.closedBall
        (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1))) R => B p.1 p.2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) R,
        ∀ u ∈ Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1))) R,
        Set.range (fun x : AddCircle (1 : ℝ) => fun j => match j with
          | none => t0 + t
          | some i => scalarH1ToContinuous g (J (u0 i + u i)) x) ⊆ U) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) R, ∀ u x,
        scalarH1ToContinuous g (J (α t u)) x = F (fun j => match j with
          | none => t0 + t
          | some i => scalarH1ToContinuous g (J (u0 i + u.1 i)) x)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) R, ∀ u x j,
        scalarH1ToContinuous g (J (B t u j)) x = G (fun i => match i with
          | none => t0 + t
          | some i => scalarH1ToContinuous g (J (u0 i + u.1 i)) x) j := by
  intro J
  obtain ⟨r, hr, Cα, α, hα, hRange, hαeval⟩ :=
    exists_scalarHs_time_composition_on_closedBall g k F hF hU t0 u0 hu0
  obtain ⟨s, hs, CB, B, hB, _, hBeval⟩ :=
    exists_vectorHs_time_composition_on_closedBall g k G hG hU t0 u0 hu0
  let R := min r s
  have hR : 0 < R := lt_min hr hs
  let S := Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1))) R
  let inclα : S → Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1))) r :=
    fun u => ⟨u.1, (Metric.closedBall_subset_closedBall (min_le_left r s)) u.2⟩
  let inclB : S → Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1))) s :=
    fun u => ⟨u.1, (Metric.closedBall_subset_closedBall (min_le_right r s)) u.2⟩
  refine ⟨R, hR, Cα, CB, fun t u => α t (inclα u), fun t u => B t (inclB u), ?_, ?_, ?_, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro p q
    exact hα.dist_le_mul (p.1, inclα p.2) (q.1, inclα q.2)
  · apply LipschitzWith.of_dist_le_mul
    intro p q
    exact hB.dist_le_mul (p.1, inclB p.2) (q.1, inclB q.2)
  · intro t ht u hu
    exact hRange t ⟨ht.1, ht.2.trans (min_le_left r s)⟩ u
      ((Metric.closedBall_subset_closedBall (min_le_left r s)) hu)
  · intro t ht u x
    exact hαeval t ⟨ht.1, ht.2.trans (min_le_left r s)⟩ (inclα u) x
  · intro t ht u x j
    exact hBeval t ⟨ht.1, ht.2.trans (min_le_right r s)⟩ (inclB u) x j


def scalarHsTimeCoordinate
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (σ : ℝ) :
    ℝ × PiLp 2 (fun _ : ι => TensorHs g 0 0 σ) →L[ℝ]
      PiLp 2 (fun _ : Option ι => TensorHs g 0 0 σ) :=
  timeCoordinate g σ

omit [Fintype ι] in
theorem tensorHsInclusion_scalarHsTimeCoordinate
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {σ : ℝ} (hσ : 1 ≤ σ)
    (p : ℝ × PiLp 2 (fun _ : ι => TensorHs g 0 0 σ)) :
    ContinuousLinearMap.piLpMap 2 (fun _ : Option ι =>
      tensorHsInclusion (g := g) (r := 0) (s := 0) hσ)
        (scalarHsTimeCoordinate g σ p) =
      scalarH1TimeCoordinate g (p.1, ContinuousLinearMap.piLpMap 2
        (fun _ : ι => tensorHsInclusion (g := g) (r := 0) (s := 0) hσ) p.2) := by
  apply PiLp.ext
  intro j
  cases j with
  | none =>
    change tensorHsInclusion hσ (p.1 • ccTensorToHs g 0 σ (scalarCc g 1)) = _
    rw [map_smul, tensorHsInclusion_ccTensorToHs]
    rfl
  | some i => rfl

omit [Fintype ι] in
theorem tensorHsInclusion_scalarHsTimeCoordinate_eq
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {σ τ : ℝ} (h : σ ≤ τ)
    (p : ℝ × PiLp 2 (fun _ : ι => TensorHs g 0 0 τ)) :
    ContinuousLinearMap.piLpMap 2 (fun _ : Option ι =>
      tensorHsInclusion (g := g) (r := 0) (s := 0) h)
        (scalarHsTimeCoordinate g τ p) =
      scalarHsTimeCoordinate g σ (p.1, ContinuousLinearMap.piLpMap 2
        (fun _ : ι => tensorHsInclusion (g := g) (r := 0) (s := 0) h) p.2) := by
  apply PiLp.ext
  intro j
  cases j with
  | none =>
    change tensorHsInclusion h (p.1 • ccTensorToHs g 0 τ (DifferentialGeometry.Analysis.Sobolev.scalarCc g 1)) = _
    rw [map_smul, tensorHsInclusion_ccTensorToHs]
    rfl
  | some i => rfl


end AddCircle
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/AddCircleTimeComposition.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/AddCircleTimeTameComposition.lean ======
section


noncomputable section
open scoped Manifold ContDiff ENNReal BigOperators Topology
open MeasureTheory Filter Set

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {ι : Type*} [Fintype ι]
private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

theorem memLp_scalarHsTimeCoordinate_firstJetHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (n : ℕ) (T : ℝ)
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 1)))
    (u : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 1))) T) :
    MemLp (fun t => scalarHsTimeCoordinate g (n : ℝ)
      (t, firstJetHs g n (f₀ + u t))) 2 (timeMeasure T) := by
  let V := PiLp 2 (fun _ : ι ⊕ ι => TensorHs g 0 0 (n : ℝ))
  have ht : MemLp (fun t : ℝ => (t, (0 : V))) 2 (timeMeasure T) :=
    memLp_of_continuousOn (continuousOn_id.prodMk continuousOn_const)
  have hu : MemLp (fun t => f₀ + u t) 2 (timeMeasure T) :=
    (memLp_const f₀).add (Lp.memLp u)
  have hj := (firstJetHs (ι := ι) g n).comp_memLp' hu
  have hp : MemLp (fun t => (t, firstJetHs g n (f₀ + u t))) 2
      (timeMeasure T) := by
    have hh := ht.add ((ContinuousLinearMap.inr ℝ ℝ V).comp_memLp' hj)
    apply hh.ae_eq
    filter_upwards [] with t
    simp only [Function.comp_apply, Pi.add_apply, ContinuousLinearMap.inr_apply,
      Prod.mk_add_mk, add_zero, zero_add]
  have hf := (scalarHsTimeCoordinate (ι := ι ⊕ ι) g (n : ℝ)).comp_memLp' hp
  exact hf

theorem scalarHsTimeCoordinate_firstJetHs_ae_eq
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n : ℕ} (hn : 1 ≤ n) (T : ℝ)
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 1)))
    (u : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 1))) T)
    (w : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1))) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn)
    let K := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (show ((1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 1 by exact_mod_cast Nat.add_le_add_right hn 1))
    let L := ContinuousLinearMap.piLpMap 2 (fun _ : ι ⊕ ι =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
    w =ᵐ[timeMeasure T] (fun t => K (u t)) →
    (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) => J)
      (scalarHsTimeCoordinate g (n : ℝ) (t, firstJetHs g n (f₀ + u t)))) =ᵐ[timeMeasure T]
      (fun t => scalarH1TimeCoordinate g (t, L (firstJetHs g 1 (K f₀ + w t)))) := by
  intro J K L hw
  filter_upwards [hw] with t ht
  rw [tensorHsInclusion_scalarHsTimeCoordinate]
  congr 1
  apply Prod.ext
  · rfl
  · have hh := congrArg (fun A => A (f₀ + u t))
      (firstJetHs_comp_tensorHsInclusion (ι := ι) g hn)
    change firstJetHs g 1 (K (f₀ + u t)) =
      ContinuousLinearMap.piLpMap 2 (fun _ : ι ⊕ ι =>
        tensorHsInclusion (show ((1 : ℕ) : ℝ) ≤ (n : ℝ) by exact_mod_cast hn))
          (firstJetHs g n (f₀ + u t)) at hh
    rw [map_add, ← ht] at hh
    rw [hh]
    apply PiLp.ext
    intro j
    apply TensorHs.ext
    rfl

theorem exists_timeL2_scalarH2_composition_firstJet
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (T : ℝ)
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((2 : ℕ) : ℝ) + 1)))
    (u : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((2 : ℕ) : ℝ) + 1))) T)
    (w : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)))
    (hw : ContinuousOn w (Icc 0 T))
    (F : (Option (ι ⊕ ι) → ℝ) → ℝ) {S : Set (Option (ι ⊕ ι) → ℝ)}
    (hF : ContDiffOn ℝ ∞ F S) (hS : IsOpen S)
    (a : ℝ → TensorHs g 0 0 1) (ha : AEStronglyMeasurable a (timeMeasure T)) :
    let K := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ ((2 : ℕ) : ℝ) + 1))
    let L := ContinuousLinearMap.piLpMap 2 (fun _ : ι ⊕ ι =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
    let q := fun t => scalarH1TimeCoordinate g (t, L (firstJetHs g 1 (K f₀ + w t)))
    w =ᵐ[timeMeasure T] (fun t => K (u t)) →
    (∀ t ∈ Icc 0 T, range (scalarH1PiToContinuous g (q t)) ⊆ S) →
    (∀ᵐ t ∂timeMeasure T, ∀ x, scalarH1ToContinuous g (a t) x =
      F (scalarH1PiToContinuous g (q t) x)) →
    ∃ a₂ : timeL2 (TensorHs g 0 0 2) T,
      (fun t => tensorHsInclusion (by norm_num : (1 : ℝ) ≤ 2) (a₂ t)) =ᵐ[timeMeasure T] a := by
  classical
  intro K L q hwu hRange hEval
  let V := fun t => scalarHsTimeCoordinate g ((2 : ℕ) : ℝ)
    (t, firstJetHs g 2 (f₀ + u t))
  let P := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) =>
    tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (2 : ℝ) ≤ ((2 : ℕ) : ℝ)))
  let v := fun t => P (V t)
  have hV := memLp_scalarHsTimeCoordinate_firstJetHs g 2 T f₀ u
  have hv := P.comp_memLp' hV
  have hproject := scalarHsTimeCoordinate_firstJetHs_ae_eq g (by decide : 1 ≤ 2)
    T f₀ u w hwu
  let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : (1 : ℝ) ≤ 2)
  let Q := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) => J)
  have hqv : (fun t => Q (v t)) =ᵐ[timeMeasure T] q := by
    filter_upwards [hproject] with t ht
    refine Eq.trans ?_ ht
    apply PiLp.ext
    intro j
    apply TensorHs.ext
    rfl
  have hq : ContinuousOn q (Icc 0 T) := by
    exact (scalarH1TimeCoordinate g).continuous.comp_continuousOn
      (continuousOn_id.prodMk (L.continuous.comp_continuousOn
        ((firstJetHs g 1).continuous.comp_continuousOn (continuousOn_const.add hw))))
  let e : Icc (0 : ℝ) T × AddCircle (1 : ℝ) → (Option (ι ⊕ ι) → ℝ) :=
    fun p => scalarH1PiToContinuous g (q p.1) p.2
  have he : Continuous e := by
    have hqr : Continuous (fun t : Icc (0 : ℝ) T => q t) := continuousOn_iff_continuous_domRestrict.mp hq
    exact continuous_eval.comp
      (((scalarH1PiToContinuous g).continuous.comp (hqr.comp continuous_fst)).prodMk
        continuous_snd)
  have hcompact : IsCompact (range e) := isCompact_range he
  have hsub : range e ⊆ S := by
    rintro y ⟨⟨t, x⟩, rfl⟩
    exact hRange t t.2 (mem_range_self x)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  have ht : ∀ᵐ t ∂timeMeasure T, t ∈ Icc 0 T :=
    ae_restrict_mem measurableSet_Icc
  apply exists_lp_scalarH2_composition_of_h1_bound (timeMeasure T) g F hF hS
    hcompact hsub hv ha (R := (Fintype.card (Option (ι ⊕ ι)) : ℝ) * C)
  · filter_upwards [ht, hqv] with t htt hqt
    change range (scalarH1PiToContinuous g (Q (v t))) ⊆ range e
    rw [hqt]
    rintro y ⟨x, rfl⟩
    exact ⟨(⟨t, htt⟩, x), rfl⟩
  · filter_upwards [ht, hqv] with t htt hqt
    change (∑ i, ‖Q (v t) i‖) ≤ _
    rw [hqt]
    calc
      _ ≤ ∑ _i : Option (ι ⊕ ι), ‖q t‖ :=
        Finset.sum_le_sum (fun i _ => PiLp.norm_apply_le _ i)
      _ = (Fintype.card (Option (ι ⊕ ι)) : ℝ) * ‖q t‖ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hC t htt) (by positivity)
  · filter_upwards [hEval, hqv] with t het hqt
    change ∀ x, scalarH1ToContinuous g (a t) x =
      F (scalarH1PiToContinuous g (Q (v t)) x)
    rw [hqt]
    exact het

theorem exists_timeL2_scalarH2_composition_firstJet_norm_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((2 : ℕ) : ℝ) + 1)))
    (F : (Option (ι ⊕ ι) → ℝ) → ℝ) {S K : Set (Option (ι ⊕ ι) → ℝ)}
    (hF : ContDiffOn ℝ ∞ F S) (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    (R : ℝ) :
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : (2 : ℝ) ≤ ((2 : ℕ) : ℝ)))
    let V := fun t z => P (scalarHsTimeCoordinate g ((2 : ℕ) : ℝ)
      (t, firstJetHs g 2 z))
    let Q := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : (1 : ℝ) ≤ 2))
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, T ≤ 1 →
      ∀ u : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((2 : ℕ) : ℝ) + 1))) T,
      ∀ a : ℝ → TensorHs g 0 0 1, AEStronglyMeasurable a (timeMeasure T) →
      (∀ᵐ t ∂timeMeasure T, range (scalarH1PiToContinuous g (Q (V t (f₀ + u t)))) ⊆ K) →
      (∀ᵐ t ∂timeMeasure T, (∑ i, ‖Q (V t (f₀ + u t)) i‖) ≤ R) →
      (∀ᵐ t ∂timeMeasure T, ∀ x, scalarH1ToContinuous g (a t) x =
        F (scalarH1PiToContinuous g (Q (V t (f₀ + u t))) x)) →
      ∃ a₂ : timeL2 (TensorHs g 0 0 2) T,
        (fun t => tensorHsInclusion (by norm_num : (1 : ℝ) ≤ 2) (a₂ t)) =ᵐ[timeMeasure T] a ∧
        ‖a₂‖ ≤ C * (Real.sqrt T + ‖u‖) := by
  classical
  intro P V Q
  obtain ⟨C₀, hC₀, hc⟩ := exists_lp_scalarH2_composition_bound_of_h1_bound
    (Ω := ℝ) g F hF hS hK hKS R
  let X := PiLp 2 (fun _ : ι => TensorHs g 0 0 (((2 : ℕ) : ℝ) + 1))
  let H : ℝ × X →L[ℝ] PiLp 2 (fun _ : Option (ι ⊕ ι) => TensorHs g 0 0 2) :=
    P.comp ((scalarHsTimeCoordinate g ((2 : ℕ) : ℝ)).comp
      ((ContinuousLinearMap.fst ℝ ℝ X).prod
        ((firstJetHs g 2).comp (ContinuousLinearMap.snd ℝ ℝ X))))
  let c := (Fintype.card (Option (ι ⊕ ι)) : ℝ)
  let B := ‖H‖ * (2 + ‖f₀‖)
  have hc₀ : 0 ≤ c := Nat.cast_nonneg _
  have hB : 0 ≤ B := mul_nonneg (norm_nonneg _) (by positivity)
  let C := C₀ * (1 + c * B)
  have hC : 0 ≤ C := mul_nonneg hC₀ (by positivity)
  refine ⟨C, hC, ?_⟩
  intro T hT u a ha hRange hBound hEval
  have hraw := memLp_scalarHsTimeCoordinate_firstJetHs g 2 T f₀ u
  have hmem := P.comp_memLp' hraw
  obtain ⟨a₂, ha₂, hnorm⟩ := hc (timeMeasure T) hmem a ha hRange hBound hEval
  refine ⟨a₂, ha₂, ?_⟩
  have ht : ∀ᵐ t ∂timeMeasure T, t ∈ Icc 0 T :=
    ae_restrict_mem measurableSet_Icc
  have hpoint : ∀ᵐ t ∂timeMeasure T, ‖a₂ t‖ ≤ C * (1 + ‖u t‖) := by
    filter_upwards [hnorm, ht] with t hnt htt
    have hp : ‖(t, f₀ + u t)‖ ≤ 1 + ‖f₀‖ + ‖u t‖ := by
      rw [Prod.norm_def]
      apply max_le
      · rw [Real.norm_eq_abs, abs_of_nonneg htt.1]
        exact (htt.2.trans hT).trans (by linarith [norm_nonneg f₀, norm_nonneg (u t)])
      · exact (norm_add_le _ _).trans (by linarith)
    have hV : ‖V t (f₀ + u t)‖ ≤ B * (1 + ‖u t‖) := by
      change ‖H (t, f₀ + u t)‖ ≤ _
      calc
        _ ≤ ‖H‖ * ‖(t, f₀ + u t)‖ := H.le_opNorm _
        _ ≤ ‖H‖ * (1 + ‖f₀‖ + ‖u t‖) :=
          mul_le_mul_of_nonneg_left hp (norm_nonneg _)
        _ ≤ B * (1 + ‖u t‖) := by
          dsimp only [B]
          nlinarith [norm_nonneg H, norm_nonneg f₀, norm_nonneg (u t),
            mul_nonneg (norm_nonneg H) (mul_nonneg (norm_nonneg f₀) (norm_nonneg (u t)))]
    have hsum : (∑ i, ‖V t (f₀ + u t) i‖) ≤ c * ‖V t (f₀ + u t)‖ := by
      calc
        _ ≤ ∑ _i : Option (ι ⊕ ι), ‖V t (f₀ + u t)‖ :=
          Finset.sum_le_sum (fun i _ => PiLp.norm_apply_le _ i)
        _ = _ := by simp [c]
    calc
      ‖a₂ t‖ ≤ C₀ * (1 + ∑ i, ‖V t (f₀ + u t) i‖) := hnt
      _ ≤ C₀ * (1 + c * (B * (1 + ‖u t‖))) :=
        mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (hsum.trans (mul_le_mul_of_nonneg_left hV hc₀))) hC₀
      _ ≤ C * (1 + ‖u t‖) := by
        dsimp only [C]
        nlinarith [mul_nonneg hC₀ (norm_nonneg (u t))]
  calc
    ‖a₂‖ ≤ C * ‖u‖ + Real.sqrt T * C := by
      apply timeL2_norm_le_of_ae_affine_bound a₂ u hC hC
      filter_upwards [hpoint] with t htt
      nlinarith [htt]
    _ = C * (Real.sqrt T + ‖u‖) := by ring

theorem scalarHsTimeCoordinate_firstJetHs_inclusion_ae_eq
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n m : ℕ} (h : n ≤ m) (T : ℝ)
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((m : ℝ) + 1)))
    (u : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((m : ℝ) + 1))) T)
    (w : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 1))) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (show (n : ℝ) ≤ (m : ℝ) by exact_mod_cast h)
    let K := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (show (n : ℝ) + 1 ≤ (m : ℝ) + 1 by exact_mod_cast Nat.add_le_add_right h 1))
    w =ᵐ[timeMeasure T] (fun t => K (u t)) →
    (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) => J)
      (scalarHsTimeCoordinate g (m : ℝ) (t, firstJetHs g m (f₀ + u t)))) =ᵐ[timeMeasure T]
      (fun t => scalarHsTimeCoordinate g (n : ℝ) (t, firstJetHs g n (K f₀ + w t))) := by
  intro J K hw
  filter_upwards [hw] with t ht
  rw [tensorHsInclusion_scalarHsTimeCoordinate_eq]
  congr 1
  apply Prod.ext
  · rfl
  · have hh := congrArg (fun A => A (f₀ + u t))
      (firstJetHs_comp_tensorHsInclusion (ι := ι) g h)
    change firstJetHs g n (K (f₀ + u t)) =
      ContinuousLinearMap.piLpMap 2 (fun _ : ι ⊕ ι => J)
        (firstJetHs g m (f₀ + u t)) at hh
    rw [map_add, ← ht] at hh
    exact hh.symm

theorem exists_timeL2_scalarHs_composition_firstJet
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) (T : ℝ)
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1)))
    (u : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1))) T)
    (w : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 1 : ℕ) : ℝ) + 1)))
    (hw : ContinuousOn w (Icc 0 T))
    (F : (Option (ι ⊕ ι) → ℝ) → ℝ) {S : Set (Option (ι ⊕ ι) → ℝ)}
    (hF : ContDiffOn ℝ ∞ F S) (hS : IsOpen S)
    (a : ℝ → TensorHs g 0 0 ((k : ℝ) + 1))
    (ha : AEStronglyMeasurable a (timeMeasure T)) :
    let K := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; linarith : ((k + 1 : ℕ) : ℝ) + 1 ≤ ((k + 2 : ℕ) : ℝ) + 1))
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (1 : ℝ) ≤ (k : ℝ) + 1)
    let L := ContinuousLinearMap.piLpMap 2 (fun _ : ι ⊕ ι =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; have := Nat.cast_nonneg (α := ℝ) k; linarith :
          (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)))
    let q := fun t => scalarH1TimeCoordinate g
      (t, L (firstJetHs g (k + 1) (K f₀ + w t)))
    w =ᵐ[timeMeasure T] (fun t => K (u t)) →
    (∀ t ∈ Icc 0 T, range (scalarH1PiToContinuous g (q t)) ⊆ S) →
    (∀ᵐ t ∂timeMeasure T, ∀ x, scalarH1ToContinuous g (J (a t)) x =
      F (scalarH1PiToContinuous g (q t) x)) →
    ∃ aHigh : timeL2 (TensorHs g 0 0 ((k : ℝ) + 2)) T,
      (fun t => tensorHsInclusion (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 2)
        (aHigh t)) =ᵐ[timeMeasure T] a := by
  classical
  intro K J L q hwu hRange hEval
  let V := fun t => scalarHsTimeCoordinate g ((k + 2 : ℕ) : ℝ)
    (t, firstJetHs g (k + 2) (f₀ + u t))
  let P := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) =>
    tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; rfl : (k : ℝ) + 2 ≤ ((k + 2 : ℕ) : ℝ)))
  let v := fun t => P (V t)
  have hV := memLp_scalarHsTimeCoordinate_firstJetHs g (k + 2) T f₀ u
  have hv := P.comp_memLp' hV
  let A := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 2)
  let B := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) =>
    tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; rfl : (k : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ)))
  let qLow := fun t => B (scalarHsTimeCoordinate g ((k + 1 : ℕ) : ℝ)
    (t, firstJetHs g (k + 1) (K f₀ + w t)))
  have hlow := scalarHsTimeCoordinate_firstJetHs_inclusion_ae_eq g
    (by omega : k + 1 ≤ k + 2) T f₀ u w hwu
  have hqLow : (fun t => ContinuousLinearMap.piLpMap 2
      (fun _ : Option (ι ⊕ ι) => A) (v t)) =ᵐ[timeMeasure T] qLow := by
    filter_upwards [hlow] with t ht
    refine Eq.trans ?_ (congrArg B ht)
    apply PiLp.ext
    intro j
    apply TensorHs.ext
    rfl
  have hqLowContinuous : ContinuousOn qLow (Icc 0 T) :=
    B.continuous.comp_continuousOn ((scalarHsTimeCoordinate g _).continuous.comp_continuousOn
      (continuousOn_id.prodMk
        ((firstJetHs g (k + 1)).continuous.comp_continuousOn (continuousOn_const.add hw))))
  let Q := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) =>
    tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (1 : ℝ) ≤ (k : ℝ) + 2))
  have hproject (t : ℝ) : ContinuousLinearMap.piLpMap 2
      (fun _ : Option (ι ⊕ ι) => J) (qLow t) = q t := by
    have hh := tensorHsInclusion_scalarHsTimeCoordinate g
      (by push_cast; have := Nat.cast_nonneg (α := ℝ) k; linarith :
        (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
      (t, firstJetHs g (k + 1) (K f₀ + w t))
    refine Eq.trans ?_ hh
    apply PiLp.ext
    intro j
    apply TensorHs.ext
    rfl
  have hqv : (fun t => Q (v t)) =ᵐ[timeMeasure T] q := by
    filter_upwards [hqLow] with t ht
    rw [← hproject t, ← ht]
    apply PiLp.ext
    intro j
    apply TensorHs.ext
    rfl
  have hq : ContinuousOn q (Icc 0 T) := by
    exact (scalarH1TimeCoordinate g).continuous.comp_continuousOn
      (continuousOn_id.prodMk (L.continuous.comp_continuousOn
        ((firstJetHs g (k + 1)).continuous.comp_continuousOn (continuousOn_const.add hw))))
  let e : Icc (0 : ℝ) T × AddCircle (1 : ℝ) → (Option (ι ⊕ ι) → ℝ) :=
    fun p => scalarH1PiToContinuous g (q p.1) p.2
  have he : Continuous e := by
    have hqr : Continuous (fun t : Icc (0 : ℝ) T => q t) :=
      continuousOn_iff_continuous_domRestrict.mp hq
    exact continuous_eval.comp
      (((scalarH1PiToContinuous g).continuous.comp (hqr.comp continuous_fst)).prodMk continuous_snd)
  have hcompact : IsCompact (range e) := isCompact_range he
  have hsub : range e ⊆ S := by
    rintro y ⟨⟨t, x⟩, rfl⟩
    exact hRange t t.2 (mem_range_self x)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hqLowContinuous
  have ht : ∀ᵐ t ∂timeMeasure T, t ∈ Icc 0 T := ae_restrict_mem measurableSet_Icc
  apply exists_lp_scalarHs_composition_of_lower_order_bound (timeMeasure T) g k F hF hS
    hcompact hsub hv ha (R := (Fintype.card (Option (ι ⊕ ι)) : ℝ) * C)
  · filter_upwards [ht, hqv] with t htt hqt
    change range (scalarH1PiToContinuous g (Q (v t))) ⊆ range e
    rw [hqt]
    rintro y ⟨x, rfl⟩
    exact ⟨(⟨t, htt⟩, x), rfl⟩
  · filter_upwards [ht, hqLow] with t htt hqt
    change (∑ i, ‖ContinuousLinearMap.piLpMap 2
      (fun _ : Option (ι ⊕ ι) => A) (v t) i‖) ≤ _
    rw [hqt]
    calc
      _ ≤ ∑ _i : Option (ι ⊕ ι), ‖qLow t‖ :=
        Finset.sum_le_sum (fun i _ => PiLp.norm_apply_le _ i)
      _ = (Fintype.card (Option (ι ⊕ ι)) : ℝ) * ‖qLow t‖ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hC t htt) (by positivity)
  · filter_upwards [hEval, hqv] with t het hqt
    change ∀ x, scalarH1ToContinuous g (J (a t)) x =
      F (scalarH1PiToContinuous g (Q (v t)) x)
    rw [hqt]
    exact het

theorem exists_timeL2_scalarH2_composition_firstJet_norm_le_of_norm_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (F : (Option (ι ⊕ ι) → ℝ) → ℝ) {S K : Set (Option (ι ⊕ ι) → ℝ)}
    (hF : ContDiffOn ℝ ∞ F S) (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    (R B : ℝ) :
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : (2 : ℝ) ≤ ((2 : ℕ) : ℝ)))
    let V := fun t z => P (scalarHsTimeCoordinate g ((2 : ℕ) : ℝ)
      (t, firstJetHs g 2 z))
    let Q := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : (1 : ℝ) ≤ 2))
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((2 : ℕ) : ℝ) + 1)), ‖f‖ ≤ B →
      ∀ T : ℝ, T ≤ 1 →
      ∀ u : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((2 : ℕ) : ℝ) + 1))) T,
      ∀ a : ℝ → TensorHs g 0 0 1, AEStronglyMeasurable a (timeMeasure T) →
      (∀ᵐ t ∂timeMeasure T, range (scalarH1PiToContinuous g (Q (V t (f + u t)))) ⊆ K) →
      (∀ᵐ t ∂timeMeasure T, (∑ i, ‖Q (V t (f + u t)) i‖) ≤ R) →
      (∀ᵐ t ∂timeMeasure T, ∀ x, scalarH1ToContinuous g (a t) x =
        F (scalarH1PiToContinuous g (Q (V t (f + u t))) x)) →
      ∃ a₂ : timeL2 (TensorHs g 0 0 2) T,
        (fun t => tensorHsInclusion (by norm_num : (1 : ℝ) ≤ 2) (a₂ t)) =ᵐ[timeMeasure T] a ∧
        ‖a₂‖ ≤ C * (Real.sqrt T + ‖u‖) := by
  intro P V Q
  let X := PiLp 2 (fun _ : ι => TensorHs g 0 0 (((2 : ℕ) : ℝ) + 1))
  obtain ⟨C₀, hC₀, hc⟩ := exists_timeL2_scalarH2_composition_firstJet_norm_le
    g (0 : X) F hF hS hK hKS R
  refine ⟨C₀ * (1 + max B 0), mul_nonneg hC₀ (by positivity), ?_⟩
  intro f hf T hT u a ha hRange hBound hEval
  let v : timeL2 X T := DifferentialGeometry.Analysis.Parabolic.TimeSobolev.const T f + u
  have hv : v =ᵐ[timeMeasure T] (fun t => f + u t) := by
    filter_upwards [Lp.coeFn_add (DifferentialGeometry.Analysis.Parabolic.TimeSobolev.const T f) u,
      DifferentialGeometry.Analysis.Parabolic.TimeSobolev.coeFn_const (T := T) f] with t hsum hconst
    simpa only [v, Pi.add_apply, hconst] using hsum
  have hRv : ∀ᵐ t ∂timeMeasure T, range (scalarH1PiToContinuous g (Q (V t (0 + v t)))) ⊆ K := by
    filter_upwards [hRange, hv] with t ht heq
    simpa only [zero_add, heq] using ht
  have hBv : ∀ᵐ t ∂timeMeasure T, (∑ i, ‖Q (V t (0 + v t)) i‖) ≤ R := by
    filter_upwards [hBound, hv] with t ht heq
    simpa only [zero_add, heq] using ht
  have hEv : ∀ᵐ t ∂timeMeasure T, ∀ x, scalarH1ToContinuous g (a t) x =
      F (scalarH1PiToContinuous g (Q (V t (0 + v t))) x) := by
    filter_upwards [hEval, hv] with t ht heq
    simpa only [zero_add, heq] using ht
  obtain ⟨a₂, ha₂, hnorm⟩ := hc T hT v a ha hRv hBv hEv
  refine ⟨a₂, ha₂, hnorm.trans ?_⟩
  have hvnorm : ‖v‖ ≤ Real.sqrt T * max B 0 + ‖u‖ := by
    calc
      ‖v‖ ≤ ‖DifferentialGeometry.Analysis.Parabolic.TimeSobolev.const T f‖ + ‖u‖ := norm_add_le _ _
      _ = Real.sqrt T * ‖f‖ + ‖u‖ := by rw [DifferentialGeometry.Analysis.Parabolic.TimeSobolev.norm_const]
      _ ≤ _ := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left (hf.trans (le_max_left B 0)) (Real.sqrt_nonneg T)) le_rfl
  calc
    C₀ * (Real.sqrt T + ‖v‖) ≤ C₀ * (Real.sqrt T + (Real.sqrt T * max B 0 + ‖u‖)) := by gcongr
    _ ≤ (C₀ * (1 + max B 0)) * (Real.sqrt T + ‖u‖) := by
      nlinarith [mul_nonneg (mul_nonneg hC₀ (le_max_right B 0)) (norm_nonneg u)]

variable {ν : Type*} [Fintype ν]

theorem exists_timeL2_vectorH2_composition_firstJet_norm_le_of_norm_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (F : (Option (ι ⊕ ι) → ℝ) → ν → ℝ) {S K : Set (Option (ι ⊕ ι) → ℝ)}
    (hF : ContDiffOn ℝ ∞ F S) (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    (R B : ℝ) :
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : (2 : ℝ) ≤ ((2 : ℕ) : ℝ)))
    let V := fun t z => P (scalarHsTimeCoordinate g ((2 : ℕ) : ℝ)
      (t, firstJetHs g 2 z))
    let Q := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : (1 : ℝ) ≤ 2))
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((2 : ℕ) : ℝ) + 1)), ‖f‖ ≤ B →
      ∀ T : ℝ, T ≤ 1 →
      ∀ u : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((2 : ℕ) : ℝ) + 1))) T,
      ∀ a : ℝ → PiLp 2 (fun _ : ν => TensorHs g 0 0 1), AEStronglyMeasurable a (timeMeasure T) →
      (∀ᵐ t ∂timeMeasure T, range (scalarH1PiToContinuous g (Q (V t (f + u t)))) ⊆ K) →
      (∀ᵐ t ∂timeMeasure T, (∑ i, ‖Q (V t (f + u t)) i‖) ≤ R) →
      (∀ᵐ t ∂timeMeasure T, ∀ x j, scalarH1ToContinuous g (a t j) x =
        F (scalarH1PiToContinuous g (Q (V t (f + u t))) x) j) →
      ∃ a₂ : timeL2 (PiLp 2 (fun _ : ν => TensorHs g 0 0 2)) T,
        (fun t => (ContinuousLinearMap.piLpMap 2 fun _ : ν => tensorHsInclusion
          (g := g) (r := 0) (s := 0) (by norm_num : (1 : ℝ) ≤ 2)) (a₂ t)) =ᵐ[timeMeasure T] a ∧
        ‖a₂‖ ≤ C * (Real.sqrt T + ‖u‖) := by
  classical
  intro P V Q
  choose C hC hc using fun j : ν =>
    exists_timeL2_scalarH2_composition_firstJet_norm_le_of_norm_le
      g (fun z => F z j) (contDiffOn_pi.mp hF j) hS hK hKS R B
  refine ⟨∑ j, C j, Finset.sum_nonneg (fun j _ => hC j), ?_⟩
  intro f hf T hT u a ha hRange hBound hEval
  have hcoord (j : ν) := hc j f hf T hT u (fun t => a t j)
    ((PiLp.continuous_apply 2 (fun _ : ν => TensorHs g 0 0 1) j).comp_aestronglyMeasurable ha)
    hRange hBound (by filter_upwards [hEval] with t ht using fun x => ht x j)
  choose v hv hvnorm using hcoord
  let e₂ := Lp.piLpEquiv (𝕜 := ℝ) (X := fun _ : ν => TensorHs g 0 0 2) (timeMeasure T)
  let vpi : PiLp 2 (fun _ : ν => timeL2 (TensorHs g 0 0 2) T) := WithLp.toLp 2 v
  let a₂ := e₂.symm vpi
  have ha₂ : ∀ᵐ t ∂timeMeasure T, ∀ j, a₂ t j = v j t := by
    filter_upwards [Lp.piLpEquiv_symm_apply (𝕜 := ℝ) (timeMeasure T) vpi] with t ht
    intro j
    exact congrArg (fun z : PiLp 2 (fun _ : ν => TensorHs g 0 0 2) => z j) ht
  have ha₂norm : ‖a₂‖ ≤ ∑ j, ‖v j‖ := by
    change ‖e₂.symm vpi‖ ≤ _
    rw [e₂.symm.norm_map]
    have hs : vpi = ∑ j, PiLp.single 2 j (v j) := by
      apply PiLp.ext
      intro j
      simp [vpi]
    rw [hs]
    simpa only [PiLp.norm_single] using norm_sum_le Finset.univ
      (fun j : ν => (PiLp.single 2 j (v j) :
        PiLp 2 (fun _ : ν => timeL2 (TensorHs g 0 0 2) T)))
  refine ⟨a₂, ?_, ha₂norm.trans ?_⟩
  · filter_upwards [ha₂, Filter.eventually_all.mpr hv] with t ht hvt
    apply PiLp.ext
    intro j
    change tensorHsInclusion (by norm_num : (1 : ℝ) ≤ 2) (a₂ t j) = a t j
    rw [ht j]
    exact hvt j
  · calc
      ∑ j, ‖v j‖ ≤ ∑ j, C j * (Real.sqrt T + ‖u‖) :=
        Finset.sum_le_sum (fun j _ => hvnorm j)
      _ = (∑ j, C j) * (Real.sqrt T + ‖u‖) := (Finset.sum_mul _ _ _).symm

theorem exists_timeL2_scalarHs_composition_norm_le_of_lower_order_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) (T : ℝ)
    (F : (ι → ℝ) → ℝ) {U K : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (R : ℝ) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (1 : ℝ) ≤ (k : ℝ) + 2)
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    let L := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 2)
    let K₁ := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (1 : ℝ) ≤ (k : ℝ) + 1)
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 2))) T,
      ∀ a : ℝ → TensorHs g 0 0 ((k : ℝ) + 1),
      AEStronglyMeasurable a (timeMeasure T) →
      (∀ᵐ t ∂timeMeasure T, range (scalarH1PiToContinuous g (P (u t))) ⊆ K) →
      (∀ᵐ t ∂timeMeasure T, (∑ i, ‖L (u t i)‖) ≤ R) →
      (∀ᵐ t ∂timeMeasure T, ∀ x, scalarH1ToContinuous g (K₁ (a t)) x =
        F (scalarH1PiToContinuous g (P (u t)) x)) →
      ∃ v : timeL2 (TensorHs g 0 0 ((k : ℝ) + 2)) T,
        (fun t => L (v t)) =ᵐ[timeMeasure T] a ∧
        ‖v‖ ≤ C * (Real.sqrt T + ‖u‖) := by
  intro J P L K₁
  obtain ⟨C₀, hC₀, hc⟩ := exists_lp_scalarHs_composition_bound_of_lower_order_bound
    (Ω := ℝ) g k F hF hU hK hKU R
  let c := (Fintype.card ι : ℝ)
  have hc₀ : 0 ≤ c := Nat.cast_nonneg _
  refine ⟨C₀ * (1 + c), mul_nonneg hC₀ (by positivity), ?_⟩
  intro u a ha hRange hBound hEval
  obtain ⟨v, hv, hnorm⟩ := hc (timeMeasure T) (Lp.memLp u) a ha hRange hBound hEval
  refine ⟨v, hv, ?_⟩
  have hpoint : ∀ᵐ t ∂timeMeasure T, ‖v t‖ ≤ (C₀ * c) * ‖u t‖ + C₀ := by
    filter_upwards [hnorm] with t ht
    have hsum : (∑ i, ‖u t i‖) ≤ c * ‖u t‖ := by
      calc
        _ ≤ ∑ _i : ι, ‖u t‖ := Finset.sum_le_sum (fun i _ => PiLp.norm_apply_le _ i)
        _ = _ := by simp [c]
    calc
      ‖v t‖ ≤ C₀ * (1 + ∑ i, ‖u t i‖) := ht
      _ ≤ C₀ * (1 + c * ‖u t‖) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum) hC₀
      _ = (C₀ * c) * ‖u t‖ + C₀ := by ring
  calc
    ‖v‖ ≤ (C₀ * c) * ‖u‖ + Real.sqrt T * C₀ :=
      timeL2_norm_le_of_ae_affine_bound v u (mul_nonneg hC₀ hc₀) hC₀ hpoint
    _ ≤ (C₀ * (1 + c)) * (Real.sqrt T + ‖u‖) := by
      nlinarith [mul_nonneg hC₀ (norm_nonneg u),
        mul_nonneg (mul_nonneg hC₀ hc₀) (Real.sqrt_nonneg T)]

def scalarHsTimeFirstJet
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    ℝ × PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 1)) →L[ℝ]
      PiLp 2 (fun _ : Option (ι ⊕ ι) => TensorHs g 0 0 (n : ℝ)) :=
  (scalarHsTimeCoordinate g (n : ℝ)).comp
    ((ContinuousLinearMap.fst ℝ ℝ _).prod
      ((firstJetHs g n).comp (ContinuousLinearMap.snd ℝ ℝ _)))

omit [Fintype ι] in
@[simp] theorem scalarHsTimeFirstJet_apply
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (p : ℝ × PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 1))) :
    scalarHsTimeFirstJet g n p = scalarHsTimeCoordinate g (n : ℝ) (p.1, firstJetHs g n p.2) := rfl

theorem exists_timeL2_scalarHs_composition_firstJet_norm_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1)))
    (T : ℝ) (hT : T ≤ 1)
    (F : (Option (ι ⊕ ι) → ℝ) → ℝ) {S K : Set (Option (ι ⊕ ι) → ℝ)}
    (hF : ContDiffOn ℝ ∞ F S) (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    (R : ℝ) :
    let P : PiLp 2 (fun _ : Option (ι ⊕ ι) => TensorHs g 0 0 ((k + 2 : ℕ) : ℝ)) →L[ℝ]
        PiLp 2 (fun _ : Option (ι ⊕ ι) => TensorHs g 0 0 ((k : ℝ) + 2)) :=
      ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by push_cast; rfl : (k : ℝ) + 2 ≤ ((k + 2 : ℕ) : ℝ)))
    let H : ℝ × PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1)) →L[ℝ]
        PiLp 2 (fun _ : Option (ι ⊕ ι) => TensorHs g 0 0 ((k : ℝ) + 2)) :=
      P.comp (scalarHsTimeFirstJet (ι := ι) g (k + 2))
    let Q := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (1 : ℝ) ≤ (k : ℝ) + 2))
    let A := tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 2)
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (1 : ℝ) ≤ (k : ℝ) + 1)
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1))) T,
      ∀ a : ℝ → TensorHs g 0 0 ((k : ℝ) + 1), AEStronglyMeasurable a (timeMeasure T) →
      (∀ᵐ t ∂timeMeasure T, range (scalarH1PiToContinuous g (Q (H (t, f₀ + u t)))) ⊆ K) →
      (∀ᵐ t ∂timeMeasure T, (∑ i, ‖A (H (t, f₀ + u t) i)‖) ≤ R) →
      (∀ᵐ t ∂timeMeasure T, ∀ x, scalarH1ToContinuous g (J (a t)) x =
        F (scalarH1PiToContinuous g (Q (H (t, f₀ + u t))) x)) →
      ∃ a₂ : timeL2 (TensorHs g 0 0 ((k : ℝ) + 2)) T,
        (fun t => A (a₂ t)) =ᵐ[timeMeasure T] a ∧
        ‖a₂‖ ≤ C * (Real.sqrt T + ‖u‖) := by
  intro P H Q A J
  obtain ⟨C₀, hC₀, hc⟩ := exists_timeL2_scalarHs_composition_norm_le_of_lower_order_bound
    (ι := Option (ι ⊕ ι)) g k T F hF hS hK hKS R
  let B := ‖H‖ * (2 + ‖f₀‖)
  have hB : 0 ≤ B := mul_nonneg (norm_nonneg H) (by positivity)
  refine ⟨C₀ * (1 + B), mul_nonneg hC₀ (by positivity), ?_⟩
  intro u a ha hRange hBound hEval
  obtain ⟨v, hv, hvnorm⟩ := exists_timeL2_affine_comp_norm_le H f₀ T hT u
  have hvRange : ∀ᵐ t ∂timeMeasure T, range (scalarH1PiToContinuous g (Q (v t))) ⊆ K := by
    filter_upwards [hv, hRange] with t hvt ht
    rw [hvt]
    exact ht
  have hvBound : ∀ᵐ t ∂timeMeasure T, (∑ i, ‖A (v t i)‖) ≤ R := by
    filter_upwards [hv, hBound] with t hvt ht
    rw [hvt]
    exact ht
  have hvEval : ∀ᵐ t ∂timeMeasure T, ∀ x, scalarH1ToContinuous g (J (a t)) x =
      F (scalarH1PiToContinuous g (Q (v t)) x) := by
    filter_upwards [hv, hEval] with t hvt ht
    rw [hvt]
    exact ht
  obtain ⟨a₂, ha₂, ha₂norm⟩ := hc v a ha hvRange hvBound hvEval
  refine ⟨a₂, ha₂, ?_⟩
  calc
    ‖a₂‖ ≤ C₀ * (Real.sqrt T + ‖v‖) := ha₂norm
    _ ≤ C₀ * (Real.sqrt T + B * (Real.sqrt T + ‖u‖)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hvnorm) hC₀
    _ ≤ C₀ * (1 + B) * (Real.sqrt T + ‖u‖) := by
      nlinarith [mul_nonneg hC₀ (norm_nonneg u)]

end AddCircle
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/AddCircleTimeTameComposition.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/AddCircleTimeCompositionContinuity.lean ======
section


noncomputable section

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

private theorem exists_tendsto_timeL2_affine_comp
    {X V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {l : Filter X}
    (H : ℝ × V →L[ℝ] Y) (T : ℝ)
    (f : X → V) (f₀ : V) (u : X → timeL2 V T) (u₀ : timeL2 V T)
    (hf : Tendsto f l (𝓝 f₀)) (hu : Tendsto u l (𝓝 u₀)) :
    ∃ (q : X → timeL2 Y T) (q₀ : timeL2 Y T),
      Tendsto q l (𝓝 q₀) ∧
      (∀ x, q x =ᵐ[timeMeasure T] fun t => H (t, f x + u x t)) ∧
      q₀ =ᵐ[timeMeasure T] fun t => H (t, f₀ + u₀ t) := by
  let A := H.comp (ContinuousLinearMap.inr ℝ ℝ V)
  let B : V →L[ℝ] timeL2 V T := Lp.constL 2 (timeMeasure T) ℝ
  have htime : MemLp (fun t : ℝ => H (t, 0)) 2 (timeMeasure T) :=
    memLp_of_continuousOn
      (H.continuous.comp_continuousOn (continuousOn_id.prodMk continuousOn_const))
  let qtime := htime.toLp (fun t : ℝ => H (t, 0))
  let make := fun v : V => fun w : timeL2 V T =>
    qtime + A.compLpL 2 (timeMeasure T) (B v + w)
  have heval (v : V) (w : timeL2 V T) :
      make v w =ᵐ[timeMeasure T] fun t => H (t, v + w t) := by
    have hconst : B v =ᵐ[timeMeasure T] fun _ => v := Lp.coeFn_const _ _ _
    filter_upwards [Lp.coeFn_add qtime (A.compLpL 2 (timeMeasure T) (B v + w)),
      htime.coeFn_toLp, A.coeFn_compLpL (B v + w), Lp.coeFn_add (B v) w,
      hconst] with t hadd ht hA hsum hB
    dsimp only [make]
    change qtime t = H (t, 0) at ht
    simp only [Pi.add_apply] at hadd hsum
    rw [hadd, ht, hA, hsum, hB]
    change H (t, 0) + H (0, v + w t) = H (t, v + w t)
    rw [← map_add]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  refine ⟨fun x => make (f x) (u x), make f₀ u₀, ?_,
    fun x => heval (f x) (u x), heval f₀ u₀⟩
  exact tendsto_const_nhds.add
    ((A.compLpL 2 (timeMeasure T)).continuous.tendsto _ |>.comp
      (((B.continuous.tendsto f₀).comp hf).add hu))

theorem tendsto_timeL2_scalarHs_composition_firstJet
    {X ι : Type*} [Fintype ι] {l : Filter X}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) (T : ℝ)
    (F : (Option (ι ⊕ ι) → ℝ) → ℝ) {U K : Set (Option (ι ⊕ ι) → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (R : ℝ)
    (f : X → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1)))
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1)))
    (u : X → timeL2
      (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1))) T)
    (u₀ : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1))) T)
    (a : X → timeL2 (TensorHs g 0 0 ((k : ℝ) + 2)) T)
    (a₀ : timeL2 (TensorHs g 0 0 ((k : ℝ) + 2)) T)
    (hf : Tendsto f l (𝓝 f₀)) (hu : Tendsto u l (𝓝 u₀)) :
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; rfl : (k : ℝ) + 2 ≤ ((k + 2 : ℕ) : ℝ)))
    let H := P.comp (scalarHsTimeFirstJet (ι := ι) g (k + 2))
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (1 : ℝ) ≤ (k : ℝ) + 2)
    let Q := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) => J)
    let A := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 2)
    (∀ x, ∀ᵐ t ∂timeMeasure T,
      range (scalarH1PiToContinuous g (Q (H (t, f x + u x t)))) ⊆ K) →
    (∀ᵐ t ∂timeMeasure T,
      range (scalarH1PiToContinuous g (Q (H (t, f₀ + u₀ t)))) ⊆ U) →
    (∀ x, ∀ᵐ t ∂timeMeasure T,
      (∑ i, ‖A (H (t, f x + u x t) i)‖) ≤ R) →
    (∀ x, ∀ᵐ t ∂timeMeasure T, ∀ z, scalarH1ToContinuous g (J (a x t)) z =
      F (scalarH1PiToContinuous g (Q (H (t, f x + u x t))) z)) →
    (∀ᵐ t ∂timeMeasure T, ∀ z, scalarH1ToContinuous g (J (a₀ t)) z =
      F (scalarH1PiToContinuous g (Q (H (t, f₀ + u₀ t))) z)) →
    Tendsto a l (𝓝 a₀) := by
  intro P H J Q A hRange hRange₀ hBound hEval hEval₀
  obtain ⟨q, q₀, hq, hqe, hqe₀⟩ := exists_tendsto_timeL2_affine_comp H T f f₀ u u₀ hf hu
  apply tendsto_lp_scalarHs_composition_of_lower_order_bound (timeMeasure T)
    (by norm_num : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) g k F hF hU hK hKU R q q₀ a a₀ hq
  · intro x
    filter_upwards [hqe x, hRange x] with t hqt ht
    rw [hqt]
    exact ht
  · filter_upwards [hqe₀, hRange₀] with t hqt ht
    rw [hqt]
    exact ht
  · intro x
    filter_upwards [hqe x, hBound x] with t hqt ht
    rw [hqt]
    exact ht
  · intro x
    filter_upwards [hqe x, hEval x] with t hqt ht
    rw [hqt]
    exact ht
  · filter_upwards [hqe₀, hEval₀] with t hqt ht
    rw [hqt]
    exact ht

private theorem tendsto_timeL2_scalarHs_composition_firstJet_of_eventually
    {X ι : Type*} [Fintype ι] {l : Filter X}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) (T : ℝ)
    (F : (Option (ι ⊕ ι) → ℝ) → ℝ) {U K : Set (Option (ι ⊕ ι) → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (R : ℝ)
    (f : X → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1)))
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1)))
    (u : X → timeL2
      (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1))) T)
    (u₀ : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1))) T)
    (a : X → timeL2 (TensorHs g 0 0 ((k : ℝ) + 2)) T)
    (a₀ : timeL2 (TensorHs g 0 0 ((k : ℝ) + 2)) T)
    (hf : Tendsto f l (𝓝 f₀)) (hu : Tendsto u l (𝓝 u₀)) :
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; rfl : (k : ℝ) + 2 ≤ ((k + 2 : ℕ) : ℝ)))
    let H := P.comp (scalarHsTimeFirstJet (ι := ι) g (k + 2))
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (1 : ℝ) ≤ (k : ℝ) + 2)
    let Q := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) => J)
    let A := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 2)
    (∀ᶠ x in l, ∀ᵐ t ∂timeMeasure T,
      range (scalarH1PiToContinuous g (Q (H (t, f x + u x t)))) ⊆ K) →
    (∀ᵐ t ∂timeMeasure T,
      range (scalarH1PiToContinuous g (Q (H (t, f₀ + u₀ t)))) ⊆ K) →
    (∀ᶠ x in l, ∀ᵐ t ∂timeMeasure T,
      (∑ i, ‖A (H (t, f x + u x t) i)‖) ≤ R) →
    (∀ᵐ t ∂timeMeasure T,
      (∑ i, ‖A (H (t, f₀ + u₀ t) i)‖) ≤ R) →
    (∀ᶠ x in l, ∀ᵐ t ∂timeMeasure T, ∀ z, scalarH1ToContinuous g (J (a x t)) z =
      F (scalarH1PiToContinuous g (Q (H (t, f x + u x t))) z)) →
    (∀ᵐ t ∂timeMeasure T, ∀ z, scalarH1ToContinuous g (J (a₀ t)) z =
      F (scalarH1PiToContinuous g (Q (H (t, f₀ + u₀ t))) z)) →
    Tendsto a l (𝓝 a₀) := by
  classical
  intro P H J Q A hRange hRange₀ hBound hBound₀ hEval hEval₀
  let good := fun x =>
    (∀ᵐ t ∂timeMeasure T,
      range (scalarH1PiToContinuous g (Q (H (t, f x + u x t)))) ⊆ K) ∧
    (∀ᵐ t ∂timeMeasure T, (∑ i, ‖A (H (t, f x + u x t) i)‖) ≤ R) ∧
    (∀ᵐ t ∂timeMeasure T, ∀ z, scalarH1ToContinuous g (J (a x t)) z =
      F (scalarH1PiToContinuous g (Q (H (t, f x + u x t))) z))
  have hg : ∀ᶠ x in l, good x := hRange.and (hBound.and hEval)
  let fc := fun x => if good x then f x else f₀
  let uc := fun x => if good x then u x else u₀
  let ac := fun x => if good x then a x else a₀
  have hfEq : f =ᶠ[l] fc := hg.mono fun x hx => by simp only [fc, ite_eq_left hx]
  have huEq : u =ᶠ[l] uc := hg.mono fun x hx => by simp only [uc, ite_eq_left hx]
  have haEq : ac =ᶠ[l] a := hg.mono fun x hx => by simp only [ac, ite_eq_left hx]
  have hc : Tendsto ac l (𝓝 a₀) := by
    apply tendsto_timeL2_scalarHs_composition_firstJet g k T F hF hU hK hKU R
      fc f₀ uc u₀ ac a₀ (hf.congr' hfEq) (hu.congr' huEq)
    · intro x
      by_cases hx : good x
      · simpa only [fc, uc, ite_eq_left hx] using hx.1
      · simpa only [fc, uc, ite_eq_right hx] using hRange₀
    · exact hRange₀.mono fun t ht => ht.trans hKU
    · intro x
      by_cases hx : good x
      · simpa only [fc, uc, ite_eq_left hx] using hx.2.1
      · simpa only [fc, uc, ite_eq_right hx] using hBound₀
    · intro x
      by_cases hx : good x
      · simpa only [fc, uc, ac, ite_eq_left hx] using hx.2.2
      · simpa only [fc, uc, ac, ite_eq_right hx] using hEval₀
    · exact hEval₀
  exact hc.congr' haEq

private theorem exists_eventually_sum_norm_le_of_tendstoUniformlyOn
    {X ι : Type*} [Fintype ι] {l : Filter X}
    {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)]
    (T : ℝ) (q : X → ℝ → PiLp 2 V) (q₀ : ℝ → PiLp 2 V)
    (hq₀ : ContinuousOn q₀ (Icc 0 T)) (hq : TendstoUniformlyOn q q₀ l (Icc 0 T)) :
    ∃ R : ℝ, (∀ᶠ x in l, ∀ t ∈ Icc 0 T, (∑ i, ‖q x t i‖) ≤ R) ∧
      ∀ t ∈ Icc 0 T, (∑ i, ‖q₀ t i‖) ≤ R := by
  classical
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.bddAbove_image hq₀.norm
  refine ⟨(Fintype.card ι : ℝ) * (1 + R₀), ?_, ?_⟩
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hq 1 zero_lt_one] with x hx
    intro t ht
    have hnorm : ‖q x t‖ ≤ 1 + R₀ := by
      calc
        ‖q x t‖ ≤ ‖q x t - q₀ t‖ + ‖q₀ t‖ := norm_le_norm_sub_add _ _
        _ ≤ 1 + R₀ := add_le_add (by
          simpa only [dist_eq_norm, norm_sub_rev] using (hx t ht).le)
          (hR₀ (mem_image_of_mem _ ht))
    calc
      (∑ i, ‖q x t i‖) ≤ ∑ _i : ι, (1 + R₀) :=
        Finset.sum_le_sum (fun i _ => (PiLp.norm_apply_le _ i).trans hnorm)
      _ = _ := by simp [mul_add]
  · intro t ht
    have hnorm : ‖q₀ t‖ ≤ 1 + R₀ :=
      (hR₀ (mem_image_of_mem _ ht)).trans (by linarith)
    calc
      (∑ i, ‖q₀ t i‖) ≤ ∑ _i : ι, (1 + R₀) :=
        Finset.sum_le_sum (fun i _ => (PiLp.norm_apply_le _ i).trans hnorm)
      _ = _ := by simp [mul_add]

private theorem firstJet_normalized_projection_ae
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) (T : ℝ)
    (v : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1)))
    (z : timeL2
      (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1))) T)
    (y : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 1 : ℕ) : ℝ) + 1))) :
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; rfl : (k : ℝ) + 2 ≤ ((k + 2 : ℕ) : ℝ)))
    let H := P.comp (scalarHsTimeFirstJet (ι := ι) g (k + 2))
    let A := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 2)
    let B := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; linarith : ((k + 1 : ℕ) : ℝ) + 1 ≤ ((k + 2 : ℕ) : ℝ) + 1))
    let C := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; rfl : (k : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ)))
    let Hlow := C.comp (scalarHsTimeFirstJet (ι := ι) g (k + 1))
    y =ᵐ[timeMeasure T] (fun t => B (z t)) →
    (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) => A)
      (H (t, v + z t))) =ᵐ[timeMeasure T] fun t => Hlow (t, B v + y t) := by
  intro P H A B C Hlow hy
  have hraw := scalarHsTimeCoordinate_firstJetHs_inclusion_ae_eq
    (ι := ι) g (show k + 1 ≤ k + 2 by omega) T v z y hy
  filter_upwards [hraw] with t ht
  have hnormalize (s : PiLp 2
      (fun _ : Option (ι ⊕ ι) => TensorHs g 0 0 ((k + 2 : ℕ) : ℝ))) :
      ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) => A) (P s) =
        C (ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) =>
          tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by exact_mod_cast (show k + 1 ≤ k + 2 by omega) :
              ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ))) s) := by
    apply PiLp.ext
    intro i
    apply TensorHs.ext
    rfl
  change ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) => A)
    (P (scalarHsTimeCoordinate g _ (t, firstJetHs g _ (v + z t)))) = _
  exact (hnormalize _).trans (congrArg C ht)

private theorem exists_eventually_firstJet_lower_order_bound
    {X ι : Type*} [Fintype ι] {l : Filter X}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) (T : ℝ)
    (f : X → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1)))
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1)))
    (u : X → timeL2
      (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1))) T)
    (u₀ : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1))) T)
    (w : X → ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 1 : ℕ) : ℝ) + 1)))
    (w₀ : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 1 : ℕ) : ℝ) + 1)))
    (hf : Tendsto f l (𝓝 f₀))
    (hw₀ : ContinuousOn w₀ (Icc 0 T)) (hw : TendstoUniformlyOn w w₀ l (Icc 0 T)) :
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; rfl : (k : ℝ) + 2 ≤ ((k + 2 : ℕ) : ℝ)))
    let H := P.comp (scalarHsTimeFirstJet (ι := ι) g (k + 2))
    let A := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 2)
    let B := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; linarith : ((k + 1 : ℕ) : ℝ) + 1 ≤ ((k + 2 : ℕ) : ℝ) + 1))
    (∀ x, w x =ᵐ[timeMeasure T] fun t => B (u x t)) →
    w₀ =ᵐ[timeMeasure T] (fun t => B (u₀ t)) →
    ∃ R : ℝ,
      (∀ᶠ x in l, ∀ᵐ t ∂timeMeasure T,
        (∑ i, ‖A (H (t, f x + u x t) i)‖) ≤ R) ∧
      ∀ᵐ t ∂timeMeasure T, (∑ i, ‖A (H (t, f₀ + u₀ t) i)‖) ≤ R := by
  intro P H A B hwu hwu₀
  let C := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) =>
    tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; rfl : (k : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ)))
  let Hlow := C.comp (scalarHsTimeFirstJet (ι := ι) g (k + 1))
  let q := fun x t => Hlow (t, B (f x) + w x t)
  let q₀ := fun t => Hlow (t, B f₀ + w₀ t)
  have hq₀ : ContinuousOn q₀ (Icc 0 T) :=
    Hlow.continuous.comp_continuousOn
      (continuousOn_id.prodMk (continuousOn_const.add hw₀))
  have hstate : TendstoUniformlyOn
      (fun x t => B (f x) + w x t) (fun t => B f₀ + w₀ t) l (Icc 0 T) :=
    (((B.continuous.tendsto f₀).comp hf).tendstoUniformlyOn_const (Icc 0 T)).add hw
  let D := Hlow.comp (ContinuousLinearMap.inr ℝ ℝ _)
  have htime : TendstoUniformlyOn (fun (_ : X) t => Hlow (t, 0))
      (fun t => Hlow (t, 0)) l (Icc 0 T) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hε
  have hq : TendstoUniformlyOn q q₀ l (Icc 0 T) := by
    have h := htime.add (D.uniformContinuous.comp_tendstoUniformlyOn hstate)
    have heq (t : ℝ)
        (v : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 1 : ℕ) : ℝ) + 1))) :
        Hlow (t, 0) + D v = Hlow (t, v) := by
      change Hlow (t, 0) + Hlow (0, v) = Hlow (t, v)
      rw [← map_add]
      simp only [Prod.mk_add_mk, add_zero, zero_add]
    change TendstoUniformlyOn
      (fun x t => Hlow (t, 0) + D (B (f x) + w x t))
      (fun t => Hlow (t, 0) + D (B f₀ + w₀ t)) l (Icc 0 T) at h
    simpa only [heq] using h
  obtain ⟨R, hR, hR₀⟩ :=
    exists_eventually_sum_norm_le_of_tendstoUniformlyOn T q q₀ hq₀ hq
  refine ⟨R, ?_, ?_⟩
  · filter_upwards [hR] with x hx
    filter_upwards [firstJet_normalized_projection_ae g k T (f x) (u x) (w x) (hwu x),
      ae_restrict_mem measurableSet_Icc] with t ht htt
    have heq := congrArg (fun v => ∑ i, ‖v i‖) ht
    exact heq.le.trans (hx t htt)
  · filter_upwards [firstJet_normalized_projection_ae g k T f₀ u₀ w₀ hwu₀,
      ae_restrict_mem measurableSet_Icc] with t ht htt
    have heq := congrArg (fun v => ∑ i, ‖v i‖) ht
    exact heq.le.trans (hR₀ t htt)

theorem tendsto_timeL2_scalarHs_composition_firstJet_of_tendstoUniformlyOn
    {X ι : Type*} [Fintype ι] {l : Filter X}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) (T : ℝ)
    (F : (Option (ι ⊕ ι) → ℝ) → ℝ) {U K : Set (Option (ι ⊕ ι) → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (f : X → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1)))
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1)))
    (u : X → timeL2
      (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1))) T)
    (u₀ : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1))) T)
    (a : X → timeL2 (TensorHs g 0 0 ((k : ℝ) + 2)) T)
    (a₀ : timeL2 (TensorHs g 0 0 ((k : ℝ) + 2)) T)
    (w : X → ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 1 : ℕ) : ℝ) + 1)))
    (w₀ : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 1 : ℕ) : ℝ) + 1)))
    (hf : Tendsto f l (𝓝 f₀)) (hu : Tendsto u l (𝓝 u₀))
    (hw₀ : ContinuousOn w₀ (Icc 0 T)) (hw : TendstoUniformlyOn w w₀ l (Icc 0 T)) :
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; rfl : (k : ℝ) + 2 ≤ ((k + 2 : ℕ) : ℝ)))
    let H := P.comp (scalarHsTimeFirstJet (ι := ι) g (k + 2))
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (1 : ℝ) ≤ (k : ℝ) + 2)
    let Q := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) => J)
    let B := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; linarith : ((k + 1 : ℕ) : ℝ) + 1 ≤ ((k + 2 : ℕ) : ℝ) + 1))
    (∀ x, w x =ᵐ[timeMeasure T] fun t => B (u x t)) →
    w₀ =ᵐ[timeMeasure T] (fun t => B (u₀ t)) →
    (∀ᶠ x in l, ∀ᵐ t ∂timeMeasure T,
      range (scalarH1PiToContinuous g (Q (H (t, f x + u x t)))) ⊆ K) →
    (∀ᵐ t ∂timeMeasure T,
      range (scalarH1PiToContinuous g (Q (H (t, f₀ + u₀ t)))) ⊆ K) →
    (∀ᶠ x in l, ∀ᵐ t ∂timeMeasure T, ∀ z, scalarH1ToContinuous g (J (a x t)) z =
      F (scalarH1PiToContinuous g (Q (H (t, f x + u x t))) z)) →
    (∀ᵐ t ∂timeMeasure T, ∀ z, scalarH1ToContinuous g (J (a₀ t)) z =
      F (scalarH1PiToContinuous g (Q (H (t, f₀ + u₀ t))) z)) →
    Tendsto a l (𝓝 a₀) := by
  intro P H J Q B hwu hwu₀ hRange hRange₀ hEval hEval₀
  obtain ⟨R, hR, hR₀⟩ := exists_eventually_firstJet_lower_order_bound
    g k T f f₀ u u₀ w w₀ hf hw₀ hw hwu hwu₀
  exact tendsto_timeL2_scalarHs_composition_firstJet_of_eventually
    g k T F hF hU hK hKU R f f₀ u u₀ a a₀ hf hu
    hRange hRange₀ hR hR₀ hEval hEval₀

private theorem tendsto_timeL2_piLp_of_coord
    {X ι V : Type*} [Fintype ι] {l : Filter X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (T : ℝ)
    (a : X → timeL2 (PiLp 2 (fun _ : ι => V)) T)
    (a₀ : timeL2 (PiLp 2 (fun _ : ι => V)) T)
    (ha : ∀ j, Tendsto
      (fun x => Lp.piLpEquiv (𝕜 := ℝ) (timeMeasure T) (a x) j) l
      (𝓝 (Lp.piLpEquiv (𝕜 := ℝ) (timeMeasure T) a₀ j))) :
    Tendsto a l (𝓝 a₀) := by
  let E := Lp.piLpEquiv (𝕜 := ℝ) (X := fun _ : ι => V) (timeMeasure T)
  have hpi : Tendsto (fun x j => E (a x) j) l (𝓝 (fun j => E a₀ j)) :=
    tendsto_pi_nhds.mpr ha
  have hE : Tendsto (fun x => E (a x)) l (𝓝 (E a₀)) :=
    (PiLp.continuous_toLp 2 (fun _ : ι => timeL2 V T)).continuousAt.tendsto.comp hpi
  have h := E.symm.continuous.tendsto (E a₀) |>.comp hE
  simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using h

theorem tendsto_timeL2_vectorHs_composition_firstJet_of_tendstoUniformlyOn
    {X ι κ : Type*} [Fintype ι] [Fintype κ] {l : Filter X}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) (T : ℝ)
    (F : (Option (ι ⊕ ι) → ℝ) → (κ → ℝ)) {U K : Set (Option (ι ⊕ ι) → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (f : X → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1)))
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1)))
    (u : X → timeL2
      (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1))) T)
    (u₀ : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1))) T)
    (a : X → timeL2 (PiLp 2 (fun _ : κ => TensorHs g 0 0 ((k : ℝ) + 2))) T)
    (a₀ : timeL2 (PiLp 2 (fun _ : κ => TensorHs g 0 0 ((k : ℝ) + 2))) T)
    (w : X → ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 1 : ℕ) : ℝ) + 1)))
    (w₀ : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 1 : ℕ) : ℝ) + 1)))
    (hf : Tendsto f l (𝓝 f₀)) (hu : Tendsto u l (𝓝 u₀))
    (hw₀ : ContinuousOn w₀ (Icc 0 T)) (hw : TendstoUniformlyOn w w₀ l (Icc 0 T)) :
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; rfl : (k : ℝ) + 2 ≤ ((k + 2 : ℕ) : ℝ)))
    let H := P.comp (scalarHsTimeFirstJet (ι := ι) g (k + 2))
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (1 : ℝ) ≤ (k : ℝ) + 2)
    let Q := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) => J)
    let B := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; linarith : ((k + 1 : ℕ) : ℝ) + 1 ≤ ((k + 2 : ℕ) : ℝ) + 1))
    (∀ x, w x =ᵐ[timeMeasure T] fun t => B (u x t)) →
    w₀ =ᵐ[timeMeasure T] (fun t => B (u₀ t)) →
    (∀ᶠ x in l, ∀ᵐ t ∂timeMeasure T,
      range (scalarH1PiToContinuous g (Q (H (t, f x + u x t)))) ⊆ K) →
    (∀ᵐ t ∂timeMeasure T,
      range (scalarH1PiToContinuous g (Q (H (t, f₀ + u₀ t)))) ⊆ K) →
    (∀ᶠ x in l, ∀ᵐ t ∂timeMeasure T, ∀ z j, scalarH1ToContinuous g (J (a x t j)) z =
      F (scalarH1PiToContinuous g (Q (H (t, f x + u x t))) z) j) →
    (∀ᵐ t ∂timeMeasure T, ∀ z j, scalarH1ToContinuous g (J (a₀ t j)) z =
      F (scalarH1PiToContinuous g (Q (H (t, f₀ + u₀ t))) z) j) →
    Tendsto a l (𝓝 a₀) := by
  intro P H J Q B hwu hwu₀ hRange hRange₀ hEval hEval₀
  let E := Lp.piLpEquiv (𝕜 := ℝ) (X := fun _ : κ => TensorHs g 0 0 ((k : ℝ) + 2))
    (timeMeasure T)
  have hcoord (j : κ) : Tendsto (fun x => E (a x) j) l (𝓝 (E a₀ j)) := by
    apply tendsto_timeL2_scalarHs_composition_firstJet_of_tendstoUniformlyOn
      g k T (fun z => F z j) (contDiffOn_pi.mp hF j) hU hK hKU f f₀ u u₀
      (fun x => E (a x) j) (E a₀ j) w w₀ hf hu hw₀ hw hwu hwu₀ hRange hRange₀
    · filter_upwards [hEval] with x hx
      filter_upwards [hx, Lp.piLpEquiv_apply (𝕜 := ℝ) (timeMeasure T) (a x) j]
        with t ht hEt
      intro z
      rw [hEt]
      exact ht z j
    · filter_upwards [hEval₀, Lp.piLpEquiv_apply (𝕜 := ℝ) (timeMeasure T) a₀ j]
        with t ht hEt
      intro z
      rw [hEt]
      exact ht z j
  exact tendsto_timeL2_piLp_of_coord T a a₀ hcoord

end AddCircle

end

noncomputable section

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

private theorem exists_tendsto_timeL2_affine_comp_timeShift
    {X V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {l : Filter X}
    (H : ℝ × V →L[ℝ] Y) (T : ℝ)
    (σ : X → ℝ) (σ₀ : ℝ)
    (f : X → V) (f₀ : V) (u : X → timeL2 V T) (u₀ : timeL2 V T)
    (hσ : Tendsto σ l (𝓝 σ₀)) (hf : Tendsto f l (𝓝 f₀))
    (hu : Tendsto u l (𝓝 u₀)) :
    ∃ (q : X → timeL2 Y T) (q₀ : timeL2 Y T),
      Tendsto q l (𝓝 q₀) ∧
      (∀ x, q x =ᵐ[timeMeasure T] fun t => H (σ x + t, f x + u x t)) ∧
      q₀ =ᵐ[timeMeasure T] fun t => H (σ₀ + t, f₀ + u₀ t) := by
  obtain ⟨r, r₀, hr, hre, hre₀⟩ :=
    exists_tendsto_timeL2_affine_comp H T f f₀ u u₀ hf hu
  let C : ℝ →L[ℝ] timeL2 Y T :=
    (Lp.constL 2 (timeMeasure T) ℝ).comp (H.comp (ContinuousLinearMap.inl ℝ ℝ V))
  have hCe (s : ℝ) : C s =ᵐ[timeMeasure T] fun _ => H (s, 0) :=
    Lp.coeFn_const _ _ _
  have heq (s t : ℝ) (v : V) : H (s, 0) + H (t, v) = H (s + t, v) := by
    rw [← map_add]
    simp only [Prod.mk_add_mk, zero_add]
  refine ⟨fun x => C (σ x) + r x, C σ₀ + r₀,
    ((C.continuous.tendsto σ₀).comp hσ).add hr, ?_, ?_⟩
  · intro x
    filter_upwards [Lp.coeFn_add (C (σ x)) (r x), hCe (σ x), hre x]
      with t hadd hc ht
    simpa only [Pi.add_apply, hc, ht, heq] using hadd
  · filter_upwards [Lp.coeFn_add (C σ₀) r₀, hCe σ₀, hre₀] with t hadd hc ht
    simpa only [Pi.add_apply, hc, ht, heq] using hadd

theorem tendsto_timeL2_scalarHs_composition_firstJet_timeShift
    {X ι : Type*} [Fintype ι] {l : Filter X}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) (T : ℝ)
    (σ : X → ℝ) (σ₀ : ℝ) (hσ : Tendsto σ l (𝓝 σ₀))
    (F : (Option (ι ⊕ ι) → ℝ) → ℝ) {U K : Set (Option (ι ⊕ ι) → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (R : ℝ)
    (f : X → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1)))
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1)))
    (u : X → timeL2
      (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1))) T)
    (u₀ : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1))) T)
    (a : X → timeL2 (TensorHs g 0 0 ((k : ℝ) + 2)) T)
    (a₀ : timeL2 (TensorHs g 0 0 ((k : ℝ) + 2)) T)
    (hf : Tendsto f l (𝓝 f₀)) (hu : Tendsto u l (𝓝 u₀)) :
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; rfl : (k : ℝ) + 2 ≤ ((k + 2 : ℕ) : ℝ)))
    let H := P.comp (scalarHsTimeFirstJet (ι := ι) g (k + 2))
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (1 : ℝ) ≤ (k : ℝ) + 2)
    let Q := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) => J)
    let A := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 2)
    (∀ x, ∀ᵐ t ∂timeMeasure T,
      range (scalarH1PiToContinuous g (Q (H (σ x + t, f x + u x t)))) ⊆ K) →
    (∀ᵐ t ∂timeMeasure T,
      range (scalarH1PiToContinuous g (Q (H (σ₀ + t, f₀ + u₀ t)))) ⊆ U) →
    (∀ x, ∀ᵐ t ∂timeMeasure T,
      (∑ i, ‖A (H (σ x + t, f x + u x t) i)‖) ≤ R) →
    (∀ x, ∀ᵐ t ∂timeMeasure T, ∀ z, scalarH1ToContinuous g (J (a x t)) z =
      F (scalarH1PiToContinuous g (Q (H (σ x + t, f x + u x t))) z)) →
    (∀ᵐ t ∂timeMeasure T, ∀ z, scalarH1ToContinuous g (J (a₀ t)) z =
      F (scalarH1PiToContinuous g (Q (H (σ₀ + t, f₀ + u₀ t))) z)) →
    Tendsto a l (𝓝 a₀) := by
  intro P H J Q A hRange hRange₀ hBound hEval hEval₀
  obtain ⟨q, q₀, hq, hqe, hqe₀⟩ := exists_tendsto_timeL2_affine_comp_timeShift
    H T σ σ₀ f f₀ u u₀ hσ hf hu
  apply tendsto_lp_scalarHs_composition_of_lower_order_bound (timeMeasure T)
    (by norm_num : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) g k F hF hU hK hKU R q q₀ a a₀ hq
  · intro x
    filter_upwards [hqe x, hRange x] with t hqt ht
    rw [hqt]
    exact ht
  · filter_upwards [hqe₀, hRange₀] with t hqt ht
    rw [hqt]
    exact ht
  · intro x
    filter_upwards [hqe x, hBound x] with t hqt ht
    rw [hqt]
    exact ht
  · intro x
    filter_upwards [hqe x, hEval x] with t hqt ht
    rw [hqt]
    exact ht
  · filter_upwards [hqe₀, hEval₀] with t hqt ht
    rw [hqt]
    exact ht

private theorem tendsto_timeL2_scalarHs_composition_firstJet_timeShift_of_eventually
    {X ι : Type*} [Fintype ι] {l : Filter X}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) (T : ℝ)
    (σ : X → ℝ) (σ₀ : ℝ) (hσ : Tendsto σ l (𝓝 σ₀))
    (F : (Option (ι ⊕ ι) → ℝ) → ℝ) {U K : Set (Option (ι ⊕ ι) → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (R : ℝ)
    (f : X → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1)))
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1)))
    (u : X → timeL2
      (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1))) T)
    (u₀ : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1))) T)
    (a : X → timeL2 (TensorHs g 0 0 ((k : ℝ) + 2)) T)
    (a₀ : timeL2 (TensorHs g 0 0 ((k : ℝ) + 2)) T)
    (hf : Tendsto f l (𝓝 f₀)) (hu : Tendsto u l (𝓝 u₀)) :
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; rfl : (k : ℝ) + 2 ≤ ((k + 2 : ℕ) : ℝ)))
    let H := P.comp (scalarHsTimeFirstJet (ι := ι) g (k + 2))
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (1 : ℝ) ≤ (k : ℝ) + 2)
    let Q := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) => J)
    let A := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 2)
    (∀ᶠ x in l, ∀ᵐ t ∂timeMeasure T,
      range (scalarH1PiToContinuous g (Q (H (σ x + t, f x + u x t)))) ⊆ K) →
    (∀ᵐ t ∂timeMeasure T,
      range (scalarH1PiToContinuous g (Q (H (σ₀ + t, f₀ + u₀ t)))) ⊆ K) →
    (∀ᶠ x in l, ∀ᵐ t ∂timeMeasure T,
      (∑ i, ‖A (H (σ x + t, f x + u x t) i)‖) ≤ R) →
    (∀ᵐ t ∂timeMeasure T,
      (∑ i, ‖A (H (σ₀ + t, f₀ + u₀ t) i)‖) ≤ R) →
    (∀ᶠ x in l, ∀ᵐ t ∂timeMeasure T, ∀ z, scalarH1ToContinuous g (J (a x t)) z =
      F (scalarH1PiToContinuous g (Q (H (σ x + t, f x + u x t))) z)) →
    (∀ᵐ t ∂timeMeasure T, ∀ z, scalarH1ToContinuous g (J (a₀ t)) z =
      F (scalarH1PiToContinuous g (Q (H (σ₀ + t, f₀ + u₀ t))) z)) →
    Tendsto a l (𝓝 a₀) := by
  classical
  intro P H J Q A hRange hRange₀ hBound hBound₀ hEval hEval₀
  let good := fun x =>
    (∀ᵐ t ∂timeMeasure T,
      range (scalarH1PiToContinuous g (Q (H (σ x + t, f x + u x t)))) ⊆ K) ∧
    (∀ᵐ t ∂timeMeasure T, (∑ i, ‖A (H (σ x + t, f x + u x t) i)‖) ≤ R) ∧
    (∀ᵐ t ∂timeMeasure T, ∀ z, scalarH1ToContinuous g (J (a x t)) z =
      F (scalarH1PiToContinuous g (Q (H (σ x + t, f x + u x t))) z))
  have hg : ∀ᶠ x in l, good x := hRange.and (hBound.and hEval)
  let σc := fun x => if good x then σ x else σ₀
  let fc := fun x => if good x then f x else f₀
  let uc := fun x => if good x then u x else u₀
  let ac := fun x => if good x then a x else a₀
  have hσEq : σ =ᶠ[l] σc := hg.mono fun x hx => by simp only [σc, ite_eq_left hx]
  have hfEq : f =ᶠ[l] fc := hg.mono fun x hx => by simp only [fc, ite_eq_left hx]
  have huEq : u =ᶠ[l] uc := hg.mono fun x hx => by simp only [uc, ite_eq_left hx]
  have haEq : ac =ᶠ[l] a := hg.mono fun x hx => by simp only [ac, ite_eq_left hx]
  have hc : Tendsto ac l (𝓝 a₀) := by
    apply tendsto_timeL2_scalarHs_composition_firstJet_timeShift
      g k T σc σ₀ (hσ.congr' hσEq) F hF hU hK hKU R
      fc f₀ uc u₀ ac a₀ (hf.congr' hfEq) (hu.congr' huEq)
    · intro x
      by_cases hx : good x
      · simpa only [σc, fc, uc, ite_eq_left hx] using hx.1
      · simpa only [σc, fc, uc, ite_eq_right hx] using hRange₀
    · exact hRange₀.mono fun t ht => ht.trans hKU
    · intro x
      by_cases hx : good x
      · simpa only [σc, fc, uc, ite_eq_left hx] using hx.2.1
      · simpa only [σc, fc, uc, ite_eq_right hx] using hBound₀
    · intro x
      by_cases hx : good x
      · simpa only [σc, fc, uc, ac, ite_eq_left hx] using hx.2.2
      · simpa only [σc, fc, uc, ac, ite_eq_right hx] using hEval₀
    · exact hEval₀
  exact hc.congr' haEq

private theorem exists_eventually_firstJet_lower_order_bound_timeShift
    {X ι : Type*} [Fintype ι] {l : Filter X}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) (T : ℝ)
    (σ : X → ℝ) (σ₀ : ℝ) (hσ : Tendsto σ l (𝓝 σ₀))
    (f : X → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1)))
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1)))
    (u : X → timeL2
      (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1))) T)
    (u₀ : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1))) T)
    (w : X → ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 1 : ℕ) : ℝ) + 1)))
    (w₀ : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 1 : ℕ) : ℝ) + 1)))
    (hf : Tendsto f l (𝓝 f₀))
    (hw₀ : ContinuousOn w₀ (Icc 0 T)) (hw : TendstoUniformlyOn w w₀ l (Icc 0 T)) :
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; rfl : (k : ℝ) + 2 ≤ ((k + 2 : ℕ) : ℝ)))
    let H := P.comp (scalarHsTimeFirstJet (ι := ι) g (k + 2))
    let A := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 2)
    let B := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; linarith : ((k + 1 : ℕ) : ℝ) + 1 ≤ ((k + 2 : ℕ) : ℝ) + 1))
    (∀ x, w x =ᵐ[timeMeasure T] fun t => B (u x t)) →
    w₀ =ᵐ[timeMeasure T] (fun t => B (u₀ t)) →
    ∃ R : ℝ,
      (∀ᶠ x in l, ∀ᵐ t ∂timeMeasure T,
        (∑ i, ‖A (H (σ x + t, f x + u x t) i)‖) ≤ R) ∧
      ∀ᵐ t ∂timeMeasure T, (∑ i, ‖A (H (σ₀ + t, f₀ + u₀ t) i)‖) ≤ R := by
  classical
  intro P H A B hwu hwu₀
  obtain ⟨R, hR, hR₀⟩ := exists_eventually_firstJet_lower_order_bound
    g k T f f₀ u u₀ w w₀ hf hw₀ hw hwu hwu₀
  let c : ℝ → ℝ := fun s => ∑ i, ‖A (H (s, 0) i)‖
  have hc : Continuous c := by
    apply continuous_finsetSum
    intro i _
    exact (A.continuous.comp ((PiLp.continuous_apply 2 _ i).comp
      (H.continuous.comp (continuous_id.prodMk continuous_const)))).norm
  have hσbound : ∀ᶠ x in l, c (σ x) ≤ c σ₀ + 1 :=
    (((hc.tendsto σ₀).comp hσ).eventually
      (gt_mem_nhds (lt_add_one (c σ₀)))).mono fun _ hx => hx.le
  have hshift (s t : ℝ)
      (v : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1))) :
      (∑ i, ‖A (H (s + t, v) i)‖) ≤ c s + ∑ i, ‖A (H (t, v) i)‖ := by
    have heq : H (s + t, v) = H (s, 0) + H (t, v) := by
      rw [← map_add]
      congr 1
      simp only [Prod.mk_add_mk, zero_add]
    rw [heq]
    calc
      (∑ i, ‖A ((H (s, 0) + H (t, v)) i)‖) ≤
          ∑ i, (‖A (H (s, 0) i)‖ + ‖A (H (t, v) i)‖) := by
            apply Finset.sum_le_sum
            intro i _
            simpa only [PiLp.add_apply, map_add] using norm_add_le (A (H (s, 0) i)) (A (H (t, v) i))
      _ = c s + ∑ i, ‖A (H (t, v) i)‖ := Finset.sum_add_distrib
  refine ⟨(c σ₀ + 1) + R, ?_, ?_⟩
  · filter_upwards [hσbound, hR] with x hx hxR
    filter_upwards [hxR] with t ht
    exact (hshift (σ x) t (f x + u x t)).trans (add_le_add hx ht)
  · filter_upwards [hR₀] with t ht
    exact (hshift σ₀ t (f₀ + u₀ t)).trans
      (add_le_add (le_add_of_nonneg_right zero_le_one) ht)

theorem tendsto_timeL2_scalarHs_composition_firstJet_timeShift_of_tendstoUniformlyOn
    {X ι : Type*} [Fintype ι] {l : Filter X}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) (T : ℝ)
    (σ : X → ℝ) (σ₀ : ℝ) (hσ : Tendsto σ l (𝓝 σ₀))
    (F : (Option (ι ⊕ ι) → ℝ) → ℝ) {U K : Set (Option (ι ⊕ ι) → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (f : X → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1)))
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1)))
    (u : X → timeL2
      (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1))) T)
    (u₀ : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1))) T)
    (a : X → timeL2 (TensorHs g 0 0 ((k : ℝ) + 2)) T)
    (a₀ : timeL2 (TensorHs g 0 0 ((k : ℝ) + 2)) T)
    (w : X → ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 1 : ℕ) : ℝ) + 1)))
    (w₀ : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 1 : ℕ) : ℝ) + 1)))
    (hf : Tendsto f l (𝓝 f₀)) (hu : Tendsto u l (𝓝 u₀))
    (hw₀ : ContinuousOn w₀ (Icc 0 T)) (hw : TendstoUniformlyOn w w₀ l (Icc 0 T)) :
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; rfl : (k : ℝ) + 2 ≤ ((k + 2 : ℕ) : ℝ)))
    let H := P.comp (scalarHsTimeFirstJet (ι := ι) g (k + 2))
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (1 : ℝ) ≤ (k : ℝ) + 2)
    let Q := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) => J)
    let B := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; linarith : ((k + 1 : ℕ) : ℝ) + 1 ≤ ((k + 2 : ℕ) : ℝ) + 1))
    (∀ x, w x =ᵐ[timeMeasure T] fun t => B (u x t)) →
    w₀ =ᵐ[timeMeasure T] (fun t => B (u₀ t)) →
    (∀ᶠ x in l, ∀ᵐ t ∂timeMeasure T,
      range (scalarH1PiToContinuous g (Q (H (σ x + t, f x + u x t)))) ⊆ K) →
    (∀ᵐ t ∂timeMeasure T,
      range (scalarH1PiToContinuous g (Q (H (σ₀ + t, f₀ + u₀ t)))) ⊆ K) →
    (∀ᶠ x in l, ∀ᵐ t ∂timeMeasure T, ∀ z, scalarH1ToContinuous g (J (a x t)) z =
      F (scalarH1PiToContinuous g (Q (H (σ x + t, f x + u x t))) z)) →
    (∀ᵐ t ∂timeMeasure T, ∀ z, scalarH1ToContinuous g (J (a₀ t)) z =
      F (scalarH1PiToContinuous g (Q (H (σ₀ + t, f₀ + u₀ t))) z)) →
    Tendsto a l (𝓝 a₀) := by
  intro P H J Q B hwu hwu₀ hRange hRange₀ hEval hEval₀
  obtain ⟨R, hR, hR₀⟩ := exists_eventually_firstJet_lower_order_bound_timeShift
    g k T σ σ₀ hσ f f₀ u u₀ w w₀ hf hw₀ hw hwu hwu₀
  exact tendsto_timeL2_scalarHs_composition_firstJet_timeShift_of_eventually
    g k T σ σ₀ hσ F hF hU hK hKU R f f₀ u u₀ a a₀ hf hu
    hRange hRange₀ hR hR₀ hEval hEval₀

theorem tendsto_timeL2_vectorHs_composition_firstJet_timeShift_of_tendstoUniformlyOn
    {X ι κ : Type*} [Fintype ι] [Fintype κ] {l : Filter X}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) (T : ℝ)
    (σ : X → ℝ) (σ₀ : ℝ) (hσ : Tendsto σ l (𝓝 σ₀))
    (F : (Option (ι ⊕ ι) → ℝ) → (κ → ℝ)) {U K : Set (Option (ι ⊕ ι) → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (f : X → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1)))
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1)))
    (u : X → timeL2
      (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1))) T)
    (u₀ : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 1))) T)
    (a : X → timeL2 (PiLp 2 (fun _ : κ => TensorHs g 0 0 ((k : ℝ) + 2))) T)
    (a₀ : timeL2 (PiLp 2 (fun _ : κ => TensorHs g 0 0 ((k : ℝ) + 2))) T)
    (w : X → ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 1 : ℕ) : ℝ) + 1)))
    (w₀ : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 1 : ℕ) : ℝ) + 1)))
    (hf : Tendsto f l (𝓝 f₀)) (hu : Tendsto u l (𝓝 u₀))
    (hw₀ : ContinuousOn w₀ (Icc 0 T)) (hw : TendstoUniformlyOn w w₀ l (Icc 0 T)) :
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; rfl : (k : ℝ) + 2 ≤ ((k + 2 : ℕ) : ℝ)))
    let H := P.comp (scalarHsTimeFirstJet (ι := ι) g (k + 2))
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (1 : ℝ) ≤ (k : ℝ) + 2)
    let Q := ContinuousLinearMap.piLpMap 2 (fun _ : Option (ι ⊕ ι) => J)
    let B := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; linarith : ((k + 1 : ℕ) : ℝ) + 1 ≤ ((k + 2 : ℕ) : ℝ) + 1))
    (∀ x, w x =ᵐ[timeMeasure T] fun t => B (u x t)) →
    w₀ =ᵐ[timeMeasure T] (fun t => B (u₀ t)) →
    (∀ᶠ x in l, ∀ᵐ t ∂timeMeasure T,
      range (scalarH1PiToContinuous g (Q (H (σ x + t, f x + u x t)))) ⊆ K) →
    (∀ᵐ t ∂timeMeasure T,
      range (scalarH1PiToContinuous g (Q (H (σ₀ + t, f₀ + u₀ t)))) ⊆ K) →
    (∀ᶠ x in l, ∀ᵐ t ∂timeMeasure T, ∀ z j, scalarH1ToContinuous g (J (a x t j)) z =
      F (scalarH1PiToContinuous g (Q (H (σ x + t, f x + u x t))) z) j) →
    (∀ᵐ t ∂timeMeasure T, ∀ z j, scalarH1ToContinuous g (J (a₀ t j)) z =
      F (scalarH1PiToContinuous g (Q (H (σ₀ + t, f₀ + u₀ t))) z) j) →
    Tendsto a l (𝓝 a₀) := by
  intro P H J Q B hwu hwu₀ hRange hRange₀ hEval hEval₀
  let E := Lp.piLpEquiv (𝕜 := ℝ) (X := fun _ : κ => TensorHs g 0 0 ((k : ℝ) + 2))
    (timeMeasure T)
  have hcoord (j : κ) : Tendsto (fun x => E (a x) j) l (𝓝 (E a₀ j)) := by
    apply tendsto_timeL2_scalarHs_composition_firstJet_timeShift_of_tendstoUniformlyOn
      g k T σ σ₀ hσ (fun z => F z j) (contDiffOn_pi.mp hF j) hU hK hKU f f₀ u u₀
      (fun x => E (a x) j) (E a₀ j) w w₀ hf hu hw₀ hw hwu hwu₀ hRange hRange₀
    · filter_upwards [hEval] with x hx
      filter_upwards [hx, Lp.piLpEquiv_apply (𝕜 := ℝ) (timeMeasure T) (a x) j]
        with t ht hEt
      intro z
      rw [hEt]
      exact ht z j
    · filter_upwards [hEval₀, Lp.piLpEquiv_apply (𝕜 := ℝ) (timeMeasure T) a₀ j]
        with t ht hEt
      intro z
      rw [hEt]
      exact ht z j
  exact tendsto_timeL2_piLp_of_coord T a a₀ hcoord

end AddCircle

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/AddCircleTimeCompositionContinuity.lean ======
