-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/DeGiorgi/DeGiorgiIteration/CutoffAdmissibility.lean, DifferentialGeometry/External/DeGiorgi/DeGiorgiIteration/Energy.lean, DifferentialGeometry/External/DeGiorgi/DeGiorgiIteration/PreIteration.lean, DifferentialGeometry/External/DeGiorgi/DeGiorgiIteration/Recurrence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.External.DeGiorgi.PositivePart
import Submission.DG.External.DeGiorgi.BallExtension
import Submission.DG.External.DeGiorgi.WeakFormulation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/DeGiorgi/DeGiorgiIteration/CutoffAdmissibility.lean ======
section


/-!
# De Giorgi Iteration: Cutoff Admissibility

This module packages the truncation and cutoff-admissibility layer used at the
start of the De Giorgi iteration.
-/

noncomputable section

open MeasureTheory Metric Filter
open scoped NNReal

namespace DeGiorgi

/-- Positive-part truncation `(u-k)₊`. -/
def positivePartSub {α : Type*} (u : α → ℝ) (k : ℝ) : α → ℝ :=
  fun x => max (u x - k) 0

lemma positivePartSub_nonneg {α : Type*} {u : α → ℝ} {k : ℝ} {x : α} :
    0 ≤ positivePartSub u k x := by
  simp [positivePartSub]

lemma positivePartSub_sq_ge_gap_sq_of_lt
    {α : Type*} {u : α → ℝ} {θ lam : ℝ} {x : α}
    (hθl : θ < lam) (hxl : lam < u x) :
    (lam - θ) ^ 2 ≤ |positivePartSub u θ x| ^ 2 := by
  have hgap_pos : 0 < lam - θ := sub_pos.mpr hθl
  have hpos : 0 < u x - θ := by linarith
  have hle : lam - θ ≤ u x - θ := by linarith
  have hpp : positivePartSub u θ x = u x - θ := by
    simp [positivePartSub, max_eq_left (le_of_lt hpos)]
  rw [hpp, abs_of_nonneg (le_of_lt hpos)]
  nlinarith

section CutoffAdmissibility

variable {d : ℕ} [NeZero d]

local notation "E" => AmbientSpace d

/-- Generalized De Giorgi cutoff test `η² (u-k)₊` for an arbitrary scalar
cutoff `η`. -/
def deGiorgiCutoffTestGeneral
    (η u : E → ℝ) (k : ℝ) : E → ℝ :=
  fun x => η x * (η x * positivePartSub u k x)

omit [NeZero d] in
lemma eq_zero_of_not_mem_tsupport
    {f : E → ℝ} {x : E} (hx : x ∉ tsupport f) : f x = 0 := by
  by_contra hfx
  exact hx (subset_tsupport f (Function.mem_support.mpr hfx))

omit [NeZero d] in
lemma hasCompactSupport_of_tsupport_subset_ball
    {f : E → ℝ} {x₀ : E} {s : ℝ}
    (hsub : tsupport f ⊆ Metric.ball x₀ s) :
    HasCompactSupport f := by
  apply HasCompactSupport.intro' (isCompact_closedBall x₀ s) isClosed_closedBall
  intro x hx
  apply eq_zero_of_not_mem_tsupport
  intro hxt
  exact hx <| Metric.ball_subset_closedBall (hsub hxt)

omit [NeZero d] in
lemma deGiorgiCutoffTestGeneral_hasCompactSupport
    {η u : E → ℝ} {k : ℝ}
    (hη_comp : HasCompactSupport η) :
    HasCompactSupport (deGiorgiCutoffTestGeneral η u k) := by
  let h : HasCompactSupport (deGiorgiCutoffTestGeneral η u k) :=
    hη_comp.smul_right (f' := fun x => η x * positivePartSub u k x)
  exact h

omit [NeZero d] in
lemma deGiorgiCutoffTestGeneral_tsupport_subset
    {Ω : Set E} {η u : E → ℝ} {k : ℝ}
    (hη_sub : tsupport η ⊆ Ω) :
    tsupport (deGiorgiCutoffTestGeneral η u k) ⊆ Ω := by
  let h : tsupport (deGiorgiCutoffTestGeneral η u k) ⊆ Ω :=
    (tsupport_smul_subset_left η (fun x => η x * positivePartSub u k x)).trans hη_sub
  exact h

private noncomputable def positivePartSub_memW1pWitness
    {Ω : Set E} [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω) {u : E → ℝ}
    (hw : MemW1pWitness 2 u Ω) (k : ℝ)
    (happroxShift :
      ∃ ψ : ℕ → E → ℝ,
        (∀ n, ContDiff ℝ 1 (ψ n)) ∧
        (∀ n, HasCompactSupport (ψ n)) ∧
        Tendsto (fun n => eLpNorm (fun x => ψ n x - (u x - k)) 2 (volume.restrict Ω))
          atTop (nhds 0) ∧
        (∀ i : Fin d,
          Tendsto (fun n => eLpNorm (fun x =>
            (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
            2 (volume.restrict Ω))
          atTop (nhds 0))) :
    MemW1pWitness 2 (positivePartSub u k) Ω := by
  let hwShift : MemW1pWitness 2 (fun x => u x - k) Ω := hw.subConst hΩ k
  let h : MemW1pWitness 2 (positivePartSub u k) Ω :=
    hwShift.posPart hΩ happroxShift
  exact h

theorem deGiorgiCutoffTest_memW01p_of_truncWitness
    {Ω : Set E} [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω)
    {u η : E → ℝ} {k : ℝ}
    (hw_trunc : MemW1pWitness 2 (positivePartSub u k) Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    {C₀ C₁ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hη_bound : ∀ x, |η x| ≤ C₀)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁)
    (hη_comp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Ω) :
    MemW01p 2 (deGiorgiCutoffTestGeneral η u k) Ω := by
  let _ := (inferInstance : (MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict Ω)))
  let hwη :=
    hw_trunc.mulSmoothBounded hΩ hη
      (C₀ := C₀) (C₁ := C₁) hC₀ hC₁ hη_bound hη_grad_bound
  let hwηθ : MemW1pWitness 2 (deGiorgiCutoffTestGeneral η u k) Ω :=
    hwη.mulSmoothBounded hΩ hη
      (C₀ := C₀) (C₁ := C₁) hC₀ hC₁ hη_bound hη_grad_bound
  have hv_comp : HasCompactSupport (deGiorgiCutoffTestGeneral η u k) :=
    deGiorgiCutoffTestGeneral_hasCompactSupport hη_comp
  have hv_sub : tsupport (deGiorgiCutoffTestGeneral η u k) ⊆ Ω :=
    deGiorgiCutoffTestGeneral_tsupport_subset hη_sub
  have hwηθ_memW1p_real :
      MemW1p (ENNReal.ofReal 2) (deGiorgiCutoffTestGeneral η u k) Ω := by
    simpa using hwηθ.memW1p
  simpa using
    (memW01p_of_memW1p_of_tsupport_subset
      hΩ (by norm_num : (1 : ℝ) < 2) hwηθ_memW1p_real hv_comp hv_sub)

/-- General cutoff admissibility theorem, parameterized by a positive-part
witness theorem. This packages the reusable cutoff argument while keeping the
localization argument in
`memW01p_of_memW1p_of_tsupport_subset`. -/
theorem deGiorgiCutoffTest_memW01p_of_posPart
    {Ω : Set E} [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω)
    {u η : E → ℝ}
    (hw : MemW1pWitness 2 u Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    {C₀ C₁ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hη_bound : ∀ x, |η x| ≤ C₀)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁)
    (hη_comp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Ω)
    (k : ℝ)
    (hpos :
      ∀ {v : E → ℝ},
        MemW1pWitness 2 v Ω →
          MemW1pWitness 2 (fun x => max (v x) 0) Ω) :
    MemW01p 2 (deGiorgiCutoffTestGeneral η u k) Ω := by
  let hwShift : MemW1pWitness 2 (fun x => u x - k) Ω := hw.subConst hΩ k
  have hw_trunc : MemW1pWitness 2 (positivePartSub u k) Ω := by
    let h : MemW1pWitness 2 (positivePartSub u k) Ω := hpos hwShift
    exact h
  exact
    deGiorgiCutoffTest_memW01p_of_truncWitness
      hΩ hw_trunc hη hC₀ hC₁ hη_bound hη_grad_bound hη_comp hη_sub

/-- Concrete cutoff admissibility theorem using the Chapter 02 positive-part
witness constructor and an explicit smooth-approximation package for `u - k`. -/
theorem deGiorgiCutoffTest_memW01p_of_posPartApprox
    {Ω : Set E} [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω)
    {u η : E → ℝ}
    (hw : MemW1pWitness 2 u Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    {C₀ C₁ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hη_bound : ∀ x, |η x| ≤ C₀)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁)
    (hη_comp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Ω)
    (k : ℝ)
    (happroxShift :
      ∃ ψ : ℕ → E → ℝ,
        (∀ n, ContDiff ℝ 1 (ψ n)) ∧
        (∀ n, HasCompactSupport (ψ n)) ∧
        Tendsto (fun n => eLpNorm (fun x => ψ n x - (u x - k)) 2 (volume.restrict Ω))
          atTop (nhds 0) ∧
        (∀ i : Fin d,
          Tendsto (fun n => eLpNorm (fun x =>
            (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
            2 (volume.restrict Ω))
          atTop (nhds 0))) :
    MemW01p 2 (deGiorgiCutoffTestGeneral η u k) Ω := by
  let hw_trunc : MemW1pWitness 2 (positivePartSub u k) Ω :=
    positivePartSub_memW1pWitness hΩ hw k happroxShift
  exact
    deGiorgiCutoffTest_memW01p_of_truncWitness
      hΩ hw_trunc hη hC₀ hC₁ hη_bound hη_grad_bound hη_comp hη_sub

/-- Ball version of generalized cutoff admissibility. This avoids any
dependence on the legacy `Cutoff` structure. -/
theorem deGiorgiCutoffTest_memW01p_on_ball_of_ballPosPart
    {u η : E → ℝ} {x₀ : E} {s Cη : ℝ}
    (_hs : 0 < s)
    (hw : MemW1pWitness 2 u (Metric.ball x₀ s))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hCη : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s)
    (k : ℝ)
    (hposBall :
      ∀ {v : E → ℝ},
        MemW1pWitness 2 v (Metric.ball x₀ s) →
          MemW1pWitness 2 (fun x => max (v x) 0) (Metric.ball x₀ s)) :
    MemW01p 2 (deGiorgiCutoffTestGeneral η u k) (Metric.ball x₀ s) := by
  let _ := _hs
  have : IsFiniteMeasure (volume.restrict (Metric.ball x₀ s)) := by
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  have hη_comp : HasCompactSupport η :=
    hasCompactSupport_of_tsupport_subset_ball hη_sub_ball
  exact
    deGiorgiCutoffTest_memW01p_of_posPart
      isOpen_ball hw hη (by norm_num) hCη hη_bound hη_grad_bound hη_comp
      hη_sub_ball k hposBall

/-- Ball version of cutoff admissibility driven by the concrete Chapter 02
positive-part witness constructor. -/
theorem deGiorgiCutoffTest_memW01p_on_ball_of_ballPosPartApprox
    {u η : E → ℝ} {x₀ : E} {s Cη : ℝ}
    (_hs : 0 < s)
    (hw : MemW1pWitness 2 u (Metric.ball x₀ s))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hCη : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s)
    (k : ℝ)
    (happroxBallShift :
      ∃ ψ : ℕ → E → ℝ,
        (∀ n, ContDiff ℝ 1 (ψ n)) ∧
        (∀ n, HasCompactSupport (ψ n)) ∧
        Tendsto
          (fun n =>
            eLpNorm (fun x => ψ n x - (u x - k)) 2
              (volume.restrict (Metric.ball x₀ s)))
          atTop (nhds 0) ∧
        (∀ i : Fin d,
          Tendsto
            (fun n =>
              eLpNorm
                (fun x =>
                  (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
                2 (volume.restrict (Metric.ball x₀ s)))
            atTop (nhds 0))) :
    MemW01p 2 (deGiorgiCutoffTestGeneral η u k) (Metric.ball x₀ s) := by
  let _ := _hs
  have : IsFiniteMeasure (volume.restrict (Metric.ball x₀ s)) := by
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  have hη_comp : HasCompactSupport η :=
    hasCompactSupport_of_tsupport_subset_ball hη_sub_ball
  exact
    deGiorgiCutoffTest_memW01p_of_posPartApprox
      isOpen_ball hw hη (by norm_num) hCη hη_bound hη_grad_bound hη_comp
      hη_sub_ball k happroxBallShift

/-- Concrete truncation witness on a ball, obtained from the Chapter 02
positive-part constructor applied to `u - k`. -/
noncomputable def positivePartSubMemW1pWitnessOnBall
    {u : E → ℝ} {x₀ : E} {s : ℝ}
    (_hs : 0 < s)
    (hw : MemW1pWitness 2 u (Metric.ball x₀ s))
    (k : ℝ)
    (happroxBallShift :
      ∃ ψ : ℕ → E → ℝ,
        (∀ n, ContDiff ℝ 1 (ψ n)) ∧
        (∀ n, HasCompactSupport (ψ n)) ∧
        Tendsto
          (fun n =>
            eLpNorm (fun x => ψ n x - (u x - k)) 2
              (volume.restrict (Metric.ball x₀ s)))
          atTop (nhds 0) ∧
        (∀ i : Fin d,
          Tendsto
            (fun n =>
              eLpNorm
                (fun x =>
                  (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
                2 (volume.restrict (Metric.ball x₀ s)))
            atTop (nhds 0))) :
    MemW1pWitness 2 (positivePartSub u k) (Metric.ball x₀ s) := by
  let _ := _hs
  have hΩ : IsOpen (Metric.ball x₀ s) := isOpen_ball
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball x₀ s)) := by
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  exact positivePartSub_memW1pWitness hΩ hw k happroxBallShift

end CutoffAdmissibility

end DeGiorgi
end
end
-- ====== end DifferentialGeometry/External/DeGiorgi/DeGiorgiIteration/CutoffAdmissibility.lean ======

-- ====== begin DifferentialGeometry/External/DeGiorgi/DeGiorgiIteration/Energy.lean ======
section


/-!
# De Giorgi Iteration: Energy and Pre-Iteration

This module contains the weighted Caccioppoli layer, localized energy
estimates, and the abstract real-variable pre-iteration package used later
in the De Giorgi iteration.
-/

noncomputable section

open MeasureTheory Metric Filter
open scoped NNReal

namespace DeGiorgi

section WeightedPDE

variable {d : ℕ} [NeZero d]

local notation "E" => AmbientSpace d

omit [NeZero d] in
lemma deGiorgiCutoffTestGeneral_nonneg
    {η u : E → ℝ} {k : ℝ}
    (hη_nonneg : ∀ x, 0 ≤ η x) :
    ∀ x, 0 ≤ deGiorgiCutoffTestGeneral η u k x := by
  intro x
  have hpp : 0 ≤ positivePartSub u k x := positivePartSub_nonneg
  exact mul_nonneg (hη_nonneg x) (mul_nonneg (hη_nonneg x) hpp)

noncomputable def deGiorgiFderivVec
    (η : E → ℝ) (x : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ η x)

omit [NeZero d] in
lemma deGiorgiFderivVec_apply
    {η : E → ℝ} {x : E} (i : Fin d) :
    deGiorgiFderivVec η x i = (fderiv ℝ η x) (EuclideanSpace.single i 1) := by
  calc
    deGiorgiFderivVec η x i = inner ℝ (deGiorgiFderivVec η x)
      (EuclideanSpace.single i (1 : ℝ)) := by
      simpa using
        (EuclideanSpace.inner_single_right (i := i) (a := (1 : ℝ)) (deGiorgiFderivVec η x)).symm
    _ = ((InnerProductSpace.toDual ℝ E) (deGiorgiFderivVec η x))
      (EuclideanSpace.single i (1 : ℝ)) := by
      rw [InnerProductSpace.toDual_apply_apply]
    _ = (fderiv ℝ η x) (EuclideanSpace.single i 1) := by
      simp [deGiorgiFderivVec]

omit [NeZero d] in
private lemma fderiv_apply_eq_inner_fderivVec
    {η : E → ℝ} {x ξ : E} :
    (fderiv ℝ η x) ξ = inner ℝ (deGiorgiFderivVec η x) ξ := by
  dsimp [deGiorgiFderivVec]
  symm
  exact InnerProductSpace.toDual_symm_apply

omit [NeZero d] in
lemma deGiorgi_norm_fderivVec_eq_norm_fderiv
    {η : E → ℝ} {x : E} :
    ‖deGiorgiFderivVec η x‖ = ‖fderiv ℝ η x‖ := by
  dsimp [deGiorgiFderivVec]
  exact ((InnerProductSpace.toDual ℝ E).symm.norm_map (fderiv ℝ η x))

private noncomputable def MemW1pWitness.sub
    {Ω : Set E} {u v : E → ℝ}
    (hu : MemW1pWitness 2 u Ω)
    (hv : MemW1pWitness 2 v Ω) :
    MemW1pWitness 2 (fun x => u x - v x) Ω where
  memLp := hu.memLp.sub hv.memLp
  weakGrad := fun x => hu.weakGrad x - hv.weakGrad x
  weakGrad_component_memLp := by
    intro i
    let h : MemLp (fun x => hu.weakGrad x i - hv.weakGrad x i) 2
        (volume.restrict Ω) :=
      (hu.weakGrad_component_memLp i).sub (hv.weakGrad_component_memLp i)
    exact h
  isWeakGrad := by
    intro i φ hφ hφ_supp hφ_sub
    let ei : E := EuclideanSpace.single i (1 : ℝ)
    have hu_eq := hu.isWeakGrad i φ hφ hφ_supp hφ_sub
    have hv_eq := hv.isWeakGrad i φ hφ hφ_supp hφ_sub
    have hderiv_cont : Continuous (fun x => (fderiv ℝ φ x) ei) :=
      (hφ.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
        continuous_const
    have hderiv_supp : HasCompactSupport (fun x => (fderiv ℝ φ x) ei) :=
      hφ_supp.fderiv_apply (𝕜 := ℝ) ei
    have hu_int : Integrable (fun x => u x * (fderiv ℝ φ x) ei) (volume.restrict Ω) := by
      have hu_loc : LocallyIntegrable u (volume.restrict Ω) :=
        hu.memLp.locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        hu_loc.integrable_smul_right_of_hasCompactSupport hderiv_cont hderiv_supp
    have hv_int : Integrable (fun x => v x * (fderiv ℝ φ x) ei) (volume.restrict Ω) := by
      have hv_loc : LocallyIntegrable v (volume.restrict Ω) :=
        hv.memLp.locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        hv_loc.integrable_smul_right_of_hasCompactSupport hderiv_cont hderiv_supp
    have hgu_int : Integrable (fun x => (hu.weakGrad x).ofLp i * φ x) (volume.restrict Ω) := by
      have hgu_loc : LocallyIntegrable (fun x => (hu.weakGrad x).ofLp i) (volume.restrict Ω) :=
        (hu.weakGrad_component_memLp i).locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        hgu_loc.integrable_smul_right_of_hasCompactSupport hφ.continuous hφ_supp
    have hgv_int : Integrable (fun x => (hv.weakGrad x).ofLp i * φ x) (volume.restrict Ω) := by
      have hgv_loc : LocallyIntegrable (fun x => (hv.weakGrad x).ofLp i) (volume.restrict Ω) :=
        (hv.weakGrad_component_memLp i).locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        hgv_loc.integrable_smul_right_of_hasCompactSupport hφ.continuous hφ_supp
    have hfun :
        (fun x => (u x - v x) * (fderiv ℝ φ x) ei) =
          (fun x => u x * (fderiv ℝ φ x) ei - v x * (fderiv ℝ φ x) ei) := by
      ext x
      ring
    have hgrad :
        (fun x => (((hu.weakGrad x - hv.weakGrad x)).ofLp i) * φ x) =
          (fun x => (hu.weakGrad x).ofLp i * φ x - (hv.weakGrad x).ofLp i * φ x) := by
      ext x
      simp [PiLp.sub_apply]
      ring
    rw [hfun, integral_sub hu_int hv_int, hu_eq, hv_eq, hgrad, integral_sub hgu_int hgv_int]
    ring

omit [NeZero d] in
@[simp] private lemma MemW1pWitness.sub_const_weakGrad
    {Ω : Set E} [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : MemW1pWitness 2 u Ω)
    (c : ℝ) (x : E) :
    (hu.subConst hΩ c).weakGrad x = hu.weakGrad x := rfl

omit [NeZero d] in
@[simp] private lemma MemW1pWitness.sub_weakGrad
    {Ω : Set E} {u v : E → ℝ}
    (hu : MemW1pWitness 2 u Ω)
    (hv : MemW1pWitness 2 v Ω)
    (x : E) :
    (hu.sub hv).weakGrad x = hu.weakGrad x - hv.weakGrad x := rfl

private theorem aestronglyMeasurable_matMulE
    {Ω : Set E}
    (A : EllipticCoeff d Ω)
    {G : E → E}
    (hG : AEStronglyMeasurable G (volume.restrict Ω)) :
    AEStronglyMeasurable (fun x => matMulE (A.a x) (G x)) (volume.restrict Ω) := by
  have hG_ofLp_cont : Continuous (fun y : E => (WithLp.ofLp y : Fin d → ℝ)) := by
    simpa using (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ))
  have hG_ofLp :
      AEStronglyMeasurable (fun x => (G x).ofLp) (volume.restrict Ω) :=
    hG_ofLp_cont.comp_aestronglyMeasurable hG
  have hmulVec :
      AEMeasurable (fun x => Matrix.mulVec (A.a x) (G x).ofLp) (volume.restrict Ω) := by
    refine AEMeasurable.of_eval ?_
    intro i
    have hmeas_sum :
        AEMeasurable
          (∑ j : Fin d, fun x => A.a x i j * (G x).ofLp j)
          (volume.restrict Ω) := by
      refine Finset.aemeasurable_sum (s := (Finset.univ : Finset (Fin d)))
        (f := fun j x => A.a x i j * (G x).ofLp j) ?_
      intro j _
      have hGj : AEMeasurable (fun x => (G x).ofLp j) (volume.restrict Ω) := by
        simpa using
          (Continuous.comp_aestronglyMeasurable (continuous_apply j) hG_ofLp).aemeasurable
      exact (A.measurable_apply i j).aemeasurable.mul hGj
    convert hmeas_sum using 1
    ext x
    simp [Matrix.mulVec, dotProduct]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp_aestronglyMeasurable
    hmulVec.aestronglyMeasurable

noncomputable def deGiorgiCutoffTestWitnessWeighted
    {Ω : Set E}
    (hΩ : IsOpen Ω)
    {u η : E → ℝ} {k C₀ C₁ : ℝ}
    (hw_trunc : MemW1pWitness 2 (positivePartSub u k) Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hη_bound : ∀ x, |η x| ≤ C₀)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁) :
    MemW1pWitness 2 (deGiorgiCutoffTestGeneral η u k) Ω := by
  let hwη :=
    hw_trunc.mulSmoothBounded hΩ hη
      (C₀ := C₀) (C₁ := C₁) hC₀ hC₁ hη_bound hη_grad_bound
  exact
    hwη.mulSmoothBounded hΩ hη
      (C₀ := C₀) (C₁ := C₁) hC₀ hC₁ hη_bound hη_grad_bound

omit [NeZero d] in
lemma deGiorgiCutoffTestWitnessWeighted_grad
    {Ω : Set E}
    (hΩ : IsOpen Ω)
    {u η : E → ℝ} {k C₀ C₁ : ℝ}
    (hw_trunc : MemW1pWitness 2 (positivePartSub u k) Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hη_bound : ∀ x, |η x| ≤ C₀)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁)
    (x : E) :
    (deGiorgiCutoffTestWitnessWeighted hΩ hw_trunc hη hC₀ hC₁ hη_bound hη_grad_bound).weakGrad x =
      η x ^ 2 • hw_trunc.weakGrad x +
        (2 * η x * positivePartSub u k x) • deGiorgiFderivVec η x := by
  ext i
  simp [deGiorgiCutoffTestWitnessWeighted, MemW1pWitness.mulSmoothBounded,
    deGiorgiFderivVec_apply]
  ring

private lemma truncGrad_eq_on_superlevel
    {Ω : Set E}
    [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω)
    {u : E → ℝ} {k : ℝ}
    (hu : MemW1pWitness 2 u Ω)
    (hw_trunc : MemW1pWitness 2 (positivePartSub u k) Ω) :
    ∀ᵐ x ∂(volume.restrict Ω), k < u x → hu.weakGrad x = hw_trunc.weakGrad x := by
  let w : E → ℝ := positivePartSub u k
  let hw_shift : MemW1pWitness 2 (fun x => u x - k) Ω := hu.subConst hΩ k
  let hw_diff : MemW1pWitness 2 (fun x => u x - k - w x) Ω := hw_shift.sub hw_trunc
  have hcomp :
      ∀ i : Fin d, ∀ᵐ x ∂(volume.restrict Ω), k < u x → hu.weakGrad x i = hw_trunc.weakGrad x
        i := by
    intro i
    have hz := hw_diff.weakGrad_ae_eq_zero_on_zeroSet hΩ i
    filter_upwards [hz] with x hx hku
    have hfun : (u x - k - w x) = 0 := by
      have huxk : 0 ≤ u x - k := le_of_lt (sub_pos.mpr hku)
      simp [w, positivePartSub, max_eq_left huxk]
    have hgrad0 : hw_diff.weakGrad x i = 0 := hx hfun
    have hgrad0' :
        (hu.weakGrad x).ofLp i - (hw_trunc.weakGrad x).ofLp i = 0 := by
      simpa [hw_diff, hw_shift, w, MemW1pWitness.sub, MemW1pWitness.subConst] using hgrad0
    exact sub_eq_zero.mp hgrad0'
  filter_upwards [ae_all_iff.2 hcomp] with x hx hku
  ext i
  exact hx i hku

private lemma truncGrad_zero_on_sublevel
    {Ω : Set E}
    (hΩ : IsOpen Ω)
    {u : E → ℝ} {k : ℝ}
    (hw_trunc : MemW1pWitness 2 (positivePartSub u k) Ω) :
    ∀ᵐ x ∂(volume.restrict Ω), u x ≤ k → hw_trunc.weakGrad x = 0 := by
  let w : E → ℝ := positivePartSub u k
  have hcomp :
      ∀ i : Fin d, ∀ᵐ x ∂(volume.restrict Ω), u x ≤ k → hw_trunc.weakGrad x i = 0 := by
    intro i
    have hz := hw_trunc.weakGrad_ae_eq_zero_on_zeroSet hΩ i
    filter_upwards [hz] with x hx huk
    have hwx : w x = 0 := by
      have huxk : u x - k ≤ 0 := by linarith
      simp [w, positivePartSub, max_eq_right huxk]
    exact hx hwx
  filter_upwards [ae_all_iff.2 hcomp] with x hx huk
  ext i
  exact hx i huk

private lemma weighted_caccioppoli_pointwise_core
    {Λ η ζ Q M v : ℝ}
    (hΛ : 0 < Λ)
    (hcoeff : |M| ^ 2 ≤ Λ * Q) :
    2 * η * |v| * ζ * |M| ≤
      (1 / 2 : ℝ) * η ^ 2 * Q + 2 * Λ * ζ ^ 2 * |v| ^ 2 := by
  let s := Real.sqrt (2 * Λ)
  have hs_pos : 0 < s := by
    dsimp [s]
    apply Real.sqrt_pos.2
    positivity
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hs_sq : s ^ 2 = 2 * Λ := by
    dsimp [s]
    rw [Real.sq_sqrt]
    positivity
  have hyoung :
      2 * (η * |M| / s) * (s * ζ * |v|) ≤
        (η * |M| / s) ^ 2 + (s * ζ * |v|) ^ 2 := by
    nlinarith [sq_nonneg ((η * |M| / s) - (s * ζ * |v|))]
  have hcoeff' : η ^ 2 * |M| ^ 2 / (2 * Λ) ≤ (1 / 2 : ℝ) * η ^ 2 * Q := by
    have hmul :
        (η ^ 2 / (2 * Λ)) * (|M| ^ 2) ≤ (η ^ 2 / (2 * Λ)) * (Λ * Q) := by
      refine mul_le_mul_of_nonneg_left hcoeff ?_
      positivity
    have hfac : (η ^ 2 / (2 * Λ)) * (Λ * Q) = (1 / 2 : ℝ) * η ^ 2 * Q := by
      field_simp [hΛ.ne']
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul.trans_eq hfac
  have hmain :
      2 * η * |v| * ζ * |M| ≤ η ^ 2 * |M| ^ 2 / (2 * Λ) + 2 * Λ * ζ ^ 2 * |v| ^ 2 := by
    have hconv :
        2 * (η * |M| / s) * (s * ζ * |v|) =
          2 * η * |v| * ζ * |M| := by
      field_simp [hs_ne]
    have hsq1 :
        (η * |M| / s) ^ 2 = η ^ 2 * |M| ^ 2 / (2 * Λ) := by
      rw [div_pow, hs_sq]
      field_simp [hΛ.ne']
    have hsq2 :
        (s * ζ * |v|) ^ 2 = 2 * Λ * ζ ^ 2 * |v| ^ 2 := by
      rw [mul_pow, mul_pow, hs_sq]
    rwa [hconv, hsq1, hsq2] at hyoung
  have hsum :
      η ^ 2 * |M| ^ 2 / (2 * Λ) + 2 * Λ * ζ ^ 2 * |v| ^ 2 ≤
        (1 / 2 : ℝ) * η ^ 2 * Q + 2 * Λ * ζ ^ 2 * |v| ^ 2 := by
    nlinarith [hcoeff']
  exact hmain.trans hsum

private theorem weighted_caccioppoli_absorb_core
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Q M η ζ v : α → ℝ} {Λ : ℝ}
    (hΛ : 0 < Λ)
    (hcore :
      ∫ x, η x ^ 2 * Q x ∂μ ≤ ∫ x, 2 * η x * |v x| * ζ x * |M x| ∂μ)
    (hcoeff : ∀ᵐ x ∂μ, |M x| ^ 2 ≤ Λ * Q x)
    (hleft_int : Integrable (fun x => η x ^ 2 * Q x) μ)
    (hcross_int : Integrable (fun x => 2 * η x * |v x| * ζ x * |M x|) μ)
    (hbound_int : Integrable (fun x => ζ x ^ 2 * |v x| ^ 2) μ) :
    ∫ x, η x ^ 2 * Q x ∂μ ≤ 4 * Λ * ∫ x, ζ x ^ 2 * |v x| ^ 2 ∂μ := by
  have hupper_pt :
      ∀ᵐ x ∂μ,
        2 * η x * |v x| * ζ x * |M x| ≤
          (1 / 2 : ℝ) * η x ^ 2 * Q x + 2 * Λ * ζ x ^ 2 * |v x| ^ 2 := by
    filter_upwards [hcoeff] with x hx
    exact weighted_caccioppoli_pointwise_core hΛ hx
  have hupper_int :
      Integrable (fun x => (1 / 2 : ℝ) * η x ^ 2 * Q x + 2 * Λ * ζ x ^ 2 * |v x| ^ 2) μ := by
    refine ((hleft_int.const_mul (1 / 2 : ℝ)).add
      (hbound_int.const_mul (2 * Λ))).congr ?_
    filter_upwards with x
    change (1 / 2 : ℝ) * (η x ^ 2 * Q x) + 2 * Λ * (ζ x ^ 2 * |v x| ^ 2) =
      (1 / 2 : ℝ) * η x ^ 2 * Q x + 2 * Λ * ζ x ^ 2 * |v x| ^ 2
    ring
  have hcross_bound :
      ∫ x, 2 * η x * |v x| * ζ x * |M x| ∂μ ≤
        ∫ x, (1 / 2 : ℝ) * η x ^ 2 * Q x + 2 * Λ * ζ x ^ 2 * |v x| ^ 2 ∂μ := by
    refine integral_mono_ae hcross_int hupper_int ?_
    exact hupper_pt
  have hsplit :
      ∫ x, (1 / 2 : ℝ) * η x ^ 2 * Q x + 2 * Λ * ζ x ^ 2 * |v x| ^ 2 ∂μ =
        (1 / 2 : ℝ) * ∫ x, η x ^ 2 * Q x ∂μ + 2 * Λ * ∫ x, ζ x ^ 2 * |v x| ^ 2 ∂μ := by
    have hrewrite :
        (fun x => (1 / 2 : ℝ) * η x ^ 2 * Q x + 2 * Λ * ζ x ^ 2 * |v x| ^ 2) =
          (fun x => ((1 / 2 : ℝ) * (η x ^ 2 * Q x)) + ((2 * Λ) * (ζ x ^ 2 * |v x| ^ 2))) := by
      funext x
      ring
    rw [hrewrite, integral_add (hleft_int.const_mul (1 / 2 : ℝ)) (hbound_int.const_mul (2 * Λ))]
    rw [integral_const_mul, integral_const_mul]
  have hmain :
      ∫ x, η x ^ 2 * Q x ∂μ ≤
        (1 / 2 : ℝ) * ∫ x, η x ^ 2 * Q x ∂μ + 2 * Λ * ∫ x, ζ x ^ 2 * |v x| ^ 2 ∂μ := by
    calc
      ∫ x, η x ^ 2 * Q x ∂μ ≤ ∫ x, 2 * η x * |v x| * ζ x * |M x| ∂μ := hcore
      _ ≤ ∫ x, (1 / 2 : ℝ) * η x ^ 2 * Q x + 2 * Λ * ζ x ^ 2 * |v x| ^ 2 ∂μ := hcross_bound
      _ = (1 / 2 : ℝ) * ∫ x, η x ^ 2 * Q x ∂μ + 2 * Λ * ∫ x, ζ x ^ 2 * |v x| ^ 2 ∂μ := hsplit
  linarith

/-- PDE-facing weighted Caccioppoli inequality for the truncated subsolution
test `η² (u-k)₊`. The analytic core of the argument is isolated here for
downstream reuse. -/
theorem caccioppoli_weighted_of_subsolution
    {Ω : Set E}
    [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω)
    (A : EllipticCoeff d Ω)
    {u η : E → ℝ} {k : ℝ}
    (hsub : IsSubsolution A u)
    (hu : MemW1pWitness 2 u Ω)
    (hw_trunc : MemW1pWitness 2 (positivePartSub u k) Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    {C₀ C₁ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hη_bound : ∀ x, |η x| ≤ C₀)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁)
    (hη_admissible : MemW01p 2 (deGiorgiCutoffTestGeneral η u k) Ω) :
    ∫ x in Ω, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume ≤
      4 * ellipticityRatio A *
        ∫ x in Ω, ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2 ∂volume := by
  let μ : Measure E := volume.restrict Ω
  let hwφ : MemW1pWitness 2 (deGiorgiCutoffTestGeneral η u k) Ω :=
    deGiorgiCutoffTestWitnessWeighted hΩ hw_trunc hη hC₀ hC₁ hη_bound hη_grad_bound
  let Equad : E → ℝ := bilinFormIntegrandOfCoeff A hw_trunc hw_trunc
  let leftTerm : E → ℝ := fun x => η x ^ 2 * Equad x
  let gradEtaNorm : E → ℝ := fun x => ‖fderiv ℝ η x‖
  let fluxNorm : E → ℝ := fun x => ‖matMulE (A.a x) (hw_trunc.weakGrad x)‖
  let crossAbs : E → ℝ :=
    fun x => 2 * η x * positivePartSub u k x * fluxNorm x * gradEtaNorm x
  let crossInner : E → ℝ :=
    fun x =>
      (2 * η x * positivePartSub u k x) *
        inner ℝ (matMulE (A.a x) (hw_trunc.weakGrad x)) (deGiorgiFderivVec η x)
  let coreIntegrand : E → ℝ := fun x => leftTerm x + crossInner x
  have hsub_test :
      bilinFormOfCoeff A hu hwφ ≤ 0 := by
    exact hsub.2 hu (deGiorgiCutoffTestGeneral η u k) hη_admissible hwφ
      (deGiorgiCutoffTestGeneral_nonneg hη_nonneg)
  have htrunc_sq_int :
      Integrable (fun x => ‖hw_trunc.weakGrad x‖ ^ 2) μ := by
    simpa [pow_two, μ] using hw_trunc.weakGrad_norm_memLp.integrable_sq
  have hweighted_grad_sq_int :
      Integrable (fun x => η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2) μ := by
    refine Integrable.mono' (htrunc_sq_int.const_mul (C₀ ^ 2)) ?_ ?_
    · exact
        (((hη.continuous.pow 2).aemeasurable).mul
          htrunc_sq_int.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    · filter_upwards with x
      have hη_sq_le : η x ^ 2 ≤ C₀ ^ 2 := by
        exact sq_le_sq.mpr (by simpa [abs_of_nonneg hC₀] using hη_bound x)
      have hgrad_nonneg : 0 ≤ ‖hw_trunc.weakGrad x‖ ^ 2 := by positivity
      have hterm_nonneg : 0 ≤ η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 := by positivity
      have hle :
          η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ≤
            C₀ ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hη_sq_le hgrad_nonneg
      simpa [Real.norm_eq_abs, abs_of_nonneg hterm_nonneg] using hle
  have hpos_sq_int :
      Integrable (fun x => |positivePartSub u k x| ^ 2) μ := by
    simpa [pow_two, μ] using hw_trunc.memLp.integrable_sq
  have hbound_int :
      Integrable (fun x => gradEtaNorm x ^ 2 * |positivePartSub u k x| ^ 2) μ := by
    refine Integrable.mono' (hpos_sq_int.const_mul (C₁ ^ 2)) ?_ ?_
    · exact
        ((((hη.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).norm.pow
          2).aemeasurable).mul
          hpos_sq_int.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    · filter_upwards with x
      have hfd_sq_le : gradEtaNorm x ^ 2 ≤ C₁ ^ 2 := by
        exact sq_le_sq.mpr (by
          simp [gradEtaNorm, abs_of_nonneg (norm_nonneg _), abs_of_nonneg hC₁, hη_grad_bound x])
      have hpos_nonneg : 0 ≤ |positivePartSub u k x| ^ 2 := by positivity
      have hterm_nonneg : 0 ≤ gradEtaNorm x ^ 2 * |positivePartSub u k x| ^ 2 := by positivity
      have hle :
          gradEtaNorm x ^ 2 * |positivePartSub u k x| ^ 2 ≤
            C₁ ^ 2 * |positivePartSub u k x| ^ 2 :=
        mul_le_mul_of_nonneg_right hfd_sq_le hpos_nonneg
      simpa [Real.norm_eq_abs, abs_of_nonneg hterm_nonneg] using hle
  have hE_nonneg :
      ∀ᵐ x ∂μ, 0 ≤ Equad x := by
    filter_upwards [A.ae_coercive_nonneg] with x hx
    simpa [Equad, bilinFormIntegrandOfCoeff, real_inner_comm] using hx (hw_trunc.weakGrad x)
  have hleft_int :
      Integrable leftTerm μ := by
    refine Integrable.mono' (hweighted_grad_sq_int.const_mul A.Λ) ?_ ?_
    · exact
        (((hη.continuous.pow 2).aemeasurable).mul
          (aestronglyMeasurable_bilinFormIntegrandOfCoeff A hw_trunc
            hw_trunc).aemeasurable).aestronglyMeasurable
    · filter_upwards [A.quadratic_upper, hE_nonneg] with x hx_quad hx_nonneg
      have hη_sq_nonneg : 0 ≤ η x ^ 2 := by positivity
      have hdom :
          η x ^ 2 * Equad x ≤ η x ^ 2 * (A.Λ * ‖hw_trunc.weakGrad x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (by simpa [Equad, bilinFormIntegrandOfCoeff, real_inner_comm] using
            hx_quad (hw_trunc.weakGrad x)) hη_sq_nonneg
      have hrhs_nonneg : 0 ≤ A.Λ * (η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2) := by
        exact mul_nonneg A.Λ_nonneg (by positivity)
      have hterm_nonneg : 0 ≤ leftTerm x := by
        exact mul_nonneg hη_sq_nonneg hx_nonneg
      have hnorm_rhs :
          ‖A.Λ * (η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2)‖ =
            A.Λ * (η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2) := by
        rw [Real.norm_eq_abs, abs_of_nonneg hrhs_nonneg]
      calc
        ‖leftTerm x‖ = leftTerm x := by rw [Real.norm_eq_abs, abs_of_nonneg hterm_nonneg]
        _ = η x ^ 2 * Equad x := by rfl
        _ ≤ η x ^ 2 * (A.Λ * ‖hw_trunc.weakGrad x‖ ^ 2) := hdom
        _ = A.Λ * (η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2) := by ring
  have hcoeff :
      ∀ᵐ x ∂μ, |fluxNorm x| ^ 2 ≤ A.Λ * Equad x := by
    filter_upwards [A.mulVec_sq_le] with x hx
    simpa [fluxNorm, Equad, bilinFormIntegrandOfCoeff, real_inner_comm] using
      hx (hw_trunc.weakGrad x)
  have hcross_upper_pt :
      ∀ᵐ x ∂μ,
        crossAbs x ≤
          (1 / 2 : ℝ) * leftTerm x + 2 * A.Λ *
            (gradEtaNorm x ^ 2 * |positivePartSub u k x| ^ 2) := by
    filter_upwards [hcoeff] with x hx
    have hx' :=
      weighted_caccioppoli_pointwise_core
        (Λ := A.Λ) (η := η x) (ζ := gradEtaNorm x) (Q := Equad x)
        (M := fluxNorm x) (v := positivePartSub u k x) A.Λ_pos hx
    simpa [crossAbs, leftTerm, gradEtaNorm, fluxNorm, Equad, abs_of_nonneg positivePartSub_nonneg,
      mul_assoc, mul_left_comm, mul_comm]
      using hx'
  have hcross_upper_int :
      Integrable
        (fun x =>
          (1 / 2 : ℝ) * leftTerm x + 2 * A.Λ * (gradEtaNorm x ^ 2 * |positivePartSub u k x| ^ 2))
            μ := by
    let h : Integrable
        (fun x =>
          (1 / 2 : ℝ) * leftTerm x + 2 * A.Λ * (gradEtaNorm x ^ 2 * |positivePartSub u k x| ^ 2))
            μ :=
      (hleft_int.const_mul (1 / 2 : ℝ)).add (hbound_int.const_mul (2 * A.Λ))
    exact h
  have hcrossAbs_int :
      Integrable crossAbs μ := by
    refine Integrable.mono' hcross_upper_int ?_ ?_
    · simpa [crossAbs, gradEtaNorm, fluxNorm, mul_assoc, mul_left_comm, mul_comm] using
        ((((hη.continuous.aestronglyMeasurable).mul
          hw_trunc.memLp.aestronglyMeasurable).mul
          ((hη.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠
                                       0)).norm.aestronglyMeasurable)).mul
          ((aestronglyMeasurable_matMulE A
            hw_trunc.weakGrad_memLp.aestronglyMeasurable).norm)).const_mul
          (2 : ℝ)
    · filter_upwards [hcross_upper_pt] with x hx
      have hcross_nonneg : 0 ≤ crossAbs x := by
        have hηx_nonneg : 0 ≤ η x := hη_nonneg x
        have hw_nonneg : 0 ≤ positivePartSub u k x := positivePartSub_nonneg
        have hflux_nonneg : 0 ≤ fluxNorm x := norm_nonneg _
        have hgrad_nonneg : 0 ≤ gradEtaNorm x := norm_nonneg _
        have hcoeff_nonneg : 0 ≤ 2 * η x * positivePartSub u k x := by
          nlinarith
        dsimp [crossAbs]
        exact mul_nonneg (mul_nonneg hcoeff_nonneg hflux_nonneg) hgrad_nonneg
      have hrhs_nonneg :
          0 ≤ (1 / 2 : ℝ) * leftTerm x + 2 * A.Λ *
            (gradEtaNorm x ^ 2 * |positivePartSub u k x| ^ 2) := by
        exact le_trans hcross_nonneg hx
      simpa [Real.norm_eq_abs, abs_of_nonneg hcross_nonneg, abs_of_nonneg hrhs_nonneg] using hx
  have hcore_eq_ae :
      coreIntegrand =ᵐ[μ] bilinFormIntegrandOfCoeff A hu hwφ := by
    have hsuper := truncGrad_eq_on_superlevel hΩ hu hw_trunc
    have hsublevel := truncGrad_zero_on_sublevel hΩ hw_trunc
    filter_upwards [hsuper, hsublevel] with x hsuperx hsublevelx
    by_cases hku : k < u x
    · have hgrad_eq : hu.weakGrad x = hw_trunc.weakGrad x := hsuperx hku
      simp [coreIntegrand, leftTerm, crossInner, Equad, hwφ, bilinFormIntegrandOfCoeff,
        deGiorgiCutoffTestWitnessWeighted_grad, hgrad_eq, inner_add_right,
        inner_smul_right, real_inner_comm, mul_assoc, mul_comm]
    · have huk : u x ≤ k := not_lt.mp hku
      have htrunc_zero : hw_trunc.weakGrad x = 0 := hsublevelx huk
      have hw_zero : positivePartSub u k x = 0 := by
        simp [positivePartSub, max_eq_right (sub_nonpos.mpr huk)]
      simp [coreIntegrand, leftTerm, crossInner, Equad, hwφ, bilinFormIntegrandOfCoeff,
        deGiorgiCutoffTestWitnessWeighted_grad, htrunc_zero, hw_zero]
  have hcore_int :
      Integrable coreIntegrand μ := by
    refine (integrable_bilinFormIntegrandOfCoeff A hu hwφ).congr ?_
    exact hcore_eq_ae.symm
  have hcrossInner_int :
      Integrable crossInner μ := by
    convert hcore_int.sub hleft_int using 1
    ext x
    simp [coreIntegrand]
  have hcrossInner_abs_le :
      ∀ᵐ x ∂μ, |crossInner x| ≤ crossAbs x := by
    filter_upwards with x
    have hηx_nonneg : 0 ≤ η x := hη_nonneg x
    have hw_nonneg : 0 ≤ positivePartSub u k x := positivePartSub_nonneg
    have hinner :
        |inner ℝ (matMulE (A.a x) (hw_trunc.weakGrad x)) (deGiorgiFderivVec η x)| ≤
          fluxNorm x * gradEtaNorm x := by
      have := abs_real_inner_le_norm (matMulE (A.a x) (hw_trunc.weakGrad x)) (deGiorgiFderivVec η x)
      have hfdv := deGiorgi_norm_fderivVec_eq_norm_fderiv (η := η) (x := x)
      change
        |inner ℝ (matMulE (A.a x) (hw_trunc.weakGrad x)) (deGiorgiFderivVec η x)| ≤
          ‖matMulE (A.a x) (hw_trunc.weakGrad x)‖ * ‖fderiv ℝ η x‖
      simpa [hfdv, mul_comm] using this
    have hcoeff_nonneg : 0 ≤ 2 * η x * positivePartSub u k x := by
      nlinarith
    change
      |2 * η x * positivePartSub u k x *
          inner ℝ (matMulE (A.a x) (hw_trunc.weakGrad x)) (deGiorgiFderivVec η x)| ≤
        2 * η x * positivePartSub u k x * fluxNorm x * gradEtaNorm x
    rw [abs_mul, abs_of_nonneg hcoeff_nonneg]
    calc
      (2 * η x * positivePartSub u k x) *
          |inner ℝ (matMulE (A.a x) (hw_trunc.weakGrad x)) (deGiorgiFderivVec η x)|
          ≤ (2 * η x * positivePartSub u k x) * (fluxNorm x * gradEtaNorm x) := by
            exact mul_le_mul_of_nonneg_left hinner hcoeff_nonneg
      _ = 2 * η x * positivePartSub u k x * fluxNorm x * gradEtaNorm x := by
            ring
  have hcross_lower :
      -∫ x, crossAbs x ∂μ ≤ ∫ x, crossInner x ∂μ := by
    have hneg :
        ∫ x, (-1 : ℝ) * crossAbs x ∂μ ≤ ∫ x, crossInner x ∂μ := by
      refine integral_mono_ae (hcrossAbs_int.const_mul (-1)) hcrossInner_int ?_
      filter_upwards [hcrossInner_abs_le] with x hx
      exact show (-1 : ℝ) * crossAbs x ≤ crossInner x by
        simpa using (abs_le.mp hx).1
    simpa [integral_neg] using hneg
  have hcore_integral :
      ∫ x, leftTerm x ∂μ ≤ ∫ x, crossAbs x ∂μ := by
    have hsub_test' :
        ∫ x, coreIntegrand x ∂μ ≤ 0 := by
      calc
        ∫ x, coreIntegrand x ∂μ = bilinFormOfCoeff A hu hwφ := by
          unfold bilinFormOfCoeff
          exact integral_congr_ae hcore_eq_ae
        _ ≤ 0 := hsub_test
    have hsplit :
        ∫ x, coreIntegrand x ∂μ = ∫ x, leftTerm x ∂μ + ∫ x, crossInner x ∂μ := by
      rw [show coreIntegrand = fun x => leftTerm x + crossInner x by
            funext x; simp [coreIntegrand]]
      exact integral_add hleft_int hcrossInner_int
    linarith
  have hleft_bound :
      ∫ x, leftTerm x ∂μ ≤ 4 * A.Λ * ∫ x, gradEtaNorm x ^ 2 * |positivePartSub u k x| ^ 2 ∂μ := by
    have hcore_absorb :
        ∫ x, η x ^ 2 * Equad x ∂μ ≤
          4 * A.Λ * ∫ x, gradEtaNorm x ^ 2 * |positivePartSub u k x| ^ 2 ∂μ := by
      have hcore' :
          ∫ x, η x ^ 2 * Equad x ∂μ ≤
            ∫ x, 2 * η x * |positivePartSub u k x| * gradEtaNorm x * |fluxNorm x| ∂μ := by
        simpa [crossAbs, fluxNorm, gradEtaNorm, abs_of_nonneg positivePartSub_nonneg,
          abs_of_nonneg (norm_nonneg _), mul_assoc, mul_left_comm, mul_comm]
          using hcore_integral
      have hcross_int' :
          Integrable (fun x => 2 * η x * |positivePartSub u k x| * gradEtaNorm x * |fluxNorm x|)
            μ := by
        simpa [crossAbs, fluxNorm, gradEtaNorm, abs_of_nonneg positivePartSub_nonneg,
          abs_of_nonneg (norm_nonneg _), mul_assoc, mul_left_comm, mul_comm]
          using hcrossAbs_int
      exact
        weighted_caccioppoli_absorb_core
          (μ := μ) (Q := Equad) (M := fluxNorm) (η := η)
          (ζ := gradEtaNorm) (v := positivePartSub u k) (Λ := A.Λ)
          A.Λ_pos hcore' hcoeff
          (by simpa [leftTerm] using hleft_int) hcross_int' hbound_int
    simpa [leftTerm] using hcore_absorb
  have hcoercive_weighted :
      A.lam * ∫ x in Ω, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume ≤ ∫ x, leftTerm x ∂μ := by
    have hcoercive_ae :
        ∀ᵐ x ∂μ,
          A.lam * (η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2) ≤ leftTerm x := by
      filter_upwards [A.coercive] with x hx
      have hη_sq_nonneg : 0 ≤ η x ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left (hx (hw_trunc.weakGrad x)) hη_sq_nonneg
      simpa [leftTerm, Equad, bilinFormIntegrandOfCoeff, real_inner_comm,
        mul_assoc, mul_left_comm, mul_comm] using this
    have hleftSide_int :
        Integrable (fun x => A.lam * (η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2)) μ := by
      simpa [μ] using hweighted_grad_sq_int.const_mul A.lam
    calc
      A.lam * ∫ x in Ω, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume
          = ∫ x, A.lam * (η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2) ∂μ := by
              simp [μ, integral_const_mul]
      _ ≤ ∫ x, leftTerm x ∂μ := by
            exact integral_mono_ae hleftSide_int hleft_int hcoercive_ae
  have hmain :
      A.lam * ∫ x in Ω, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume ≤
        4 * A.Λ * ∫ x, gradEtaNorm x ^ 2 * |positivePartSub u k x| ^ 2 ∂μ := by
    exact hcoercive_weighted.trans hleft_bound
  have hlam_ne : A.lam ≠ 0 := ne_of_gt A.hlam
  have hdiv :
      ∫ x in Ω, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume ≤
        (4 * A.Λ * ∫ x, gradEtaNorm x ^ 2 * |positivePartSub u k x| ^ 2 ∂μ) / A.lam := by
    refine (le_div_iff₀ A.hlam).2 ?_
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmain
  calc
    ∫ x in Ω, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume
        ≤ (4 * A.Λ * ∫ x, gradEtaNorm x ^ 2 * |positivePartSub u k x| ^ 2 ∂μ) / A.lam := hdiv
    _ = 4 * ellipticityRatio A *
          ∫ x in Ω, ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2 ∂volume := by
          simp [μ, ellipticityRatio, gradEtaNorm, div_eq_mul_inv, mul_assoc, mul_left_comm,
            mul_comm]

/-- Ball-specialized weighted Caccioppoli inequality, using the generalized
cutoff admissibility theorem from the previous section. -/
theorem caccioppoli_weighted_on_ball_of_ballPosPart
    {u η : E → ℝ} {x₀ : E} {s Cη k : ℝ}
    (A : EllipticCoeff d (Metric.ball x₀ s))
    (_hs : 0 < s)
    (hsub : IsSubsolution A u)
    (hu : MemW1pWitness 2 u (Metric.ball x₀ s))
    (hw_trunc : MemW1pWitness 2 (positivePartSub u k) (Metric.ball x₀ s))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hCη : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s) :
    ∫ x in Metric.ball x₀ s, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume ≤
      4 * ellipticityRatio A *
        ∫ x in Metric.ball x₀ s, ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2 ∂volume := by
  let _ := _hs
  have : IsFiniteMeasure (volume.restrict (Metric.ball x₀ s)) := by
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  have hη_comp : HasCompactSupport η :=
    hasCompactSupport_of_tsupport_subset_ball hη_sub_ball
  have hη_admissible :
      MemW01p 2 (deGiorgiCutoffTestGeneral η u k) (Metric.ball x₀ s) :=
    deGiorgiCutoffTest_memW01p_of_truncWitness
      isOpen_ball hw_trunc hη (by norm_num) hCη hη_bound hη_grad_bound hη_comp hη_sub_ball
  exact caccioppoli_weighted_of_subsolution isOpen_ball A hsub hu hw_trunc hη hη_nonneg
    (by norm_num) hCη hη_bound hη_grad_bound hη_admissible

/-- Ball-specialized weighted Caccioppoli inequality with the truncation witness
constructed from the concrete Chapter 02 positive-part API. -/
theorem caccioppoli_weighted_on_ball_of_posPartApprox
    {u η : E → ℝ} {x₀ : E} {s Cη k : ℝ}
    (A : EllipticCoeff d (Metric.ball x₀ s))
    (hs : 0 < s)
    (hsub : IsSubsolution A u)
    (hu : MemW1pWitness 2 u (Metric.ball x₀ s))
    (happroxBallShift :
      ∃ ψ : ℕ → E → ℝ,
        (∀ n, ContDiff ℝ 1 (ψ n)) ∧
        (∀ n, HasCompactSupport (ψ n)) ∧
        Tendsto
          (fun n =>
            eLpNorm (fun x => ψ n x - (u x - k)) 2
              (volume.restrict (Metric.ball x₀ s)))
          atTop (nhds 0) ∧
        (∀ i : Fin d,
          Tendsto
            (fun n =>
              eLpNorm
                (fun x =>
                  (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hu.weakGrad x i)
                2 (volume.restrict (Metric.ball x₀ s)))
            atTop (nhds 0)))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hCη : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s) :
    ∫ x in Metric.ball x₀ s, η x ^ 2 * ‖(positivePartSubMemW1pWitnessOnBall
        hs hu k happroxBallShift).weakGrad x‖ ^ 2 ∂volume ≤
      4 * ellipticityRatio A *
        ∫ x in Metric.ball x₀ s, ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2 ∂volume := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball x₀ s)) := by
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  let hw_trunc : MemW1pWitness 2 (positivePartSub u k) (Metric.ball x₀ s) :=
    positivePartSubMemW1pWitnessOnBall hs hu k happroxBallShift
  have hη_admissible :
      MemW01p 2 (deGiorgiCutoffTestGeneral η u k) (Metric.ball x₀ s) :=
    deGiorgiCutoffTest_memW01p_on_ball_of_ballPosPartApprox
      hs hu hη hη_bound hCη hη_grad_bound hη_sub_ball k happroxBallShift
  change
    ∫ x in Metric.ball x₀ s, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume ≤
      4 * ellipticityRatio A *
        ∫ x in Metric.ball x₀ s, ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2 ∂volume
  exact caccioppoli_weighted_of_subsolution isOpen_ball A hsub hu hw_trunc hη hη_nonneg
    (by norm_num) hCη hη_bound hη_grad_bound hη_admissible

/-- Localized De Giorgi energy estimate on concentric balls. This packages the
weighted Caccioppoli inequality together with the localization step. -/
theorem deGiorgi_energy_estimate_on_concentricBalls_of_ballPosPart
    {u η : E → ℝ} {x₀ : E} {r s Cη k : ℝ}
    (A : EllipticCoeff d (Metric.ball x₀ s))
    (hr : 0 < r) (hrs : r < s)
    (hsub : IsSubsolution A u)
    (hu : MemW1pWitness 2 u (Metric.ball x₀ s))
    (hw_trunc : MemW1pWitness 2 (positivePartSub u k) (Metric.ball x₀ s))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_eq_one : ∀ x ∈ Metric.ball x₀ r, η x = 1)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hCη : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s) :
    ∫ x in Metric.ball x₀ r, ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume ≤
      4 * ellipticityRatio A * Cη ^ 2 *
        ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume := by
  have hs : 0 < s := lt_trans hr hrs
  have htrunc_sq_int :
      IntegrableOn (fun x => ‖hw_trunc.weakGrad x‖ ^ 2)
        (Metric.ball x₀ s) volume := by
    let h : IntegrableOn (fun x => ‖hw_trunc.weakGrad x‖ ^ 2)
        (Metric.ball x₀ s) volume := hw_trunc.weakGrad_norm_memLp.integrable_sq
    exact h
  have hweighted_int :
      IntegrableOn (fun x => η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2)
        (Metric.ball x₀ s) volume := by
    refine Integrable.mono' htrunc_sq_int ?_ ?_
    · exact
        (((hη.continuous.pow 2).aemeasurable).mul
          htrunc_sq_int.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    · filter_upwards with x
      have hηx_nonneg : 0 ≤ η x := hη_nonneg x
      have hηx_le_one : η x ≤ 1 := by
        simpa [abs_of_nonneg hηx_nonneg] using hη_bound x
      have hηx_sq_le_one : η x ^ 2 ≤ 1 := by
        nlinarith
      have hgw_nonneg : 0 ≤ ‖hw_trunc.weakGrad x‖ ^ 2 := by positivity
      have hprod_nonneg : 0 ≤ η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 := by positivity
      have hle : η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ≤ ‖hw_trunc.weakGrad x‖ ^ 2 := by
        nlinarith
      simpa [Real.norm_eq_abs, abs_of_nonneg hprod_nonneg, abs_of_nonneg hgw_nonneg] using hle
  have hpos_sq_int :
      IntegrableOn (fun x => |positivePartSub u k x| ^ 2)
        (Metric.ball x₀ s) volume := by
    refine hw_trunc.memLp.integrable_sq.congr ?_
    filter_upwards with x
    rw [sq_abs]
  have hgrad_term_int :
      IntegrableOn (fun x => ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2)
        (Metric.ball x₀ s) volume := by
    refine Integrable.mono' (hpos_sq_int.const_mul (Cη ^ 2)) ?_ ?_
    · exact
        ((((hη.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).norm.pow
          2).aemeasurable).mul
          hpos_sq_int.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    · filter_upwards with x
      have hfd_sq_le : ‖fderiv ℝ η x‖ ^ 2 ≤ Cη ^ 2 := by
        exact sq_le_sq.mpr (by
          simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hCη] using hη_grad_bound x)
      have hpos_nonneg : 0 ≤ |positivePartSub u k x| ^ 2 := by positivity
      have hterm_nonneg :
          0 ≤ ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2 := by positivity
      have hle :
          ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2 ≤
            Cη ^ 2 * |positivePartSub u k x| ^ 2 :=
        mul_le_mul_of_nonneg_right hfd_sq_le hpos_nonneg
      simpa [Real.norm_eq_abs, abs_of_nonneg hterm_nonneg] using hle
  have hweighted :
      ∫ x in Metric.ball x₀ s, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume ≤
        (4 * ellipticityRatio A) *
          ∫ x in Metric.ball x₀ s, ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2
            ∂volume := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      caccioppoli_weighted_on_ball_of_ballPosPart
        A hs hsub hu hw_trunc hη hη_nonneg hη_bound hCη hη_grad_bound hη_sub_ball
  have hleft_eq :
      ∫ x in Metric.ball x₀ r, ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume =
        ∫ x in Metric.ball x₀ r, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume := by
    refine integral_congr_ae ?_
    refine (ae_restrict_iff' (μ := volume) measurableSet_ball).2 ?_
    filter_upwards with x hx
    simp [hη_eq_one x hx]
  have hweighted_nonneg :
      ∀ x, 0 ≤ η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 := by
    intro x
    positivity
  have hleft_mono :
      ∫ x in Metric.ball x₀ r, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume ≤
        ∫ x in Metric.ball x₀ s, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume := by
    exact setIntegral_mono_set hweighted_int
      (ae_of_all _ hweighted_nonneg)
      (ae_of_all _ (Metric.ball_subset_ball (le_of_lt hrs)))
  have hgrad_bound :
      ∫ x in Metric.ball x₀ s, ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2 ∂volume ≤
        ∫ x in Metric.ball x₀ s, Cη ^ 2 * |positivePartSub u k x| ^ 2 ∂volume := by
    refine integral_mono_ae hgrad_term_int (hpos_sq_int.const_mul (Cη ^ 2)) ?_
    refine (ae_restrict_iff' (μ := volume) measurableSet_ball).2 ?_
    filter_upwards with x hx
    have hfd_sq_le : ‖fderiv ℝ η x‖ ^ 2 ≤ Cη ^ 2 := by
      exact sq_le_sq.mpr (by
        simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hCη] using hη_grad_bound x)
    have hpos_nonneg : 0 ≤ |positivePartSub u k x| ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_right hfd_sq_le hpos_nonneg
  have hcoeff_nonneg : 0 ≤ 4 * ellipticityRatio A := by
    have hRatio_nonneg : 0 ≤ ellipticityRatio A := A.ellipticityRatio_nonneg
    nlinarith
  calc
    ∫ x in Metric.ball x₀ r, ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume
        = ∫ x in Metric.ball x₀ r, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume := hleft_eq
    _ ≤ ∫ x in Metric.ball x₀ s, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume := hleft_mono
    _ ≤ (4 * ellipticityRatio A) *
          ∫ x in Metric.ball x₀ s, ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2
            ∂volume := hweighted
    _ ≤ (4 * ellipticityRatio A) *
          ∫ x in Metric.ball x₀ s, Cη ^ 2 * |positivePartSub u k x| ^ 2 ∂volume := by
            exact mul_le_mul_of_nonneg_left hgrad_bound hcoeff_nonneg
    _ = 4 * ellipticityRatio A * Cη ^ 2 *
          ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume := by
            rw [integral_const_mul]
            ring

/-- Localized De Giorgi energy estimate using the concrete Chapter 02
positive-part witness constructor on the outer ball. -/
theorem deGiorgi_energy_estimate_on_concentricBalls_of_posPartApprox
    {u η : E → ℝ} {x₀ : E} {r s Cη k : ℝ}
    (A : EllipticCoeff d (Metric.ball x₀ s))
    (hs : 0 < s) (hr : 0 < r) (hrs : r < s)
    (hsub : IsSubsolution A u)
    (hu : MemW1pWitness 2 u (Metric.ball x₀ s))
    (happroxBallShift :
      ∃ ψ : ℕ → E → ℝ,
        (∀ n, ContDiff ℝ 1 (ψ n)) ∧
        (∀ n, HasCompactSupport (ψ n)) ∧
        Tendsto
          (fun n =>
            eLpNorm (fun x => ψ n x - (u x - k)) 2
              (volume.restrict (Metric.ball x₀ s)))
          atTop (nhds 0) ∧
        (∀ i : Fin d,
          Tendsto
            (fun n =>
              eLpNorm
                (fun x =>
                  (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hu.weakGrad x i)
                2 (volume.restrict (Metric.ball x₀ s)))
            atTop (nhds 0)))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_eq_one : ∀ x ∈ Metric.ball x₀ r, η x = 1)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hCη : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s) :
    ∫ x in Metric.ball x₀ r,
        ‖(positivePartSubMemW1pWitnessOnBall hs hu k happroxBallShift).weakGrad x‖ ^ 2
          ∂volume ≤
      4 * ellipticityRatio A * Cη ^ 2 *
        ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume := by
  let hw_trunc : MemW1pWitness 2 (positivePartSub u k) (Metric.ball x₀ s) :=
    positivePartSubMemW1pWitnessOnBall hs hu k happroxBallShift
  change
    ∫ x in Metric.ball x₀ r, ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume ≤
      4 * ellipticityRatio A * Cη ^ 2 *
        ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume
  exact
    deGiorgi_energy_estimate_on_concentricBalls_of_ballPosPart
      A hr hrs hsub hu hw_trunc hη hη_nonneg hη_eq_one hη_bound hCη
      hη_grad_bound hη_sub_ball

end WeightedPDE

/-- Chebyshev bound for the superlevel set `{u > λ}` using `(u-θ)₊`. -/
theorem superlevel_measureReal_le_integral_posPart
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {u : α → ℝ} {θ lam : ℝ}
    (hθl : θ < lam)
    (hint : Integrable (fun x => |positivePartSub u θ x| ^ 2) μ) :
    μ.real {x | lam < u x} ≤
      ((lam - θ) ^ 2)⁻¹ * ∫ x, |positivePartSub u θ x| ^ 2 ∂μ := by
  let f : α → ℝ := fun x => |positivePartSub u θ x| ^ 2
  let ε : ℝ := (lam - θ) ^ 2
  have hε_pos : 0 < ε := by
    dsimp [ε]
    nlinarith
  have hf_nonneg : 0 ≤ᵐ[μ] f := by
    refine Filter.Eventually.of_forall ?_
    intro x
    dsimp [f]
    positivity
  have hmarkov :
      ε * μ.real {x | ε ≤ f x} ≤ ∫ x, f x ∂μ := by
    simpa [f, ε] using
      (MeasureTheory.mul_meas_ge_le_integral_of_nonneg (μ := μ) hf_nonneg hint ε)
  have hsubset : {x | lam < u x} ⊆ {x | ε ≤ f x} := by
    intro x hx
    dsimp [f, ε]
    exact positivePartSub_sq_ge_gap_sq_of_lt hθl hx
  have hmono : μ.real {x | lam < u x} ≤ μ.real {x | ε ≤ f x} := by
    exact measureReal_mono hsubset
  have hmain : ε * μ.real {x | lam < u x} ≤ ∫ x, f x ∂μ := by
    calc
      ε * μ.real {x | lam < u x} ≤ ε * μ.real {x | ε ≤ f x} := by
        gcongr
      _ ≤ ∫ x, f x ∂μ := hmarkov
  have hdiv : μ.real {x | lam < u x} ≤ (∫ x, f x ∂μ) / ε := by
    refine (le_div_iff₀ hε_pos).2 ?_
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmain
  simpa [div_eq_mul_inv, f, ε, mul_comm, mul_left_comm, mul_assoc] using hdiv

private lemma weighted_caccioppoli_pointwise
    {Λ η ζ E M v : ℝ}
    (hΛ : 0 < Λ)
    (hcoeff : |M| ^ 2 ≤ Λ * E) :
    2 * η * |v| * ζ * |M| ≤
      (1 / 2 : ℝ) * η ^ 2 * E + 2 * Λ * ζ ^ 2 * |v| ^ 2 := by
  let s := Real.sqrt (2 * Λ)
  have hs_pos : 0 < s := by
    dsimp [s]
    apply Real.sqrt_pos.2
    positivity
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hs_sq : s ^ 2 = 2 * Λ := by
    dsimp [s]
    rw [Real.sq_sqrt]
    positivity
  have hyoung :
      2 * (η * |M| / s) * (s * ζ * |v|) ≤
        (η * |M| / s) ^ 2 + (s * ζ * |v|) ^ 2 := by
    nlinarith [sq_nonneg ((η * |M| / s) - (s * ζ * |v|))]
  have hcoeff' : η ^ 2 * |M| ^ 2 / (2 * Λ) ≤ (1 / 2 : ℝ) * η ^ 2 * E := by
    have hmul :
        (η ^ 2 / (2 * Λ)) * (|M| ^ 2) ≤ (η ^ 2 / (2 * Λ)) * (Λ * E) := by
      refine mul_le_mul_of_nonneg_left hcoeff ?_
      positivity
    have hfac : (η ^ 2 / (2 * Λ)) * (Λ * E) = (1 / 2 : ℝ) * η ^ 2 * E := by
      field_simp [hΛ.ne']
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul.trans_eq hfac
  have hmain :
      2 * η * |v| * ζ * |M| ≤ η ^ 2 * |M| ^ 2 / (2 * Λ) + 2 * Λ * ζ ^ 2 * |v| ^ 2 := by
    have hconv :
        2 * (η * |M| / s) * (s * ζ * |v|) =
          2 * η * |v| * ζ * |M| := by
      field_simp [hs_ne]
    have hsq1 :
        (η * |M| / s) ^ 2 = η ^ 2 * |M| ^ 2 / (2 * Λ) := by
      rw [div_pow, hs_sq]
      field_simp [hΛ.ne']
    have hsq2 :
        (s * ζ * |v|) ^ 2 = 2 * Λ * ζ ^ 2 * |v| ^ 2 := by
      rw [mul_pow, mul_pow, hs_sq]
    rwa [hconv, hsq1, hsq2] at hyoung
  have hsum :
      η ^ 2 * |M| ^ 2 / (2 * Λ) + 2 * Λ * ζ ^ 2 * |v| ^ 2 ≤
        (1 / 2 : ℝ) * η ^ 2 * E + 2 * Λ * ζ ^ 2 * |v| ^ 2 := by
    nlinarith [hcoeff']
  exact hmain.trans hsum

/-- Abstract absorption step for weighted Caccioppoli. -/
theorem weighted_caccioppoli_absorb
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E M η ζ v : α → ℝ} {Λ : ℝ}
    (hΛ : 0 < Λ)
    (hcore :
      ∫ x, η x ^ 2 * E x ∂μ ≤ ∫ x, 2 * η x * |v x| * ζ x * |M x| ∂μ)
    (hcoeff : ∀ᵐ x ∂μ, |M x| ^ 2 ≤ Λ * E x)
    (hleft_int : Integrable (fun x => η x ^ 2 * E x) μ)
    (hcross_int : Integrable (fun x => 2 * η x * |v x| * ζ x * |M x|) μ)
    (hbound_int : Integrable (fun x => ζ x ^ 2 * |v x| ^ 2) μ) :
    ∫ x, η x ^ 2 * E x ∂μ ≤ 4 * Λ * ∫ x, ζ x ^ 2 * |v x| ^ 2 ∂μ := by
  have hupper_pt :
      ∀ᵐ x ∂μ,
        2 * η x * |v x| * ζ x * |M x| ≤
          (1 / 2 : ℝ) * η x ^ 2 * E x + 2 * Λ * ζ x ^ 2 * |v x| ^ 2 := by
    filter_upwards [hcoeff] with x hx
    exact weighted_caccioppoli_pointwise hΛ hx
  have hupper_int :
      Integrable (fun x => (1 / 2 : ℝ) * η x ^ 2 * E x + 2 * Λ * ζ x ^ 2 * |v x| ^ 2) μ := by
    refine ((hleft_int.const_mul (1 / 2 : ℝ)).add
      (hbound_int.const_mul (2 * Λ))).congr ?_
    filter_upwards with x
    change (1 / 2 : ℝ) * (η x ^ 2 * E x) + 2 * Λ * (ζ x ^ 2 * |v x| ^ 2) =
      (1 / 2 : ℝ) * η x ^ 2 * E x + 2 * Λ * ζ x ^ 2 * |v x| ^ 2
    ring
  have hcross_bound :
      ∫ x, 2 * η x * |v x| * ζ x * |M x| ∂μ ≤
        ∫ x, (1 / 2 : ℝ) * η x ^ 2 * E x + 2 * Λ * ζ x ^ 2 * |v x| ^ 2 ∂μ := by
    refine integral_mono_ae hcross_int hupper_int ?_
    exact hupper_pt
  have hsplit :
      ∫ x, (1 / 2 : ℝ) * η x ^ 2 * E x + 2 * Λ * ζ x ^ 2 * |v x| ^ 2 ∂μ =
        (1 / 2 : ℝ) * ∫ x, η x ^ 2 * E x ∂μ + 2 * Λ * ∫ x, ζ x ^ 2 * |v x| ^ 2 ∂μ := by
    have hrewrite :
        (fun x => (1 / 2 : ℝ) * η x ^ 2 * E x + 2 * Λ * ζ x ^ 2 * |v x| ^ 2) =
          (fun x => ((1 / 2 : ℝ) * (η x ^ 2 * E x)) + ((2 * Λ) * (ζ x ^ 2 * |v x| ^ 2))) := by
      funext x
      ring
    rw [hrewrite, integral_add (hleft_int.const_mul (1 / 2 : ℝ)) (hbound_int.const_mul (2 * Λ))]
    rw [integral_const_mul, integral_const_mul]
  have hmain :
      ∫ x, η x ^ 2 * E x ∂μ ≤
        (1 / 2 : ℝ) * ∫ x, η x ^ 2 * E x ∂μ + 2 * Λ * ∫ x, ζ x ^ 2 * |v x| ^ 2 ∂μ := by
    calc
      ∫ x, η x ^ 2 * E x ∂μ ≤ ∫ x, 2 * η x * |v x| * ζ x * |M x| ∂μ := hcore
      _ ≤ ∫ x, (1 / 2 : ℝ) * η x ^ 2 * E x + 2 * Λ * ζ x ^ 2 * |v x| ^ 2 ∂μ := hcross_bound
      _ = (1 / 2 : ℝ) * ∫ x, η x ^ 2 * E x ∂μ + 2 * Λ * ∫ x, ζ x ^ 2 * |v x| ^ 2 ∂μ := hsplit
  linarith

/-- Localization step for weighted Caccioppoli on nested sets. -/
theorem caccioppoli_localize_on_subset
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (hst : s ⊆ t)
    {G v η ζ : α → ℝ} {C_coeff C_grad : ℝ}
    (hs_meas : MeasurableSet s) (ht_meas : MeasurableSet t)
    (hη_eq_one : ∀ x ∈ s, η x = 1)
    (hC_coeff : 0 ≤ C_coeff) (hC_grad : 0 ≤ C_grad)
    (hζ_nonneg : ∀ x ∈ t, 0 ≤ ζ x)
    (hζ_bound : ∀ x ∈ t, ζ x ≤ C_grad)
    (h_weighted :
      ∫ x in t, η x ^ 2 * ‖G x‖ ^ 2 ∂μ ≤
        C_coeff * ∫ x in t, ζ x ^ 2 * |v x| ^ 2 ∂μ)
    (hweighted_int : IntegrableOn (fun x => η x ^ 2 * ‖G x‖ ^ 2) t μ)
    (hzv_int : IntegrableOn (fun x => ζ x ^ 2 * |v x| ^ 2) t μ)
    (hv_sq_int : IntegrableOn (fun x => |v x| ^ 2) t μ) :
    ∫ x in s, ‖G x‖ ^ 2 ∂μ ≤
      C_coeff * C_grad ^ 2 * ∫ x in t, |v x| ^ 2 ∂μ := by
  have hleft_eq :
      ∫ x in s, ‖G x‖ ^ 2 ∂μ = ∫ x in s, η x ^ 2 * ‖G x‖ ^ 2 ∂μ := by
    refine integral_congr_ae ?_
    refine (ae_restrict_iff' (μ := μ) ?_).2 ?_
    · exact hs_meas
    · filter_upwards with x hx
      simp [hη_eq_one x hx]
  have hweighted_nonneg : ∀ x, 0 ≤ η x ^ 2 * ‖G x‖ ^ 2 := by
    intro x
    positivity
  have hleft_mono :
      ∫ x in s, η x ^ 2 * ‖G x‖ ^ 2 ∂μ ≤ ∫ x in t, η x ^ 2 * ‖G x‖ ^ 2 ∂μ := by
    exact setIntegral_mono_set hweighted_int
      (ae_of_all _ hweighted_nonneg) (ae_of_all _ hst)
  have hgrad_pt :
      ∀ x ∈ t, ζ x ^ 2 * |v x| ^ 2 ≤ C_grad ^ 2 * |v x| ^ 2 := by
    intro x hx
    have hsq : ζ x ^ 2 ≤ C_grad ^ 2 := by
      nlinarith [hζ_nonneg x hx, hζ_bound x hx, hC_grad]
    apply mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact hsq
  have hgrad_int :
      IntegrableOn (fun x => C_grad ^ 2 * |v x| ^ 2) t μ := by
    let h : IntegrableOn (fun x => C_grad ^ 2 * |v x| ^ 2) t μ :=
      hv_sq_int.const_mul (C_grad ^ 2)
    exact h
  have hgrad_bound :
      ∫ x in t, ζ x ^ 2 * |v x| ^ 2 ∂μ ≤ ∫ x in t, C_grad ^ 2 * |v x| ^ 2 ∂μ := by
    refine integral_mono_ae hzv_int hgrad_int ?_
    refine (ae_restrict_iff' (μ := μ) ?_).2 ?_
    · exact ht_meas
    · filter_upwards with x hx
      exact hgrad_pt x hx
  have hconst_mul :
      ∫ x in t, C_grad ^ 2 * |v x| ^ 2 ∂μ =
        C_grad ^ 2 * ∫ x in t, |v x| ^ 2 ∂μ := by
    rw [integral_const_mul]
  calc
    ∫ x in s, ‖G x‖ ^ 2 ∂μ = ∫ x in s, η x ^ 2 * ‖G x‖ ^ 2 ∂μ := hleft_eq
    _ ≤ ∫ x in t, η x ^ 2 * ‖G x‖ ^ 2 ∂μ := hleft_mono
    _ ≤ C_coeff * ∫ x in t, ζ x ^ 2 * |v x| ^ 2 ∂μ := h_weighted
    _ ≤ C_coeff * ∫ x in t, C_grad ^ 2 * |v x| ^ 2 ∂μ := by
      gcongr
    _ = C_coeff * C_grad ^ 2 * ∫ x in t, |v x| ^ 2 ∂μ := by
      rw [hconst_mul]
      ring

/-- Abstract real-variable combination step for De Giorgi pre-iteration. -/
theorem deGiorgi_preiter_abstract
    {d : ℕ} (hd : 0 < (d : ℝ))
    {Ilam Iθ G m Csob Cenergy θ lam : ℝ}
    (hCsob : 0 ≤ Csob) (hCenergy : 0 ≤ Cenergy)
    (hIθ : 0 ≤ Iθ) (hm : 0 ≤ m)
    (hsob : Ilam ≤ Csob * G * m ^ (2 / (d : ℝ)))
    (hmeasure : m ≤ ((lam - θ) ^ 2)⁻¹ * Iθ)
    (henergy : G ≤ Cenergy * Iθ) :
    Ilam ≤
      Csob * Cenergy * ((((lam - θ) ^ 2)⁻¹ * Iθ) ^ (2 / (d : ℝ))) * Iθ := by
  have hexp_nonneg : 0 ≤ 2 / (d : ℝ) := by positivity
  have hm_pow :
      m ^ (2 / (d : ℝ)) ≤ ((((lam - θ) ^ 2)⁻¹ * Iθ) ^ (2 / (d : ℝ))) := by
    exact Real.rpow_le_rpow hm hmeasure hexp_nonneg
  have hGI :
      G * m ^ (2 / (d : ℝ)) ≤
        (Cenergy * Iθ) * ((((lam - θ) ^ 2)⁻¹ * Iθ) ^ (2 / (d : ℝ))) := by
    exact mul_le_mul henergy hm_pow (by positivity) (by positivity)
  calc
    Ilam ≤ Csob * (G * m ^ (2 / (d : ℝ))) := by
      simpa [mul_assoc] using hsob
    _ ≤ Csob * ((Cenergy * Iθ) * ((((lam - θ) ^ 2)⁻¹ * Iθ) ^ (2 / (d : ℝ)))) := by
      exact mul_le_mul_of_nonneg_left hGI hCsob
    _ = Csob * Cenergy * ((((lam - θ) ^ 2)⁻¹ * Iθ) ^ (2 / (d : ℝ))) * Iθ := by
      ring

/-- Packaged pre-iteration step after Sobolev, energy, and Chebyshev inputs. -/
theorem deGiorgi_preiter_of_energy
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {d : ℕ} (hd : 0 < (d : ℝ))
    {u : α → ℝ} {θ lam : ℝ}
    {Ilam Iθ G Csob Cenergy : ℝ}
    (hθl : θ < lam)
    (hCsob : 0 ≤ Csob) (hCenergy : 0 ≤ Cenergy)
    (hIθ : 0 ≤ Iθ)
    (hint : Integrable (fun x => |positivePartSub u θ x| ^ 2) μ)
    (hsob :
      Ilam ≤ Csob * G * (μ.real {x | lam < u x}) ^ (2 / (d : ℝ)))
    (henergy :
      G ≤ Cenergy * Iθ)
    (hIθ_bound :
      ∫ x, |positivePartSub u θ x| ^ 2 ∂μ ≤ Iθ) :
    Ilam ≤
      Csob * Cenergy * ((((lam - θ) ^ 2)⁻¹ * Iθ) ^ (2 / (d : ℝ))) * Iθ := by
  have hm_nonneg : 0 ≤ μ.real {x | lam < u x} := measureReal_nonneg
  have hmeasure0 :
      μ.real {x | lam < u x} ≤
        ((lam - θ) ^ 2)⁻¹ * ∫ x, |positivePartSub u θ x| ^ 2 ∂μ :=
    superlevel_measureReal_le_integral_posPart hθl hint
  have hmeasure :
      μ.real {x | lam < u x} ≤ ((lam - θ) ^ 2)⁻¹ * Iθ := by
    calc
      μ.real {x | lam < u x}
          ≤ ((lam - θ) ^ 2)⁻¹ * ∫ x, |positivePartSub u θ x| ^ 2 ∂μ := hmeasure0
      _ ≤ ((lam - θ) ^ 2)⁻¹ * Iθ := by
        gcongr
  exact deGiorgi_preiter_abstract hd hCsob hCenergy hIθ hm_nonneg hsob hmeasure henergy

end DeGiorgi
end
end
-- ====== end DifferentialGeometry/External/DeGiorgi/DeGiorgiIteration/Energy.lean ======

-- ====== begin DifferentialGeometry/External/DeGiorgi/DeGiorgiIteration/PreIteration.lean ======
section


/-!
# De Giorgi Iteration: Pre-Iteration

This module contains the PDE-facing pre-iteration stage that sits between the
energy estimates and the recurrence / Linfty assembly.
-/

noncomputable section

open MeasureTheory Metric Filter
open scoped ENNReal

namespace DeGiorgi

section PreiterationPDE

variable {d : ℕ} [NeZero d]

local notation "E" => AmbientSpace d

omit [NeZero d] in
private lemma exists_fderiv_bound_of_contDiff_hasCompactSupport
    {η : E → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_comp : HasCompactSupport η) :
    ∃ Cη : ℝ, 0 ≤ Cη ∧ ∀ x, ‖fderiv ℝ η x‖ ≤ Cη := by
  obtain ⟨Cη, hCη⟩ :=
    (hη_comp.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
      (hη.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0))
  refine ⟨max Cη 0, le_max_right _ _, ?_⟩
  intro x
  exact le_trans (hCη x) (le_max_left _ _)

/-- PDE-facing De Giorgi pre-iteration wrapper on concentric balls.

This theorem packages the bookkeeping step that combines:

- a localized De Giorgi energy estimate at level `θ`,
- a Sobolev/Hölder interpolation input for level `λ`,
- and the Chebyshev bound already proved in this chapter.

The local Sobolev/Hölder interpolation theorem is kept as an explicit
hypothesis `hsob`; it can be discharged by a dedicated local Sobolev theorem
without changing the statement itself. -/
theorem deGiorgi_preiter_of_ballSobolev_on_concentricBalls_of_ballPosPart
    {u η : E → ℝ} {x₀ : E} {r s θ lam Csob Cη : ℝ}
    (hd : 0 < (d : ℝ))
    (A : EllipticCoeff d (Metric.ball x₀ s))
    (hr : 0 < r) (hrs : r < s)
    (hθl : θ < lam)
    (hCsob : 0 ≤ Csob)
    (hsub : IsSubsolution A u)
    (hu : MemW1pWitness 2 u (Metric.ball x₀ s))
    (hwθ : MemW1pWitness 2 (positivePartSub u θ) (Metric.ball x₀ s))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_eq_one : ∀ x ∈ Metric.ball x₀ r, η x = 1)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hCη : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s)
    (hsob :
      ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
        Csob * (∫ x in Metric.ball x₀ r, ‖hwθ.weakGrad x‖ ^ 2 ∂volume) *
          ((volume.restrict (Metric.ball x₀ s)).real {x | lam < u x}) ^ (2 / (d : ℝ))) :
    ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
      Csob * (4 * ellipticityRatio A * Cη ^ 2) *
        ((((lam - θ) ^ 2)⁻¹ *
            ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume) ^ (2 / (d : ℝ))) *
          ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball x₀ s)) := by
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  have hθ_int :
      Integrable (fun x => |positivePartSub u θ x| ^ 2)
        (volume.restrict (Metric.ball x₀ s)) := by
    simpa [pow_two] using hwθ.memLp.integrable_sq
  have hIθ_nonneg :
      0 ≤ ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume := by
    refine integral_nonneg ?_
    intro x
    positivity
  have henergy :
      ∫ x in Metric.ball x₀ r, ‖hwθ.weakGrad x‖ ^ 2 ∂volume ≤
        (4 * ellipticityRatio A * Cη ^ 2) *
          ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume := by
    simpa using
      deGiorgi_energy_estimate_on_concentricBalls_of_ballPosPart
        A hr hrs hsub hu hwθ hη hη_nonneg hη_eq_one hη_bound hCη
        hη_grad_bound hη_sub_ball
  exact
    deGiorgi_preiter_of_energy
      (μ := volume.restrict (Metric.ball x₀ s))
      hd hθl hCsob
      (by
        have hRatio_nonneg : 0 ≤ ellipticityRatio A := A.ellipticityRatio_nonneg
        have hCη_sq_nonneg : 0 ≤ Cη ^ 2 := sq_nonneg Cη
        nlinarith)
      hIθ_nonneg hθ_int
      hsob henergy
      (by rfl)

/-- De Giorgi pre-iteration on concentric balls using the concrete
positive-part witness constructor on the outer ball. -/
theorem deGiorgi_preiter_of_ballSobolev_on_concentricBalls_of_posPartApprox
    {u η : E → ℝ} {x₀ : E} {r s θ lam Csob Cη : ℝ}
    (hd : 0 < (d : ℝ))
    (A : EllipticCoeff d (Metric.ball x₀ s))
    (hs : 0 < s) (hr : 0 < r) (hrs : r < s)
    (hθl : θ < lam)
    (hCsob : 0 ≤ Csob)
    (hsub : IsSubsolution A u)
    (hu : MemW1pWitness 2 u (Metric.ball x₀ s))
    (happroxBallTheta :
      ∃ ψ : ℕ → E → ℝ,
        (∀ n, ContDiff ℝ 1 (ψ n)) ∧
        (∀ n, HasCompactSupport (ψ n)) ∧
        Tendsto
          (fun n =>
            eLpNorm (fun x => ψ n x - (u x - θ)) 2
              (volume.restrict (Metric.ball x₀ s)))
          atTop (nhds 0) ∧
        (∀ i : Fin d,
          Tendsto
            (fun n =>
              eLpNorm
                (fun x =>
                  (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hu.weakGrad x i)
                2 (volume.restrict (Metric.ball x₀ s)))
            atTop (nhds 0)))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_eq_one : ∀ x ∈ Metric.ball x₀ r, η x = 1)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hCη : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s)
    (hsob :
      ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
        Csob *
          (∫ x in Metric.ball x₀ r,
            ‖(positivePartSubMemW1pWitnessOnBall hs hu θ happroxBallTheta).weakGrad x‖ ^ 2
              ∂volume) *
          ((volume.restrict (Metric.ball x₀ s)).real {x | lam < u x}) ^ (2 / (d : ℝ))) :
    ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
      Csob * (4 * ellipticityRatio A * Cη ^ 2) *
        ((((lam - θ) ^ 2)⁻¹ *
            ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume) ^ (2 / (d : ℝ))) *
          ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball x₀ s)) := by
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  let hwTheta : MemW1pWitness 2 (positivePartSub u θ) (Metric.ball x₀ s) :=
    positivePartSubMemW1pWitnessOnBall hs hu θ happroxBallTheta
  have hθ_int :
      Integrable (fun x => |positivePartSub u θ x| ^ 2)
        (volume.restrict (Metric.ball x₀ s)) := by
    simpa [pow_two] using hwTheta.memLp.integrable_sq
  have hIθ_nonneg :
      0 ≤ ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume := by
    refine integral_nonneg ?_
    intro x
    positivity
  have henergy :
      ∫ x in Metric.ball x₀ r, ‖hwTheta.weakGrad x‖ ^ 2 ∂volume ≤
        (4 * ellipticityRatio A * Cη ^ 2) *
          ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume := by
    exact
      deGiorgi_energy_estimate_on_concentricBalls_of_posPartApprox
        A hs hr hrs hsub hu happroxBallTheta hη hη_nonneg hη_eq_one
        hη_bound hCη hη_grad_bound hη_sub_ball
  have hsob' :
      ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
        Csob * (∫ x in Metric.ball x₀ r, ‖hwTheta.weakGrad x‖ ^ 2 ∂volume) *
          ((volume.restrict (Metric.ball x₀ s)).real {x | lam < u x}) ^ (2 / (d : ℝ)) := by
    exact hsob
  exact
    deGiorgi_preiter_of_energy
      (μ := volume.restrict (Metric.ball x₀ s))
      hd hθl hCsob
      (by
        have hRatio_nonneg : 0 ≤ ellipticityRatio A := A.ellipticityRatio_nonneg
        have hCη_sq_nonneg : 0 ≤ Cη ^ 2 := sq_nonneg Cη
        nlinarith)
      hIθ_nonneg hθ_int
      hsob' henergy
      (by rfl)

private theorem deGiorgi_cutoffSobolev_prepare
    {u η : E → ℝ} {x₀ : E} {s θ : ℝ}
    (hd : 2 < (d : ℝ))
    (_hs : 0 < s)
    (_hu : MemW1pWitness 2 u (Metric.ball x₀ s))
    (_hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (_hη_bound : ∀ x, |η x| ≤ 1)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s)
    (hvW01 :
      MemW01p 2 (deGiorgiCutoffTestGeneral η u θ) (Metric.ball x₀ s)) :
    ∃ hwηθ_real :
      MemW1pWitness (ENNReal.ofReal (2 : ℝ))
        (deGiorgiCutoffTestGeneral η u θ) (Metric.ball x₀ s),
      eLpNorm (deGiorgiCutoffTestGeneral η u θ)
          (ENNReal.ofReal ((d : ℝ) * 2 / ((d : ℝ) - 2)))
          (volume.restrict (Metric.ball x₀ s)) ≤
        ENNReal.ofReal (CGns d 2) *
          eLpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2
            (volume.restrict (Metric.ball x₀ s)) := by
  classical
  let Ω : Set E := Metric.ball x₀ s
  let μ : Measure E := volume.restrict Ω
  let v : E → ℝ := deGiorgiCutoffTestGeneral η u θ
  have hΩ_open : IsOpen Ω := isOpen_ball
  have hΩ_meas : MeasurableSet Ω := measurableSet_ball
  have : IsFiniteMeasure μ := by
    dsimp [μ, Ω]
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  have hη_comp : HasCompactSupport η :=
    hasCompactSupport_of_tsupport_subset_ball hη_sub_ball
  let hwηθ : MemW1pWitness 2 v Ω := Classical.choose hvW01.2
  have hv_tsupport : tsupport v ⊆ Ω :=
    deGiorgiCutoffTestGeneral_tsupport_subset hη_sub_ball
  have hv_comp : HasCompactSupport v :=
    deGiorgiCutoffTestGeneral_hasCompactSupport hη_comp
  have hv_indicator_eq : Ω.indicator v = v := by
    ext x
    by_cases hx : x ∈ Ω
    · simp [hx]
    · have hvx0 : v x = 0 := by
        apply eq_zero_of_not_mem_tsupport
        intro hxt
        exact hx (hv_tsupport hxt)
      simp [hx, hvx0]
  have hvW01_real : MemW01p (ENNReal.ofReal (2 : ℝ)) v Ω := by
    simpa using hvW01
  have hwηθ_real : MemW1pWitness (ENNReal.ofReal (2 : ℝ)) v Ω := by
    simpa using hwηθ
  let hwηθ_univ_raw :
      MemW1pWitness (ENNReal.ofReal (2 : ℝ)) (Ω.indicator v) Set.univ :=
    zeroExtendMemW1pWitnessP (d := d) hΩ_open (p := 2) (by norm_num) hvW01_real hwηθ_real
  let hwηθ_univ : MemW1pWitness (ENNReal.ofReal (2 : ℝ)) v Set.univ :=
    { memLp := by
        simpa [hv_indicator_eq] using hwηθ_univ_raw.memLp
      weakGrad := hwηθ_univ_raw.weakGrad
      weakGrad_component_memLp := hwηθ_univ_raw.weakGrad_component_memLp
      isWeakGrad := by
        simpa [hv_indicator_eq] using hwηθ_univ_raw.isWeakGrad }
  have hvW01_univ : MemW01p (ENNReal.ofReal (2 : ℝ)) v Set.univ := by
    simpa [hv_indicator_eq] using
      zeroExtend_memW01p_p (d := d) hΩ_open (p := 2) (by norm_num) hvW01_real
  let q : ℝ≥0∞ := ENNReal.ofReal ((d : ℝ) * 2 / ((d : ℝ) - 2))
  obtain ⟨hwSob, hSob⟩ :=
    sobolev_of_memW01p_univ (d := d) (p := 2) (u := v) (by norm_num) hd hvW01_univ
  have hae_grad :
      hwSob.weakGrad =ᵐ[volume] hwηθ_univ.weakGrad := by
    simpa [Measure.restrict_univ] using
      MemW1pWitness.ae_eq_p (d := d) isOpen_univ (p := 2) (by norm_num) hwSob hwηθ_univ
  have hSob' :
      eLpNorm v q volume ≤
        ENNReal.ofReal (CGns d 2) *
          eLpNorm (fun x => ‖hwηθ_univ.weakGrad x‖) 2 volume := by
    calc
      eLpNorm v q volume
          ≤ ENNReal.ofReal (CGns d 2) *
              eLpNorm (fun x => ‖hwSob.weakGrad x‖) 2 volume := by
                simpa [q] using hSob
      _ = ENNReal.ofReal (CGns d 2) *
            eLpNorm (fun x => ‖hwηθ_univ.weakGrad x‖) 2 volume := by
          congr 1
          exact eLpNorm_congr_ae (hae_grad.fun_comp (‖·‖))
  have hgrad_ext_vec :
      hwηθ_univ.weakGrad = Ω.indicator hwηθ_real.weakGrad := by
    ext x i
    by_cases hx : x ∈ Ω
    · simp [hwηθ_univ, hwηθ_univ_raw, zeroExtendMemW1pWitnessP, hx]
    · simp [hwηθ_univ, hwηθ_univ_raw, zeroExtendMemW1pWitnessP, hx]
  have hgrad_ext :
      (fun x => ‖hwηθ_univ.weakGrad x‖) = Ω.indicator (fun x => ‖hwηθ_real.weakGrad x‖) := by
    ext x
    by_cases hx : x ∈ Ω
    · simp [hgrad_ext_vec, hx]
    · simp [hgrad_ext_vec, hx]
  have hgrad_restrict :
      eLpNorm (fun x => ‖hwηθ_univ.weakGrad x‖) 2 volume =
        eLpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ := by
    rw [hgrad_ext, MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict hΩ_meas.nullMeasurableSet]
  have hv_support : Function.support v ⊆ Ω := by
    intro x hx
    exact hv_tsupport (subset_tsupport _ hx)
  have hv_restrict :
      eLpNorm v q μ = eLpNorm v q volume := by
    simpa [μ] using
      (MeasureTheory.eLpNorm_restrict_eq_of_support_subset (μ := volume) (p := q)
        (by simpa only [Measure.restrict_univ] using hwηθ_univ.memLp.aestronglyMeasurable)
        hv_support)
  have hSob'' :
      eLpNorm v q μ ≤
        ENNReal.ofReal (CGns d 2) * eLpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ := by
    calc
      eLpNorm v q μ = eLpNorm v q volume := hv_restrict
      _ ≤ ENNReal.ofReal (CGns d 2) *
            eLpNorm (fun x => ‖hwηθ_univ.weakGrad x‖) 2 volume := hSob'
      _ = ENNReal.ofReal (CGns d 2) * eLpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ := by
            rw [hgrad_restrict]
  exact ⟨hwηθ_real, hSob''⟩

private theorem deGiorgi_cutoffSobolev_superlevelStep
    {u η : E → ℝ} {x₀ : E} {r s θ lam : ℝ}
    (hd : 2 < (d : ℝ))
    (_hr : 0 < r) (hrs : r < s)
    (hu : MemW1pWitness 2 u (Metric.ball x₀ s))
    (hwθ : MemW1pWitness 2 (positivePartSub u θ) (Metric.ball x₀ s))
    (hθl : θ < lam)
    (hη_eq_one : ∀ x ∈ Metric.ball x₀ r, η x = 1)
    (hwηθ_real :
      MemW1pWitness (ENNReal.ofReal (2 : ℝ))
        (deGiorgiCutoffTestGeneral η u θ) (Metric.ball x₀ s))
    (hSob'' :
      eLpNorm (deGiorgiCutoffTestGeneral η u θ)
          (ENNReal.ofReal ((d : ℝ) * 2 / ((d : ℝ) - 2)))
          (volume.restrict (Metric.ball x₀ s)) ≤
        ENNReal.ofReal (CGns d 2) *
          eLpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2
            (volume.restrict (Metric.ball x₀ s))) :
    ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
      (CGns d 2) ^ 2 *
        (∫ x in Metric.ball x₀ s, ‖hwηθ_real.weakGrad x‖ ^ 2 ∂volume) *
        ((volume.restrict (Metric.ball x₀ s)).real {x | lam < u x}) ^ (2 / (d : ℝ)) := by
  classical
  let Ω : Set E := Metric.ball x₀ s
  let B : Set E := Metric.ball x₀ r
  let μ : Measure E := volume.restrict Ω
  let S : Set E := {x | lam < u x}
  let T : Set E := toMeasurable μ S
  let v : E → ℝ := deGiorgiCutoffTestGeneral η u θ
  let q : ℝ≥0∞ := ENNReal.ofReal ((d : ℝ) * 2 / ((d : ℝ) - 2))
  have hB_meas : MeasurableSet B := measurableSet_ball
  have hBsubΩ : B ⊆ Ω := Metric.ball_subset_ball (le_of_lt hrs)
  have : IsFiniteMeasure μ := by
    dsimp [μ, Ω]
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  have hT_meas : MeasurableSet T := measurableSet_toMeasurable μ S
  have hSsubT : S ⊆ T := subset_toMeasurable μ S
  let g : E → ℝ := fun x => |v x| ^ 2
  have hwηθ_memLp2 : MemLp v 2 μ := by
    simpa using hwηθ_real.memLp
  have hgrad_memLp2 : MemLp (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ := by
    simpa using hwηθ_real.weakGrad_norm_memLp
  have hθ_int_B :
      IntegrableOn (fun x => |positivePartSub u θ x| ^ 2) B volume := by
    change Integrable (fun x => |positivePartSub u θ x| ^ 2) (volume.restrict B)
    simpa [B, pow_two] using (hwθ.restrict isOpen_ball hBsubΩ).memLp.integrable_sq
  have hlam_sq_aesm :
      AEStronglyMeasurable (fun x => |positivePartSub u lam x| ^ 2) (volume.restrict B) := by
    have huB_meas :
        AEMeasurable u (volume.restrict B) := by
      exact (hu.restrict isOpen_ball hBsubΩ).memLp.aestronglyMeasurable.aemeasurable
    have hlam_meas :
        AEMeasurable (fun x => positivePartSub u lam x) (volume.restrict B) := by
      simpa [positivePartSub] using
        (huB_meas.sub_const lam).max measurable_const.aemeasurable
    simpa [Real.norm_eq_abs] using (hlam_meas.norm.pow_const (2 : ℕ)).aestronglyMeasurable
  have hleft_int :
      IntegrableOn (fun x => |positivePartSub u lam x| ^ 2) B volume := by
    refine Integrable.mono' hθ_int_B hlam_sq_aesm ?_
    filter_upwards with x
    have hmono : positivePartSub u lam x ≤ positivePartSub u θ x := by
      dsimp [positivePartSub]
      exact max_le_max (by linarith) le_rfl
    have hlam_nonneg : 0 ≤ positivePartSub u lam x := positivePartSub_nonneg
    have hθ_nonneg : 0 ≤ positivePartSub u θ x := positivePartSub_nonneg
    have hsq :
        |positivePartSub u lam x| ^ 2 ≤ |positivePartSub u θ x| ^ 2 := by
      rw [abs_of_nonneg hlam_nonneg, abs_of_nonneg hθ_nonneg]
      exact (sq_le_sq₀ hlam_nonneg hθ_nonneg).2 hmono
    have hlam_sq_nonneg : 0 ≤ |positivePartSub u lam x| ^ 2 := by positivity
    simpa [Real.norm_eq_abs, abs_of_nonneg hlam_sq_nonneg] using hsq
  have hg_int :
      IntegrableOn g Ω volume := by
    change Integrable g μ
    simpa [g, pow_two] using hwηθ_memLp2.integrable_sq
  have hgT_int :
      IntegrableOn (T.indicator g) Ω volume := hg_int.indicator hT_meas
  have hpoint :
      ∀ x ∈ B, |positivePartSub u lam x| ^ 2 ≤ T.indicator g x := by
    intro x hxB
    by_cases hxl : lam < u x
    · have hxT : x ∈ T := hSsubT hxl
      have hηx : η x = 1 := hη_eq_one x hxB
      have hvx : v x = positivePartSub u θ x := by
        simp [v, deGiorgiCutoffTestGeneral, hηx]
      have hmono : positivePartSub u lam x ≤ positivePartSub u θ x := by
        dsimp [positivePartSub]
        gcongr
      have hlam_nonneg : 0 ≤ positivePartSub u lam x := positivePartSub_nonneg
      have hθ_nonneg : 0 ≤ positivePartSub u θ x := positivePartSub_nonneg
      have hsq :
          |positivePartSub u lam x| ^ 2 ≤ |v x| ^ 2 := by
        rw [hvx, abs_of_nonneg hlam_nonneg, abs_of_nonneg hθ_nonneg]
        exact (sq_le_sq₀ hlam_nonneg hθ_nonneg).2 hmono
      simpa [g, hxT] using hsq
    · have hzero : positivePartSub u lam x = 0 := by
        have hux : u x - lam ≤ 0 := by linarith
        simp [positivePartSub, max_eq_right hux]
      by_cases hxT : x ∈ T
      · simp only [g, hxT, hzero, Set.indicator_of_mem, abs_zero,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
      · simp only [g, hxT, hzero, Set.indicator_of_notMem,
          not_false_eq_true, abs_zero, ne_eq, OfNat.ofNat_ne_zero, zero_pow, le_refl]
  have hT_nonneg : ∀ x, 0 ≤ T.indicator g x := by
    intro x
    by_cases hxT : x ∈ T
    · simp only [g, hxT, Set.indicator_of_mem]
      positivity
    · simp only [g, hxT, Set.indicator_of_notMem, not_false_eq_true, le_refl]
  have hleft_le_T :
      ∫ x in B, |positivePartSub u lam x| ^ 2 ∂volume ≤
        ∫ x in Ω, T.indicator g x ∂volume := by
    have hmonoB :
        ∫ x in B, |positivePartSub u lam x| ^ 2 ∂volume ≤
          ∫ x in B, T.indicator g x ∂volume := by
      refine integral_mono_ae hleft_int (hgT_int.mono_set hBsubΩ) ?_
      refine (ae_restrict_iff' (μ := volume) hB_meas).2 ?_
      filter_upwards with x hx
      exact hpoint x hx
    calc
      ∫ x in B, |positivePartSub u lam x| ^ 2 ∂volume ≤
          ∫ x in B, T.indicator g x ∂volume := hmonoB
      _ ≤ ∫ x in Ω, T.indicator g x ∂volume :=
        setIntegral_mono_set hgT_int (ae_of_all _ hT_nonneg) (ae_of_all _ hBsubΩ)
  have hμT_real :
      (μ.restrict T).real Set.univ = μ.real S := by
    rw [measureReal_restrict_apply_univ]
    exact (measureReal_eq_measureReal_iff (μ := μ) (ν := μ) (s := T) (t := S)).2
      (measure_toMeasurable (μ := μ) S)
  have hq_gt_two : 2 < (d : ℝ) * 2 / ((d : ℝ) - 2) := by
    have hd' : 0 < (d : ℝ) - 2 := by linarith
    have hd0 : 0 < (d : ℝ) := by linarith
    field_simp [hd0.ne', hd'.ne]
    nlinarith
  have htwo_le_q : (2 : ℝ≥0∞) ≤ q := by
    simpa [q] using
      (ENNReal.ofReal_le_ofReal (le_of_lt hq_gt_two) :
        ENNReal.ofReal (2 : ℝ) ≤ ENNReal.ofReal ((d : ℝ) * 2 / ((d : ℝ) - 2)))
  have hq_nonneg : 0 ≤ (d : ℝ) * 2 / ((d : ℝ) - 2) := by
    linarith
  have hq_toReal : q.toReal = (d : ℝ) * 2 / ((d : ℝ) - 2) := by
    simpa [q] using ENNReal.toReal_ofReal hq_nonneg
  have hexp :
      (1 / (2 : ℝ)) - 1 / q.toReal = 1 / (d : ℝ) := by
    rw [hq_toReal]
    have hd0 : (d : ℝ) ≠ 0 := by linarith
    have hd2 : (d : ℝ) - 2 ≠ 0 := by linarith
    field_simp [hd0, hd2]
    ring
  have hv_memLp_q :
      MemLp v q μ := by
    have hgrad_lt_top :
        eLpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ < ∞ :=
      hgrad_memLp2.eLpNorm_lt_top
    have hrhs_lt_top :
        ENNReal.ofReal (CGns d 2) *
          eLpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ < ∞ := by
      rw [ENNReal.mul_lt_top_iff]
      exact Or.inl ⟨by simp, hgrad_lt_top⟩
    exact lt_of_le_of_lt hSob'' hrhs_lt_top
  have hv_memLp_q_T :
      MemLp v q (μ.restrict T) := hv_memLp_q.mono_measure Measure.restrict_le_self
  have hv_memLp2_T :
      MemLp v 2 (μ.restrict T) := hwηθ_memLp2.mono_measure Measure.restrict_le_self
  have hcompare_real :
      MeasureTheory.lpNorm v 2 (μ.restrict T) ≤
        MeasureTheory.lpNorm v q (μ.restrict T) *
          ((μ.restrict T).real Set.univ) ^ ((1 / (2 : ℝ)) - 1 / q.toReal) := by
    have hcompare :=
      MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (μ := μ.restrict T) (f := v) htwo_le_q
        hwηθ_real.memLp.aestronglyMeasurable.restrict
    have hexp_nonneg : 0 ≤ (1 / (2 : ℝ)) - 1 / q.toReal := by
      rw [hexp]
      positivity
    have hfactor_ne_top :
        (μ.restrict T) Set.univ ^ ((1 / (2 : ℝ)) - 1 / q.toReal) ≠ ∞ := by
      exact (ENNReal.rpow_lt_top_of_nonneg hexp_nonneg (by finiteness)).ne
    have hrhs_ne_top :
        eLpNorm v q (μ.restrict T) *
            (μ.restrict T) Set.univ ^ ((1 / (2 : ℝ)) - 1 / q.toReal) ≠ ∞ := by
      exact ENNReal.mul_ne_top hv_memLp_q_T.eLpNorm_ne_top hfactor_ne_top
    have hcompare_toReal :
        (eLpNorm v 2 (μ.restrict T)).toReal ≤
          (eLpNorm v q (μ.restrict T) *
            (μ.restrict T) Set.univ ^ ((1 / (2 : ℝ)) - 1 / q.toReal)).toReal :=
      (ENNReal.toReal_le_toReal hv_memLp2_T.eLpNorm_ne_top hrhs_ne_top).2 hcompare
    have hrpow_toReal :
        ((μ.restrict T) Set.univ ^ ((1 / (2 : ℝ)) - 1 / q.toReal)).toReal =
          ((μ.restrict T).real Set.univ) ^ ((1 / (2 : ℝ)) - 1 / q.toReal) := by
      rw [← ENNReal.toReal_rpow]
      rfl
    have hcompare_toReal' := hcompare_toReal
    rw [MeasureTheory.toReal_eLpNorm,
      ENNReal.toReal_mul, MeasureTheory.toReal_eLpNorm,
      hrpow_toReal] at hcompare_toReal'
    exact hcompare_toReal'
  have hq_mono_real :
      MeasureTheory.lpNorm v q (μ.restrict T) ≤ MeasureTheory.lpNorm v q μ := by
    rw [← MeasureTheory.toReal_eLpNorm, ← MeasureTheory.toReal_eLpNorm]
    exact ENNReal.toReal_mono hv_memLp_q.eLpNorm_ne_top
      (MeasureTheory.eLpNorm_mono_measure v Measure.restrict_le_self)
  have hgrad_lp :
      MeasureTheory.lpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ =
        (∫ x in Ω, ‖hwηθ_real.weakGrad x‖ ^ 2 ∂volume) ^ (1 / (2 : ℝ)) := by
    simpa [μ] using
      (MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal
        (μ := μ) (f := fun x => ‖hwηθ_real.weakGrad x‖)
        two_ne_zero ENNReal.ofNat_ne_top hwηθ_real.weakGrad_norm_memLp.aestronglyMeasurable)
  have hSob_real :
      MeasureTheory.lpNorm v q μ ≤
        (CGns d 2) * MeasureTheory.lpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ := by
    have hgrad_ne_top :
        eLpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ ≠ ∞ :=
      hgrad_memLp2.eLpNorm_ne_top
    have hrhs_ne_top :
        ENNReal.ofReal (CGns d 2) *
            eLpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ ≠ ∞ :=
      ENNReal.mul_ne_top (by simp) hgrad_ne_top
    have hSob_toReal :
        (eLpNorm v q μ).toReal ≤
          (ENNReal.ofReal (CGns d 2) *
            eLpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ).toReal :=
      (ENNReal.toReal_le_toReal hv_memLp_q.eLpNorm_ne_top hrhs_ne_top).2 hSob''
    have hC_toReal : (ENNReal.ofReal (CGns d 2)).toReal = CGns d 2 :=
      ENNReal.toReal_ofReal (C_gns_nonneg d 2)
    have hSob_toReal' := hSob_toReal
    rw [MeasureTheory.toReal_eLpNorm,
      ENNReal.toReal_mul, MeasureTheory.toReal_eLpNorm,
      hC_toReal] at hSob_toReal'
    exact hSob_toReal'
  have hT_lp_sq :
      ∫ x in T, |v x| ^ 2 ∂μ = (MeasureTheory.lpNorm v 2 (μ.restrict T)) ^ 2 := by
    rw [MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal
      (μ := μ.restrict T) (f := v) two_ne_zero ENNReal.ofNat_ne_top
      hv_memLp2_T.aestronglyMeasurable]
    norm_num
    have hnonneg : 0 ≤ ∫ x in T, v x ^ 2 ∂μ := by
      refine integral_nonneg ?_
      intro x
      exact sq_nonneg (v x)
    have hsqrt :
        (∫ x in T, v x ^ 2 ∂μ) ^ (1 / (2 : ℝ)) =
          Real.sqrt (∫ x in T, v x ^ 2 ∂μ) := by
      rw [Real.sqrt_eq_rpow]
    rw [hsqrt, Real.sq_sqrt hnonneg]
  have hgrad_sq :
      (MeasureTheory.lpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ) ^ 2 =
        ∫ x in Ω, ‖hwηθ_real.weakGrad x‖ ^ 2 ∂volume := by
    rw [hgrad_lp]
    have hnonneg :
        0 ≤ ∫ x in Ω, ‖hwηθ_real.weakGrad x‖ ^ 2 ∂volume := by
      refine integral_nonneg ?_
      intro x
      positivity
    have hsqrt :
        (∫ x in Ω, ‖hwηθ_real.weakGrad x‖ ^ 2 ∂volume) ^ (1 / (2 : ℝ)) =
          Real.sqrt (∫ x in Ω, ‖hwηθ_real.weakGrad x‖ ^ 2 ∂volume) := by
      rw [Real.sqrt_eq_rpow]
    rw [hsqrt, Real.sq_sqrt hnonneg]
  have hmain_lp :
      MeasureTheory.lpNorm v 2 (μ.restrict T) ≤
        (CGns d 2) * MeasureTheory.lpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ *
          (μ.real S) ^ (1 / (d : ℝ)) := by
    calc
      MeasureTheory.lpNorm v 2 (μ.restrict T)
          ≤ MeasureTheory.lpNorm v q (μ.restrict T) *
              ((μ.restrict T).real Set.univ) ^ ((1 / (2 : ℝ)) - 1 / q.toReal) :=
        hcompare_real
      _ = MeasureTheory.lpNorm v q (μ.restrict T) * (μ.real S) ^ (1 / (d : ℝ)) := by
        rw [hμT_real, hexp]
      _ ≤ MeasureTheory.lpNorm v q μ * (μ.real S) ^ (1 / (d : ℝ)) := by
        gcongr
      _ ≤ ((CGns d 2) * MeasureTheory.lpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ) *
            (μ.real S) ^ (1 / (d : ℝ)) := by
        gcongr
      _ = (CGns d 2) * MeasureTheory.lpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ *
            (μ.real S) ^ (1 / (d : ℝ)) := by ring
  have hmain_sq :
      ∫ x in T, |v x| ^ 2 ∂μ ≤
        (CGns d 2) ^ 2 *
          (∫ x in Ω, ‖hwηθ_real.weakGrad x‖ ^ 2 ∂volume) *
          (μ.real S) ^ (2 / (d : ℝ)) := by
    have hμ_nonneg : 0 ≤ μ.real S := measureReal_nonneg
    have hnonneg_left : 0 ≤ MeasureTheory.lpNorm v 2 (μ.restrict T) := MeasureTheory.lpNorm_nonneg
    have hnonneg_right :
        0 ≤ (CGns d 2) * MeasureTheory.lpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ *
          (μ.real S) ^ (1 / (d : ℝ)) := by
      have hpow_nonneg : 0 ≤ (μ.real S) ^ (1 / (d : ℝ)) := Real.rpow_nonneg hμ_nonneg _
      exact mul_nonneg (mul_nonneg (C_gns_nonneg d 2) MeasureTheory.lpNorm_nonneg) hpow_nonneg
    have hsq :
        (MeasureTheory.lpNorm v 2 (μ.restrict T)) ^ 2 ≤
          ((CGns d 2) * MeasureTheory.lpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ *
            (μ.real S) ^ (1 / (d : ℝ))) ^ 2 := by
      exact (sq_le_sq₀ hnonneg_left hnonneg_right).2 hmain_lp
    calc
      ∫ x in T, |v x| ^ 2 ∂μ = (MeasureTheory.lpNorm v 2 (μ.restrict T)) ^ 2 := hT_lp_sq
      _ ≤ ((CGns d 2) * MeasureTheory.lpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ *
                (μ.real S) ^ (1 / (d : ℝ))) ^ 2 := hsq
      _ = (CGns d 2) ^ 2 *
            (∫ x in Ω, ‖hwηθ_real.weakGrad x‖ ^ 2 ∂volume) *
            (μ.real S) ^ (2 / (d : ℝ)) := by
          have hpow :
              ((μ.real S) ^ (1 / (d : ℝ))) ^ 2 =
                (μ.real S) ^ (2 / (d : ℝ)) := by
            rw [pow_two, ← Real.rpow_add' hμ_nonneg]
            · ring_nf
            · positivity
          calc
            ((CGns d 2) * MeasureTheory.lpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ *
                (μ.real S) ^ (1 / (d : ℝ))) ^ 2
                = (CGns d 2) ^ 2 *
                    (MeasureTheory.lpNorm (fun x => ‖hwηθ_real.weakGrad x‖) 2 μ) ^ 2 *
                    ((μ.real S) ^ (1 / (d : ℝ))) ^ 2 := by
                    ring
            _ = (CGns d 2) ^ 2 *
                  (∫ x in Ω, ‖hwηθ_real.weakGrad x‖ ^ 2 ∂volume) *
                  ((μ.real S) ^ (1 / (d : ℝ))) ^ 2 := by
                  rw [hgrad_sq]
            _ = (CGns d 2) ^ 2 *
                  (∫ x in Ω, ‖hwηθ_real.weakGrad x‖ ^ 2 ∂volume) *
                  (μ.real S) ^ (2 / (d : ℝ)) := by
                  rw [hpow]
  calc
    ∫ x in B, |positivePartSub u lam x| ^ 2 ∂volume
        ≤ ∫ x in Ω, T.indicator g x ∂volume := hleft_le_T
    _ = ∫ x in T, |v x| ^ 2 ∂μ := by
      rw [show ∫ x in Ω, T.indicator g x ∂volume = ∫ x, T.indicator g x ∂μ by rfl,
        MeasureTheory.integral_indicator hT_meas]
    _ ≤ (CGns d 2) ^ 2 *
          (∫ x in Ω, ‖hwηθ_real.weakGrad x‖ ^ 2 ∂volume) *
          (μ.real S) ^ (2 / (d : ℝ)) := hmain_sq
    _ = (CGns d 2) ^ 2 *
          (∫ x in Metric.ball x₀ s, ‖hwηθ_real.weakGrad x‖ ^ 2 ∂volume) *
          ((volume.restrict (Metric.ball x₀ s)).real {x | lam < u x}) ^ (2 / (d : ℝ)) := by
      simp [Ω, μ, S]

/-- Sobolev/Hölder step for De Giorgi pre-iteration on concentric balls.

The argument passes through a zero-trace cutoff witness for
`η² (u - θ)₊`. The originally intended statement with only the bare
`θ`-truncation gradient on the right-hand side is false, e.g. for constant
superlevel functions. The proof here records the actual Chapter 05 mechanism:

1. build a `W₀^{1,2}` witness for `η² (u - θ)₊`,
2. zero-extend it to the whole space,
3. apply whole-space Sobolev, and
4. combine it with the `L²`-to-`L^{2d/(d-2)}` restriction estimate on
   `{x | λ < u x}`. -/
theorem deGiorgi_cutoffSobolev_on_concentricBalls_of_ballPosPart
    {u η : E → ℝ} {x₀ : E} {r s θ lam : ℝ}
    (hd : 2 < (d : ℝ))
    (hr : 0 < r) (hrs : r < s)
    (hu : MemW1pWitness 2 u (Metric.ball x₀ s))
    (hwθ : MemW1pWitness 2 (positivePartSub u θ) (Metric.ball x₀ s))
    (hθl : θ < lam)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (_hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_eq_one : ∀ x ∈ Metric.ball x₀ r, η x = 1)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s) :
    ∃ hwηθ : MemW1pWitness 2 (deGiorgiCutoffTestGeneral η u θ) (Metric.ball x₀ s),
      ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
        (CGns d 2) ^ 2 *
          (∫ x in Metric.ball x₀ s, ‖hwηθ.weakGrad x‖ ^ 2 ∂volume) *
          ((volume.restrict (Metric.ball x₀ s)).real {x | lam < u x}) ^ (2 / (d : ℝ)) := by
  let _ := _hη_nonneg
  have hs : 0 < s := lt_trans hr hrs
  let v : E → ℝ := deGiorgiCutoffTestGeneral η u θ
  have : IsFiniteMeasure (volume.restrict (Metric.ball x₀ s)) := by
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  have hη_comp : HasCompactSupport η :=
    hasCompactSupport_of_tsupport_subset_ball hη_sub_ball
  obtain ⟨Cη, hCη, hη_grad_bound⟩ :=
    exists_fderiv_bound_of_contDiff_hasCompactSupport hη hη_comp
  have hvW01 :
      MemW01p 2 (deGiorgiCutoffTestGeneral η u θ) (Metric.ball x₀ s) :=
    deGiorgiCutoffTest_memW01p_of_truncWitness
      isOpen_ball hwθ hη (by norm_num) hCη hη_bound hη_grad_bound hη_comp hη_sub_ball
  obtain ⟨hwηθ_real, hSob''⟩ :=
    deGiorgi_cutoffSobolev_prepare (d := d) hd hs hu hη hη_bound hη_sub_ball hvW01
  let hwηθ : MemW1pWitness 2 v (Metric.ball x₀ s) :=
    { memLp := by
        simpa [v] using hwηθ_real.memLp
      weakGrad := hwηθ_real.weakGrad
      weakGrad_component_memLp := by
        simpa using hwηθ_real.weakGrad_component_memLp
      isWeakGrad := by
        simpa [v] using hwηθ_real.isWeakGrad }
  refine ⟨hwηθ, ?_⟩
  simpa [v, hwηθ] using
    deGiorgi_cutoffSobolev_superlevelStep (d := d) hd hr hrs hu hwθ hθl hη_eq_one
      hwηθ_real hSob''

/-- Sobolev/Hölder step for De Giorgi pre-iteration on concentric balls,
using the concrete positive-part approximation input. -/
theorem deGiorgi_cutoffSobolev_on_concentricBalls_of_posPartApprox
    {u η : E → ℝ} {x₀ : E} {r s θ lam : ℝ}
    (hd : 2 < (d : ℝ))
    (hs : 0 < s) (hr : 0 < r) (hrs : r < s)
    (hu : MemW1pWitness 2 u (Metric.ball x₀ s))
    (happroxBallTheta :
      ∃ ψ : ℕ → E → ℝ,
        (∀ n, ContDiff ℝ 1 (ψ n)) ∧
        (∀ n, HasCompactSupport (ψ n)) ∧
        Tendsto
          (fun n =>
            eLpNorm (fun x => ψ n x - (u x - θ)) 2
              (volume.restrict (Metric.ball x₀ s)))
          atTop (nhds 0) ∧
        (∀ i : Fin d,
          Tendsto
            (fun n =>
              eLpNorm
                (fun x =>
                  (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hu.weakGrad x i)
                2 (volume.restrict (Metric.ball x₀ s)))
            atTop (nhds 0)))
    (hθl : θ < lam)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (_hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_eq_one : ∀ x ∈ Metric.ball x₀ r, η x = 1)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s) :
    ∃ hwηθ : MemW1pWitness 2 (deGiorgiCutoffTestGeneral η u θ) (Metric.ball x₀ s),
      ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
        (CGns d 2) ^ 2 *
          (∫ x in Metric.ball x₀ s, ‖hwηθ.weakGrad x‖ ^ 2 ∂volume) *
          ((volume.restrict (Metric.ball x₀ s)).real {x | lam < u x}) ^ (2 / (d : ℝ)) := by
  let _ := _hη_nonneg
  let v : E → ℝ := deGiorgiCutoffTestGeneral η u θ
  have hη_comp : HasCompactSupport η :=
    hasCompactSupport_of_tsupport_subset_ball hη_sub_ball
  obtain ⟨Cη, hCη, hη_grad_bound⟩ :=
    exists_fderiv_bound_of_contDiff_hasCompactSupport hη hη_comp
  have hvW01 :
      MemW01p 2 (deGiorgiCutoffTestGeneral η u θ) (Metric.ball x₀ s) :=
    deGiorgiCutoffTest_memW01p_on_ball_of_ballPosPartApprox
      hs hu hη hη_bound hCη hη_grad_bound hη_sub_ball θ happroxBallTheta
  obtain ⟨hwηθ_real, hSob''⟩ :=
    deGiorgi_cutoffSobolev_prepare (d := d) hd hs hu hη hη_bound hη_sub_ball hvW01
  let hwηθ : MemW1pWitness 2 v (Metric.ball x₀ s) :=
    { memLp := by
        simpa [v] using hwηθ_real.memLp
      weakGrad := hwηθ_real.weakGrad
      weakGrad_component_memLp := by
        simpa using hwηθ_real.weakGrad_component_memLp
      isWeakGrad := by
        simpa [v] using hwηθ_real.isWeakGrad }
  let hwθ : MemW1pWitness 2 (positivePartSub u θ) (Metric.ball x₀ s) :=
    positivePartSubMemW1pWitnessOnBall hs hu θ happroxBallTheta
  refine ⟨hwηθ, ?_⟩
  simpa [v, hwηθ, hwθ] using
    deGiorgi_cutoffSobolev_superlevelStep (d := d) hd hr hrs hu hwθ hθl hη_eq_one
      hwηθ_real hSob''

lemma deGiorgi_cutoff_gradient_bound_of_weighted
    {u η : E → ℝ} {x₀ : E} {s k Cη Cw : ℝ}
    (hCw : 0 ≤ Cw)
    (hw_trunc : MemW1pWitness 2 (positivePartSub u k) (Metric.ball x₀ s))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hCη : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hweighted :
      ∫ x in Metric.ball x₀ s, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume ≤
        4 * Cw *
          ∫ x in Metric.ball x₀ s,
            ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2 ∂volume) :
    let hwφ : MemW1pWitness 2 (deGiorgiCutoffTestGeneral η u k) (Metric.ball x₀ s) :=
      deGiorgiCutoffTestWitnessWeighted
        isOpen_ball hw_trunc hη (by norm_num) hCη hη_bound hη_grad_bound
    ∫ x in Metric.ball x₀ s, ‖hwφ.weakGrad x‖ ^ 2 ∂volume ≤
      (8 * (Cw + 1) * Cη ^ 2) *
        ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume := by
  dsimp
  let hwφ : MemW1pWitness 2 (deGiorgiCutoffTestGeneral η u k) (Metric.ball x₀ s) :=
    deGiorgiCutoffTestWitnessWeighted
      isOpen_ball hw_trunc hη (by norm_num) hCη hη_bound hη_grad_bound
  have hhwφ_int :
      Integrable (fun x => ‖hwφ.weakGrad x‖ ^ 2)
        (volume.restrict (Metric.ball x₀ s)) := by
    simpa [pow_two] using hwφ.weakGrad_norm_memLp.integrable_sq
  have htrunc_sq_int :
      Integrable (fun x => ‖hw_trunc.weakGrad x‖ ^ 2)
        (volume.restrict (Metric.ball x₀ s)) := by
    simpa [pow_two] using hw_trunc.weakGrad_norm_memLp.integrable_sq
  have hpos_sq_int :
      Integrable (fun x => |positivePartSub u k x| ^ 2)
        (volume.restrict (Metric.ball x₀ s)) := by
    simpa [pow_two] using hw_trunc.memLp.integrable_sq
  have hweighted_int :
      Integrable (fun x => η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2)
        (volume.restrict (Metric.ball x₀ s)) := by
    refine Integrable.mono' htrunc_sq_int ?_ ?_
    · exact
        (((hη.continuous.pow 2).aemeasurable).mul
          htrunc_sq_int.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    · filter_upwards with x
      have hηx_nonneg : 0 ≤ η x := hη_nonneg x
      have hηx_le_one : η x ≤ 1 := by
        simpa [abs_of_nonneg hηx_nonneg] using hη_bound x
      have hηx_sq_le_one : η x ^ 2 ≤ 1 := by nlinarith
      have hgw_nonneg : 0 ≤ ‖hw_trunc.weakGrad x‖ ^ 2 := by positivity
      have hprod_nonneg : 0 ≤ η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 := by positivity
      have hle : η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ≤ ‖hw_trunc.weakGrad x‖ ^ 2 := by
        nlinarith
      simpa [Real.norm_eq_abs, abs_of_nonneg hprod_nonneg, abs_of_nonneg hgw_nonneg] using hle
  have hgrad_term_int :
      Integrable (fun x => ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2)
        (volume.restrict (Metric.ball x₀ s)) := by
    refine Integrable.mono' (hpos_sq_int.const_mul (Cη ^ 2)) ?_ ?_
    · exact
        ((((hη.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).norm.pow
          2).aemeasurable).mul
          hpos_sq_int.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    · filter_upwards with x
      have hfd_sq_le : ‖fderiv ℝ η x‖ ^ 2 ≤ Cη ^ 2 := by
        exact sq_le_sq.mpr (by
          simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hCη] using hη_grad_bound x)
      have hpos_nonneg : 0 ≤ |positivePartSub u k x| ^ 2 := by positivity
      have hterm_nonneg :
          0 ≤ ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2 := by positivity
      have hle :
          ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2 ≤
            Cη ^ 2 * |positivePartSub u k x| ^ 2 :=
        mul_le_mul_of_nonneg_right hfd_sq_le hpos_nonneg
      simpa [Real.norm_eq_abs, abs_of_nonneg hterm_nonneg] using hle
  have hgrad_term_bound :
      ∫ x in Metric.ball x₀ s, ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2 ∂volume ≤
        Cη ^ 2 * ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume := by
    calc
      ∫ x in Metric.ball x₀ s, ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2 ∂volume
          ≤ ∫ x in Metric.ball x₀ s, Cη ^ 2 * |positivePartSub u k x| ^ 2 ∂volume := by
            refine integral_mono_ae hgrad_term_int (hpos_sq_int.const_mul (Cη ^ 2)) ?_
            refine (ae_restrict_iff' (μ := volume) isOpen_ball.measurableSet).2 ?_
            filter_upwards with x hx
            have hfd_sq_le : ‖fderiv ℝ η x‖ ^ 2 ≤ Cη ^ 2 := by
              exact sq_le_sq.mpr (by
                simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hCη] using hη_grad_bound x)
            have hpos_nonneg : 0 ≤ |positivePartSub u k x| ^ 2 := by positivity
            exact mul_le_mul_of_nonneg_right hfd_sq_le hpos_nonneg
      _ = Cη ^ 2 * ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume := by
            rw [integral_const_mul]
  have hpointwise :
      ∀ x,
        ‖hwφ.weakGrad x‖ ^ 2 ≤
          2 * (η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2) +
            8 * Cη ^ 2 * |positivePartSub u k x| ^ 2 := by
    intro x
    let a : E := η x ^ 2 • hw_trunc.weakGrad x
    let b : E := (2 * η x * positivePartSub u k x) • deGiorgiFderivVec η x
    have hdecomp : hwφ.weakGrad x = a + b := by
      simp [hwφ, a, b, deGiorgiCutoffTestWitnessWeighted_grad]
    have hnorm_sq :
        ‖hwφ.weakGrad x‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
      rw [hdecomp]
      calc
        ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by
          exact sq_le_sq.mpr (by
            have hsum_nonneg : 0 ≤ ‖a‖ + ‖b‖ := by positivity
            simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hsum_nonneg] using norm_add_le a b)
        _ ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
          nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    have hηx_nonneg : 0 ≤ η x := hη_nonneg x
    have hηx_le_one : η x ≤ 1 := by
      simpa [abs_of_nonneg hηx_nonneg] using hη_bound x
    have hηx_sq_le_one : η x ^ 2 ≤ 1 := by nlinarith
    have htrunc_nonneg : 0 ≤ positivePartSub u k x := positivePartSub_nonneg
    have ha_sq :
        ‖a‖ ^ 2 ≤ η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 := by
      calc
        ‖a‖ ^ 2 = (η x ^ 2) ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 := by
          dsimp [a]
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (η x))]
          ring
        _ ≤ η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 := by
          have hη_four_le : (η x ^ 2) ^ 2 ≤ η x ^ 2 := by nlinarith
          have hgw_nonneg : 0 ≤ ‖hw_trunc.weakGrad x‖ ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_right hη_four_le hgw_nonneg
    have hb_sq :
        ‖b‖ ^ 2 ≤ 4 * Cη ^ 2 * |positivePartSub u k x| ^ 2 := by
      calc
        ‖b‖ ^ 2
            = (2 * η x * positivePartSub u k x) ^ 2 * ‖deGiorgiFderivVec η x‖ ^ 2 := by
                dsimp [b]
                rw [norm_smul, Real.norm_eq_abs]
                have hcoeff_nonneg : 0 ≤ 2 * η x * positivePartSub u k x := by positivity
                rw [abs_of_nonneg hcoeff_nonneg]
                ring
        _ ≤ (2 * η x * positivePartSub u k x) ^ 2 * Cη ^ 2 := by
              have hnorm_sq_le : ‖deGiorgiFderivVec η x‖ ^ 2 ≤ Cη ^ 2 := by
                rw [deGiorgi_norm_fderivVec_eq_norm_fderiv]
                exact sq_le_sq.mpr (by
                  simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hCη] using hη_grad_bound x)
              have hcoeff_nonneg : 0 ≤ (2 * η x * positivePartSub u k x) ^ 2 := by positivity
              exact mul_le_mul_of_nonneg_left hnorm_sq_le hcoeff_nonneg
        _ ≤ 4 * Cη ^ 2 * |positivePartSub u k x| ^ 2 := by
              have hcoeff_le :
                  (2 * η x * positivePartSub u k x) ^ 2 ≤ 4 * (positivePartSub u k x) ^ 2 := by
                nlinarith
              have hCη_sq_nonneg : 0 ≤ Cη ^ 2 := sq_nonneg Cη
              calc
                (2 * η x * positivePartSub u k x) ^ 2 * Cη ^ 2
                    ≤ (4 * (positivePartSub u k x) ^ 2) * Cη ^ 2 :=
                      mul_le_mul_of_nonneg_right hcoeff_le hCη_sq_nonneg
                _ = 4 * Cη ^ 2 * |positivePartSub u k x| ^ 2 := by
                      rw [abs_of_nonneg htrunc_nonneg]
                      ring
    nlinarith
  have hupper_int :
      Integrable
        (fun x =>
          2 * (η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2) +
            8 * Cη ^ 2 * |positivePartSub u k x| ^ 2)
        (volume.restrict (Metric.ball x₀ s)) := by
    exact (hweighted_int.const_mul 2).add (hpos_sq_int.const_mul (8 * Cη ^ 2))
  have hmain :
      ∫ x in Metric.ball x₀ s, ‖hwφ.weakGrad x‖ ^ 2 ∂volume ≤
        ∫ x in Metric.ball x₀ s,
          2 * (η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2) +
            8 * Cη ^ 2 * |positivePartSub u k x| ^ 2 ∂volume := by
    refine integral_mono_ae hhwφ_int hupper_int ?_
    refine (ae_restrict_iff' (μ := volume) isOpen_ball.measurableSet).2 ?_
    filter_upwards with x hx
    exact hpointwise x
  have hweighted' :
      2 * ∫ x in Metric.ball x₀ s, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume ≤
        8 * Cw * Cη ^ 2 *
          ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume := by
    calc
      2 * ∫ x in Metric.ball x₀ s, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume
          ≤ 2 * (4 * Cw *
              ∫ x in Metric.ball x₀ s, ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2
                ∂volume) := by
                gcongr
      _ = 8 * Cw *
            ∫ x in Metric.ball x₀ s, ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2 ∂volume := by
              ring
      _ ≤ 8 * Cw * (Cη ^ 2 *
            ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume) := by
              gcongr
      _ = 8 * Cw * Cη ^ 2 *
            ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume := by
              ring
  calc
    ∫ x in Metric.ball x₀ s, ‖hwφ.weakGrad x‖ ^ 2 ∂volume
        ≤ ∫ x in Metric.ball x₀ s,
            2 * (η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2) +
              8 * Cη ^ 2 * |positivePartSub u k x| ^ 2 ∂volume := hmain
    _ = 2 * ∫ x in Metric.ball x₀ s, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume +
          8 * Cη ^ 2 *
            ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume := by
            rw [integral_add (hweighted_int.const_mul 2) (hpos_sq_int.const_mul (8 * Cη ^ 2))]
            rw [integral_const_mul, integral_const_mul]
    _ ≤ 8 * Cw * Cη ^ 2 *
          ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume +
        8 * Cη ^ 2 *
          ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume := by
            gcongr
    _ = (8 * (Cw + 1) * Cη ^ 2) *
          ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume := by
            ring

/-- PDE-facing De Giorgi pre-iteration theorem on concentric balls.

This now factors through the explicit cutoff-Sobolev bridge
`deGiorgi_cutoffSobolev_on_concentricBalls_of_ballPosPart` instead of keeping
the local Sobolev argument bundled into one monolithic proof. -/
theorem deGiorgi_preiter_on_concentricBalls_of_ballPosPart
    {u η : E → ℝ} {x₀ : E} {r s θ lam Cη : ℝ}
    (hd : 2 < (d : ℝ))
    (A : EllipticCoeff d (Metric.ball x₀ s))
    (hr : 0 < r) (hrs : r < s)
    (hsub : IsSubsolution A u)
    (hu : MemW1pWitness 2 u (Metric.ball x₀ s))
    (hwθ : MemW1pWitness 2 (positivePartSub u θ) (Metric.ball x₀ s))
    (hθl : θ < lam)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_eq_one : ∀ x ∈ Metric.ball x₀ r, η x = 1)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hCη : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s) :
    ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
      (CGns d 2) ^ 2 * (8 * (ellipticityRatio A + 1) * Cη ^ 2) *
        ((((lam - θ) ^ 2)⁻¹ *
            ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume) ^ (2 / (d : ℝ))) *
          ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume := by
  have hs : 0 < s := lt_trans hr hrs
  have hd_pos : 0 < (d : ℝ) := by
    linarith
  have hRatio_nonneg : 0 ≤ ellipticityRatio A := A.ellipticityRatio_nonneg
  have hCenergy_nonneg : 0 ≤ 8 * (ellipticityRatio A + 1) * Cη ^ 2 := by
    exact mul_nonneg
      (mul_nonneg (by norm_num) (add_nonneg hRatio_nonneg zero_le_one))
      (sq_nonneg Cη)
  have hθ_int :
      Integrable (fun x => |positivePartSub u θ x| ^ 2)
        (volume.restrict (Metric.ball x₀ s)) := by
    simpa [pow_two] using hwθ.memLp.integrable_sq
  have hIθ_nonneg :
      0 ≤ ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume := by
    refine integral_nonneg ?_
    intro x
    positivity
  obtain ⟨hwηθ, hsob⟩ :=
    deGiorgi_cutoffSobolev_on_concentricBalls_of_ballPosPart
      (d := d) hd hr hrs hu hwθ hθl hη hη_nonneg hη_eq_one hη_bound hη_sub_ball
  let hwφ : MemW1pWitness 2 (deGiorgiCutoffTestGeneral η u θ) (Metric.ball x₀ s) :=
    deGiorgiCutoffTestWitnessWeighted
      isOpen_ball hwθ hη (by norm_num) hCη hη_bound hη_grad_bound
  have hweighted :
      ∫ x in Metric.ball x₀ s, η x ^ 2 * ‖hwθ.weakGrad x‖ ^ 2 ∂volume ≤
        (4 * ellipticityRatio A) *
          ∫ x in Metric.ball x₀ s, ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u θ x| ^ 2
            ∂volume := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      caccioppoli_weighted_on_ball_of_ballPosPart
        A hs hsub hu hwθ hη hη_nonneg hη_bound hCη hη_grad_bound hη_sub_ball
  have hgrad_bound_phi :
      ∫ x in Metric.ball x₀ s, ‖hwφ.weakGrad x‖ ^ 2 ∂volume ≤
        (8 * (ellipticityRatio A + 1) * Cη ^ 2) *
          ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume := by
    simpa [hwφ] using
      deGiorgi_cutoff_gradient_bound_of_weighted
        (x₀ := x₀) (s := s) (u := u) (η := η) (k := θ)
        (Cη := Cη) (Cw := ellipticityRatio A)
        hRatio_nonneg hwθ hη hη_nonneg hη_bound hCη hη_grad_bound hweighted
  have hgrad_ae :
      hwηθ.weakGrad =ᵐ[volume.restrict (Metric.ball x₀ s)] hwφ.weakGrad :=
    MemW1pWitness.ae_eq isOpen_ball hwηθ hwφ
  have hgrad_eq :
      ∫ x in Metric.ball x₀ s, ‖hwηθ.weakGrad x‖ ^ 2 ∂volume =
        ∫ x in Metric.ball x₀ s, ‖hwφ.weakGrad x‖ ^ 2 ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [hgrad_ae] with x hx
    simp [hx]
  have henergy :
      ∫ x in Metric.ball x₀ s, ‖hwηθ.weakGrad x‖ ^ 2 ∂volume ≤
        (8 * (ellipticityRatio A + 1) * Cη ^ 2) *
          ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume := by
    rw [hgrad_eq]
    exact hgrad_bound_phi
  have : IsFiniteMeasure (volume.restrict (Metric.ball x₀ s)) := by
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  have hpre := deGiorgi_preiter_of_energy
      (μ := volume.restrict (Metric.ball x₀ s))
      (d := d) hd_pos (u := u) (θ := θ) (lam := lam)
      (Ilam := ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume)
      (Iθ := ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume)
      (G := ∫ x in Metric.ball x₀ s, ‖hwηθ.weakGrad x‖ ^ 2 ∂volume)
      (Csob := (CGns d 2) ^ 2)
      (Cenergy := 8 * (ellipticityRatio A + 1) * Cη ^ 2)
      hθl
      (sq_nonneg _)
      hCenergy_nonneg
      hIθ_nonneg
      hθ_int
      hsob
      henergy
      (by rfl)
  calc
    ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
        (CGns d 2) ^ 2 * (8 * (ellipticityRatio A + 1) * Cη ^ 2) *
          ((((lam - θ) ^ 2)⁻¹ *
            ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume) ^
              (2 / (d : ℝ))) *
            ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume := by
              convert hpre using 1

/-- Approximation-based version of the PDE-facing De Giorgi pre-iteration
theorem.

This is the approximation-driven counterpart of
`deGiorgi_preiter_on_concentricBalls_of_ballPosPart`: instead of taking a
pre-built witness for `(u - θ)_+` or a generic positive-part closure axiom, it
uses the outer-ball smooth approximation package for `u - θ`. The analytic
proof still runs through the same weighted-Caccioppoli and ball-Sobolev layer. -/
theorem deGiorgi_preiter_on_concentricBalls_of_posPartApprox
    {u η : E → ℝ} {x₀ : E} {r s θ lam Cη : ℝ}
    (hd : 2 < (d : ℝ))
    (A : EllipticCoeff d (Metric.ball x₀ s))
    (hs : 0 < s) (hr : 0 < r) (hrs : r < s)
    (hsub : IsSubsolution A u)
    (hu : MemW1pWitness 2 u (Metric.ball x₀ s))
    (happroxBallTheta :
      ∃ ψ : ℕ → E → ℝ,
        (∀ n, ContDiff ℝ 1 (ψ n)) ∧
        (∀ n, HasCompactSupport (ψ n)) ∧
        Tendsto
          (fun n =>
            eLpNorm (fun x => ψ n x - (u x - θ)) 2
              (volume.restrict (Metric.ball x₀ s)))
          atTop (nhds 0) ∧
        (∀ i : Fin d,
          Tendsto
            (fun n =>
              eLpNorm
                (fun x =>
                  (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hu.weakGrad x i)
                2 (volume.restrict (Metric.ball x₀ s)))
            atTop (nhds 0)))
    (hθl : θ < lam)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_eq_one : ∀ x ∈ Metric.ball x₀ r, η x = 1)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hCη : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s) :
    ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
      (CGns d 2) ^ 2 * (8 * (ellipticityRatio A + 1) * Cη ^ 2) *
        ((((lam - θ) ^ 2)⁻¹ *
            ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume) ^ (2 / (d : ℝ))) *
          ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume := by
  let hwθ : MemW1pWitness 2 (positivePartSub u θ) (Metric.ball x₀ s) :=
    positivePartSubMemW1pWitnessOnBall hs hu θ happroxBallTheta
  change
    ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
      (CGns d 2) ^ 2 * (8 * (ellipticityRatio A + 1) * Cη ^ 2) *
        ((((lam - θ) ^ 2)⁻¹ *
            ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume) ^ (2 / (d : ℝ))) *
          ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume
  exact
    deGiorgi_preiter_on_concentricBalls_of_ballPosPart
      (d := d) hd A hr hrs hsub hu hwθ hθl hη hη_nonneg hη_eq_one hη_bound
      hCη hη_grad_bound hη_sub_ball

end PreiterationPDE

end DeGiorgi
end
end
-- ====== end DifferentialGeometry/External/DeGiorgi/DeGiorgiIteration/PreIteration.lean ======

-- ====== begin DifferentialGeometry/External/DeGiorgi/DeGiorgiIteration/Recurrence.lean ======
section


/-!
# De Giorgi Iteration: Recurrence

This module contains the abstract recurrence machinery and the canonical
De Giorgi iteration scales used by the final Linfty assembly layer.
-/

noncomputable section

open MeasureTheory Filter
open scoped NNReal

namespace DeGiorgi

theorem deGiorgi_recurrence_closeout
    {Y : ℕ → ℝ} {C_rec B α : ℝ}
    (hC : 0 < C_rec) (hB : 1 < B) (hα : 0 < α)
    (hY_nonneg : ∀ n, 0 ≤ Y n)
    (h_rec : ∀ n, Y (n + 1) ≤ C_rec * B ^ n * Y n ^ (1 + α))
    (h_small : Y 0 ≤ C_rec ^ (-(1 : ℝ) / α) * B ^ (-(1 : ℝ) / α ^ 2)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, Y n < ε := by
  let X : ℝ := C_rec * B ^ ((1 : ℝ) / α)
  let D : ℝ := X ^ ((1 : ℝ) / α)
  let q : ℝ := B ^ (-(1 : ℝ) / α)
  let W : ℕ → ℝ := fun n => B ^ ((n : ℝ) / α) * Y n
  let Z : ℕ → ℝ := fun n => D * W n
  have hBpos : 0 < B := by linarith
  have hX_nonneg : 0 ≤ X := by
    dsimp [X]
    positivity
  have hD_pos : 0 < D := by
    dsimp [D]
    positivity
  have hD_nonneg : 0 ≤ D := hD_pos.le
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]
    positivity
  have hq_lt_one : q < 1 := by
    dsimp [q]
    have hneg : -(1 : ℝ) / α < 0 := by
      have hαinv_pos : 0 < (1 : ℝ) / α := by positivity
      rw [show -(1 : ℝ) / α = -((1 : ℝ) / α) by ring]
      simpa using neg_neg_of_pos hαinv_pos
    exact Real.rpow_lt_one_of_one_lt_of_neg hB hneg
  have hW_nonneg : ∀ n, 0 ≤ W n := by
    intro n
    dsimp [W]
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hBpos) _) (hY_nonneg n)
  have hDα : D ^ α = X := by
    dsimp [D]
    simpa [one_div] using (Real.rpow_inv_rpow hX_nonneg hα.ne')
  have h_small' : Y 0 ≤ D⁻¹ := by
    have hBterm : (B ^ ((1 : ℝ) / α)) ^ (-(1 : ℝ) / α) = B ^ (-(1 : ℝ) / α ^ 2) := by
      rw [← Real.rpow_mul (le_of_lt hBpos)]
      congr 1
      ring
    have hrewrite : C_rec ^ (-(1 : ℝ) / α) * B ^ (-(1 : ℝ) / α ^ 2) = D⁻¹ := by
      dsimp [D, X]
      rw [← Real.rpow_neg hX_nonneg]
      rw [Real.mul_rpow hC.le (by positivity)]
      rw [← hBterm]
      rw [show (-1 : ℝ) / α = -(1 / α) by ring]
    simpa [hrewrite] using h_small
  have hW_rec : ∀ n, W (n + 1) ≤ X * W n ^ (1 + α) := by
    intro n
    have hBn : (B ^ n : ℝ) = B ^ (n : ℝ) := by
      exact (Real.rpow_natCast B n).symm
    calc
      W (n + 1) = B ^ (((n + 1 : ℕ) : ℝ) / α) * Y (n + 1) := by
        simp [W]
      _ ≤ B ^ (((n + 1 : ℕ) : ℝ) / α) * (C_rec * B ^ n * Y n ^ (1 + α)) := by
        gcongr
        exact h_rec n
      _ = X * W n ^ (1 + α) := by
        dsimp [X, W]
        rw [hBn]
        rw [Real.mul_rpow (by positivity) (hY_nonneg n)]
        have hBpow : (B ^ ((n : ℝ) / α)) ^ (1 + α) = B ^ (((n : ℝ) / α) * (1 + α)) := by
          rw [← Real.rpow_mul (le_of_lt hBpos)]
        rw [hBpow]
        have hBcombine :
            B ^ (((n + 1 : ℕ) : ℝ) / α) * B ^ (n : ℝ) =
              B ^ ((1 : ℝ) / α) * B ^ (((n : ℝ) / α) * (1 + α)) := by
          rw [← Real.rpow_add hBpos, ← Real.rpow_add hBpos]
          congr 1
          rw [show (((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1) by norm_num]
          field_simp [hα.ne']
          ring
        calc
          B ^ (((n + 1 : ℕ) : ℝ) / α) * (C_rec * B ^ (n : ℝ) * Y n ^ (1 + α))
              = C_rec * (B ^ (((n + 1 : ℕ) : ℝ) / α) * B ^ (n : ℝ)) * Y n ^ (1 + α) := by ring
          _ = C_rec * (B ^ ((1 : ℝ) / α) * B ^ (((n : ℝ) / α) * (1 + α))) * Y n ^ (1 + α) := by
            rw [hBcombine]
          _ = C_rec * B ^ ((1 : ℝ) / α) * (B ^ (((n : ℝ) / α) * (1 + α)) * Y n ^ (1 + α)) := by
            ring
  have hZ_rec : ∀ n, Z (n + 1) ≤ Z n ^ (1 + α) := by
    intro n
    calc
      Z (n + 1) = D * W (n + 1) := by
        simp [Z]
      _ ≤ D * (X * W n ^ (1 + α)) := by
        gcongr
        exact hW_rec n
      _ = D * X * W n ^ (1 + α) := by ring
      _ = D * D ^ α * W n ^ (1 + α) := by rw [hDα]
      _ = D ^ (1 + α) * W n ^ (1 + α) := by
        have hmul : D * D ^ α = D ^ (1 + α) := by
          calc
            D * D ^ α = D ^ (1 : ℝ) * D ^ α := by rw [Real.rpow_one]
            _ = D ^ (1 + α) := by rw [← Real.rpow_add hD_pos]
        rw [hmul]
      _ = (D * W n) ^ (1 + α) := by
        rw [← Real.mul_rpow hD_nonneg (hW_nonneg n)]
      _ = Z n ^ (1 + α) := by
        simp [Z]
  have hZ_nonneg : ∀ n, 0 ≤ Z n := by
    intro n
    dsimp [Z]
    exact mul_nonneg hD_nonneg (hW_nonneg n)
  have hZ_le_one : ∀ n, Z n ≤ 1 := by
    intro n
    induction n with
    | zero =>
        calc
          Z 0 = D * Y 0 := by
            simp [Z, W]
          _ ≤ D * D⁻¹ := by
            gcongr
          _ = 1 := by
            field_simp [hD_pos.ne']
    | succ n ihn =>
        have hpow : Z n ^ (1 + α) ≤ 1 := by
          exact Real.rpow_le_one (hZ_nonneg n) ihn (by positivity)
        exact (hZ_rec n).trans hpow
  have hY_bound : ∀ n, Y n ≤ D⁻¹ * q ^ n := by
    intro n
    have hW_bound : W n ≤ D⁻¹ := by
      rw [inv_eq_one_div]
      refine (le_div_iff₀ hD_pos).2 ?_
      simpa [Z, mul_assoc, mul_comm, mul_left_comm] using hZ_le_one n
    have hY_eq : Y n = B ^ (-(n : ℝ) / α) * W n := by
      dsimp [W]
      have hcancel : B ^ (-(n : ℝ) / α) * B ^ ((n : ℝ) / α) = 1 := by
        rw [← Real.rpow_add hBpos]
        rw [show -(n : ℝ) / α + (n : ℝ) / α = 0 by ring, Real.rpow_zero]
      calc
        Y n = 1 * Y n := by ring
        _ = (B ^ (-(n : ℝ) / α) * B ^ ((n : ℝ) / α)) * Y n := by rw [hcancel]
        _ = B ^ (-(n : ℝ) / α) * W n := by ring
    calc
      Y n = B ^ (-(n : ℝ) / α) * W n := hY_eq
      _ ≤ B ^ (-(n : ℝ) / α) * D⁻¹ := by
        gcongr
      _ = D⁻¹ * B ^ (-(n : ℝ) / α) := by ring
      _ = D⁻¹ * q ^ n := by
        congr 1
        dsimp [q]
        rw [show -(n : ℝ) / α = (-(1 : ℝ) / α) * n by ring]
        rw [Real.rpow_mul (le_of_lt hBpos), Real.rpow_natCast]
  have hgeom :
      Filter.Tendsto (fun n : ℕ => D⁻¹ * q ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).const_mul D⁻¹
  intro ε hε
  rw [Metric.tendsto_atTop] at hgeom
  obtain ⟨N, hN⟩ := hgeom ε hε
  refine ⟨N, ?_⟩
  intro n hn
  have hgeom_lt : D⁻¹ * q ^ n < ε := by
    have := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  exact lt_of_le_of_lt (hY_bound n) hgeom_lt

/-- Canonical tail scale used in the De Giorgi iteration. -/
def deGiorgiTail (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (n + 1)

/-- Canonical shrinking radii used in the De Giorgi iteration. -/
def deGiorgiRadius (n : ℕ) : ℝ :=
  (1 + deGiorgiTail n) / 2

/-- Canonical increasing levels used in the De Giorgi iteration. -/
def deGiorgiLevel (lamStar : ℝ) (n : ℕ) : ℝ :=
  lamStar * (1 - deGiorgiTail n)

/-- Geometric base in the canonical De Giorgi recurrence. -/
def deGiorgiRecurrenceBase (d : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 + 4 / (d : ℝ))

/-- Leading coefficient in the canonical De Giorgi recurrence. -/
def deGiorgiRecurrenceCoeff (d : ℕ) (K lamStar : ℝ) : ℝ :=
  K * (2 : ℝ) ^ (6 + 8 / (d : ℝ)) * lamStar ^ (-(4 / (d : ℝ)))

lemma deGiorgiTail_pos (n : ℕ) : 0 < deGiorgiTail n := by
  dsimp [deGiorgiTail]
  positivity

lemma deGiorgiTail_sub (n : ℕ) :
    deGiorgiTail n - deGiorgiTail (n + 1) = (1 / 2 : ℝ) ^ (n + 2) := by
  dsimp [deGiorgiTail]
  rw [pow_succ']
  ring

lemma deGiorgiRadius_gap (n : ℕ) :
    deGiorgiRadius n - deGiorgiRadius (n + 1) = (1 / 2 : ℝ) ^ (n + 3) := by
  calc
    deGiorgiRadius n - deGiorgiRadius (n + 1)
        = (deGiorgiTail n - deGiorgiTail (n + 1)) / 2 := by
            dsimp [deGiorgiRadius]
            ring
    _ = ((1 / 2 : ℝ) ^ (n + 2)) / 2 := by rw [deGiorgiTail_sub]
    _ = (1 / 2 : ℝ) ^ (n + 3) := by
          rw [pow_succ']
          ring

lemma deGiorgiLevel_gap {lamStar : ℝ} (n : ℕ) :
    deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n =
      lamStar * (1 / 2 : ℝ) ^ (n + 2) := by
  calc
    deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n
        = lamStar * (deGiorgiTail n - deGiorgiTail (n + 1)) := by
            dsimp [deGiorgiLevel]
            ring
    _ = lamStar * (1 / 2 : ℝ) ^ (n + 2) := by rw [deGiorgiTail_sub]

/-- Rewrite the one-step estimate on canonical radii and levels into the
standard nonlinear recurrence. -/
theorem deGiorgi_preiter_to_recurrence
    {Aseq : ℕ → ℝ} {d : ℕ}
    {K lamStar : ℝ} (hLamStar : 0 < lamStar)
    (hpre :
      ∀ n,
        Aseq (n + 1) ≤
          K / ((deGiorgiRadius n - deGiorgiRadius (n + 1)) ^ 2 *
            (deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n) ^ (4 / (d : ℝ))) *
          Aseq n ^ (1 + 2 / (d : ℝ))) :
    ∀ n,
      Aseq (n + 1) ≤
        deGiorgiRecurrenceCoeff d K lamStar *
          deGiorgiRecurrenceBase d ^ n *
          Aseq n ^ (1 + 2 / (d : ℝ)) := by
  intro n
  have htwo_pos : 0 < (2 : ℝ) := by positivity
  have hhalf : (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_one]
    norm_num
  have hrad :
      (deGiorgiRadius n - deGiorgiRadius (n + 1)) ^ 2 =
        (2 : ℝ) ^ (-(2 * n + 6 : ℝ)) := by
    rw [deGiorgiRadius_gap, pow_two, ← pow_add]
    have hnat : n + 3 + (n + 3) = 2 * n + 6 := by omega
    rw [hnat, ← Real.rpow_natCast]
    rw [hhalf]
    rw [← Real.rpow_mul htwo_pos.le]
    rw [show (-(1 : ℝ)) * (((2 * n + 6 : ℕ) : ℝ)) = -(2 * (n : ℝ) + 6) by
      norm_num [Nat.cast_add, Nat.cast_mul]]
  have htail_rpow :
      ((1 / 2 : ℝ) ^ (n + 2)) ^ (4 / (d : ℝ)) =
        (2 : ℝ) ^ (-((n + 2 : ℝ) * (4 / (d : ℝ)))) := by
    rw [← Real.rpow_natCast]
    rw [hhalf]
    rw [show (((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2) by norm_num]
    calc
      (((2 : ℝ) ^ (-(1 : ℝ))) ^ ((n : ℝ) + 2)) ^ (4 / (d : ℝ))
          = ((2 : ℝ) ^ ((-(1 : ℝ)) * ((n : ℝ) + 2))) ^ (4 / (d : ℝ)) := by
              rw [← Real.rpow_mul htwo_pos.le]
      _ = (2 : ℝ) ^ (((-(1 : ℝ)) * ((n + 2 : ℝ))) * (4 / (d : ℝ))) := by
            rw [← Real.rpow_mul htwo_pos.le]
      _ = (2 : ℝ) ^ (-((n + 2 : ℝ) * (4 / (d : ℝ)))) := by
            congr 1
            ring
  have hlev :
      (deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n) ^ (4 / (d : ℝ)) =
        lamStar ^ (4 / (d : ℝ)) * (2 : ℝ) ^ (-((n + 2 : ℝ) * (4 / (d : ℝ)))) := by
    rw [deGiorgiLevel_gap]
    rw [Real.mul_rpow hLamStar.le (by positivity)]
    rw [htail_rpow]
  have hden :
      (deGiorgiRadius n - deGiorgiRadius (n + 1)) ^ 2 *
          (deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n) ^ (4 / (d : ℝ)) =
        lamStar ^ (4 / (d : ℝ)) *
          (2 : ℝ) ^ (-(6 + 8 / (d : ℝ) + n * (2 + 4 / (d : ℝ)))) := by
    rw [hrad, hlev]
    calc
      (2 : ℝ) ^ (-(2 * n + 6 : ℝ)) * (lamStar ^ (4 / (d : ℝ)) *
          (2 : ℝ) ^ (-((n + 2 : ℝ) * (4 / (d : ℝ)))))
          = lamStar ^ (4 / (d : ℝ)) *
              ((2 : ℝ) ^ (-(2 * n + 6 : ℝ)) *
                (2 : ℝ) ^ (-((n + 2 : ℝ) * (4 / (d : ℝ))))) := by
                ring
      _ = lamStar ^ (4 / (d : ℝ)) *
            (2 : ℝ) ^ (-(2 * n + 6 : ℝ) + -((n + 2 : ℝ) * (4 / (d : ℝ)))) := by
              rw [← Real.rpow_add htwo_pos]
      _ = lamStar ^ (4 / (d : ℝ)) *
            (2 : ℝ) ^ (-(6 + 8 / (d : ℝ) + n * (2 + 4 / (d : ℝ)))) := by
              congr 1
              ring_nf
  have hrec := hpre n
  calc
    Aseq (n + 1) ≤
      K / ((deGiorgiRadius n - deGiorgiRadius (n + 1)) ^ 2 *
        (deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n) ^ (4 / (d : ℝ))) *
        Aseq n ^ (1 + 2 / (d : ℝ)) := hrec
    _ =
      deGiorgiRecurrenceCoeff d K lamStar *
        deGiorgiRecurrenceBase d ^ n *
        Aseq n ^ (1 + 2 / (d : ℝ)) := by
      rw [hden]
      rw [deGiorgiRecurrenceCoeff, deGiorgiRecurrenceBase]
      rw [div_eq_mul_inv]
      rw [show (lamStar ^ (4 / (d : ℝ)) *
          (2 : ℝ) ^ (-(6 + 8 / (d : ℝ) + n * (2 + 4 / (d : ℝ)))))⁻¹ =
          ((2 : ℝ) ^ (-(6 + 8 / (d : ℝ) + n * (2 + 4 / (d : ℝ)))))⁻¹ *
            (lamStar ^ (4 / (d : ℝ)))⁻¹ by rw [_root_.mul_inv_rev]]
      rw [Real.rpow_neg htwo_pos.le, Real.rpow_neg hLamStar.le]
      simp only [inv_inv]
      have hsplitpow :
          (2 : ℝ) ^ (6 + 8 / (d : ℝ) + n * (2 + 4 / (d : ℝ))) =
            (2 : ℝ) ^ (6 + 8 / (d : ℝ)) * (2 : ℝ) ^ (n * (2 + 4 / (d : ℝ))) := by
        rw [← Real.rpow_add htwo_pos]
      rw [hsplitpow]
      rw [show n * (2 + 4 / (d : ℝ)) = (2 + 4 / (d : ℝ)) * n by ring]
      rw [Real.rpow_mul htwo_pos.le, Real.rpow_natCast]
      ac_rfl

/-- The canonical De Giorgi recurrence tends to zero under the standard
smallness threshold. This is the non-PDE closeout for the De Giorgi
iteration. -/
theorem deGiorgi_preiter_vanishing
    {Aseq : ℕ → ℝ} {d : ℕ}
    (hd : 2 < (d : ℝ))
    {K lamStar : ℝ} (hK : 0 < K) (hLamStar : 0 < lamStar)
    (hA_nonneg : ∀ n, 0 ≤ Aseq n)
    (hpre :
      ∀ n,
        Aseq (n + 1) ≤
          K / ((deGiorgiRadius n - deGiorgiRadius (n + 1)) ^ 2 *
            (deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n) ^ (4 / (d : ℝ))) *
          Aseq n ^ (1 + 2 / (d : ℝ)))
    (hsmall :
      Aseq 0 ≤
        (deGiorgiRecurrenceCoeff d K lamStar) ^ (-(1 : ℝ) / (2 / (d : ℝ))) *
          (deGiorgiRecurrenceBase d) ^ (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2)) :
    Tendsto Aseq atTop (nhds 0) := by
  have hα : 0 < 2 / (d : ℝ) := by positivity
  have hB : 1 < deGiorgiRecurrenceBase d := by
    dsimp [deGiorgiRecurrenceBase]
    exact (Real.one_lt_rpow_iff_of_pos (by positivity)).2 (Or.inl ⟨by norm_num, by positivity⟩)
  have hC : 0 < deGiorgiRecurrenceCoeff d K lamStar := by
    dsimp [deGiorgiRecurrenceCoeff]
    positivity
  have hrec :
      ∀ n,
        Aseq (n + 1) ≤
          deGiorgiRecurrenceCoeff d K lamStar *
            deGiorgiRecurrenceBase d ^ n *
            Aseq n ^ (1 + 2 / (d : ℝ)) :=
    deGiorgi_preiter_to_recurrence hLamStar hpre
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ :=
    deGiorgi_recurrence_closeout hC hB hα hA_nonneg hrec hsmall ε hε
  exact ⟨N, fun n hn => by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hA_nonneg n)]
    exact hN n hn⟩

end DeGiorgi
end
end
-- ====== end DifferentialGeometry/External/DeGiorgi/DeGiorgiIteration/Recurrence.lean ======
