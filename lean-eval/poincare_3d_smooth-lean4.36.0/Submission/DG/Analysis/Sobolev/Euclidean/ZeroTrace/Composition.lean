-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Euclidean/Composition/OpenBall.lean, DifferentialGeometry/External/DeGiorgi/DeGiorgiIteration/Linfty.lean, DifferentialGeometry/External/DeGiorgi/DeGiorgiIteration.lean, DifferentialGeometry/External/DeGiorgi/MoserIteration/Constants.lean, DifferentialGeometry/External/DeGiorgi/MoserIteration/Sequences.lean, DifferentialGeometry/External/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/ZeroTrace/Composition.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Submission.DG.Analysis.Sobolev.Euclidean.Composition
import Submission.DG.External.DeGiorgi.DeGiorgiIteration.Recurrence
import Submission.DG.External.DeGiorgi.BallScaling
import Submission.DG.External.DeGiorgi.Localization
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.LiminfLimsup
import Submission.DG.Analysis.Sobolev.Euclidean.WitnessCongruence
import Submission.DG.External.DeGiorgi.StampacchiaTruncation
import Submission.DG.External.DeGiorgi.SobolevSpace.Approximation
import Submission.DG.Analysis.Sobolev.Euclidean.ZeroBoundaryGraph
import Submission.DG.External.DeGiorgi.PositivePart
import Submission.DG.External.DeGiorgi.UnitBallApproximation
import Submission.DG.External.DeGiorgi.WeakFormulation.ExistenceTheory

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/Composition/OpenBall.lean ======
section


noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ ι
local notation "H" => EuclideanSpace ℝ κ

private theorem hasWeakPartialDeriv_ball_of_forall_smaller_ball
    {c : E} {a : ℝ} {u v : E → ℝ} {j : Fin d}
    (h : ∀ r < a, DeGiorgi.HasWeakPartialDeriv j v u (Metric.ball c r)) :
    DeGiorgi.HasWeakPartialDeriv j v u (Metric.ball c a) := by
  intro ψ hψ hψc hψB
  obtain ⟨r, hra, hψr⟩ := exists_lt_subset_ball (isClosed_tsupport ψ) hψB
  have hid := h r hra ψ hψ hψc hψr
  have hleft (s : Set E) (hs : tsupport ψ ⊆ s) :
      (∫ x in s, u x * fderiv ℝ ψ x (EuclideanSpace.single j 1)) =
        ∫ x, u x * fderiv ℝ ψ x (EuclideanSpace.single j 1) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hxs : x ∉ tsupport ψ := fun hmem => hx (hs hmem)
    rw [fderiv_of_notMem_tsupport ℝ hxs, zero_apply, mul_zero]
  have hright (s : Set E) (hs : tsupport ψ ⊆ s) :
      (∫ x in s, v x * ψ x) = ∫ x, v x * ψ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hxs : x ∉ tsupport ψ := fun hmem => hx (hs hmem)
    rw [image_eq_zero_of_notMem_tsupport hxs, mul_zero]
  rw [hleft (Metric.ball c r) hψr, hright (Metric.ball c r) hψr] at hid
  rw [hleft (Metric.ball c a) hψB, hright (Metric.ball c a) hψB]
  exact hid

theorem exists_memW1pWitnesses_comp_contDiff_on_ball_of_bounded_fderiv
    {c : E} {a : ℝ} {f : E → F}
    (hf : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => f x i) (Metric.ball c a))
    (T : F → H) (hT : ContDiff ℝ 1 T)
    {C : ℝ} (hC : ∀ y, ‖fderiv ℝ T y‖ ≤ C) :
    ∃ hw : ∀ k, DeGiorgi.MemW1pWitness 2 (fun x => T (f x) k) (Metric.ball c a),
      ∀ k x j, (hw k).weakGrad x j =
        (fderiv ℝ T (f x) (WithLp.toLp 2 (fun i => (hf i).weakGrad x j))) k := by
  let B := Metric.ball c a
  let : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr
    ((measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall c a).measure_lt_top).ne
  have hfm : MemLp f 2 (volume.restrict B) :=
    MemLp.of_eval_piLp fun i => (hf i).memLp
  have hC0 : 0 ≤ C := (norm_nonneg (fderiv ℝ T 0)).trans (hC 0)
  let L : ℝ≥0 := NNReal.mk C hC0
  have hLip : LipschitzWith L T := lipschitzWith_of_nnnorm_fderiv_le
    (hT.differentiable one_ne_zero) (fun y => hC y)
  have hTm : MemLp (fun x => T (f x)) 2 (volume.restrict B) := by
    have hsub : MemLp (fun x => T (f x) - T 0) 2 (volume.restrict B) := by
      apply hfm.of_le_mul
        ((hT.continuous.comp_aestronglyMeasurable hfm.aestronglyMeasurable).sub
          aestronglyMeasurable_const)
      exact Filter.Eventually.of_forall fun x => by
        change ‖T (f x) - T 0‖ ≤ (L : ℝ) * ‖f x‖
        simpa only [sub_zero] using hLip.norm_sub_le (f x) 0
    simpa only [Pi.add_def, sub_add_cancel] using hsub.add (memLp_const (T 0))
  let G (j : Fin d) (x : E) : F := WithLp.toLp 2 (fun i => (hf i).weakGrad x j)
  have hG (j : Fin d) : MemLp (G j) 2 (volume.restrict B) :=
    MemLp.of_eval_piLp fun i => (hf i).weakGrad_component_memLp j
  have htarget (j : Fin d) :
      MemLp (fun x => fderiv ℝ T (f x) (G j x)) 2 (volume.restrict B) :=
    MemLp.clm_apply_of_ae_norm_le
      ((hT.continuous_fderiv one_ne_zero).comp_aestronglyMeasurable hfm.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => hC (f x)) (hG j)
  have hweak (k : κ) (j : Fin d) :
      DeGiorgi.HasWeakPartialDeriv j
        (fun x => (fderiv ℝ T (f x) (G j x)) k) (fun x => T (f x) k) B := by
    apply hasWeakPartialDeriv_ball_of_forall_smaller_ball
    intro r hra
    obtain ⟨hw, hweq⟩ := exists_memW1pWitnesses_comp_contDiff_on_ball
      Metric.isOpen_ball hf T hT hC (Metric.closedBall_subset_ball hra)
    have heq : (fun x => (hw k).weakGrad x j) =
        fun x => (fderiv ℝ T (f x) (G j x)) k := by
      funext x
      exact hweq k x j
    have hh := (hw k).isWeakGrad j
    change DeGiorgi.HasWeakPartialDeriv j (fun x => (hw k).weakGrad x j)
      (fun x => T (f x) k) (Metric.ball c r) at hh
    rw [heq] at hh
    exact hh
  let hw (k : κ) : DeGiorgi.MemW1pWitness 2 (fun x => T (f x) k) B :=
    { memLp := hTm.eval_piLp k
      weakGrad := fun x => WithLp.toLp 2 (fun j => (fderiv ℝ T (f x) (G j x)) k)
      weakGrad_component_memLp := fun j => (htarget j).eval_piLp k
      isWeakGrad := fun j => hweak k j }
  exact ⟨hw, fun k x j => rfl⟩

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/Composition/OpenBall.lean ======

-- ====== begin DifferentialGeometry/External/DeGiorgi/DeGiorgiIteration/Linfty.lean ======
section


/-!
# De Giorgi Iteration: Linfty Assembly

This module contains the final De Giorgi iteration assembly, from the
canonical energy sequence to the Linfty endpoint theorems.
-/

noncomputable section

open MeasureTheory Metric Filter
open scoped NNReal

namespace DeGiorgi

section LinftyAssembly

variable {d : ℕ} [NeZero d]

local notation "E" => AmbientSpace d

/-- Canonical De Giorgi energy sequence on nested balls and levels. -/
noncomputable def deGiorgiEnergySeq
    (u : E → ℝ) (x₀ : E) (lamStar : ℝ) (n : ℕ) : ℝ :=
  ∫ x in Metric.ball x₀ (deGiorgiRadius n), |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2
    ∂volume

lemma deGiorgiTail_lt_one (n : ℕ) : deGiorgiTail n < 1 := by
  dsimp [deGiorgiTail]
  exact pow_lt_one₀ (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : (1 / 2 : ℝ) < 1) (Nat.succ_ne_zero n)

lemma deGiorgiRadius_gt_half (n : ℕ) : (1 / 2 : ℝ) < deGiorgiRadius n := by
  have htail_pos : 0 < deGiorgiTail n := deGiorgiTail_pos n
  dsimp [deGiorgiRadius]
  linarith

lemma deGiorgiRadius_lt_one (n : ℕ) : deGiorgiRadius n < 1 := by
  have htail_lt : deGiorgiTail n < 1 := deGiorgiTail_lt_one n
  dsimp [deGiorgiRadius]
  linarith

lemma deGiorgiLevel_lt {lamStar : ℝ} (hLamStar : 0 < lamStar) (n : ℕ) :
    deGiorgiLevel lamStar n < lamStar := by
  have htail_pos : 0 < deGiorgiTail n := deGiorgiTail_pos n
  have hone_sub_lt : 1 - deGiorgiTail n < 1 := sub_lt_self _ htail_pos
  have hmul_lt : lamStar * (1 - deGiorgiTail n) < lamStar * 1 := by
    exact mul_lt_mul_of_pos_left hone_sub_lt hLamStar
  simpa [deGiorgiLevel] using hmul_lt

omit [NeZero d] in
lemma positivePartSub_antitone
    {u : E → ℝ} {k₁ k₂ : ℝ} (hk : k₁ ≤ k₂) (x : E) :
    positivePartSub u k₂ x ≤ positivePartSub u k₁ x := by
  dsimp [positivePartSub]
  exact max_le_max (by linarith) le_rfl

omit [NeZero d] in
lemma positivePartSub_le_posPartZero
    {u : E → ℝ} {k : ℝ} (hk : 0 ≤ k) (x : E) :
    positivePartSub u k x ≤ max (u x) 0 := by
  simpa [positivePartSub] using positivePartSub_antitone (u := u) hk x

omit [NeZero d] in
lemma le_of_positivePartSub_eq_zero
    {u : E → ℝ} {k : ℝ} {x : E}
    (hzero : positivePartSub u k x = 0) :
    u x ≤ k := by
  by_cases hux : 0 ≤ u x - k
  · have hsub : u x - k = 0 := by
      simpa [positivePartSub, max_eq_left hux] using hzero
    linarith
  · linarith

omit [NeZero d] in
theorem ae_eq_zero_of_forall_setIntegral_sq_le_of_tendsto_zero
    {f : E → ℝ} {s : Set E} {Y : ℕ → ℝ}
    (hfi : IntegrableOn (fun x => |f x| ^ 2) s volume)
    (hbound : ∀ n, ∫ x in s, |f x| ^ 2 ∂volume ≤ Y n)
    (hY_tendsto : Tendsto Y atTop (nhds 0)) :
    ∀ᵐ x ∂(volume.restrict s), f x = 0 := by
  let I : ℝ := ∫ x in s, |f x| ^ 2 ∂volume
  have hI_nonneg : 0 ≤ I := by
    dsimp [I]
    refine integral_nonneg ?_
    intro x
    positivity
  have hI_zero : I = 0 := by
    by_contra hI_ne
    have hI_pos : 0 < I := lt_of_le_of_ne hI_nonneg (Ne.symm hI_ne)
    rw [Metric.tendsto_atTop] at hY_tendsto
    obtain ⟨N, hN⟩ := hY_tendsto (I / 2) (by linarith)
    have hYN_nonneg : 0 ≤ Y N := hI_nonneg.trans (hbound N)
    have hYN_lt : Y N < I / 2 := by
      have hdist := hN N le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hYN_nonneg] at hdist
    linarith [hbound N]
  have hsq_zero :
      (fun x => |f x| ^ 2) =ᵐ[volume.restrict s] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall (fun x => by positivity)) hfi).1 ?_
    simpa [I] using hI_zero
  filter_upwards [hsq_zero] with x hx
  have habs_zero : |f x| = 0 := by
    exact sq_eq_zero_iff.mp hx
  exact abs_eq_zero.mp habs_zero

omit [NeZero d] in
theorem integral_sq_halfBall_le_deGiorgiEnergySeq
    {u : E → ℝ} {x₀ : E} {lamStar : ℝ}
    (hLamStar : 0 < lamStar)
    (hStarInt :
      IntegrableOn (fun x => |positivePartSub u lamStar x| ^ 2)
        (Metric.ball x₀ (1 / 2 : ℝ)) volume)
    (hAint :
      ∀ n,
        IntegrableOn (fun x => |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2)
          (Metric.ball x₀ (deGiorgiRadius n)) volume) :
    ∀ n,
      ∫ x in Metric.ball x₀ (1 / 2 : ℝ), |positivePartSub u lamStar x| ^ 2 ∂volume ≤
        deGiorgiEnergySeq u x₀ lamStar n := by
  intro n
  have hs : Metric.ball x₀ (1 / 2 : ℝ) ⊆ Metric.ball x₀ (deGiorgiRadius n) := by
    exact Metric.ball_subset_ball (le_of_lt (deGiorgiRadius_gt_half n))
  have hbig_int_half :
      IntegrableOn (fun x => |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2)
        (Metric.ball x₀ (1 / 2 : ℝ)) volume :=
    (hAint n).mono_set hs
  have hpointwise :
      ∀ x ∈ Metric.ball x₀ (1 / 2 : ℝ),
        |positivePartSub u lamStar x| ^ 2 ≤
          |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2 := by
    intro x hx
    have hmono :
        positivePartSub u lamStar x ≤ positivePartSub u (deGiorgiLevel lamStar n) x := by
      exact positivePartSub_antitone (show deGiorgiLevel lamStar n ≤ lamStar by
        linarith [deGiorgiLevel_lt hLamStar n]) x
    have hsmall_nonneg : 0 ≤ positivePartSub u lamStar x := positivePartSub_nonneg
    have hbig_nonneg : 0 ≤ positivePartSub u (deGiorgiLevel lamStar n) x :=
      positivePartSub_nonneg
    have hsq :
        (positivePartSub u lamStar x) ^ 2 ≤
          (positivePartSub u (deGiorgiLevel lamStar n) x) ^ 2 := by
      nlinarith
    simpa [abs_of_nonneg hsmall_nonneg, abs_of_nonneg hbig_nonneg] using hsq
  have hmono_same_set :
      ∫ x in Metric.ball x₀ (1 / 2 : ℝ), |positivePartSub u lamStar x| ^ 2 ∂volume ≤
        ∫ x in Metric.ball x₀ (1 / 2 : ℝ),
          |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2 ∂volume := by
    refine integral_mono_ae hStarInt hbig_int_half ?_
    refine (ae_restrict_iff' (μ := volume) isOpen_ball.measurableSet).2 ?_
    filter_upwards with x hx
    exact hpointwise x hx
  have hnonneg :
      ∀ x, 0 ≤ |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2 := by
    intro x
    positivity
  have hmono_set :
      ∫ x in Metric.ball x₀ (1 / 2 : ℝ),
          |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2 ∂volume ≤
        ∫ x in Metric.ball x₀ (deGiorgiRadius n),
          |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2 ∂volume := by
    exact setIntegral_mono_set (hAint n) (ae_of_all _ hnonneg) (ae_of_all _ hs)
  calc
    ∫ x in Metric.ball x₀ (1 / 2 : ℝ), |positivePartSub u lamStar x| ^ 2 ∂volume
        ≤ ∫ x in Metric.ball x₀ (1 / 2 : ℝ),
            |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2 ∂volume := hmono_same_set
    _ ≤ ∫ x in Metric.ball x₀ (deGiorgiRadius n),
          |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2 ∂volume := hmono_set
    _ = deGiorgiEnergySeq u x₀ lamStar n := by
          simp [deGiorgiEnergySeq]

omit [NeZero d] in
theorem deGiorgiEnergySeq_zero_le_integral_sq_posPartZero_on_unitBall
    {u : E → ℝ} {x₀ : E} {lamStar : ℝ}
    (hLamStar : 0 < lamStar)
    (hA0Int :
      IntegrableOn (fun x => |positivePartSub u (deGiorgiLevel lamStar 0) x| ^ 2)
        (Metric.ball x₀ (deGiorgiRadius 0)) volume)
    (hposInt :
      IntegrableOn (fun x => |max (u x) 0| ^ 2)
        (Metric.ball x₀ 1) volume) :
    deGiorgiEnergySeq u x₀ lamStar 0 ≤
      ∫ x in Metric.ball x₀ 1, |max (u x) 0| ^ 2 ∂volume := by
  have hs : Metric.ball x₀ (deGiorgiRadius 0) ⊆ Metric.ball x₀ 1 := by
    exact Metric.ball_subset_ball (le_of_lt (deGiorgiRadius_lt_one 0))
  have hlev_nonneg : 0 ≤ deGiorgiLevel lamStar 0 := by
    dsimp [deGiorgiLevel, deGiorgiTail]
    nlinarith
  have hpointwise :
      ∀ x ∈ Metric.ball x₀ (deGiorgiRadius 0),
        |positivePartSub u (deGiorgiLevel lamStar 0) x| ^ 2 ≤ |max (u x) 0| ^ 2 := by
    intro x hx
    have hmono : positivePartSub u (deGiorgiLevel lamStar 0) x ≤ max (u x) 0 := by
      exact positivePartSub_le_posPartZero hlev_nonneg x
    have hsmall_nonneg : 0 ≤ positivePartSub u (deGiorgiLevel lamStar 0) x :=
      positivePartSub_nonneg
    have hbig_nonneg : 0 ≤ max (u x) 0 := le_max_right _ _
    have hsq :
        (positivePartSub u (deGiorgiLevel lamStar 0) x) ^ 2 ≤
          (max (u x) 0) ^ 2 := by
      nlinarith
    simpa [abs_of_nonneg hsmall_nonneg, abs_of_nonneg hbig_nonneg] using hsq
  have hbig_int_small :
      IntegrableOn (fun x => |max (u x) 0| ^ 2)
        (Metric.ball x₀ (deGiorgiRadius 0)) volume :=
    hposInt.mono_set hs
  have hmono_same_set :
      ∫ x in Metric.ball x₀ (deGiorgiRadius 0),
          |positivePartSub u (deGiorgiLevel lamStar 0) x| ^ 2 ∂volume ≤
        ∫ x in Metric.ball x₀ (deGiorgiRadius 0), |max (u x) 0| ^ 2 ∂volume := by
    refine integral_mono_ae hA0Int hbig_int_small ?_
    · refine (ae_restrict_iff' (μ := volume) isOpen_ball.measurableSet).2 ?_
      filter_upwards with x hx
      exact hpointwise x hx
  have hnonneg :
      ∀ x, 0 ≤ |max (u x) 0| ^ 2 := by
    intro x
    positivity
  have hmono_set :
      ∫ x in Metric.ball x₀ (deGiorgiRadius 0), |max (u x) 0| ^ 2 ∂volume ≤
        ∫ x in Metric.ball x₀ 1, |max (u x) 0| ^ 2 ∂volume := by
    exact setIntegral_mono_set hposInt (ae_of_all _ hnonneg) (ae_of_all _ hs)
  calc
    deGiorgiEnergySeq u x₀ lamStar 0
        = ∫ x in Metric.ball x₀ (deGiorgiRadius 0),
            |positivePartSub u (deGiorgiLevel lamStar 0) x| ^ 2 ∂volume := by
              simp [deGiorgiEnergySeq]
    _ ≤ ∫ x in Metric.ball x₀ (deGiorgiRadius 0), |max (u x) 0| ^ 2 ∂volume := hmono_same_set
    _ ≤ ∫ x in Metric.ball x₀ 1, |max (u x) 0| ^ 2 ∂volume := hmono_set

/-- Height constant for converting a unit-ball `L²` smallness condition into
the abstract initial De Giorgi recurrence threshold. This still depends on the
one-step coefficient `K`; later PDE-facing theorems will substitute the
specific `K` coming from pre-iteration. -/
noncomputable def CDeGiorgiSmallness (d : ℕ) (K : ℝ) : ℝ :=
  (K * (2 : ℝ) ^ (6 + 8 / (d : ℝ))) ^ ((d : ℝ) / 4) *
    (deGiorgiRecurrenceBase d) ^ (((d : ℝ) ^ 2) / 8)

omit [NeZero d] in
theorem C_DeGiorgiSmallness_pos
    {K : ℝ} (hK : 0 < K) :
    0 < CDeGiorgiSmallness d K := by
  rw [CDeGiorgiSmallness]
  have hA_pos : 0 < K * (2 : ℝ) ^ (6 + 8 / (d : ℝ)) := by
    positivity
  have hB_pos : 0 < deGiorgiRecurrenceBase d := by
    rw [deGiorgiRecurrenceBase]
    positivity
  exact mul_pos (Real.rpow_pos_of_pos hA_pos _) (Real.rpow_pos_of_pos hB_pos _)

omit [NeZero d] in
theorem C_DeGiorgiSmallness_mono
    {K₁ K₂ : ℝ} (hK₁_nonneg : 0 ≤ K₁) (hK : K₁ ≤ K₂) :
    CDeGiorgiSmallness d K₁ ≤ CDeGiorgiSmallness d K₂ := by
  rw [CDeGiorgiSmallness, CDeGiorgiSmallness]
  have hpow_nonneg : 0 ≤ (2 : ℝ) ^ (6 + 8 / (d : ℝ)) := by
    positivity
  have harg_le :
      K₁ * (2 : ℝ) ^ (6 + 8 / (d : ℝ)) ≤
        K₂ * (2 : ℝ) ^ (6 + 8 / (d : ℝ)) :=
    mul_le_mul_of_nonneg_right hK hpow_nonneg
  have hexp_nonneg : 0 ≤ (d : ℝ) / 4 := by
    positivity
  have hrpow :
      (K₁ * (2 : ℝ) ^ (6 + 8 / (d : ℝ))) ^ ((d : ℝ) / 4) ≤
        (K₂ * (2 : ℝ) ^ (6 + 8 / (d : ℝ))) ^ ((d : ℝ) / 4) := by
    exact Real.rpow_le_rpow (mul_nonneg hK₁_nonneg hpow_nonneg) harg_le hexp_nonneg
  have hbase_nonneg :
      0 ≤ (deGiorgiRecurrenceBase d) ^ (((d : ℝ) ^ 2) / 8) := by
    have hbase_pos : 0 < deGiorgiRecurrenceBase d := by
      rw [deGiorgiRecurrenceBase]
      positivity
    exact (Real.rpow_pos_of_pos hbase_pos _).le
  exact mul_le_mul_of_nonneg_right hrpow hbase_nonneg

omit [NeZero d] in
theorem C_DeGiorgiSmallness_mul_right
    {K t : ℝ} (hK : 0 ≤ K) (ht : 0 ≤ t) :
    CDeGiorgiSmallness d (K * t) =
      CDeGiorgiSmallness d K * t ^ ((d : ℝ) / 4) := by
  rw [CDeGiorgiSmallness, CDeGiorgiSmallness]
  have hpow_nonneg : 0 ≤ (2 : ℝ) ^ (6 + 8 / (d : ℝ)) := by
    positivity
  have hKt_nonneg : 0 ≤ K * (2 : ℝ) ^ (6 + 8 / (d : ℝ)) := by
    exact mul_nonneg hK hpow_nonneg
  calc
    (((K * t) * (2 : ℝ) ^ (6 + 8 / (d : ℝ))) ^ ((d : ℝ) / 4)) *
            (deGiorgiRecurrenceBase d) ^ (((d : ℝ) ^ 2) / 8)
            = (((K * (2 : ℝ) ^ (6 + 8 / (d : ℝ))) * t) ^ ((d : ℝ) / 4)) *
                (deGiorgiRecurrenceBase d) ^ (((d : ℝ) ^ 2) / 8) := by
            congr 1
            ring_nf
    _ = ((K * (2 : ℝ) ^ (6 + 8 / (d : ℝ))) ^ ((d : ℝ) / 4) *
            t ^ ((d : ℝ) / 4)) *
            (deGiorgiRecurrenceBase d) ^ (((d : ℝ) ^ 2) / 8) := by
            rw [Real.mul_rpow hKt_nonneg ht]
    _ = (((K * (2 : ℝ) ^ (6 + 8 / (d : ℝ))) ^ ((d : ℝ) / 4)) *
          (deGiorgiRecurrenceBase d) ^ (((d : ℝ) ^ 2) / 8)) *
          t ^ ((d : ℝ) / 4) := by
            ring

omit [NeZero d] in
/-- Positive-energy height threshold on the unit ball with the exact
De Giorgi smallness constant. -/
theorem deGiorgi_exact_height_threshold_on_unitBall
    {u : E → ℝ} {K : ℝ}
    (hK : 0 < K)
    (hI₀_pos :
      0 < ∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) :
    0 < CDeGiorgiSmallness d K *
      Real.sqrt (∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) := by
  exact mul_pos
    (C_DeGiorgiSmallness_pos (d := d) hK)
    (Real.sqrt_pos.2 hI₀_pos)

omit [NeZero d] in
private lemma setIntegral_ball_eq_of_zero_off_innerBall
    {f : E → ℝ} {x₀ : E} {r s : ℝ}
    (hrs : r < s)
    (_hf_int : IntegrableOn f (Metric.ball x₀ s) volume)
    (hzero :
      ∀ x ∈ Metric.ball x₀ s, x ∉ Metric.ball x₀ r → f x = 0) :
    ∫ x in Metric.ball x₀ s, f x ∂volume =
      ∫ x in Metric.ball x₀ r, f x ∂volume := by
  let Ω : Set E := Metric.ball x₀ s
  let B : Set E := Metric.ball x₀ r
  have hsub : B ⊆ Ω := Metric.ball_subset_ball (le_of_lt hrs)
  have hB_meas : MeasurableSet B := by
    simpa [B] using measurableSet_ball
  have h_eq :
      (fun x => f x) =ᵐ[volume.restrict Ω] B.indicator f := by
    refine (ae_restrict_iff' (μ := volume) isOpen_ball.measurableSet).2 ?_
    filter_upwards with x hxΩ
    by_cases hxB : x ∈ B
    · simp [B, hxB]
    · simp [B, hxB, hzero x hxΩ hxB]
  calc
    ∫ x in Ω, f x ∂volume = ∫ x, B.indicator f x ∂(volume.restrict Ω) := by
      exact integral_congr_ae h_eq
    _ = ∫ x in B, f x ∂(volume.restrict Ω) := by
      simpa using
        (integral_indicator (μ := volume.restrict Ω) (s := B) (f := f) hB_meas)
    _ = ∫ x in B, f x ∂volume := by
      rw [Measure.restrict_restrict_of_subset hsub]

/-- Dimension-only coefficient in the unit-ball De Giorgi iteration package.

It packages the assembly step from `IsSubsolution` to the concrete
De Giorgi recurrence data used by the closeout layer: a positive one-step
coefficient `K`, integrability of the truncated energies on the canonical balls,
and the nonlinear recurrence itself. -/
noncomputable def KDeGiorgiSubsolution
    (d : ℕ) [NeZero d]
    (A : EllipticCoeff d (Metric.ball (0 : AmbientSpace d) 1)) : ℝ :=
  (CGns d 2) ^ 2 * (8 * (ellipticityRatio A + 1) * (2 * (Mst : ℝ)) ^ 2) + 1

theorem K_DeGiorgi_subsolution_pos
    (A : EllipticCoeff d (Metric.ball (0 : E) 1)) :
    0 < KDeGiorgiSubsolution d A := by
  rw [KDeGiorgiSubsolution]
  have hnonneg :
      0 ≤ (CGns d 2) ^ 2 * (8 * (ellipticityRatio A + 1) * (2 * (Mst : ℝ)) ^ 2) := by
    have hratio_nonneg : 0 ≤ ellipticityRatio A + 1 := by
      linarith [A.ellipticityRatio_nonneg]
    have htmp_nonneg : 0 ≤ (ellipticityRatio A + 1) * (2 * (Mst : ℝ)) ^ 2 := by
      exact mul_nonneg hratio_nonneg (sq_nonneg _)
    have hfactor_nonneg : 0 ≤ 8 * (ellipticityRatio A + 1) * (2 * (Mst : ℝ)) ^ 2 := by
      have h8_nonneg : (0 : ℝ) ≤ 8 := by norm_num
      simpa [mul_assoc] using mul_nonneg h8_nonneg htmp_nonneg
    exact mul_nonneg (sq_nonneg _) hfactor_nonneg
  linarith

noncomputable def CDeGiorgiSubsolution
    (d : ℕ) [NeZero d]
    (A : EllipticCoeff d (Metric.ball (0 : AmbientSpace d) 1)) : ℝ :=
  CDeGiorgiSmallness d (KDeGiorgiSubsolution d A)

theorem C_DeGiorgi_subsolution_pos
    (A : EllipticCoeff d (Metric.ball (0 : E) 1)) :
    0 < CDeGiorgiSubsolution d A := by
  rw [CDeGiorgiSubsolution]
  exact C_DeGiorgiSmallness_pos (d := d) (K_DeGiorgi_subsolution_pos (d := d) A)

theorem deGiorgi_iteration_package_on_unitBall_of_subsolution
    (hd : 2 < (d : ℝ))
    (A : EllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hsub : IsSubsolution A u) :
    0 < KDeGiorgiSubsolution d A ∧
      ∀ {lamStar : ℝ}, 0 < lamStar →
        IntegrableOn (fun x => |positivePartSub u lamStar x| ^ 2)
          (Metric.ball (0 : E) (1 / 2 : ℝ)) volume ∧
        (∀ n,
          IntegrableOn (fun x => |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2)
            (Metric.ball (0 : E) (deGiorgiRadius n)) volume) ∧
        (∀ n,
          deGiorgiEnergySeq u (0 : E) lamStar (n + 1) ≤
            KDeGiorgiSubsolution d A /
              ((deGiorgiRadius n - deGiorgiRadius (n + 1)) ^ 2 *
                (deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n) ^ (4 / (d : ℝ))) *
              deGiorgiEnergySeq u (0 : E) lamStar n ^ (1 + 2 / (d : ℝ))) := by
  let hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1) :=
    DeGiorgi.MemW1p.someWitness (isSubsolution_memW1p hsub)
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E) 1)) := by
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  have happroxUnit :
      ∀ θ : ℝ,
        ∃ ψ : ℕ → E → ℝ,
          (∀ n, ContDiff ℝ 1 (ψ n)) ∧
          (∀ n, HasCompactSupport (ψ n)) ∧
          Tendsto
            (fun n =>
              eLpNorm (fun x => ψ n x - (u x - θ)) 2
                (volume.restrict (Metric.ball (0 : E) 1)))
            atTop (nhds 0) ∧
          (∀ i : Fin d,
            Tendsto
              (fun n =>
                eLpNorm
                  (fun x =>
                    (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hu1.weakGrad x i)
                  2 (volume.restrict (Metric.ball (0 : E) 1)))
              atTop (nhds 0)) := by
    intro θ
    let huShift : MemW1pWitness 2 (fun x => u x - θ) (Metric.ball (0 : E) 1) :=
      hu1.subConst isOpen_ball θ
    rcases exists_smooth_W12_approx_on_unitBall (d := d) huShift with
      ⟨ψ, hψ_smooth, hψ_compact, hψ_fun, hψ_grad⟩
    refine ⟨ψ, ?_, hψ_compact, hψ_fun, ?_⟩
    · intro n
      exact (hψ_smooth n).of_le (by norm_num)
    · intro i
      simpa [huShift] using hψ_grad i
  let Kraw : ℝ :=
    (CGns d 2) ^ 2 * (8 * (ellipticityRatio A + 1) * (2 * (Mst : ℝ)) ^ 2)
  let K : ℝ := KDeGiorgiSubsolution d A
  have hK_eq : K = Kraw + 1 := by
    dsimp [K, Kraw, KDeGiorgiSubsolution]
  have hKraw_nonneg : 0 ≤ Kraw := by
    dsimp [Kraw]
    have hratio_nonneg : 0 ≤ ellipticityRatio A + 1 := by
      linarith [A.ellipticityRatio_nonneg]
    have htmp_nonneg : 0 ≤ (ellipticityRatio A + 1) * (2 * (Mst : ℝ)) ^ 2 := by
      exact mul_nonneg hratio_nonneg (sq_nonneg _)
    have hfactor_nonneg : 0 ≤ 8 * (ellipticityRatio A + 1) * (2 * (Mst : ℝ)) ^ 2 := by
      have h8_nonneg : (0 : ℝ) ≤ 8 := by norm_num
      simpa [mul_assoc] using mul_nonneg h8_nonneg htmp_nonneg
    exact mul_nonneg (sq_nonneg _) hfactor_nonneg
  have hKraw_le_K : Kraw ≤ K := by
    rw [hK_eq]
    linarith
  have hK : 0 < K := by
    rw [hK_eq]
    linarith
  refine ⟨by simpa [K] using hK, ?_⟩
  intro lamStar hLamStar
  have hStarInt :
      IntegrableOn (fun x => |positivePartSub u lamStar x| ^ 2)
        (Metric.ball (0 : E) (1 / 2 : ℝ)) volume := by
    let hwStar1 : MemW1pWitness 2 (positivePartSub u lamStar) (Metric.ball (0 : E) 1) :=
      positivePartSubMemW1pWitnessOnBall (d := d) (x₀ := (0 : E)) (s := 1)
        zero_lt_one hu1 lamStar (happroxUnit lamStar)
    have hStarInt1 :
        IntegrableOn (fun x => |positivePartSub u lamStar x| ^ 2)
          (Metric.ball (0 : E) 1) volume := by
      change Integrable (fun x => |positivePartSub u lamStar x| ^ 2)
        (volume.restrict (Metric.ball (0 : E) 1))
      simpa [pow_two] using hwStar1.memLp.integrable_sq
    exact hStarInt1.mono_set (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have hAint :
      ∀ n,
        IntegrableOn (fun x => |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2)
          (Metric.ball (0 : E) (deGiorgiRadius n)) volume := by
    intro n
    let θ : ℝ := deGiorgiLevel lamStar n
    let hwθ1 : MemW1pWitness 2 (positivePartSub u θ) (Metric.ball (0 : E) 1) :=
      positivePartSubMemW1pWitnessOnBall (d := d) (x₀ := (0 : E)) (s := 1)
        zero_lt_one hu1 θ (happroxUnit θ)
    have hθInt1 :
        IntegrableOn (fun x => |positivePartSub u θ x| ^ 2)
          (Metric.ball (0 : E) 1) volume := by
      change Integrable (fun x => |positivePartSub u θ x| ^ 2)
        (volume.restrict (Metric.ball (0 : E) 1))
      simpa [θ, pow_two] using hwθ1.memLp.integrable_sq
    exact hθInt1.mono_set (Metric.ball_subset_ball (le_of_lt (deGiorgiRadius_lt_one n)))
  have hpre :
      ∀ n,
        deGiorgiEnergySeq u (0 : E) lamStar (n + 1) ≤
          K / ((deGiorgiRadius n - deGiorgiRadius (n + 1)) ^ 2 *
            (deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n) ^ (4 / (d : ℝ))) *
          deGiorgiEnergySeq u (0 : E) lamStar n ^ (1 + 2 / (d : ℝ)) := by
    intro n
    let r : ℝ := deGiorgiRadius (n + 1)
    let s : ℝ := deGiorgiRadius n
    let θ : ℝ := deGiorgiLevel lamStar n
    let lam : ℝ := deGiorgiLevel lamStar (n + 1)
    have hr : 0 < r := by
      dsimp [r]
      linarith [deGiorgiRadius_gt_half (n + 1)]
    have hs : 0 < s := by
      dsimp [s]
      linarith [deGiorgiRadius_gt_half n]
    have hrs : r < s := by
      have hgap : 0 < s - r := by
        dsimp [s, r]
        rw [deGiorgiRadius_gap]
        positivity
      linarith
    have hs_lt_one : s < 1 := by
      dsimp [s]
      exact deGiorgiRadius_lt_one n
    have hθl : θ < lam := by
      have hgap : 0 < lam - θ := by
        dsimp [lam, θ]
        rw [deGiorgiLevel_gap]
        positivity
      linarith
    have hsr_pos : 0 < s - r := sub_pos.mpr hrs
    let huS : MemW1pWitness 2 u (Metric.ball (0 : E) s) :=
      hu1.restrict isOpen_ball (Metric.ball_subset_ball (le_of_lt hs_lt_one))
    have happroxBallTheta :
        ∃ ψ : ℕ → E → ℝ,
          (∀ n, ContDiff ℝ 1 (ψ n)) ∧
          (∀ n, HasCompactSupport (ψ n)) ∧
          Tendsto
            (fun n =>
              eLpNorm (fun x => ψ n x - (u x - θ)) 2
                (volume.restrict (Metric.ball (0 : E) s)))
            atTop (nhds 0) ∧
          (∀ i : Fin d,
            Tendsto
              (fun n =>
                eLpNorm
                  (fun x =>
                    (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - huS.weakGrad x i)
                  2 (volume.restrict (Metric.ball (0 : E) s)))
              atTop (nhds 0)) := by
      rcases happroxUnit θ with ⟨ψ, hψ_smooth, hψ_compact, hψ_fun, hψ_grad⟩
      refine ⟨ψ, hψ_smooth, hψ_compact, ?_, ?_⟩
      · refine ENNReal.tendsto_nhds_zero.2 ?_
        intro ε hε
        filter_upwards [ENNReal.tendsto_nhds_zero.1 hψ_fun ε hε] with m hm
        exact le_trans
          (eLpNorm_mono_measure (fun x => ψ m x - (u x - θ))
            (Measure.restrict_mono_set volume
              (Metric.ball_subset_ball (le_of_lt hs_lt_one))))
          hm
      · intro i
        refine ENNReal.tendsto_nhds_zero.2 ?_
        intro ε hε
        filter_upwards [ENNReal.tendsto_nhds_zero.1 (hψ_grad i) ε hε] with m hm
        have hmono :
            eLpNorm
              (fun x =>
                (fderiv ℝ (ψ m) x) (EuclideanSpace.single i 1) - huS.weakGrad x i)
              2 (volume.restrict (Metric.ball (0 : E) s)) ≤
              eLpNorm
                (fun x =>
                  (fderiv ℝ (ψ m) x) (EuclideanSpace.single i 1) - hu1.weakGrad x i)
                2 (volume.restrict (Metric.ball (0 : E) 1)) := by
          simpa [huS, MemW1pWitness.restrict] using
            (eLpNorm_mono_measure
              (fun x =>
                (fderiv ℝ (ψ m) x) (EuclideanSpace.single i 1) - hu1.weakGrad x i)
              (Measure.restrict_mono_set volume
                (Metric.ball_subset_ball (le_of_lt hs_lt_one))))
        exact le_trans hmono hm
    let R : ℝ := (r + s) / 2
    have hR : r < R := by
      dsimp [R]
      linarith
    have hR_lt_s : R < s := by
      dsimp [R]
      linarith
    obtain ⟨ηCut, _⟩ := Cutoff.exists (d := d) (0 : E) (r := r) (R := R) hr hR
    let η : E → ℝ := ηCut.toFun
    let Cη : ℝ := 2 * (Mst : ℝ) * (s - r)⁻¹
    have hη : ContDiff ℝ (⊤ : ℕ∞) η := ηCut.smooth
    have hη_nonneg : ∀ x, 0 ≤ η x := ηCut.nonneg
    have hη_eq_one : ∀ x ∈ Metric.ball (0 : E) r, η x = 1 := ηCut.eq_one
    have hη_bound : ∀ x, |η x| ≤ 1 := by
      intro x
      rw [abs_of_nonneg (ηCut.nonneg x)]
      exact ηCut.le_one x
    have hη_sub_ball_s : tsupport η ⊆ Metric.ball (0 : E) s := by
      exact ηCut.support_subset.trans (Metric.closedBall_subset_ball hR_lt_s)
    have hη_sub_ball1 : tsupport η ⊆ Metric.ball (0 : E) 1 := by
      exact hη_sub_ball_s.trans (Metric.ball_subset_ball (le_of_lt hs_lt_one))
    have hCη : 0 ≤ Cη := by
      dsimp [Cη]
      positivity
    have hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη := by
      intro x
      have hmid :
          (((r + s) / 2 : ℝ) - r) = (s - r) / 2 := by
        ring
      have h_inv : ((((r + s) / 2 : ℝ) - r)⁻¹) = 2 * (s - r)⁻¹ := by
        rw [hmid]
        field_simp [hsr_pos.ne']
      calc
        ‖fderiv ℝ η x‖ ≤ ↑Mst * ((((r + s) / 2 : ℝ) - r)⁻¹) := by
          simpa [η, R] using ηCut.grad_bound x
        _ = 2 * (Mst : ℝ) * (s - r)⁻¹ := by
          rw [h_inv]
          ring
        _ = Cη := by
          rfl
    obtain ⟨hwηθ, hsob⟩ :=
      deGiorgi_cutoffSobolev_on_concentricBalls_of_posPartApprox
        (d := d) hd hs hr hrs huS happroxBallTheta hθl hη hη_nonneg
        hη_eq_one hη_bound hη_sub_ball_s
    let hwθ1 : MemW1pWitness 2 (positivePartSub u θ) (Metric.ball (0 : E) 1) :=
      positivePartSubMemW1pWitnessOnBall (d := d) (x₀ := (0 : E)) (s := 1)
        zero_lt_one hu1 θ (happroxUnit θ)
    let hwθs : MemW1pWitness 2 (positivePartSub u θ) (Metric.ball (0 : E) s) :=
      hwθ1.restrict isOpen_ball (Metric.ball_subset_ball (le_of_lt hs_lt_one))
    have hweighted_unit :
        ∫ x in Metric.ball (0 : E) 1, η x ^ 2 * ‖hwθ1.weakGrad x‖ ^ 2 ∂volume ≤
          4 * ellipticityRatio A *
            ∫ x in Metric.ball (0 : E) 1,
              ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u θ x| ^ 2 ∂volume := by
      simpa [hwθ1] using
        caccioppoli_weighted_on_ball_of_posPartApprox
          (d := d) (x₀ := (0 : E)) (s := 1) (u := u) (η := η) (Cη := Cη) (k := θ)
          A zero_lt_one hsub hu1 (happroxUnit θ) hη hη_nonneg hη_bound
          hCη hη_grad_bound hη_sub_ball1
    have hleft_int_unit :
        IntegrableOn (fun x => η x ^ 2 * ‖hwθ1.weakGrad x‖ ^ 2)
          (Metric.ball (0 : E) 1) volume := by
      have hgradSqInt :
          Integrable (fun x => ‖hwθ1.weakGrad x‖ ^ 2)
            (volume.restrict (Metric.ball (0 : E) 1)) := by
        simpa [pow_two] using hwθ1.weakGrad_norm_memLp.integrable_sq
      refine Integrable.mono' hgradSqInt ?_ ?_
      · exact
          (((hη.continuous.pow 2).aemeasurable).mul
            hgradSqInt.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      · filter_upwards with x
        have hηx_nonneg : 0 ≤ η x := hη_nonneg x
        have hηx_le_one : η x ≤ 1 := by
          simpa [abs_of_nonneg hηx_nonneg] using hη_bound x
        have hηx_sq_le_one : η x ^ 2 ≤ 1 := by
          nlinarith
        have hgw_nonneg : 0 ≤ ‖hwθ1.weakGrad x‖ ^ 2 := by positivity
        have hprod_nonneg : 0 ≤ η x ^ 2 * ‖hwθ1.weakGrad x‖ ^ 2 := by positivity
        have hle :
            η x ^ 2 * ‖hwθ1.weakGrad x‖ ^ 2 ≤ ‖hwθ1.weakGrad x‖ ^ 2 := by
          nlinarith
        simpa [Real.norm_eq_abs, abs_of_nonneg hprod_nonneg, abs_of_nonneg hgw_nonneg] using hle
    have hright_int_unit :
        IntegrableOn (fun x => ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u θ x| ^ 2)
          (Metric.ball (0 : E) 1) volume := by
      have hposSqInt :
          Integrable (fun x => |positivePartSub u θ x| ^ 2)
            (volume.restrict (Metric.ball (0 : E) 1)) := by
        simpa [pow_two] using hwθ1.memLp.integrable_sq
      refine Integrable.mono' (hposSqInt.const_mul (Cη ^ 2)) ?_ ?_
      · exact
          ((((hη.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).norm.pow
            2).aemeasurable).mul
            hposSqInt.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      · filter_upwards with x
        have hfd_sq_le : ‖fderiv ℝ η x‖ ^ 2 ≤ Cη ^ 2 := by
          exact sq_le_sq.mpr (by
            simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hCη] using hη_grad_bound x)
        have hpos_nonneg : 0 ≤ |positivePartSub u θ x| ^ 2 := by positivity
        have hterm_nonneg :
            0 ≤ ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u θ x| ^ 2 := by positivity
        have hle :
            ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u θ x| ^ 2 ≤
              Cη ^ 2 * |positivePartSub u θ x| ^ 2 :=
          mul_le_mul_of_nonneg_right hfd_sq_le hpos_nonneg
        simpa [Real.norm_eq_abs, abs_of_nonneg hterm_nonneg] using hle
    have hleft_eq :
        ∫ x in Metric.ball (0 : E) 1, η x ^ 2 * ‖hwθ1.weakGrad x‖ ^ 2 ∂volume =
          ∫ x in Metric.ball (0 : E) s, η x ^ 2 * ‖hwθs.weakGrad x‖ ^ 2 ∂volume := by
      calc
        ∫ x in Metric.ball (0 : E) 1, η x ^ 2 * ‖hwθ1.weakGrad x‖ ^ 2 ∂volume
            = ∫ x in Metric.ball (0 : E) s, η x ^ 2 * ‖hwθ1.weakGrad x‖ ^ 2 ∂volume := by
                refine setIntegral_ball_eq_of_zero_off_innerBall (x₀ := (0 : E)) hs_lt_one
                  hleft_int_unit ?_
                intro x hx1 hxs
                have hηx : η x = 0 := by
                  exact zero_outside_of_tsupport_subset
                    (Ω := Metric.ball (0 : E) s) hη_sub_ball_s hxs
                simp [hηx]
        _ = ∫ x in Metric.ball (0 : E) s, η x ^ 2 * ‖hwθs.weakGrad x‖ ^ 2 ∂volume := by
              rfl
    have hright_eq :
        ∫ x in Metric.ball (0 : E) 1, ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u θ x| ^ 2 ∂volume =
          ∫ x in Metric.ball (0 : E) s, ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u θ x| ^ 2
            ∂volume := by
      refine setIntegral_ball_eq_of_zero_off_innerBall (x₀ := (0 : E)) hs_lt_one
        hright_int_unit ?_
      intro x hx1 hxs
      have hfdv_zero : deGiorgiFderivVec η x = 0 := by
        ext i
        rw [deGiorgiFderivVec_apply]
        exact fderiv_apply_zero_outside_of_tsupport_subset
          (Ω := Metric.ball (0 : E) s) (hf := hη) hη_sub_ball_s hxs i
      have hfd_zero : ‖fderiv ℝ η x‖ = 0 := by
        rw [← deGiorgi_norm_fderivVec_eq_norm_fderiv (η := η) (x := x), hfdv_zero, norm_zero]
      simp [hfd_zero]
    have hweighted_small :
        ∫ x in Metric.ball (0 : E) s, η x ^ 2 * ‖hwθs.weakGrad x‖ ^ 2 ∂volume ≤
          4 * ellipticityRatio A *
            ∫ x in Metric.ball (0 : E) s,
              ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u θ x| ^ 2 ∂volume := by
      rw [← hleft_eq, ← hright_eq]
      exact hweighted_unit
    let Iθ : ℝ := deGiorgiEnergySeq u (0 : E) lamStar n
    let Ilam : ℝ := deGiorgiEnergySeq u (0 : E) lamStar (n + 1)
    let hwφ : MemW1pWitness 2 (deGiorgiCutoffTestGeneral η u θ) (Metric.ball (0 : E) s) :=
      deGiorgiCutoffTestWitnessWeighted
        isOpen_ball hwθs hη (by norm_num) hCη hη_bound hη_grad_bound
    have hgrad_bound_phi :
        ∫ x in Metric.ball (0 : E) s, ‖hwφ.weakGrad x‖ ^ 2 ∂volume ≤
          (8 * (ellipticityRatio A + 1) * Cη ^ 2) * Iθ := by
      simpa [Iθ, deGiorgiEnergySeq, hwφ, s, θ] using
        deGiorgi_cutoff_gradient_bound_of_weighted
          (x₀ := (0 : E)) (s := s) (u := u) (η := η) (k := θ)
          (Cη := Cη) (Cw := ellipticityRatio A)
          A.ellipticityRatio_nonneg hwθs hη hη_nonneg hη_bound hCη hη_grad_bound
          hweighted_small
    have hgrad_ae :
        hwηθ.weakGrad =ᵐ[volume.restrict (Metric.ball (0 : E) s)] hwφ.weakGrad :=
      MemW1pWitness.ae_eq isOpen_ball hwηθ hwφ
    have henergy :
        ∫ x in Metric.ball (0 : E) s, ‖hwηθ.weakGrad x‖ ^ 2 ∂volume ≤
          (8 * (ellipticityRatio A + 1) * Cη ^ 2) * Iθ := by
      have hgrad_eq :
          ∫ x in Metric.ball (0 : E) s, ‖hwηθ.weakGrad x‖ ^ 2 ∂volume =
            ∫ x in Metric.ball (0 : E) s, ‖hwφ.weakGrad x‖ ^ 2 ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [hgrad_ae] with x hx
        simp [hx]
      rw [hgrad_eq]
      exact hgrad_bound_phi
    have hθ_int :
        Integrable (fun x => |positivePartSub u θ x| ^ 2)
          (volume.restrict (Metric.ball (0 : E) s)) := by
      simpa [pow_two] using hwθs.memLp.integrable_sq
    have hIθ_nonneg : 0 ≤ Iθ := by
      dsimp [Iθ, deGiorgiEnergySeq]
      refine integral_nonneg ?_
      intro x
      positivity
    have hd_pos : 0 < (d : ℝ) := by
      linarith
    have hCenergy_nonneg : 0 ≤ 8 * (ellipticityRatio A + 1) * Cη ^ 2 := by
      exact mul_nonneg
        (mul_nonneg (by norm_num) (add_nonneg A.ellipticityRatio_nonneg zero_le_one))
        (sq_nonneg Cη)
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E) s)) := by
      rw [isFiniteMeasure_restrict]
      exact measure_ball_lt_top.ne
    have hpre_raw :
        Ilam ≤
          (CGns d 2) ^ 2 * (8 * (ellipticityRatio A + 1) * Cη ^ 2) *
            ((((lam - θ) ^ 2)⁻¹ * Iθ) ^ (2 / (d : ℝ))) * Iθ := by
      have hsob' :
          Ilam ≤
            (CGns d 2) ^ 2 *
              (∫ x in Metric.ball (0 : E) s, ‖hwηθ.weakGrad x‖ ^ 2 ∂volume) *
              ((volume.restrict (Metric.ball (0 : E) s)).real {x | lam < u x}) ^ (2 / (d : ℝ)) := by
        simpa [Ilam, deGiorgiEnergySeq, r, lam] using hsob
      exact
        deGiorgi_preiter_of_energy
          (μ := volume.restrict (Metric.ball (0 : E) s))
          (d := d) hd_pos (u := u) (θ := θ) (lam := lam)
          (Ilam := Ilam)
          (Iθ := Iθ)
          (G := ∫ x in Metric.ball (0 : E) s, ‖hwηθ.weakGrad x‖ ^ 2 ∂volume)
          (Csob := (CGns d 2) ^ 2)
          (Cenergy := 8 * (ellipticityRatio A + 1) * Cη ^ 2)
          hθl (sq_nonneg _) hCenergy_nonneg hIθ_nonneg hθ_int hsob'
          henergy (by simp [Iθ, deGiorgiEnergySeq, s, θ])
    have hgap_pos : 0 < lam - θ := sub_pos.mpr hθl
    have hCη_sq :
        Cη ^ 2 = (2 * (Mst : ℝ)) ^ 2 * (((s - r) ^ 2)⁻¹) := by
      dsimp [Cη]
      rw [mul_pow, inv_pow]
    have hpow_gap :
        ((((lam - θ) ^ 2)⁻¹) ^ (2 / (d : ℝ))) = (lam - θ) ^ (-(4 / (d : ℝ))) := by
      calc
        ((((lam - θ) ^ 2)⁻¹) ^ (2 / (d : ℝ)))
            = ((((lam - θ) ^ 2) ^ (-(1 : ℝ))) ^ (2 / (d : ℝ))) := by
                rw [Real.rpow_neg (by positivity), Real.rpow_one]
        _ = ((lam - θ) ^ 2) ^ ((-(1 : ℝ)) * (2 / (d : ℝ))) := by
              rw [← Real.rpow_mul (by positivity : 0 ≤ (lam - θ) ^ 2)]
        _ = ((lam - θ) ^ 2) ^ (-(2 / (d : ℝ))) := by
              congr 1
              ring
        _ = ((lam - θ) ^ (2 : ℝ)) ^ (-(2 / (d : ℝ))) := by
              congr 1
              exact (Real.rpow_natCast (lam - θ) 2).symm
        _ = (lam - θ) ^ (-(4 / (d : ℝ))) := by
              rw [← Real.rpow_mul hgap_pos.le]
              congr 1
              ring
    have hIθ_pow :
        Iθ ^ (2 / (d : ℝ)) * Iθ = Iθ ^ (1 + 2 / (d : ℝ)) := by
      by_cases hIθ_zero : Iθ = 0
      · have hexp1_pos : 0 < 2 / (d : ℝ) := by positivity
        have hexp2_pos : 0 < 1 + 2 / (d : ℝ) := by linarith
        simp [hIθ_zero, Real.zero_rpow hexp1_pos.ne', Real.zero_rpow hexp2_pos.ne']
      · have hIθ_pos : 0 < Iθ := lt_of_le_of_ne hIθ_nonneg (by simpa [eq_comm] using hIθ_zero)
        have hmul_one :
            Iθ ^ (2 / (d : ℝ)) * Iθ = Iθ ^ (2 / (d : ℝ)) * Iθ ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        calc
          Iθ ^ (2 / (d : ℝ)) * Iθ = Iθ ^ (2 / (d : ℝ)) * Iθ ^ (1 : ℝ) := hmul_one
          _ = Iθ ^ ((2 / (d : ℝ)) + 1) := by
            rw [← Real.rpow_add hIθ_pos]
          _ = Iθ ^ (1 + 2 / (d : ℝ)) := by
            congr 1
            ring
    have hcoeff_eq :
        (CGns d 2) ^ 2 * (8 * (ellipticityRatio A + 1) *
            ((2 * (Mst : ℝ)) ^ 2 * ((s - r) ^ 2)⁻¹)) *
            ((lam - θ) ^ (4 / (d : ℝ)))⁻¹ =
          Kraw * ((s - r) ^ 2 * (lam - θ) ^ (4 / (d : ℝ)))⁻¹ := by
      dsimp [Kraw]
      conv_rhs =>
        rw [_root_.mul_inv_rev]
        rw [mul_comm]
      ring
    have hrewrite :
        (CGns d 2) ^ 2 * (8 * (ellipticityRatio A + 1) * Cη ^ 2) *
            ((((lam - θ) ^ 2)⁻¹ * Iθ) ^ (2 / (d : ℝ))) * Iθ =
          Kraw / ((s - r) ^ 2 * (lam - θ) ^ (4 / (d : ℝ))) * Iθ ^ (1 + 2 / (d : ℝ)) := by
      rw [hCη_sq]
      rw [Real.mul_rpow (by positivity) hIθ_nonneg]
      rw [hpow_gap]
      have hstep :
          (CGns d 2) ^ 2 * (8 * (ellipticityRatio A + 1) *
            ((2 * (Mst : ℝ)) ^ 2 * (((s - r) ^ 2)⁻¹))) *
              ((lam - θ) ^ (-(4 / (d : ℝ))) * Iθ ^ (2 / (d : ℝ))) * Iθ =
            (CGns d 2) ^ 2 * (8 * (ellipticityRatio A + 1) *
              ((2 * (Mst : ℝ)) ^ 2 * (((s - r) ^ 2)⁻¹))) *
              (lam - θ) ^ (-(4 / (d : ℝ))) * (Iθ ^ (2 / (d : ℝ)) * Iθ) := by
        ring
      rw [hstep, hIθ_pow]
      rw [Real.rpow_neg hgap_pos.le, div_eq_mul_inv]
      have hcoeff_mul :
          ((CGns d 2) ^ 2 * (8 * (ellipticityRatio A + 1) *
              ((2 * (Mst : ℝ)) ^ 2 * ((s - r) ^ 2)⁻¹)) *
              ((lam - θ) ^ (4 / (d : ℝ)))⁻¹) *
              Iθ ^ (1 + 2 / (d : ℝ)) =
            (Kraw * ((s - r) ^ 2 * (lam - θ) ^ (4 / (d : ℝ)))⁻¹) *
              Iθ ^ (1 + 2 / (d : ℝ)) := by
        exact congrArg (fun t : ℝ => t * Iθ ^ (1 + 2 / (d : ℝ))) hcoeff_eq
      simpa [div_eq_mul_inv, mul_assoc] using hcoeff_mul
    have hIθ_pow_nonneg : 0 ≤ Iθ ^ (1 + 2 / (d : ℝ)) := by
      exact Real.rpow_nonneg hIθ_nonneg _
    have hden_pos : 0 < (s - r) ^ 2 * (lam - θ) ^ (4 / (d : ℝ)) := by
      have hpow_pos : 0 < (lam - θ) ^ (4 / (d : ℝ)) := by
        exact Real.rpow_pos_of_pos hgap_pos _
      positivity
    have hden_inv_nonneg : 0 ≤ ((s - r) ^ 2 * (lam - θ) ^ (4 / (d : ℝ)))⁻¹ := by
      exact inv_nonneg.mpr (le_of_lt hden_pos)
    calc
      deGiorgiEnergySeq u (0 : E) lamStar (n + 1) = Ilam := by
          rfl
      _ ≤ (CGns d 2) ^ 2 * (8 * (ellipticityRatio A + 1) * Cη ^ 2) *
            ((((lam - θ) ^ 2)⁻¹ * Iθ) ^ (2 / (d : ℝ))) * Iθ := hpre_raw
      _ = Kraw / ((s - r) ^ 2 * (lam - θ) ^ (4 / (d : ℝ))) * Iθ ^ (1 + 2 / (d : ℝ)) := hrewrite
      _ ≤ K / ((s - r) ^ 2 * (lam - θ) ^ (4 / (d : ℝ))) * Iθ ^ (1 + 2 / (d : ℝ)) := by
            let D : ℝ := ((s - r) ^ 2 * (lam - θ) ^ (4 / (d : ℝ)))⁻¹
            let P : ℝ := Iθ ^ (1 + 2 / (d : ℝ))
            have hD_nonneg : 0 ≤ D := by
              dsimp [D]
              exact hden_inv_nonneg
            have hP_nonneg : 0 ≤ P := by
              dsimp [P]
              exact hIθ_pow_nonneg
            have hKD : Kraw * D ≤ K * D :=
              mul_le_mul_of_nonneg_right hKraw_le_K hD_nonneg
            have hKDP : Kraw * D * P ≤ K * D * P :=
              mul_le_mul_of_nonneg_right hKD hP_nonneg
            simpa [D, P, div_eq_mul_inv, mul_assoc]
              using hKDP
      _ = K / ((deGiorgiRadius n - deGiorgiRadius (n + 1)) ^ 2 *
            (deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n) ^ (4 / (d : ℝ))) *
            deGiorgiEnergySeq u (0 : E) lamStar n ^ (1 + 2 / (d : ℝ)) := by
            simp [Iθ, deGiorgiEnergySeq, r, s, θ, lam]
  exact ⟨hStarInt, hAint, hpre⟩

theorem deGiorgi_initial_energy_small_of_height_bound
    {K lamStar I₀ : ℝ}
    (hK : 0 < K) (hLamStar : 0 < lamStar)
    (hI₀_nonneg : 0 ≤ I₀)
    (hheight :
      CDeGiorgiSmallness d K * Real.sqrt I₀ ≤ lamStar) :
    I₀ ≤
      (deGiorgiRecurrenceCoeff d K lamStar) ^ (-(1 : ℝ) / (2 / (d : ℝ))) *
        (deGiorgiRecurrenceBase d) ^ (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2) := by
  have hd_pos : 0 < (d : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hd_ne : (d : ℝ) ≠ 0 := by linarith
  let A : ℝ := K * (2 : ℝ) ^ (6 + 8 / (d : ℝ))
  let B : ℝ := deGiorgiRecurrenceBase d
  have hA_pos : 0 < A := by
    dsimp [A]
    positivity
  have hB_pos : 0 < B := by
    dsimp [B, deGiorgiRecurrenceBase]
    positivity
  have hSmall_pos : 0 < CDeGiorgiSmallness d K := by
    rw [CDeGiorgiSmallness]
    exact mul_pos (Real.rpow_pos_of_pos hA_pos _) (Real.rpow_pos_of_pos hB_pos _)
  have hSmall_nonneg : 0 ≤ CDeGiorgiSmallness d K := by
    exact hSmall_pos.le
  have hheight_sq :
      (CDeGiorgiSmallness d K * Real.sqrt I₀) ^ 2 ≤ lamStar ^ 2 := by
    exact sq_le_sq' (by nlinarith [hLamStar.le, hSmall_nonneg, Real.sqrt_nonneg I₀]) hheight
  have hsq :
      (CDeGiorgiSmallness d K) ^ 2 * I₀ ≤ lamStar ^ 2 := by
    nlinarith [hheight_sq, Real.sq_sqrt hI₀_nonneg]
  have hE1 : (-(1 : ℝ) / (2 / (d : ℝ))) = -((d : ℝ) / 2) := by
    field_simp [hd_ne]
  have hE2 : (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2) = -(((d : ℝ) ^ 2) / 4) := by
    field_simp [hd_ne]
    ring_nf
  have hAsq :
      A ^ ((d : ℝ) / 4) * A ^ ((d : ℝ) / 4) = A ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_add hA_pos]
    congr 1
    ring
  have hBsq :
      B ^ (((d : ℝ) ^ 2) / 8) * B ^ (((d : ℝ) ^ 2) / 8) = B ^ (((d : ℝ) ^ 2) / 4) := by
    rw [← Real.rpow_add hB_pos]
    congr 1
    ring
  have hcoeff :
      (A * lamStar ^ (-(4 / (d : ℝ)))) ^ (-((d : ℝ) / 2)) =
        A ^ (-((d : ℝ) / 2)) * (lamStar ^ (-(4 / (d : ℝ)))) ^ (-((d : ℝ) / 2)) := by
    rw [Real.mul_rpow hA_pos.le (by positivity)]
  have hlam :
      (lamStar ^ (-(4 / (d : ℝ)))) ^ (-((d : ℝ) / 2)) = lamStar ^ (2 : ℝ) := by
    rw [← Real.rpow_mul hLamStar.le]
    congr 1
    field_simp [hd_ne]
    ring_nf
  have hA_cancel :
      A ^ ((d : ℝ) / 2) * A ^ (-((d : ℝ) / 2)) = 1 := by
    rw [← Real.rpow_add hA_pos]
    rw [show (d : ℝ) / 2 + -((d : ℝ) / 2) = 0 by ring, Real.rpow_zero]
  have hB_cancel :
      B ^ (((d : ℝ) ^ 2) / 4) * B ^ (-(((d : ℝ) ^ 2) / 4)) = 1 := by
    rw [← Real.rpow_add hB_pos]
    rw [show ((d : ℝ) ^ 2) / 4 + -(((d : ℝ) ^ 2) / 4) = 0 by ring, Real.rpow_zero]
  have hthreshold :
      (CDeGiorgiSmallness d K) ^ 2 *
          ((deGiorgiRecurrenceCoeff d K lamStar) ^ (-(1 : ℝ) / (2 / (d : ℝ))) *
            (deGiorgiRecurrenceBase d) ^ (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2)) =
        lamStar ^ 2 := by
    rw [CDeGiorgiSmallness, deGiorgiRecurrenceCoeff, hE1, hE2]
    change (A ^ ((d : ℝ) / 4) * B ^ (((d : ℝ) ^ 2) / 8)) ^ 2 *
          ((A * lamStar ^ (-(4 / (d : ℝ)))) ^ (-((d : ℝ) / 2)) *
            B ^ (-(((d : ℝ) ^ 2) / 4))) =
        lamStar ^ 2
    rw [pow_two, hcoeff, hlam]
    calc
      (A ^ ((d : ℝ) / 4) * B ^ (((d : ℝ) ^ 2) / 8)) *
            (A ^ ((d : ℝ) / 4) * B ^ (((d : ℝ) ^ 2) / 8)) *
          (A ^ (-((d : ℝ) / 2)) * lamStar ^ (2 : ℝ) * B ^ (-(((d : ℝ) ^ 2) / 4)))
          =
            (A ^ ((d : ℝ) / 4) * A ^ ((d : ℝ) / 4)) *
              (B ^ (((d : ℝ) ^ 2) / 8) * B ^ (((d : ℝ) ^ 2) / 8)) *
              (A ^ (-((d : ℝ) / 2)) * lamStar ^ (2 : ℝ) * B ^ (-(((d : ℝ) ^ 2) / 4))) := by
            ring
      _ =
            A ^ ((d : ℝ) / 2) * B ^ (((d : ℝ) ^ 2) / 4) *
              (A ^ (-((d : ℝ) / 2)) * lamStar ^ (2 : ℝ) * B ^ (-(((d : ℝ) ^ 2) / 4))) := by
            rw [hAsq, hBsq]
      _ =
            (A ^ ((d : ℝ) / 2) * A ^ (-((d : ℝ) / 2))) *
              (B ^ (((d : ℝ) ^ 2) / 4) * B ^ (-(((d : ℝ) ^ 2) / 4))) *
              lamStar ^ (2 : ℝ) := by
            ring
      _ = lamStar ^ 2 := by
            rw [hA_cancel, hB_cancel]
            simp
  have hgoal_mul :
      (CDeGiorgiSmallness d K) ^ 2 * I₀ ≤
        (CDeGiorgiSmallness d K) ^ 2 *
          ((deGiorgiRecurrenceCoeff d K lamStar) ^ (-(1 : ℝ) / (2 / (d : ℝ))) *
            (deGiorgiRecurrenceBase d) ^ (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2)) := by
    calc
      (CDeGiorgiSmallness d K) ^ 2 * I₀ ≤ lamStar ^ 2 := hsq
      _ = (CDeGiorgiSmallness d K) ^ 2 *
            ((deGiorgiRecurrenceCoeff d K lamStar) ^ (-(1 : ℝ) / (2 / (d : ℝ))) *
              (deGiorgiRecurrenceBase d) ^ (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2)) := by
            symm
            exact hthreshold
  have hSmall_sq_pos : 0 < (CDeGiorgiSmallness d K) ^ 2 := by
    positivity
  exact le_of_mul_le_mul_left hgoal_mul hSmall_sq_pos

/-- Quantitative constant for the final De Giorgi `L² → L∞` theorem.

The current choice is a simple global normalization compatible with the
preceding pre-iteration bounds and height-threshold lemma. -/
noncomputable def CDeGiorgi (d : ℕ) [NeZero d] : ℝ :=
  (CGns d 2) ^ 2

omit [NeZero d] in
/-- Small-data De Giorgi endpoint: if the canonical De Giorgi energy sequence
tends to zero, then the final truncation vanishes almost everywhere on the
half-ball. This is the formally correct endpoint available from the current
Chapter 05 infrastructure before any representative/continuity upgrade. -/
theorem linfty_subsolution_DeGiorgi_ae_zero_of_smallness
    {u : E → ℝ} {x₀ : E} {K lamStar : ℝ}
    (hd : 2 < (d : ℝ))
    (hK : 0 < K) (hLamStar : 0 < lamStar)
    (hStarInt :
      IntegrableOn (fun x => |positivePartSub u lamStar x| ^ 2)
        (Metric.ball x₀ (1 / 2 : ℝ)) volume)
    (hAint :
      ∀ n,
        IntegrableOn (fun x => |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2)
          (Metric.ball x₀ (deGiorgiRadius n)) volume)
    (hpre :
      ∀ n,
        deGiorgiEnergySeq u x₀ lamStar (n + 1) ≤
          K / ((deGiorgiRadius n - deGiorgiRadius (n + 1)) ^ 2 *
            (deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n) ^ (4 / (d : ℝ))) *
          deGiorgiEnergySeq u x₀ lamStar n ^ (1 + 2 / (d : ℝ)))
    (hsmall :
      deGiorgiEnergySeq u x₀ lamStar 0 ≤
        (deGiorgiRecurrenceCoeff d K lamStar) ^ (-(1 : ℝ) / (2 / (d : ℝ))) *
          (deGiorgiRecurrenceBase d) ^ (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2)) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (1 / 2 : ℝ))),
      positivePartSub u lamStar x = 0 := by
  have hA_nonneg : ∀ n, 0 ≤ deGiorgiEnergySeq u x₀ lamStar n := by
    intro n
    simp only [deGiorgiEnergySeq]
    refine integral_nonneg ?_
    intro x
    positivity
  have hvanish :
      Tendsto (deGiorgiEnergySeq u x₀ lamStar) atTop (nhds 0) :=
    deGiorgi_preiter_vanishing hd hK hLamStar hA_nonneg hpre hsmall
  exact ae_eq_zero_of_forall_setIntegral_sq_le_of_tendsto_zero hStarInt
    (integral_sq_halfBall_le_deGiorgiEnergySeq hLamStar hStarInt hAint) hvanish

omit [NeZero d] in
/-- A.e. `L∞` bound on the half-ball in the small-data De Giorgi regime. -/
theorem linfty_subsolution_DeGiorgi_ae_of_smallness
    {u : E → ℝ} {x₀ : E} {K lamStar : ℝ}
    (hd : 2 < (d : ℝ))
    (hK : 0 < K) (hLamStar : 0 < lamStar)
    (hStarInt :
      IntegrableOn (fun x => |positivePartSub u lamStar x| ^ 2)
        (Metric.ball x₀ (1 / 2 : ℝ)) volume)
    (hAint :
      ∀ n,
        IntegrableOn (fun x => |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2)
          (Metric.ball x₀ (deGiorgiRadius n)) volume)
    (hpre :
      ∀ n,
        deGiorgiEnergySeq u x₀ lamStar (n + 1) ≤
          K / ((deGiorgiRadius n - deGiorgiRadius (n + 1)) ^ 2 *
            (deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n) ^ (4 / (d : ℝ))) *
          deGiorgiEnergySeq u x₀ lamStar n ^ (1 + 2 / (d : ℝ)))
    (hsmall :
      deGiorgiEnergySeq u x₀ lamStar 0 ≤
        (deGiorgiRecurrenceCoeff d K lamStar) ^ (-(1 : ℝ) / (2 / (d : ℝ))) *
          (deGiorgiRecurrenceBase d) ^ (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2)) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (1 / 2 : ℝ))),
      max (u x) 0 ≤ lamStar := by
  filter_upwards
    [linfty_subsolution_DeGiorgi_ae_zero_of_smallness
      hd hK hLamStar hStarInt hAint hpre hsmall] with x hx
  have hux : u x ≤ lamStar := le_of_positivePartSub_eq_zero hx
  exact max_le_iff.mpr ⟨hux, hLamStar.le⟩

omit [NeZero d] in
/-- Unit-ball smallness packaging for the De Giorgi endpoint.

This is the direct successor to the raw `hsmall`-based theorem: instead of
assuming a bound on the abstract initial De Giorgi energy `A₀`, it is enough to
assume the same recurrence threshold for the concrete unit-ball quantity
`∫_{B₁} (u₊)^2`. The radius/level bookkeeping then supplies the `A₀` bound
automatically. -/
theorem linfty_subsolution_DeGiorgi_ae_of_unitBall_initial_energy_smallness
    {u : E → ℝ} {x₀ : E} {K lamStar : ℝ}
    (hd : 2 < (d : ℝ))
    (hK : 0 < K) (hLamStar : 0 < lamStar)
    (hposInt :
      IntegrableOn (fun x => |max (u x) 0| ^ 2)
        (Metric.ball x₀ 1) volume)
    (hStarInt :
      IntegrableOn (fun x => |positivePartSub u lamStar x| ^ 2)
        (Metric.ball x₀ (1 / 2 : ℝ)) volume)
    (hAint :
      ∀ n,
        IntegrableOn (fun x => |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2)
          (Metric.ball x₀ (deGiorgiRadius n)) volume)
    (hpre :
      ∀ n,
        deGiorgiEnergySeq u x₀ lamStar (n + 1) ≤
          K / ((deGiorgiRadius n - deGiorgiRadius (n + 1)) ^ 2 *
            (deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n) ^ (4 / (d : ℝ))) *
          deGiorgiEnergySeq u x₀ lamStar n ^ (1 + 2 / (d : ℝ)))
    (hsmall0 :
      ∫ x in Metric.ball x₀ 1, |max (u x) 0| ^ 2 ∂volume ≤
        (deGiorgiRecurrenceCoeff d K lamStar) ^ (-(1 : ℝ) / (2 / (d : ℝ))) *
          (deGiorgiRecurrenceBase d) ^ (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2)) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (1 / 2 : ℝ))),
      max (u x) 0 ≤ lamStar := by
  have hsmall :
      deGiorgiEnergySeq u x₀ lamStar 0 ≤
        (deGiorgiRecurrenceCoeff d K lamStar) ^ (-(1 : ℝ) / (2 / (d : ℝ))) *
          (deGiorgiRecurrenceBase d) ^ (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2) := by
    exact
      (deGiorgiEnergySeq_zero_le_integral_sq_posPartZero_on_unitBall hLamStar (hAint 0)
        hposInt).trans
        hsmall0
  exact linfty_subsolution_DeGiorgi_ae_of_smallness
    hd hK hLamStar hStarInt hAint hpre hsmall

/-- Height-threshold version of the De Giorgi endpoint.

Once the PDE-facing one-step estimate is supplied, a lower bound for `lamStar`
of the form `C(d,K) * sqrt(∫_{B₁} (u₊)^2)` yields the a.e. half-ball `L∞`
bound. -/
theorem linfty_subsolution_DeGiorgi_ae_of_unitBall_height_bound
    {u : E → ℝ} {x₀ : E} {K lamStar : ℝ}
    (hd : 2 < (d : ℝ))
    (hK : 0 < K) (hLamStar : 0 < lamStar)
    (hposInt :
      IntegrableOn (fun x => |max (u x) 0| ^ 2)
        (Metric.ball x₀ 1) volume)
    (hStarInt :
      IntegrableOn (fun x => |positivePartSub u lamStar x| ^ 2)
        (Metric.ball x₀ (1 / 2 : ℝ)) volume)
    (hAint :
      ∀ n,
        IntegrableOn (fun x => |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2)
          (Metric.ball x₀ (deGiorgiRadius n)) volume)
    (hpre :
      ∀ n,
        deGiorgiEnergySeq u x₀ lamStar (n + 1) ≤
          K / ((deGiorgiRadius n - deGiorgiRadius (n + 1)) ^ 2 *
            (deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n) ^ (4 / (d : ℝ))) *
          deGiorgiEnergySeq u x₀ lamStar n ^ (1 + 2 / (d : ℝ)))
    (hheight :
      CDeGiorgiSmallness d K *
        Real.sqrt (∫ x in Metric.ball x₀ 1, |max (u x) 0| ^ 2 ∂volume) ≤
          lamStar) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (1 / 2 : ℝ))),
      max (u x) 0 ≤ lamStar := by
  have hI₀_nonneg :
      0 ≤ ∫ x in Metric.ball x₀ 1, |max (u x) 0| ^ 2 ∂volume := by
    refine integral_nonneg ?_
    intro x
    positivity
  have hsmall0 :
      ∫ x in Metric.ball x₀ 1, |max (u x) 0| ^ 2 ∂volume ≤
        (deGiorgiRecurrenceCoeff d K lamStar) ^ (-(1 : ℝ) / (2 / (d : ℝ))) *
          (deGiorgiRecurrenceBase d) ^ (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2) :=
    deGiorgi_initial_energy_small_of_height_bound hK hLamStar hI₀_nonneg hheight
  exact linfty_subsolution_DeGiorgi_ae_of_unitBall_initial_energy_smallness
    hd hK hLamStar hposInt hStarInt hAint hpre hsmall0

/-- De Giorgi `L∞` bound for subsolutions on the unit ball.

The positive part is bounded almost everywhere on the half-ball by an explicit
coefficient-dependent constant times the `L²` size of `u₊` on `B₁`. The result
is stated as an a.e. bound rather than a pointwise supremum bound, since the
representative/continuity upgrade comes later in the theory. -/
theorem linfty_subsolution_DeGiorgi
    (hd : 2 < (d : ℝ))
    (A : EllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hsub : IsSubsolution A u)
    (hposInt :
      IntegrableOn (fun x => |max (u x) 0| ^ 2)
        (Metric.ball (0 : E) 1) volume) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))),
      max (u x) 0 ≤
        CDeGiorgiSubsolution d A *
          Real.sqrt (∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) := by
  let I₀ : ℝ := ∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume
  have hI₀_nonneg : 0 ≤ I₀ := by
    dsimp [I₀]
    refine integral_nonneg ?_
    intro x
    positivity
  obtain ⟨hK, hiter⟩ :=
    deGiorgi_iteration_package_on_unitBall_of_subsolution (d := d) hd A hsub
  by_cases hI₀_zero : I₀ = 0
  · have hposInt_half :
        IntegrableOn (fun x => |max (u x) 0| ^ 2)
          (Metric.ball (0 : E) (1 / 2 : ℝ)) volume :=
      hposInt.mono_set (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))
    have hnonneg : ∀ x, 0 ≤ |max (u x) 0| ^ 2 := by
      intro x
      positivity
    have hbound_half :
        ∀ n : ℕ,
          ∫ x in Metric.ball (0 : E) (1 / 2 : ℝ), |max (u x) 0| ^ 2 ∂volume ≤ (0 : ℝ) := by
      intro n
      calc
        ∫ x in Metric.ball (0 : E) (1 / 2 : ℝ), |max (u x) 0| ^ 2 ∂volume
            ≤ ∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume := by
                exact setIntegral_mono_set hposInt (ae_of_all _ hnonneg)
                  (ae_of_all _ (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1)))
        _ = 0 := by
              simpa [I₀] using hI₀_zero
    have hzero_ae :
        ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))), max (u x) 0 = 0 := by
      refine ae_eq_zero_of_forall_setIntegral_sq_le_of_tendsto_zero hposInt_half hbound_half ?_
      exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))
    filter_upwards [hzero_ae] with x hx
    have hrhs_zero :
        CDeGiorgiSubsolution d A * Real.sqrt I₀ = 0 := by
      simp [I₀, hI₀_zero]
    rw [hrhs_zero]
    simp [hx]
  · have hI₀_pos : 0 < I₀ := lt_of_le_of_ne hI₀_nonneg (by simpa [eq_comm] using hI₀_zero)
    let lamStar : ℝ := CDeGiorgiSubsolution d A * Real.sqrt I₀
    have hLamStar : 0 < lamStar := by
      dsimp [lamStar, I₀]
      exact deGiorgi_exact_height_threshold_on_unitBall
        (d := d) (K := KDeGiorgiSubsolution d A) hK hI₀_pos
    obtain ⟨hStarInt, htail⟩ := hiter hLamStar
    obtain ⟨hAint, hpre⟩ := htail
    simpa [lamStar, I₀] using
      (linfty_subsolution_DeGiorgi_ae_of_unitBall_height_bound
        (d := d) (u := u) (x₀ := (0 : E)) (K := KDeGiorgiSubsolution d A)
        (lamStar := lamStar) hd hK hLamStar hposInt hStarInt hAint hpre
        (by simp [lamStar, I₀, CDeGiorgiSubsolution]))

/-- Existence of a threshold realizing the De Giorgi `L∞` estimate. -/
theorem linfty_subsolution_DeGiorgi_exists_threshold
    (hd : 2 < (d : ℝ))
    (A : EllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hsub : IsSubsolution A u)
    (hposInt :
      IntegrableOn (fun x => |max (u x) 0| ^ 2)
        (Metric.ball (0 : E) 1) volume) :
    ∃ lamStar : ℝ,
      0 < lamStar ∧
      CDeGiorgiSubsolution d A *
        Real.sqrt (∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) ≤
          lamStar ∧
      ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))),
        max (u x) 0 ≤ lamStar := by
  let I₀ : ℝ := ∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume
  have hI₀_nonneg : 0 ≤ I₀ := by
    dsimp [I₀]
    refine integral_nonneg ?_
    intro x
    positivity
  have hbound := linfty_subsolution_DeGiorgi (d := d) hd A hsub hposInt
  by_cases hI₀_zero : I₀ = 0
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · have hsmall_zero :
          CDeGiorgiSubsolution d A * Real.sqrt I₀ = 0 := by
        simp [I₀, hI₀_zero]
      rw [hsmall_zero]
      norm_num
    · filter_upwards [hbound] with x hx
      have hsqrt_zero :
          Real.sqrt (∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) = 0 := by
        rw [show (∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) = I₀ by rfl, hI₀_zero]
        simp
      have hsmall_zero' :
          CDeGiorgiSubsolution d A *
              Real.sqrt (∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) = 0 := by
        rw [hsqrt_zero]
        ring
      have hx_pair :
          u x ≤
              CDeGiorgiSubsolution d A *
                Real.sqrt (∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) ∧
            0 ≤
              CDeGiorgiSubsolution d A *
                Real.sqrt (∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) := by
        simpa using hx
      rw [hsmall_zero'] at hx_pair
      have hx_zero : max (u x) 0 ≤ 0 := by
        exact max_le_iff.mpr ⟨hx_pair.1, le_rfl⟩
      linarith
  · let lamStar : ℝ := CDeGiorgiSubsolution d A * Real.sqrt I₀
    have hLamStar : 0 < lamStar := by
      have hI₀_pos : 0 < I₀ := lt_of_le_of_ne hI₀_nonneg (by simpa [eq_comm] using hI₀_zero)
      dsimp [lamStar, I₀]
      exact deGiorgi_exact_height_threshold_on_unitBall
        (d := d) (K := KDeGiorgiSubsolution d A)
        (K_DeGiorgi_subsolution_pos (d := d) A) hI₀_pos
    refine ⟨lamStar, hLamStar, le_rfl, ?_⟩
    simpa [lamStar, I₀] using hbound

noncomputable def KDeGiorgiSubsolutionNormalized
    (d : ℕ) [NeZero d] : ℝ :=
  2 * (CGns d 2) ^ 2 * (8 * (2 * (Mst : ℝ)) ^ 2) + 1

theorem K_DeGiorgi_subsolution_normalized_pos :
    0 < KDeGiorgiSubsolutionNormalized d := by
  rw [KDeGiorgiSubsolutionNormalized]
  positivity

noncomputable def CDeGiorgiSubsolutionNormalized
    (d : ℕ) [NeZero d] : ℝ :=
  CDeGiorgiSmallness d (KDeGiorgiSubsolutionNormalized d)

theorem C_DeGiorgi_subsolution_le_normalized
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1)) :
    CDeGiorgiSubsolution d A.1 ≤
      CDeGiorgiSubsolutionNormalized d * A.1.Λ ^ ((d : ℝ) / 4) := by
  let c : ℝ := (CGns d 2) ^ 2 * (8 * (2 * (Mst : ℝ)) ^ 2)
  have hc_nonneg : 0 ≤ c := by
    dsimp [c]
    positivity
  have hΛ_ge_one : 1 ≤ A.1.Λ := by
    simpa [A.2] using A.1.hΛ
  have hratio_eq : ellipticityRatio A.1 = A.1.Λ := by
    exact NormalizedEllipticCoeff.ellipticityRatio_eq_Λ (A := A)
  have hK_formula :
      KDeGiorgiSubsolution d A.1 = c * (A.1.Λ + 1) + 1 := by
    rw [KDeGiorgiSubsolution, hratio_eq]
    dsimp [c]
    ring
  have hK0_formula :
      KDeGiorgiSubsolutionNormalized d = 2 * c + 1 := by
    rw [KDeGiorgiSubsolutionNormalized]
    dsimp [c]
    ring
  have hK_le :
      KDeGiorgiSubsolution d A.1 ≤
        KDeGiorgiSubsolutionNormalized d * A.1.Λ := by
    rw [hK_formula, hK0_formula]
    nlinarith
  have hmono :
      CDeGiorgiSubsolution d A.1 ≤
        CDeGiorgiSmallness d (KDeGiorgiSubsolutionNormalized d * A.1.Λ) := by
    rw [CDeGiorgiSubsolution]
    exact C_DeGiorgiSmallness_mono (d := d)
      (K_DeGiorgi_subsolution_pos (d := d) A.1).le hK_le
  calc
    CDeGiorgiSubsolution d A.1 ≤
        CDeGiorgiSmallness d (KDeGiorgiSubsolutionNormalized d * A.1.Λ) := hmono
    _ = CDeGiorgiSubsolutionNormalized d * A.1.Λ ^ ((d : ℝ) / 4) := by
        rw [CDeGiorgiSubsolutionNormalized]
        exact C_DeGiorgiSmallness_mul_right (d := d)
          (K_DeGiorgi_subsolution_normalized_pos (d := d)).le A.1.Λ_nonneg

/-- Normalized-coefficient De Giorgi `L∞` bound with the explicit scaling
`C(d) * Λ^(d/4)` on the unit ball. -/
theorem linfty_subsolution_DeGiorgi_normalized
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hsub : IsSubsolution A.1 u)
    (hposInt :
      IntegrableOn (fun x => |max (u x) 0| ^ 2)
        (Metric.ball (0 : E) 1) volume) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))),
      max (u x) 0 ≤
        CDeGiorgiSubsolutionNormalized d *
          A.1.Λ ^ ((d : ℝ) / 4) *
          Real.sqrt (∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) := by
  let I₀ : ℝ := ∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume
  have hsqrt_nonneg : 0 ≤ Real.sqrt I₀ := Real.sqrt_nonneg I₀
  have hconst :
      CDeGiorgiSubsolution d A.1 * Real.sqrt I₀ ≤
        CDeGiorgiSubsolutionNormalized d *
          A.1.Λ ^ ((d : ℝ) / 4) * Real.sqrt I₀ :=
    mul_le_mul_of_nonneg_right
      (C_DeGiorgi_subsolution_le_normalized (d := d) A) hsqrt_nonneg
  filter_upwards [linfty_subsolution_DeGiorgi (d := d) hd A.1 hsub hposInt] with x hx
  exact le_trans hx hconst

end LinftyAssembly

end DeGiorgi
end
end
-- ====== end DifferentialGeometry/External/DeGiorgi/DeGiorgiIteration/Linfty.lean ======

-- ====== begin DifferentialGeometry/External/DeGiorgi/DeGiorgiIteration.lean ======
section


/-!
# Chapter 05: De Giorgi Theory

This module re-exports the cutoff-admissibility, energy, pre-iteration,
recurrence, and `L^∞` layers of the De Giorgi iteration argument.
-/
end
-- ====== end DifferentialGeometry/External/DeGiorgi/DeGiorgiIteration.lean ======

-- ====== begin DifferentialGeometry/External/DeGiorgi/MoserIteration/Constants.lean ======
section


/-!
# Moser Iteration Constants

This module contains the anchor constants for the Chapter 06 Moser iteration.
-/

noncomputable section

open MeasureTheory

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

/-- The anchor constant coming from the normalized De Giorgi `L² → L∞` bound. -/
noncomputable def CMoserAnchor (d : ℕ) [NeZero d] : ℝ :=
  max 1
    (max ((CDeGiorgiSubsolutionNormalized d) ^ 2)
      (8 * (Mst : ℝ) ^ 2 * (CGns d 2) ^ 2))

/-- The geometric decay ratio `q = (d-2)/d` used in the Moser iteration. -/
noncomputable def moserDecayRatio (d : ℕ) [hNeZero : NeZero d] : ℝ := by
  let _ := hNeZero
  exact ((d : ℝ) - 2) / (d : ℝ)

/-- Dimension-only constant `C(d)` for the basic Moser `L^p → L∞` estimate.

It is chosen large enough to absorb both the existing `p = 2` De Giorgi anchor
and the purely geometric product appearing in the exact Moser iteration. -/
noncomputable def CMoser (d : ℕ) [NeZero d] : ℝ :=
  let base := CMoserAnchor d
  if _hd : 2 < (d : ℝ) then
    max base
      (((32 : ℝ) * base) ^ ((d : ℝ) / 2) *
        4 ^ (∑' n : ℕ, (n : ℝ) * moserDecayRatio d ^ n))
  else
    base

theorem one_le_C_MoserAnchor : 1 ≤ CMoserAnchor d := by
  simp [CMoserAnchor]

theorem C_DeGiorgi_subsolution_normalized_sq_le_C_MoserAnchor :
    (CDeGiorgiSubsolutionNormalized d) ^ 2 ≤ CMoserAnchor d := by
  simp [CMoserAnchor]

theorem cutoff_sobolev_anchor_le_C_MoserAnchor :
    8 * (Mst : ℝ) ^ 2 * (CGns d 2) ^ 2 ≤ CMoserAnchor d := by
  simp [CMoserAnchor]

theorem C_MoserAnchor_le_C_Moser :
    CMoserAnchor d ≤ CMoser d := by
  by_cases hd : 2 < (d : ℝ)
  · simp [CMoser, hd]
  · simp [CMoser, hd]

theorem one_le_C_Moser : 1 ≤ CMoser d := by
  exact (one_le_C_MoserAnchor (d := d)).trans (C_MoserAnchor_le_C_Moser (d := d))

theorem C_DeGiorgi_subsolution_normalized_sq_le_C_Moser :
    (CDeGiorgiSubsolutionNormalized d) ^ 2 ≤ CMoser d := by
  exact
    (C_DeGiorgi_subsolution_normalized_sq_le_C_MoserAnchor (d := d)).trans
      (C_MoserAnchor_le_C_Moser (d := d))

end DeGiorgi
end
end
-- ====== end DifferentialGeometry/External/DeGiorgi/MoserIteration/Constants.lean ======

-- ====== begin DifferentialGeometry/External/DeGiorgi/MoserIteration/Sequences.lean ======
section


/-!
# Moser Iteration Sequences

This module contains the geometric radii, exponent sequences, and the
basic algebraic lemmas that drive the Chapter 06 Moser iteration.
-/

noncomputable section

open MeasureTheory

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

/-- The Sobolev gain factor `χ = d/(d-2)` in the elliptic Moser iteration. -/
noncomputable def moserChi (d : ℕ) [hNeZero : NeZero d] : ℝ := by
  let _ := hNeZero
  exact (d : ℝ) / ((d : ℝ) - 2)

/-- The standard nested radii `r_n = (1 + 2^{-n})/2`. -/
noncomputable def moserRadius (n : ℕ) : ℝ :=
  (1 + (1 / 2 : ℝ) ^ n) / 2

/-- The exponent sequence `p_{n+1} = χ p_n`. -/
noncomputable def moserExponentSeq (d : ℕ) [NeZero d] (p₀ : ℝ) (n : ℕ) : ℝ :=
  p₀ * moserChi d ^ n

theorem moserDecayRatio_nonneg (hd : 2 < (d : ℝ)) :
    0 ≤ moserDecayRatio d := by
  have hd_nonneg : 0 ≤ ((d : ℝ) - 2) := by linarith
  have hd_pos : 0 < (d : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne d))
  exact div_nonneg hd_nonneg hd_pos.le

theorem moserDecayRatio_lt_one (_hd : 2 < (d : ℝ)) :
    moserDecayRatio d < 1 := by
  let _ := _hd
  have hd_pos : 0 < (d : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne d))
  rw [moserDecayRatio]
  have : ((d : ℝ) - 2) < (d : ℝ) := by linarith
  exact (div_lt_one hd_pos).2 this

theorem moserChi_pos (hd : 2 < (d : ℝ)) :
    0 < moserChi d := by
  rw [moserChi]
  have hnum_pos : 0 < (d : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne d))
  have hden_pos : 0 < (d : ℝ) - 2 := by linarith
  exact div_pos hnum_pos hden_pos

theorem one_lt_moserChi (hd : 2 < (d : ℝ)) :
    1 < moserChi d := by
  rw [moserChi]
  have hden_pos : 0 < (d : ℝ) - 2 := by linarith
  have : (d : ℝ) - 2 < (d : ℝ) := by linarith
  exact (one_lt_div hden_pos).2 this

theorem one_le_moserChi (hd : 2 < (d : ℝ)) :
    1 ≤ moserChi d :=
  (one_lt_moserChi (d := d) hd).le

theorem moserRadius_zero :
    moserRadius 0 = 1 := by
  simp [moserRadius]

theorem moserRadius_le_one (n : ℕ) :
    moserRadius n ≤ 1 := by
  have hpow_le : (1 / 2 : ℝ) ^ n ≤ 1 := by
    exact pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hpow_nonneg : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  rw [moserRadius]
  nlinarith

theorem moserRadius_pos (n : ℕ) :
    0 < moserRadius n := by
  rw [moserRadius]
  positivity

theorem moserRadius_gap (n : ℕ) :
    moserRadius n - moserRadius (n + 1) = (1 / 2 : ℝ) ^ (n + 2) := by
  rw [moserRadius, moserRadius]
  rw [pow_succ]
  field_simp
  ring_nf

theorem moserRadius_succ_lt (n : ℕ) :
    moserRadius (n + 1) < moserRadius n := by
  have hgap : 0 < moserRadius n - moserRadius (n + 1) := by
    rw [moserRadius_gap]
    positivity
  linarith

theorem moserExponentSeq_zero (p₀ : ℝ) :
    moserExponentSeq d p₀ 0 = p₀ := by
  simp [moserExponentSeq, moserChi]

theorem moserExponentSeq_succ (p₀ : ℝ) (n : ℕ) :
    moserExponentSeq d p₀ (n + 1) = moserChi d * moserExponentSeq d p₀ n := by
  rw [moserExponentSeq, pow_succ, moserExponentSeq]
  ring

theorem moserDecayRatio_eq_inv_moserChi (hd : 2 < (d : ℝ)) :
    moserDecayRatio d = (moserChi d)⁻¹ := by
  rw [moserDecayRatio, moserChi]
  have hd_ne : (d : ℝ) ≠ 0 := by
    exact_mod_cast (NeZero.ne d)
  have hdm2_ne : (d : ℝ) - 2 ≠ 0 := by
    linarith
  field_simp [hd_ne, hdm2_ne]

theorem moserExponentSeq_pos (hd : 2 < (d : ℝ)) {p₀ : ℝ} (hp₀ : 0 < p₀) (n : ℕ) :
    0 < moserExponentSeq d p₀ n := by
  rw [moserExponentSeq]
  exact mul_pos hp₀ (pow_pos (moserChi_pos (d := d) hd) n)

theorem moserExponentSeq_ge_initial (hd : 2 < (d : ℝ)) {p₀ : ℝ} (hp₀ : 0 ≤ p₀)
    (n : ℕ) :
    p₀ ≤ moserExponentSeq d p₀ n := by
  rw [moserExponentSeq]
  have hpow_ge : 1 ≤ moserChi d ^ n := by
    exact one_le_pow₀ (one_le_moserChi (d := d) hd)
  nlinarith

theorem one_lt_moserExponentSeq (hd : 2 < (d : ℝ)) {p₀ : ℝ} (hp₀ : 1 < p₀) (n : ℕ) :
    1 < moserExponentSeq d p₀ n := by
  have hp₀_nonneg : 0 ≤ p₀ := by linarith
  have hp_ge :
      p₀ ≤ moserExponentSeq d p₀ n :=
    moserExponentSeq_ge_initial (d := d) hd hp₀_nonneg n
  linarith

theorem inv_moserExponentSeq (hd : 2 < (d : ℝ)) {p₀ : ℝ} (hp₀ : 0 < p₀) (n : ℕ) :
    1 / moserExponentSeq d p₀ n = moserDecayRatio d ^ n / p₀ := by
  rw [moserExponentSeq]
  have hp₀_ne : p₀ ≠ 0 := hp₀.ne'
  have hchi_pos : 0 < moserChi d := moserChi_pos (d := d) hd
  have hchi_ne : moserChi d ≠ 0 := hchi_pos.ne'
  have hq_eq : moserDecayRatio d ^ n = (moserChi d ^ n)⁻¹ := by
    rw [moserDecayRatio_eq_inv_moserChi (d := d) hd, inv_pow]
  rw [hq_eq]
  field_simp [hp₀_ne, pow_ne_zero n hchi_ne]

end DeGiorgi
end
end
-- ====== end DifferentialGeometry/External/DeGiorgi/MoserIteration/Sequences.lean ======

-- ====== begin DifferentialGeometry/External/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean ======
section



/-!
# Moser Cutoff Preparation Basics

This module contains the basic cutoff, derivative, Sobolev-preparation, and local support lemmas
for the Chapter 06 Moser iteration.
-/

noncomputable section

open MeasureTheory Filter

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => AmbientSpace d

/-- Powered cutoff used in the Moser pre-estimate:
`η · (u_+)^{p/2}`. -/
noncomputable def moserPowerCutoff
    (η u : E → ℝ) (p : ℝ) : E → ℝ :=
  fun x => η x * |max (u x) 0| ^ (p / 2)

omit [NeZero d] in
theorem moserPowerCutoff_tsupport_subset
    {u η : E → ℝ} {p s : ℝ}
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    tsupport (moserPowerCutoff (d := d) η u p) ⊆ Metric.ball (0 : E) s := by
  exact (tsupport_mul_subset_left
    (f := η) (g := fun x => |max (u x) 0| ^ (p / 2))).trans hη_sub_ball

noncomputable def moserFderivVec
    (η : E → ℝ) (x : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ η x)

omit [NeZero d] in
lemma moserFderivVec_apply
    {η : E → ℝ} {x : E} (i : Fin d) :
    moserFderivVec η x i = (fderiv ℝ η x) (EuclideanSpace.single i 1) := by
  calc
    moserFderivVec η x i = inner ℝ (moserFderivVec η x) (EuclideanSpace.single i (1 : ℝ)) := by
      simpa using
        (EuclideanSpace.inner_single_right (i := i) (a := (1 : ℝ)) (moserFderivVec η x)).symm
    _ = ((InnerProductSpace.toDual ℝ E) (moserFderivVec η x))
      (EuclideanSpace.single i (1 : ℝ)) := by
      rw [InnerProductSpace.toDual_apply_apply]
    _ = (fderiv ℝ η x) (EuclideanSpace.single i 1) := by
      simp [moserFderivVec]

omit [NeZero d] in
lemma moser_norm_fderivVec_eq_norm_fderiv
    {η : E → ℝ} {x : E} :
    ‖moserFderivVec η x‖ = ‖fderiv ℝ η x‖ := by
  dsimp [moserFderivVec]
  exact ((InnerProductSpace.toDual ℝ E).symm.norm_map (fderiv ℝ η x))

theorem moser_fderiv_norm_zero_outside_tsupport
    {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {x : E} (hx : x ∉ tsupport f) :
    ‖fderiv ℝ f x‖ = 0 := by
  have hvec_zero : moserFderivVec f x = 0 := by
    ext i
    rw [moserFderivVec_apply]
    exact fderiv_apply_zero_outside_of_tsupport_subset
      (Ω := tsupport f) (hf := hf) (hsub := subset_rfl) hx i
  rw [← moser_norm_fderivVec_eq_norm_fderiv (η := f) (x := x), hvec_zero, norm_zero]

theorem moser_aestronglyMeasurable_matMulE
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

omit [NeZero d] in
theorem moser_tendsto_eLpNorm_zero_of_dominated
    {μ : Measure E}
    {F : ℕ → E → ℝ} {H : E → ℝ}
    (hH_memLp : MemLp H 2 μ)
    (hF_meas : ∀ n, AEStronglyMeasurable (F n) μ)
    (hdom : ∀ n, ∀ᵐ x ∂μ, |F n x| ≤ H x)
    (hF_ae : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (nhds 0)) :
    Tendsto (fun n => eLpNorm (F n) 2 μ) atTop (nhds 0) := by
  have huiH : UnifIntegrable (fun _ : ℕ => H) 2 μ := by
    simpa using
      (MeasureTheory.unifIntegrable_const (p := (2 : ENNReal))
        (by norm_num) (by simp) hH_memLp)
  have huiF : UnifIntegrable F 2 μ := by
    refine MeasureTheory.unifIntegrable_iff.mpr ?_
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := (MeasureTheory.unifIntegrable_iff.mp huiH) ε hε
    refine ⟨δ, hδ, fun n s hs => ?_⟩
    calc
      eLpNorm (F n) 2 (μ.restrict s) ≤ eLpNorm H 2 (μ.restrict s) := by
        refine eLpNorm_mono_ae_real ((hF_meas n).restrict) ?_
        simpa only [Real.norm_eq_abs] using ae_restrict_of_ae (hdom n)
      _ ≤ ε := hδ' 0 s hs
  have hutH : UnifTight (fun _ : ℕ => H) 2 μ := by
    exact MeasureTheory.unifTight_const (p := (2 : ENNReal)) (by simp) hH_memLp
  have hutF : UnifTight F 2 μ := by
    intro ε hε
    obtain ⟨s, hs, hμs, hs'⟩ := hutH.exists_measurableSet_indicator hε.ne'
    refine ⟨s, hμs.ne, fun n => ?_⟩
    calc
      eLpNorm (sᶜ.indicator (F n)) 2 μ ≤ eLpNorm (sᶜ.indicator H) 2 μ := by
        refine eLpNorm_mono_ae_real ((hF_meas n).indicator hs.compl) ?_
        filter_upwards [hdom n] with x hx
        by_cases hxs : x ∈ sᶜ
        · simpa [Set.indicator_of_mem, hxs] using hx
        · simp [Set.indicator_of_notMem, hxs]
      _ ≤ ε := hs' 0
  have hLpF0 :
      Tendsto (fun n => eLpNorm (F n - fun _ => (0 : ℝ)) 2 μ) atTop (nhds 0) := by
    exact
      MeasureTheory.tendsto_Lp_of_tendsto_ae
        (μ := μ) (p := (2 : ENNReal)) (hp := by norm_num) (hp' := by simp)
        (haef := hF_meas) (hg' := MeasureTheory.MemLp.zero' (p := (2 : ENNReal)) (μ := μ))
        huiF hutF hF_ae
  have hEq0 :
      (fun n => eLpNorm (F n - fun _ => (0 : ℝ)) 2 μ) =
        (fun n => eLpNorm (F n) 2 μ) := by
    funext n
    congr 1
    ext x
    simp
  rw [hEq0] at hLpF0
  exact hLpF0

theorem one_add_rpow_le_two_rpow_mul_one_add_rpow
    {t p : ℝ} (ht : 0 ≤ t) (hp : 1 ≤ p) :
    (1 + t) ^ p ≤ (2 : ℝ) ^ p * (1 + t ^ p) := by
  by_cases ht1 : t ≤ 1
  · have hbase : 1 + t ≤ 2 := by linarith
    have hpow : (1 + t) ^ p ≤ (2 : ℝ) ^ p := by
      exact Real.rpow_le_rpow (by positivity) hbase (by linarith)
    have hfac : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ p * (1 + t ^ p) := by
      have htp_nonneg : 0 ≤ t ^ p := Real.rpow_nonneg ht p
      nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2) p]
    exact le_trans hpow hfac
  · have ht1' : 1 < t := by linarith
    have hbase : 1 + t ≤ 2 * t := by linarith
    calc
      (1 + t) ^ p ≤ (2 * t) ^ p := by
        exact Real.rpow_le_rpow (by positivity) hbase (by linarith)
      _ = (2 : ℝ) ^ p * t ^ p := by
        rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2) ht]
      _ ≤ (2 : ℝ) ^ p * (1 + t ^ p) := by
        have htp_nonneg : 0 ≤ t ^ p := Real.rpow_nonneg ht p
        have h2_nonneg : 0 ≤ (2 : ℝ) ^ p := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2) p
        gcongr
        linarith

/-- Generic local Sobolev preparation on a ball: zero-extend a `W₀^{1,2}` ball
witness to the whole space, apply Sobolev, then restrict back. This is the
Chapter 06 analogue of the private Chapter 05 helper for cutoff functions. -/
theorem sobolev_prepare_on_ball
    {x₀ : E} {s : ℝ} {v : E → ℝ}
    (hd : 2 < (d : ℝ))
    (_hs : 0 < s)
    (hvW01 : MemW01p 2 v (Metric.ball x₀ s))
    (hv_support : tsupport v ⊆ Metric.ball x₀ s) :
    ∃ hwv_real :
      MemW1pWitness (ENNReal.ofReal (2 : ℝ)) v (Metric.ball x₀ s),
      eLpNorm v
          (ENNReal.ofReal ((d : ℝ) * 2 / ((d : ℝ) - 2)))
          (volume.restrict (Metric.ball x₀ s)) ≤
        ENNReal.ofReal (CGns d 2) *
          eLpNorm (fun x => ‖hwv_real.weakGrad x‖) 2
            (volume.restrict (Metric.ball x₀ s)) := by
  let _ := _hs
  classical
  let Ω : Set E := Metric.ball x₀ s
  let μ : Measure E := volume.restrict Ω
  have hΩ_open : IsOpen Ω := by
    simp [Ω]
  have hΩ_meas : MeasurableSet Ω := measurableSet_ball
  have : IsFiniteMeasure μ := by
    dsimp [μ, Ω]
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  let hwv : MemW1pWitness 2 v Ω := Classical.choose hvW01.2
  have hv_indicator_eq : Ω.indicator v = v := by
    ext x
    by_cases hx : x ∈ Ω
    · simp [hx]
    · have hvx0 : v x = 0 := by
        exact image_eq_zero_of_notMem_tsupport (fun hxt => hx (hv_support hxt))
      simp [hx, hvx0]
  have hvW01_real : MemW01p (ENNReal.ofReal (2 : ℝ)) v Ω := by
    simpa using hvW01
  have hwv_real : MemW1pWitness (ENNReal.ofReal (2 : ℝ)) v Ω := by
    simpa using hwv
  let hwv_univ_raw :
      MemW1pWitness (ENNReal.ofReal (2 : ℝ)) (Ω.indicator v) Set.univ :=
    zeroExtendMemW1pWitnessP (d := d) hΩ_open (p := 2) (by norm_num) hvW01_real hwv_real
  let hwv_univ : MemW1pWitness (ENNReal.ofReal (2 : ℝ)) v Set.univ :=
    { memLp := by
        simpa [hv_indicator_eq] using hwv_univ_raw.memLp
      weakGrad := hwv_univ_raw.weakGrad
      weakGrad_component_memLp := hwv_univ_raw.weakGrad_component_memLp
      isWeakGrad := by
        simpa [hv_indicator_eq] using hwv_univ_raw.isWeakGrad }
  have hvW01_univ : MemW01p (ENNReal.ofReal (2 : ℝ)) v Set.univ := by
    simpa [hv_indicator_eq] using
      zeroExtend_memW01p_p (d := d) hΩ_open (p := 2) (by norm_num) hvW01_real
  let qexp := ENNReal.ofReal ((d : ℝ) * 2 / ((d : ℝ) - 2))
  obtain ⟨hwSob, hSob⟩ :=
    sobolev_of_memW01p_univ (d := d) (p := 2) (u := v) (by norm_num) hd hvW01_univ
  have hae_grad :
      hwSob.weakGrad =ᵐ[volume] hwv_univ.weakGrad := by
    simpa [Measure.restrict_univ] using
      MemW1pWitness.ae_eq_p (d := d) isOpen_univ (p := 2) (by norm_num) hwSob hwv_univ
  have hSob' :
      eLpNorm v qexp volume ≤
        ENNReal.ofReal (CGns d 2) *
          eLpNorm (fun x => ‖hwv_univ.weakGrad x‖) 2 volume := by
    calc
      eLpNorm v qexp volume
          ≤ ENNReal.ofReal (CGns d 2) *
              eLpNorm (fun x => ‖hwSob.weakGrad x‖) 2 volume := by
                simpa [qexp] using hSob
      _ = ENNReal.ofReal (CGns d 2) *
            eLpNorm (fun x => ‖hwv_univ.weakGrad x‖) 2 volume := by
          congr 1
          exact eLpNorm_congr_ae (hae_grad.fun_comp (‖·‖))
  have hgrad_ext_vec :
      hwv_univ.weakGrad = Ω.indicator hwv_real.weakGrad := by
    ext x i
    by_cases hx : x ∈ Ω
    · simp [hwv_univ, hwv_univ_raw, zeroExtendMemW1pWitnessP, hx]
    · simp [hwv_univ, hwv_univ_raw, zeroExtendMemW1pWitnessP, hx]
  have hgrad_ext :
      (fun x => ‖hwv_univ.weakGrad x‖) = Ω.indicator (fun x => ‖hwv_real.weakGrad x‖) := by
    ext x
    by_cases hx : x ∈ Ω
    · simp [hgrad_ext_vec, hx]
    · simp [hgrad_ext_vec, hx]
  have hgrad_restrict :
      eLpNorm (fun x => ‖hwv_univ.weakGrad x‖) 2 volume =
        eLpNorm (fun x => ‖hwv_real.weakGrad x‖) 2 μ := by
    rw [hgrad_ext, MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict hΩ_meas.nullMeasurableSet]
  have hv_support_fun : Function.support v ⊆ Ω := by
    intro x hx
    exact hv_support (subset_tsupport _ hx)
  have hv_restrict :
      eLpNorm v qexp μ = eLpNorm v qexp volume := by
    have hv_meas : AEStronglyMeasurable v volume := by
      simpa [Measure.restrict_univ] using hwv_univ.memLp.aestronglyMeasurable
    simpa [μ] using
      (MeasureTheory.eLpNorm_restrict_eq_of_support_subset
        (μ := volume) (p := qexp) hv_meas hv_support_fun)
  have hSob'' :
      eLpNorm v qexp μ ≤
        ENNReal.ofReal (CGns d 2) * eLpNorm (fun x => ‖hwv_real.weakGrad x‖) 2 μ := by
    calc
      eLpNorm v qexp μ = eLpNorm v qexp volume := hv_restrict
      _ ≤ ENNReal.ofReal (CGns d 2) *
            eLpNorm (fun x => ‖hwv_univ.weakGrad x‖) 2 volume := hSob'
      _ = ENNReal.ofReal (CGns d 2) * eLpNorm (fun x => ‖hwv_real.weakGrad x‖) 2 μ := by
            rw [hgrad_restrict]
  exact ⟨hwv_real, hSob''⟩

theorem isSubsolution_restrict_ball
    {Ω : Set E} (hΩ : IsOpen Ω)
    {c : E} {r : ℝ} (hr : 0 < r)
    {A : EllipticCoeff d Ω} {u : E → ℝ}
    (hsub : Metric.closedBall c r ⊆ Ω)
    (hu : IsSubsolution A u) :
    IsSubsolution (A.restrict (Metric.ball_subset_closedBall.trans hsub)) u := by
  rcases hu with ⟨hu_mem, hu_sub⟩
  let huw : MemW1pWitness 2 u Ω := MemW1p.someWitness hu_mem
  refine ⟨(huw.restrict Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hsub)).memW1p, ?_⟩
  intro hu' φ hφ0 hφ hφ_nonneg
  have hφ0_big :
      MemH01 ((Metric.ball c r).indicator φ) Ω :=
    memH01_indicator_ball_of_closedBall_subset (d := d) hΩ hr hsub hφ0
  let hφBig : MemW1pWitness 2 ((Metric.ball c r).indicator φ) Ω :=
    ballIndicatorWitnessOn (d := d) hΩ hφ0 hφ
  have hbig :
      bilinFormOfCoeff A huw hφBig ≤ 0 := by
    exact hu_sub huw _ hφ0_big hφBig (by
      intro x
      by_cases hx : x ∈ Metric.ball c r
      · simpa [hx] using hφ_nonneg x
      · simp [hx])
  calc
    bilinFormOfCoeff (A.restrict (Metric.ball_subset_closedBall.trans hsub)) hu' hφ
      = bilinFormOfCoeff (A.restrict (Metric.ball_subset_closedBall.trans hsub))
          (huw.restrict Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hsub)) hφ := by
            exact bilinFormOfCoeff_eq_left Metric.isOpen_ball
              (A.restrict (Metric.ball_subset_closedBall.trans hsub)) hu'
              (huw.restrict Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hsub)) hφ
    _ = bilinFormOfCoeff A huw (ballIndicatorWitnessOn (d := d) hΩ hφ0 hφ) := by
          exact bilinForm_ball_restrict_eq_zeroExtend (d := d) hΩ A hr hsub huw hφ0 hφ
    _ ≤ 0 := hbig

omit [NeZero d] in
lemma affine_preimage_ball_radius
    {x₀ : E} {R ρ : ℝ} (hR : 0 < R) :
    (fun z : E => x₀ + R • z) ⁻¹' Metric.ball x₀ (R * ρ) =
      Metric.ball (0 : E) ρ := by
  ext z
  simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm]
  have hsub : x₀ + R • z - x₀ = R • z := by
    abel
  rw [hsub, norm_smul, Real.norm_of_nonneg hR.le]
  constructor
  · intro hz
    have : ‖z‖ < ρ := by
      nlinarith
    simpa [sub_zero] using this
  · intro hz
    have hz' : ‖z‖ < ρ := by
      simpa [sub_zero] using hz
    have : R * ‖z‖ < R * ρ := by
      exact mul_lt_mul_of_pos_left hz' hR
    simpa [sub_zero] using this

omit [NeZero d] in
lemma affine_map_volume
    {x₀ : E} {R : ℝ} (hR : 0 < R) :
    Measure.map (fun z : E => x₀ + R • z) (volume : Measure E) =
      ENNReal.ofReal (|R ^ Module.finrank ℝ E|⁻¹) • (volume : Measure E) := by
  rw [show (fun z : E => x₀ + R • z) = (fun z : E => x₀ + z) ∘ (fun z : E => R • z) from rfl]
  rw [← Measure.map_map (measurable_const_add x₀) (measurable_const_smul R)]
  rw [Measure.map_addHaar_smul volume hR.ne']
  have hmeas_add : AEMeasurable (fun x : E => x₀ + x) volume :=
    (measurable_const_add x₀).aemeasurable
  rw [Measure.map_smul _ hmeas_add, (measurePreserving_add_left volume x₀).map_eq, abs_inv]

omit [NeZero d] in
lemma affine_map_restrict_ball_radius
    {x₀ : E} {R ρ : ℝ} (hR : 0 < R) :
    Measure.map (fun z : E => x₀ + R • z) (volume.restrict (Metric.ball (0 : E) ρ)) =
      ENNReal.ofReal (|R ^ Module.finrank ℝ E|⁻¹) •
        (volume.restrict (Metric.ball x₀ (R * ρ))) := by
  have hmeas : Measurable (fun z : E => x₀ + R • z) :=
    (measurable_const_add x₀).comp (measurable_const_smul R)
  calc
    Measure.map (fun z : E => x₀ + R • z) (volume.restrict (Metric.ball (0 : E) ρ))
        = Measure.map (fun z : E => x₀ + R • z)
            (volume.restrict ((fun z : E => x₀ + R • z) ⁻¹' Metric.ball x₀ (R * ρ))) := by
              rw [affine_preimage_ball_radius (d := d) (x₀ := x₀) (R := R) (ρ := ρ) hR]
    _ = (Measure.map (fun z : E => x₀ + R • z) volume).restrict (Metric.ball x₀ (R * ρ)) := by
          rw [Measure.restrict_map hmeas measurableSet_ball]
    _ = (ENNReal.ofReal (|R ^ Module.finrank ℝ E|⁻¹) • (volume : Measure E)).restrict
          (Metric.ball x₀ (R * ρ)) := by
            rw [affine_map_volume (d := d) (x₀ := x₀) hR]
    _ = ENNReal.ofReal (|R ^ Module.finrank ℝ E|⁻¹) •
          (volume.restrict (Metric.ball x₀ (R * ρ))) := by
            rw [Measure.restrict_smul]

omit [NeZero d] in
lemma affine_scale_measure_ne_zero
    {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal (|R ^ Module.finrank ℝ E|⁻¹) ≠ 0 := by
  rw [ENNReal.ofReal_ne_zero_iff]
  have hpow_ne : R ^ Module.finrank ℝ E ≠ 0 := by
    exact pow_ne_zero _ hR.ne'
  have habs_pos : 0 < |R ^ Module.finrank ℝ E| := by
    exact abs_pos.mpr hpow_ne
  exact inv_pos.mpr habs_pos

theorem local_ae_bound_on_halfBall_of_subsolution
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {x₀ : E} {R : ℝ}
    (hR : 0 < R)
    (hball_sub : Metric.closedBall x₀ R ⊆ Metric.ball (0 : E) 1)
    (hsub : IsSubsolution A.1 u)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    ∃ lamStar : ℝ, 0 < lamStar ∧
      ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (R / 2))), max (u x) 0 ≤ lamStar := by
  let Aball : NormalizedEllipticCoeff d (Metric.ball x₀ R) :=
    ⟨A.1.restrict (Metric.ball_subset_closedBall.trans hball_sub), A.2⟩
  have hsub_ball : IsSubsolution Aball.1 u := by
    simpa [Aball] using
      isSubsolution_restrict_ball (d := d) (Ω := Metric.ball (0 : E) 1)
        Metric.isOpen_ball (c := x₀) (r := R) hR hball_sub hsub
  let huBall : MemW1pWitness 2 u (Metric.ball x₀ R) :=
    hu1.restrict Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hball_sub)
  let huR := huBall.rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) hR
  have hposInt_scaled :
      IntegrableOn
        (fun z => |max (rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) u z) 0| ^ 2)
        (Metric.ball (0 : E) 1) volume := by
    change Integrable _ (volume.restrict (Metric.ball (0 : E) 1))
    refine huR.memLp.pos_part.integrable_sq.congr
      (Filter.Eventually.of_forall ?_)
    intro z
    simp [rescaleToUnitBall, pow_two]
  have hsub_scaled :
      IsSubsolution
        (rescaleNormalizedCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR Aball).1
        (rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) u) := by
    change IsSubsolution (rescaleCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR Aball.1)
      (rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) u)
    exact rescaleToUnitBall_isSubsolution (d := d) (x₀ := x₀) (R := R)
      hR Aball.1 hsub_ball
  obtain ⟨lamStar, hlam_pos, -, hbound_unit⟩ :=
    linfty_subsolution_DeGiorgi_exists_threshold (d := d) hd
      (rescaleNormalizedCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR Aball).1
      (u := rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) u)
      hsub_scaled hposInt_scaled
  let T : E → E := fun z => x₀ + R • z
  let hT : E ≃ₜ E :=
    (Homeomorph.smulOfNeZero R hR.ne').trans (Homeomorph.addRight x₀)
  have hT_emb : MeasurableEmbedding T := by
    convert hT.toMeasurableEquiv.measurableEmbedding using 1
    ext z
    simp [hT, T, add_comm]
  have hbound_map :
      ∀ᵐ y ∂ Measure.map T (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))),
        max (u y) 0 ≤ lamStar := by
    exact (hT_emb.ae_map_iff).2 (by simpa [T, rescaleToUnitBall] using hbound_unit)
  have hmap_half :
      Measure.map T (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))) =
        ENNReal.ofReal (|R ^ Module.finrank ℝ E|⁻¹) •
          (volume.restrict (Metric.ball x₀ (R / 2))) := by
    simpa [T, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      affine_map_restrict_ball_radius (d := d) (x₀ := x₀) (R := R) (ρ := (1 / 2 : ℝ)) hR
  rw [hmap_half] at hbound_map
  exact ⟨lamStar, hlam_pos,
    (Measure.ae_ennreal_smul_measure_iff
      (affine_scale_measure_ne_zero (d := d) (R := R) hR)).1 hbound_map⟩

theorem qualitative_bound_on_tsupport_of_subsolution
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {s : ℝ}
    (_hs : 0 < s) (hs1 : s ≤ 1)
    (hsub : IsSubsolution A.1 u)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    ∃ N0 : ℝ, 0 < N0 ∧
      ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) s)),
        x ∈ tsupport η → max (u x) 0 ≤ N0 := by
  let _ := _hs
  classical
  let K : Set E := tsupport η
  have hη_comp : HasCompactSupport η :=
    hasCompactSupport_of_tsupport_subset_ball (f := η) hη_sub_ball
  have hK_compact : IsCompact K := by
    simpa [K] using hη_comp.isCompact
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    hK_compact.exists_cthickening_subset_open Metric.isOpen_ball hη_sub_ball
  let U : K → Set E := fun y => Metric.ball (y : E) (δ / 2)
  have hU_open : ∀ y : K, IsOpen (U y) := by
    intro y
    exact Metric.isOpen_ball
  have hU_cover : K ⊆ ⋃ y : K, U y := by
    intro x hx
    exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, by
      change x ∈ Metric.ball x (δ / 2)
      exact Metric.mem_ball_self (show 0 < δ / 2 by positivity)⟩
  obtain ⟨t, ht_cover⟩ := hK_compact.elim_finite_subcover U hU_open hU_cover
  have houter_sub (y : K) : Metric.closedBall (y : E) δ ⊆ Metric.ball (0 : E) 1 := by
    exact (Metric.closedBall_subset_cthickening y.2 δ).trans
      (hδ_sub.trans (Metric.ball_subset_ball hs1))
  have hlocal :
      ∀ y : K,
        ∃ lamStar : ℝ, 0 < lamStar ∧
          ∀ᵐ x ∂(volume.restrict (Metric.ball (y : E) (δ / 2))),
            max (u x) 0 ≤ lamStar := by
    intro y
    exact
      local_ae_bound_on_halfBall_of_subsolution (d := d) hd A
        (u := u) (x₀ := (y : E)) (R := δ) hδ_pos (houter_sub y) hsub hu1
  choose lam hlam_pos hlam_ae using hlocal
  have hall_aux :
      ∀ t' : Finset K,
        ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) s)),
          ∀ y ∈ t', x ∈ Metric.ball (y : E) (δ / 2) → max (u x) 0 ≤ lam y := by
    intro t'
    classical
    induction t' using Finset.induction_on with
    | empty =>
        exact Filter.Eventually.of_forall fun _ y hy => False.elim (by simp at hy)
    | @insert y t hy ih =>
        have hy_sub_ball : Metric.ball (y : E) (δ / 2) ⊆ Metric.ball (0 : E) s := by
          have hhalf_le : δ / 2 ≤ δ := by linarith
          exact (Metric.ball_subset_closedBall.trans
            (Metric.closedBall_subset_cthickening y.2 (δ / 2))).trans
              ((Metric.cthickening_mono hhalf_le K).trans hδ_sub)
        have hy_on_Ω :
            ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) s)),
              x ∈ Metric.ball (y : E) (δ / 2) → max (u x) 0 ≤ lam y := by
          have hy_restrict :
              ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) s)).restrict
                  (Metric.ball (y : E) (δ / 2)),
                max (u x) 0 ≤ lam y := by
            simpa [Measure.restrict_restrict_of_subset hy_sub_ball] using hlam_ae y
          exact (ae_restrict_iff' measurableSet_ball).1 hy_restrict
        filter_upwards [hy_on_Ω, ih] with x hx_y hx_t z hz hzmem
        by_cases hzy : z = y
        · subst hzy
          exact hx_y hzmem
        · exact hx_t z (by simpa [hzy] using hz) hzmem
  let N0 : ℝ := 1 + t.sum fun y => lam y
  have hall :
      ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) s)),
        ∀ y ∈ t, x ∈ Metric.ball (y : E) (δ / 2) → max (u x) 0 ≤ lam y :=
    hall_aux t
  refine ⟨N0, by
    dsimp [N0]
    have hsum_nonneg : 0 ≤ t.sum fun y => lam y := by
      exact Finset.sum_nonneg fun y _ => (hlam_pos y).le
    linarith, ?_⟩
  filter_upwards [hall] with x hx_all hxK
  have hx_cover : x ∈ ⋃ y ∈ t, Metric.ball (y : E) (δ / 2) := ht_cover hxK
  rw [Set.mem_iUnion] at hx_cover
  obtain ⟨y, hx_cover⟩ := hx_cover
  rw [Set.mem_iUnion] at hx_cover
  obtain ⟨hy_mem, hxy⟩ := hx_cover
  have hxy_bound : max (u x) 0 ≤ lam y := hx_all y hy_mem hxy
  have hsum_ge : lam y ≤ t.sum fun z => lam z := by
    exact Finset.single_le_sum (fun z _ => (hlam_pos z).le) hy_mem
  have hN0_ge : lam y ≤ N0 := by
    dsimp [N0]
    linarith
  exact hxy_bound.trans hN0_ge

omit [NeZero d] in
theorem exists_lt_one_ball_of_tsupport_subset_ball
    {η : E → ℝ} {s : ℝ}
    (hs : 0 < s)
    (_hs1 : s ≤ 1)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < s ∧ tsupport η ⊆ Metric.ball (0 : E) ρ := by
  let _ := _hs1
  classical
  let K : Set E := tsupport η
  by_cases hK_empty : K = ∅
  · refine ⟨s / 2, by positivity, by linarith, ?_⟩
    simp [K, hK_empty]
  · have hK_compact : IsCompact K := by
      simpa [K] using (hasCompactSupport_of_tsupport_subset_ball (f := η) hη_sub_ball).isCompact
    have hK_nonempty : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK_empty
    let S : Set ℝ := (fun x : E => ‖x‖) '' K
    have hS_compact : IsCompact S := by
      simpa [S] using hK_compact.image_of_continuousOn continuous_norm.continuousOn
    have hS_nonempty : S.Nonempty := by
      rcases hK_nonempty with ⟨x, hx⟩
      exact ⟨‖x‖, ⟨x, hx, rfl⟩⟩
    obtain ⟨M, hMgreatest⟩ := hS_compact.exists_isGreatest hS_nonempty
    obtain ⟨xM, hxMK, hxMnorm⟩ := hMgreatest.1
    have hM_lt_s : M < s := by
      have hxM_ball : xM ∈ Metric.ball (0 : E) s := hη_sub_ball hxMK
      simpa [hxMnorm, Metric.mem_ball, dist_zero_right] using hxM_ball
    let ρ : ℝ := (M + s) / 2
    refine ⟨ρ, ?_, ?_, ?_⟩
    · dsimp [ρ]
      have hM_nonneg : 0 ≤ M := by
        rcases hK_nonempty with ⟨x, hx⟩
        have hxS : ‖x‖ ∈ S := ⟨x, hx, rfl⟩
        exact le_trans (norm_nonneg _) (hMgreatest.2 hxS)
      linarith
    · dsimp [ρ]
      linarith
    · intro x hxK
      have hxS : ‖x‖ ∈ S := ⟨x, hxK, rfl⟩
      have hnorm_le : ‖x‖ ≤ M := hMgreatest.2 hxS
      have hnorm_lt_ρ : ‖x‖ < ρ := by
        dsimp [ρ]
        linarith
      simpa [Metric.mem_ball, dist_zero_right] using hnorm_lt_ρ

theorem moser_comp_abs_le_linear
    {Φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ0 : Φ 0 = 0)
    (hΦ'_bdd : ∃ M, ∀ t, |deriv Φ t| ≤ M) :
    ∃ M, 0 ≤ M ∧ ∀ t, |Φ t| ≤ M * |t| := by
  obtain ⟨M, hM⟩ := hΦ'_bdd
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hΦ_lip : LipschitzWith (⟨M, hM_nonneg⟩ : NNReal) Φ :=
    lipschitzWith_of_nnnorm_deriv_le (hΦ.differentiable (by simp)) (fun t => by
      change ‖deriv Φ t‖ ≤ M
      simpa only [Real.norm_eq_abs] using hM t)
  refine ⟨M, hM_nonneg, ?_⟩
  intro t
  have ht := hΦ_lip.dist_le_mul t 0
  simp only [Real.dist_eq, hΦ0, sub_zero] at ht
  change |Φ t| ≤ M * |t| at ht
  exact ht

/-- Smooth bounded-derivative composition helper for Chapter 06.

This keeps the nonlinear Moser work inside Chapter 06 from having to rebuild
the generic chain-rule packaging every time we introduce a regularized power or
test function. -/
noncomputable def MemW1pWitness.compSmoothBounded
    {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : MemW1pWitness 2 u Ω)
    (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ0 : Φ 0 = 0)
    (hΦ'_bdd : ∃ M, ∀ t, |deriv Φ t| ≤ M) :
    MemW1pWitness 2 (fun x => Φ (u x)) Ω := by
  classical
  let M : ℝ := Classical.choose hΦ'_bdd
  have hM : ∀ t, |deriv Φ t| ≤ M := Classical.choose_spec hΦ'_bdd
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hΦ_lip : LipschitzWith (⟨M, hM_nonneg⟩ : NNReal) Φ :=
    lipschitzWith_of_nnnorm_deriv_le (hΦ.differentiable (by simp)) (fun t => by
      change ‖deriv Φ t‖ ≤ M
      simpa only [Real.norm_eq_abs] using hM t)
  have hΦ_abs_le : ∀ t, |Φ t| ≤ M * |t| := by
    intro t
    have ht := hΦ_lip.dist_le_mul t 0
    simp only [Real.dist_eq, hΦ0, sub_zero] at ht
    change |Φ t| ≤ M * |t| at ht
    exact ht
  have hcomp_memLp :
      MemLp (fun x => Φ (u x)) 2 (volume.restrict Ω) := by
    refine MemLp.of_le_mul (g := u) (c := M) hu.memLp ?_ ?_
    · exact hΦ.continuous.comp_aestronglyMeasurable hu.memLp.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM_nonneg] using hΦ_abs_le (u x)
  exact
    { memLp := hcomp_memLp
      weakGrad := fun x => WithLp.toLp 2 fun i => deriv Φ (u x) * hu.weakGrad x i
      weakGrad_component_memLp := by
        intro i
        refine MemLp.of_le_mul (g := fun x => hu.weakGrad x i) (c := M)
          (hu.weakGrad_component_memLp i) ?_ ?_
        · exact
            (((hΦ.continuous_deriv (by simp)).comp_aestronglyMeasurable
              hu.memLp.aestronglyMeasurable).mul
              (hu.weakGrad_component_memLp i).aestronglyMeasurable)
        · exact Filter.Eventually.of_forall fun x => by
            calc
              ‖deriv Φ (u x) * hu.weakGrad x i‖
                  = |deriv Φ (u x)| * ‖hu.weakGrad x i‖ := by
                      rw [norm_mul, Real.norm_eq_abs]
              _ ≤ M * ‖hu.weakGrad x i‖ := by
                    gcongr
                    exact hM (u x)
      isWeakGrad := by
        intro i
        simpa [HasWeakPartialDeriv, HasWeakPartialDeriv'] using
          (sobolev_chain_rule (d := d) hΩ
            (hwd := hu.isWeakGrad i) (hu := hu.memW1p)
            (hg_Lp := hu.weakGrad_component_memLp i)
            (Φ := Φ) hΦ hΦ0 hΦ'_bdd) }

theorem moser_shiftApprox_on_ball_of_unitBall
    {u : E → ℝ} {s θ : ℝ}
    (_hs : 0 < s) (hs1 : s ≤ 1)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    ∃ ψ : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ 1 (ψ n)) ∧
      (∀ n, HasCompactSupport (ψ n)) ∧
      Filter.Tendsto
        (fun n =>
          eLpNorm (fun x => ψ n x - (u x - θ)) 2
            (volume.restrict (Metric.ball (0 : E) s)))
        Filter.atTop (nhds 0) ∧
      (∀ i : Fin d,
        Filter.Tendsto
          (fun n =>
            eLpNorm
              (fun x =>
                (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) -
                  (hu1.restrict Metric.isOpen_ball (Metric.ball_subset_ball hs1)).weakGrad x i)
              2 (volume.restrict (Metric.ball (0 : E) s)))
          Filter.atTop (nhds 0)) := by
  let _ := _hs
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E) 1)) := by
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  let huShift : MemW1pWitness 2 (fun x => u x - θ) (Metric.ball (0 : E) 1) :=
    hu1.subConst Metric.isOpen_ball θ
  rcases exists_smooth_W12_approx_on_unitBall (d := d) huShift with
    ⟨ψ, hψ_smooth, hψ_compact, hψ_fun, hψ_grad⟩
  refine ⟨ψ, ?_, hψ_compact, ?_, ?_⟩
  · intro n
    exact (hψ_smooth n).of_le (by norm_num)
  · refine ENNReal.tendsto_nhds_zero.2 ?_
    intro ε hε
    filter_upwards [ENNReal.tendsto_nhds_zero.1 hψ_fun ε hε] with m hm
    exact le_trans
      (eLpNorm_mono_measure (fun x => ψ m x - (u x - θ))
        (Measure.restrict_mono_set volume (Metric.ball_subset_ball hs1)))
      hm
  · intro i
    refine ENNReal.tendsto_nhds_zero.2 ?_
    intro ε hε
    filter_upwards [ENNReal.tendsto_nhds_zero.1 (hψ_grad i) ε hε] with m hm
    have hmono :
        eLpNorm
          (fun x =>
            (fderiv ℝ (ψ m) x) (EuclideanSpace.single i 1) -
              (hu1.restrict Metric.isOpen_ball (Metric.ball_subset_ball hs1)).weakGrad x i)
          2 (volume.restrict (Metric.ball (0 : E) s)) ≤
          eLpNorm
            (fun x =>
              (fderiv ℝ (ψ m) x) (EuclideanSpace.single i 1) - hu1.weakGrad x i)
            2 (volume.restrict (Metric.ball (0 : E) 1)) := by
      simpa [MemW1pWitness.restrict] using
        (eLpNorm_mono_measure
          (fun x =>
            (fderiv ℝ (ψ m) x) (EuclideanSpace.single i 1) - hu1.weakGrad x i)
          (Measure.restrict_mono_set volume (Metric.ball_subset_ball hs1)))
    exact le_trans hmono hm

omit [NeZero d] in
theorem positivePartSub_sub_positivePartSub_eq_min_posPart
    {u : E → ℝ} {N : ℝ} (hN : 0 ≤ N) :
    (fun x => positivePartSub u 0 x - positivePartSub u N x) =
      fun x => min (max (u x) 0) N := by
  funext x
  by_cases hx0 : u x ≤ 0
  · have hsub0 : positivePartSub u 0 x = 0 := by
      simp [positivePartSub, hx0]
    have hsubN : positivePartSub u N x = 0 := by
      have hxN : u x - N ≤ 0 := by linarith
      simp [positivePartSub, hxN]
    have hmin : min (max (u x) 0) N = 0 := by
      simp [hx0, hN]
    simp [hsub0, hsubN, hmin]
  · have hx0' : 0 < u x := lt_of_not_ge hx0
    by_cases hxN : u x ≤ N
    · have hsub0 : positivePartSub u 0 x = u x := by
        simp [positivePartSub, hx0'.le]
      have hsubN : positivePartSub u N x = 0 := by
        have hxN' : u x - N ≤ 0 := by linarith
        simp [positivePartSub, hxN']
      have hmin : min (max (u x) 0) N = u x := by
        rw [show max (u x) 0 = u x by simp [hx0'.le]]
        exact min_eq_left hxN
      linarith
    · have hxN' : N < u x := lt_of_not_ge hxN
      have hsub0 : positivePartSub u 0 x = u x := by
        simp [positivePartSub, hx0'.le]
      have hsubN : positivePartSub u N x = u x - N := by
        have hxN0 : 0 ≤ u x - N := by linarith
        simp [positivePartSub, hxN0]
      have hmin : min (max (u x) 0) N = N := by
        rw [show max (u x) 0 = u x by simp [hx0'.le]]
        exact min_eq_right hxN'.le
      linarith

noncomputable def moserClippedPosPartWitness
    {u : E → ℝ} {s N : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hN : 0 ≤ N)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    MemW1pWitness 2 (fun x => min (max (u x) 0) N) (Metric.ball (0 : E) s) := by
  let huS : MemW1pWitness 2 u (Metric.ball (0 : E) s) :=
    hu1.restrict Metric.isOpen_ball (Metric.ball_subset_ball hs1)
  have happrox0 :=
    moser_shiftApprox_on_ball_of_unitBall (d := d) (u := u) (s := s) (θ := 0) hs hs1 hu1
  have happroxN :=
    moser_shiftApprox_on_ball_of_unitBall (d := d) (u := u) (s := s) (θ := N) hs hs1 hu1
  let hw0 : MemW1pWitness 2 (positivePartSub u 0) (Metric.ball (0 : E) s) :=
    positivePartSubMemW1pWitnessOnBall (d := d) (x₀ := (0 : E)) (s := s)
      hs huS 0 happrox0
  let hwN : MemW1pWitness 2 (positivePartSub u N) (Metric.ball (0 : E) s) :=
    positivePartSubMemW1pWitnessOnBall (d := d) (x₀ := (0 : E)) (s := s)
      hs huS N happroxN
  let hwClip :
      MemW1pWitness 2
        (fun x => positivePartSub u 0 x + ((-1 : ℝ) * positivePartSub u N x))
        (Metric.ball (0 : E) s) :=
    hw0.add (hwN.smul (-1))
  have hEq :
      (fun x => min (max (u x) 0) N) =
        (fun x => positivePartSub u 0 x + ((-1 : ℝ) * positivePartSub u N x)) := by
    simpa [sub_eq_add_neg] using
      (positivePartSub_sub_positivePartSub_eq_min_posPart (u := u) hN).symm
  refine
    { memLp := by
        rw [hEq]
        simpa using hwClip.memLp
      weakGrad := hwClip.weakGrad
      weakGrad_component_memLp := hwClip.weakGrad_component_memLp
      isWeakGrad := by
        rw [hEq]
        simpa using hwClip.isWeakGrad }

lemma positivePartSub_grad_eq_on_superlevel
    {Ω : Set E}
    [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω)
    {u : E → ℝ} {k : ℝ}
    (hu : MemW1pWitness 2 u Ω)
    (hw_trunc : MemW1pWitness 2 (positivePartSub u k) Ω) :
    ∀ᵐ x ∂(volume.restrict Ω), k < u x → hu.weakGrad x = hw_trunc.weakGrad x := by
  let w : E → ℝ := positivePartSub u k
  let hw_shift : MemW1pWitness 2 (fun x => u x - k) Ω := hu.subConst hΩ k
  let hw_diff :
      MemW1pWitness 2 (fun x => u x - k + (-1 : ℝ) * w x) Ω :=
    hw_shift.add (hw_trunc.smul (-1))
  have hcomp :
      ∀ i : Fin d, ∀ᵐ x ∂(volume.restrict Ω), k < u x → hu.weakGrad x i = hw_trunc.weakGrad x
        i := by
    intro i
    have hz := hw_diff.weakGrad_ae_eq_zero_on_zeroSet hΩ i
    filter_upwards [hz] with x hx hku
    have hfun : (u x - k + (-1 : ℝ) * w x) = 0 := by
      have huxk : 0 ≤ u x - k := le_of_lt (sub_pos.mpr hku)
      simp [w, positivePartSub, max_eq_left huxk]
    have hgrad0 : hw_diff.weakGrad x i = 0 := hx hfun
    simp only [hw_diff, hw_shift, w, MemW1pWitness.add, MemW1pWitness.smul,
      MemW1pWitness.subConst, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hgrad0
    have hcomponent :
        (hu.weakGrad x).ofLp i = (hw_trunc.weakGrad x).ofLp i := by
      linarith only [hgrad0]
    exact hcomponent
  filter_upwards [ae_all_iff.2 hcomp] with x hx hku
  ext i
  exact hx i hku

lemma positivePartSub_grad_zero_on_sublevel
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

lemma moserClippedPosPartWitness_grad_eq_on_midrange
    {u : E → ℝ} {s N : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hN : 0 ≤ N)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) s)),
      0 < u x → u x < N →
        (moserClippedPosPartWitness (d := d) (u := u) (s := s) (N := N) hs hs1 hN hu1).weakGrad x =
          (hu1.restrict Metric.isOpen_ball (Metric.ball_subset_ball hs1)).weakGrad x := by
  let Ω := Metric.ball (0 : E) s
  let : IsFiniteMeasure (volume.restrict Ω) := by
    dsimp [Ω]
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  let huS : MemW1pWitness 2 u Ω :=
    hu1.restrict Metric.isOpen_ball (Metric.ball_subset_ball hs1)
  let hw0 : MemW1pWitness 2 (positivePartSub u 0) Ω :=
    positivePartSubMemW1pWitnessOnBall (d := d) (x₀ := (0 : E)) (s := s)
      hs huS 0 (moser_shiftApprox_on_ball_of_unitBall (d := d) (u := u) (s := s) (θ := 0) hs hs1
        hu1)
  let hwN : MemW1pWitness 2 (positivePartSub u N) Ω :=
    positivePartSubMemW1pWitnessOnBall (d := d) (x₀ := (0 : E)) (s := s)
      hs huS N (moser_shiftApprox_on_ball_of_unitBall (d := d) (u := u) (s := s) (θ := N) hs hs1
        hu1)
  have h0_eq := positivePartSub_grad_eq_on_superlevel (d := d) Metric.isOpen_ball huS hw0
  have hN_zero := positivePartSub_grad_zero_on_sublevel (d := d) Metric.isOpen_ball hwN
  filter_upwards [h0_eq, hN_zero] with x hx0 hxN hu_pos hu_ltN
  have hxN_le : u x ≤ N := hu_ltN.le
  ext i
  have h0i : huS.weakGrad x i = hw0.weakGrad x i := by
    exact congrArg (fun ξ : E => ξ i) (hx0 hu_pos)
  have hNi : hwN.weakGrad x i = 0 := by
    exact congrArg (fun ξ : E => ξ i) (hxN hxN_le)
  simp [moserClippedPosPartWitness, huS, hw0, hwN, MemW1pWitness.add,
    MemW1pWitness.smul, h0i, hNi]

lemma moserClippedPosPartWitness_grad_zero_on_nonpos
    {u : E → ℝ} {s N : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hN : 0 ≤ N)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) s)),
      u x ≤ 0 →
        (moserClippedPosPartWitness (d := d) (u := u) (s := s) (N := N) hs hs1 hN hu1).weakGrad x =
          0 := by
  let Ω := Metric.ball (0 : E) s
  let huS : MemW1pWitness 2 u Ω :=
    hu1.restrict Metric.isOpen_ball (Metric.ball_subset_ball hs1)
  let hw0 : MemW1pWitness 2 (positivePartSub u 0) Ω :=
    positivePartSubMemW1pWitnessOnBall (d := d) (x₀ := (0 : E)) (s := s)
      hs huS 0 (moser_shiftApprox_on_ball_of_unitBall (d := d) (u := u) (s := s) (θ := 0) hs hs1
        hu1)
  let hwN : MemW1pWitness 2 (positivePartSub u N) Ω :=
    positivePartSubMemW1pWitnessOnBall (d := d) (x₀ := (0 : E)) (s := s)
      hs huS N (moser_shiftApprox_on_ball_of_unitBall (d := d) (u := u) (s := s) (θ := N) hs hs1
        hu1)
  have h0_zero := positivePartSub_grad_zero_on_sublevel (d := d) Metric.isOpen_ball hw0
  have hN_zero := positivePartSub_grad_zero_on_sublevel (d := d) Metric.isOpen_ball hwN
  filter_upwards [h0_zero, hN_zero] with x hx0 hxN hu_nonpos
  have hN_le : u x ≤ N := by linarith
  ext i
  have h0i : hw0.weakGrad x i = 0 := by
    exact congrArg (fun ξ : E => ξ i) (hx0 hu_nonpos)
  have hNi : hwN.weakGrad x i = 0 := by
    exact congrArg (fun ξ : E => ξ i) (hxN hN_le)
  simp [moserClippedPosPartWitness, huS, hw0, hwN, MemW1pWitness.add,
    MemW1pWitness.smul, h0i, hNi]

lemma moserClippedPosPartWitness_grad_zero_on_toplevel
    {u : E → ℝ} {s N : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hN : 0 ≤ N)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) s)),
      N ≤ u x →
        (moserClippedPosPartWitness (d := d) (u := u) (s := s) (N := N) hs hs1 hN hu1).weakGrad x =
          0 := by
  let Ω := Metric.ball (0 : E) s
  let : IsFiniteMeasure (volume.restrict Ω) := by
    dsimp [Ω]
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  let huS : MemW1pWitness 2 u Ω :=
    hu1.restrict Metric.isOpen_ball (Metric.ball_subset_ball hs1)
  let huSN : MemW1pWitness 2 (fun x => u x - N) Ω := huS.subConst Metric.isOpen_ball N
  let hw0 : MemW1pWitness 2 (positivePartSub u 0) Ω :=
    positivePartSubMemW1pWitnessOnBall (d := d) (x₀ := (0 : E)) (s := s)
      hs huS 0 (moser_shiftApprox_on_ball_of_unitBall (d := d) (u := u) (s := s) (θ := 0) hs hs1
        hu1)
  let hwN : MemW1pWitness 2 (positivePartSub u N) Ω :=
    positivePartSubMemW1pWitnessOnBall (d := d) (x₀ := (0 : E)) (s := s)
      hs huS N (moser_shiftApprox_on_ball_of_unitBall (d := d) (u := u) (s := s) (θ := N) hs hs1
        hu1)
  have h0_eq := positivePartSub_grad_eq_on_superlevel (d := d) Metric.isOpen_ball huS hw0
  have h0_zero := positivePartSub_grad_zero_on_sublevel (d := d) Metric.isOpen_ball hw0
  have hN_eq := positivePartSub_grad_eq_on_superlevel (d := d) Metric.isOpen_ball huS hwN
  have hN_zero := positivePartSub_grad_zero_on_sublevel (d := d) Metric.isOpen_ball hwN
  have hzN := huSN.weakGrad_ae_eq_zero_on_zeroSet Metric.isOpen_ball
  filter_upwards [h0_eq, h0_zero, hN_eq, hN_zero, ae_all_iff.2 hzN] with x hx0eq hx0zero hxNeq
    hxNzero hz hNu
  by_cases hlt : N < u x
  · have hu_pos : 0 < u x := by linarith
    ext i
    have h0i : huS.weakGrad x i = hw0.weakGrad x i := by
      exact congrArg (fun ξ : E => ξ i) (hx0eq hu_pos)
    have hNi : huS.weakGrad x i = hwN.weakGrad x i := by
      exact congrArg (fun ξ : E => ξ i) (hxNeq hlt)
    calc
      ((moserClippedPosPartWitness (d := d) (u := u) (s := s) (N := N) hs hs1 hN hu1).weakGrad x) i
          = hw0.weakGrad x i + (-1 : ℝ) * hwN.weakGrad x i := by
              simp [moserClippedPosPartWitness, huS, hw0, hwN, MemW1pWitness.add,
                MemW1pWitness.smul]
      _ = huS.weakGrad x i + (-1 : ℝ) * huS.weakGrad x i := by rw [← h0i, ← hNi]
      _ = 0 := by ring
  · have heq : u x = N := le_antisymm (not_lt.mp hlt) hNu
    ext i
    have huSi_zero : huS.weakGrad x i = 0 := by
      have hshift_zero : huSN.weakGrad x i = 0 := by
        exact hz i (by linarith [heq])
      simpa [huSN, MemW1pWitness.subConst] using hshift_zero
    have hNi : hwN.weakGrad x i = 0 := by
      have hxNarg : u x ≤ N := by
        rw [heq]
      exact congrArg (fun ξ : E => ξ i) (hxNzero hxNarg)
    have h0i : hw0.weakGrad x i = 0 := by
      by_cases hN0 : N = 0
      · subst hN0
        have hu_nonpos : u x ≤ 0 := by simpa using heq.le
        exact congrArg (fun ξ : E => ξ i) (hx0zero hu_nonpos)
      · have hN_pos : 0 < N := lt_of_le_of_ne hN (by simpa [eq_comm] using hN0)
        have hu_pos : 0 < u x := by linarith [heq, hN_pos]
        have h0eqi : huS.weakGrad x i = hw0.weakGrad x i := by
          exact congrArg (fun ξ : E => ξ i) (hx0eq hu_pos)
        linarith
    calc
      ((moserClippedPosPartWitness (d := d) (u := u) (s := s) (N := N) hs hs1 hN hu1).weakGrad x) i
          = hw0.weakGrad x i + (-1 : ℝ) * hwN.weakGrad x i := by
              simp [moserClippedPosPartWitness, huS, hw0, hwN, MemW1pWitness.add,
                MemW1pWitness.smul]
      _ = 0 + (-1 : ℝ) * 0 := by rw [h0i, hNi]
      _ = 0 := by ring


end DeGiorgi
end
end
-- ====== end DifferentialGeometry/External/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/ZeroTrace/Composition.lean ======
section


noncomputable section
open Set Filter MeasureTheory
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Topology ENNReal NNReal ContDiff

namespace DeGiorgi

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)


private theorem norm_gradLp_compSmoothBounded_le
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} (hu : MemW1pWitness 2 u Ω)
    (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ ∞ Φ) (hΦ0 : Φ 0 = 0)
    {L : ℝ≥0} (hL : ∀ x, ‖deriv Φ x‖ ≤ L) :
    ‖gradLpOfWitness (hu.compSmoothBounded hΩ Φ hΦ hΦ0 ⟨(L : ℝ), by simpa only [Real.norm_eq_abs] using hL⟩)‖ ≤
      (L : ℝ) * ‖gradLpOfWitness hu‖ := by
  rw [gradLpOfWitness, gradLpOfWitness, Lp.norm_toLp, Lp.norm_toLp]
  change (eLpNorm (fun x => deriv Φ (u x) • hu.weakGrad x) 2
    (volume.restrict Ω)).toReal ≤ (L : ℝ) *
      (eLpNorm hu.weakGrad 2 (volume.restrict Ω)).toReal
  rw [← ENNReal.coe_toReal L, ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hu.weakGrad_memLp.eLpNorm_ne_top)
  have hmono : eLpNorm (fun x => deriv Φ (u x) • hu.weakGrad x) 2
      (volume.restrict Ω) ≤
      eLpNorm (fun x => (L : ℝ) • hu.weakGrad x) 2 (volume.restrict Ω) := by
    apply eLpNorm_mono_ae
      ((hu.compSmoothBounded hΩ Φ hΦ hΦ0
        ⟨(L : ℝ), by simpa only [Real.norm_eq_abs] using hL⟩).weakGrad_memLp.aestronglyMeasurable)
    filter_upwards with x
    change ‖deriv Φ (u x) • hu.weakGrad x‖ ≤ ‖(L : ℝ) • hu.weakGrad x‖
    rw [norm_smul, norm_smul, Real.norm_of_nonneg L.coe_nonneg]
    exact mul_le_mul_of_nonneg_right (hL (u x)) (norm_nonneg _)
  apply hmono.trans_eq
  change eLpNorm ((L : ℝ) • hu.weakGrad) 2 (volume.restrict Ω) = _
  rw [eLpNorm_const_smul]
  simp only [Real.enorm_eq_ofReal_abs, abs_of_nonneg L.coe_nonneg, ENNReal.ofReal_coe_nnreal]

omit [NeZero d] in
private theorem norm_gradLp_add_le
    {Ω : Set E} {u v : E → ℝ} (hu : MemW1pWitness 2 u Ω) (hv : MemW1pWitness 2 v Ω) :
    ‖gradLpOfWitness (hu.add hv)‖ ≤ ‖gradLpOfWitness hu‖ + ‖gradLpOfWitness hv‖ := by
  have hEq : gradLpOfWitness (hu.add hv) = gradLpOfWitness hu + gradLpOfWitness hv := by
    exact MemLp.toLp_add hu.weakGrad_memLp hv.weakGrad_memLp
  rw [hEq]
  exact norm_add_le _ _

omit [NeZero d] in
private theorem eLpNorm_gradient_le_sum
    {Ω : Set E} (f : E → E) (hf : MemLp f 2 (volume.restrict Ω)) :
    eLpNorm f 2 (volume.restrict Ω) ≤
      ∑ j : Fin d, eLpNorm (fun x => f x j) 2 (volume.restrict Ω) := by
  classical
  have hn (v : E) : ‖v‖ ≤ ∑ j : Fin d, ‖v j‖ := by
    have hv : (∑ j : Fin d, EuclideanSpace.single j (v j)) = v := by ext; simp
    calc
      ‖v‖ = ‖∑ j : Fin d, EuclideanSpace.single j (v j)‖ := by rw [hv]
      _ ≤ ∑ j : Fin d, ‖EuclideanSpace.single j (v j)‖ := norm_sum_le _ _
      _ = _ := by simp only [PiLp.norm_single]
  calc
    eLpNorm f 2 (volume.restrict Ω) ≤
        eLpNorm (∑ j : Fin d, fun x => ‖f x j‖) 2 (volume.restrict Ω) :=
      eLpNorm_mono_real hf.aestronglyMeasurable
        (fun x => by simpa only [Finset.sum_apply] using hn (f x))
    _ ≤ ∑ j : Fin d, eLpNorm (fun x => ‖f x j‖) 2 (volume.restrict Ω) :=
      by
        simpa only [Finset.sum_apply] using
          (eLpNorm_sum_le (s := Finset.univ) (f := fun j => fun x => ‖f x j‖)
            (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      exact eLpNorm_norm _ ((hf.eval_piLp j).aestronglyMeasurable)

theorem MemW01p.comp_smooth_of_eq_zero_on_datum
    {Ω : Set E} (hΩ : IsOpen Ω) {u v : E → ℝ}
    (hu : MemW1pWitness 2 u Ω) (hvu : MemW01p 2 (fun x => v x - u x) Ω)
    (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ ∞ Φ) (hΦ0 : Φ 0 = 0)
    {L : ℝ≥0} (hL : ∀ x, ‖deriv Φ x‖ ≤ L)
    (hzero : ∀ᵐ x ∂volume.restrict Ω, Φ (u x) = 0) : MemW01p 2 (fun x => Φ (v x)) Ω := by
  classical
  obtain ⟨_, hd, φ, hφs, hφc, hφΩ, hφf, hφg⟩ := hvu
  let hφ (n : ℕ) : IsSmoothTestOn Ω (φ n) := ⟨hφs n, hφc n, hφΩ n⟩
  let hφw (n : ℕ) := smoothTestWitness hΩ (hφ n)
  have hlimGrad : Tendsto (fun n => gradLpOfWitness (hφw n)) atTop
      (𝓝 (gradLpOfWitness hd)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (f_ℒp := fun n => (hφw n).weakGrad_memLp) (f_lim_ℒp := hd.weakGrad_memLp)).mpr
    have hsum : Tendsto (fun n => ∑ j : Fin d, eLpNorm
        (fun x => (hφw n).weakGrad x j - hd.weakGrad x j) 2 (volume.restrict Ω)) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero, hφw, smoothTestWitness, smoothGradField,
        PiLp.toLp_apply] using
        tendsto_finsetSum Finset.univ (fun j _ => hφg j)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    intro n
    exact eLpNorm_gradient_le_sum _ ((hφw n).weakGrad_memLp.sub hd.weakGrad_memLp)
  obtain ⟨B, hB⟩ := hlimGrad.norm.bddAbove_range
  have hB' (n : ℕ) : ‖gradLpOfWitness (hφw n)‖ ≤ B := hB (mem_range_self n)
  let b := fun x => if Φ (u x) = 0 then u x else 0
  have hbeq : b =ᵐ[volume.restrict Ω] u := hzero.mono fun x hx => by
    dsimp only [b]
    rw [ite_eq_left hx]
  have hbzero (x : E) : Φ (b x) = 0 := by
    dsimp only [b]
    split_ifs with hx
    · exact hx
    · exact hΦ0
  let hb : MemW1pWitness 2 b Ω := hu.congr hbeq.symm
  let fn : ℕ → E → ℝ := fun n x => Φ (b x + φ n x)
  let hfn (n : ℕ) : MemW1pWitness 2 (fn n) Ω :=
    (hb.add (hφw n)).compSmoothBounded hΩ Φ hΦ hΦ0 ⟨(L : ℝ), by simpa only [Real.norm_eq_abs] using hL⟩
  have hfnSupport (n : ℕ) : tsupport (fn n) ⊆ tsupport (φ n) := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    apply Classical.byContradiction
    intro hxφ
    have hφzero := image_eq_zero_of_notMem_tsupport hxφ
    have hfnzero : fn n x = 0 := by
      dsimp only [fn]
      rw [hφzero, add_zero]
      exact hbzero x
    exact hx hfnzero
  have hfn0 (n : ℕ) : MemW01p 2 (fn n) Ω := by
    simpa only [ENNReal.ofReal_ofNat] using
      memW01p_of_memW1p_of_tsupport_subset hΩ (by norm_num : (1 : ℝ) < 2)
      (by simpa using (hfn n).memW1p)
      ((hφc n).of_isClosed_subset (isClosed_tsupport _) (hfnSupport n))
      ((hfnSupport n).trans (hφΩ n))
  let hv : MemW1pWitness 2 v Ω := (hu.add hd).congr (Eventually.of_forall fun x => by ring)
  let hΦv : MemW1pWitness 2 (fun x => Φ (v x)) Ω := hv.compSmoothBounded hΩ Φ hΦ hΦ0 ⟨(L : ℝ), by simpa only [Real.norm_eq_abs] using hL⟩
  have hLip : LipschitzWith L Φ := lipschitzWith_of_nnnorm_deriv_le
    (hΦ.differentiable (by simp)) (fun x => by exact_mod_cast hL x)
  have hfunlim : Tendsto (fun n => eLpNorm (fun x => fn n x - Φ (v x)) 2
      (volume.restrict Ω)) atTop (𝓝 0) := by
    have hm := ENNReal.Tendsto.const_mul (a := (L : ℝ≥0∞)) hφf
      (Or.inr ENNReal.coe_ne_top)
    simp only [mul_zero] at hm
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm (fun _ => zero_le)
    intro n
    calc
      eLpNorm (fun x => fn n x - Φ (v x)) 2 (volume.restrict Ω) ≤
          eLpNorm (fun x => (L : ℝ) * (φ n x - (v x - u x))) 2 (volume.restrict Ω) := by
        apply eLpNorm_mono_ae
          ((hfn n).memLp.sub hΦv.memLp).aestronglyMeasurable
        filter_upwards [hbeq] with x hx
        have hh := hLip.dist_le_mul (b x + φ n x) (v x)
        rw [hx] at hh
        have heq : u x + φ n x - v x = φ n x - (v x - u x) := by ring
        change ‖Φ (b x + φ n x) - Φ (v x)‖ ≤
          ‖(L : ℝ) * (φ n x - (v x - u x))‖
        rw [hx]
        simpa only [Real.dist_eq, heq, norm_mul,
          Real.norm_eq_abs, abs_of_nonneg L.coe_nonneg] using hh
      _ = (L : ℝ≥0∞) * eLpNorm (fun x => φ n x - (v x - u x)) 2 (volume.restrict Ω) := by
        change eLpNorm ((L : ℝ) • (fun x => φ n x - (v x - u x))) 2 _ = _
        rw [eLpNorm_const_smul]
        simp only [Real.enorm_eq_ofReal_abs, abs_of_nonneg L.coe_nonneg,
          ENNReal.ofReal_coe_nnreal]
  have hbound (n : ℕ) : ‖gradLpOfWitness (Classical.choose (hfn0 n).2)‖ ≤
      (L : ℝ) * (‖gradLpOfWitness hb‖ + B) := by
    have heq : gradLpOfWitness (Classical.choose (hfn0 n).2) = gradLpOfWitness (hfn n) := by
      apply MemLp.toLp_congr
      exact MemW1pWitness.ae_eq hΩ (Classical.choose (hfn0 n).2) (hfn n)
    rw [heq]
    exact (norm_gradLp_compSmoothBounded_le hΩ (hb.add (hφw n)) Φ hΦ hΦ0 hL).trans
      (mul_le_mul_of_nonneg_left ((norm_gradLp_add_le hb (hφw n)).trans
        (add_le_add_right (hB' n) _)) L.coe_nonneg)
  exact (exists_weakly_convergent_gradients_of_tendsto_L2
    hΩ hfn0 hΦv.memLp hbound hfunlim).1

end DeGiorgi

end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ ι

private theorem eLpNorm_vector_le_sum
    {J : Type*} [Fintype J] {Ω : Set E}
    (f : E → EuclideanSpace ℝ J) (hf : MemLp f 2 (volume.restrict Ω)) :
    eLpNorm f 2 (volume.restrict Ω) ≤ ∑ j : J, eLpNorm (fun x => f x j) 2 (volume.restrict Ω) := by
  classical
  have hn (v : EuclideanSpace ℝ J) : ‖v‖ ≤ ∑ j : J, ‖v j‖ := by
    have hv : (∑ j : J, EuclideanSpace.single j (v j)) = v := by ext; simp
    calc
      ‖v‖ = ‖∑ j : J, EuclideanSpace.single j (v j)‖ := by rw [hv]
      _ ≤ ∑ j : J, ‖EuclideanSpace.single j (v j)‖ := norm_sum_le _ _
      _ = _ := by simp only [PiLp.norm_single]
  calc
    eLpNorm f 2 (volume.restrict Ω) ≤
        eLpNorm (∑ j : J, fun x => ‖f x j‖) 2 (volume.restrict Ω) :=
      eLpNorm_mono_real hf.aestronglyMeasurable
        (fun x => by simpa only [Finset.sum_apply] using hn (f x))
    _ ≤ ∑ j : J, eLpNorm (fun x => ‖f x j‖) 2 (volume.restrict Ω) :=
      by
        simpa only [Finset.sum_apply] using
          (eLpNorm_sum_le (s := Finset.univ) (f := fun j => fun x => ‖f x j‖)
            (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      exact eLpNorm_norm _ ((hf.eval_piLp j).aestronglyMeasurable)

private theorem exists_smooth_h01_approximation_bounded_gradient
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : DeGiorgi.MemW01p 2 u Ω) :
    ∃ (φ : ℕ → E → ℝ) (B : ℝ),
      ∃ ht : ∀ n, DeGiorgi.IsSmoothTestOn Ω (φ n),
      Tendsto (fun n => eLpNorm (fun x => φ n x - u x) 2 (volume.restrict Ω)) atTop (𝓝 0) ∧
      (∀ n, ‖DeGiorgi.gradLpOfWitness (DeGiorgi.smoothTestWitness hΩ (ht n))‖ ≤ B) := by
  classical
  obtain ⟨_, hw, φ, hφs, hφc, hφΩ, hφf, hφg⟩ := hu
  let ht (n : ℕ) : DeGiorgi.IsSmoothTestOn Ω (φ n) := ⟨hφs n, hφc n, hφΩ n⟩
  have hlim : Tendsto (fun n => DeGiorgi.gradLpOfWitness (DeGiorgi.smoothTestWitness hΩ (ht n)))
      atTop (𝓝 (DeGiorgi.gradLpOfWitness hw)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (f_ℒp := fun n => (DeGiorgi.smoothTestWitness hΩ (ht n)).weakGrad_memLp)
      (f_lim_ℒp := hw.weakGrad_memLp)).mpr
    have hsum : Tendsto (fun n => ∑ j : Fin d, eLpNorm
        (fun x => DeGiorgi.smoothGradField (φ n) x j - hw.weakGrad x j) 2
          (volume.restrict Ω)) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero, DeGiorgi.smoothGradField, PiLp.toLp_apply] using
        tendsto_finsetSum Finset.univ (fun j _ => hφg j)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    intro n
    exact eLpNorm_vector_le_sum _
      ((DeGiorgi.smoothTestWitness hΩ (ht n)).weakGrad_memLp.sub hw.weakGrad_memLp)
  obtain ⟨B, hB⟩ := hlim.norm.bddAbove_range
  exact ⟨φ, B, ht, hφf, fun n => hB (mem_range_self n)⟩

private theorem eLpNorm_comp_gradient_le
    {κ : Type*} [Fintype κ] {c : E} {a : ℝ} {u : E → F}
    (hu : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => u x i) (Metric.ball c a))
    (T : F → EuclideanSpace ℝ κ)
    (hT : ∀ k, DeGiorgi.MemW1pWitness 2 (fun x => T (u x) k) (Metric.ball c a))
    (hG : ∀ k x j, (hT k).weakGrad x j =
      (fderiv ℝ T (u x) (WithLp.toLp 2 (fun i => (hu i).weakGrad x j))) k)
    {C : ℝ} (hC : ∀ y, ‖fderiv ℝ T y‖ ≤ C) (k : κ) :
    eLpNorm (hT k).weakGrad 2 (volume.restrict (Metric.ball c a)) ≤
      (d : ℝ≥0∞) * ENNReal.ofReal C *
        ∑ i : ι, eLpNorm (hu i).weakGrad 2 (volume.restrict (Metric.ball c a)) := by
  have hC0 : 0 ≤ C := (norm_nonneg (fderiv ℝ T 0)).trans (hC 0)
  apply (eLpNorm_vector_le_sum _ (hT k).weakGrad_memLp).trans
  have hcol (j : Fin d) : eLpNorm (fun x => (hT k).weakGrad x j) 2
      (volume.restrict (Metric.ball c a)) ≤
      ENNReal.ofReal C * ∑ i : ι, eLpNorm (hu i).weakGrad 2
        (volume.restrict (Metric.ball c a)) := by
    let G := fun x => (WithLp.toLp 2 (fun i => (hu i).weakGrad x j) : F)
    have hGm : MemLp G 2 (volume.restrict (Metric.ball c a)) :=
      MemLp.of_eval_piLp fun i => (hu i).weakGrad_component_memLp j
    have hGnorm : eLpNorm G 2 (volume.restrict (Metric.ball c a)) ≤
        ∑ i : ι, eLpNorm (hu i).weakGrad 2 (volume.restrict (Metric.ball c a)) := by
      apply (eLpNorm_vector_le_sum G hGm).trans
      apply Finset.sum_le_sum
      intro i hi
      exact eLpNorm_mono_ae ((hu i).weakGrad_component_memLp j).aestronglyMeasurable
        (Eventually.of_forall fun x => PiLp.norm_apply_le ((hu i).weakGrad x) j)
    have hh : eLpNorm (fun x => (hT k).weakGrad x j) 2
        (volume.restrict (Metric.ball c a)) ≤ ENNReal.ofReal C *
        eLpNorm G 2 (volume.restrict (Metric.ball c a)) := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((hT k).weakGrad_component_memLp j).aestronglyMeasurable
      filter_upwards with x
      rw [hG k x j]
      exact (PiLp.norm_apply_le _ k).trans
        (((fderiv ℝ T (u x)).le_opNorm (G x)).trans
          (mul_le_mul_of_nonneg_right (hC (u x)) (norm_nonneg _)))
    exact hh.trans (mul_le_mul_right hGnorm _)
  have hh := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) => hcol j)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_assoc] using hh

theorem memW01p_comp_sub_of_bounded_fderiv
    [NeZero d] {κ : Type*} [Fintype κ] {c : E} {a : ℝ} {u v : E → F}
    (hu : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => u x i) (Metric.ball c a))
    (hvu : ∀ i, DeGiorgi.MemW01p 2 (fun x => v x i - u x i) (Metric.ball c a))
    (T : F → EuclideanSpace ℝ κ) (hT : ContDiff ℝ 1 T)
    {C : ℝ} (hC : ∀ y, ‖fderiv ℝ T y‖ ≤ C) :
    ∀ k, DeGiorgi.MemW01p 2 (fun x => T (v x) k - T (u x) k) (Metric.ball c a) := by
  classical
  let Ω := Metric.ball c a
  have hΩ : IsOpen Ω := Metric.isOpen_ball
  have hC0 : 0 ≤ C := (norm_nonneg (fderiv ℝ T 0)).trans (hC 0)
  let L : ℝ≥0 := NNReal.mk C hC0
  have hLip : LipschitzWith L T := lipschitzWith_of_nnnorm_fderiv_le
    (hT.differentiable one_ne_zero) hC
  choose φ B ht hφlim hφbound using fun i =>
    exists_smooth_h01_approximation_bounded_gradient hΩ (hvu i)
  let hφw (i : ι) (n : ℕ) := DeGiorgi.smoothTestWitness hΩ (ht i n)
  let φv (n : ℕ) : E → F := fun x => WithLp.toLp 2 fun i => φ i n x
  let s (n : ℕ) : E → F := fun x => u x + φv n x
  let hs (n : ℕ) (i : ι) : DeGiorgi.MemW1pWitness 2 (fun x => s n x i) Ω :=
    (hu i).add (hφw i n)
  let hv (i : ι) : DeGiorgi.MemW1pWitness 2 (fun x => v x i) Ω :=
    ((hu i).add (DeGiorgi.MemW1p.someWitness (hvu i).memW1p)).congr
      (Eventually.of_forall fun x => by ring)
  obtain ⟨hTu, hTug⟩ := exists_memW1pWitnesses_comp_contDiff_on_ball_of_bounded_fderiv hu T hT hC
  obtain ⟨hTv, hTvg⟩ := exists_memW1pWitnesses_comp_contDiff_on_ball_of_bounded_fderiv hv T hT hC
  have hcomps (n : ℕ) :=
    exists_memW1pWitnesses_comp_contDiff_on_ball_of_bounded_fderiv (hs n) T hT hC
  choose hTs hTsg using hcomps
  let fn (n : ℕ) : E → EuclideanSpace ℝ κ := fun x => T (s n x) - T (u x)
  let f : E → EuclideanSpace ℝ κ := fun x => T (v x) - T (u x)
  let hfn (n : ℕ) (k : κ) : DeGiorgi.MemW1pWitness 2 (fun x => fn n x k) Ω :=
    ((hTs n k).add ((hTu k).smul (-1))).congr (Eventually.of_forall fun x => by
      change T (s n x) k + -1 * T (u x) k = T (s n x) k - T (u x) k
      ring)
  let hf (k : κ) : DeGiorgi.MemW1pWitness 2 (fun x => f x k) Ω :=
    ((hTv k).add ((hTu k).smul (-1))).congr (Eventually.of_forall fun x => by
      change T (v x) k + -1 * T (u x) k = T (v x) k - T (u x) k
      ring)
  have hfn0 (n : ℕ) (k : κ) : DeGiorgi.MemW01p 2 (fun x => fn n x k) Ω := by
    let K := ⋃ i : ι, tsupport (φ i n)
    have hK : IsCompact K := isCompact_iUnion fun i => (ht i n).2.1
    have hsupp : tsupport (fun x => fn n x k) ⊆ K := by
      apply closure_minimal _ hK.isClosed
      intro x hx
      by_contra hxK
      have hφx (i : ι) : φ i n x = 0 := image_eq_zero_of_notMem_tsupport
        (fun hi => hxK (mem_iUnion.mpr ⟨i, hi⟩))
      have hsx : s n x = u x := by
        ext i
        change u x i + φ i n x = u x i
        rw [hφx i, add_zero]
      exact hx (by change T (s n x) k - T (u x) k = 0; rw [hsx, sub_self])
    have hKΩ : K ⊆ Ω := iUnion_subset fun i => (ht i n).2.2
    simpa only [ENNReal.ofReal_ofNat] using
      DeGiorgi.memW01p_of_memW1p_of_tsupport_subset hΩ (by norm_num : (1 : ℝ) < 2)
        (by simpa only [ENNReal.ofReal_ofNat] using (hfn n k).memW1p)
        (hK.of_isClosed_subset (isClosed_tsupport _) hsupp) (hsupp.trans hKΩ)
  have hsm (n : ℕ) : MemLp (s n) 2 (volume.restrict Ω) :=
    MemLp.of_eval_piLp fun i => (hs n i).memLp
  have hvm : MemLp v 2 (volume.restrict Ω) := MemLp.of_eval_piLp fun i => (hv i).memLp
  have hsLim : Tendsto (fun n => eLpNorm (fun x => s n x - v x) 2 (volume.restrict Ω))
      atTop (𝓝 0) := by
    have hsum := tendsto_finsetSum Finset.univ (fun i _ => hφlim i)
    simp only [Finset.sum_const_zero] at hsum
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    intro n
    have hh := eLpNorm_vector_le_sum (fun x => s n x - v x) ((hsm n).sub hvm)
    apply hh.trans_eq
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    funext x
    change u x i + φ i n x - v x i = φ i n x - (v x i - u x i)
    ring
  have hfnLim : Tendsto (fun n => eLpNorm (fun x => fn n x - f x) 2 (volume.restrict Ω))
      atTop (𝓝 0) := by
    have hlim := ENNReal.Tendsto.const_mul (a := (L : ℝ≥0∞)) hsLim (Or.inr ENNReal.coe_ne_top)
    simp only [mul_zero] at hlim
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    intro n
    change eLpNorm (fun x => (T (s n x) - T (u x)) - (T (v x) - T (u x))) 2 _ ≤ _
    simp only [sub_sub_sub_cancel_right]
    have hTsm : MemLp (fun x => T (s n x)) 2 (volume.restrict Ω) :=
      MemLp.of_eval_piLp fun k => (hTs n k).memLp
    have hTvm : MemLp (fun x => T (v x)) 2 (volume.restrict Ω) :=
      MemLp.of_eval_piLp fun k => (hTv k).memLp
    simpa only [ENNReal.ofReal_coe_nnreal] using
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (f := fun x => T (s n x) - T (v x))
        (g := fun x => s n x - v x) (c := (L : ℝ))
        ((hTsm.sub hTvm).aestronglyMeasurable)
        (by
          filter_upwards with x
          exact hLip.norm_sub_le (s n x) (v x)) 2)
  let S : ℝ≥0∞ := ∑ i : ι, ENNReal.ofReal (‖DeGiorgi.gradLpOfWitness (hu i)‖ + B i)
  have hS : S ≠ (⊤ : ℝ≥0∞) := ENNReal.sum_ne_top.mpr fun i _ => ENNReal.ofReal_ne_top
  have hsource (n : ℕ) : (∑ i : ι, eLpNorm (hs n i).weakGrad 2 (volume.restrict Ω)) ≤ S := by
    apply Finset.sum_le_sum
    intro i hi
    have heq : DeGiorgi.gradLpOfWitness (hs n i) =
        DeGiorgi.gradLpOfWitness (hu i) + DeGiorgi.gradLpOfWitness (hφw i n) :=
      MemLp.toLp_add (hu i).weakGrad_memLp (hφw i n).weakGrad_memLp
    have hn : ‖DeGiorgi.gradLpOfWitness (hs n i)‖ ≤ ‖DeGiorgi.gradLpOfWitness (hu i)‖ + B i := by
      rw [heq]
      exact (norm_add_le _ _).trans (add_le_add_right (hφbound i n) _)
    rw [← Lp.enorm_toLp (hs n i).weakGrad_memLp]
    simpa only [enorm_eq_nnnorm, ENNReal.coe_nnreal_eq, coe_nnnorm,
      DeGiorgi.gradLpOfWitness] using ENNReal.ofReal_le_ofReal hn
  have htarget (n : ℕ) (k : κ) : eLpNorm (hTs n k).weakGrad 2 (volume.restrict Ω) ≤
      (d : ℝ≥0∞) * ENNReal.ofReal C * S :=
    (eLpNorm_comp_gradient_le (hs n) T (hTs n) (hTsg n) hC k).trans
      (mul_le_mul_right (hsource n) _)
  intro k
  let R : ℝ≥0∞ := (d : ℝ≥0∞) * ENNReal.ofReal C * S +
    eLpNorm (hTu k).weakGrad 2 (volume.restrict Ω)
  have hR : R ≠ (⊤ : ℝ≥0∞) := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hS,
      (hTu k).weakGrad_memLp.eLpNorm_ne_top⟩
  have hbound (n : ℕ) : ‖DeGiorgi.gradLpOfWitness (Classical.choose (hfn0 n k).2)‖ ≤ R.toReal := by
    have heq : DeGiorgi.gradLpOfWitness (Classical.choose (hfn0 n k).2) =
        DeGiorgi.gradLpOfWitness (hfn n k) := by
      apply MemLp.toLp_congr
      exact DeGiorgi.MemW1pWitness.ae_eq hΩ (Classical.choose (hfn0 n k).2) (hfn n k)
    rw [heq, DeGiorgi.gradLpOfWitness, Lp.norm_toLp]
    apply ENNReal.toReal_mono hR
    have he : (hfn n k).weakGrad = (hTs n k).weakGrad - (hTu k).weakGrad := by
      funext x
      change (hTs n k).weakGrad x + -1 • (hTu k).weakGrad x = _
      simp only [neg_one_smul, Pi.sub_apply, sub_eq_add_neg]
    rw [he]
    exact (eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
      (add_le_add_left (htarget n k) _)
  have hlimk : Tendsto (fun n => eLpNorm (fun x => fn n x k - f x k) 2
      (volume.restrict Ω)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfnLim (fun _ => zero_le)
      (fun n => eLpNorm_mono_ae ((hfn n k).memLp.sub (hf k).memLp).aestronglyMeasurable
        (Eventually.of_forall fun x => PiLp.norm_apply_le (fn n x - f x) k))
  exact (exists_weakly_convergent_gradients_of_tendsto_L2 hΩ (fun n => hfn0 n k)
    (hf k).memLp hbound hlimk).1

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal

namespace DeGiorgi

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem MemW01p.congr
    {p : ℝ≥0∞} {Ω : Set E} {u v : E → ℝ}
    (hu : MemW01p p u Ω) (huv : u =ᵐ[volume.restrict Ω] v) : MemW01p p v Ω := by
  obtain ⟨_, hw, φ, hφs, hφc, hφΩ, hφf, hφg⟩ := hu
  let hv := hw.congr huv
  refine ⟨hv.memW1p, hv, φ, hφs, hφc, hφΩ, ?_, hφg⟩
  have heq (n : ℕ) : eLpNorm (fun x => φ n x - v x) p (volume.restrict Ω) =
      eLpNorm (fun x => φ n x - u x) p (volume.restrict Ω) := by
    apply eLpNorm_congr_ae
    exact huv.symm.mono fun x hx => by dsimp only; rw [hx]
  simpa only [heq] using hφf

end DeGiorgi

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/ZeroTrace/Composition.lean ======
