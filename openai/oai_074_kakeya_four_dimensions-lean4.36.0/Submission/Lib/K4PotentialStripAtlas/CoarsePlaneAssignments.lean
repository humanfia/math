/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/CoarsePlaneAssignments.lean.
   General chart/strip export; earlier provenance is retained below. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4PotentialStripAtlas.Narrowing.StripObservation
import Submission.Lib.K4VelocityStrips.StripBins
import Submission.Lib.K4PotentialStripAtlas.Narrowing.StripObservation

namespace Submission.Lib.K4PotentialStripAtlas.CoarsePlaneAssignments
open Submission.Lib.K4PotentialPlaneMenus

open MvPolynomial Set MeasureTheory
open Submission.Lib.K4ChartLifting Submission.Lib.K4XInterface
open scoped RealInnerProductSpace

noncomputable section

def interceptPolynomial (F : Frame) (s K : ℝ) : MvPolynomial (Fin 6) ℝ :=
  C K * (F.normCoeffPoly 4 - C s * F.normCoeffPoly 3)

theorem interceptPolynomial_degree (F : Frame) (s K : ℝ) :
    (interceptPolynomial F s K).totalDegree ≤ 1 :=
  deg1_C_mul K (deg1_sub (F.totalDegree_normCoeffPoly_le 4)
    (deg1_C_mul s (F.totalDegree_normCoeffPoly_le 3)))

theorem eval_interceptPolynomial (F : Frame) (s K : ℝ) (l : Line) :
    eval l.2 (interceptPolynomial F s K) =
      K * ((F.normTraj l).2 4 - s * (F.normTraj l).2 3) := by
  have hf (i : Fin 6) : eval l.2 (F.normCoeffPoly i) = F.normCoeff l.2 i :=
    congrFun (F.eval_normCoeffPoly l.2) i
  simp [interceptPolynomial, Frame.normTraj, hf]

/-- Fine template directions may be arbitrarily numerous. Only their
coarse slope/intercept code is used as the eventual chart label. -/
def assignment {m : ℕ} (F : Frame) (P : MvPolynomial (Fin 3) ℝ) (q : ℕ)
    (slope : Fin m → ℝ) (ε K : ℝ) (code : ℤ × ℤ) : Set Line :=
  {l | ∃ i, ⌊K * slope i⌋ = code.1 ∧
    l ∈ TrajectoryPlaneTemplates.midpointPlaneGood F P q ![1, slope i] ε ∧
    ⌊eval l.2 (interceptPolynomial F (slope i) K)⌋ = code.2}

theorem assignment_format {m : ℕ} (F : Frame) (P : MvPolynomial (Fin 3) ℝ)
    (q : ℕ) (hq : 1 ≤ q) (hP : P.totalDegree ≤ q)
    (slope : Fin m → ℝ) (ε K : ℝ) (code : ℤ × ℤ) (copy : ℕ) :
    gfmt 6 ((m : ℝ) * (2 * ((q : ℝ) + 1) ^ 2 + 2)) q
      {z | (copy, z) ∈ assignment F P q slope ε K code} := by
  let S (i : Fin m) : Set (Fin 6 → ℝ) :=
    {z | (copy, z) ∈ TrajectoryPlaneTemplates.midpointPlaneGood F P q ![1, slope i] ε} ∩
      {z | ⌊eval z (interceptPolynomial F (slope i) K)⌋ = code.2}
  have hS (i : Fin m) : gfmt 6 (2 * ((q : ℝ) + 1) ^ 2 + 2) q (S i) := by
    have hgood := TrajectoryPlaneTemplates.midpointPlaneGood_format F P q hP ![1, slope i] ε copy
    have hf := Submission.Lib.K4ScalarCoreTools.Finalization.fmt_floor_eq
      (interceptPolynomial F (slope i) K) ((interceptPolynomial_degree F _ _).trans hq) code.2
    simpa only [max_self] using gfmt_inter hgood hf
  have hh := Submission.Lib.K4ScalarCoreTools.Finalization.fmt_rule_uniform
    S (2 * ((q : ℝ) + 1) ^ 2 + 2) hS
    (fun b => ∃ i, ⌊K * slope i⌋ = code.1 ∧ b i)
  change gfmt 6 ((Fintype.card (Fin m) : ℝ) * (2 * ((q : ℝ) + 1) ^ 2 + 2)) q
    {z | ∃ i, ⌊K * slope i⌋ = code.1 ∧ z ∈ S i} at hh
  simpa only [Fintype.card_fin, assignment, S, mem_inter_iff, mem_ofPred_eq] using hh

theorem measurableSet_assignment {m : ℕ} (F : Frame) (P : MvPolynomial (Fin 3) ℝ)
    (q : ℕ) (hP : P.totalDegree ≤ q) (slope : Fin m → ℝ) (ε K : ℝ)
    (code : ℤ × ℤ) : MeasurableSet (assignment F P q slope ε K code) := by
  have heq : assignment F P q slope ε K code = (⋃ i : Fin m, {l : Line | ⌊K * slope i⌋ = code.1 ∧
    l ∈ TrajectoryPlaneTemplates.midpointPlaneGood F P q ![1, slope i] ε ∧
    ⌊eval l.2 (interceptPolynomial F (slope i) K)⌋ = code.2}) := by
    ext l
    simp only [assignment, mem_iUnion, mem_ofPred_eq]
  rw [heq]
  apply MeasurableSet.iUnion
  intro i
  by_cases hi : ⌊K * slope i⌋ = code.1
  · simp only [hi, true_and]
    simp only [Set.ofPred_and, Set.ofPred_mem_eq]
    apply (TrajectoryPlaneTemplates.measurableSet_midpointPlaneGood F P q hP _ ε).inter
    exact (measurableSet_eq_fun
      (((interceptPolynomial F (slope i) K).continuous_eval.measurable.comp measurable_snd).floor)
      measurable_const)
  · simp only [hi, false_and, ofPred_false]
    exact MeasurableSet.empty

theorem assignment_witness {m : ℕ} (F : Frame) (P : MvPolynomial (Fin 3) ℝ)
    (q : ℕ) (slope : Fin m → ℝ) (ε K : ℝ) (code : ℤ × ℤ)
    {l : Line} (hl : l ∈ assignment F P q slope ε K code) :
    ∃ i, l ∈ TrajectoryPlaneTemplates.midpointPlaneGood F P q ![1, slope i] ε ∧
      code = (⌊K * slope i⌋,
        ⌊K * ((F.normTraj l).2 4 - slope i * (F.normTraj l).2 3)⌋) := by
  obtain ⟨i, hs, hg, hb⟩ := hl
  refine ⟨i, hg, Prod.ext hs.symm ?_⟩
  rw [eval_interceptPolynomial] at hb
  exact hb.symm

/-- Coarse-code membership forces the velocity into the advertised whole
strip, independently of which finer certified template supplied it. -/
theorem assignment_raw_strip {m : ℕ} (F : Frame) (P : MvPolynomial (Fin 3) ℝ)
    (q : ℕ) (slope : Fin m → ℝ) (ε K B : ℝ) (code : ℤ × ℤ)
    (hK : 0 < K) (hB : 0 ≤ B) {l : Line}
    (hl : l ∈ assignment F P q slope ε K code)
    (hv : |(F.normTraj l).2 3| ≤ B) :
    |(F.normTraj l).2 4 - ((code.1 : ℝ) / K) * (F.normTraj l).2 3 -
      (code.2 : ℝ) / K| ≤ (1 + B) / K := by
  obtain ⟨i, hg, hc⟩ := assignment_witness F P q slope ε K code hl
  have hround (z : ℝ) : |z - (⌊K * z⌋ : ℝ) / K| ≤ K⁻¹ := by
    have hh := Submission.Lib.K4VelocityStrips.midpoint_floor_center_bound (inv_pos.mpr hK) z
    simpa only [div_inv_eq_mul, inv_inv, mul_comm, div_eq_mul_inv] using hh
  have hs := hround (slope i)
  have hb := hround ((F.normTraj l).2 4 - slope i * (F.normTraj l).2 3)
  rw [hc]
  change |(F.normTraj l).2 4 - (⌊K * slope i⌋ : ℝ) / K * (F.normTraj l).2 3 -
    (⌊K * ((F.normTraj l).2 4 - slope i * (F.normTraj l).2 3)⌋ : ℝ) / K| ≤ _
  calc
    _ = |((F.normTraj l).2 4 - slope i * (F.normTraj l).2 3 -
          (⌊K * ((F.normTraj l).2 4 - slope i * (F.normTraj l).2 3)⌋ : ℝ) / K) +
        (slope i - (⌊K * slope i⌋ : ℝ) / K) * (F.normTraj l).2 3| := by congr 1; ring
    _ ≤ K⁻¹ + K⁻¹ * B := (abs_add_le _ _).trans
      (add_le_add hb (by rw [abs_mul]; exact mul_le_mul hs hv (abs_nonneg _) (by positivity)))
    _ = (1 + B) / K := by ring

def rawNormal (K : ℝ) (code : ℤ × ℤ) : Plane :=
  WithLp.toLp 2 ![-((code.1 : ℝ) / K), 1]

def normal (K : ℝ) (code : ℤ × ℤ) : Plane :=
  ‖rawNormal K code‖⁻¹ • rawNormal K code

def tangent (K : ℝ) (code : ℤ × ℤ) : Plane :=
  ‖rawNormal K code‖⁻¹ • WithLp.toLp 2 ![1, (code.1 : ℝ) / K]

def offset (K : ℝ) (code : ℤ × ℤ) : ℝ :=
  ‖rawNormal K code‖⁻¹ * ((code.2 : ℝ) / K)

theorem one_le_norm_rawNormal (K : ℝ) (code : ℤ × ℤ) : 1 ≤ ‖rawNormal K code‖ := by
  simpa only [rawNormal, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero,
    Real.norm_eq_abs, abs_one] using PiLp.norm_apply_le (rawNormal K code) (1 : Fin 2)

theorem norm_normal (K : ℝ) (code : ℤ × ℤ) : ‖normal K code‖ = 1 := by
  have hn : ‖rawNormal K code‖ ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_norm_rawNormal K code))
  rw [normal, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn]

theorem norm_tangent (K : ℝ) (code : ℤ × ℤ) : ‖tangent K code‖ = 1 := by
  have he : ‖(WithLp.toLp 2 ![1, (code.1 : ℝ) / K] : Plane)‖ = ‖rawNormal K code‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp only [rawNormal, Fin.sum_univ_two, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, abs_neg, sq_abs]
    congr 1
    ring
  rw [tangent, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, he]
  exact inv_mul_cancel₀ (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_norm_rawNormal K code)))

theorem inner_tangent_normal (K : ℝ) (code : ℤ × ℤ) :
    inner ℝ (tangent K code) (normal K code) = 0 := by
  simp only [tangent, normal, inner_smul_left, inner_smul_right, starRingEnd_apply,
    star_trivial, rawNormal, PiLp.inner_apply, Fin.sum_univ_two, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, real_inner_comm, RCLike.inner_apply,
    conj_trivial]
  ring

def nativeVelocity (F : Frame) (l : Line) : Plane :=
  WithLp.toLp 2 ![(F.normTraj l).2 3, (F.normTraj l).2 4]

theorem nativeVelocity_eq_packetVelocity (F : Frame) (l : Line) :
    nativeVelocity F l = Narrowing.packetVelocity F.q F.D F.u l := by
  ext i
  fin_cases i <;> simp [nativeVelocity, Narrowing.packetVelocity, Frame.normTraj,
    Frame.normCoeff, gv, Matrix.toLpLin_apply, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- The rounded assignment has a genuine unit normal and the same strip
radius for every fine template that supplied its certificate. -/
theorem assignment_strip {m : ℕ} (F : Frame) (P : MvPolynomial (Fin 3) ℝ)
    (q : ℕ) (slope : Fin m → ℝ) (ε K B : ℝ) (code : ℤ × ℤ)
    (hK : 0 < K) (hB : 0 ≤ B) {l : Line}
    (hl : l ∈ assignment F P q slope ε K code)
    (hv : |(F.normTraj l).2 3| ≤ B) :
    |inner ℝ (Narrowing.packetVelocity F.q F.D F.u l) (normal K code) - offset K code| ≤
      (1 + B) / K := by
  have hn := one_le_norm_rawNormal K code
  have hn0 : 0 < ‖rawNormal K code‖ := lt_of_lt_of_le zero_lt_one hn
  have hi : ‖rawNormal K code‖⁻¹ ≤ 1 := (inv_le_one₀ hn0).mpr hn
  have hr : 0 ≤ (1 + B) / K := by positivity
  rw [← nativeVelocity_eq_packetVelocity]
  have heq : inner ℝ (nativeVelocity F l) (normal K code) - offset K code =
      ‖rawNormal K code‖⁻¹ * ((F.normTraj l).2 4 -
        ((code.1 : ℝ) / K) * (F.normTraj l).2 3 - (code.2 : ℝ) / K) := by
    simp only [nativeVelocity, normal, offset, inner_smul_right, rawNormal,
      PiLp.inner_apply, Fin.sum_univ_two, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    ring
  rw [heq, abs_mul, abs_inv, abs_norm]
  exact (mul_le_mul_of_nonneg_left (assignment_raw_strip F P q slope ε K B code hK hB hl hv)
    (inv_nonneg.mpr hn0.le)).trans (by nlinarith)

end

end Submission.Lib.K4PotentialStripAtlas.CoarsePlaneAssignments
