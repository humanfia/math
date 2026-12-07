-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakDerivative/ClassicalDivergence.lean, DifferentialGeometry/Analysis/Elliptic/Coefficients/Extension.lean, DifferentialGeometry/Analysis/Elliptic/Euclidean/Regularity/SmoothRepresentative.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Measure.OpenPos
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative
import Submission.DG.Analysis.Elliptic.Coefficients
import Submission.DG.Analysis.Sobolev.Nirenberg.H2Regularity.Defs
import Submission.DG.Analysis.Calculus.Cutoff.Compact
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Integrability
import Submission.DG.External.DeGiorgi.WeakFormulation.ExistenceTheory
import Submission.DG.Analysis.Elliptic.Euclidean.Regularity.HigherOrder
import Submission.DG.Analysis.Sobolev.Euclidean.Embedding.Iterated
import Submission.DG.External.DeGiorgi.Localization
import Submission.DG.Analysis.Integration.Measure.ContinuousRepresentative

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakDerivative/ClassicalDivergence.lean ======
section


section

noncomputable section

open MeasureTheory Set

namespace DeGiorgi

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem integrable_mul_test
    {Ω : Set E} (hΩ : IsOpen Ω) {f φ : E → ℝ}
    (hf : ContinuousOn f Ω) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    Integrable (fun x => f x * φ x) :=
  ((hf.mul hφ.continuousOn).continuous_of_tsupport_subset hΩ
    (tsupport_mul_subset_right.trans hφs)).integrable_of_hasCompactSupport hφc.mul_left

theorem hasWeakDiv_of_contDiffOn
    {Ω : Set E} (hΩ : IsOpen Ω) {F : E → E}
    (hF : ∀ i : Fin d, ContDiffOn ℝ 1 (fun x => F x i) Ω) :
    HasWeakDiv (fun x => ∑ i : Fin d,
      fderiv ℝ (fun y => F y i) x (EuclideanSpace.single i 1)) F Ω := by
  intro φ hφ hφc hφs
  have hI (i : Fin d) : Integrable (fun x =>
      F x i * fderiv ℝ φ x (EuclideanSpace.single i 1)) (volume.restrict Ω) :=
    (integrable_mul_test hΩ (hF i).continuousOn
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hφc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1))
      ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hφs)).restrict
  have hD (i : Fin d) : Integrable (fun x =>
      fderiv ℝ (fun y => F y i) x (EuclideanSpace.single i 1) * φ x)
      (volume.restrict Ω) :=
    (integrable_mul_test hΩ
      (((hF i).continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const)
      hφ.continuous hφc hφs).restrict
  rw [integral_finsetSum _ (fun i _ => hI i)]
  simp_rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.hasWeakPartialDeriv_of_contDiffOn
    hΩ (hF _) _ φ hφ hφc hφs]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hD i)]
  simp only [Finset.sum_mul]

theorem HasWeakDiv.eqOn_of_continuousOn
    {Ω : Set E} (hΩ : IsOpen Ω) {f g : E → ℝ} {F : E → E}
    (hf : HasWeakDiv f F Ω) (hg : HasWeakDiv g F Ω)
    (hfc : ContinuousOn f Ω) (hgc : ContinuousOn g Ω) : EqOn f g Ω := by
  have hzero : ∀ᵐ x ∂volume, x ∈ Ω → (f - g) x = 0 := by
    apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hfc.sub hgc).locallyIntegrableOn hΩ.measurableSet)
    intro φ hφ hφc hφs
    have he : (∫ x in Ω, f x * φ x) = ∫ x in Ω, g x * φ x := by
      have h₁ := hf φ hφ hφc hφs
      have h₂ := hg φ hφ hφc hφs
      linarith only [h₁, h₂]
    have hfi := integrable_mul_test hΩ hfc hφ.continuous hφc hφs
    have hgi := integrable_mul_test hΩ hgc hφ.continuous hφc hφs
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => show φ x • (f - g) x = 0 by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφs h)), zero_smul])]
    simp_rw [Pi.sub_apply, smul_eq_mul, mul_sub]
    rw [integral_sub]
    · simp only [mul_comm, he, sub_self]
    · simpa only [mul_comm] using hfi.restrict (s := Ω)
    · simpa only [mul_comm] using hgi.restrict (s := Ω)
  have heq : f =ᵐ[volume.restrict Ω] g := by
    change ∀ᵐ x ∂volume.restrict Ω, f x = g x
    rw [ae_restrict_iff' hΩ.measurableSet]
    filter_upwards [hzero] with x hx hxm
    exact sub_eq_zero.mp (hx hxm)
  exact Measure.eqOn_open_of_ae_eq heq hΩ hfc hgc

theorem HasWeakDiv.eqOn_sum_fderiv
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ} {F : E → E}
    (h : HasWeakDiv f F Ω) (hf : ContinuousOn f Ω)
    (hF : ∀ i : Fin d, ContDiffOn ℝ 1 (fun x => F x i) Ω) :
    EqOn f (fun x => ∑ i : Fin d,
      fderiv ℝ (fun y => F y i) x (EuclideanSpace.single i 1)) Ω := by
  apply h.eqOn_of_continuousOn hΩ (hasWeakDiv_of_contDiffOn hΩ hF) hf
  exact continuousOn_finsetSum Finset.univ fun i _ =>
    ((hF i).continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const

end DeGiorgi

end

end

section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace DeGiorgi
open DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem HasWeakDiv.sum_fderiv_eq_zero
    {Ω : Set V} (hΩ : IsOpen Ω) {F : V → V}
    (hdiv : HasWeakDiv 0 F Ω) (hF : ContDiffOn ℝ 1 F Ω) :
    ∀ x ∈ Ω, (∑ i : Fin d, fderiv ℝ (fun y => F y i) x (EuclideanSpace.single i 1)) = 0 := by
  intro x hx
  exact (hdiv.eqOn_sum_fderiv hΩ continuousOn_const
    (fun i => (contDiff_piLp_apply (p := 2) (i := i)).comp_contDiffOn hF) hx).symm

end DeGiorgi

end

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakDerivative/ClassicalDivergence.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Coefficients/Extension.lean ======
section


section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace DifferentialGeometry.Analysis
open Laplacian.MetricExtension
open Sobolev.NirenbergEuclidean

variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem exists_smoothEllipticBilinearForm_extension
    {Ω K : Set V} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (A : V → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) Ω)
    (hpos : ∀ x ∈ Ω, (A x).PosDef) :
    ∃ B : SmoothEllipticBilinearForm d (univ : Set V),
      (∀ x ∈ K, B.a x = A x) ∧ (∀ x, (B.a x).PosDef) ∧ B.c = 0 := by
  classical
  obtain ⟨χ, hχ, hχc, hχone, hχs, hχ01⟩ := exists_bump_compact hK hΩ hKΩ
  let F (x : V) := χ x • A x + (1 - χ x) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hF (i j : Fin d) : ContDiff ℝ ∞ (fun x => F x i j) := by
    have hh := contDiff_cutoff_smul hΩ hχ hχs (hA i j)
    have ht : ContDiff ℝ ∞ (fun x => (1 - χ x) * (1 : Matrix (Fin d) (Fin d) ℝ) i j) :=
      (contDiff_const.sub hχ).mul contDiff_const
    simpa only [F, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using hh.add ht
  have hposF (x : V) : (F x).PosDef := by
    have h0 : 0 ≤ χ x := (hχ01 (mem_range_self x)).1
    have h1 : 0 ≤ 1 - χ x := sub_nonneg.mpr (hχ01 (mem_range_self x)).2
    by_cases hx : x ∈ tsupport χ
    · rcases eq_or_lt_of_le h0 with heq | hlt
      · simp only [F, ← heq, zero_smul, sub_zero, one_smul, zero_add]
        exact Matrix.PosDef.one
      · exact ((hpos x (hχs hx)).smul hlt).add_posSemidef (Matrix.PosSemidef.one.smul h1)
    · simp only [F, image_eq_zero_of_notMem_tsupport hx, zero_smul, sub_zero, one_smul, zero_add]
      exact Matrix.PosDef.one
  obtain ⟨c, hc, hcoer⟩ := Schauder.exists_uniform_matrix_quadratic_lower_bound
    hχc F (fun i j => (hF i j).continuous.continuousOn) (fun x _ => hposF x)
  let lam := min c 1
  have hlam : 0 < lam := lt_min hc zero_lt_one
  have hcoerF (x : V) (v : V) : lam * ‖v‖ ^ 2 ≤ inner ℝ v (DeGiorgi.matMulE (F x) v) := by
    by_cases hx : x ∈ tsupport χ
    · have hh := hcoer x hx v
      change c * ‖v‖ ^ 2 ≤ _ at hh
      have ht := (mul_le_mul_of_nonneg_right (min_le_left c 1) (sq_nonneg ‖v‖)).trans hh
      simpa only [PiLp.inner_apply, DeGiorgi.matMulE, Matrix.mulVec, dotProduct,
        Pi.star_apply, star_trivial, RCLike.inner_apply, conj_trivial, mul_comm] using ht
    · have hFx : F x = 1 := by
        simp only [F, image_eq_zero_of_notMem_tsupport hx, zero_smul, sub_zero, one_smul, zero_add]
      rw [hFx]
      have he : DeGiorgi.matMulE (1 : Matrix (Fin d) (Fin d) ℝ) v = v := by
        ext i
        simp only [DeGiorgi.matMulE_apply, Matrix.one_mulVec]
      rw [he, real_inner_self_eq_norm_sq]
      exact mul_le_of_le_one_left (sq_nonneg _) (min_le_right _ _)
  let B : SmoothEllipticBilinearForm d (univ : Set V) :=
    { a := F
      c := 0
      symm := fun x i j => by
        have he := congrFun (congrFun (hposF x).isHermitian.eq j) i
        simpa only [Matrix.conjTranspose_apply, star_trivial] using he
      smooth_a := hF
      smooth_c := contDiff_const
      lam := lam
      capLam := lam
      ellipticity_pos := hlam
      ellipticity_le_upper := le_rfl
      coercive := fun x _ v => hcoerF x v }
  refine ⟨B, ?_, hposF, rfl⟩
  intro x hx
  have he := hχone.self_of_nhdsSet hx
  change χ x • A x + (1 - χ x) • (1 : Matrix (Fin d) (Fin d) ℝ) = A x
  simp only [he, Pi.one_apply, one_smul, sub_self, zero_smul, add_zero]

end DifferentialGeometry.Analysis

end

end

section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean

variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem SmoothEllipticBilinearForm.posDef
    {Ω : Set V} (B : SmoothEllipticBilinearForm d Ω) {x : V} (hx : x ∈ Ω) :
    (B.a x).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨?_, ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    exact B.symm x j i
  · intro v hv
    have hvn : (0 : ℝ) < ‖WithLp.toLp 2 v‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (by
        intro hh
        apply hv
        ext i
        exact congrArg (fun w : V => w i) hh))
    have hh := (mul_pos B.ellipticity_pos hvn).trans_le (B.coercive x hx (WithLp.toLp 2 v))
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, DeGiorgi.matMulE_apply,
      Matrix.mulVec, dotProduct, Pi.star_apply, star_trivial, mul_comm] using hh

end DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean

end

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Coefficients/Extension.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Euclidean/Regularity/SmoothRepresentative.lean ======
section


section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace DeGiorgi
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean

variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
theorem contDiffOn_matMulE_smoothGradField
    {Ω : Set V} (hΩ : IsOpen Ω) {n : ℕ∞ω}
    {a : V → Matrix (Fin d) (Fin d) ℝ} {u : V → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ n (fun x => a x i j) Ω)
    (hu : ContDiffOn ℝ (n + 1) u Ω) :
    ContDiffOn ℝ n (fun x => matMulE (a x) (smoothGradField u x)) Ω := by
  apply (contDiffOn_piLp 2).mpr
  intro i
  change ContDiffOn ℝ n (fun x => ∑ j,
    a x i j * fderiv ℝ u x (EuclideanSpace.single j 1)) Ω
  apply ContDiffOn.sum
  intro j _
  exact (ha i j).mul ((hu.fderiv_of_isOpen hΩ le_rfl).clm_apply contDiffOn_const)

theorem IsSolution.hasWeakDiv_smooth_representative
    {Ω : Set V} (hΩ : IsOpen Ω) {A : EllipticCoeff d Ω} {u v : V → ℝ}
    (hu : IsSolution A u) (hv : ContDiffOn ℝ 1 v Ω) (huv : u =ᵐ[volume.restrict Ω] v) :
    HasWeakDiv 0 (fun x => matMulE (A.a x) (smoothGradField v x)) Ω := by
  let hw := hu.1.1.someWitness
  let hwv : MemW1pWitness 2 v Ω :=
    { memLp := hw.memLp.ae_eq huv
      weakGrad := hw.weakGrad
      weakGrad_component_memLp := hw.weakGrad_component_memLp
      isWeakGrad := fun i => (hw.isWeakGrad i).congr_ae huv EventuallyEq.rfl }
  have hgrad := hwv.weakGrad_ae_eq_smoothGradField (by norm_num) hΩ hv
  have hdiv := (bilinFormOfCoeff_eq_integral_iff_hasWeakDiv hΩ hw
    (MemLp.zero : MemLp (0 : V → ℝ) 2 (volume.restrict Ω))).mp
    (fun φ hφ hwφ => by
      simpa only [Pi.zero_apply, zero_mul, integral_zero] using
        hu.bilinFormOfCoeff_eq_zero hΩ hw hφ hwφ)
  apply hdiv.congr_ae (Eventually.of_forall fun _ => neg_zero)
  filter_upwards [hgrad] with x hx
  change matMulE (A.a x) (hwv.weakGrad x) = _
  rw [hx]

end DeGiorgi

end

end

section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace DeGiorgi
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean

variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem IsSolution.exists_smooth_representative_hasWeakDiv
    {Ω : Set V} (hΩ : IsOpen Ω) {A : EllipticCoeff d Ω} {u : V → ℝ}
    (hu : IsSolution A u) (B : SmoothEllipticBilinearForm d (univ : Set V))
    (hcoeff : EqOn A.a B.a Ω) {c : V} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall c r ⊆ Ω) :
    ∃ v : V → ℝ, ContDiffOn ℝ ∞ v (Metric.ball c r) ∧
      u =ᵐ[volume.restrict (Metric.ball c r)] v ∧
      HasWeakDiv 0 (fun x => matMulE (A.a x) (smoothGradField v x)) (Metric.ball c r) := by
  obtain ⟨v, hv, huv⟩ := EuclideanIteratedEmbedding.exists_contDiffOn_ae_eq_of_forall_memWkp_two
    Metric.isOpen_ball (fun k => hu.memWkp k hΩ Metric.isOpen_ball
      (by rw [closure_ball c hr.ne']; exact isCompact_closedBall _ _)
      (by rwa [closure_ball c hr.ne']) B (rho := 1) one_ne_zero
      (by
        intro x hx i j
        rw [hcoeff hx, one_mul]))
  have hsol := hu.restrict_ball hΩ hr hsub
  exact ⟨v, hv, huv, hsol.hasWeakDiv_smooth_representative Metric.isOpen_ball
    (hv.of_le (by norm_cast)) huv⟩

end DeGiorgi

end

end

section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace DeGiorgi
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean

variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem IsSolution.exists_contDiffOn_ae_eq
    {Ω : Set V} (hΩ : IsOpen Ω) {A : EllipticCoeff d Ω} {u : V → ℝ}
    (hu : IsSolution A u) (B : SmoothEllipticBilinearForm d (univ : Set V))
    (hcoeff : EqOn A.a B.a Ω) :
    ∃ v : V → ℝ, ContDiffOn ℝ ∞ v Ω ∧ u =ᵐ[volume.restrict Ω] v := by
  have hlocal : ∀ x ∈ Ω, ∃ (U : Set V) (f : V → ℝ),
      IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧ ContDiffOn ℝ ∞ f U ∧ f =ᵐ[volume.restrict U] u := by
    intro x hx
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hΩ x hx
    have hhalf : Metric.closedBall x (r / 2) ⊆ Ω :=
      (Metric.closedBall_subset_ball (by linarith : r / 2 < r)).trans hsub
    obtain ⟨f, hf, huf, _⟩ := hu.exists_smooth_representative_hasWeakDiv hΩ B hcoeff
      (half_pos hr) hhalf
    exact ⟨Metric.ball x (r / 2), f, Metric.isOpen_ball, Metric.mem_ball_self (half_pos hr),
      Metric.ball_subset_closedBall.trans hhalf, hf, huf.symm⟩
  obtain ⟨v, hvc, hvu⟩ := exists_continuousOn_ae_eq_of_locally_continuousOn_ae_eq volume
    (fun x hx => by
      obtain ⟨U, f, hU, hxU, hUΩ, hf, hfu⟩ := hlocal x hx
      exact ⟨U, f, hU, hxU, hUΩ, hf.continuousOn, hfu⟩)
  refine ⟨v, ?_, hvu.symm⟩
  apply contDiffOn_of_locally_contDiffOn
  intro x hx
  obtain ⟨U, f, hU, hxU, hUΩ, hf, hfu⟩ := hlocal x hx
  have hvuU : v =ᵐ[volume.restrict U] u :=
    hvu.filter_mono (MeasureTheory.ae_mono (Measure.restrict_mono hUΩ le_rfl))
  have heq : EqOn v f U := Measure.eqOn_open_of_ae_eq
    (hvuU.trans hfu.symm) hU
    (hvc.mono hUΩ) hf.continuousOn
  exact ⟨U, hU, hxU, (hf.mono inter_subset_right).congr (fun y hy => heq hy.2)⟩

end DeGiorgi

end

end

section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace DeGiorgi
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean

variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem IsSolution.divergence_smooth_representative_eq_zero
    {Ω : Set V} (hΩ : IsOpen Ω) {A : EllipticCoeff d Ω} {u v : V → ℝ}
    (hu : IsSolution A u) (B : SmoothEllipticBilinearForm d (univ : Set V))
    (hAB : EqOn A.a B.a Ω) (hv : ContDiffOn ℝ 2 v Ω) (huv : u =ᵐ[volume.restrict Ω] v) :
    ∀ x ∈ Ω, (∑ i, fderiv ℝ (fun y => matMulE (B.a y) (smoothGradField v y) i) x
      (EuclideanSpace.single i 1)) = 0 := by
  have hd := hu.hasWeakDiv_smooth_representative hΩ (hv.of_le (by norm_num)) huv
  have hdB : HasWeakDiv 0 (fun y => matMulE (B.a y) (smoothGradField v y)) Ω := by
    apply hd.congr_ae EventuallyEq.rfl
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    rw [hAB hx]
  exact hdB.sum_fderiv_eq_zero hΩ (contDiffOn_matMulE_smoothGradField hΩ
    (fun i j => (B.smooth_a i j).contDiffOn.of_le (by norm_cast)) hv)

end DeGiorgi

end

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Euclidean/Regularity/SmoothRepresentative.lean ======
