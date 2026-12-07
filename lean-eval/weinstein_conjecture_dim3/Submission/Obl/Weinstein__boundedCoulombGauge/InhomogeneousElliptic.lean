-- Adapted from this LOT tree, o008/x0023 at 6af30d4, InhomogeneousElliptic.lean.
import Submission.Lib.RealEllipticRegularity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Local smooth regularity with a smooth forcing term -/

noncomputable section

namespace Submission.Obl.Weinstein__boundedCoulombGauge.InhomogeneousElliptic

open Submission.Lib.FourierEllipticRegularity Submission.Lib.RealEllipticRegularity
open MeasureTheory Filter Set Function
open scoped ContDiff Topology

variable {ι : Type*} [Fintype ι] {d : ℕ}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

private def block (a c : ι → ι → ℝ) : ι ⊕ ι → ι ⊕ ι → ℝ :=
  Sum.elim (fun i => Sum.elim (a i) 0) (fun i => Sum.elim 0 (c i))

private def forcing [DecidableEq ι] (B : ι → ι → ℝ) (f : ι → ℝ) (i₀ : ι) :
    ι ⊕ ι → ι ⊕ ι → ℝ := Sum.elim (fun i => Sum.elim (B i) (Pi.single i₀ (-f i))) (fun _ => 0)

private theorem block_left (a c : ι → ι → ℝ) (z : ι ⊕ ι → ℝ) (i : ι) :
    realVec (block a c) z (.inl i) = realVec a (z ∘ Sum.inl) i := by
  simp [realVec,block,Fintype.sum_sum_type]

private theorem block_right (a c : ι → ι → ℝ) (z : ι ⊕ ι → ℝ) (i : ι) :
    realVec (block a c) z (.inr i) = realVec c (z ∘ Sum.inr) i := by
  simp [realVec,block,Fintype.sum_sum_type]

private theorem forcing_left [DecidableEq ι] (a : ι → ι → ℝ) (f z : ι → ℝ) (i₀ i : ι) :
    realVec (forcing a f i₀) (Sum.elim z (fun _ => 1)) (.inl i) = realVec a z i - f i := by
  simp [realVec,forcing,Fintype.sum_sum_type,Pi.single_apply,sub_eq_add_neg]

private theorem forcing_right [DecidableEq ι] (a : ι → ι → ℝ) (f z : ι → ℝ) (i₀ i : ι) :
    realVec (forcing a f i₀) (Sum.elim z (fun _ => 1)) (.inr i) = 0 := by
  simp [realVec,forcing]

private theorem derivative_integral (μ : Measure Y) [μ.IsAddHaarMeasure] {q : Y → ℝ}
    (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) (v : Y) :
    Integrable (fun p => fderiv ℝ q p v) μ ∧ (∫ p, fderiv ℝ q p v ∂μ) = 0 := by
  have hD := (hq.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  have hK : HasCompactSupport (fun p => fderiv ℝ q p v) :=
    (hc.fderiv_apply ℝ v)
  have hi := hD.integrable_of_hasCompactSupport (μ := μ) hK
  refine ⟨hi,?_⟩
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (f := fun _ : Y => (1:ℝ)) (g := q) (v := v)
    (by simp) (by simpa using hi)
    (by simpa using hq.continuous.integrable_of_hasCompactSupport (μ := μ) hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hq.differentiable (by simp) x)
  simpa using h

/-- The inhomogeneous first-order equation has the same local regularity as
the homogeneous equation when the forcing term is smooth. A second elliptic
block with constant principal coefficients and a constant solution incorporates
the forcing into a smooth zeroth-order coefficient. -/
theorem local_Ck (e : CoordinateSpace d ≃L[ℝ] Y) (μ : Measure Y) [μ.IsAddHaarMeasure]
    {A : Fin d → Y → ι → ι → ℝ} {B : Y → ι → ι → ℝ} {U : Set Y}
    (hU : IsOpen U) (hfin : μ U ≠ ⊤) (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U)
    {f v : Y → ι → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hv : IntegrableOn v U μ)
    (test : ∀ (q : Y → ℝ), ContDiff ℝ ∞ q → HasCompactSupport q → tsupport q ⊆ U →
      let D := fun x i => coordinateTest e A B v q x i - q x * f x i
      Integrable D μ ∧ (∫ x, D x ∂μ) = 0)
    {p : Y} (hp : p ∈ U)
    (ell : ∀ (ξ : CoordinateSpace d) (z : ι → ℝ), ξ ≠ 0 → (∀ i, ∑ j, ξ j * realVec (A j p) z i = 0) → z = 0)
    (k : ℕ) : ∃ F : Y → ι → ℝ, ContDiff ℝ k F ∧ ∃ W ∈ 𝓝 p, IsOpen W ∧ W ⊆ U ∧ v =ᵐ[μ.restrict W] F := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨0,contDiff_const,U,hU.mem_nhds hp,hU,Subset.rfl,Eventually.of_forall fun x => Subsingleton.elim ..⟩
  | inr h =>
    let i₀ : ι := Classical.choice h
    let P (j : Fin d) (x : Y) := block (A j x) (A j p)
    let Q (x : Y) := forcing (B x) (f x) i₀
    let w (x : Y) := Sum.elim (v x) (fun _ : ι => (1 : ℝ))
    have hP (j : Fin d) : ContDiffOn ℝ ∞ (P j) U := by
      apply contDiffOn_pi.mpr
      intro a
      apply contDiffOn_pi.mpr
      intro b
      cases a <;> cases b
      · exact contDiffOn_pi.mp (contDiffOn_pi.mp (hA j) _) _
      all_goals exact contDiffOn_const
    have hQ : ContDiffOn ℝ ∞ Q U := by
      apply contDiffOn_pi.mpr
      intro a
      apply contDiffOn_pi.mpr
      intro b
      cases a with
      | inl i =>
        cases b with
        | inl j => exact contDiffOn_pi.mp (contDiffOn_pi.mp hB i) j
        | inr j =>
          change ContDiffOn ℝ ∞ (fun x => (Pi.single i₀ (-f x i) : ι → ℝ) j) U
          by_cases hh : j = i₀
          · subst j
            simpa using (contDiffOn_pi.mp hf i).neg
          · simpa [hh] using (contDiffOn_const (c := (0:ℝ)) : ContDiffOn ℝ ∞ (fun _ : Y => (0:ℝ)) U)
      | inr i => exact contDiffOn_const
    have hiw : IntegrableOn w U μ := by
      let _ : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.mpr hfin
      apply integrable_pi_iff.mpr
      rintro (i|i)
      · exact integrable_pi_iff.mp hv i
      · exact integrable_const _
    have sys (q : Y → ℝ) (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) (hs : tsupport q ⊆ U) :
        Integrable (coordinateTest e P Q w q) μ ∧ (∫ x, coordinateTest e P Q w q x ∂μ) = 0 := by
      let D := fun x i => coordinateTest e A B v q x i - q x * f x i
      obtain ⟨hi,he⟩ := test q hq hc hs
      have h1 (i : ι) (x : Y) : coordinateTest e P Q w q x (.inl i) = D x i := by
        simp only [coordinateTest,P,Q,w,block_left,forcing_left,Function.comp_def,Sum.elim_inl,D]
        ring
      have h2 (i : ι) (x : Y) : coordinateTest e P Q w q x (.inr i) =
          ∑ j, fderiv ℝ q x (e (EuclideanSpace.single j 1)) * realVec (A j p) (fun _ => 1) i := by
        simp only [coordinateTest,P,Q,w,block_right,forcing_right,mul_zero,add_zero,Function.comp_def,Sum.elim_inr]
      have part (i : ι) (j : Fin d) := (derivative_integral μ hq hc (e (EuclideanSpace.single j 1))).1.mul_const
        (realVec (A j p) (fun _ => 1) i)
      have hi' (i : ι ⊕ ι) : Integrable (fun x => coordinateTest e P Q w q x i) μ := by
        cases i with
        | inl i => simp only [h1]; exact integrable_pi_iff.mp hi i
        | inr i => simp only [h2]; exact integrable_finsetSum _ (fun j _ => part i j)
      refine ⟨integrable_pi_iff.mpr hi',?_⟩
      ext i
      rw [eval_integral hi']
      cases i with
      | inl i =>
        simp only [h1]
        exact (eval_integral (integrable_pi_iff.mp hi) i).symm.trans (congrFun he i)
      | inr i =>
        simp only [h2,integral_finsetSum _ (fun j _ => part i j)]
        exact Finset.sum_eq_zero fun j _ => by rw [integral_mul_const,(derivative_integral μ hq hc _).2,zero_mul]
    have ell' (ξ : CoordinateSpace d) (z : ι ⊕ ι → ℝ) (hne : ξ ≠ 0)
        (hh : ∀ i, ∑ j, ξ j * realVec (P j p) z i = 0) : z = 0 := by
      have left := ell ξ (z ∘ Sum.inl) hne (fun i => by simpa only [P,block_left] using hh (.inl i))
      have right := ell ξ (z ∘ Sum.inr) hne (fun i => by simpa only [P,block_right] using hh (.inr i))
      funext i
      rcases i with i|i
      · exact congrFun left i
      · exact congrFun right i
    obtain ⟨F,hF,W,nh,ho,hs,ha⟩ := real_elliptic_regular_in_coordinates e μ hU hP hQ hiw sys hp ell' k
    exact ⟨fun x i => F x (.inl i),contDiff_pi.mpr (fun i => contDiff_pi.mp hF (.inl i)),
      W,nh,ho,hs,ha.mono (fun x hx => funext fun i => congrFun hx (.inl i))⟩

end Submission.Obl.Weinstein__boundedCoulombGauge.InhomogeneousElliptic
