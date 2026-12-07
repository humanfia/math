-- Adapted from o008/x0024, 68e2e29, Submission/Lib/FramedSpectralEstimates/HessianEstimate.lean.
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.HessianEnergyIdentity

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.HessianGradient

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.FramedWeitzenbock
open SpectralBands Set Metric MeasureTheory
open scoped Manifold ContDiff

noncomputable section

theorem norm_sq_le_metric (v : Variation) : ‖v‖^2 ≤ fiberPair v v := by
  have hn := fiberPair_nonneg v
  apply (Real.le_sqrt (norm_nonneg _) hn).mp
  rw [Prod.norm_def,max_le_iff]
  have he := fiberPair_self v
  have hb := Finset.sum_nonneg (s := Finset.univ) fun (i : Fin 3) _ => sq_nonneg (v.1 i)
  constructor
  · apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply (Real.le_sqrt (norm_nonneg _) hn).mpr
    rw [Real.norm_eq_abs,sq_abs]
    have h := Finset.single_le_sum (fun j _ => sq_nonneg (v.1 j)) (Finset.mem_univ i)
    linarith only [h,he,sq_nonneg ‖v.2.1.1‖,sq_nonneg ‖v.2.1.2‖,sq_nonneg v.2.2]
  · rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
    refine ⟨⟨(Real.le_sqrt (norm_nonneg _) hn).mpr ?_,(Real.le_sqrt (norm_nonneg _) hn).mpr ?_⟩,
      (Real.le_sqrt (norm_nonneg _) hn).mpr ?_⟩
    · linarith only [hb,he,sq_nonneg ‖v.2.1.2‖,sq_nonneg v.2.2]
    · linarith only [hb,he,sq_nonneg ‖v.2.1.1‖,sq_nonneg v.2.2]
    · rw [Real.norm_eq_abs,sq_abs]; linarith only [hb,he,sq_nonneg ‖v.2.1.1‖,sq_nonneg ‖v.2.1.2‖]

theorem norm_sq_le_gradient (d : Fin 3 → Variation) : ‖d‖^2 ≤ gradientSquare d := by
  have hn : 0 ≤ gradientSquare d := Finset.sum_nonneg fun _ _ => fiberPair_nonneg _
  rw [← Real.le_sqrt (norm_nonneg _) hn,pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  exact (Real.le_sqrt (norm_nonneg _) hn).mpr ((norm_sq_le_metric _).trans
    (Finset.single_le_sum (fun k _ => fiberPair_nonneg (d k)) (Finset.mem_univ i)))

private theorem norm_unit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (v : V) :
      ‖v‖⁻¹ • v ∈ closedBall (0:V) 1 ∧ ‖v‖ • (‖v‖⁻¹ • v) = v := by
  by_cases h : v = 0
  · simp [h]
  · simp [norm_smul,smul_smul,norm_ne_zero_iff.mpr h]

private theorem compact_bihomogeneous {X A B : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [ProperSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [ProperSpace B]
    (f : X → A → B → ℝ) (hf : Continuous (fun p : X × A × B => f p.1 p.2.1 p.2.2))
    (m n : ℕ) (hscale : ∀ x a b (s t : ℝ), f x (s • a) (t • b) = s^m*t^n*f x a b) :
    ∃ C ≥ (1 : ℝ), ∀ x a b, |f x a b| ≤ C*‖a‖^m*‖b‖^n := by
  obtain ⟨C,hC⟩ := (isCompact_univ.prod ((isCompact_closedBall (0:A) 1).prod
    (isCompact_closedBall (0:B) 1))).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro x a b
  have ha := norm_unit a
  have hb := norm_unit b
  have h := hC (x,‖a‖⁻¹ • a,‖b‖⁻¹ • b) ⟨mem_univ _,ha.1,hb.1⟩
  calc
    _ = |‖a‖^m * ‖b‖^n * f x (‖a‖⁻¹ • a) (‖b‖⁻¹ • b)| := by rw [← hscale,ha.2,hb.2]
    _ = (‖a‖^m * ‖b‖^n) * |f x (‖a‖⁻¹ • a) (‖b‖⁻¹ • b)| := abs_mul _ _ |>.trans (by rw [abs_of_nonneg (by positivity)])
    _ ≤ (‖a‖^m * ‖b‖^n) * max 1 C := mul_le_mul_of_nonneg_left (h.trans (le_max_right _ _)) (by positivity)
    _ = _ := by ring

private theorem mixed_scale (i j : Fin 3) (v w : Variation) (s t : ℝ) :
    mixed i j (s•v) (t•w) = s*t*mixed i j v w := by simp [mixed, mul_assoc, mul_left_comm]

private theorem flux_scale (v : Variation) (d : Fin 3 → Variation) (s t : ℝ) (i : Fin 3) :
    flux (s•v) (t•d) i = s*t*flux v d i := by simp [flux,mixed_scale,mul_sub]

private theorem mixed_continuous {X : Type*} [TopologicalSpace X] {v w : X → Variation}
    (hv : Continuous v) (hw : Continuous w) (i j : Fin 3) :
    Continuous (fun x => mixed i j (v x) (w x)) :=
  (fiberPair.continuous.comp hv).clm_apply ((hessianSymbolRow i).continuous.comp ((hessianSymbolRow j).continuous.comp hw))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [CompactSpace M] (f : Frame I M)

private theorem frameError_bound : ∃ C ≥ (1 : ℝ), ∀ x v d, |frameError f x v d| ≤ C*‖v‖*‖d‖ := by
  let _ := FiniteDimensional.completeSpace ℝ E
  have hbr (i j k : Fin 3) := (frame_bracket_smooth f i j k).continuous
  have hΓ (i j k : Fin 3) : Continuous (f.christoffel i j k) :=
    (((hbr i j k).sub (hbr j k i)).add (hbr k i j)).div_const _
  let U := M × Variation × (Fin 3 → Variation)
  have hv : Continuous (fun p : U => p.2.1) := continuous_fst.comp continuous_snd
  have hd (i : Fin 3) : Continuous (fun p : U => p.2.2 i) := (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  have hflux (i : Fin 3) : Continuous (fun p : U => flux p.2.1 p.2.2 i) :=
    (mixed_continuous hv (hd (i+1)) _ _).sub (mixed_continuous hv (hd (i+2)) _ _)
  have hcont : Continuous (fun p : U => frameError f p.1 p.2.1 p.2.2) := by
    have he (i k : Fin 3) : Continuous (fun p : U => f.christoffel i i k p.1 * flux p.2.1 p.2.2 k) :=
      ((hΓ i i k).comp continuous_fst).mul (hflux k)
    have ha (i : Fin 3) : Continuous (fun p : U => ∑ k, f.christoffel i i k p.1 * flux p.2.1 p.2.2 k) :=
      continuous_finsetSum Finset.univ fun k _ => he i k
    have hbk (i k : Fin 3) : Continuous (fun p : U => f.bracket i (i+1) k p.1 • p.2.2 k) :=
      ((hbr i (i+1) k).comp continuous_fst).smul (hd k)
    have hb (i : Fin 3) : Continuous (fun p : U => mixed i (i+1) p.2.1 (∑ k, f.bracket i (i+1) k p.1 • p.2.2 k)) :=
      mixed_continuous hv (continuous_finsetSum Finset.univ (fun k _ => hbk i k)) _ _
    exact (continuous_finsetSum Finset.univ (fun i _ => ha i)).sub (continuous_finsetSum Finset.univ (fun i _ => hb i))
  have hscale (x : M) (v : Variation) (d : Fin 3 → Variation) (s t : ℝ) :
      frameError f x (s•v) (t•d) = s^1*t^1*frameError f x v d := by
    have hs (i : Fin 3) : (∑ k, f.bracket i (i+1) k x • (t•d) k) = t • (∑ k, f.bracket i (i+1) k x • d k) := by
      simp only [Pi.smul_apply,Finset.smul_sum,smul_comm t]
    simp only [frameError,hs,flux_scale,mixed_scale,Fin.sum_univ_three,pow_one]
    ring
  simpa only [pow_one] using compact_bihomogeneous (frameError f) hcont 1 1 hscale

private theorem curvatureError_bound : ∃ C ≥ (1 : ℝ), ∀ (v : Variation) (F : Fin 3 → ℝ),
    |curvatureError v F| ≤ C*‖v‖^2*‖F‖ := by
  have hc : Continuous (fun p : Unit × Variation × (Fin 3 → ℝ) => curvatureError p.2.1 p.2.2) := by
    have hv : Continuous (fun p : Unit × Variation × (Fin 3 → ℝ) => p.2.1) := continuous_fst.comp continuous_snd
    have hterm (i : Fin 3) : Continuous (fun p : Unit × Variation × (Fin 3 → ℝ) =>
        p.2.2 i * mixed i (i+1) p.2.1 (phase p.2.1)) :=
      ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).mul
        (mixed_continuous hv (phase.continuous.comp hv) _ _)
    exact (continuous_finsetSum Finset.univ fun i _ => hterm i).neg
  have hs (_ : Unit) (v : Variation) (F : Fin 3 → ℝ) (s t : ℝ) :
      curvatureError (s•v) (t•F) = s^2*t^1*curvatureError v F := by
    simp only [curvatureError,Pi.smul_apply,smul_eq_mul,map_smul,mixed_scale,Fin.sum_univ_three,pow_one]
    ring
  obtain ⟨C,hC,h⟩ := compact_bihomogeneous (fun (_ : Unit) => curvatureError) hc 2 1 hs
  exact ⟨C,hC,by simpa only [pow_one] using h ()⟩

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) [BackgroundData g]

omit [T2Space M] in
/-- The covariant gradient energy is controlled by the Dirac principal energy and
a zeroth-order term linear in the curvature bound. The constant is independent of the potential. -/
theorem covariant_energy_estimate : ∃ C ≥ (1:ℝ), ∀ (P : OneForm I (M := M))
    (F : TwoForm I (M := M)), IsExteriorDerivative I P F → ∀ (B : ℝ), 0 ≤ B →
    (∀ x, ‖fun i : Fin 3 => F x (g.frame.vec i x) (g.frame.vec (i+1) x)‖ ≤ B) →
    ∀ (v : M → Variation), ContMDiff I 𝓘(ℝ,Variation) ∞ v →
    let d := fun x k => nabla g.frame P k v x
    (∫ x, gradientSquare (d x) ∂g.vol) ≤ 2 * (∫ x, fiberPair (principal (d x)) (principal (d x)) ∂g.vol) +
      C*(1+B)*l2Pair g v v := by
  obtain ⟨A,hA,hframe⟩ := frameError_bound g.frame
  obtain ⟨K,hK,hcurve⟩ := curvatureError_bound
  let C := 1+A^2+2*K
  have hC : 1 ≤ C := by dsimp [C]; nlinarith only [sq_nonneg A,hK]
  refine ⟨C,hC,?_⟩
  intro P F hF B hB hbound v hv
  let d (x : M) (i : Fin 3) := nabla g.frame P i v x
  let b := fun x i => flux (v x) (d x) i
  let Q := fun x => fiberPair (principal (d x)) (principal (d x))
  let V := fun x => fiberPair (v x) (v x)
  let D := fun x => g.frame.divergence b x
  have hb := flux_smooth g.frame P hv
  have hd (i : Fin 3) : Continuous (fun x => d x i) := (nabla_smooth g.frame P hv i).continuous
  have hp : Continuous (fun x => principal (d x)) := continuous_finsetSum _ fun i _ => (hessianSymbolRow i).continuous.comp (hd i)
  let _ := BackgroundData.finite (g := g)
  have hVi : Integrable V g.vol := ((fiberPair.continuous.comp hv.continuous).clm_apply hv.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hQi : Integrable Q g.vol := ((fiberPair.continuous.comp hp).clm_apply hp).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hGi : Integrable (fun x => gradientSquare (d x)) g.vol :=
    (continuous_finsetSum _ (fun i _ => (fiberPair.continuous.comp (hd i)).clm_apply (hd i))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hDi : Integrable D g.vol := (BackgroundData.divergence (g := g) b hb).1
  have hDz : (∫ x, D x ∂g.vol) = 0 := (BackgroundData.divergence (g := g) b hb).2
  have hcoeff : A^2+2*K*B ≤ C*(1+B) := by
    dsimp only [C]
    nlinarith only [hB,hK,mul_nonneg (sq_nonneg A) hB]
  have hpoint (x : M) : gradientSquare (d x) ≤ (2*Q x + 2*D x) + C*(1+B)*V x := by
    let Fₓ := fun i : Fin 3 => F x (g.frame.vec i x) (g.frame.vec (i+1) x)
    have h₁ := energy_density g.frame hF hv x
    change gradientSquare (d x) = Q x + D x + frameError g.frame x (v x) (d x) + curvatureError (v x) Fₓ at h₁
    have h₂ := (le_abs_self _).trans (hframe x (v x) (d x))
    have h₃ := (le_abs_self _).trans (hcurve (v x) Fₓ)
    have h₄ : K*‖v x‖^2*‖Fₓ‖ ≤ K*‖v x‖^2*B :=
      mul_le_mul_of_nonneg_left (hbound x) (by positivity)
    have h₅ : (A^2+2*K*B)*‖v x‖^2 ≤ C*(1+B)*V x :=
      mul_le_mul hcoeff (norm_sq_le_metric _) (sq_nonneg _) (by positivity)
    nlinarith only [h₁,h₂,h₃,h₄,h₅,norm_sq_le_gradient (d x),sq_nonneg (A*‖v x‖-‖d x‖)]
  have hsum : Integrable (fun x => 2*Q x + 2*D x) g.vol := (hQi.const_mul 2).add (hDi.const_mul 2)
  have h := integral_mono hGi (hsum.add (hVi.const_mul (C*(1+B)))) hpoint
  simp only [Pi.add_apply] at h
  rwa [integral_add hsum (hVi.const_mul _),integral_add (hQi.const_mul 2) (hDi.const_mul 2),
    integral_const_mul,integral_const_mul,integral_const_mul,hDz,mul_zero,add_zero] at h

end
end Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.HessianGradient
