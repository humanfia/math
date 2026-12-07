-- Adapted from o008/x0024, 68e2e29, Submission/Lib/FramedSpectralEstimates/HessianCoercivity.lean.
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.HessianEstimate

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.HessianGradient

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.FramedWeitzenbock
open Submission.Lib.SpinorFrame
open SpectralBands Set Metric MeasureTheory
open scoped Manifold ContDiff

noncomputable section

theorem metric_le_norm_sq (v : Variation) : fiberPair v v ≤ ‖fiberPair‖*‖v‖^2 :=
  calc
    _ ≤ ‖fiberPair v v‖ := le_abs_self _
    _ ≤ ‖fiberPair v‖*‖v‖ := (fiberPair v).le_opNorm _
    _ ≤ (‖fiberPair‖*‖v‖)*‖v‖ := mul_le_mul_of_nonneg_right (fiberPair.le_opNorm _) (norm_nonneg _)
    _ = _ := by ring

theorem shifted_metric_bound (K r : ℝ) (hK : 0 ≤ K) (hr : 0 ≤ r) (p q v : Variation)
    (h : ‖p-q‖ ≤ K*Real.sqrt r*‖v‖) :
    fiberPair p p ≤ 2*‖fiberPair‖ * (fiberPair q q + K^2*r*fiberPair v v) := by
  have hnorm : ‖p‖ ≤ ‖q‖ + K*Real.sqrt r*‖v‖ := (norm_le_norm_add_norm_sub q p).trans (add_le_add le_rfl (by simpa only [norm_sub_rev q p] using h))
  have ha : ‖p‖^2 ≤ (‖q‖+K*Real.sqrt r*‖v‖)^2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm
  have hb : (‖q‖+K*Real.sqrt r*‖v‖)^2 ≤ 2*(‖q‖^2+K^2*r*‖v‖^2) := by
    have hsq := sq_nonneg (‖q‖-K*Real.sqrt r*‖v‖)
    nlinarith only [hsq,
      show (K*Real.sqrt r*‖v‖)^2=K^2*r*‖v‖^2 by rw [mul_pow,mul_pow,Real.sq_sqrt hr]]
  have hc := mul_le_mul_of_nonneg_left (norm_sq_le_metric v) (mul_nonneg (sq_nonneg K) hr)
  calc
    _ ≤ ‖fiberPair‖*‖p‖^2 := metric_le_norm_sq _
    _ ≤ ‖fiberPair‖*(2*(fiberPair q q+K^2*r*fiberPair v v)) :=
      mul_le_mul_of_nonneg_left ((ha.trans hb).trans (by linarith only [norm_sq_le_metric q,hc])) fiberPair.opNorm_nonneg
    _ = _ := by ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

local instance : ∀ x : M, ContinuousAdd (TangentSpace I x →L[ℝ] ℝ) := fun _ =>
  inferInstanceAs (ContinuousAdd (E →L[ℝ] ℝ))

set_option backward.isDefEq.respectTransparency false in
theorem exterior_smul {P : OneForm I (M := M)} {F : TwoForm I (M := M)} (hF : IsExteriorDerivative I P F)
    (t : ℝ) : IsExteriorDerivative I (t•P) (t•F) := by
  intro X Y x
  let L (A : OneForm I (M := M)) (Z W : SmoothVectorField I (M := M)) : ℝ :=
    mfderiv I 𝓘(ℝ) (fun y => A y (Z y)) x (W x)
  have hd (Z W : SmoothVectorField I (M := M)) : L (t•P) Z W = t * L P Z W :=
    DFunLike.congr_fun (((Submission.Lib.ReebFlow.contMDiff_oneForm_apply P Z).mdifferentiable (by simp) x).hasMFDerivAt.const_smul t).mfderiv _
  change t*(F x (X x) (Y x)) = L (t•P) Y X - L (t•P) X Y - t*(P x _)
  rw [hd,hd,hF X Y x]
  change t*(L P Y X - L P X Y - _) = _
  ring

variable [FiniteDimensional ℝ E] [CompactSpace M]

private theorem frameTerm_bound (f : Frame I M) : ∃ A ≥ (1:ℝ), ∀ x v, ‖hessianFrameTerm f x v‖ ≤ A*‖v‖ := by
  obtain ⟨A,hA⟩ := (isCompact_univ.prod (isCompact_closedBall (0:Variation) 1)).exists_bound_of_continuousOn
    (continuous_frameTerm f).continuousOn
  refine ⟨max 1 A,le_max_left _ _,?_⟩
  intro x v
  by_cases hv : v = 0
  · have hz := frameTerm_smul f x 0 (0:Variation)
    simp only [zero_smul] at hz
    simp [hv,hz]
  have hv₀ := norm_ne_zero_iff.mpr hv
  let w := ‖v‖⁻¹ • v
  have hw : w ∈ closedBall (0:Variation) 1 := by simp [w,norm_smul,hv₀]
  have he : ‖v‖ • w = v := by simp [w,smul_smul,hv₀]
  calc
    _ = ‖‖v‖ • hessianFrameTerm f x w‖ := congrArg norm ((congrArg (hessianFrameTerm f x) he.symm).trans (frameTerm_smul ..))
    _ ≤ _ := by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _),mul_comm]; exact mul_le_mul_of_nonneg_right
                  ((hA (x,w) ⟨mem_univ _,hw⟩).trans (le_max_right _ _)) (norm_nonneg _)

private theorem potential_split (B : Fin 3 → ℝ) (s : Spinor) (v : Variation) :
    hessianPotential B s v = (∑ i, B i • hessianSymbolRow i (phase v)) + spinorMassForm s v := by
  simp only [spinorMassForm_apply,hessianPotential]
  apply Prod.ext
  · funext k
    simp [hessianSymbolRow_apply,hessianSymbol,phase_apply,Fin.sum_univ_three,Pi.single_apply]
  · apply Prod.ext
    · apply Prod.ext <;> simp [hessianSymbolRow_apply,hessianSymbol,phase_apply,Fin.sum_univ_three,Pi.single_apply,cliff_formula,Prod.smul_mk,smul_eq_mul] <;> ring
    · simp [hessianSymbolRow_apply,hessianSymbol,phase_apply,Fin.sum_univ_three,Pi.single_apply]

variable [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

omit [FiniteDimensional ℝ E] [CompactSpace M] in
theorem hessian_principal_expansion (r : ℝ) (u : Configuration I M) (t : ℝ) {v : M → Variation}
    (hv : ContMDiff I 𝓘(ℝ, Variation) ∞ v) (x : M) :
    hessian g r u t v x = principal (fun i => nabla g.frame (t•u.potential) i v x) +
      hessianFrameTerm g.frame x (v x) + spinorMassForm (t • Real.sqrt (2*r) • u.spinor x) (v x) := by
  have hc (i : Fin 3) : g.frame.components (t•u.potential) x i = t*g.frame.components u.potential x i := rfl
  rw [hessian_affine_path,hessian_reference_expansion g r u hv,potential_split]
  simp only [principal,nabla_expansion g.frame _ hv,hc,map_add,map_smul,smul_add,Finset.sum_add_distrib,
    Finset.smul_sum,smul_smul,smul_apply]
  abel

omit [FiniteDimensional ℝ E] [CompactSpace M] in
theorem pointwise_spinor_norm {L r : ℝ} (hL : 1 ≤ L) (hr : 1 ≤ r) {u : Configuration I M}
    (hp : Pointwise g L r u) (x : M) : ‖u.spinor x‖ ≤ 2+2*L := by
  have hr₀ := zero_lt_one.trans_le hr
  have hL₀ := zero_le_one.trans hL
  obtain ⟨hα,hβ⟩ := hp x
  have ha : alpha g u x ≤ 1+L := hα.trans (add_le_add le_rfl (div_le_self hL₀ hr))
  have ha' : (alpha g u x)^2 ≤ (1+L)^2 := (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith : 0 ≤ 1+L)).mpr ha
  have hb₁ : max 0 (1-alpha g u x^2) ≤ 1 := max_le zero_le_one (sub_le_self _ (sq_nonneg _))
  have hb₂ : L/r^2 ≤ L := div_le_self hL₀ (one_le_pow₀ hr)
  have hb₃ : beta g u x^2 ≤ 2*L := by
    have h := mul_le_mul (div_le_self hL₀ hr) hb₁ (le_max_left _ _) hL₀
    linarith only [h,hβ,hb₂]
  have hs (y : ℝ) : y ≤ (Real.sqrt y)^2 := by
    by_cases hy : 0 ≤ y
    · rw [Real.sq_sqrt hy]
    · exact (le_of_not_ge hy).trans (sq_nonneg _)
  have hlen : realPair (u.spinor x) (u.spinor x) ≤ (alpha g u x)^2+(beta g u x)^2 := by
    delta alpha beta
    linarith only [hs ((realPair (u.spinor x) (u.spinor x) + ∑ j, g.frame.components a x j * moment j (u.spinor x)) / 2),
      hs ((realPair (u.spinor x) (u.spinor x) - ∑ j, g.frame.components a x j * moment j (u.spinor x)) / 2)]
  rw [realPair_self_eq_sq_norms] at hlen
  rw [Prod.norm_def]
  apply max_le
  · apply le_of_sq_le_sq _ (by linarith)
    nlinarith only [hlen,ha',hb₃,sq_nonneg ‖(u.spinor x).2‖,hL,sq_nonneg L]
  · apply le_of_sq_le_sq _ (by linarith)
    nlinarith only [hlen,ha',hb₃,sq_nonneg ‖(u.spinor x).1‖,hL,sq_nonneg L]

/-- The monopole equation bounds the framed magnetic curvature uniformly by a multiple of r. -/
theorem magnetic_bound (h : OneForm I (M := M)) (L : ℝ) (hL : 1 ≤ L) :
    ∃ J ≥ (1:ℝ), ∀ r (u : Configuration I M), 1 ≤ r → Solves g h r u →
      Pointwise g L r u → ∀ x j, |g.frame.magnetic u.curvature x j| ≤ 2*J*r := by
  let _ := FiniteDimensional.completeSpace ℝ E
  have hP (P : OneForm I (M := M)) (j : Fin 3) :
      ContMDiff I 𝓘(ℝ) ∞ (fun x => g.frame.components P x j) :=
    Submission.Lib.ReebFlow.contMDiff_oneForm_apply P (g.frame.vec j)
  have hc (j : Fin 3) : Continuous (fun x => g.frame.curl (g.frame.components h) x j) :=
    (((frame_deriv_smooth g.frame (hP h _) _).continuous.sub
      (frame_deriv_smooth g.frame (hP h _) _).continuous).sub
      (continuous_finsetSum _ fun k _ => (frame_bracket_smooth g.frame _ _ k).continuous.mul (hP h k).continuous))
  have hm (j : Fin 3) : Continuous (fun s : Spinor => moment j s) := by
    fin_cases j <;> delta moment cliff realPair <;> norm_num <;> fun_prop
  choose A hA using fun j => isCompact_univ.exists_bound_of_continuousOn (hP a j).continuous.continuousOn
  choose B hB using fun j => isCompact_univ.exists_bound_of_continuousOn (hc j).continuousOn
  choose D hD using fun j => (isCompact_closedBall (0:Spinor) (2+2*L)).exists_bound_of_continuousOn (hm j).continuousOn
  obtain ⟨U,hU⟩ := Finite.bddAbove_range (fun j => max 0 (max (A j) (max (B j) (D j))))
  have ha j := (le_max_left (A j) _).trans ((le_max_right 0 _).trans (hU (mem_range_self j)))
  have hb j := (le_max_left (B j) (D j)).trans ((le_max_right (A j) _).trans ((le_max_right 0 _).trans (hU (mem_range_self j))))
  have hd j := (le_max_right (B j) (D j)).trans ((le_max_right (A j) _).trans ((le_max_right 0 _).trans (hU (mem_range_self j))))
  have hu₀ : 0 ≤ U := (le_max_left 0 _).trans (hU (mem_range_self (0:Fin 3)))
  refine ⟨max 1 (2*U),le_max_left ..,?_⟩
  intro r u hr hu hp x j
  have hj₁ := (hA j x (mem_univ x)).trans (ha j)
  have hj₂ := (hB j x (mem_univ x)).trans (hb j)
  have hj₃ := (hD j (u.spinor x) (mem_closedBall_zero_iff.mpr (pointwise_spinor_norm g hL hr hp x))).trans (hd j)
  rw [hu.2.2.2]
  calc
    _ ≤ |r*(moment j (u.spinor x)-g.frame.components a x j)| + |g.frame.curl (g.frame.components h) x j| := abs_add_le ..
    _ ≤ r*(U+U)+U := by
      rw [abs_mul,abs_of_nonneg (zero_le_one.trans hr)]
      exact add_le_add (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hj₃ hj₁)) (zero_le_one.trans hr)) hj₂
    _ ≤ _ := by nlinarith only [mul_nonneg hu₀ (sub_nonneg.mpr hr), mul_le_mul_of_nonneg_right (le_max_right 1 (2*U)) (zero_le_one.trans hr),mul_nonneg hu₀ (zero_le_one.trans hr)]

variable [T2Space M] [BorelSpace M] [I.Boundaryless] [BackgroundData g]

/-- A scale-uniform coercive bound for the actual Hessian at every point of the
grading path, with the potential absorbed into the covariant gradient. -/
theorem hessian_energy_estimate (h : OneForm I (M := M)) (L : ℝ) (hL : 1 ≤ L) :
    ∃ C ≥ (1:ℝ), ∀ (r : ℝ) (u : Configuration I M) (t : ℝ), 1 ≤ r → t ∈ Icc (0:ℝ) 1 →
      Solves g h r u → Pointwise g L r u → ∀ v : M → Variation, ContMDiff I 𝓘(ℝ,Variation) ∞ v →
      (∫ x, gradientSquare (fun i => nabla g.frame (t•u.potential) i v x) ∂g.vol) ≤
        C*(l2Pair g (hessian g r u t v) (hessian g r u t v) + r*l2Pair g v v) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let _ := BackgroundData.finite (g := g)
  obtain ⟨A,hA,hgrad⟩ := covariant_energy_estimate g
  obtain ⟨J,hJ,hmag⟩ := magnetic_bound g h L hL
  obtain ⟨G,hG,hframe⟩ := frameTerm_bound g.frame
  let T := G + 2*‖spinorMassForm‖*(2+2*L)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  let Z := ‖fiberPair‖
  have hZ : 0 ≤ Z := fiberPair.opNorm_nonneg
  let C := 1+4*Z+4*Z*T^2+A*(1+2*J)
  have hAJ : 0 ≤ A*(1+2*J) := by positivity
  have hZT : 0 ≤ 4*Z*T^2 := by positivity
  have hC₁ : 1 ≤ C := by dsimp only [C]; linarith only [hAJ,hZT,hZ]
  have hC₂ : 4*Z ≤ C := by dsimp only [C]; linarith only [hAJ,hZT]
  have hC₃ : 4*Z*T^2+A*(1+2*J) ≤ C := by dsimp only [C]; linarith only [hZ]
  refine ⟨C,hC₁,?_⟩
  intro r u t hr ht hu hp v hv
  have hr₀ := zero_le_one.trans hr
  have hsqrt := Real.one_le_sqrt.mpr hr
  have hroot : Real.sqrt (2*r) ≤ 2 * Real.sqrt r := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩) (Real.sqrt_nonneg _)
  let P := t•u.potential
  let F := t•u.curvature
  let d := fun x i => nabla g.frame P i v x
  let q := hessian g r u t v
  let w := fun x => principal (d x)
  have hQ (x : M) := hessian_principal_expansion g r u t hv x
  have hdiff (x : M) : ‖w x - q x‖ ≤ T*Real.sqrt r*‖v x‖ := by
    let s := t • Real.sqrt (2*r) • u.spinor x
    have hψ := pointwise_spinor_norm g hL hr hp x
    have hs : ‖s‖ ≤ (2 * Real.sqrt r)*(2+2*L) := by
      simp only [s,norm_smul,Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      calc
        _ ≤ 1*( (2*Real.sqrt r) * (2+2*L)) :=
          mul_le_mul ht.2 (mul_le_mul hroot hψ (norm_nonneg _) (by positivity)) (by positivity) zero_le_one
        _ = _ := one_mul _
    have hMass : ‖spinorMassForm s (v x)‖ ≤ (‖spinorMassForm‖*((2*Real.sqrt r)*(2+2*L)))*‖v x‖ :=
      ((spinorMassForm s).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((spinorMassForm.le_opNorm s).trans (mul_le_mul_of_nonneg_left hs spinorMassForm.opNorm_nonneg)) (norm_nonneg _))
    have he : q x = w x + (hessianFrameTerm g.frame x (v x) + spinorMassForm s (v x)) := by
      simpa only [add_assoc] using hQ x
    rw [he, sub_add_cancel_left, norm_neg]
    refine (norm_add_le _ _).trans ((add_le_add (hframe x _) hMass).trans ?_)
    dsimp only [T]
    nlinarith only [mul_nonneg (mul_nonneg (zero_le_one.trans hG) (norm_nonneg (v x))) (sub_nonneg.mpr hsqrt)]
  have hm := hmag r u hr hu hp
  have hcurv (x : M) : ‖fun i : Fin 3 => F x (g.frame.vec i x) (g.frame.vec (i+1) x)‖ ≤ 2*J*r := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have he : F x (g.frame.vec i x) (g.frame.vec (i+1) x) = t*g.frame.magnetic u.curvature x (i+2) := by
      fin_cases i <;> rfl
    rw [he,Real.norm_eq_abs,abs_mul,abs_of_nonneg ht.1]
    calc
      _ ≤ 1*(2*J*r) := mul_le_mul ht.2 (hm x _) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have h₀ := hgrad P F (exterior_smul hu.2.1 t) (2*J*r) (by positivity) hcurv v hv
  have hd (i : Fin 3) : Continuous (fun x => d x i) := (nabla_smooth g.frame P hv i).continuous
  have hw : Continuous w := continuous_finsetSum Finset.univ (fun i _ => (hessianSymbolRow i).continuous.comp (hd i))
  have hq : Continuous q := by
    have hfr := (continuous_frameTerm g.frame).comp (continuous_id.prodMk hv.continuous)
    have hsp : Continuous (fun x => t • Real.sqrt (2*r) • u.spinor x) :=
      (hu.1.continuous.const_smul (Real.sqrt (2*r))).const_smul t
    exact ((hw.add hfr).add ((spinorMassForm.continuous.comp hsp).clm_apply hv.continuous)).congr (fun x => (hQ x).symm)
  have hpair {p : M → Variation} (hc : Continuous p) : Integrable (fun x => fiberPair (p x) (p x)) g.vol :=
    ((fiberPair.continuous.comp hc).clm_apply hc).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsq := integral_mono (hpair hw) (((hpair hq).add ((hpair hv.continuous).const_mul (T^2*r))).const_mul (2*Z))
    (fun x => shifted_metric_bound T r hT hr₀ (w x) (q x) (v x) (hdiff x))
  simp only [Pi.add_apply] at hsq
  rw [integral_const_mul,integral_add (hpair hq) ((hpair hv.continuous).const_mul (T^2*r)),integral_const_mul] at hsq
  change l2Pair g w w ≤ 2*Z*(l2Pair g q q + T^2*r*l2Pair g v v) at hsq
  change _ ≤ 2*l2Pair g w w + A*(1+2*J*r)*l2Pair g v v at h₀
  have hq₀ : 0 ≤ l2Pair g q q := integral_nonneg fun x => fiberPair_nonneg _
  have hv₀ : 0 ≤ l2Pair g v v := integral_nonneg fun x => fiberPair_nonneg _
  calc
    _ ≤ 2*(2*Z*(l2Pair g q q+T^2*r*l2Pair g v v)) + A*(1+2*J*r)*l2Pair g v v :=
      h₀.trans (add_le_add (mul_le_mul_of_nonneg_left hsq (by norm_num)) le_rfl)
    _ ≤ 4*Z*l2Pair g q q + (4*Z*T^2+A*(1+2*J))*(r*l2Pair g v v) := by
      nlinarith only [mul_nonneg (mul_nonneg (zero_le_one.trans hA) hv₀) (sub_nonneg.mpr hr)]
    _ ≤ _ := by rw [mul_add C]; exact add_le_add (mul_le_mul_of_nonneg_right hC₂ hq₀)
                  (mul_le_mul_of_nonneg_right hC₃ (mul_nonneg hr₀ hv₀))

end
end Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.HessianGradient
