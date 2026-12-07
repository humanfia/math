import Submission.Lib.MonopoleCoulomb
import Submission.Lib.MonopoleActionArcs
import Submission.Obl.Weinstein__hessianSpectralWindows.PhysicalSections

/-! # The centered slice graph norm of a pair of monopoles -/

noncomputable section
namespace Submission.Obl.Weinstein__irreducibleActionHalfArcs

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.MonopoleCoulomb Submission.Lib.MonopoleCurve Submission.Lib.MonopoleActionArcs
open Submission.Lib.SpinorFrame Submission.Lib.FramedExterior
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.HessianGradient
open Filter MeasureTheory Set
open scoped Manifold ContDiff Topology

-- The factorization is adapted from MonopoleResidual.lean, o008/x0017 at 4866f50.
-- Keeping the spinor as the first argument gives an L∞ × L² estimate.
private def remainderMap : Spinor →L[ℝ] Variation →L[ℝ] Fiber :=
  let rows : Variation →L[ℝ] Variation := ((1/2 : ℝ) • formPart).prod (spinPart.prod 0)
  ((fiberEquiv.toContinuousLinearMap.comp rows).postcomp Variation).comp spinorMassForm

private theorem remainderMap_apply (p : Spinor) (b : Fin 3 → ℝ) :
    remainderMap p (b,p,0) = fiberEquiv
      (fun j => (1/2 : ℝ) * realPair (Complex.I • cliff j p) p,
       ∑ j, b j • (Complex.I • cliff j p), 0) := by
  apply congrArg fiberEquiv
  change ((1/2 : ℝ) • (hessianPotential 0 p (b,p,0)).1,
    (hessianPotential 0 p (b,p,0)).2.1,0) = _
  simp [hessianPotential]
  rfl

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {h : OneForm I (M := M)} {r s : ℝ} {u v : Configuration I M}

/-- Difference of configurations in the spinor normalization of the endpoint Hessian. -/
def physicalDifference (r : ℝ) (u : Configuration I M) (s : ℝ) (v : Configuration I M) (x : M) :
    Variation := (g.frame.components v.potential x - g.frame.components u.potential x,
      Real.sqrt (2*s) • v.spinor x - Real.sqrt (2*r) • u.spinor x,0)

omit [FiniteDimensional ℝ E] in
private theorem difference_smooth (hu : Solves g h r u) (hv : Solves g h s v) :
    ContMDiff I 𝓘(ℝ,Variation) ∞ (physicalDifference g r u s v) := by
  have hb (P : OneForm I (M := M)) : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ (g.frame.components P) :=
    contMDiff_pi_module_iff.mpr fun j => Submission.Lib.ReebFlow.contMDiff_oneForm_apply P (g.frame.vec j)
  exact ((hb _).sub (hb _)).prodMk_space (((((Real.sqrt (2*s)) • ContinuousLinearMap.id ℝ Spinor).contDiff.contMDiff.comp hv.1).sub
    (((Real.sqrt (2*r)) • ContinuousLinearMap.id ℝ Spinor).contDiff.contMDiff.comp hu.1)).prodMk_space contMDiff_const)

private theorem curl_sub_potential (P Q : OneForm I (M := M)) (x : M) (j : Fin 3) :
    g.frame.curl (g.frame.components P - g.frame.components Q) x j =
      g.frame.curl (g.frame.components P) x j - g.frame.curl (g.frame.components Q) x j := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hh := curl_add_smul (f := g.frame) P Q (-1) x j
  have eq : g.frame.components (P + (-1 : ℝ) • Q) = g.frame.components P - g.frame.components Q := by
    funext y i
    change g.frame.components P y i + (-1 : ℝ) * g.frame.components Q y i = _ - _
    ring
  simpa only [eq, neg_one_mul, ← sub_eq_add_neg] using hh

private theorem moment_displacement (j : Fin 3) (p q : Spinor) :
    (moment j p - moment j q)/2 + realPair (Complex.I • cliff j q) (p-q) +
      (1/2 : ℝ) * realPair (Complex.I • cliff j (p-q)) (p-q) = 0 := by
  fin_cases j <;> norm_num [moment,cliff,realPair,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,smul_eq_mul] <;> ring

private theorem slice_equation (hu : Solves g h r u) (hv : Solves g h s v)
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrow : ∀ x, (hessian g r u 1 (physicalDifference g r u s v) x).2.2 = 0) (x : M) :
    let ξ := physicalDifference g r u s v
    fiberEquiv (hessian g r u 1 ξ x) + (s-r) • fiberEquiv (g.frame.components a x,0,0) +
      remainderMap (ξ x).2.1 (ξ x) = 0 := by
  let B := g.frame.components u.potential
  let C := g.frame.components v.potential
  let b := C - B
  let P : Submission.Lib.FramedDiracContinuation.Section I M := ⟨_, ((Real.sqrt (2*r)) • ContinuousLinearMap.id ℝ Spinor).contDiff.contMDiff.comp hu.1⟩
  let Q : Submission.Lib.FramedDiracContinuation.Section I M := ⟨_, ((Real.sqrt (2*s)) • ContinuousLinearMap.id ℝ Spinor).contDiff.contMDiff.comp hv.1⟩
  let p := Q-P
  let ξ := physicalDifference g r u s v
  change fiberEquiv (hessian g r u 1 ξ x) + (s-r) • _ + remainderMap (p x) (b x,p x,0) = 0
  rw [remainderMap_apply, ← fiberEquiv.map_smul, ← fiberEquiv.map_add, ← fiberEquiv.map_add, fiberEquiv.map_eq_zero_iff]
  apply Prod.ext
  · funext j
    have he := curl_sub_potential g v.potential u.potential x j
    rw [← magnetic_eq_curl g.frame hv.2.1, ← magnetic_eq_curl g.frame hu.2.1,
      hv.2.2.2, hu.2.2.2] at he
    have hm := moment_displacement j (Q x) (P x)
    have hq : moment j (Q x) = (2*s) * moment j (v.spinor x) := by
      change moment j (Real.sqrt (2*s) • v.spinor x) = _
      rw [moment_real_smul, Real.sq_sqrt (by positivity)]
    have hp : moment j (P x) = (2*r) * moment j (u.spinor x) := by
      change moment j (Real.sqrt (2*r) • u.spinor x) = _
      rw [moment_real_smul, Real.sq_sqrt (by positivity)]
    rw [hq,hp] at hm
    have hzero : g.frame.deriv j (fun _ : M => (0 : ℝ)) x = 0 := by simp [Frame.deriv, mfderiv_const]; rfl
    change g.frame.curl b x j + realPair (Complex.I • cliff j ((1*Real.sqrt (2*r)) • u.spinor x)) (p x) -
      g.frame.deriv j (fun _ : M => (0 : ℝ)) x + (s-r) * g.frame.components a x j +
      (1/2 : ℝ) * realPair (Complex.I • cliff j (p x)) (p x) = 0
    rw [one_mul,hzero,sub_zero]
    change g.frame.curl b x j + realPair (Complex.I • cliff j (P x)) (Q x-P x) + _ + _ = 0
    change g.frame.curl b x j = _ at he
    change _ + (1/2 : ℝ) * realPair (Complex.I • cliff j (Q x-P x)) (Q x-P x) = 0
    linear_combination he + hm
  · apply Prod.ext
    · let A (j : Fin 3) : C^∞⟮I,M;ℝ⟯ := ⟨_, Submission.Lib.ReebFlow.contMDiff_oneForm_apply u.potential (g.frame.vec j)⟩
      let D := Submission.Lib.FramedDiracContinuation.dirac g.frame A
      have hD (w : Submission.Lib.FramedDiracContinuation.Section I M) : D w x = g.frame.dirac B w x :=
        Submission.Lib.FramedDiracContinuation.dirac_apply g.frame A w x
      have hp : g.frame.dirac B p x = g.frame.dirac B Q x - g.frame.dirac B P x := by
        rw [← hD,← hD,← hD]
        exact congrArg (fun w : Submission.Lib.FramedDiracContinuation.Section I M => w x) (D.map_sub Q P)
      have h0P : g.frame.dirac B P x = 0 :=
        (dirac_const_smul _ _ hu.1 x).trans (by rw [hu.2.2.1,smul_zero])
      have h0Q : g.frame.dirac C Q x = 0 :=
        (dirac_const_smul _ _ hv.1 x).trans (by rw [hv.2.2.1,smul_zero])
      have hshift := frame_dirac_perturb g.frame B b Q 1 x
      simp only [one_smul,one_mul,b,Pi.sub_apply,add_sub_cancel] at hshift
      have hcl (j : Fin 3) : cliff j (p x) = cliff j (Q x) - cliff j (P x) :=
        by
          change cliff j (Q x - P x) = _
          simpa only [cliffL_apply] using (cliffL j).map_sub (Q x) (P x)
      change g.frame.dirac (fun y j => 1 * B y j) p x +
        (∑ j, b x j • (Complex.I • cliff j ((1*Real.sqrt (2*r)) • u.spinor x))) +
        (Complex.I * ((0:ℝ):ℂ)) • _ + (s-r) • 0 + (∑ j, b x j • (Complex.I • cliff j (p x))) = 0
      simp only [one_mul,Complex.ofReal_zero,mul_zero,zero_smul,smul_zero,add_zero,hp,h0P,sub_zero,
        hcl,smul_sub,Finset.sum_sub_distrib]
      change g.frame.dirac B Q x + (∑ j, b x j • Complex.I • cliff j (P x)) + _ = 0
      rw [show g.frame.dirac B Q x = -(∑ j, b x j • Complex.I • cliff j (Q x)) by
        exact eq_neg_of_add_eq_zero_left (hshift.symm.trans h0Q)]
      abel
    · change (hessian g r u 1 ξ x).2.2 + (s-r)*0 + 0 = 0
      simpa only [mul_zero,add_zero] using hrow x

/-- The squared L² distance measured in the physical spinor and connection. -/
def distanceSq (r : ℝ) (u : Configuration I M) (s : ℝ) (v : Configuration I M) : ℝ :=
  ∫ x, ‖fiberEquiv (physicalDifference g r u s v x)‖ ^ 2 ∂g.vol

variable [CompactSpace M] [BorelSpace M]

/-- Once the scalar row vanishes, the graph distance between two monopoles is
controlled by their L² distance and the change in coupling. The constant only
requires a uniform bound for the spinor difference. -/
theorem slice_graph_estimate (hu : Solves g h r u) (hr : 0 ≤ r) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C > 0, ∀ {s : ℝ} {v : Configuration I M}, Solves g h s v → 0 ≤ s →
      (∀ x, (hessian g r u 1 (physicalDifference g r u s v) x).2.2 = 0) →
      (∀ x, ‖(physicalDifference g r u s v x).2.1‖ ≤ K) →
      (∫ x, ‖fiberEquiv (physicalDifference g r u s v x)‖ ^ 2 +
        ‖fiberEquiv (hessian g r u 1 (physicalDifference g r u s v) x)‖ ^ 2 ∂g.vol) ≤
        C * ((s-r)^2 + distanceSq g r u s v) := by
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  let B := ‖remainderMap‖ * K * ‖fiberEquiv.symm.toContinuousLinearMap‖
  let V := g.vol.real univ
  refine ⟨max (2*V) (1+2*B^2), lt_max_of_lt_right (by positivity), ?_⟩
  intro s v hv hs hrow hspin
  let ξ := physicalDifference g r u s v
  let Lξ := hessian g r u 1 ξ
  have hd := difference_smooth g hu hv
  have hc : Continuous (fun x => ‖fiberEquiv (ξ x)‖ ^ 2) := (fiberEquiv.continuous.comp hd.continuous).norm.pow 2
  have hl : Continuous (fun x => ‖fiberEquiv (Lξ x)‖ ^ 2) :=
    (fiberEquiv.continuous.comp (HessianEnergy.hessian_smooth g hu.1 r 1 hd).continuous).norm.pow 2
  have hi {f : M → ℝ} (hc : Continuous f) : Integrable f g.vol :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hb (x : M) : ‖fiberEquiv (Lξ x)‖ ≤ |s-r| + B * ‖fiberEquiv (ξ x)‖ := by
    have ha : ‖fiberEquiv (g.frame.components a x,0,0)‖ = 1 := by
      have ha2 := VariationHilbert.physical_norm_sq (g.frame.components a x,0,0)
      rw [SpectralBands.fiberPair_apply] at ha2
      simp [variationPair,realPair,← sq,g.unit x] at ha2
      rcases ha2 with hp | hn
      · exact hp
      · linarith only [hn,norm_nonneg (fiberEquiv (g.frame.components a x,0,0))]
    have he := slice_equation g hu hv hr hs hrow x
    change fiberEquiv (Lξ x) + _ + _ = 0 at he
    have hrep : fiberEquiv (Lξ x) = -((s-r) • fiberEquiv (g.frame.components a x,0,0) +
        remainderMap (ξ x).2.1 (ξ x)) := by
      apply eq_neg_of_add_eq_zero_left
      rwa [← add_assoc]
    have hv' : ‖ξ x‖ ≤ ‖fiberEquiv.symm.toContinuousLinearMap‖ * ‖fiberEquiv (ξ x)‖ := by
      simpa using fiberEquiv.symm.toContinuousLinearMap.le_opNorm (fiberEquiv (ξ x))
    calc
      ‖fiberEquiv (Lξ x)‖ ≤ ‖(s-r) • fiberEquiv (g.frame.components a x,0,0)‖ +
          ‖remainderMap (ξ x).2.1 (ξ x)‖ := by rw [hrep,norm_neg]; exact norm_add_le .. 
      _ ≤ |s-r| + ‖remainderMap‖ * K * (‖fiberEquiv.symm.toContinuousLinearMap‖ * ‖fiberEquiv (ξ x)‖) := by
        rw [norm_smul,Real.norm_eq_abs,ha,mul_one]
        apply add_le_add le_rfl
        exact (remainderMap.le_opNorm₂ _ _).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (hspin x) (norm_nonneg remainderMap)) hv' (norm_nonneg _) (mul_nonneg (norm_nonneg remainderMap) hK))
      _ = _ := by dsimp only [B]; ring
  have hdisc (x : M) : ‖fiberEquiv (ξ x)‖^2 + ‖fiberEquiv (Lξ x)‖^2 ≤
      2*(s-r)^2 + (1+2*B^2) * ‖fiberEquiv (ξ x)‖^2 := by
    have hsquare := pow_le_pow_left₀ (norm_nonneg _) (hb x) 2
    nlinarith only [hsquare,sq_nonneg (|s-r| - B*‖fiberEquiv (ξ x)‖),sq_abs (s-r)]
  have hint := integral_mono (hi (hc.add hl)) (hi (continuous_const.add (hc.const_mul (1+2*B^2)))) hdisc
  simp only [Pi.add_apply] at hint
  rw [integral_add (integrable_const (2 * (s-r)^2)) ((hi hc).const_mul _),
    integral_const_mul (1+2*B^2) (fun x => ‖fiberEquiv (ξ x)‖^2), integral_const,
    smul_eq_mul] at hint
  change _ ≤ V * (2 * (s-r)^2) + (1+2*B^2)*distanceSq g r u s v at hint
  rw [mul_add]
  refine hint.trans (add_le_add ?_ ?_)
  · rw [show V * (2*(s-r)^2) = 2*V*(s-r)^2 by ring]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (le_max_right ..) (integral_nonneg fun x => sq_nonneg _)

/-- A smooth representative in the centered slice whose L² distance is no
larger than the original representative's lies in any prescribed graph ball
when the original fields are uniformly close and the couplings are close. -/
theorem graphSlice_of_distance_le (hu : Solves g h r u) (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ s in 𝓝 r, ∀ w v : Configuration I M,
      InTube g.frame u w δ → PhaseRelated w v → Solves g h s v →
      (∀ x, (hessian g r u 1 (physicalDifference g r u s v) x).2.2 = 0) →
      distanceSq g r u s v ≤ distanceSq g r u s w → InGraphSlice g r u s v ε := by
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  let S : C(M,Spinor) := ⟨u.spinor,hu.1.continuous⟩
  let T := ‖S‖
  let k := fun t : ℝ => Real.sqrt (2*t)
  let K := (k r + 1) * (T+1) + k r * T
  have hk0 (t) : 0 ≤ k t := Real.sqrt_nonneg _
  have hT : 0 ≤ T := norm_nonneg _
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  obtain ⟨C,hC,hbound⟩ := slice_graph_estimate g hu hr.le hK
  let B := ‖fiberEquiv.toContinuousLinearMap‖ * (1 + (k r + 1) + T)
  let V := g.vol.real univ
  let F := fun z : ℝ => C * (z^2 + V * (B*z)^2)
  have hF : Continuous F := by dsimp only [F]; fun_prop
  have hsmall : ∀ᶠ z in 𝓝 (0 : ℝ), F z < ε^2 := hF.continuousAt
    (gt_mem_nhds (show F 0 < ε^2 by simpa [F] using sq_pos_of_pos hε))
  obtain ⟨η,hη,hsmall'⟩ := Metric.mem_nhds_iff.mp hsmall
  let δ := min 1 (η/2)
  have hδ : 0 < δ := lt_min zero_lt_one (half_pos hη)
  have hδ1 : δ ≤ 1 := min_le_left .. 
  have hFδ : F δ < ε^2 := hsmall' (a := δ) (by
    change dist δ 0 < η
    rw [Real.dist_eq,sub_zero,abs_of_pos hδ]
    exact lt_of_le_of_lt (min_le_right ..) (half_lt_self hη))
  have hk : Continuous k := by dsimp only [k]; fun_prop
  refine ⟨δ,hδ,?_⟩
  filter_upwards [lt_mem_nhds hr,Metric.tendsto_nhds.mp (tendsto_id : Tendsto id (𝓝 r) (𝓝 r)) δ hδ,
    Metric.tendsto_nhds.mp (hk.continuousAt (x := r)) δ hδ] with s hs hsr hks
  rw [Real.dist_eq] at hsr hks
  have hks' : k s ≤ k r + 1 := by linarith only [le_abs_self (k s-k r),hks,hδ1]
  intro w v hwt hg hv hrow hmin
  obtain ⟨q,_,hq,_,hspin,_⟩ := hg
  have hnorm (x : M) : ‖v.spinor x‖ = ‖w.spinor x‖ := by
    have h := congrArg norm (hq x)
    rw [norm_mul,norm_star,norm_one] at h
    have h1 : ‖q x‖ = 1 := by nlinarith only [h,norm_nonneg (q x)]
    rw [hspin,norm_smul,h1,one_mul]
  have hscaled (x : M) : ‖(physicalDifference g r u s v x).2.1‖ ≤ K := by
    have hsx : ‖u.spinor x‖ ≤ T := S.norm_coe_le_norm x
    have hw : ‖w.spinor x‖ ≤ T+1 := calc
      ‖w.spinor x‖ ≤ ‖w.spinor x - u.spinor x‖ + ‖u.spinor x‖ := by
        simpa only [sub_add_cancel] using norm_add_le (w.spinor x-u.spinor x) (u.spinor x)
      _ ≤ _ := by linarith only [(hwt x).2,hsx,hδ1]
    calc
      _ ≤ ‖k s • v.spinor x‖ + ‖k r • u.spinor x‖ := norm_sub_le .. 
      _ ≤ K := by
        simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hk0 _),hnorm]
        exact add_le_add (mul_le_mul hks' hw (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left (S.norm_coe_le_norm x) (hk0 r))
  have hpoint (x : M) : ‖fiberEquiv (physicalDifference g r u s w x)‖ ≤ B*δ := by
    have hspin' : k s • w.spinor x - k r • u.spinor x =
        k s • (w.spinor x-u.spinor x) + (k s-k r) • u.spinor x := by module
    have hp : ‖k s • w.spinor x - k r • u.spinor x‖ ≤ (k r + 1)*δ + δ*T := calc
      _ ≤ ‖k s • (w.spinor x-u.spinor x)‖ + ‖(k s-k r) • u.spinor x‖ := by
        rw [hspin']; exact norm_add_le .. 
      _ ≤ _ := by
        simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hk0 s)]
        exact add_le_add (mul_le_mul hks' (hwt x).2.le (norm_nonneg _) (by positivity))
          (mul_le_mul hks.le (S.norm_coe_le_norm x) (norm_nonneg _) hδ.le)
    have hvn : ‖physicalDifference g r u s w x‖ ≤ (1+(k r+1)+T)*δ := by
      change ‖(g.frame.components w.potential x - g.frame.components u.potential x,
        k s • w.spinor x - k r • u.spinor x,(0:ℝ))‖ ≤ _
      simp only [Prod.norm_mk,norm_zero,max_le_iff]
      have hs1 : 0 ≤ (k r+1)*δ := mul_nonneg (by positivity) hδ.le
      have hs2 : 0 ≤ δ*T := mul_nonneg hδ.le hT
      refine ⟨?_,?_,?_⟩ <;> nlinarith only [(hwt x).1,hp,hs1,hs2,hδ]
    calc
      _ ≤ ‖fiberEquiv.toContinuousLinearMap‖ * ‖physicalDifference g r u s w x‖ :=
        fiberEquiv.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖fiberEquiv.toContinuousLinearMap‖ * ((1+(k r+1)+T)*δ) :=
        mul_le_mul_of_nonneg_left hvn (norm_nonneg fiberEquiv.toContinuousLinearMap)
      _ = _ := (mul_assoc ..).symm
  have hdist : distanceSq g r u s w ≤ V*(B*δ)^2 := by
    have hint := integral_mono_of_nonneg (μ := g.vol)
      (ae_of_all _ fun x => sq_nonneg ‖fiberEquiv (physicalDifference g r u s w x)‖)
      (integrable_const ((B*δ)^2)) (ae_of_all _ fun x => pow_le_pow_left₀ (norm_nonneg _) (hpoint x) 2)
    simpa only [distanceSq,V,integral_const,smul_eq_mul] using hint
  refine ⟨hrow,(hbound hv hs.le hrow hscaled).trans_lt (lt_of_le_of_lt ?_ hFδ)⟩
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply add_le_add _ (hmin.trans hdist)
  simpa only [sq_abs,id_eq] using pow_le_pow_left₀ (abs_nonneg _) hsr.le 2

end Submission.Obl.Weinstein__irreducibleActionHalfArcs
