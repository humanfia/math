-- Adapted from: here:o027
import Submission.Lib.MonopoleCurve
import Submission.Lib.FramedWeitzenbock.SpinReaction
import Submission.Lib.MonopoleActionArcs.Coupling
import Submission.Lib.FramedDiracContinuation.DiracOperators
import Submission.Lib.FramedExterior

/-! # The action difference between two smooth monopoles -/

noncomputable section

namespace Submission.Lib.MonopoleActionArcs

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.MonopoleCurve
open Submission.Lib.FramedWeitzenbock Submission.Lib.SpinorFrame
open Submission.Lib.FramedExterior
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

section Integrals

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsFiniteMeasure μ]

private def integralC : C(M,ℝ) →L[ℝ] ℝ :=
  let integ : C(M,ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ x, f x ∂μ
    map_add' := fun f h => integral_add
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    map_smul' := fun k f => integral_const_mul k _ }
  integ.mkContinuous (μ.real univ) fun f => by
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ fun x => f.norm_coe_le_norm x)

/-- Integrated Euclidean pairing of continuous real coefficient rows. -/
private def dotIntegral : (Fin 3 → C(M,ℝ)) →ₗ[ℝ] (Fin 3 → C(M,ℝ)) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun b m => ∑ j, integralC μ (b j * m j))
    (fun b c m => by simp only [Pi.add_apply, add_mul, map_add, Finset.sum_add_distrib])
    (fun k b m => by simp only [Pi.smul_apply, smul_mul_assoc, map_smul, Finset.smul_sum])
    (fun b m n => by simp only [Pi.add_apply, mul_add, map_add, Finset.sum_add_distrib])
    (fun k b m => by simp only [Pi.smul_apply, mul_smul_comm, map_smul, Finset.smul_sum])

private theorem dotIntegral_eq (b m : Fin 3 → C(M,ℝ)) :
    dotIntegral μ b m = ∫ x, ∑ j, b j x * m j x ∂μ := by
  apply Eq.symm
  exact integral_finsetSum _ fun j _ => ((b j).continuous.mul (m j).continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end Integrals

/-- The symmetric real polarization of the Clifford moment. -/
def mixedMoment (j : Fin 3) (s t : Spinor) : ℝ := realPair ((-Complex.I) • cliff j s) t

private theorem moment_sub (j : Fin 3) (s t : Spinor) :
    moment j (s-t) = moment j s + moment j t - 2 * mixedMoment j s t := by
  fin_cases j <;> norm_num [mixedMoment, realPair, moment, cliff, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.sub_re, Complex.sub_im, smul_eq_mul] <;> ring

private theorem mixedMoment_continuous (j : Fin 3) :
    Continuous (fun z : Spinor × Spinor => mixedMoment j z.1 z.2) := by
  simp only [mixedMoment, ← spinPair_value, ← cliffL_apply]
  have hs : Continuous (fun z : Spinor × Spinor => (-Complex.I) • cliffL j z.1) :=
    (continuous_const_smul _).comp ((cliffL j).continuous.comp continuous_fst)
  exact (spinPair.continuous.comp hs).clm_apply continuous_snd

private def moments {M : Type*} [TopologicalSpace M] (s t : C(M,Spinor)) (j : Fin 3) : C(M,ℝ) :=
  (⟨_, mixedMoment_continuous j⟩ : C(Spinor × Spinor, ℝ)).comp (s.prodMk t)

private theorem moments_sub {M : Type*} [TopologicalSpace M] (s t : C(M,Spinor)) :
    moments (s-t) (s-t) = moments s s + moments t t - (2:ℝ) • moments s t := by
  funext j
  ext x
  exact moment_sub j (s x) (t x)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- The zero-order change of the Dirac operator when only the potential varies. -/
theorem dirac_potential_sub (f : Frame I M) (b c : M → Fin 3 → ℝ) (v : M → Spinor) (x : M) :
    f.dirac b v x - f.dirac c v x = ∑ j, (Complex.I * (b x j - c x j : ℝ)) • cliff j (v x) := by
  delta Frame.dirac
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [← cliffL_apply, ← map_sub, add_sub_add_right_eq_sub, add_sub_add_left_eq_sub,
    ← sub_smul, ← mul_sub, ← Complex.ofReal_sub, map_smul]

private theorem mixed_dirac_pair (b : Fin 3 → ℝ) (s t : Spinor) :
    spinPair (∑ j, (Complex.I * (b j : ℂ)) • cliff j s) t =
      -(∑ j, b j * mixedMoment j s t) := by
  simp only [map_sum, sum_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have eq : (Complex.I * (b j : ℂ)) • cliff j s = (-b j) • ((-Complex.I) • cliff j s) := by
    rw [← smul_assoc, Complex.real_smul, Complex.ofReal_neg, neg_mul_neg, mul_comm]
  rw [eq, map_smul]
  change (-b j) * spinPair ((-Complex.I) • cliff j s) t = _
  rw [spinPair_value, neg_mul]
  rfl

variable [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- A potential component as an element of the uniform space of continuous fields. -/
def oneRow (P : OneForm I (M := M)) (j : Fin 3) : C(M,ℝ) :=
  ⟨_, (Submission.Lib.ReebFlow.contMDiff_oneForm_apply P (g.frame.vec j)).continuous⟩

private def twoRow (F : TwoForm I (M := M)) (j : Fin 3) : C(M,ℝ) :=
  ⟨_, (Submission.Lib.ReebFlow.contMDiff_twoForm_apply F (g.frame.vec (j+1)) (g.frame.vec (j+2))).continuous⟩

private def amplitude {h : OneForm I (M := M)} {r : ℝ} {u : Configuration I M}
    (hu : Solves g h r u) : C(M,Spinor) :=
  ⟨fun x => Real.sqrt r • u.spinor x, (continuous_const_smul _).comp hu.1.continuous⟩

private theorem moments_eq {h : OneForm I (M := M)} {r : ℝ} {u : Configuration I M}
    (hr : 0 ≤ r) (hu : Solves g h r u) {dh : TwoForm I (M := M)} (hdh : IsExteriorDerivative I h dh) :
    moments (amplitude g hu) (amplitude g hu) = twoRow g u.curvature + r • oneRow g a - twoRow g dh := by
  funext j
  ext x
  change moment j (Real.sqrt r • u.spinor x) = g.frame.magnetic u.curvature x j +
    r * g.frame.components a x j - g.frame.magnetic dh x j
  rw [hu.2.2.2, moment_real_smul, Real.sq_sqrt hr, magnetic_eq_curl g.frame hdh]
  ring

variable [BorelSpace M] [CompactSpace M] [FiniteDimensional ℝ E]

/-- Integration by parts for the framed pairing of exact curvatures. -/
def StokesPairing : Prop := ∀ {P Q : OneForm I (M := M)} {F G : TwoForm I (M := M)},
  IsExteriorDerivative I P F → IsExteriorDerivative I Q G → pairing g P G = pairing g Q F

private theorem cross_pair_zero [IsFiniteMeasure g.vol] (hdiv : Submission.Lib.FramedDiracContinuation.DivergenceIdentity g)
    {h : OneForm I (M := M)} {r s : ℝ} {u v : Configuration I M}
    (hu : Solves g h r u) (hv : Solves g h s v) :
    dotIntegral g.vol (oneRow g v.potential - oneRow g u.potential)
      (moments (amplitude g hv) (amplitude g hu)) = 0 := by
  let S := amplitude g hv
  let T := amplitude g hu
  have hS : ContMDiff I 𝓘(ℝ,Spinor) ∞ (⇑S) :=
    (Real.sqrt s • ContinuousLinearMap.id ℝ Spinor).contDiff.contMDiff.comp hv.1
  have hT : ContMDiff I 𝓘(ℝ,Spinor) ∞ (⇑T) :=
    (Real.sqrt r • ContinuousLinearMap.id ℝ Spinor).contDiff.contMDiff.comp hu.1
  have hD (x : M) : g.frame.dirac (g.frame.components v.potential) S x = 0 :=
    (dirac_const_smul _ _ hv.1 x).trans (by rw [hv.2.2.1, smul_zero])
  have hE (x : M) : g.frame.dirac (g.frame.components u.potential) T x = 0 :=
    (dirac_const_smul _ _ hu.1 x).trans (by rw [hu.2.2.1, smul_zero])
  let := FiniteDimensional.completeSpace ℝ E
  have hz := Submission.Lib.FramedDiracContinuation.integral_dirac_symm g hdiv
    (B := g.frame.components u.potential)
    (fun j => Submission.Lib.ReebFlow.contMDiff_oneForm_apply u.potential (g.frame.vec j)) hS hT
  simp_rw [← spinPair_value] at hz
  simp_rw [hE, map_zero, integral_zero] at hz
  rw [dotIntegral_eq]
  calc
    _ = ∫ x, spinPair (g.frame.dirac (g.frame.components u.potential) S x) (T x) ∂g.vol := by
      apply integral_congr_ae (ae_of_all _ _)
      intro x
      let b (j : Fin 3) := g.frame.components v.potential x j - g.frame.components u.potential x j
      change (∑ j, b j * mixedMoment j (S x) (T x)) = _
      have he := dirac_potential_sub g.frame (g.frame.components v.potential)
        (g.frame.components u.potential) S x
      rw [hD, zero_sub] at he
      have hp := congrArg (fun k => spinPair k (T x)) he
      change spinPair (-g.frame.dirac (g.frame.components u.potential) S x) (T x) =
        spinPair (∑ j, (Complex.I * (b j : ℂ)) • cliff j (S x)) (T x) at hp
      rw [map_neg, neg_apply, mixed_dirac_pair] at hp
      exact (neg_inj.mp hp).symm
    _ = 0 := hz

omit [FiniteDimensional ℝ E] in
private theorem dot_pairing [IsFiniteMeasure g.vol] (P : OneForm I (M := M))
    (F : TwoForm I (M := M)) : dotIntegral g.vol (oneRow g P) (twoRow g F) = pairing g P F :=
  dotIntegral_eq g.vol _ _

/-- A symmetric two-solution action identity. The remainder is cubic in changes of
the physical fields and involves neither a derivative in the coupling nor a gauge choice. -/
theorem action_secant [IsFiniteMeasure g.vol] (stokes : StokesPairing g)
    (hdiv : Submission.Lib.FramedDiracContinuation.DivergenceIdentity g) {h : OneForm I (M := M)} {da : TwoForm I (M := M)}
    (hda : IsExteriorDerivative I a da)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) {u v : Configuration I M}
    (hu : Solves g h r u) (hv : Solves g h s v) :
    2 * (criticalValue g h s v - criticalValue g h r u) +
      (s-r) * (energy g 0 v + energy g 0 u) / 2 =
    ∫ x, ∑ j, (g.frame.components v.potential x j - g.frame.components u.potential x j) *
      moment j (Real.sqrt s • v.spinor x - Real.sqrt r • u.spinor x) ∂g.vol := by
  let := FiniteDimensional.completeSpace ℝ E
  have hdh := isExteriorDerivative_frame g.frame h
  let B := oneRow g v.potential - oneRow g u.potential
  let S := amplitude g hv
  let T := amplitude g hu
  have hzero := cross_pair_zero g hdiv hu hv
  have hA : (2 : ℝ) • oneRow g a = twoRow g da := by
    funext j
    ext x
    change 2 * g.frame.components a x j = g.frame.magnetic da x j
    rw [magnetic_eq_curl g.frame hda, g.adapted]
  have hab (P : OneForm I (M := M)) (F : TwoForm I (M := M)) (hP : IsExteriorDerivative I P F) :
      2 * dotIntegral g.vol (oneRow g P) (oneRow g a) = pairing g a F := calc
    _ = dotIntegral g.vol (oneRow g P) ((2:ℝ) • oneRow g a) := (map_smul ..).symm
    _ = _ := by rw [hA, dot_pairing, stokes hP hda]
  have hb := hab v.potential v.curvature hv.2.1
  have hc := hab u.potential u.curvature hu.2.1
  have hx := stokes hv.2.1 hu.2.1
  have hh := stokes hv.2.1 hdh
  have hh' := stokes hu.2.1 hdh
  have heq : dotIntegral g.vol B (moments (S-T) (S-T)) =
      dotIntegral g.vol B (moments S S) + dotIntegral g.vol B (moments T T) := by
    rw [moments_sub, map_sub, map_add, map_smul]
    change _ - (2:ℝ) * dotIntegral g.vol _ (moments (amplitude g hv) (amplitude g hu)) = _
    rw [hzero, mul_zero, sub_zero]
  have hmain : 2 * (criticalValue g h s v - criticalValue g h r u) +
      (s-r) * (energy g 0 v + energy g 0 u) / 2 =
      dotIntegral g.vol B (moments (S-T) (S-T)) := by
    rw [heq, moments_eq g hs hv hdh, moments_eq g hr hu hdh]
    simp only [B, map_sub, map_add, map_smul, LinearMap.sub_apply, smul_eq_mul, dot_pairing]
    simp only [criticalValue, charge, energy, zero_sub]
    linear_combination - hx + 2 * (hh - hh') - (s+r)/2 * (hb-hc)
  exact hmain.trans (dotIntegral_eq g.vol B _)

private theorem moment_bound (j : Fin 3) (s : Spinor) : |moment j s| ≤ 2 * ‖s‖ ^ 2 := by
  have hnorm : ‖cliff j s‖ = ‖s‖ := by
    fin_cases j <;> simp [cliff, Prod.norm_def, max_comm]
  rw [moment, ← spinPair_value]
  exact (spinPair_bound _ _).trans_eq (by rw [norm_smul, norm_neg, Complex.norm_I, one_mul, hnorm]; ring)

omit [BorelSpace M] [CompactSpace M] [FiniteDimensional ℝ E] in
private theorem secant_bound [IsFiniteMeasure g.vol] {b : M → Fin 3 → ℝ} {φ : M → Spinor} {K L : ℝ}
    (hK : 0 ≤ K) (hb : ∀ x j, |b x j| ≤ K) (hφ : ∀ x, ‖φ x‖ ≤ L) :
    ‖∫ x, ∑ j, b x j * moment j (φ x) ∂g.vol‖ ≤ 6 * K * L^2 * g.vol.real univ := by
  apply norm_integral_le_of_norm_le_const
  refine ae_of_all _ fun x => ?_
  calc
    _ ≤ ∑ _j : Fin 3, K * (2*L^2) := norm_sum_le_of_le _ fun j _ => by
      rw [Real.norm_eq_abs, abs_mul]
      apply mul_le_mul (hb x j) _ (abs_nonneg _) hK
      exact (moment_bound j _).trans <| by gcongr; exact hφ x
    _ = _ := by simp; ring

omit [FiniteDimensional ℝ E] in
private theorem energy_from_amplitude [IsFiniteMeasure g.vol] {ρ : ℝ → ℝ} {u : ℝ → Configuration I M} {y : ℝ}
    {h : OneForm I (M := M)} {dh : TwoForm I (M := M)} (hdh : IsExteriorDerivative I h dh)
    (hρ : ContinuousAt ρ y) (hy : 0 < ρ y) (S : ℝ → C(M,Spinor)) (hs : ContinuousAt S y)
    (hspec : ∀ᶠ b in 𝓝 y, Solves g h (ρ b) (u b) ∧ ∀ x, S b x = Real.sqrt (ρ b) • (u b).spinor x) :
    ContinuousAt (fun b => energy g 0 (u b)) y := by
  let F (b : ℝ) := moments (S b) (S b) - ρ b • oneRow g a + twoRow g dh
  have hF (j : Fin 3) : ContinuousAt (fun b => F b j) y := by
    have hm : ContinuousAt (fun b => moments (S b) (S b) j) y :=
      ((ContinuousMap.continuous_postcomp _).comp ContinuousMap.continuous_prodMk).continuousAt.comp
        (hs.prodMk hs)
    exact (hm.sub (hρ.smul continuousAt_const)).add continuousAt_const
  have hc : ContinuousAt (fun b => -dotIntegral g.vol (oneRow g a) (F b)) y := by
    apply ContinuousAt.neg
    exact tendsto_finsetSum _ fun j _ => (integralC g.vol).continuous.continuousAt.comp
      (continuousAt_const.mul (hF j))
  apply hc.congr_of_eventuallyEq
  filter_upwards [hspec, hρ.eventually (lt_mem_nhds hy)] with b ⟨hb, he⟩ hp
  have hs' : S b = amplitude g hb := ContinuousMap.ext he
  have hFe : F b = twoRow g (u b).curvature := by
    dsimp only [F]
    rw [hs', moments_eq g hp.le hb hdh]
    abel
  rw [hFe, dot_pairing]
  simp [energy]

/-- Along a differentiable coupling and physical spinor, a locally bounded change
of potential suffices to differentiate the action. No curvature derivative is required. -/
theorem hasDerivAt_criticalValue [IsFiniteMeasure g.vol] (stokes : StokesPairing g)
    (hdiv : Submission.Lib.FramedDiracContinuation.DivergenceIdentity g) {h : OneForm I (M := M)}
    {da : TwoForm I (M := M)} (hda : IsExteriorDerivative I a da)
    {ρ : ℝ → ℝ} {u : ℝ → Configuration I M} {y a' : ℝ} (hy : 0 < ρ y)
    (hρ : HasDerivAt ρ a' y) (S : ℝ → C(M,Spinor)) (hS : DifferentiableAt ℝ S y)
    (hfields : ∀ᶠ b in 𝓝 y, Solves g h (ρ b) (u b) ∧ ∀ x, S b x = Real.sqrt (ρ b) • (u b).spinor x)
    (hB : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b in 𝓝 y, ∀ x j,
      |g.frame.components (u b).potential x j - g.frame.components (u y).potential x j| ≤ K) :
    HasDerivAt (fun b => criticalValue g h (ρ b) (u b)) (-(energy g 0 (u y)) * a' / 2) y := by
  let := FiniteDimensional.completeSpace ℝ E
  let A (b : ℝ) := criticalValue g h (ρ b) (u b)
  let en (b : ℝ) := energy g 0 (u b)
  let R (b : ℝ) := 2 * (A b - A y) + (ρ b - ρ y) * (en b + en y) / 2
  obtain ⟨K, hK, hbnd⟩ := hB
  obtain ⟨L, _, hLip⟩ := hS.hasDerivAt.isBigO_sub.exists_pos
  have hb : ∀ᶠ b in 𝓝 y, ‖R b‖ ≤ 6 * K * (L * |b-y|)^2 * g.vol.real univ := by
    filter_upwards [hfields, hρ.continuousAt.eventually (lt_mem_nhds hy), hbnd, hLip.bound] with
      b hf hp hB' hLip'
    have he := action_secant g stokes hdiv hda hy.le hp.le hfields.self_of_nhds.1 hf.1
    dsimp only [R, A, en]
    rw [he]
    apply secant_bound g hK hB'
    intro x
    rw [← hf.2, ← hfields.self_of_nhds.2]
    exact ((S b - S y).norm_coe_le_norm x).trans hLip'
  have hne : ∀ᶠ b in 𝓝[≠] y, b ≠ y := self_mem_nhdsWithin
  have hR : Tendsto (fun b => R b / (b-y)) (𝓝[≠] y) (𝓝 0) := by
    let C := 6 * K * L^2 * g.vol.real univ
    apply squeeze_zero_norm' (a := fun b => C * |b-y|)
    · filter_upwards [hb.filter_mono nhdsWithin_le_nhds, hne] with b hb hne
      rw [Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))]
      exact hb.trans_eq (by dsimp only [C]; ring)
    · have hh : ContinuousAt (fun b => C * |b-y|) y := by fun_prop
      simpa only [sub_self, abs_zero, mul_zero] using hh.tendsto.mono_left (nhdsWithin_le_nhds (s := {y}ᶜ))
  have hE := energy_from_amplitude g (isExteriorDerivative_frame g.frame h) hρ.continuousAt hy S hS.continuousAt hfields
  have hE' : Tendsto en (𝓝[≠] y) (𝓝 (en y)) := hE.continuousWithinAt
  have ha := ((hR.div_const 2).sub ((hρ.tendsto_slope.mul (hE'.add_const (en y))).div_const 4))
  apply hasDerivAt_iff_tendsto_slope.mpr
  have val : (0 : ℝ) / 2 - a' * (en y + en y) / 4 = -(energy g 0 (u y)) * a' / 2 := by
    dsimp only [en]
    ring
  rw [val] at ha
  apply ha.congr' (f₂ := slope A y)
  filter_upwards [hne] with b hb'
  simp only [slope_def_field, R]
  field_simp [sub_ne_zero.mpr hb']
  ring

/-- The pointwise application of a bounded bilinear form on compact continuous sections. -/
private def onSections {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (m : X →L[ℝ] Y →L[ℝ] Z) : C(M,X) →L[ℝ] C(M,Y) →L[ℝ] C(M,Z) := by
  let pair (u : C(M,X)) (v : C(M,Y)) : C(M,Z) :=
    ⟨fun x => m (u x) (v x), (m.continuous.comp u.continuous).clm_apply v.continuous⟩
  let b := LinearMap.mk₂ ℝ pair
    (fun a b c => ContinuousMap.ext fun x => by simp [pair])
    (fun k a b => ContinuousMap.ext fun x => by simp [pair])
    (fun a b c => ContinuousMap.ext fun x => by simp [pair])
    (fun k a b => ContinuousMap.ext fun x => by simp [pair])
  exact b.mkContinuous₂ ‖m‖ fun u v => (ContinuousMap.norm_le _ (by positivity)).mpr
    fun x => m.le_of_opNorm₂_le_of_le le_rfl (u.norm_coe_le_norm x) (v.norm_coe_le_norm x)

omit [MeasurableSpace M] [BorelSpace M] in
private theorem analytic_moments {S : ℝ → C(M,Spinor)} {y : ℝ} (hS : AnalyticAt ℝ S y) (j : Fin 3) :
    AnalyticAt ℝ (fun t => moments (S t) (S t) j) y := by
  let T := ((-Complex.I) • cliffL j).restrictScalars ℝ
  let m := spinPair.comp T
  have h := ((onSections (M := M) m).analyticAt_bilinear (S y, S y)).comp
    (f := fun t => (S t, S t)) (hS.prod hS)
  apply h.congr
  apply Filter.Eventually.of_forall
  intro t
  ext x
  change spinPair ((-Complex.I) • cliffL j (S t x)) (S t x) = mixedMoment j (S t x) (S t x)
  rw [spinPair_value, cliffL_apply]
  rfl

/-- Along an analytic coupling and analytic physical fields in uniform norm,
the critical action is real analytic. The magnetic equation gives the curvature
from the physical spinor, so no curvature regularity in the parameter is needed. -/
theorem analyticAt_criticalValue [IsFiniteMeasure g.vol] {h : OneForm I (M := M)}
    {ρ : ℝ → ℝ} {u : ℝ → Configuration I M} {y : ℝ} (hρ : AnalyticAt ℝ ρ y) (hy : 0 < ρ y)
    (hB : ∀ j, AnalyticAt ℝ (fun t => oneRow g (u t).potential j) y)
    (S : ℝ → C(M,Spinor)) (hS : AnalyticAt ℝ S y)
    (hfields : ∀ᶠ t in 𝓝 y, Solves g h (ρ t) (u t) ∧ ∀ x, S t x = Real.sqrt (ρ t) • (u t).spinor x) :
    AnalyticAt ℝ (fun t => criticalValue g h (ρ t) (u t)) y := by
  let := FiniteDimensional.completeSpace ℝ E
  let dh := frameExteriorDerivative g.frame h
  let F (t : ℝ) := moments (S t) (S t) - ρ t • oneRow g a + twoRow g dh
  have hF (j : Fin 3) : AnalyticAt ℝ (fun t => F t j) y :=
    ((analytic_moments hS j).sub (hρ.smul analyticAt_const)).add analyticAt_const
  have hpair {b : ℝ → Fin 3 → C(M,ℝ)} (hb : ∀ j, AnalyticAt ℝ (fun t => b t j) y) :
      AnalyticAt ℝ (fun t => dotIntegral g.vol (b t) (F t)) y := by
    change AnalyticAt ℝ (fun t => ∑ j, integralC g.vol (b t j * F t j)) y
    apply Finset.analyticAt_fun_sum
    intro j _
    exact ((integralC g.vol).analyticAt _).comp ((hb j).mul (hF j))
  let Ma (t : ℝ) := dotIntegral g.vol (oneRow g a) (F t)
  let Mh (t : ℝ) := dotIntegral g.vol (oneRow g h) (F t)
  let MB (t : ℝ) := dotIntegral g.vol (oneRow g (u t).potential) (F t)
  have hMB : AnalyticAt ℝ MB y := hpair (b := fun t => oneRow g (u t).potential) hB
  have hMh : AnalyticAt ℝ Mh y := hpair (b := fun _ => oneRow g h) (fun _ => analyticAt_const)
  have hMa : AnalyticAt ℝ Ma y := hpair (b := fun _ => oneRow g a) (fun _ => analyticAt_const)
  have ha : AnalyticAt ℝ (fun t => (MB t - 2 * Mh t + ρ t * Ma t) / 2) y :=
    ((hMB.sub (analyticAt_const.mul hMh)).add (hρ.mul hMa)).div analyticAt_const (by norm_num)
  apply ha.congr
  filter_upwards [hfields, hρ.continuousAt.eventually (lt_mem_nhds hy)] with t ⟨ht, he⟩ hpos
  have hs : S t = amplitude g ht := ContinuousMap.ext he
  have hFeq : F t = twoRow g (u t).curvature := by
    simp only [F, hs, moments_eq g hpos.le ht (isExteriorDerivative_frame g.frame h), dh]
    abel
  simp only [Ma, Mh, MB, hFeq, dot_pairing, criticalValue, charge, energy]
  ring

end Submission.Lib.MonopoleActionArcs
