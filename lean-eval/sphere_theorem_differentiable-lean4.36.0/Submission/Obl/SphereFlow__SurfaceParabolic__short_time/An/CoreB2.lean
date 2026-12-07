import Mathlib
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Interface
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.Basic
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.Integral
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.Euclid
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.Bootstrap
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreA
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreB1
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.RegFamily
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreB2Gen
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreB2Man
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreB2Lim
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreB2Int

/-!
# The analytic core `ACT`

From the regularized family (`reg_family`): the limit `w` (`CoreB2Lim`) solves the integral
equation `w t = φ + ∫₀ᵗ F (w s) ds` (`CoreB2Int`); in every chart the integrand is a smooth
function of the 2-jet, so the bootstrap (`contDiffOn_of_integral_rep`) gives joint smoothness on
`[0,T₀) × target`; the fundamental theorem of calculus gives the equation.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

universe u

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time

namespace CoreB2

lemma fderiv_fderiv_apply' {g : R2 → ℝ} {z : R2} (hg : ContDiffAt ℝ 2 g z) (u v : R2) :
    fderiv ℝ (fun y => fderiv ℝ g y v) z u = fderiv ℝ (fderiv ℝ g) z u v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] {A : Atlas M}

/-- The integrand of the integral equation, as a function of the 2-jet in chart `i`. -/
noncomputable def jetF (A : Atlas M) (P : EllOp A) (K : M → ℝ) (k : ℝ) (i : A.ι) (z : R2)
    (v : ℝ) (p : R2 →L[ℝ] ℝ) (q : R2 →L[ℝ] R2 →L[ℝ] ℝ) : ℝ :=
  k + Real.exp (-2 * v) * ((∑ j, ∑ l, P.a i z j l * q (eb j) (eb l) +
    ∑ j, P.b i z j * p (eb j)) - K ((A.ch i).symm z))

omit [CompactSpace M] [T2Space M] in
lemma jetF_smooth (P : EllOp A) {K : M → ℝ} (hK : A.Smooth K) (k : ℝ) (i : A.ι) :
    ContDiffOn ℝ ∞ (fun p : R2 × ℝ × (R2 →L[ℝ] ℝ) × (R2 →L[ℝ] R2 →L[ℝ] ℝ) =>
      jetF A P K k i p.1 p.2.1 p.2.2.1 p.2.2.2) ((A.ch i).target ×ˢ univ) := by
  have hfst : MapsTo (fun p : R2 × ℝ × (R2 →L[ℝ] ℝ) × (R2 →L[ℝ] R2 →L[ℝ] ℝ) => p.1)
      ((A.ch i).target ×ˢ univ) (A.ch i).target := fun p hp => hp.1
  have hf : ContDiffOn ℝ ∞ (fun p : R2 × ℝ × (R2 →L[ℝ] ℝ) × (R2 →L[ℝ] R2 →L[ℝ] ℝ) => p.1)
      ((A.ch i).target ×ˢ univ) := contDiff_fst.contDiffOn
  have ha : ∀ j l, ContDiffOn ℝ ∞
      (fun p : R2 × ℝ × (R2 →L[ℝ] ℝ) × (R2 →L[ℝ] R2 →L[ℝ] ℝ) => P.a i p.1 j l)
      ((A.ch i).target ×ˢ univ) := fun j l => (P.a_smooth i j l).comp hf hfst
  have hb : ∀ j, ContDiffOn ℝ ∞
      (fun p : R2 × ℝ × (R2 →L[ℝ] ℝ) × (R2 →L[ℝ] R2 →L[ℝ] ℝ) => P.b i p.1 j)
      ((A.ch i).target ×ˢ univ) := fun j => (P.b_smooth i j).comp hf hfst
  have hKc : ContDiffOn ℝ ∞
      (fun p : R2 × ℝ × (R2 →L[ℝ] ℝ) × (R2 →L[ℝ] R2 →L[ℝ] ℝ) => K ((A.ch i).symm p.1))
      ((A.ch i).target ×ˢ univ) := (hK i).comp hf hfst
  have hq : ∀ j l, ContDiff ℝ ∞
      (fun p : R2 × ℝ × (R2 →L[ℝ] ℝ) × (R2 →L[ℝ] R2 →L[ℝ] ℝ) => p.2.2.2 (eb j) (eb l)) :=
    fun j l => (contDiff_snd.snd.snd.clm_apply contDiff_const).clm_apply contDiff_const
  have hp : ∀ j, ContDiff ℝ ∞
      (fun p : R2 × ℝ × (R2 →L[ℝ] ℝ) × (R2 →L[ℝ] R2 →L[ℝ] ℝ) => p.2.2.1 (eb j)) :=
    fun j => contDiff_snd.snd.fst.clm_apply contDiff_const
  have hv : ContDiff ℝ ∞
      (fun p : R2 × ℝ × (R2 →L[ℝ] ℝ) × (R2 →L[ℝ] R2 →L[ℝ] ℝ) => Real.exp (-2 * p.2.1)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd.fst)
  unfold jetF
  refine contDiffOn_const.add (hv.contDiffOn.mul ((ContDiffOn.add ?_ ?_).sub hKc))
  · exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun l _ => (ha j l).mul (hq j l).contDiffOn
  · exact ContDiffOn.sum fun j _ => (hb j).mul (hp j).contDiffOn

namespace RegData

variable {P : EllOp A} {K : M → ℝ} {k : ℝ} {φ : M → ℝ} (D : RegData A P K k φ)

/-- In chart `i`, the nonlinearity of the limit is the jet function of its chart
representation. -/
lemma Fop_eq_jetF (hP : P.Compatible) {s : ℝ} (hs : s ∈ Icc 0 D.T₀) (i : A.ι) {z : R2}
    (hz : z ∈ (A.ch i).target) :
    A.Fop P K k (D.w s) ((A.ch i).symm z) = jetF A P K k i z (D.w s ((A.ch i).symm z))
      (fderiv ℝ (fun z => D.w s ((A.ch i).symm z)) z)
      (fderiv ℝ (fderiv ℝ (fun z => D.w s ((A.ch i).symm z))) z) := by
  have hx : (A.ch i).symm z ∈ (A.ch i).source := (A.ch i).map_target hz
  have hsm := D.w_smooth hs
  have hc : ContDiffAt ℝ 2 (D.w s ∘ (A.ch i).symm) z := smooth_contDiffAt_nat A hsm hz 2
  have key : ∀ j l, fderiv ℝ (fun y => fderiv ℝ (D.w s ∘ (A.ch i).symm) y (eb l)) z (eb j) =
      fderiv ℝ (fderiv ℝ (fun z => D.w s ((A.ch i).symm z))) z (eb j) (eb l) :=
    fun j l => fderiv_fderiv_apply' hc _ _
  unfold Atlas.Fop jetF
  rw [op_eq_loc A P hP hsm hx]
  unfold EllOp.loc
  rw [(A.ch i).right_inv hz]
  simp only [key]
  rfl

/-- Step 5: joint smoothness in every chart, from the bootstrap. -/
lemma bootstrap (hP : P.Compatible) (hK : A.Smooth K) (i : A.ι) :
    ContDiffOn ℝ ∞ (fun p : ℝ × R2 => D.w p.1 ((A.ch i).symm p.2))
      (Ico 0 D.T₀ ×ˢ (A.ch i).target) := by
  have h3 := D.step3 i
  refine contDiffOn_of_integral_rep (A.ch i).open_target D.hT₀
    (fun t z => D.w t ((A.ch i).symm z)) (jetF A P K k i) (jetF_smooth P hK k i) h3.1 h3.2 ?_
  intro t ht z hz
  show D.w t ((A.ch i).symm z) = D.w 0 ((A.ch i).symm z) + ∫ s in (0 : ℝ)..t,
    jetF A P K k i z (D.w s ((A.ch i).symm z)) (fderiv ℝ (fun z => D.w s ((A.ch i).symm z)) z)
      (fderiv ℝ (fderiv ℝ (fun z => D.w s ((A.ch i).symm z))) z)
  rw [D.w_integral_eq hK ht, D.w_zero]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  exact D.Fop_eq_jetF hP ⟨hs.1, hs.2.trans ht.2⟩ i hz

/-- Continuity in time of the nonlinearity along the limit. -/
lemma Fw_continuousOn (hP : P.Compatible) (x : M) :
    ContinuousOn (fun r => A.Fop P K k (D.w r) x) (Icc 0 D.T₀) := by
  obtain ⟨i, hi⟩ := exists_sigma_ne A x
  have hx := mem_source_of_tsupport A (mem_tsupport_of_ne A hi)
  have hz : A.ch i x ∈ (A.ch i).target := (A.ch i).map_source hx
  have h3 := (D.step3 i).2
  have hc : ∀ m, ContinuousOn (fun r => iteratedFDeriv ℝ m (A.hat i (D.w r)) (A.ch i x))
      (Icc 0 D.T₀) := by
    intro m
    have hf : ContinuousOn (fun r : ℝ => (r, A.ch i x)) (Icc 0 D.T₀) :=
      (continuous_id.prodMk continuous_const).continuousOn
    have hm : MapsTo (fun r : ℝ => (r, A.ch i x)) (Icc 0 D.T₀)
        (Icc 0 D.T₀ ×ˢ (A.ch i).target) := fun r hr => ⟨hr, hz⟩
    have := (h3 m).comp hf hm
    simp only [Function.comp_def] at this
    exact this
  have hw0 : ContinuousOn (fun r => D.w r x) (Icc 0 D.T₀) := by
    have := (continuous_eval_const (fun _ : Fin 0 => (0 : R2))).comp_continuousOn (hc 0)
    simp only [Function.comp_def, iteratedFDeriv_zero_apply, hat_apply_ch A _ hx] at this
    exact this
  have h2 : ∀ j l : Fin 2, ContinuousOn
      (fun r => iteratedFDeriv ℝ 2 (A.hat i (D.w r)) (A.ch i x) ![eb j, eb l]) (Icc 0 D.T₀) := by
    intro j l
    have := (continuous_eval_const (![eb j, eb l] : Fin 2 → R2)).comp_continuousOn (hc 2)
    simp only [Function.comp_def] at this
    exact this
  have h1 : ∀ j : Fin 2, ContinuousOn
      (fun r => iteratedFDeriv ℝ 1 (A.hat i (D.w r)) (A.ch i x) ![eb j]) (Icc 0 D.T₀) := by
    intro j
    have := (continuous_eval_const (![eb j] : Fin 1 → R2)).comp_continuousOn (hc 1)
    simp only [Function.comp_def] at this
    exact this
  have hsum : ContinuousOn (fun r => ∑ j, ∑ l, P.a i (A.ch i x) j l *
        iteratedFDeriv ℝ 2 (A.hat i (D.w r)) (A.ch i x) ![eb j, eb l] +
      ∑ j, P.b i (A.ch i x) j * iteratedFDeriv ℝ 1 (A.hat i (D.w r)) (A.ch i x) ![eb j])
      (Icc 0 D.T₀) :=
    (continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun l _ =>
      continuousOn_const.mul (h2 j l)).add
      (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (h1 j))
  have hloc : ContinuousOn (fun r => P.loc i (D.w r) x) (Icc 0 D.T₀) :=
    hsum.congr fun r hr => loc_eq A P (D.w_smooth hr) i hx
  have hop : ContinuousOn (fun r => P.op (D.w r) x) (Icc 0 D.T₀) :=
    hloc.congr fun r hr => op_eq_loc A P hP (D.w_smooth hr) hx
  unfold Atlas.Fop
  exact continuousOn_const.add ((Real.continuous_exp.comp_continuousOn
    (continuousOn_const.mul hw0)).mul (hop.sub continuousOn_const))

/-- Step 6: the equation, by the fundamental theorem of calculus. -/
lemma hasDerivAt_w (hP : P.Compatible) (hK : A.Smooth K) {t : ℝ} (ht : t ∈ Ioo 0 D.T₀)
    (x : M) :
    HasDerivAt (fun s => D.w s x) (k + Real.exp (-2 * D.w t x) * (P.op (D.w t) x - K x)) t := by
  have hc := D.Fw_continuousOn hP x
  have hint : IntervalIntegrable (fun r => A.Fop P K k (D.w r) x) volume 0 t := by
    refine (hc.mono ?_).intervalIntegrable
    rw [uIcc_of_le ht.1.le]
    exact Icc_subset_Icc le_rfl ht.2.le
  have hmeas : StronglyMeasurableAtFilter (fun r => A.Fop P K k (D.w r) x) (𝓝 t) volume :=
    (hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
  have hca : ContinuousAt (fun r => A.Fop P K k (D.w r) x) t :=
    hc.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hd := (intervalIntegral.integral_hasDerivAt_right hint hmeas hca).const_add (φ x)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact D.w_integral_eq hK (Ioo_subset_Icc_self hs) x

end RegData

end CoreB2

open CoreB2 in
/-- The analytic core: short-time existence of a smooth solution. -/
theorem act : ACT.{u} := by
  intro M _ _ _ A P hP K hK k φ hφ
  obtain ⟨D⟩ := regData_exists P hP K hK k φ hφ
  exact ⟨D.T₀, D.hT₀, D.w, D.w_zero, fun i => D.bootstrap hP hK i,
    fun t ht x => D.hasDerivAt_w hP hK ht x⟩

end Submission.Obl.SphereFlow__SurfaceParabolic__short_time
