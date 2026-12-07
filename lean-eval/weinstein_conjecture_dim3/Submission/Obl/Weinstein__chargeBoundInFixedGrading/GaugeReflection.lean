import Submission.Lib.FramedWeitzenbock.FrameCalculus
import Submission.Lib.SpinorFrame
import Submission.Obl.Weinstein__chargeBoundInFixedGrading.SpectralWindows

-- Adapted from o008, origin/split/s005, GaugeReflection.lean.

/-! # Charge conjugation and unitary gauge changes for the grading path -/

namespace Submission.Obl.Weinstein__chargeBoundInFixedGrading

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.FramedWeitzenbock (frame_deriv_linear frame_deriv_bilinear)
open Submission.Lib.SpinorFrame (cliffL cliffL_apply)
open scoped Manifold ContDiff

noncomputable section

/-- Quaternionic conjugation in the spin representation, linear over the reals. -/
def spinConj : Spinor →L[ℝ] Spinor :=
  (-(Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))).prod
    (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))

theorem spinConj_apply (s : Spinor) : spinConj s = (-star s.2, star s.1) := rfl

theorem spinConj_sq (s : Spinor) : spinConj (spinConj s) = -s := by rcases s with ⟨z,w⟩; simp [spinConj_apply]

theorem spinConj_complex_smul (z : ℂ) (s : Spinor) : spinConj (z • s) = (star z) • spinConj s := by
  simp [spinConj_apply, smul_eq_mul]

theorem spinConj_cliff (j : Fin 3) (s : Spinor) : spinConj (cliff j s) = cliff j (spinConj s) := by
  fin_cases j <;> norm_num [cliff, spinConj_apply, mul_comm]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] (f : Frame I M)

/-- Charge conjugation reverses the real connection coefficient. -/
theorem dirac_spinConj (B : M → Fin 3 → ℝ) {s : M → Spinor}
    (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s) (x : M) :
    f.dirac (fun y j => -B y j) (fun y => spinConj (s y)) x = spinConj (f.dirac B s x) := by
  have hB (j : Fin 3) (v : Spinor) : spinConj ((Complex.I * (B x j : ℂ)) • v) =
      (Complex.I * ((-B x j : ℝ) : ℂ)) • spinConj v := by simp [spinConj_complex_smul, mul_comm]
  simp only [Frame.dirac, map_sum, map_add, spinConj_cliff, hB, map_smul,
    frame_deriv_linear f spinConj hs]

/-- A unitary phase with logarithmic derivative −iA changes a Dirac connection B into B+A. -/
theorem dirac_phase (A B : M → Fin 3 → ℝ) {q : M → ℂ} {s : M → Spinor}
    (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s)
    (hA : ∀ j x, f.deriv j q x = -(Complex.I * (A x j : ℂ)) * q x) (x : M) :
    f.dirac (fun y j => B y j + A y j) (fun y => q y • s y) x = q x • f.dirac B s x := by
  have hd (j : Fin 3) : f.deriv j (fun y => q y • s y) x = f.deriv j q x • s x + q x • f.deriv j s x :=
    frame_deriv_bilinear f (ContinuousLinearMap.lsmul ℝ ℂ (E := Spinor)) hq hs j x
  have hc (j : Fin 3) (z : ℂ) (v : Spinor) : cliff j (z • v) = z • cliff j v := by
    simpa only [cliffL_apply] using (cliffL j).map_smul z v
  have hspin (j : Fin 3) : q x • f.deriv j s x +
      (q x * (Complex.I * (B x j : ℂ))) • s x =
      f.deriv j q x • s x + q x • f.deriv j s x + (Complex.I * ((B x j + A x j : ℝ) : ℂ)) • (q x • s x) := by
    rw [hA, smul_smul, add_comm (_ • s x) (q x • f.deriv j s x), add_assoc, ← add_smul]
    congr 2
    push_cast
    ring
  unfold Frame.dirac
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hc, hd]
  congr 1
  simp only [smul_add, smul_smul, Finset.smul_sum, hc]
  congr 1
  · simpa only [smul_smul] using (hspin j).symm
  · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => smul_comm _ _ _

/-- Charge conjugation followed by a change of phase on the spinor component. -/
def gaugeReflection (q : ℂ) : Variation →L[ℝ] Variation :=
  let P := ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Spinor × ℝ)
  let Q := ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Spinor × ℝ)
  let S := (q • ContinuousLinearMap.id ℂ Spinor).restrictScalars ℝ
  P.prod ((S.comp (spinConj.comp ((ContinuousLinearMap.fst ℝ Spinor ℝ).comp Q))).prod
    ((ContinuousLinearMap.snd ℝ Spinor ℝ).comp Q))

theorem gaugeReflection_apply (q : ℂ) (v : Variation) :
    gaugeReflection q v = (v.1, q • spinConj v.2.1, v.2.2) := rfl

private theorem gaugeReflection_inverse (q : ℂ) (hq : q * star q = 1) (v : Variation) :
    gaugeReflection (-q) (gaugeReflection q v) = v := by
  simp only [gaugeReflection_apply, spinConj_complex_smul, spinConj_sq, smul_smul, neg_mul, hq,
    neg_smul, one_smul, neg_neg]

/-- Real-linear change of variables on all framed test fields, including for phases
that do not admit a real logarithm on the whole manifold. -/
def gaugeReflectionEquiv (q : M → ℂ) (hq : ∀ x, q x * star (q x) = 1) :
    (M → Variation) ≃ₗ[ℝ] (M → Variation) where
  toFun v x := gaugeReflection (q x) (v x)
  invFun v x := gaugeReflection (-q x) (v x)
  left_inv v := funext fun x => gaugeReflection_inverse (q x) (hq x) (v x)
  right_inv v := funext fun x => by
    simpa only [neg_neg] using gaugeReflection_inverse (-q x) (by simpa only [star_neg, neg_mul_neg] using hq x) (v x)
  map_add' v w := funext fun x => (gaugeReflection (q x)).map_add (v x) (w x)
  map_smul' z v := funext fun x => (gaugeReflection (q x)).map_smul z (v x)

omit [IsManifold I ∞ M] in
theorem gaugeReflection_smooth {q : M → ℂ} {v : M → Variation}
    (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (hv : ContMDiff I 𝓘(ℝ, Variation) ∞ v) :
    ContMDiff I 𝓘(ℝ, Variation) ∞ (fun y => gaugeReflection (q y) (v y)) := by
  let P := ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Spinor × ℝ)
  let Q := ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Spinor × ℝ)
  let S := spinConj.comp ((ContinuousLinearMap.fst ℝ Spinor ℝ).comp Q)
  have hs := S.contDiff.contMDiff.comp hv
  have hmul := (ContinuousLinearMap.lsmul ℝ ℂ (E := Spinor)).isBoundedBilinearMap.contDiff.contMDiff.comp
    (hq.prodMk_space hs)
  exact (P.contDiff.contMDiff.comp hv).prodMk_space (hmul.prodMk_space
    (((ContinuousLinearMap.snd ℝ Spinor ℝ).comp Q).contDiff.contMDiff.comp hv))

variable [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

private theorem hessian_zero_spinor (r t : ℝ) (u : Configuration I M) (hu : ∀ y, u.spinor y = 0)
    (v : M → Variation) (x : M) :
    hessian g r u t v x = (fun j => g.frame.curl (fun y => (v y).1) x j - g.frame.deriv j (fun y => (v y).2.2) x,
      g.frame.dirac (fun y j => t * g.frame.components u.potential y j) (fun y => (v y).2.1) x,
      g.frame.divergence (fun y => (v y).1) x) := by
  have hc (j : Fin 3) : cliff j 0 = 0 := by fin_cases j <;> simp [cliff]
  simp [hessian, hu, hc, realPair]

/-- The straight reference path to a pure gauge connection has symmetric spectra
at parameters t and 1−t. This identity acts on the differential operators themselves. -/
theorem hessian_gauge_reflection (r t : ℝ) {u : Configuration I M} (hu : ∀ x, u.spinor x = 0)
    {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)
    (hA : ∀ j x, g.frame.deriv j q x = -(Complex.I * (g.frame.components u.potential x j : ℂ)) * q x)
    {v : M → Variation} (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) (x : M) :
    hessian g r u (1-t) (fun y => gaugeReflection (q y) (v y)) x = gaugeReflection (q x) (hessian g r u t v x) := by
  let B := g.frame.components u.potential
  let s (y : M) := (v y).2.1
  have hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s :=
    ((ContinuousLinearMap.fst ℝ Spinor ℝ).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Spinor × ℝ))).contDiff.contMDiff.comp hv
  let v' (y : M) := spinConj (s y)
  have hv' : ContMDiff I 𝓘(ℝ,Spinor) ∞ v' := spinConj.contDiff.contMDiff.comp hs
  have hB : (fun y j => -(t * B y j) + B y j) = (fun y j => (1-t)*B y j) := by funext y j; ring
  rw [hessian_zero_spinor g r (1-t) u hu, hessian_zero_spinor g r t u hu, gaugeReflection_apply]
  congr 2
  change g.frame.dirac (fun y j => (1-t) * B y j) (fun y => q y • v' y) x = _
  rw [← hB, dirac_phase g.frame B (fun y j => -(t * B y j)) hq hv' hA x]
  rw [show g.frame.dirac (fun y j => -(t * B y j)) v' x = spinConj (g.frame.dirac (fun y j => t * B y j) s x) from
    dirac_spinConj g.frame (fun y j => t * B y j) hs x]

private theorem eigen_reflection_forward {r t ev : ℝ} {u : Configuration I M} (hu : ∀ x, u.spinor x = 0)
    {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)
    (hA : ∀ j x, g.frame.deriv j q x = -(Complex.I * (g.frame.components u.potential x j : ℂ)) * q x)
    {v : M → Variation} (hv : Eigen g r u t ev v) :
    Eigen g r u (1-t) ev (fun y => gaugeReflection (q y) (v y)) := by
  refine ⟨gaugeReflection_smooth hq hv.1, fun x => ?_⟩
  rw [hessian_gauge_reflection g r t hu hq hA hv.1, hv.2, map_smul]

/-- The real-linear gauge reflection is a bijection on smooth eigenspaces. -/
theorem eigen_gaugeReflection_iff (r t ev : ℝ) {u : Configuration I M} (hu : ∀ x, u.spinor x = 0)
    {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (h1 : ∀ x, q x * star (q x) = 1)
    (hA : ∀ j x, g.frame.deriv j q x = -(Complex.I * (g.frame.components u.potential x j : ℂ)) * q x)
    (v : M → Variation) : Eigen g r u t ev v ↔ Eigen g r u (1-t) ev ((gaugeReflectionEquiv q h1) v) := by
  refine ⟨eigen_reflection_forward g hu hq hA, fun h => ?_⟩
  have hA' (j : Fin 3) (x : M) : g.frame.deriv j (fun y => -q y) x =
      -(Complex.I * (g.frame.components u.potential x j : ℂ)) * (-q x) := by
    have hd : g.frame.deriv j (fun y => -q y) x = -g.frame.deriv j q x :=
      frame_deriv_linear g.frame (-ContinuousLinearMap.id ℝ ℂ) hq j x
    rw [hd, hA, mul_neg]
  have hh := eigen_reflection_forward g hu hq.neg hA' h
  change Eigen g r u (1-(1-t)) ev ((gaugeReflectionEquiv q h1).symm ((gaugeReflectionEquiv q h1) v)) at hh
  simpa only [sub_sub_cancel, LinearEquiv.symm_apply_apply] using hh

/-- Every spectral window, including ones with zero at an endpoint, has the same
rank at reflected parameters of a pure gauge path. -/
theorem gauge_reflection_spectrum (r t w : ℝ) {u : Configuration I M} (hu : ∀ x, u.spinor x = 0)
    {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (h1 : ∀ x, q x * star (q x) = 1)
    (hA : ∀ j x, g.frame.deriv j q x = -(Complex.I * (g.frame.components u.potential x j : ℂ)) * q x) :
    (inGap g r u t w ↔ inGap g r u (1-t) w) ∧ windowRank g r u t w = windowRank g r u (1-t) w := by
  let e := gaugeReflectionEquiv q h1
  have he (ev : ℝ) (v : M → Variation) : Eigen g r u t ev v ↔ Eigen g r u (1-t) ev (e v) :=
    eigen_gaugeReflection_iff g r t ev hu hq h1 hA v
  constructor
  · constructor
    · intro h v hv
      obtain ⟨z,rfl⟩ := e.surjective v
      rw [h z ((he w z).mpr hv), map_zero]
    · intro h v hv
      apply e.injective
      rw [h (e v) ((he w v).mp hv), map_zero]
  · let V (s : ℝ) : Set (M → Variation) := {v | ∃ ev ∈ Set.Ico 0 w, Eigen g r u s ev v}
    have hs : e.toLinearMap '' V t = V (1-t) := by
      ext v
      constructor
      · rintro ⟨z,⟨ev,hev,hz⟩,rfl⟩
        exact ⟨ev,hev,(he ev z).mp hz⟩
      · rintro ⟨ev,hev,hv⟩
        obtain ⟨z,rfl⟩ := e.surjective v
        exact ⟨z,⟨ev,hev,(he ev z).mpr hv⟩,rfl⟩
    change Module.finrank ℝ (Submodule.span ℝ (V t)) = Module.finrank ℝ (Submodule.span ℝ (V (1-t)))
    rw [← hs, ← Submodule.map_span]
    exact (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq

/-- Reversing a symmetric spectral path reverses its grading witness. -/
theorem hasGrading_neg_of_reflection {r : ℝ} {u : Configuration I M}
    (hsym : ∀ t w : ℝ, (inGap g r u t w ↔ inGap g r u (1-t) w) ∧
      windowRank g r u t w = windowRank g r u (1-t) w) {d : ℤ}
    (hd : HasGrading g r u d) : HasGrading g r u (-d) := by
  obtain ⟨N,s,w,h0,h1,hm,hgap,hval⟩ := hd
  refine ⟨N, fun j => 1-s j.rev, fun j => w j.rev, by simp [h1], by simp [h0],
    fun i j hij => sub_le_sub_left (hm (Fin.rev_le_rev.mpr hij)) 1, ?_, ?_⟩
  · intro j
    refine ⟨(hgap j.rev).1, fun t ht => ?_⟩
    have hleft := ht.1
    have hright := ht.2
    simp only [Fin.rev_succ, Fin.rev_castSucc] at hleft hright
    have hg := (hgap j.rev).2 (1-t) ⟨by linarith, by linarith⟩
    exact ⟨(hsym t _).1.mpr hg.1, (hsym t _).1.mpr hg.2⟩
  · let n (j : Fin N) : ℤ := (windowRank g r u (s j.succ) (w j) : ℤ) - windowRank g r u (s j.castSucc) (w j)
    calc
      -d = ∑ j, -(n j) := by rw [Finset.sum_neg_distrib, hval]
      _ = ∑ j : Fin N, -(n j.rev) := (Equiv.sum_comp (Fin.revPerm (n := N)) (fun j => -(n j))).symm
      _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [n, Fin.rev_succ, Fin.rev_castSucc, ← (hsym _ _).2, neg_sub]

/-- A pure gauge path from the zero reference has zero spectral flow as soon as
the window definition is independent of the partition and gaps. -/
theorem pure_gauge_grading_zero {r : ℝ} {u : Configuration I M} (hu : ∀ x, u.spinor x = 0)
    {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (h1 : ∀ x, q x * star (q x) = 1)
    (hA : ∀ j x, g.frame.deriv j q x = -(Complex.I * (g.frame.components u.potential x j : ℂ)) * q x)
    (hwindow : SpectralWindows.Compatible (SpectralWindows.hessianGap g r u) (fun t w => windowRank g r u t w))
    {d : ℤ} (hd : HasGrading g r u d) : d = 0 := by
  have hn := hasGrading_neg_of_reflection g (fun t w => gauge_reflection_spectrum g r t w hu hq h1 hA) hd
  have he := SpectralWindows.grading_unique g r u hwindow hd hn
  omega

end

end Submission.Obl.Weinstein__chargeBoundInFixedGrading
