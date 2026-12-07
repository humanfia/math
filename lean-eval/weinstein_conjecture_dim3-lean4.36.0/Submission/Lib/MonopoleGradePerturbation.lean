import Submission.Lib.MonopoleActionArcs

/-! # Stability of the certified degree under relatively bounded perturbations -/

noncomputable section

namespace Submission.Lib.MonopoleGradePerturbation

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.MonopoleActionArcs
open Submission.Lib.FramedWeitzenbock Submission.Lib.SpinorFrame
open Set Filter
open scoped Topology Manifold ContDiff

private def interpolate {V : Type*} [AddCommGroup V] [Module ℝ V] (t : ℝ) (u w : V) : V :=
  u + t • (w-u)

private theorem map_interpolate {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (F : V →ₗ[ℝ] W) (t : ℝ) (u w : V) : F (interpolate t u w) = interpolate t (F u) (F w) := by
  simp only [interpolate, map_add, map_smul, map_sub]

private theorem interpolate_add {V : Type*} [AddCommGroup V] [Module ℝ V] (t : ℝ) (a b c d : V) :
    interpolate t (a+b) (c+d) = interpolate t a c + interpolate t b d := by
  simp only [interpolate, sub_eq_add_neg, neg_add, smul_add, smul_neg]
  abel

private theorem interpolate_const {V : Type*} [AddCommGroup V] [Module ℝ V] (t : ℝ) (a : V) :
    interpolate t a a = a := by simp [interpolate]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- Affine interpolation of two smooth configurations at fixed coupling. -/
def line (t : ℝ) (u w : Configuration I M) : Configuration I M :=
  ⟨interpolate t u.potential w.potential, interpolate t u.curvature w.curvature,
   interpolate t u.spinor w.spinor⟩

private theorem interpolate_zero {V : Type*} [AddCommGroup V] [Module ℝ V] (a b : V) :
    interpolate 0 a b = a := by simp [interpolate]

private theorem line_zero (u w : Configuration I M) : line 0 u w = u := by
  simp only [line, interpolate_zero]

private theorem line_one (u w : Configuration I M) : line 1 u w = w := by
  simp [line, interpolate]

private theorem dirac_line (f : Frame I M) (t : ℝ) (u w : Configuration I M) (s : M → Spinor) (x : M) :
    f.dirac (f.components (line t u w).potential) s x =
      interpolate t (f.dirac (f.components u.potential) s x) (f.dirac (f.components w.potential) s x) := by
  let a := f.components u.potential
  let b := f.components w.potential
  let v := f.components (line t u w).potential
  have hv := dirac_potential_sub f v a s x
  have hw := dirac_potential_sub f b a s x
  change f.dirac v s x = f.dirac a s x + t • (f.dirac b s x - f.dirac a s x)
  rw [← sub_eq_iff_eq_add', hv, hw, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : v x j - a x j = t * (b x j - a x j) := by
    change a x j + t * (b x j - a x j) - a x j = _
    ring
  rw [he, Complex.ofReal_mul, ← smul_assoc, Complex.real_smul]
  ring_nf

variable [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

private theorem hessian_line (r t : ℝ) (u w : Configuration I M) (v : M → Variation) (x : M) :
    hessian g r (line t u w) 1 v x = interpolate t (hessian g r u 1 v x) (hessian g r w 1 v x) := by
  let φ (U : Configuration I M) := Real.sqrt (2*r) • U.spinor x
  let μ (j : Fin 3) := ((Complex.I • cliffL j).restrictScalars ℝ).toLinearMap
  let P := (spinPair.flip (v x).2.1).toLinearMap
  let J := ((Complex.I • ContinuousLinearMap.id ℂ Spinor).restrictScalars ℝ).toLinearMap
  let G := (((Complex.I * ((v x).2.2 : ℂ)) • ContinuousLinearMap.id ℂ Spinor).restrictScalars ℝ).toLinearMap
  let L : Spinor →ₗ[ℝ] Spinor := (∑ j, (v x).1 j • μ j) + G
  have hφ : φ (line t u w) = interpolate t (φ u) (φ w) :=
    map_interpolate (Real.sqrt (2*r) • LinearMap.id (R := ℝ) (M := Spinor)) t _ _
  have hμ (j : Fin 3) (z : Spinor) : μ j z = Complex.I • cliff j z := by
    change Complex.I • cliffL j z = _
    rw [cliffL_apply]
  have hP (s : Spinor) : realPair s (v x).2.1 = P s := (spinPair_value ..).symm
  have hG (s : Spinor) : G s = (Complex.I * ((v x).2.2 : ℂ)) • s := rfl
  have hsum (s : Spinor) :
      (∑ j, (v x).1 j • (Complex.I • cliff j s)) + (Complex.I * ((v x).2.2 : ℂ)) • s = L s := by
    simp only [L, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, hμ, hG]
  let D (U : Configuration I M) := g.frame.dirac (g.frame.components U.potential) (fun y => (v y).2.1) x
  let K := g.frame.curl (fun y => (v y).1) x
  let Z (j : Fin 3) := g.frame.deriv j (fun y => (v y).2.2) x
  let d := g.frame.divergence (fun y => (v y).1) x
  have hdir : D (line t u w) = interpolate t (D u) (D w) := dirac_line g.frame t u w _ x
  simp only [hessian, one_mul]
  apply Prod.ext
  · funext j
    change K j + realPair (Complex.I • cliff j (φ (line t u w))) (v x).2.1 - Z j =
      interpolate t (K j + realPair (Complex.I • cliff j (φ u)) (v x).2.1 - Z j)
        (K j + realPair (Complex.I • cliff j (φ w)) (v x).2.1 - Z j)
    simp only [hP, ← hμ, sub_eq_add_neg, interpolate_add, interpolate_const, hφ, map_interpolate]
  · apply Prod.ext
    · change D (line t u w) + (∑ j, (v x).1 j • (Complex.I • cliff j (φ (line t u w)))) +
          (Complex.I * ((v x).2.2 : ℂ)) • φ (line t u w) =
        interpolate t (D u + (∑ j, (v x).1 j • (Complex.I • cliff j (φ u))) + (Complex.I * ((v x).2.2 : ℂ)) • φ u)
          (D w + (∑ j, (v x).1 j • (Complex.I • cliff j (φ w))) + (Complex.I * ((v x).2.2 : ℂ)) • φ w)
      simp only [add_assoc, hsum, hdir, hφ, map_interpolate, interpolate_add]
    · change d + realPair (J (φ (line t u w))) (v x).2.1 =
        interpolate t (d + realPair (J (φ u)) (v x).2.1) (d + realPair (J (φ w)) (v x).2.1)
      simp only [hP, hφ, map_interpolate, interpolate_add, interpolate_const]

section Operators

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem trivial_eigen_of_relative {t e η : ℝ} (ht : t ∈ Icc 0 1)
    (hη : 0 < η) (he : e ∈ Icc 0 (η/4)) {v a b : X}
    (h₀ : η * ‖v‖ ≤ ‖a‖) (h₁ : ‖b-a‖ ≤ ‖a‖/2)
    (h : a + t • (b-a) = e • v) : v = 0 := by
  have ident : a = e • v - t • (b-a) := by rw [← h]; abel
  have hnorm := norm_sub_le (e • v) (t • (b-a))
  rw [← ident, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg he.1, abs_of_nonneg ht.1] at hnorm
  have hv := mul_le_mul_of_nonneg_right he.2 (norm_nonneg v)
  have hb := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (b-a))
  by_contra hn
  nlinarith only [hnorm, hv, hb, h₀, h₁, mul_pos hη (norm_pos_iff.mpr hn)]

/-- Two endpoints have the same certified degree if the change in the physical
Hessian is at most half the unperturbed operator on its smooth domain, and the
unperturbed operator has a positive lower bound. The normed domain may be incomplete. -/
theorem grading_iff_of_relative_bound (hwindows : SpectralWindows g)
    {r : ℝ} {u w : Configuration I M}
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor)
    (field : X →ₗ[ℝ] (M → Variation)) (hinj : Function.Injective field)
    (hsurj : ∀ v : M → Variation, ContMDiff I 𝓘(ℝ,Variation) ∞ v → ∃ x, field x = v)
    (A B : X →ₗ[ℝ] X) (hA : ∀ v p, field (A v) p = hessian g r u 1 (field v) p)
    (hB : ∀ v p, field (B v) p = hessian g r w 1 (field v) p)
    {η : ℝ} (hη : 0 < η) (hlow : ∀ v, η * ‖v‖ ≤ ‖A v‖)
    (hbound : ∀ v, ‖B v-A v‖ ≤ ‖A v‖/2) :
    ∀ d, HasGrading g r u d ↔ HasGrading g r w d := by
  let k (t : ℝ) := max 0 (min 1 t)
  let c (t : ℝ) := line (k t) u w
  have hk : Continuous k := continuous_const.max (continuous_const.min continuous_id)
  have hkI (t : ℝ) : k t ∈ Icc 0 1 := ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩
  have hsm (t : ℝ) : ContMDiff I 𝓘(ℝ,Spinor) ∞ (c t).spinor :=
    hu.add (((k t) • ContinuousLinearMap.id ℝ Spinor).contDiff.contMDiff.comp (hw.sub hu))
  have hpot (P : OneForm I (M := M)) : Continuous (g.frame.components P) :=
    continuous_pi fun j => (Submission.Lib.ReebFlow.contMDiff_oneForm_apply P (g.frame.vec j)).continuous
  have hpot' : Continuous (fun z : ℝ × M => g.frame.components (c z.1).potential z.2) :=
    ((hpot u.potential).comp continuous_snd).add ((hk.comp continuous_fst).smul
      (((hpot w.potential).sub (hpot u.potential)).comp continuous_snd))
  have hspin : Continuous (fun z : ℝ × M => (c z.1).spinor z.2) :=
    (hu.continuous.comp continuous_snd).add ((hk.comp continuous_fst).smul
      ((hw.continuous.sub hu.continuous).comp continuous_snd))
  have hgap (t e : ℝ) (ht : e ∈ Icc 0 (η/4)) : inGap g r (c t) 1 e := by
    intro v hv
    obtain ⟨x, rfl⟩ := hsurj v hv.1
    have he : A x + k t • (B x-A x) = e • x := by
      apply hinj
      ext1 p
      simp only [map_add, map_smul, map_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, hA, hB]
      exact (hessian_line g r (k t) u w (field x) p).symm.trans (hv.2 p)
    rw [trivial_eigen_of_relative (hkI t) hη ht (hlow x) (hbound x) he, map_zero]
  let P (s t : ℝ) := ∀ j : ℤ, HasGrading g r (c s) j ↔ HasGrading g r (c t) j
  have hnear (s : ℝ) : ∀ᶠ t in 𝓝 s, P s t ∧ P t s := by
    obtain ⟨d, hd⟩ := locally_constant_grading g hwindows (r := r) (y := s) c hsm hpot' hspin
      ⟨η/4, by positivity, .of_forall hgap⟩
    filter_upwards [hd] with t ht
    exact ⟨fun j => (hd.self_of_nhds j).trans (ht j).symm, fun j => (ht j).trans (hd.self_of_nhds j).symm⟩
  have h := PreconnectedSpace.induction₂' P hnear ⟨fun _ _ _ h₁ h₂ j => (h₁ j).trans (h₂ j)⟩ 0 1
  simpa only [P, c, k, min_eq_right zero_le_one, max_self, min_self, max_eq_right zero_le_one,
    line_zero, line_one] using h

/-- Relative bounds on the two endpoint operators suffice even for distinct
positive couplings. Normalization of the spinor leaves the whole grading path fixed. -/
theorem grading_iff_of_relative_bound_coupling (hwindows : SpectralWindows g)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {u w : Configuration I M}
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor)
    (field : X →ₗ[ℝ] (M → Variation)) (hinj : Function.Injective field)
    (hsurj : ∀ v : M → Variation, ContMDiff I 𝓘(ℝ,Variation) ∞ v → ∃ x, field x = v)
    (A B : X →ₗ[ℝ] X) (hA : ∀ v p, field (A v) p = hessian g r u 1 (field v) p)
    (hB : ∀ v p, field (B v) p = hessian g s w 1 (field v) p)
    {η : ℝ} (hη : 0 < η) (hlow : ∀ v, η * ‖v‖ ≤ ‖A v‖)
    (hbound : ∀ v, ‖B v-A v‖ ≤ ‖A v‖/2) :
    ∀ d, HasGrading g r u d ↔ HasGrading g s w d := by
  have hw' : ContMDiff I 𝓘(ℝ,Spinor) ∞ (rescale s r w).spinor :=
    ((Real.sqrt s / Real.sqrt r) • ContinuousLinearMap.id ℝ Spinor).contDiff.contMDiff.comp hw
  have hb' v p : field (B v) p = hessian g r (rescale s r w) 1 (field v) p := by
    rw [hessian_rescale g hs hr, hB]
  intro d
  exact (grading_iff_of_relative_bound g hwindows hu hw' field hinj hsurj A B hA hb' hη hlow hbound d).trans
    (hasGrading_rescale g hs hr w d)

/-- The certified degree is constant on a ball in the operator norm from the graph
domain of the central Hessian to its physical normed space. -/
theorem grading_stable_in_graph_norm (hwindows : SpectralWindows g) {r : ℝ} (hr : 0 < r)
    {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)
    (field : X →ₗ[ℝ] (M → Variation)) (hinj : Function.Injective field)
    (hsurj : ∀ v : M → Variation, ContMDiff I 𝓘(ℝ,Variation) ∞ v → ∃ x, field x = v)
    (A : X →ₗ[ℝ] X) (hA : ∀ v p, field (A v) p = hessian g r u 1 (field v) p)
    {η : ℝ} (hη : 0 < η) (hlow : ∀ v, η * ‖v‖ ≤ ‖A v‖) :
    ∃ δ > 0, ∀ (s : ℝ) (w : Configuration I M), 0 < s →
      ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor → ∀ B : X →ₗ[ℝ] X,
      (∀ v p, field (B v) p = hessian g s w 1 (field v) p) →
      (∀ v, ‖B v-A v‖ ≤ δ * (‖v‖ + ‖A v‖)) →
      ∀ d, HasGrading g r u d ↔ HasGrading g s w d := by
  refine ⟨η / (2*(η+1)), by positivity, ?_⟩
  intro s w hs hw B hB hd
  apply grading_iff_of_relative_bound_coupling g hwindows hr hs hu hw field hinj hsurj A B hA hB hη hlow
  intro v
  apply (hd v).trans
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith only [hlow v]

end Operators

end Submission.Lib.MonopoleGradePerturbation
