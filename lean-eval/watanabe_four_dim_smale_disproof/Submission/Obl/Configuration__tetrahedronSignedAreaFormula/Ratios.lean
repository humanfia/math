import Mathlib

/-!
# Integrable Jacobians of bounded fractional coordinates

If each coordinate of a map between two Euclidean spaces is a ratio of
affine functions, its regular fibers consist of at most one point. Indeed,
the equations for any fixed value are affine equations, and the difference
of two solutions lies in the kernel of the differential. Hence on a patch
with bounded image its absolute Jacobian has finite integral.
-/

namespace Submission.Obl.Configuration__tetrahedronSignedAreaFormula

open Set MeasureTheory Filter
open scoped Topology ContDiff

noncomputable section

abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)

structure Fraction (n : ℕ) where
  num : Eucl n →L[ℝ] ℝ
  numConst : ℝ
  den : Eucl n →L[ℝ] ℝ
  denConst : ℝ

namespace Fraction

variable {n : ℕ}

def denominator (c : Fraction n) (x : Eucl n) := c.den x + c.denConst
def val (c : Fraction n) (x : Eucl n) := (c.num x + c.numConst) / c.denominator x

theorem smoothAt (c : Fraction n) {x : Eucl n} (h : c.denominator x ≠ 0) :
    ContDiffAt ℝ ∞ c.val x :=
  (c.num.contDiff.contDiffAt.add contDiffAt_const).div
    (c.den.contDiff.contDiffAt.add contDiffAt_const) h

/-- The difference of two points in one fiber annihilates the derivative. -/
theorem fderiv_sub_eq_zero (c : Fraction n) {x y : Eucl n} (hx : c.denominator x ≠ 0)
    (hy : c.denominator y ≠ 0) (he : c.val x = c.val y) :
    fderiv ℝ c.val x (y - x) = 0 := by
  have hN : HasFDerivAt (fun t ↦ c.num t + c.numConst) c.num x :=
    c.num.hasFDerivAt.add_const _
  have hD : HasFDerivAt c.denominator c.den x := c.den.hasFDerivAt.add_const _
  have hV := ((c.smoothAt hx).differentiableAt (by simp)).hasFDerivAt
  have heq : (fun t ↦ c.val t * c.denominator t) =ᶠ[𝓝 x] fun t ↦ c.num t + c.numConst := by
    filter_upwards [hD.continuousAt.eventually_ne hx] with t ht
    exact div_mul_cancel₀ _ ht
  have h := congrArg (fun L : Eucl n →L[ℝ] ℝ ↦ L (y - x))
    ((hV.mul hD).fderiv.symm.trans (heq.fderiv_eq.trans hN.fderiv))
  simp only [add_apply, smul_apply,
    smul_eq_mul, map_sub] at h
  have hxy : c.val x * c.denominator y = c.num y + c.numConst := by
    rw [he]; exact div_mul_cancel₀ _ hy
  have hxx : c.val x * c.denominator x = c.num x + c.numConst := div_mul_cancel₀ _ hx
  apply (mul_eq_zero.mp (show fderiv ℝ c.val x (y - x) * c.denominator x = 0 from ?_)).resolve_right hx
  dsimp only [denominator] at hxy hxx h ⊢
  rw [map_sub]
  linear_combination h + hxx - hxy

def tuple (c : Fin n → Fraction n) (x : Eucl n) : Eucl n :=
  WithLp.toLp 2 fun i ↦ (c i).val x

theorem smoothAt_tuple {c : Fin n → Fraction n} {x : Eucl n}
    (h : ∀ i, (c i).denominator x ≠ 0) : ContDiffAt ℝ ∞ (tuple c) x := by
  exact (PiLp.continuousLinearEquiv 2 ℝ _).symm.contDiff.contDiffAt.comp x
    (contDiffAt_pi.mpr fun i ↦ (c i).smoothAt (h i))

theorem tuple_injOn_regular {c : Fin n → Fraction n} {s : Set (Eucl n)}
    (hc : ∀ x ∈ s, ∀ i, (c i).denominator x ≠ 0) :
    InjOn (tuple c) (s ∩ {x | (fderiv ℝ (tuple c) x).det ≠ 0}) := by
  rintro x ⟨hx, hr⟩ y ⟨hy, _⟩ he
  have hker : (fderiv ℝ (tuple c) x).toLinearMap.ker = ⊥ := by
    by_contra hn
    exact hr (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn)
  apply Eq.symm
  apply sub_eq_zero.mp
  apply LinearMap.ker_eq_bot.mp hker
  rw [map_zero]
  apply PiLp.ext
  intro i
  let ev := EuclideanSpace.proj (𝕜 := ℝ) (i := i)
  have hd := (ev.hasFDerivAt.comp x ((smoothAt_tuple (hc x hx)).differentiableAt
    (by simp)).hasFDerivAt).fderiv
  have hdi : fderiv ℝ (c i).val x = ev.comp (fderiv ℝ (tuple c) x) := hd
  exact (congrArg (fun L : Eucl n →L[ℝ] ℝ ↦ L (y - x)) hdi.symm).trans
    ((c i).fderiv_sub_eq_zero (hc x hx i) (hc y hy i) (congrArg ev he))

theorem integrableOn_det_tuple {c : Fin n → Fraction n} {s : Set (Eucl n)}
    (hs : IsOpen s) (hc : ∀ x ∈ s, ∀ i, (c i).denominator x ≠ 0)
    {K : Set (Eucl n)} (hK : IsCompact K) (hmap : MapsTo (tuple c) s K) :
    IntegrableOn (fun x ↦ (fderiv ℝ (tuple c) x).det) s := by
  let J := fun x ↦ (fderiv ℝ (tuple c) x).det
  let t := s ∩ {x | J x ≠ 0}
  have hdiff : ContDiffOn ℝ 1 (tuple c) s :=
    fun x hx ↦ ((smoothAt_tuple (hc x hx)).of_le (by simp)).contDiffWithinAt
  have hJ : ContinuousOn J s := ContinuousLinearMap.continuous_det.comp_continuousOn
    (hdiff.continuousOn_fderiv_of_isOpen hs le_rfl)
  have ht : MeasurableSet t :=
    (hJ.isOpen_inter_preimage hs isOpen_ne).measurableSet
  have him : (tuple c) '' t ⊆ K := fun _ ⟨x,hx,he⟩ ↦ he ▸ hmap hx.1
  have h1 : IntegrableOn (fun _ : Eucl n ↦ (1 : ℝ)) ((tuple c) '' t) :=
    (integrableOn_const hK.measure_lt_top.ne).mono_set him
  have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume ht
    (fun x (hx : x ∈ t) ↦ ((smoothAt_tuple (hc x hx.1)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt)
    (tuple_injOn_regular hc) (fun _ ↦ (1 : ℝ))).mp h1
  have hint : IntegrableOn J t := (integrable_norm_iff
    ((hJ.mono (show t ⊆ s from inter_subset_left)).aestronglyMeasurable ht)).mp (by
      simpa [IntegrableOn, J, Real.norm_eq_abs] using h)
  change IntegrableOn J s
  exact (hint.integrable_indicator ht).integrableOn.congr_fun
    (fun x hx ↦ by by_cases h₀ : J x = 0 <;> simp [t, hx, h₀]) hs.measurableSet

end Fraction

end

end Submission.Obl.Configuration__tetrahedronSignedAreaFormula
