import Mathlib

/-
Adapted from session x0099, root branch x0099, commit 4e24291,
Submission/Obl/Root/BoxFourier.lean (developed in this LOT tree), renamed into this obligation's
namespace.
-/

/-!
# Parseval's identity on a unit box

For functions on a half-open unit box `∏ (aᵢ, aᵢ + 1]` of `ℝᵈ`, the exponentials
`x ↦ exp (2πi n·x)`, `n ∈ ℤᵈ`, satisfy Parseval's identity for pairings:
`∑ₙ conj ĝ(n) f̂(n) = ∫_box conj g f`. This is transferred from Mathlib's Fourier basis of the
unit torus. It is the local Fourier expansion behind the finite packet decomposition
(Lemma 9.3 of the supplied paper).
-/

open MeasureTheory Set UnitAddTorus
open scoped ComplexConjugate Real

namespace Submission.Obl.br3_reference_phase_root_fourier_frame.BoxFourier

/- Mathlib's multivariate Fourier series use the probability Haar measure on `ℝ / ℤ`, given there
by a file-local instance; we use the same measure. -/
attribute [local instance high] instMeasureSpaceUnitAddCircle

variable {d : Type*} [Fintype d]

/-- The half-open unit box with corner `a`. -/
def box (a : d → ℝ) : Set (d → ℝ) := {x | ∀ i, x i ∈ Ioc (a i) (a i + 1)}

omit [Fintype d] in
theorem box_eq_pi (a : d → ℝ) : box a = Set.pi univ (fun i => Ioc (a i) (a i + 1)) := by
  ext x; simp [box]

theorem measurableSet_box (a : d → ℝ) : MeasurableSet (box a) := by
  rw [box_eq_pi]; exact MeasurableSet.univ_pi fun i => measurableSet_Ioc

/-- The representative in the box of a point of the torus. -/
noncomputable def boxRep (a : d → ℝ) (t : UnitAddTorus d) : d → ℝ :=
  fun i => ((AddCircle.equivIoc 1 (a i) (t i) : Ioc (a i) (a i + 1)) : ℝ)

omit [Fintype d] in
theorem boxRep_mem (a : d → ℝ) (t : UnitAddTorus d) : boxRep a t ∈ box a := fun i =>
  (AddCircle.equivIoc 1 (a i) (t i)).2

omit [Fintype d] in
theorem boxRep_coe {a : d → ℝ} {x : d → ℝ} (hx : x ∈ box a) :
    boxRep a (fun i => (x i : UnitAddCircle)) = x := by
  funext i
  exact AddCircle.equivIoc_coe_of_mem (hx i)

omit [Fintype d] in
theorem boxRep_eq (a : d → ℝ) :
    boxRep a = Subtype.val ∘ (measurableEquivPiIoc a) := by
  funext t; rfl

theorem measurePreserving_boxRep (a : d → ℝ) :
    MeasurePreserving (boxRep a) volume (volume.restrict (box a)) := by
  rw [boxRep_eq]
  have h1 := measurePreserving_equivPiIoc (d := d) a
  have h2 : MeasurePreserving (Subtype.val : {x : d → ℝ // ∀ i, x i ∈ Ioc (a i) (a i + 1)} → _)
      (Measure.comap Subtype.val volume) (volume.restrict (box a)) := by
    refine ⟨measurable_subtype_coe, ?_⟩
    exact map_comap_subtype_coe (measurableSet_box a) (volume : Measure (d → ℝ))
  exact h2.comp h1

/-- The exponential monomial on `ℝᵈ`. -/
noncomputable def boxExp (n : d → ℤ) (x : d → ℝ) : ℂ :=
  Complex.exp (2 * π * Complex.I * ∑ i, (n i : ℂ) * (x i : ℂ))

theorem norm_boxExp (n : d → ℤ) (x : d → ℝ) : ‖boxExp n x‖ = 1 := by
  unfold boxExp
  rw [Complex.norm_exp]
  have : (2 * π * Complex.I * ∑ i, (n i : ℂ) * (x i : ℂ)).re = 0 := by
    have h : ∑ i, (n i : ℂ) * (x i : ℂ) = ((∑ i, (n i : ℝ) * x i : ℝ) : ℂ) := by push_cast; rfl
    rw [h]; simp
  rw [this, Real.exp_zero]

theorem mFourier_coe (n : d → ℤ) (x : d → ℝ) :
    mFourier n (fun i => (x i : UnitAddCircle)) = boxExp n x := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_coe_apply, boxExp]
  rw [← Complex.exp_sum]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

theorem boxExp_neg (n : d → ℤ) (x : d → ℝ) : boxExp (-n) x = conj (boxExp n x) := by
  rw [← mFourier_coe, ← mFourier_coe, mFourier_neg]

/-- Lift of a function on the box to the torus. -/
noncomputable def lift {E : Type*} (a : d → ℝ) (f : (d → ℝ) → E) (t : UnitAddTorus d) : E :=
  f (boxRep a t)

theorem integral_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : d → ℝ)
    (f : (d → ℝ) → E) :
    ∫ t, lift a f t = ∫ x in box a, f x := by
  rw [integral_preimage _ a]
  apply setIntegral_congr_fun (measurableSet_box a)
  intro x hx
  simp only [lift, boxRep_coe hx]

/-- The Fourier coefficients of the lift are the box integrals against the exponentials. -/
theorem mFourierCoeff_lift (a : d → ℝ) (f : (d → ℝ) → ℂ) (n : d → ℤ) :
    mFourierCoeff (lift a f) n = ∫ x in box a, conj (boxExp n x) * f x := by
  rw [mFourierCoeff_eq_integral _ n a]
  apply setIntegral_congr_fun (measurableSet_box a)
  intro x hx
  simp only [lift, boxRep_coe hx, smul_eq_mul, mFourier_coe, boxExp_neg]

theorem memLp_lift {a : d → ℝ} {f : (d → ℝ) → ℂ} (hf : MemLp f 2 (volume.restrict (box a))) :
    MemLp (lift a f) 2 volume :=
  hf.comp_measurePreserving (measurePreserving_boxRep a)

/-- **Parseval's identity for pairings on a unit box.** -/
theorem hasSum_box_parseval (a : d → ℝ) {f g : (d → ℝ) → ℂ}
    (hf : MemLp f 2 (volume.restrict (box a))) (hg : MemLp g 2 (volume.restrict (box a))) :
    HasSum (fun n : d → ℤ => conj (∫ x in box a, conj (boxExp n x) * g x) *
        ∫ x in box a, conj (boxExp n x) * f x)
      (∫ x in box a, conj (g x) * f x) := by
  have hF := memLp_lift hf
  have hG := memLp_lift hg
  have h := hasSum_prod_mFourierCoeff (hG.toLp _) (hF.toLp _)
  have hcF : ∀ n, mFourierCoeff (hF.toLp _) n = mFourierCoeff (lift a f) n := fun n =>
    integral_congr_ae (by filter_upwards [hF.coeFn_toLp] with t ht; rw [ht])
  have hcG : ∀ n, mFourierCoeff (hG.toLp _) n = mFourierCoeff (lift a g) n := fun n =>
    integral_congr_ae (by filter_upwards [hG.coeFn_toLp] with t ht; rw [ht])
  have hint : ∫ t, conj ((hG.toLp _ : Lp ℂ 2 volume) t) * (hF.toLp _ : Lp ℂ 2 volume) t =
      ∫ t, lift a (fun x => conj (g x) * f x) t :=
    integral_congr_ae (by
      filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with t h1 h2
      rw [h1, h2]; rfl)
  simp only [hcF, hcG, mFourierCoeff_lift] at h
  rw [hint, integral_lift] at h
  exact h

/-- **Parseval's identity for norms on a unit box.** -/
theorem hasSum_box_parseval_sq (a : d → ℝ) {f : (d → ℝ) → ℂ}
    (hf : MemLp f 2 (volume.restrict (box a))) :
    HasSum (fun n : d → ℤ => ‖∫ x in box a, conj (boxExp n x) * f x‖ ^ 2)
      (∫ x in box a, ‖f x‖ ^ 2) := by
  have hF := memLp_lift hf
  have h := hasSum_sq_mFourierCoeff (hF.toLp _)
  have hcF : ∀ n, mFourierCoeff (hF.toLp _) n = mFourierCoeff (lift a f) n := fun n =>
    integral_congr_ae (by filter_upwards [hF.coeFn_toLp] with t ht; rw [ht])
  have hae : (fun t => ‖(hF.toLp _ : Lp ℂ 2 volume) t‖ ^ 2) =ᵐ[volume]
      fun t => lift a (fun x => ‖f x‖ ^ 2) t := by
    filter_upwards [hF.coeFn_toLp] with t h1
    simp only [h1]; rfl
  have hint : ∫ t, ‖(hF.toLp _ : Lp ℂ 2 volume) t‖ ^ 2 = ∫ t, lift a (fun x => ‖f x‖ ^ 2) t :=
    integral_congr_ae hae
  simp only [hcF, mFourierCoeff_lift] at h
  rw [hint, integral_lift] at h
  exact h

end Submission.Obl.br3_reference_phase_root_fourier_frame.BoxFourier
