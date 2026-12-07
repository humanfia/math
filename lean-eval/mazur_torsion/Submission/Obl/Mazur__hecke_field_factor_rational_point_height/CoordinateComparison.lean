import Submission.Lib.ScalarPointDescent
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
namespace Submission.Obl.Mazur__hecke_field_factor_rational_point_height.CoordinateComparison
open MvPolynomial HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
variable {k K L ι τ : Type*} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
abbrev relations (w : ι → K) : HomogeneousIdeal (homogeneousSubmodule ι k) :=
  Ideal.homogeneousCore _ (RingHom.ker (aeval w (R := k)).toRingHom)
private abbrev chart (k : Type*) [Field k] {ι : Type*} (j : ι) :=
  Away (homogeneousSubmodule ι k) (X j)
private def chartEval (w : ι → K) (j : ι) (hj : w j ≠ 0) : chart k j →+* K :=
  (Localization.awayLift (aeval w (R := k)).toRingHom (X j)
    (by simpa using hj.isUnit)).comp (algebraMap _ _)
private def frac (j : ι) (n : ℕ) (p : MvPolynomial ι k) (hp : p.IsHomogeneous n) :
    chart k j :=
  Away.mk _ (isHomogeneous_X k j) n p (by simpa using hp)
private lemma chartEval_frac (w : ι → K) {j : ι} (hj : w j ≠ 0) {n : ℕ}
    (p : MvPolynomial ι k) (hp : p.IsHomogeneous n) :
    chartEval w j hj (frac j n p hp) = aeval w p * (w j)⁻¹ ^ n := by
  let f := (aeval w (R := k)).toRingHom
  change Localization.awayLift f (X j) (by simpa [f] using hj.isUnit) (Localization.mk p ⟨X j ^ n, n, rfl⟩) = _
  exact Localization.awayLift_mk f _ p _ (by simp [f, hj]) n
private lemma reduces {w : ι → K} {z : ι → L}
    (hz : z ∈ zeroLocus L (relations (k := k) w).toIdeal)
    {j : ι} (hw : w j ≠ 0) (hj : z j ≠ 0) :
    RingHom.ker (chartEval (k := k) w j hw) ≤ RingHom.ker (chartEval (k := k) z j hj) := by
  intro a ha
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective _ (isHomogeneous_X k j) a
  have hph : p.IsHomogeneous n := by simpa using hp
  change chartEval w j hw (frac j n p hph) = 0 at ha
  change chartEval z j hj (frac j n p hph) = 0
  rw [chartEval_frac] at ha ⊢
  have hrel : p ∈ (relations (k := k) w).toIdeal :=
    Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨_, hph⟩
      ((mul_eq_zero.mp ha).resolve_right (pow_ne_zero _ (inv_ne_zero hw)) : aeval w p = 0)
  rw [show aeval z p = 0 from hz p hrel, zero_mul]
/-- Every valuation trivial on the constants has a chart with a generator as pivot. -/
def Generates (w : ι → K) (f : τ → ι) : Prop :=
  ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) →
    ∃ t, w (f t) ≠ 0 ∧ ∀ j, w j / w (f t) ∈ V
theorem no_basepoint {w : ι → K} {f : τ → ι} (h : Generates (k := k) w f)
    {z : ι → L} (hz : z ∈ zeroLocus L (relations (k := k) w).toIdeal)
    (hzero : ∀ t, z (f t) = 0) : z = 0 := by
  by_contra hne
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := Function.ne_iff.mp hne
  have hw : w j ≠ 0 := by
    intro he
    have hrel : X j ∈ (relations (k := k) w).toIdeal :=
      Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨_, isHomogeneous_X k j⟩
        (show (aeval w (R := k)) (X j) = 0 by simpa using he)
    exact hj (by simpa using hz (X j) hrel)
  let b := chartEval (k := k) w j hw
  let c := chartEval (k := k) z j hj
  have hbc : RingHom.ker b.rangeRestrict ≤ RingHom.ker c := by
    intro x hx
    exact reduces hz hw hj (show b x = 0 from congrArg Subtype.val (RingHom.mem_ker.mp hx))
  let φ := b.rangeRestrict.liftOfSurjective b.rangeRestrict_surjective ⟨c, hbc⟩
  have hφ (x : chart k j) : φ (b.rangeRestrict x) = c x :=
    RingHom.liftOfSurjective_comp_apply ..
  obtain ⟨V, hV, hu⟩ := (RingHom.ker φ).image_subset_nonunits_valuationSubring (RingHom.ker_ne_top φ)
  have hconst (a : k) : algebraMap k K a ∈ V := by
    apply hV
    exact ⟨frac j 0 (C a) (isHomogeneous_C ι a), by simp [b, chartEval_frac]⟩
  obtain ⟨t, ht, hdiv⟩ := h V hconst
  let x := frac j 1 (X (f t)) (isHomogeneous_X k _)
  have hx : b x = w (f t) / w j := by simp [b, x, chartEval_frac, div_eq_mul_inv]
  have hx₀ : b.rangeRestrict x ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker, hφ]
    simp [c, x, chartEval_frac, hzero]
  have hh : b x ∈ V.nonunits := hu ⟨b.rangeRestrict x, hx₀, rfl⟩
  rw [hx, ValuationSubring.mem_nonunits_iff_or, inv_div] at hh
  exact hh.elim (div_ne_zero ht hw) (fun hn ↦ hn (hdiv j))
open Height Submission.Lib.ScalarPointDescent
/-- Projection onto any generating subsystem changes logarithmic height by a bounded amount. -/
theorem projection_bound [Fintype ι] [Fintype τ] [AdmissibleAbsValues k]
    {w : ι → K} {f : τ → ι} (h : Generates (k := k) w f) :
    ∃ B : ℝ, ∀ z ∈ zeroLocus k (relations (k := k) w).toIdeal,
      |logHeight (z ∘ f) - logHeight z| ≤ B := by
  obtain ⟨B, hB⟩ := ProjectiveHeight.bounded_height_difference (relations (k := k) w).toIdeal
    (relations w).isHomogeneous (fun t ↦ X (f t)) (fun t ↦ isHomogeneous_X k _)
    (fun v hv hv₀ ↦ no_basepoint h hv (by simpa using hv₀))
  exact ⟨B, fun z hz ↦ by simpa [Function.comp_def] using hB z hz⟩
end
end Submission.Obl.Mazur__hecke_field_factor_rational_point_height.CoordinateComparison
