import Submission.Obl.Root.VectorWeakDerivative
import Submission.Obl.Root.GaussianWeakEnergyLaw

/-! Matrix Jacobian energy gives intrinsic weak derivatives and chain rules. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.WeakL2Derivative

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ

lemma operatorNorm_sq_le_frobSq (A : Mat) : ‖A‖^2 ≤ frobSq A := by
  calc
    _ = ‖A.conjTranspose*A‖ := by
      simpa only [pow_two,Matrix.star_eq_conjTranspose] using (CStarRing.norm_star_mul_self (x := A)).symm
    _ ≤ (A.conjTranspose*A).trace :=
      NormalizationBounds.norm_le_trace (Matrix.posSemidef_conjTranspose_mul_self A)
    _ = _ := by rw [Matrix.conjTranspose_eq_transpose_of_trivial,← frobSq_eq_trace]

variable {H ι : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] [Fintype ι]

/-- A linear image of a matrix field inherits directional quotient control
from the Frobenius finite-difference energy. -/
theorem linear_image_quotient_bounds (P : Mat →L[ℝ] H) {J : E → Mat}
    (hJ : AEStronglyMeasurable J volume) {M : ℝ} (hM : 0 ≤ M)
    (henergy : ∀ h : E, Integrable (fun x => frobSq (J (x+h)-J x)) γ ∧
      (∫ x, frobSq (J (x+h)-J x) ∂γ) ≤ M*‖h‖^2)
    (v : E) (t : ℝ) (ht : t ≠ 0) :
    MemLp (fun x => t⁻¹ • (P (J (x+t • v))-P (J x))) 2 γ ∧
      (∫ x, ‖t⁻¹ • (P (J (x+t • v))-P (J x))‖^2 ∂γ) ≤ ‖P‖^2*M*‖v‖^2 := by
  have hac : γ ≪ volume :=
    Submission.Obl.Entropy__continuous_jacobian_of_l2_limit.gaussian_absolutelyContinuous_volume
  let Q (x : E) : H := t⁻¹ • (P (J (x+t • v))-P (J x))
  have hQm : AEStronglyMeasurable Q γ :=
    ((P.continuous.comp_aestronglyMeasurable (hJ.comp_quasiMeasurePreserving
      (measurePreserving_add_right volume (t • v)).quasiMeasurePreserving)).sub
      (P.continuous.comp_aestronglyMeasurable hJ)).const_smul t⁻¹ |>.mono_ac hac
  let a : ℝ := (t^2)⁻¹*‖P‖^2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb (x : E) : ‖Q x‖^2 ≤ a*frobSq (J (x+t • v)-J x) := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) (P.le_opNorm (J (x+t • v)-J x)) 2
    rw [mul_pow] at hh
    have hh' := hh.trans (mul_le_mul_of_nonneg_left
      (operatorNorm_sq_le_frobSq (J (x+t • v)-J x)) (sq_nonneg ‖P‖))
    dsimp only [Q,a]
    rw [← map_sub,norm_smul,mul_pow,Real.norm_eq_abs,abs_inv,inv_pow,sq_abs]
    exact (mul_le_mul_of_nonneg_left hh' (inv_nonneg.mpr (sq_nonneg t))).trans_eq (by ring)
  have hi : Integrable (fun x => ‖Q x‖^2) γ :=
    ((henergy (t • v)).1.const_mul a).mono' (hQm.norm.pow 2) (Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs,abs_pow,abs_norm] using hb x)
  refine ⟨(memLp_two_iff_integrable_sq_norm hQm).mpr hi, ?_⟩
  calc
    _ ≤ ∫ x, a*frobSq (J (x+t • v)-J x) ∂γ :=
      integral_mono hi ((henergy (t • v)).1.const_mul a) hb
    _ = a*(∫ x, frobSq (J (x+t • v)-J x) ∂γ) := integral_const_mul _ _
    _ ≤ a*(M*‖t • v‖^2) := mul_le_mul_of_nonneg_left (henergy (t • v)).2 ha
    _ = _ := by
      dsimp only [a]
      rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
      field_simp

/-- Matrix energy constructs a derivative in any chosen finite-dimensional
linear image and proves all compact-range scalar chain rules simultaneously. -/
theorem exists_matrix_derivative_and_chain (P : Mat →L[ℝ] H)
    (b : Module.Basis ι ℝ H) {J : E → Mat} (hJ : AEStronglyMeasurable J volume)
    {S : Set H} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hJS : ∀ᵐ x ∂volume, P (J x) ∈ S) {M : ℝ} (hM : 0 ≤ M)
    (henergy : ∀ h : E, Integrable (fun x => frobSq (J (x+h)-J x)) γ ∧
      (∫ x, frobSq (J (x+h)-J x) ∂γ) ≤ M*‖h‖^2) (v : E) :
    ∃ G : E → H, MemLp G 2 γ ∧
      (∀ i, HasWeakDeriv (fun x => b.repr (P (J x)) i) (fun x => b.repr (G x) i) v) ∧
      ∀ Φ : H → ℝ, (∀ x ∈ S, ContDiffAt ℝ 2 Φ x) →
        MemLp (fun x => fderiv ℝ Φ (P (J x)) (G x)) 2 γ ∧
          HasWeakDeriv (fun x => Φ (P (J x))) (fun x => fderiv ℝ Φ (P (J x)) (G x)) v := by
  apply exists_vector_derivative_and_chain b v (P.continuous.comp_aestronglyMeasurable hJ)
    hS hSc hJS (M := ‖P‖^2*M*‖v‖^2) (by positivity)
  · exact fun t ht => (linear_image_quotient_bounds P hJ hM henergy v t ht).1
  · exact fun t ht => (linear_image_quotient_bounds P hJ hM henergy v t ht).2

end Submission.Obl.Root.WeakL2Derivative
