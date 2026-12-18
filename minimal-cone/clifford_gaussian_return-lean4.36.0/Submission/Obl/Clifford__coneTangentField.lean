import Submission.Obl.Clifford__coneTangentField.Trace
import Submission.Obl.Clifford__areaFormulas.ConeJac
import Submission.Obl.Clifford__coneTangentInverse

/-! # A tangential vector field on a minimal cone

Use the orthogonal projection onto the five fixed coordinates for the linear
part. The zero curvature numerator gives the vanishing projected trace of
the derivative of the unnormalized gradient.
-/

open CliffordGaussianReturn
open Submission.Lib.CliffordProfile Submission.Lib.CliffordLift
open Submission.Obl.Clifford__areaFormulas
open scoped ContDiff RealInnerProductSpace

noncomputable section
namespace Submission.Obl.Clifford__coneTangentField

variable {k : ℕ} {B : W k → ℝ} {y : Target k}

theorem trace_diagonal {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    LinearMap.trace ℝ _ A.toLinearMap = ∑ i, (A (WithLp.toLp 2 (axis i))).ofLp i := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (PiLp.basisFun 2 ℝ ι)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, PiLp.basisFun_repr, PiLp.basisFun_apply]
  rfl

def projectX (k : ℕ) : Target k →L[ℝ] Target k :=
  let inc : X →L[ℝ] W k := ContinuousLinearMap.pi
    (Sum.elim (fun j => ContinuousLinearMap.proj j) (fun _ => 0))
  (forgetT k).symm.toContinuousLinearMap.comp
    (inc.comp ((px k).comp (forgetT k).toContinuousLinearMap))

theorem inner_projectX (v : Target k) :
    ⟪v, projectX k v⟫ = dot (partX v.ofLp) (partX v.ofLp) := by
  rw [inner_dot, dot_sum]
  change dot (partX v.ofLp) (partX v.ofLp) + dot (partZ v.ofLp) 0 = _
  simp [dot_def]

theorem trace_projectX (k : ℕ) :
    LinearMap.trace ℝ _ (projectX k).toLinearMap = 5 := by
  rw [trace_diagonal, Fintype.sum_sum_type]
  change (∑ i : Fin 5, (axis (.inl i) : W k) (.inl i)) + ∑ _ : Fin k, (0 : ℝ) = 5
  simp [axis]

/-- Euclidean realization of the coordinate gradient. -/
def normal (B : W k → ℝ) : Target k → Target k :=
  (forgetT k).symm ∘ grad B ∘ forgetT k

theorem normal_smooth (hd : ContDiffAt ℝ ∞ B y.ofLp) :
    ContDiffAt ℝ 1 (normal B) y := by
  have hg : ContDiffAt ℝ 1 (grad B) y.ofLp := contDiffAt_pi.mpr fun i =>
    ((deriv_smooth hd).of_le (by simp)).clm_apply (contDiffAt_const (c := axis i))
  exact (forgetT k).symm.contDiff.contDiffAt.comp y
    (hg.comp y (forgetT k).contDiff.contDiffAt)

theorem normal_orthogonal (hB : cone k B) (hd : ContDiffAt ℝ ∞ B y.ofLp)
    (hz : B y.ofLp = 0) : ⟪y,normal B y⟫ = 0 := by
  have h : DifferentiableAt ℝ B (forgetT k y) := hd.differentiableAt (by simp)
  have he := radial_deriv (h.comp y (forgetT k).differentiableAt) (fun t ht => by
    simp only [Function.comp_apply, map_smul]
    exact hB.2.1 _ t ht)
  rw [fderiv_comp _ h (forgetT k).differentiableAt, (forgetT k).fderiv] at he
  rw [real_inner_comm]
  exact (Submission.Obl.Clifford__coneTangentInverse.inner_grad B y.ofLp y).trans (he.trans hz)

/-- In the coordinate basis, the projected trace times the squared length
of the normal is exactly the curvature numerator. -/
theorem normal_trace (hd : ContDiffAt ℝ ∞ B y.ofLp)
    (hq : ⟪normal B y,normal B y⟫ ≠ 0) (hc : curvature B y.ofLp = 0)
    {P : Target k →L[ℝ] Target k}
    (hp : ∀ w, P w = w - (⟪normal B y,w⟫ / ⟪normal B y,normal B y⟫) • normal B y) :
    LinearMap.trace ℝ _ (P.comp (fderiv ℝ (normal B) y)).toLinearMap = 0 := by
  have hg : DifferentiableAt ℝ (grad B) (forgetT k y) := grad_diff hd
  have dn := ((forgetT k).symm.hasFDerivAt.comp y
    (hg.hasFDerivAt.comp y (forgetT k).hasFDerivAt)).fderiv
  rw [trace_project hp, trace_diagonal, sub_eq_zero, eq_div_iff hq, mul_comm]
  unfold normal
  rw [dn, inner_dot, inner_dot]
  exact sub_eq_zero.mp hc

end Submission.Obl.Clifford__coneTangentField

open Submission.Obl.Clifford__coneTangentField

theorem Submission.Clifford.coneTangentField : ∀ (k : ℕ) (B : CliffordGaussianReturn.W k → ℝ), CliffordGaussianReturn.cone k B → ∃ Y : EuclideanSpace ℝ (Fin 5 ⊕ Fin k) → EuclideanSpace ℝ (Fin 5 ⊕ Fin k), ∀ y : EuclideanSpace ℝ (Fin 5 ⊕ Fin k), y ≠ 0 → B y.ofLp = 0 → ContDiffAt ℝ 1 Y y ∧ inner ℝ y (Y y) = 0 ∧ (∀ n : EuclideanSpace ℝ (Fin 5 ⊕ Fin k), n = WithLp.toLp 2 (CliffordGaussianReturn.grad B y.ofLp) → ∀ P : EuclideanSpace ℝ (Fin 5 ⊕ Fin k) →L[ℝ] EuclideanSpace ℝ (Fin 5 ⊕ Fin k), (∀ w : EuclideanSpace ℝ (Fin 5 ⊕ Fin k), P w = w - (inner ℝ n w / inner ℝ n n) • n) → P (Y y) = Y y ∧ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 5 ⊕ Fin k)) (P.comp (fderiv ℝ Y y)).toLinearMap ≤ 5 - ((k : ℝ) + 4) * (CliffordGaussianReturn.dot (CliffordGaussianReturn.partX y.ofLp) (CliffordGaussianReturn.partX y.ofLp) / CliffordGaussianReturn.dot y.ofLp y.ofLp)) := by
  intro k B hB
  refine ⟨field (projectX k) (normal B), ?_⟩
  intro y hy hz
  have hy' : y.ofLp ≠ 0 := (map_ne_zero_iff (forgetT k) (forgetT k).injective).mpr hy
  have hd := away hB.1 hy'
  obtain ⟨hq, hc⟩ := hB.2.2.2.2.1 y.ofLp hy' hz
  have hq' : 0 < ⟪normal B y,normal B y⟫ := by
    rw [inner_dot]
    exact hq
  obtain ⟨hY, ho, hproj⟩ := field_spec (projectX k) hy (normal_smooth hd)
    hq'.ne' (normal_orthogonal hB hd hz)
  refine ⟨hY, ho, ?_⟩
  rintro n rfl P hp
  obtain ⟨hfix, htr⟩ := hproj P hp (normal_trace hd hq'.ne' hc hp)
  refine ⟨hfix, ?_⟩
  have hdim : (Module.finrank ℝ (Target k) : ℝ) - 1 = (k : ℝ) + 4 := by
    simp [Target]
    ring
  rw [htr, trace_projectX, hdim, inner_projectX, inner_projectX, inner_dot y y]
  exact sub_le_self _ (div_nonneg (dot_nonneg _) hq'.le)
