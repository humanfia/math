import Submission.Lib.CliffordWindowPath
import Submission.Obl.Clifford__triangleNegativePlane
import Submission.Obl.Clifford__triangleGaussianKernel.Slope
import Submission.Obl.Clifford__triangleGaussianKernel.Transfer

/-! # Injectivity from the two constrained observations

A negative plane maps isomorphically onto the observations. Adding a vector
from the plane to any null vector to cancel its observations gives nonpositive
energy. The constrained estimate forces the added vector to be zero and
forces the null vector to vanish on the strip.
-/

open scoped ContDiff
open Submission.Lib.CliffordAngular.Angular (Function2)
open Submission.Lib.CliffordTriangle.Triangle
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordWindowPath (Regular)
open Submission.Lib.CliffordSecant (Test Positive Negative)
open Submission.Lib.CliffordEnergy
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordSupport.Quadratic (scalar Triangle)
open Submission.Lib.CliffordStripModel.Scalar (iff_equation)

set_option autoImplicit false
namespace Submission.Obl.Clifford__triangleGaussianKernel

variable {A : Function2}

theorem regular_of_signs (ha : Data A) {n : ℕ}
    {trial : (Fin n → ℝ) →ₗ[ℝ] Function2} {obs : Function2 →ₗ[ℝ] (Fin n → ℝ)}
    (hn : Negative (energy A) trial) (hp : Positive (energy A) obs) : Regular A := by
  have hinj : Function.Injective (obs.comp trial) := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr fun e h => ?_
    by_contra hne
    have hneg := hn.2 e hne
    exact hneg.ne (hp (trial e) (hn.1 e) h hneg.le).1
  intro F hf hnull
  obtain ⟨e,he⟩ := LinearMap.injective_iff_surjective.mp hinj (-obs F)
  have ht := hn.1 e
  have hsum : Test (F + trial e) := ⟨hf.1.add ht.1,fun r z => by
    simp only [Pi.add_apply,hf.2,ht.2]⟩
  have hob : obs (F + trial e) = 0 := by rw [map_add,show obs (trial e) = _ from he,add_neg_cancel]
  have hval := hnull (trial e) ht
  by_cases hz : e = 0
  · rw [hz,map_zero,add_zero] at hob hval
    have hzero : energy A 0 = 0 := by simpa using energy_smul ha hf.1 0
    exact (hp F hf hob (hval.trans hzero).le).2
  · have hneg := hval.trans_lt (hn.2 e hz)
    exact (hneg.ne (hp _ hsum hob hneg.le).1).elim

theorem of_regular (ha : Data A) (he : Triangle 0 A) (hr : Regular A)
    (V : Function2) (hv : ContDiff ℝ ∞ V ∧ ∀ r q, V (r,-q) = V (r,q))
    (hk : ∀ p ∈ domain, deriv (fun s : ℝ => scalar 0 (A + s • V) p) 0 = 0) :
    ∀ p ∈ domain, V p = 0 := by
  have ht : Test (amp V) :=
    ⟨hv.1.comp (contDiff_fst.prodMk (contDiff_fst.mul contDiff_snd)),
      fun r z => by simp only [amp,mul_neg,hv.2]⟩
  exact transfer_zero hv.1.continuous
    (hr _ ht fun _ hy => null_energy ha he hv.1 hk hy.1)

/-- The hypothesis is precisely the statement of triangleConstrainedEnergy (o042). -/
theorem of_constrained
    (hc : ∀ A : Function2, Data A → Window A →
      ∃ obs : Function2 →ₗ[ℝ] (Fin 2 → ℝ), ∀ F : Function2, ContDiff ℝ ∞ F →
        (∀ r z : ℝ, F (r,-z) = F (r,z)) → obs F = 0 → energy A F ≤ 0 →
        energy A F = 0 ∧ ∀ x ∈ strip, F x = 0) :
    ∀ A : Function2, Data A → Triangle 0 A → Window A →
      ∀ V : Function2, (ContDiff ℝ ∞ V ∧ ∀ r q : ℝ, V (r,-q) = V (r,q)) →
      (∀ p ∈ domain, deriv (fun s : ℝ => scalar 0 (A + s • V) p) 0 = 0) →
      ∀ p ∈ domain, V p = 0 := by
  intro A ha he hw
  obtain ⟨trial,ht,hn⟩ := Submission.Clifford.triangleNegativePlane A ha
    ((iff_equation 0 ha.smooth).mp he) (negative_slope hw)
  obtain ⟨obs,hp⟩ := hc A ha hw
  apply of_regular ha he
  exact regular_of_signs (trial := trial) (obs := obs) ha ⟨ht,hn⟩ fun F hf => hp F hf.1 hf.2

end Submission.Obl.Clifford__triangleGaussianKernel
