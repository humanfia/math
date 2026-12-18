import Submission.Obl.Clifford__collarJetBounds.Collar.Barrier
import Submission.Lib.CliffordCollarForm
import Submission.Lib.CliffordMax.Contact
import Submission.Lib.CliffordElliptic.Bernstein
import Mathlib.Analysis.Matrix.Order

/-! # A positive semidefinite second derivative test on the closed half-space -/

open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordSamples Filter Set
open scoped Topology ContDiff

set_option autoImplicit false
noncomputable section
open Submission.Lib.CliffordCollarForm
namespace Submission.Obl.Clifford__collarJetBounds.CollarMax
open Submission.Lib
open Submission.Obl.Clifford__collarJetBounds.Collar
variable {V F G : Profile} {p : Point} {n : ℕ} {A : Form} {b : ℝ}


theorem tangent_test (hf : ContDiffAt ℝ ∞ F p) (hp : p ∈ half)
    (hm : IsLocalMaxOn F half p) (v : Point) (hv : p.2 = 0 → v.2 = 0) :
    CliffordElliptic.dd F p v v ≤ 0 := by
  rcases (show 0 ≤ p.2 from hp).eq_or_lt with hs|hs
  · have h₀ : CliffordMax.future 0 p = p := by
      refine Prod.ext rfl ?_
      change 0 + p.2^2 = p.2
      rw [← hs]; norm_num
    have h₁ : Tendsto (CliffordMax.future 0) (𝓝 p) (𝓝[half] p) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨by simpa only [h₀] using (CliffordMax.future_smooth 0).continuous.tendsto p,
        Eventually.of_forall (fun q => show 0 ≤ 0 + q.2 ^ 2 by positivity)⟩
    have h₂ : IsLocalMax (F ∘ CliffordMax.future 0) p := by
      change ∀ᶠ y in 𝓝 p, F (CliffordMax.future 0 y) ≤ F (CliffordMax.future 0 p)
      rw [h₀]
      exact h₁.eventually (show ∀ᶠ y in 𝓝[half] p, F y ≤ F p from hm)
    have hf' : ContDiffAt ℝ ∞ F (CliffordMax.future 0 p) := by rwa [h₀]
    have h₃ := CliffordMax.space2_future hf' v.1
    have hd := hf'.comp p (CliffordMax.future_smooth 0).contDiffAt
    rw [dir_dir hd,dir_dir hf',h₀,show (v.1,(0:ℝ)) = v by rw [← hv hs.symm]] at h₃
    exact h₃ ▸ CliffordElliptic.max_dd hd h₂ v
  · have hi : half ∈ 𝓝 p :=
      (continuousAt_snd.eventually (lt_mem_nhds hs)).mono fun _ h => le_of_lt h
    exact CliffordElliptic.max_dd hf (hm.isLocalMax hi) v

def row (B : Form) (k : I) : Point := ∑ i, B k i • basis i

theorem row_snd (B : Form) (k : I) : (row B k).2 = B k none := by
  rw [row,Prod.snd_sum,Fintype.sum_option]
  change B k none * 1 + (∑ i : Idx, B k (some i) * 0) = _
  simp

open scoped MatrixOrder in
theorem factor (ha : A.PosSemidef) :
    ∃ B : Form, ∀ i j, A i j = ∑ k, B k i * B k j := by
  obtain ⟨B,hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  refine ⟨B,fun i j => ?_⟩
  rw [hb, Matrix.star_eq_conjTranspose, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,star_trivial]

theorem row_tangent {B : Form} (he : ∀ i j, A i j = ∑ k, B k i * B k j)
    (h : A none none = 0) (k : I) : (row B k).2 = 0 := by
  rw [row_snd]
  rw [he, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)] at h
  exact mul_self_eq_zero.mp (h k (Finset.mem_univ k))

theorem sum_hess (B : Form) (L : Point →L[ℝ] Point →L[ℝ] ℝ) :
    (∑ i, ∑ j, (∑ k, B k i * B k j) * L (basis i) (basis j)) =
      ∑ k, L (row B k) (row B k) := by
  simp only [row, map_sum, map_smul, sum_apply,
    smul_apply, smul_eq_mul,Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

theorem op_max (hf : ContDiffAt ℝ ∞ F p) (hp : p ∈ half)
    (hm : IsLocalMaxOn F half p) (ha : A.PosSemidef)
    (hz : p.2 = 0 → ∀ i, A none i = 0) (hb : 0 ≤ b) : op A b F p ≤ 0 := by
  have htime : ds F p ≤ 0 := by
    apply hm.hasFDerivWithinAt_nonpos (hf.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
    apply mem_posTangentConeAt_of_frequently_mem
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 ≤ p.2 + t * 1
    rw [mul_one]; exact add_nonneg hp (le_of_lt ht)
  obtain ⟨B,hB⟩ := factor ha
  delta op
  apply add_nonpos _ (mul_nonpos_of_nonneg_of_nonpos hb htime)
  simp only [dir_dir hf,hB]
  rw [sum_hess]
  exact Finset.sum_nonpos fun k _ => tangent_test hf hp hm _ fun h =>
    row_tangent hB (hz h none) k

end Submission.Obl.Clifford__collarJetBounds.CollarMax
