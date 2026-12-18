import Submission.Obl.Clifford__triangleScaleInterpolation.Taylor
import Submission.Lib.CliffordWindowChart

/-! After subtracting a Borel realization the samples decay, in every spatial
derivative on the triangle, faster than every inverse power. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordStripTrials
open Submission.Lib.CliffordElliptic
open Submission.Lib.CliffordWindowChart (compact)

namespace Submission.Obl.Clifford__triangleScaleInterpolation

/-- Index the samples starting from dimension two. -/
def den (i : ℕ) : ℝ := (i : ℝ) + 1

def node (i : ℕ) : ℝ := (den i)⁻¹

theorem den_ge (i : ℕ) : 1 ≤ den i := le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem den_pos (i : ℕ) : 0 < den i := zero_lt_one.trans_le (den_ge i)

theorem node_pos (i : ℕ) : 0 < node i := inv_pos.mpr (den_pos i)

theorem scale_eq (i : ℕ) : scale (i+2) = node i := by
  unfold scale node den
  push_cast
  ring_nf

def Expansion (B a : ℕ → Field) : Prop :=
  ∀ n j : ℕ, ∃ C : ℝ, ∀ᶠ k in atTop, ∀ z ∈ domain,
    ‖iteratedFDeriv ℝ j (B k - polynomial a n (scale k)) z‖ ≤ C * scale k ^ n

/-- A compact domain allows the finitely many exceptional indices to be included. -/
theorem uniform_of_eventually {g : ℕ → Field} (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hb : ∀ j : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z ∈ domain, ‖iteratedFDeriv ℝ j (g i) z‖ ≤ C)
    (m : ℕ) : UJ domain m g := by
  refine ⟨fun i _ _ => (hg i).contDiffAt, fun j _ => ?_⟩
  obtain ⟨C,hC⟩ := hb j
  obtain ⟨N,hN⟩ := eventually_atTop.mp hC
  choose A hA using fun i => compact.exists_bound_of_continuousOn (f := iteratedFDeriv ℝ j (g i))
    ((hg i).continuous_iteratedFDeriv (by simp)).continuousOn
  obtain ⟨M,hM⟩ := ((finite_Iio N).image A).bddAbove
  refine ⟨max 0 (max C M), le_max_left _ _, fun i z hz => ?_⟩
  simp only [Pi.one_apply, mul_one]
  apply le_trans _ (le_max_right _ _)
  rcases le_or_gt N i with hi | hi
  · exact (hN i hi z hz).trans (le_max_left _ _)
  · exact (hA i z hz).trans ((hM (mem_image_of_mem A hi)).trans (le_max_right _ _))

variable {B a : ℕ → Field} {f : ℝ × Plane → ℝ}

theorem scaled_errors (hB : ∀ k, ContDiff ℝ ∞ (B k)) (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (he : Expansion B a) (n m : ℕ) :
    UJ domain m (fun i => den i ^ n • (B (i+2) - polynomial a n (node i))) := by
  have hs (i) : ContDiff ℝ ∞ (B (i+2) - polynomial a n (node i)) := by
    apply (hB _).sub
    change ContDiff ℝ ∞ (fun z => (∑ k ∈ Finset.range n, node i ^ k • a k) z)
    simp only [Finset.sum_apply, Pi.smul_apply]
    exact ContDiff.sum fun k _ => (ha k).const_smul (node i ^ k)
  refine uniform_of_eventually (g := fun i => den i ^ n • (B (i+2) - polynomial a n (node i)))
    (fun i => (hs i).const_smul (den i ^ n)) (fun j => ?_) m
  obtain ⟨C,hC⟩ := he n j
  refine ⟨C, ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 2).eventually hC] with i hi z hz
  have h := hi z hz
  rw [scale_eq] at h
  have hd := den_pos i
  rw [iteratedFDeriv_const_smul_apply ((hs i).of_le (by simp)).contDiffAt,
    norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ den i ^ n)]
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ den i ^ n)).trans
  rw [node, inv_pow]
  exact le_of_eq (by field_simp)

theorem uniform_slices (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    UJ domain m (fun i z => f (node i,z)) := by
  have hp : ∀ i, node i ∈ Icc (0 : ℝ) 1 :=
    fun i => ⟨(node_pos i).le, inv_le_one_of_one_le₀ (den_ge i)⟩
  have ht := UJ.param domain m isCompact_Icc hp
  have hx := UJ.fixed ℕ m compact (p := id) fun _ _ => contDiff_id.contDiffAt
  have hy := UJ.fixed ℕ m (isCompact_Icc.prod compact) (p := f)
    (fun _ _ => hf.contDiffAt) (K := Icc (0 : ℝ) 1 ×ˢ domain)
  exact UJ.comp (ht.pair hx) hy fun i _ hz => ⟨hp i,hz⟩

def Rapid (D : ℕ → Field) : Prop :=
  ∀ n m : ℕ, UJ domain m (fun i => den i ^ (n+1) • D i)

theorem rapid_difference (hB : ∀ k, ContDiff ℝ ∞ (B k)) (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (he : Expansion B a) (hf : ContDiff ℝ ∞ f) (hj : Jets f a) :
    Rapid (fun i z => B (i+2) z - f (node i,z)) := by
  intro n m
  obtain ⟨R,hR,hr⟩ := smooth_remainder hf hj n
  apply ((scaled_errors hB ha he (n+1) m).sub (uniform_slices hR m)).congr
  intro i z _
  filter_upwards with x
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have h := hr (node i) (node_pos i) x
  have h' := congrArg (fun y => den i ^ (n+1) * y) h
  rw [← mul_assoc, ← mul_pow, show den i * node i = 1 from mul_inv_cancel₀ (den_pos i).ne',
      one_pow, one_mul] at h'
  rw [← h']
  ring

end Submission.Obl.Clifford__triangleScaleInterpolation
