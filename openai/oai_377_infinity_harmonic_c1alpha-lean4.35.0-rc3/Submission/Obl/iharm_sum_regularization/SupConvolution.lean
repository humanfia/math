import Mathlib

namespace Submission.Obl.iharm_sum_regularization

open Filter Topology Set
open scoped ContDiff

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- A positive quadratic penalty, smooth even when the original norm is not. -/
def penalty (v : V) : ℝ := ‖toEuclidean v‖ ^ 2

def penaltyBilin : V →L[ℝ] V →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (toEuclidean (E := V)).toContinuousLinearMap
    (toEuclidean (E := V)).toContinuousLinearMap

lemma penaltyBilin_diag (v : V) : penaltyBilin v v = penalty v := by
  simp [penaltyBilin, penalty]

lemma penalty_nonneg (v : V) : 0 ≤ penalty v := sq_nonneg _

@[simp] lemma penalty_zero : penalty (0 : V) = 0 := by simp [penalty]

lemma penalty_contDiff : ContDiff ℝ ∞ (penalty : V → ℝ) := by
  unfold penalty
  exact (toEuclidean (E := V)).contDiff.norm_sq ℝ

lemma penalty_continuous : Continuous (penalty : V → ℝ) :=
  penalty_contDiff.continuous

lemma penalty_norm_bound (v : V) :
    ‖v‖ ^ 2 ≤ (‖(toEuclidean (E := V)).symm.toContinuousLinearMap‖ + 1) ^ 2 * penalty v := by
  have hv := (toEuclidean (E := V)).symm.toContinuousLinearMap.le_opNorm (toEuclidean v)
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at hv
  have hv' : ‖v‖ ≤ (‖(toEuclidean (E := V)).symm.toContinuousLinearMap‖ + 1) *
      ‖toEuclidean v‖ := by
    nlinarith [norm_nonneg (toEuclidean v)]
  unfold penalty
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg v) hv' 2

/-- The compactly restricted sup-convolution. -/
def supConv (K : Set V) (g : V → ℝ) (a : ℝ) (x : V) : ℝ :=
  sSup ((fun y => g y - a * penalty (x - y)) '' K)

lemma supConv_bddAbove {K : Set V} {g : V → ℝ} (hK : IsCompact K)
    (hg : ContinuousOn g K) (a : ℝ) (x : V) :
    BddAbove ((fun y => g y - a * penalty (x - y)) '' K) := by
  apply hK.bddAbove_image
  exact hg.sub (continuousOn_const.mul
    (penalty_continuous.comp (continuous_const.sub continuous_id)).continuousOn)

lemma le_supConv {K : Set V} {g : V → ℝ} (hK : IsCompact K)
    (hg : ContinuousOn g K) (a : ℝ) (x : V) {y : V} (hy : y ∈ K) :
    g y - a * penalty (x - y) ≤ supConv K g a x :=
  le_csSup (supConv_bddAbove hK hg a x) (mem_image_of_mem _ hy)

lemma supConv_attains {K : Set V} {g : V → ℝ} (hK : IsCompact K)
    (hKne : K.Nonempty) (hg : ContinuousOn g K) (a : ℝ) (x : V) :
    ∃ y ∈ K, supConv K g a x = g y - a * penalty (x - y) := by
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn hKne (hg.sub
    (continuousOn_const.mul
      (penalty_continuous.comp (continuous_const.sub continuous_id)).continuousOn))
  refine ⟨y, hy, le_antisymm ?_ (le_supConv hK hg a x hy)⟩
  apply csSup_le (hKne.image _)
  rintro _ ⟨z, hz, rfl⟩
  exact hmax hz

lemma supConv_ge {K : Set V} {g : V → ℝ} (hK : IsCompact K)
    (hg : ContinuousOn g K) (a : ℝ) {x : V} (hx : x ∈ K) :
    g x ≤ supConv K g a x := by
  simpa using le_supConv hK hg a x hx

lemma penalty_affine (a b : ℝ) (x y : V) :
    b - a * penalty (x - y) + a * penalty x =
      b + 2 * a * inner ℝ (toEuclidean x) (toEuclidean y) - a * penalty y := by
  simp only [penalty, map_sub, norm_sub_sq_real]
  ring

lemma penalty_combo (a b t s : ℝ) (hts : t + s = 1) (x z y : V) :
    b - a * penalty ((t • x + s • z) - y) + a * penalty (t • x + s • z) =
      t * (b - a * penalty (x - y) + a * penalty x) +
        s * (b - a * penalty (z - y) + a * penalty z) := by
  simp only [penalty_affine, map_add, map_smul, inner_add_left, real_inner_smul_left]
  linear_combination (a * penalty y - b) * hts

lemma supConv_semiconvex {K : Set V} {g : V → ℝ} (hK : IsCompact K)
    (hKne : K.Nonempty) (hg : ContinuousOn g K) (a : ℝ) :
    ConvexOn ℝ univ (fun x => supConv K g a x + (a • penaltyBilin) x x) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx z hz t s ht hs hts
  obtain ⟨y, hy, heq⟩ := supConv_attains hK hKne hg a (t • x + s • z)
  simp only [smul_apply, smul_eq_mul, penaltyBilin_diag]
  rw [heq, penalty_combo a (g y) t s hts x z y]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (le_supConv hK hg a x hy) le_rfl) ht)
    (mul_le_mul_of_nonneg_left (add_le_add (le_supConv hK hg a z hy) le_rfl) hs)

lemma supConv_continuous {K : Set V} {g : V → ℝ} (hK : IsCompact K)
    (hKne : K.Nonempty) (hg : ContinuousOn g K) (a : ℝ) :
    Continuous (supConv K g a) := by
  have hc : Continuous (fun x => supConv K g a x + (a • penaltyBilin) x x) :=
    continuousOn_univ.mp ((supConv_semiconvex hK hKne hg a).continuousOn isOpen_univ)
  have hq : Continuous (fun x : V => (a • penaltyBilin) x x) := by fun_prop
  convert hc.sub hq using 1
  ext x
  simp only [Pi.sub_apply, add_sub_cancel_right]

end

end Submission.Obl.iharm_sum_regularization
