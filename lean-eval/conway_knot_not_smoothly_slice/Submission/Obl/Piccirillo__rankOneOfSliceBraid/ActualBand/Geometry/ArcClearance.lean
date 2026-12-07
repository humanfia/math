-- Adapted from this LOT tree, o011/x0328 at 573ba9e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Geometry/ArcClearance.lean.
-- Adapted from o108/x0322 964a44b, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Geometry/ArcClearance.lean.
-- Adapted from this LOT tree, o030 at 508f422, Submission/Obl/Piccirillo__bandsOfPlanarRibbon/ArcClearance.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.Geometry.ExteriorArcs

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.ExteriorArcs

open Set Metric Function Filter LeanEval.KnotTheory
open scoped Topology NNReal
noncomputable section

/-- Clearance can be checked separately near every marked endpoint and at all
interior parameters. Compactness then supplies a single constant. -/
def ClearAt (J : Knot) (a b : ℝ) (S : Set R3) (s : ℝ) : Prop :=
  ∃ C : ℝ≥0, ∀ᶠ t in 𝓝[Icc a b] s, ∀ z ∈ S,
    min (t-a) (b-t) ≤ C * dist (J.curve t) z

theorem clearance_of_local {J : Knot} {a b : ℝ} {S : Set R3}
    (H : ∀ t ∈ Icc a b, ClearAt J a b S t) : Clearance J a b S := by
  classical
  let I := Icc a b
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  choose C near using fun t : I => H t t.2
  let U (t : I) := {u : I | ∀ z ∈ S, min (u.val-a) (b-u.val) ≤ C t * dist (J.curve u) z}
  have nb (t : I) : U t ∈ 𝓝 t := by
    have n := near t
    rw [← map_nhds_subtype_val t] at n
    exact n
  obtain ⟨L,hL⟩ := CompactSpace.elim_nhds_subcover U nb
  refine ⟨L.sup C,?_⟩
  intro s hs z hz
  have covers : (⟨s,hs⟩ : I) ∈ ⋃ t ∈ L, U t := hL ▸ mem_univ _
  obtain ⟨t,hLt,hU⟩ := mem_iUnion₂.mp covers
  exact (hU z hz).trans (mul_le_mul_of_nonneg_right
    (show (C t:ℝ) ≤ (L.sup C:ℝ≥0) from NNReal.coe_le_coe.mpr (Finset.le_sup hLt)) dist_nonneg)

theorem clearAt_of_misses {J : Knot} {a b s : ℝ} {S : Set R3}
    (closed : IsClosed S) (off : J.curve s ∉ S) : ClearAt J a b S s := by
  obtain ⟨r,hr,ballFree⟩ := Metric.isOpen_iff.mp closed.isOpen_compl _ off
  let M := |b-a|+1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hsep {z : R3} (hz : z ∈ S) : r ≤ dist z (J.curve s) :=
    not_lt.mp fun h => ballFree (mem_ball.mpr h) hz
  refine ⟨⟨M/(r/2),div_nonneg hM (by positivity)⟩,?_⟩
  have close : ∀ᶠ t in 𝓝 s, J.curve t ∈ ball (J.curve s) (r/2) :=
    J.smooth.continuous.continuousAt (ball_mem_nhds _ (by positivity))
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds close] with t ht hc z hz
  have sep := hsep hz
  have tri := dist_triangle z (J.curve t) (J.curve s)
  rw [dist_comm z (J.curve t)] at tri
  have near := mem_ball.mp hc
  have mid : min (t-a) (b-t) ≤ M := (min_le_left ..).trans (by
    dsimp [M]; linarith [ht.2,le_abs_self (b-a)])
  apply mid.trans
  calc
    M = M/(r/2)*(r/2) := (div_mul_cancel₀ _ (ne_of_gt (by positivity))).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hM (by positivity))

/-- A nonzero scalar derivative controls parameter distance on a neighborhood,
in either direction and including the endpoint itself. -/
private theorem derivative_separation {f : ℝ → ℝ} {s : ℝ} (df : DifferentiableAt ℝ f s)
    (reg : deriv f s ≠ 0) : ∃ k : ℝ, 0 < k ∧
      ∀ᶠ t in 𝓝 s, k * |t-s| ≤ |f t-f s| := by
  let k := |deriv f s|/2
  have dk := abs_pos.mpr reg
  have hk : 0 < k := half_pos dk
  have nb : ∀ᶠ t in 𝓝 s, k < |dslope f s t| :=
    (continuousAt_dslope_same.mpr df).abs.preimage_mem_nhds (Ioi_mem_nhds (by
      rw [dslope_same]; exact half_lt_self dk))
  refine ⟨k,hk,nb.mono fun t ht => ?_⟩
  have eq := congrArg abs (sub_smul_dslope f s t)
  rw [smul_eq_mul,abs_mul,mul_comm] at eq
  exact (mul_le_mul_of_nonneg_right ht.le (abs_nonneg _)).trans_eq eq

/-- An affine half-space locally separating an arc from a marked face, crossed
with nonzero normal velocity, gives linear endpoint clearance. Only the relative
distances of the signed projections are required. -/
theorem clearAt_transverse {J : Knot} {a b s : ℝ} {S : Set R3} (endpt : s = a ∨ s = b)
    (A : R3 →L[ℝ] ℝ) (reg : deriv (A ∘ J.curve) s ≠ 0)
    (separate : ∀ᶠ t in 𝓝[Icc a b] s, ∀ z ∈ S,
      |A (J.curve t)-A (J.curve s)| ≤ |A (J.curve t)-A z|) : ClearAt J a b S s := by
  have df := A.differentiableAt.comp s (J.smooth.differentiable (by decide) s)
  obtain ⟨k,hk,nb⟩ := derivative_separation df reg
  refine ⟨⟨‖A‖/k,div_nonneg (norm_nonneg _) hk.le⟩,?_⟩
  filter_upwards [nhdsWithin_le_nhds nb,separate] with t near sep z hz
  have small : min (t-a) (b-t) ≤ |t-s| := by
    rcases endpt with rfl | rfl
    · exact (min_le_left ..).trans (le_abs_self _)
    · exact (min_le_right ..).trans (by simpa [abs_sub_comm t s] using le_abs_self (s-t))
  have av := A.lipschitzWith.dist_le_mul (J.curve t) z
  rw [Real.dist_eq] at av
  have clip := near.trans ((sep z hz).trans av)
  calc
    _ ≤ |t-s| := small
    _ ≤ ‖A‖*dist (J.curve t) z/k := (le_div_iff₀ hk).mpr (by simpa [mul_comm] using clip)
    _ = _ := by change _ = (‖A‖/k)*_; ring

/-- A positive derivative points into the upper half-space on the right. -/
private theorem eventually_above_right {f : ℝ → ℝ} {a b : ℝ} (df : DifferentiableAt ℝ f a)
    (positive : 0 < deriv f a) : ∀ᶠ t in 𝓝[Icc a b] a, f a ≤ f t := by
  have nb : ∀ᶠ t in 𝓝 a, 0 < dslope f a t :=
    (continuousAt_dslope_same.mpr df).preimage_mem_nhds (Ioi_mem_nhds (show (0:ℝ) < dslope f a a by simpa using positive))
  filter_upwards [nhdsWithin_le_nhds nb,self_mem_nhdsWithin] with t ht hi
  have eq : (t-a)*dslope f a t = f t-f a := sub_smul_dslope f a t
  linarith [mul_nonneg (sub_nonneg.mpr hi.1) ht.le]

/-- A negative derivative points into the upper half-space on the left. -/
private theorem eventually_above_left {f : ℝ → ℝ} {a b : ℝ} (df : DifferentiableAt ℝ f b)
    (negative : deriv f b < 0) : ∀ᶠ t in 𝓝[Icc a b] b, f b ≤ f t := by
  have nb : ∀ᶠ t in 𝓝 b, dslope f b t < 0 :=
    (continuousAt_dslope_same.mpr df).preimage_mem_nhds (Iio_mem_nhds (by rwa [dslope_same]))
  filter_upwards [nhdsWithin_le_nhds nb,self_mem_nhdsWithin] with t ht hi
  have eq : (t-b)*dslope f b t = f t-f b := sub_smul_dslope f b t
  linarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hi.2) ht.le]

theorem clearAt_start {J : Knot} {a b : ℝ} {S : Set R3} (A : R3 →L[ℝ] ℝ)
    (face : ∀ z ∈ S, A z ≤ A (J.curve a)) (outward : 0 < deriv (A ∘ J.curve) a) :
    ClearAt J a b S a := by
  apply clearAt_transverse (Or.inl rfl) A outward.ne'
  have df := A.differentiableAt.comp a (J.smooth.differentiable (by decide) a)
  filter_upwards [eventually_above_right (b := b) df outward] with t ht z hz
  change A (J.curve a) ≤ A (J.curve t) at ht
  rw [abs_of_nonneg (sub_nonneg.mpr ht)]
  exact (sub_le_sub_left (face z hz) _).trans (le_abs_self _)

theorem clearAt_end {J : Knot} {a b : ℝ} {S : Set R3} (A : R3 →L[ℝ] ℝ)
    (face : ∀ z ∈ S, A z ≤ A (J.curve b)) (outward : deriv (A ∘ J.curve) b < 0) :
    ClearAt J a b S b := by
  apply clearAt_transverse (Or.inr rfl) A outward.ne
  have df := A.differentiableAt.comp b (J.smooth.differentiable (by decide) b)
  filter_upwards [eventually_above_left (a := a) df outward] with t ht z hz
  change A (J.curve b) ≤ A (J.curve t) at ht
  rw [abs_of_nonneg (sub_nonneg.mpr ht)]
  exact (sub_le_sub_left (face z hz) _).trans (le_abs_self _)

theorem clearance_from_faces {J : Knot} {a b : ℝ} {S : Set R3} (cs : IsClosed S)
    (interior_free : ∀ t ∈ Ioo a b, J.curve t ∉ S)
    (start : ClearAt J a b S a) (finish : ClearAt J a b S b) : Clearance J a b S := by
  apply clearance_of_local
  intro t ht
  rcases ht.1.eq_or_lt with rfl | lt
  · exact start
  rcases ht.2.eq_or_lt with rfl | gt
  · exact finish
  exact clearAt_of_misses cs (interior_free _ ⟨lt,gt⟩)

theorem clearance_iUnion {ι : Type*} [Fintype ι] {J : Knot} {a b : ℝ} (S : ι → Set R3)
    (each : ∀ i, Clearance J a b (S i)) : Clearance J a b (⋃ i, S i) := by
  classical
  choose C hC using each
  refine ⟨Finset.univ.sup C,?_⟩
  intro t ht z hz
  obtain ⟨i,iz⟩ := mem_iUnion.mp hz
  exact (hC i t ht z iz).trans (mul_le_mul_of_nonneg_right
    (show (C i:ℝ) ≤ (Finset.univ.sup C:ℝ≥0) from NNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ i))) dist_nonneg)

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.ExteriorArcs
