import Submission.Lib.TetrahedronIntegral
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Finite smooth interpolation on the parameter domains

The weights are smooth on the entire ambient Euclidean space. Each sample
may prescribe an open set in which its weight can be nonzero.
-/

namespace Submission.Obl.Disk__smoothFramedLoopRepresentative

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Distributions
open Submission.Lib Submission.Lib.TetrahedronIntegral

/-- Sample a continuous map on a compact parameter space. The weighted
sum preserves its zeros and approximates it in a prescribed convex neighborhood. -/
theorem finiteApproximation {K X Y : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [T1Space Y]
    (e : K → X) (he : Continuous e) (hi : Injective e) (a : K → Y) (ha : Continuous a)
    {W : Set Y} (hw : W ∈ 𝓝 0) (hconv : Convex ℝ W)
    (U : K → Set X) (ho : ∀ k, IsOpen (U k)) (hu : ∀ k, e k ∈ U k) :
    ∃ (T : Finset K) (w : T → X → ℝ), (∀ i, ContDiff ℝ ∞ (w i)) ∧
      (∀ i x, w i x ≠ 0 → x ∈ U i) ∧
      (∀ k, a k = 0 → (∑ i : T, w i (e k) • a i) = 0) ∧
      ∀ k, (∑ i : T, w i (e k) • a i) - a k ∈ W := by
  classical
  let O (k : K) := {j | a k - a j ∈ interior W} ∩ {j | a k = 0 ∨ a j ≠ 0}
  have hO (k : K) : IsOpen (O k) := by
    apply (isOpen_interior.preimage (continuous_const.sub ha)).inter
    by_cases h : a k = 0
    · simp [h]
    · simpa [h] using (isOpen_ne_fun ha (continuous_const (y := (0 : Y))))
  have hself (k : K) : k ∈ O k := by
    simp [O, mem_interior_iff_mem_nhds.mpr hw, em (a k = 0)]
  choose V hVo hV using fun i ↦ (he.isClosedEmbedding hi).isInducing.isOpen_iff.mp (hO i)
  let B (k : K) := V k ∩ U k
  have hB (k : K) : IsOpen (B k) := (hVo _).inter (ho _)
  have hcov : range e ⊆ ⋃ k, B k := by
    rintro _ ⟨k, rfl⟩
    refine mem_iUnion.mpr ⟨k, ?_, hu k⟩
    exact show k ∈ e ⁻¹' V k from (hV k).symm ▸ hself k
  have hK := isCompact_range he
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover B hB hcov
  obtain ⟨w, hsub⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, X) hK.isClosed
    (fun i : T ↦ B i) (fun i ↦ hB _) (by
      intro x hx
      obtain ⟨k, hk, h⟩ := mem_iUnion₂.mp (hT hx)
      exact mem_iUnion.mpr ⟨⟨k, hk⟩, h⟩)
  have act (i : T) (x : X) (h : w i x ≠ 0) : x ∈ B i := hsub i (subset_tsupport _ h)
  have near (i : T) (k : K) (h : w i (e k) ≠ 0) : k ∈ O i := by
    rw [← hV i]
    exact (act i _ h).1
  refine ⟨T, fun i ↦ w i, fun i ↦ (w i).contMDiff.contDiff,
    fun i x h ↦ (act i x h).2, ?_, ?_⟩
  · intro k hk
    apply Finset.sum_eq_zero
    intro i _
    change w i (e k) • a i = 0
    by_cases h : w i (e k) = 0
    · rw [h, zero_smul]
    · rw [((near i k h).2.resolve_right (not_not_intro hk)), smul_zero]
  · intro k
    have hw1 := w.sum_eq_one (mem_range_self k)
    have hsum : ∑ i : T, w i (e k) = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using hw1
    have h := hconv.finsum_mem (z := fun i : T ↦ a i - a k)
      (fun i ↦ w.nonneg i (e k)) hw1 (fun i hi ↦ interior_subset (near i k hi).1)
    simpa only [finsum_eq_sum_of_fintype, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      hsum, one_smul] using h

abbrev DiskDisplacement := ContDiffMapSupportedIn E E ⊤ (FixedDisk.ball 4)
abbrev MatrixSpace := E →L[ℝ] E
abbrev DiskPoint := ↥(FixedDisk.ball 4)
abbrev FrameDomain := unitInterval × DiskPoint
abbrev Parameters := unitInterval × FrameDomain

/-- Place the loop time, framing time, and disk point in the clutching chart. -/
def chartPoint (z : Parameters) : Base × E := ((z.2.1, z.1), z.2.2)

theorem continuous_chartPoint : Continuous chartPoint := by unfold chartPoint; fun_prop

/-- A finite family of strict collar radii admits one common strict bound. -/
private theorem commonRadius {K : Type*} (T : Finset K) (r : K → ℝ) (hr : ∀ k, r k < 1) :
    ∃ b < (1 : ℝ), ∀ k ∈ T, r k ≤ b := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, zero_lt_one, by simp⟩
  | insert i T _ ih =>
    obtain ⟨b, hb, hT⟩ := ih
    exact ⟨max (r i) b, max_lt (hr i) hb, fun k hk ↦
      (Finset.mem_insert.mp hk).elim (fun h ↦ h ▸ le_max_left _ _) (fun h ↦ (hT k h).trans (le_max_right _ _))⟩

theorem approximateMotion (u : unitInterval → DiskDisplacement) (hu : Continuous u)
    (hc : ∀ t, ∃ r < (1 : ℝ), ∀ x : E, r < ‖x‖ → u t x = 0)
    {W : Set DiskDisplacement} (hw : W ∈ 𝓝 0) (cv : Convex ℝ W) :
    ∃ g : ℝ → DiskDisplacement, Continuous g ∧
      ContDiff ℝ ∞ (fun z : ℝ × E ↦ g z.1 z.2) ∧
      (∀ t : unitInterval, u t = 0 → g t = 0) ∧
      (∀ t : unitInterval, g t - u t ∈ W) ∧
      ∃ r < (1 : ℝ), ∀ t x, r < ‖x‖ → g t x = 0 := by
  classical
  obtain ⟨T, w, hs, -, hz, hW⟩ := finiteApproximation (Subtype.val : unitInterval → ℝ)
    continuous_subtype_val Subtype.val_injective u hu hw cv (fun _ ↦ univ)
    (fun _ ↦ isOpen_univ) (fun _ ↦ trivial)
  let g (t : ℝ) := ∑ i : T, w i t • u i
  have hg (t : ℝ) (x : E) : g t x = ∑ i : T, w i t • u i x := by simp [g]
  refine ⟨g, continuous_finsetSum _ (fun i _ ↦ (hs i).continuous.smul continuous_const),
    ?_, hz, hW, ?_⟩
  · simp_rw [hg]
    exact ContDiff.sum fun i _ ↦ ((hs i).comp contDiff_fst).smul ((u i).contDiff.comp contDiff_snd)
  · choose r hr h using hc
    obtain ⟨b, hb, hT⟩ := commonRadius T r hr
    refine ⟨b, hb, fun t x hx ↦ ?_⟩
    rw [hg]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [h i x ((hT i i.property).trans_lt hx), smul_zero]

/-- Approximate the frame residual on the entire parameter domain, keeping its
zeros. Nonzero samples have weights supported at radii strictly less than one. -/
theorem approximateResidual (f : Parameters → MatrixSpace) (hf : Continuous f)
    (hb : ∀ z, ‖(z.2.2 : E)‖ = 1 → f z = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Base × E → MatrixSpace, ContDiff ℝ ∞ g ∧
      (∀ z, f z = 0 → g (chartPoint z) = 0) ∧
      (∀ z, ‖g (chartPoint z) - f z‖ < ε) ∧
      ∃ r < (1 : ℝ), ∀ (q : Base) (x : E), r < ‖x‖ → g (q, x) = 0 := by
  classical
  have hinj : Injective chartPoint := by
    rintro ⟨t, s, x⟩ ⟨t', s', x'⟩ h
    have he := congrArg (fun p : Base × E ↦ p.1.1) h
    have he' := congrArg (fun p : Base × E ↦ p.1.2) h
    have he'' := congrArg Prod.snd h
    exact Prod.ext (Subtype.ext he') (Prod.ext (Subtype.ext he) (Subtype.ext he''))
  have hr (z : Parameters) : f z ≠ 0 → ‖(z.2.2 : E)‖ < 1 := by
    have h : ‖(z.2.2 : E)‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        (show (z.2.2 : E) ∈ Metric.closedBall 0 1 from z.2.2.property)
    exact fun hn ↦ lt_of_le_of_ne h (mt (hb z) hn)
  let r (z : Parameters) := if f z = 0 then 0 else (1 + ‖(z.2.2 : E)‖) / 2
  have hr1 (z : Parameters) : r z < 1 := by
    dsimp [r]
    split_ifs with h
    · exact zero_lt_one
    · linarith [hr z h]
  let U (z : Parameters) : Set (Base × E) := {p | f z = 0 ∨ ‖p.2‖ < r z}
  have hU (z : Parameters) : IsOpen (U z) := by
    by_cases h : f z = 0
    · simp [U, h]
    · simpa [U, h] using isOpen_lt continuous_snd.norm (continuous_const (y := r z))
  have hself (z : Parameters) : chartPoint z ∈ U z := by
    by_cases h : f z = 0
    · exact Or.inl h
    · right
      simp only [r, h, ite_false, chartPoint]
      linarith [hr z h]
  obtain ⟨T, w, hs, hU', hz, hclose⟩ := finiteApproximation chartPoint continuous_chartPoint hinj
    f hf (Metric.ball_mem_nhds (0 : MatrixSpace) hε) (convex_ball _ _) U hU hself
  let g (p : Base × E) := ∑ i : T, w i p • f i
  refine ⟨g, ContDiff.sum fun i _ ↦ (hs i).smul contDiff_const, hz, ?_, ?_⟩
  · simpa only [Metric.mem_ball, dist_zero_right] using hclose
  · obtain ⟨b, hb', hT⟩ := commonRadius T r hr1
    refine ⟨b, hb', fun q x hx ↦ Finset.sum_eq_zero fun i _ ↦ ?_⟩
    by_cases h : w i (q, x) = 0
    · rw [h]
      exact zero_smul ℝ (f i)
    · rcases hU' i _ h with hi | hi
      · rw [hi]
        exact smul_zero (A := MatrixSpace) (w i (q, x))
      · exact False.elim ((not_lt_of_ge ((hT i i.property).trans hx.le)) hi)

end
end Submission.Obl.Disk__smoothFramedLoopRepresentative
