import Submission.Obl.Weinstein__smallCurvaturePrimitive.Transition

namespace Submission.Obl.Weinstein__smallCurvaturePrimitive

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Set Filter Metric Function
open scoped Topology Manifold ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [T2Space M]

/-- A bound on the residual of a gauge in its own box gives a bound in every
other chart on its overlap with the box. -/
theorem cross_chart_residual (c : BoxCover I M) : ∃ T > (0:ℝ),
    ∀ (P : OneForm I (M := M)) (g : Fin c.size → M → ℝ) (L : ℝ),
      (∀ i, ContMDiffOn I 𝓘(ℝ) ∞ (g i) (region c i)) →
      (∀ i p, p ∈ box →
        ‖pullOne I (c.chart i) (fun x ↦ P x - df I (g i) x) p‖ ≤ L) →
      ∀ i j p, p ∈ box → c.chart j p ∈ region c i →
        ‖pullOne I (c.chart j) P p - fderiv ℝ (g i ∘ c.chart j) p‖ ≤ T * L := by
  obtain ⟨T,hT,ht⟩ := transition_bound c
  refine ⟨T,hT,?_⟩
  intro P g L hsm hres i j p hp hx
  have hgi := (hsm i).contMDiffAt ((region_open c i).mem_nhds hx)
  obtain ⟨q,hq,he⟩ := hx
  let R : E →L[ℝ] ℝ := P (c.chart j p) - df I (g i) (c.chart j p)
  have hr : ‖R.comp (jac I (c.chart i) q)‖ ≤ L := by
    dsimp only [R]
    rw [← he]
    exact hres i q hq
  rw [← pullOne_differential (c.smooth j p (box_in_double hp)).2.1 hgi]
  exact (ht j p hp i q hq he.symm R).trans (mul_le_mul_of_nonneg_left hr hT.le)

/-- A convex subchart sized so that all partition weights meeting it are defined
with their scalar gauges throughout this subchart. -/
structure Patch (c : BoxCover I M) (ρ : SmoothPartitionOfUnity (Fin c.size) I M univ) where
  idx : Fin c.size
  center : BoxSpace
  radius : ℝ
  pos : 0 < radius
  le_one : radius ≤ 1
  inside : ball center radius ⊆ box
  active : Finset (Fin c.size)
  hit : ∀ p ∈ ball center radius, ∀ i, ρ i (c.chart idx p) ≠ 0 → i ∈ active
  valid : ∀ i ∈ active, MapsTo (c.chart idx) (ball center radius) (region c i)

variable {c : BoxCover I M} {ρ : SmoothPartitionOfUnity (Fin c.size) I M univ}

def Patch.U (k : Patch c ρ) := c.chart k.idx '' ball k.center k.radius

theorem Patch.open_U (k : Patch c ρ) : IsOpen k.U :=
  (c.chart k.idx).isOpen_image_of_subset_source isOpen_ball
    (fun p hp ↦ (c.smooth k.idx p (box_in_double (k.inside hp))).1)

theorem Patch.domain (k : Patch c ρ) (i : Fin c.size) (hi : i ∈ k.active) : k.U ⊆ region c i :=
  (k.valid i hi).image_subset

theorem Patch.active_of_ne_zero (k : Patch c ρ) (x : M) (hx : x ∈ k.U) (i : Fin c.size)
    (hi : ρ i x ≠ 0) : i ∈ k.active := by
  obtain ⟨p,hp,rfl⟩ := hx
  exact k.hit p hp i hi

private theorem exists_patch (hρ : ρ.IsSubordinate (region c)) (x : M) : ∃ k : Patch c ρ, x ∈ k.U := by
  classical
  obtain ⟨j,z,hz,rfl⟩ := c.covers x
  let e := c.chart j
  let s := Finset.univ.filter (fun i ↦ e z ∈ tsupport (ρ i))
  have hs (i) : i ∈ s ↔ e z ∈ tsupport (ρ i) := by simp [s]
  have hc := (c.smooth j z (box_in_double hz)).2.1.continuousAt
  have h₁ : ∀ᶠ p in 𝓝 z, ∀ i, ρ i (e p) ≠ 0 → i ∈ s := by
    apply eventually_all.mpr
    intro i
    by_cases hi : i ∈ s
    · exact .of_forall fun _ _ ↦ hi
    · have hh := notMem_tsupport_iff_eventuallyEq.mp (mt (hs i).mpr hi)
      filter_upwards [hc.eventually hh] with p hp hne
      exact False.elim (hne hp)
  have h₂ : ∀ᶠ p in 𝓝 z, ∀ i ∈ s, e p ∈ region c i := by
    apply eventually_all.mpr
    intro i
    by_cases hi : i ∈ s
    · filter_upwards [hc ((region_open c i).mem_nhds (hρ i ((hs i).mp hi)))] with p hp _ using hp
    · exact .of_forall fun _ h ↦ False.elim (hi h)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (box_open.mem_nhds hz) (h₁.and h₂))
  let r' := min r 1
  have sub : ball z r' ⊆ ball z r := ball_subset_ball (min_le_left ..)
  let k : Patch c ρ := {
    idx := j
    center := z
    radius := r'
    pos := lt_min hr zero_lt_one
    le_one := min_le_right .. 
    inside := fun _ hp ↦ (hball (sub hp)).1
    active := s
    hit := fun _ hp ↦ (hball (sub hp)).2.1
    valid := fun i hi _ hp ↦ (hball (sub hp)).2.2 i hi }
  exact ⟨k,z,mem_ball_self k.pos,rfl⟩

theorem finite_patches [CompactSpace M] (c : BoxCover I M)
    (ρ : SmoothPartitionOfUnity (Fin c.size) I M univ) (hρ : ρ.IsSubordinate (region c)) :
    ∃ t : Finset (Patch c ρ), ∀ x : M, ∃ k : ↥t, x ∈ k.val.U := by
  classical
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (Patch.U (c := c) (ρ := ρ))
    Patch.open_U (fun x _ ↦ mem_iUnion.mpr (exists_patch hρ x))
  refine ⟨t,?_⟩
  intro x
  obtain ⟨k,hk,hx⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  exact ⟨⟨k,hk⟩,hx⟩

end
end Submission.Obl.Weinstein__smallCurvaturePrimitive
