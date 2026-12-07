import Submission.Lib.ContactMonopole
import Submission.Obl.Weinstein__boundedEnergyMonopoleFields.FlowBox

/-! # Centered Reeb charts and a finite cover by their inner boxes -/

namespace Submission.Obl.Weinstein__boundedEnergyMonopoleFields

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.MonopoleVortices Submission.Lib.ContactMonopole
open Set Metric
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [CompactSpace M]
  {a : OneForm I (M := M)} {da : TwoForm I (M := M)} {R : (x : M) → TangentSpace I x}

private theorem wide_mem {s : ℝ} {z : ℂ} (hs : s ∈ Ioo (-2 : ℝ) 2) (hz : z ∈ ball 0 2) :
    ((s, z) : BoxSpace) ∈ closedBall 0 2 := by
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  exact ⟨(abs_lt.mpr hs).le, (show ‖z‖ < 2 by simpa only [mem_ball, dist_zero_right] using hz).le⟩

theorem exists_centered_reebChart (hc : IsContactForm3 I a da) (hR : IsReebVectorField I a da R)
    (φ : Flow ℝ M) (hφ : ∀ y, IsMIntegralCurve (fun t ↦ φ t y) R) (x : M) :
    ∃ τ > (0 : ℝ), ∃ e : OpenPartialHomeomorph BoxSpace M,
      ReebChart I R τ e ∧ box ⊆ e.source ∧ e (0, 0) = x ∧
        ∀ p ∈ box, e p = φ (τ * p.1) (e (0, p.2)) := by
  obtain ⟨τ, hτ, e, hcenter, he⟩ := exists_smooth_reebBox_radius hc hR φ hφ x 2 (by norm_num)
  have hbox : box ⊆ closedBall (0 : BoxSpace) 2 := by
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    apply wide_mem (Ioo_subset_Ioo (by norm_num : (-2 : ℝ) ≤ -1) (by norm_num : (1 : ℝ) ≤ 2) hs)
    exact ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) hz
  refine ⟨τ, hτ, e, ⟨fun p hp ↦ ⟨(he p hp).1, (he p hp).2.2⟩, ?_⟩, fun p hp ↦ (he p (hbox hp)).1,
    hcenter, fun p hp ↦ (he p (hbox hp)).2.1⟩
  exact fun z hz ↦ ⟨fun t ↦ φ t (e (0, z)), hφ _, fun s hs ↦ (he _ (wide_mem hs hz)).2.1⟩

theorem exists_reebBoxCover (hc : IsContactForm3 I a da) (hR : IsReebVectorField I a da R)
    (φ : Flow ℝ M) (hφ : ∀ y, IsMIntegralCurve (fun t ↦ φ t y) R) :
    ∃ c : BoxCover I M, ∀ i, ∃ τ > (0 : ℝ), ReebChart I R τ (c.chart i) := by
  classical
  choose τ hτ e he hsrc hctr _ using exists_centered_reebChart hc hR φ hφ
  let U (x : M) := e x '' box
  have hopen (x : M) : IsOpen (U x) :=
    (e x).isOpen_image_of_subset_source (isOpen_Ioo.prod Metric.isOpen_ball) (hsrc x)
  have h₀ : ((0, 0) : BoxSpace) ∈ box := ⟨⟨by norm_num, by norm_num⟩, mem_ball_self zero_lt_one⟩
  have hcover : univ ⊆ ⋃ x, U x := fun x _ ↦ mem_iUnion.mpr ⟨x, ⟨_, h₀, hctr x⟩⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hopen hcover
  let b := (Fintype.equivFin s).symm
  refine ⟨⟨_, fun i ↦ e (b i).val, fun i ↦ (he (b i).val).1, ?_⟩,
    fun i ↦ ⟨τ (b i).val, hτ _, he _⟩⟩
  intro x
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact ⟨b.symm ⟨y, hy⟩, by simpa only [b.apply_symm_apply] using hxy⟩

end Submission.Obl.Weinstein__boundedEnergyMonopoleFields
