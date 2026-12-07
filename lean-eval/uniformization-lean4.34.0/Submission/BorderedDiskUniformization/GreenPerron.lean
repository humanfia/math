import Submission.BorderedDiskUniformization.GreenCaps

/-!
# A sandwiched Perron family for the Green function

The lower logarithmic cap and the overlapping superharmonic upper cap give
pointwise bounds which are locally numerical, even though both caps are
unbounded at the deleted pole.  This is exactly the locally bounded form of
Perron's principle.
-/

open LeanEval.Geometry Set Topology Metric Filter
open scoped Manifold Topology

namespace Submission.BorderedDiskUniformization

open Submission ComplexCoordinateDisk Rado

noncomputable section

/-- Harmonic replacement preserves a superharmonic pointwise majorant. -/
theorem surfaceReplace_le_of_surfaceSuperharmonicOn
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {s : Set X} {g M : X → ℝ} {e : OpenPartialHomeomorph X ℂ}
    {c : ℂ} {r : ℝ} (_hs : IsOpen s)
    (hg : SurfaceSubharmonicOn g s) (hM : SurfaceSuperharmonicOn M s)
    (hgM : ∀ x ∈ s, g x ≤ M x) (hd : IsReplaceDisk e c r s) :
    ∀ x ∈ s, surfaceReplace g e c r x ≤ M x := by
  intro x hxs
  by_cases hxD : x ∈ e.symm '' closedBall c r
  · obtain ⟨w, hwb, rfl⟩ := hxD
    have hwt : w ∈ e.target := hd.closedBall_subset hwb
    have hxsrc : e.symm w ∈ e.source := e.map_target hwt
    have hew : e (e.symm w) = w := e.right_inv hwt
    have hcbImage : closedBall c r ⊆ chartImage e s := by
      intro z hz
      have hzt : z ∈ e.target := hd.closedBall_subset hz
      exact ⟨e.symm z, ⟨hd.preimage_subset ⟨z, hz, rfl⟩,
        e.map_target hzt⟩, e.right_inv hzt⟩
    have hgin : ContinuousOn (g ∘ e.symm) (sphere c r) :=
      (continuousOn_comp_chart_symm e hg.continuousOn).mono
        (sphere_subset_closedBall.trans hcbImage)
    let P : ℂ → ℝ := poissonExtension (g ∘ e.symm) c r
    let N : ℂ → ℝ := (fun y ↦ -M y) ∘ e.symm
    have hNsub : SubMeanOn N (chartImage e s) := hM.subMeanOn e hd.mem_atlas
    have hPmean : MeanEqOn P (ball c r) :=
      Rado.HarmonicOnNhd.meanEqOn
        (poissonExtension_harmonicOnNhd hd.r_pos hgin)
    have hsub : SubMeanOn (N + P) (ball c r) :=
      (hNsub.mono (ball_subset_closedBall.trans hcbImage)).add_meanEq hPmean
    have hclosure : closure (ball c r) = closedBall c r := closure_ball c hd.r_pos.ne'
    have hcont : ContinuousOn (N + P) (closure (ball c r)) := by
      rw [hclosure]
      exact (hNsub.continuousOn.mono hcbImage).add
        (poissonExtension_continuousOn hd.r_pos hgin)
    have hbd : ∀ z ∈ frontier (ball c r), (N + P) z ≤ 0 := by
      intro z hz
      have hzsphere : z ∈ sphere c r := by
        simpa [frontier_ball c hd.r_pos.ne'] using hz
      have hzchart : z ∈ chartImage e s :=
        hcbImage (sphere_subset_closedBall hzsphere)
      obtain ⟨y, ⟨hys, hysrc⟩, rfl⟩ := hzchart
      have hybound := hgM y hys
      have hPeq : P (e y) = g y := by
        dsimp only [P]
        rw [poissonExtension_eqOn_sphere hd.r_pos hgin hzsphere]
        simp only [Function.comp_apply, e.left_inv hysrc]
      change N (e y) + P (e y) ≤ 0
      rw [hPeq]
      simp only [N, Function.comp_apply, e.left_inv hysrc]
      linarith
    have hle := hsub.le_of_frontier_le isOpen_ball isBounded_ball hcont hbd w
      (by rw [hclosure]; exact hwb)
    simp only [N, P, Pi.add_apply, Function.comp_apply] at hle
    rw [surfaceReplace, dif_pos ⟨hxsrc, by rw [hew]; exact hwb⟩, hew]
    linarith
  · rw [surfaceReplace_eqOn_compl hxD]
    exact hgM x hxs

/-- Functions in the Green Perron class are subharmonic and lie between the
fixed lower and upper caps. -/
def greenFamily
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (s : Set X) (lower upper : X → ℝ) : Set (X → ℝ) :=
  {g | SurfaceSubharmonicOn g s ∧
    ∀ x ∈ s, lower x ≤ g x ∧ g x ≤ upper x}

/-- A subharmonic lower cap below a superharmonic upper cap generates a
locally bounded Perron family. -/
theorem isLocallyBoundedPerronFamily_greenFamily
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold mℂ 1 X]
    {s : Set X} (hs : IsOpen s) {lower upper : X → ℝ}
    (hlower : SurfaceSubharmonicOn lower s)
    (hupper : SurfaceSuperharmonicOn upper s)
    (hle : ∀ x ∈ s, lower x ≤ upper x) :
    IsLocallyBoundedPerronFamily (greenFamily s lower upper) s := by
  have hupperCont : ContinuousOn upper s := by
    have h := hupper.continuousOn.neg
    exact h.congr fun x _ ↦ by simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨lower, hlower, fun x hx ↦ ⟨le_rfl, hle x hx⟩⟩
  · exact fun _ hg ↦ hg.1
  · intro x hx
    have hlowerAt := hlower.continuousOn x hx
    have hupperAt := hupperCont x hx
    have hlowN : {y | lower x - 1 < lower y} ∈ nhdsWithin x s :=
      hlowerAt (isOpen_Ioi.mem_nhds (by
        simpa only [mem_Ioi] using sub_lt_self (lower x) zero_lt_one))
    have huppN : {y | upper y < upper x + 1} ∈ nhdsWithin x s :=
      hupperAt (isOpen_Iio.mem_nhds (by
        simpa only [mem_Iio] using lt_add_of_pos_right (upper x) zero_lt_one))
    obtain ⟨V₀, hV₀open, hxV₀, hV₀sub⟩ :=
      mem_nhdsWithin.mp (inter_mem hlowN huppN)
    let V := V₀ ∩ s
    refine ⟨V, hV₀open.inter hs, ⟨hxV₀, hx⟩, inter_subset_right,
      lower x - 1, upper x + 1, ?_⟩
    intro g hg y hy
    have hybounds := hg.2 y hy.2
    have hystrict := hV₀sub hy
    exact ⟨le_trans (le_of_lt hystrict.1) hybounds.1,
      hybounds.2.trans (le_of_lt hystrict.2)⟩
  · rintro g₁ ⟨hg₁sub, hg₁bound⟩ g₂ ⟨hg₂sub, hg₂bound⟩
    refine ⟨hg₁sub.max hg₂sub, ?_⟩
    intro x hx
    exact ⟨(hg₁bound x hx).1.trans (le_max_left _ _),
      max_le (hg₁bound x hx).2 (hg₂bound x hx).2⟩
  · rintro g ⟨hgsub, hgbound⟩ e c r hd
    refine ⟨surfaceReplace_surfaceSubharmonicOn hs hgsub hd, ?_⟩
    intro x hx
    exact ⟨(hgbound x hx).1.trans (le_surfaceReplace hgsub hd x hx),
      surfaceReplace_le_of_surfaceSuperharmonicOn hs hgsub hupper
        (fun y hy ↦ (hgbound y hy).2) hd x hx⟩

/-- The sandwiched Perron envelope is harmonic and remains between its caps. -/
theorem greenEnvelope_spec
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold mℂ 1 X]
    {s : Set X} (hs : IsOpen s) {lower upper : X → ℝ}
    (hlower : SurfaceSubharmonicOn lower s)
    (hupper : SurfaceSuperharmonicOn upper s)
    (hle : ∀ x ∈ s, lower x ≤ upper x) :
    let G := perronSup (greenFamily s lower upper)
    SurfaceHarmonicOn G s ∧
      ∀ x ∈ s, lower x ≤ G x ∧ G x ≤ upper x := by
  intro G
  let hF := isLocallyBoundedPerronFamily_greenFamily hs hlower hupper hle
  refine ⟨hF.surfaceHarmonicOn_perronSup hs, ?_⟩
  intro x hx
  constructor
  · exact hF.le_perronSup ⟨hlower, fun y hy ↦ ⟨le_rfl, hle y hy⟩⟩ x hx
  · exact hF.perronSup_le fun g hg ↦ (hg.2 x hx).2

end

end Submission.BorderedDiskUniformization
