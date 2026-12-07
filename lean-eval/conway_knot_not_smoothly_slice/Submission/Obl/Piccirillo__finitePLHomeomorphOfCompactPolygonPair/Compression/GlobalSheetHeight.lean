-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/GlobalSheetHeight.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.ClippedSpine

/-! Smoothly turn the sheetwise height off near the outside of its compact
patch. The result is a global defining function and agrees with the original
smooth height near every point of the middle band. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Filter Metric Topology Geometry LeanEval.KnotTheory
open Submission.Lib.LiftedPolyhedra (LiftedCells)
open Submission.Lib.LiftedPolyhedra.MarkedWeights
open scoped ContDiff

private def cutHeight (t : ℝ) : ℝ := t * Real.smoothTransition (16*t-1)

private theorem cutHeight_smooth : ContDiff ℝ ∞ cutHeight := by
  unfold cutHeight
  fun_prop

private theorem cutHeight_zero {t : ℝ} (ht : t ≤ 1/16) : cutHeight t = 0 := by
  simp [cutHeight,Real.smoothTransition.zero_of_nonpos (by linarith : 16*t-1 ≤ 0)]

private theorem cutHeight_id {t : ℝ} (ht : 1/8 ≤ t) : cutHeight t = t := by
  simp [cutHeight,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 16*t-1)]

private theorem cutHeight_low {t : ℝ} (ht : t < 1/2) : cutHeight t < 1/2 := by
  by_cases hz : t ≤ 1/16
  · rw [cutHeight_zero hz]; norm_num
  · have ht0 : 0 ≤ t := by linarith
    exact (mul_le_of_le_one_right ht0 (Real.smoothTransition.le_one _)).trans_lt ht

/-- The cutoff is zero off the patch and is unchanged wherever the raw
height is at least a quarter. Smoothness is in the physical projection
sheets, including at every point of the ambient patch boundary. -/
theorem globalize_sheet_height {Y : Type*} [TopologicalSpace Y] (q : Y → R3) (cq : Continuous q)
    (m : C(Y,ℝ)) {D U : Set Y} (inU : D ⊆ U) (zero : ∀ x ∉ interior D, m x = 0)
    (g : Y → ℝ) (germ : ∀ x ∈ U, ∃ H : R3 → ℝ, ContDiff ℝ ∞ H ∧ g =ᶠ[𝓝 x] H ∘ q)
    (close : ∀ x ∈ D, dist (g x) (m x) < 1/64) :
    ∃ b : C(Y,ℝ), (∀ x, ∃ H : R3 → ℝ, ContDiff ℝ ∞ H ∧ b =ᶠ[𝓝 x] H ∘ q) ∧
      (∀ x, 1/4 ≤ m x → b =ᶠ[𝓝 x] g) ∧
      (∀ x, m x ≤ 1/4 → b x < 1/2) ∧ (∀ x, 3/4 ≤ m x → 1/2 < b x) := by
  classical
  let b (x : Y) := if x ∈ D then cutHeight (g x) else 0
  have err (x : Y) (hx : x ∈ D) : -(1/64:ℝ) < g x-m x ∧ g x-m x < 1/64 :=
    abs_lt.mp (show |g x-m x| < 1/64 from close x hx)
  have nz {x : Y} (h : m x ≠ 0) : x ∈ D := interior_subset (not_not.mp (fun out => h (zero x out)))
  have patches (x : Y) : ∃ H : R3 → ℝ, ContDiff ℝ ∞ H ∧ b =ᶠ[𝓝 x] H ∘ q := by
    by_cases hx : x ∈ interior D
    · obtain ⟨H,sH,eH⟩ := germ x (inU (interior_subset hx))
      refine ⟨cutHeight ∘ H,cutHeight_smooth.comp sH,?_⟩
      filter_upwards [eH,mem_interior_iff_mem_nhds.mp hx] with y yes inside
      exact (ite_eq_left inside).trans (congrArg cutHeight yes)
    · refine ⟨fun _ => 0,contDiff_const,?_⟩
      have near : ∀ᶠ y in 𝓝 x, m y < 1/32 :=
        (isOpen_lt m.continuous continuous_const).mem_nhds (show m x < 1/32 by rw [zero x hx]; norm_num)
      filter_upwards [near] with y hy
      change b y = 0
      by_cases inD : y ∈ D
      · simp only [b,ite_eq_left inD]
        exact cutHeight_zero (by linarith [(err y inD).2])
      · exact ite_eq_right inD
  have cont : Continuous b := continuous_iff_continuousAt.mpr (fun x => by
    obtain ⟨H,sm,form⟩ := patches x
    exact (sm.continuous.comp cq).continuousAt.congr_of_eventuallyEq form)
  refine ⟨⟨b,cont⟩,patches,?_,?_,?_⟩
  · intro x hx
    have near : ∀ᶠ y in 𝓝 x, 3/16 < m y :=
      (isOpen_lt continuous_const m.continuous).mem_nhds (show 3/16 < m x by linarith)
    filter_upwards [near] with y hy
    have member := nz (x := y) (by linarith)
    exact (ite_eq_left member).trans (cutHeight_id (by linarith [(err y member).1]))
  · intro x hx
    by_cases member : x ∈ D
    · change b x < 1/2
      simp only [b,ite_eq_left member]
      exact cutHeight_low (by linarith [(err x member).2])
    · change b x < 1/2
      simp [b,member]
  · intro x hx
    have member := nz (x := x) (by linarith)
    have large : 1/2 < g x := by linarith [(err x member).1]
    change 1/2 < b x
    simp only [b,ite_eq_left member,cutHeight_id (show 1/8 ≤ g x by linarith)]
    exact large

namespace MarkedPatchData
variable {Y ι : Type} [TopologicalSpace Y] [T2Space Y] {q : Y → R3} {T : SimplicialComplex ℝ R3}
    {F : LiftedCells q T ι} [Fintype ι] [Fintype F.vertices] [DecidableEq F.vertices]
    {S U : Set Y} {level side : Set R3} (D : MarkedPatchData F S U level side)

theorem height_zero_off {x : Y} (outside : x ∉ interior F.space) : D.height x = 0 := by
  classical
  by_cases hx : x ∈ F.space
  · let w := D.realization.symm ⟨x,hx⟩
    have eq : (D.realization w).val = x := congrArg Subtype.val (D.realization.apply_symm_apply _)
    rw [← eq,D.height_at]
    exact le_antisymm (le_of_not_gt fun pos => outside (eq ▸ D.star w pos)) (mass_unit _ (body_simplex w.property)).1
  · simp [height,ambientMass,hx]

/-- A globally smooth height in physical charts, with a positive radial
derivative throughout the band and separated signs on the two ends. -/
theorem smooth_global_mass {χ : R3 ≃ₜ R3} (C : SimplexCoordinates T χ) (hq : IsLocalHomeomorph q) :
    ∃ b : C(Y,ℝ), (∀ x, ∃ H : R3 → ℝ, ContDiff ℝ ∞ H ∧ b =ᶠ[𝓝 x] H ∘ (χ ∘ q)) ∧
      (∀ x, D.height x ≤ 1/4 → b x < 1/2) ∧ (∀ x, 3/4 ≤ D.height x → 1/2 < b x) ∧
      ∀ w : body F.faces, mass D.marked w.val ∈ Icc (1/4:ℝ) (3/4) →
        ∃ H : R3 → ℝ, ContDiff ℝ ∞ H ∧ b =ᶠ[𝓝 (D.realization w).val] H ∘ (χ ∘ q) ∧
          1/8 ≤ fderiv ℝ H (χ (q (D.realization w).val)) (RealizedRadial.velocity F C D.marked w) := by
  obtain ⟨V,g,_,sub,germs,close,lower⟩ := RealizedRadial.smooth_ambient_mass F C D.marked D.realization
    hq D.projects D.star (show (0:ℝ) < 1/64 by norm_num)
  obtain ⟨b,sm,agree,low,high⟩ := globalize_sheet_height (χ ∘ q) (χ.continuous.comp hq.continuous)
    ⟨D.height,D.height_continuous⟩ sub (fun _ h => D.height_zero_off h) g germs close
  refine ⟨b,sm,low,high,?_⟩
  intro w hw
  have bounds : D.height (D.realization w).val ∈ Icc (1/4:ℝ) (3/4) := (D.height_at w).symm ▸ hw
  obtain ⟨H,sH,rep,lb⟩ := lower (D.realization w).val bounds
  rw [RealizedRadial.ambientVelocity_apply] at lb
  exact ⟨H,sH,(agree _ bounds.1).trans rep,lb⟩

end MarkedPatchData
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
