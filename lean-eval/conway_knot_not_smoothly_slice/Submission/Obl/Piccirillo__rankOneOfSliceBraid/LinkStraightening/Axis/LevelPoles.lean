-- Adapted from this LOT tree, o154/x0408 at f8aa8bb, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/LevelPoles.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.PolarRadius
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.MeasuredLevels

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Filter Geometry LeanEval.KnotTheory
open scoped Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion

variable {h : R3 ≃ₜ R3} {d : ℝ} {κ : Type*} {marks : κ → Set R3}
  {D : Set R3} {g : R3 → ℝ} {old : Set ℝ} {n : ℕ}

theorem measured_axial_height
    (m : MeasuredLevels marks D (polarMark h d) (fun y => ‖h.symm y‖) g old (1-d) 1 n)
    (model : EqOn (fun y => ‖h.symm y‖) g (polarMark h d)) {t : ℝ}
    (inShell : |t| ∈ Icc (1-d) (1+d)) : m.height (h (axialPoint t)) = |t| := by
  have hx : axialPoint t ∈ radialShell d := by simpa only [radialShell,mem_ofPred_eq,axial_norm] using inShell
  have mark : h (axialPoint t) ∈ polarMark h d :=
    mem_image_of_mem h (show axialPoint t ∈ radialShell d ∩ range axialPoint from ⟨hx,mem_range_self t⟩)
  calc
    m.height (h (axialPoint t)) = g (h (axialPoint t)) := m.model (m.fixed mark)
    _ = ‖h.symm (h (axialPoint t))‖ := (model mark).symm
    _ = |t| := by rw [h.symm_apply_apply,axial_norm]

theorem measured_surface_in_shell
    (m : MeasuredLevels marks D (polarMark h d) (fun y => ‖h.symm y‖) g old (1-d) 1 n)
    (hd : 0 < d) (i : Fin n) {y : R3} (hy : y ∈ D) (ey : m.height y = m.level i) :
    h.symm y ∈ radialShell d := by
  have b := (m.window i (Ioo_subset_Icc_self (m.measured_band i hy ey))).1
  exact ⟨b.1.le,by linarith [b.2]⟩

/-- Every regular measured level of the fixed physical surface has precisely
the prescribed two boundary observations. Their parameters are measured in
the original source, including their signs and their order. -/
theorem measured_level_poles
    (m : MeasuredLevels marks D (polarMark h d) (fun y => ‖h.symm y‖) g old (1-d) 1 n)
    (hd : d ∈ Ioo 0 1) (model : EqOn (fun y => ‖h.symm y‖) g (polarMark h d))
    {J : Set R3} (sub : J ⊆ D) (mark : ∀ x ∈ radialShell d, h x ∈ J ↔ x ∈ range axialPoint)
    (i : Fin n) :
    J ∩ m.height ⁻¹' {m.level i} =
      {h (axialPoint (-(m.level i))), h (axialPoint (m.level i))} ∧
      h (axialPoint (-(m.level i))) ≠ h (axialPoint (m.level i)) := by
  let c := m.level i
  have hc : c ∈ Ioo (1-d) 1 :=
    (m.window i (show c ∈ Icc (c-m.error) (c+m.error) from ⟨by linarith [m.pos],by linarith [m.pos]⟩)).1
  have pos : 0 < c := by linarith [hc.1,hd.2]
  have bound : c ∈ Icc (1-d) (1+d) := ⟨hc.1.le,by linarith [hc.2,hd.1]⟩
  have endpoint (t : ℝ) (eq : |t| = c) : h (axialPoint t) ∈ J ∩ m.height ⁻¹' {c} := by
    have b : |t| ∈ Icc (1-d) (1+d) := eq ▸ bound
    have sh : axialPoint t ∈ radialShell d := by simpa only [radialShell,mem_ofPred_eq,axial_norm] using b
    exact ⟨(mark _ sh).mpr (mem_range_self t),(measured_axial_height m model b).trans eq⟩
  constructor
  · ext y
    constructor
    · rintro ⟨jy,ey⟩
      have shell := measured_surface_in_shell m hd.1 i (sub jy) ey
      obtain ⟨t,et⟩ := (mark _ shell).mp (by simpa using jy)
      have hy : h (axialPoint t) = y := h.toEquiv.eq_symm_apply.mp et
      have bt : |t| ∈ Icc (1-d) (1+d) := by
        change ‖h.symm y‖ ∈ Icc (1-d) (1+d) at shell
        rwa [← et,axial_norm] at shell
      have eq : |t| = c := (measured_axial_height m model bt).symm.trans (hy ▸ ey)
      rw [← hy]
      by_cases nn : 0 ≤ t
      · have tc : t = c := (abs_of_nonneg nn).symm.trans eq
        exact Or.inr (congrArg (fun v => h (axialPoint v)) tc)
      · rw [abs_of_neg (lt_of_not_ge nn)] at eq
        exact Or.inl (congrArg (fun v => h (axialPoint v)) (show t = -c by linarith))
    · rintro (rfl | ry)
      · exact endpoint _ (by change |-c| = c; simp [abs_of_pos pos])
      · obtain rfl : y = h (axialPoint c) := ry
        exact endpoint _ (abs_of_pos pos)
  · intro eq
    have bad : -c = c := congrArg (fun z : R3 => z 1) (h.injective eq)
    linarith

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
