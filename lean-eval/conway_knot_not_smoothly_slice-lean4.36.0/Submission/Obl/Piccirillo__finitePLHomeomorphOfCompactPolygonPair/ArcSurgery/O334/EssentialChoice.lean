
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.ArcData
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Candidates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Ess.AngleClass
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Ess.BoundaryAngle
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Ess.CandidateAngles
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Immersion

noncomputable section

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl


section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
namespace ArcData
variable {Y : Type*} [TopologicalSpace Y] {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}
variable (ad : ArcData d) (hq : Continuous q) (hd : GoodImmersion q ρ d)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.angL_psi_pi, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/EssentialChoice.lean:35-37, lib 73afa41051ce.
theorem angL_psi_pi : ad.angL hq hd (ad.psi Real.pi) = ad.angL hq hd Real.pi := by
  rw [← ad.angX_of_sin_nonneg hq hd (le_of_eq Real.sin_pi.symm),
    ad.angX_of_sin_nonpos hq hd (le_of_eq Real.sin_pi)]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.angL_psi_zero, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/EssentialChoice.lean:39-41, lib 73afa41051ce.
theorem angL_psi_zero : ad.angL hq hd (ad.psi 0) = ad.angL hq hd 0 := by
  rw [← ad.angX_of_sin_nonneg hq hd (le_of_eq Real.sin_zero.symm),
    ad.angX_of_sin_nonpos hq hd (le_of_eq Real.sin_zero)]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.angY_zero, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/EssentialChoice.lean:43-45, lib 73afa41051ce.
theorem angY_zero : ad.angY hq hd 0 = ad.angL hq hd 0 := by
  rw [← ad.angY_two_pi hq hd, ad.angY_of_sin_nonpos hq hd (le_of_eq Real.sin_two_pi), sub_self,
    ad.angL_psi_zero hq hd]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.angY_pi, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/EssentialChoice.lean:47-49, lib 73afa41051ce.
theorem angY_pi : ad.angY hq hd Real.pi = ad.angL hq hd Real.pi := by
  rw [ad.angY_of_sin_nonpos hq hd (le_of_eq Real.sin_pi),
    show 2 * Real.pi - Real.pi = Real.pi by ring, ad.angL_psi_pi hq hd]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.angY_psi_pi, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/EssentialChoice.lean:51-53, lib 73afa41051ce.
theorem angY_psi_pi : ad.angY hq hd (ad.psi Real.pi) = ad.angL hq hd (ad.psi Real.pi) := by
  rw [ad.angY_psi hq hd (le_of_eq Real.sin_pi.symm),
    show 2 * Real.pi - Real.pi = Real.pi by ring, ad.angL_psi_pi hq hd]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.angY_psi_zero, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/EssentialChoice.lean:55-57, lib 73afa41051ce.
theorem angY_psi_zero : ad.angY hq hd (ad.psi 0) = ad.angL hq hd (ad.psi 0) := by
  rw [ad.angY_psi hq hd (le_of_eq Real.sin_zero.symm), sub_zero, ad.angL_two_pi hq hd,
    ad.angL_psi_zero hq hd]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.cls_A_eq_C, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/EssentialChoice.lean:61-91, lib 73afa41051ce.
/-- If `e0X` bounds, the class `A` of the lower semicircle equals the class `C` of the
`β`-side arc. -/
theorem cls_A_eq_C (hX : ¬ Essential q ρ (e0X ad)) {x y : {x : E | ρ x = 0}}
    (h1 : ad.angL hq hd Real.pi = x) (h2 : ad.angL hq hd (2 * Real.pi) = y)
    (h3 : ad.angL hq hd (ad.psi Real.pi) = x) (h4 : ad.angL hq hd (ad.psi 0) = y) :
    angleCls (ad.angL hq hd) Real.pi (2 * Real.pi) h1 h2 =
      angleCls (ad.angL hq hd) (ad.psi Real.pi) (ad.psi 0) h3 h4 := by
  obtain ⟨c, hc⟩ := not_not.mp hX
  have hX1 : ad.angX hq hd Real.pi = x :=
    (ad.angX_of_sin_nonpos hq hd (le_of_eq Real.sin_pi)).trans h1
  have hX2 : ad.angX hq hd (2 * Real.pi) = y :=
    (ad.angX_of_sin_nonpos hq hd (le_of_eq Real.sin_two_pi)).trans h2
  have hX0 : ad.angX hq hd 0 = y :=
    (ad.angX_of_sin_nonpos hq hd (le_of_eq Real.sin_zero)).trans
      ((ad.angL_two_pi hq hd).symm.trans h2)
  calc angleCls (ad.angL hq hd) Real.pi (2 * Real.pi) h1 h2
      = angleCls (ad.angX hq hd) Real.pi (2 * Real.pi) hX1 hX2 := by
        apply angleCls_congr
        intro θ hθ
        rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        exact (ad.angX_of_sin_nonpos hq hd (sin_nonpos_of_mem_Icc_pi hθ)).symm
    _ = angleCls (ad.angX hq hd) Real.pi 0 hX1 hX0 :=
        angleCls_eq_of_extends hq (e0X ad) (ad.bdry_e0X hd) c hc rfl diskExp_two_pi
          hX1 hX2 hX1 hX0
    _ = angleCls (ad.angL hq hd) (ad.psi Real.pi) (ad.psi 0) h3 h4 := by
        apply angleCls_eq_of_comp (ad.angX hq hd) (ad.angL hq hd) id ad.psi Real.pi 0
          continuousOn_id (by rw [uIcc_of_ge Real.pi_pos.le]; exact ad.continuousOn_psi) _
          rfl rfl rfl rfl
        intro θ hθ
        rw [uIcc_of_ge Real.pi_pos.le] at hθ
        exact ad.angX_of_sin_nonneg hq hd (sin_nonneg_of_mem_Icc_zero hθ)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.cls_Y_lower, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/EssentialChoice.lean:93-110, lib 73afa41051ce.
/-- On the lower semicircle, the boundary of `e0Y ∘ eα` runs through the `β`-side arc. -/
theorem cls_Y_lower {x y : {x : E | ρ x = 0}}
    (h1 : ad.angY hq hd Real.pi = x) (h2 : ad.angY hq hd (2 * Real.pi) = y)
    (h3 : ad.angL hq hd (ad.psi Real.pi) = x) (h4 : ad.angL hq hd (ad.psi 0) = y) :
    angleCls (ad.angY hq hd) Real.pi (2 * Real.pi) h1 h2 =
      angleCls (ad.angL hq hd) (ad.psi Real.pi) (ad.psi 0) h3 h4 := by
  have hI : uIcc Real.pi (2 * Real.pi) = Icc Real.pi (2 * Real.pi) :=
    uIcc_of_le (by linarith [Real.pi_pos])
  apply angleCls_eq_of_comp (ad.angY hq hd) (ad.angL hq hd) id
    (fun θ => ad.psi (2 * Real.pi - θ)) Real.pi (2 * Real.pi) continuousOn_id ?_ ?_ rfl rfl
    (congrArg ad.psi (by ring)) (congrArg ad.psi (sub_self _))
  · rw [hI]
    refine ad.continuousOn_psi.comp (continuous_const.sub continuous_id).continuousOn ?_
    intro θ hθ
    exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  · intro θ hθ
    rw [hI] at hθ
    exact ad.angY_of_sin_nonpos hq hd (sin_nonpos_of_mem_Icc_pi hθ)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.cls_Y_psi, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/EssentialChoice.lean:112-125, lib 73afa41051ce.
/-- On the `β`-side arc, the boundary of `e0Y ∘ eα` runs through the lower semicircle. -/
theorem cls_Y_psi {x y : {x : E | ρ x = 0}}
    (h1 : ad.angY hq hd (ad.psi Real.pi) = x) (h2 : ad.angY hq hd (ad.psi 0) = y)
    (h3 : ad.angL hq hd Real.pi = x) (h4 : ad.angL hq hd (2 * Real.pi) = y) :
    angleCls (ad.angY hq hd) (ad.psi Real.pi) (ad.psi 0) h1 h2 =
      angleCls (ad.angL hq hd) Real.pi (2 * Real.pi) h3 h4 := by
  apply angleCls_eq_of_comp (ad.angY hq hd) (ad.angL hq hd) ad.psi (fun s => 2 * Real.pi - s)
    Real.pi 0 ?_ (continuous_const.sub continuous_id).continuousOn ?_ rfl rfl
    (show 2 * Real.pi - Real.pi = Real.pi by ring) (sub_zero _)
  · rw [uIcc_of_ge Real.pi_pos.le]
    exact ad.continuousOn_psi
  · intro s hs
    rw [uIcc_of_ge Real.pi_pos.le] at hs
    exact ad.angY_psi hq hd (sin_nonneg_of_mem_Icc_zero hs)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.cls_Y_loop, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/EssentialChoice.lean:127-135, lib 73afa41051ce.
/-- If `e0Y` bounds, the boundary loop of `e0Y ∘ eα` is trivial. -/
theorem cls_Y_loop (hY : ¬ Essential q ρ (e0Y ad)) {x : {x : E | ρ x = 0}}
    (h1 : ad.angY hq hd 0 = x) (h2 : ad.angY hq hd (2 * Real.pi) = x) :
    angleCls (ad.angY hq hd) 0 (2 * Real.pi) h1 h2 = Path.Homotopic.Quotient.refl x := by
  have hY' : ¬ Essential q ρ ((e0Y ad).comp (ad.eα : C(Disk, Disk))) := by
    rwa [essential_comp_iff ad.eα ad.eα_bdry]
  obtain ⟨c, hc⟩ := not_not.mp hY'
  exact (angleCls_eq_of_extends hq ((e0Y ad).comp (ad.eα : C(Disk, Disk))) (ad.bdry_e0Yα hd) c
    hc rfl diskExp_two_pi h1 h2 h1 h1).trans (angleCls_self _ 0 h1 h1)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.Agree, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/EssentialChoice.lean:139-143, lib 73afa41051ce.
/-- The angle readings of `d ∘ eα` and `e0Y ∘ eα` have the same class along `[a, b]`. -/
def Agree (a b : ℝ) : Prop :=
  ∀ (x y : {x : E | ρ x = 0}) (h1 : ad.angL hq hd a = x) (h2 : ad.angL hq hd b = y)
    (h3 : ad.angY hq hd a = x) (h4 : ad.angY hq hd b = y),
    angleCls (ad.angL hq hd) a b h1 h2 = angleCls (ad.angY hq hd) a b h3 h4

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.agree_trans, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/EssentialChoice.lean:145-150, lib 73afa41051ce.
theorem agree_trans {a b c : ℝ} (hb : ad.angY hq hd b = ad.angL hq hd b)
    (hab : ad.Agree hq hd a b) (hbc : ad.Agree hq hd b c) : ad.Agree hq hd a c := by
  intro x z h1 h2 h3 h4
  rw [← angleCls_trans (ad.angL hq hd) a b c h1 rfl h2,
    ← angleCls_trans (ad.angY hq hd) a b c h3 hb h4, hab x _ h1 rfl h3 hb,
    hbc _ z rfl h2 hb h4]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.agree_symm, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/EssentialChoice.lean:152-155, lib 73afa41051ce.
theorem agree_symm {a b : ℝ} (hab : ad.Agree hq hd a b) : ad.Agree hq hd b a := by
  intro x y h1 h2 h3 h4
  rw [← angleCls_symm (ad.angL hq hd) a b h2 h1, ← angleCls_symm (ad.angY hq hd) a b h4 h3,
    hab y x h2 h1 h4 h3]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.agree_of_Ioo, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/EssentialChoice.lean:157-163, lib 73afa41051ce.
theorem agree_of_Ioo {a b : ℝ} (hab : a < b)
    (h : ∀ θ ∈ Ioo a b, ad.angY hq hd θ = ad.angL hq hd θ) : ad.Agree hq hd a b := by
  have h' : EqOn (ad.angY hq hd) (ad.angL hq hd) (uIcc a b) := by
    rw [uIcc_of_le hab.le, ← closure_Ioo hab.ne]
    exact Set.EqOn.closure h (ad.angY hq hd).continuous (ad.angL hq hd).continuous
  intro x y h1 h2 h3 h4
  exact angleCls_congr _ _ a b (fun θ hθ => (h' hθ).symm) h1 h2 h3 h4

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.agree_pi_two_pi, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/EssentialChoice.lean:165-171, lib 73afa41051ce.
theorem agree_pi_two_pi (hX : ¬ Essential q ρ (e0X ad)) :
    ad.Agree hq hd Real.pi (2 * Real.pi) := by
  intro x y h1 h2 h3 h4
  have e3 : ad.angL hq hd (ad.psi Real.pi) = x := (ad.angL_psi_pi hq hd).trans h1
  have e4 : ad.angL hq hd (ad.psi 0) = y :=
    (ad.angL_psi_zero hq hd).trans ((ad.angL_two_pi hq hd).symm.trans h2)
  rw [ad.cls_A_eq_C hq hd hX h1 h2 e3 e4, ad.cls_Y_lower hq hd h3 h4 e3 e4]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.agree_psi, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/EssentialChoice.lean:173-179, lib 73afa41051ce.
theorem agree_psi (hX : ¬ Essential q ρ (e0X ad)) :
    ad.Agree hq hd (ad.psi Real.pi) (ad.psi 0) := by
  intro x y h1 h2 h3 h4
  have e1 : ad.angL hq hd Real.pi = x := (ad.angL_psi_pi hq hd).symm.trans h1
  have e2 : ad.angL hq hd (2 * Real.pi) = y :=
    (ad.angL_two_pi hq hd).trans ((ad.angL_psi_zero hq hd).symm.trans h2)
  rw [← ad.cls_A_eq_C hq hd hX e1 e2 h1 h2, ad.cls_Y_psi hq hd h3 h4 e1 e2]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.agree_sides, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/EssentialChoice.lean:181-209, lib 73afa41051ce.
/-- The arcs `B` and `D` (the angles of `(0, π)` outside the image of `psi`). The two cases are
the two possible orders of the endpoints `psi 0`, `psi π` of the `β`-side arc. -/
theorem agree_sides (hX : ¬ Essential q ρ (e0X ad)) :
    ad.Agree hq hd 0 (ad.psi Real.pi) ∧ ad.Agree hq hd (ad.psi 0) Real.pi := by
  have hψ := ad.psi_mem_Ioo (s := Real.pi) (le_of_eq Real.sin_pi.symm)
  have hψ0 := ad.psi_mem_Ioo (s := 0) (le_of_eq Real.sin_zero.symm)
  have hAC := ad.agree_psi hq hd hX
  have h0mem : (0 : ℝ) ∈ Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have hπmem : Real.pi ∈ Icc 0 Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
  rcases ad.continuousOn_psi.strictMonoOn_of_injOn_Icc' Real.pi_pos.le ad.injOn_psi with hm | hm
  · have hrange : ∀ s ∈ Icc 0 Real.pi, ad.psi 0 ≤ ad.psi s ∧ ad.psi s ≤ ad.psi Real.pi :=
      fun s hs => ⟨hm.monotoneOn h0mem hs hs.1, hm.monotoneOn hs hπmem hs.2⟩
    have h0 : ad.Agree hq hd 0 (ad.psi 0) :=
      ad.agree_of_Ioo hq hd hψ0.1 (fun θ hθ => ad.angY_of_not_mem hq hd
        ⟨hθ.1, hθ.2.trans hψ0.2⟩ (fun s hs h => by linarith [(hrange s hs).1, hθ.2]))
    have hπ : ad.Agree hq hd (ad.psi Real.pi) Real.pi :=
      ad.agree_of_Ioo hq hd hψ.2 (fun θ hθ => ad.angY_of_not_mem hq hd
        ⟨hψ.1.trans hθ.1, hθ.2⟩ (fun s hs h => by linarith [(hrange s hs).2, hθ.1]))
    exact ⟨ad.agree_trans hq hd (ad.angY_psi_zero hq hd) h0 (ad.agree_symm hq hd hAC),
      ad.agree_trans hq hd (ad.angY_psi_pi hq hd) (ad.agree_symm hq hd hAC) hπ⟩
  · have hrange : ∀ s ∈ Icc 0 Real.pi, ad.psi Real.pi ≤ ad.psi s ∧ ad.psi s ≤ ad.psi 0 :=
      fun s hs => ⟨hm.antitoneOn hs hπmem hs.2, hm.antitoneOn h0mem hs hs.1⟩
    have h0 : ad.Agree hq hd 0 (ad.psi Real.pi) :=
      ad.agree_of_Ioo hq hd hψ.1 (fun θ hθ => ad.angY_of_not_mem hq hd
        ⟨hθ.1, hθ.2.trans hψ.2⟩ (fun s hs h => by linarith [(hrange s hs).1, hθ.2]))
    have hπ : ad.Agree hq hd (ad.psi 0) Real.pi :=
      ad.agree_of_Ioo hq hd hψ0.2 (fun θ hθ => ad.angY_of_not_mem hq hd
        ⟨hψ0.1.trans hθ.1, hθ.2⟩ (fun s hs h => by linarith [(hrange s hs).2, hθ.1]))
    exact ⟨h0, hπ⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.agree_zero_two_pi, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/EssentialChoice.lean:211-217, lib 73afa41051ce.
/-- If `e0X` bounds, the boundaries of `d ∘ eα` and `e0Y ∘ eα` have the same class. -/
theorem agree_zero_two_pi (hX : ¬ Essential q ρ (e0X ad)) :
    ad.Agree hq hd 0 (2 * Real.pi) := by
  obtain ⟨h0, hπ⟩ := ad.agree_sides hq hd hX
  exact ad.agree_trans hq hd (ad.angY_psi_pi hq hd) h0
    (ad.agree_trans hq hd (ad.angY_psi_zero hq hd) (ad.agree_psi hq hd hX)
      (ad.agree_trans hq hd (ad.angY_pi hq hd) hπ (ad.agree_pi_two_pi hq hd hX)))

end ArcData
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.essential_e0X_or_e0Y, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/EssentialChoice.lean:224-237, lib 73afa41051ce.
theorem essential_e0X_or_e0Y (hq : Continuous q) (hd : GoodImmersion q ρ d)
    (ad : ArcData d) : Essential q ρ (e0X ad) ∨ Essential q ρ (e0Y ad) := by
  by_contra h
  rw [not_or] at h
  obtain ⟨hX, hY⟩ := h
  have hloop : angleCls (ad.angL hq hd) 0 (2 * Real.pi) rfl (ad.angL_two_pi hq hd) =
      Path.Homotopic.Quotient.refl (ad.angL hq hd 0) := by
    rw [ad.agree_zero_two_pi hq hd hX _ _ rfl (ad.angL_two_pi hq hd) (ad.angY_zero hq hd)
      ((ad.angY_two_pi hq hd).trans (ad.angY_zero hq hd))]
    exact ad.cls_Y_loop hq hd hY _ _
  have hess : Essential q ρ (d.comp (ad.eα : C(Disk, Disk))) :=
    (essential_comp_iff ad.eα ad.eα_bdry d).mpr hd.2.2.1
  exact not_essential_of_angleCls hq (d.comp (ad.eα : C(Disk, Disk))) (ad.bdry_dα hd) rfl
    (ad.angL_two_pi hq hd) hloop hess

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

end
