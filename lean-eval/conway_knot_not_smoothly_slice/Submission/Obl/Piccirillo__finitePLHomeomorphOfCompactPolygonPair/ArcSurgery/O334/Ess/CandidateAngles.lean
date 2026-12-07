
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.ArcData
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Candidates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.CrosscutCoordinates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Ess.BoundaryAngle
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Essential
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.HalfDisk
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Immersion

noncomputable section

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl


section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
section

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sin_nonpos_of_mem_Icc_pi, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/CandidateAngles.lean:25-30, lib 73afa41051ce.
theorem sin_nonpos_of_mem_Icc_pi {θ : ℝ} (h : θ ∈ Icc Real.pi (2 * Real.pi)) :
    Real.sin θ ≤ 0 := by
  have h1 := Real.sin_two_pi_sub θ
  have h2 : 0 ≤ Real.sin (2 * Real.pi - θ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [h.2]) (by linarith [h.1])
  linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sin_nonneg_of_mem_Icc_zero, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/CandidateAngles.lean:32-33, lib 73afa41051ce.
theorem sin_nonneg_of_mem_Icc_zero {θ : ℝ} (h : θ ∈ Icc 0 Real.pi) : 0 ≤ Real.sin θ :=
  Real.sin_nonneg_of_nonneg_of_le_pi h.1 h.2

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
section
variable {Y : Type*} [TopologicalSpace Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}
namespace ArcData
variable (ad : ArcData d)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.d_eα_eq_d_eβ_of_im_eq_zero, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/CandidateAngles.lean:42-45, lib 73afa41051ce.
theorem d_eα_eq_d_eβ_of_im_eq_zero (z : Disk) (hz : (z : ℂ).im = 0) :
    d (ad.eα z) = d (ad.eβ z) := by
  obtain ⟨t, rfl⟩ := (mem_range_realDiameter_iff z).mpr hz
  rw [ad.eα_diam, ad.eβ_diam, ad.d_αβ]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.norm_eα_symm_eβ, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/CandidateAngles.lean:47-51, lib 73afa41051ce.
theorem norm_eα_symm_eβ (z : Disk) (hz : ‖(z : ℂ)‖ = 1) :
    ‖(ad.eα.symm (ad.eβ z) : ℂ)‖ = 1 := by
  apply (ad.eα_bdry _).mp
  rw [Homeomorph.apply_symm_apply]
  exact (ad.eβ_bdry z).mpr hz

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.im_eα_symm_eβ_pos, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/CandidateAngles.lean:53-59, lib 73afa41051ce.
/-- `D₃` misses `D₁`: in `eα`-coordinates, `eβ` maps the closed upper half disk into the open
upper half disk. -/
theorem im_eα_symm_eβ_pos (z : Disk) (hz : 0 ≤ (z : ℂ).im) :
    0 < (ad.eα.symm (ad.eβ z) : ℂ).im := by
  by_contra h
  rw [not_lt] at h
  exact ad.sides_disjoint (ad.eα.symm (ad.eβ z)) z h hz (ad.eα.apply_symm_apply _)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.psi, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/CandidateAngles.lean:61-62, lib 73afa41051ce.
/-- The angle of `eα⁻¹ (eβ (exp (s i)))`. -/
def psi (s : ℝ) : ℝ := Complex.arg (ad.eα.symm (ad.eβ (diskExp s)) : ℂ)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.diskExp_psi, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/CandidateAngles.lean:64-65, lib 73afa41051ce.
theorem diskExp_psi (s : ℝ) : diskExp (ad.psi s) = ad.eα.symm (ad.eβ (diskExp s)) :=
  diskExp_arg _ (ad.norm_eα_symm_eβ _ (norm_diskExp s))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.eα_diskExp_psi, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/CandidateAngles.lean:67-68, lib 73afa41051ce.
theorem eα_diskExp_psi (s : ℝ) : ad.eα (diskExp (ad.psi s)) = ad.eβ (diskExp s) := by
  rw [diskExp_psi, Homeomorph.apply_symm_apply]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.psi_mem_Ioo, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/CandidateAngles.lean:70-71, lib 73afa41051ce.
theorem psi_mem_Ioo {s : ℝ} (hs : 0 ≤ Real.sin s) : ad.psi s ∈ Ioo 0 Real.pi :=
  arg_mem_Ioo_of_im_pos (ad.im_eα_symm_eβ_pos _ (by rw [diskExp_im]; exact hs))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.continuousOn_psi, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/CandidateAngles.lean:73-83, lib 73afa41051ce.
theorem continuousOn_psi : ContinuousOn ad.psi (Icc 0 Real.pi) := by
  intro s hs
  have hc : Continuous fun s : ℝ => ((ad.eα.symm (ad.eβ (diskExp s)) : Disk) : ℂ) :=
    continuous_subtype_val.comp
      (ad.eα.symm.continuous.comp (ad.eβ.continuous.comp diskExp.continuous))
  have him : 0 < ((ad.eα.symm (ad.eβ (diskExp s)) : Disk) : ℂ).im :=
    ad.im_eα_symm_eβ_pos _ (by rw [diskExp_im]; exact sin_nonneg_of_mem_Icc_zero hs)
  exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg)
    (f := fun s : ℝ => ((ad.eα.symm (ad.eβ (diskExp s)) : Disk) : ℂ))
    (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inr him.ne')))
    hc.continuousWithinAt

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.injOn_psi, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/CandidateAngles.lean:85-94, lib 73afa41051ce.
theorem injOn_psi : InjOn ad.psi (Icc 0 Real.pi) := by
  intro s hs t ht hst
  have h1 : diskExp s = diskExp t := by
    apply ad.eβ.injective
    apply ad.eα.symm.injective
    rw [← diskExp_psi, ← diskExp_psi, hst]
  have h2 : Complex.arg ((diskExp s : Disk) : ℂ) = Complex.arg ((diskExp t : Disk) : ℂ) := by
    rw [h1]
  rwa [arg_diskExp ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩,
    arg_diskExp ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩] at h2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.psi_two_pi_sub, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/CandidateAngles.lean:96-98, lib 73afa41051ce.
theorem psi_two_pi_sub (θ : ℝ) : ad.psi (2 * Real.pi - θ) = ad.psi (-θ) := by
  unfold psi
  rw [diskExp_two_pi_sub]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.e0X_diskExp_of_sin_nonpos, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/CandidateAngles.lean:102-104, lib 73afa41051ce.
theorem e0X_diskExp_of_sin_nonpos {θ : ℝ} (h : Real.sin θ ≤ 0) :
    e0X ad (diskExp θ) = d (ad.eα (diskExp θ)) := by
  rw [e0X_apply, ite_eq_left (by rw [diskExp_im]; exact h)]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.e0X_diskExp_of_sin_nonneg, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/CandidateAngles.lean:106-112, lib 73afa41051ce.
theorem e0X_diskExp_of_sin_nonneg {s : ℝ} (h : 0 ≤ Real.sin s) :
    e0X ad (diskExp s) = d (ad.eα (diskExp (ad.psi s))) := by
  rw [ad.eα_diskExp_psi, e0X_apply]
  split_ifs with h'
  · rw [diskExp_im] at h'
    exact ad.d_eα_eq_d_eβ_of_im_eq_zero _ (by rw [diskExp_im]; linarith)
  · rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.e0Y_eα_diskExp_of_sin_nonpos, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/CandidateAngles.lean:114-117, lib 73afa41051ce.
theorem e0Y_eα_diskExp_of_sin_nonpos {θ : ℝ} (h : Real.sin θ ≤ 0) :
    e0Y ad (ad.eα (diskExp θ)) = d (ad.eα (diskExp (ad.psi (2 * Real.pi - θ)))) := by
  rw [e0Y_apply, Homeomorph.symm_apply_apply, ite_eq_left (by rw [diskExp_im]; exact h),
    diskReflect_diskExp, ad.psi_two_pi_sub, ad.eα_diskExp_psi]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.e0Y_eα_diskExp_psi, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/CandidateAngles.lean:119-123, lib 73afa41051ce.
theorem e0Y_eα_diskExp_psi {s : ℝ} (h : 0 ≤ Real.sin s) :
    e0Y ad (ad.eα (diskExp (ad.psi s))) = d (ad.eα (diskExp (2 * Real.pi - s))) := by
  have hpos := ad.im_eα_symm_eβ_pos (diskExp s) (by rw [diskExp_im]; exact h)
  rw [ad.eα_diskExp_psi, e0Y_apply, ite_eq_right (not_le.mpr hpos), Homeomorph.symm_apply_apply,
    ite_eq_left (by rw [diskExp_im]; exact h), diskReflect_diskExp, diskExp_two_pi_sub]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.e0Y_eα_diskExp_of_not_mem, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/CandidateAngles.lean:125-140, lib 73afa41051ce.
theorem e0Y_eα_diskExp_of_not_mem {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi)
    (hn : ∀ s ∈ Icc 0 Real.pi, ad.psi s ≠ θ) :
    e0Y ad (ad.eα (diskExp θ)) = d (ad.eα (diskExp θ)) := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  rw [e0Y_apply, Homeomorph.symm_apply_apply,
    ite_eq_right (by rw [diskExp_im]; exact not_le.mpr hsin)]
  rw [ite_eq_right]
  intro hw
  have hnw : ‖((ad.eβ.symm (ad.eα (diskExp θ)) : Disk) : ℂ)‖ = 1 := by
    apply (ad.eβ_bdry _).mp
    rw [Homeomorph.apply_symm_apply]
    exact (ad.eα_bdry _).mpr (norm_diskExp θ)
  apply hn _ (arg_mem_Icc_of_im_nonneg hw)
  unfold psi
  rw [diskExp_arg _ hnw, Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]
  exact arg_diskExp ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.bdry_dα, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/CandidateAngles.lean:144-146, lib 73afa41051ce.
theorem bdry_dα (hd : GoodImmersion q ρ d) :
    ∀ z : Disk, ‖(z : ℂ)‖ = 1 → ρ (q ((d.comp (ad.eα : C(Disk, Disk))) z)) = 0 :=
  fun z hz => (hd.2.1 _).mpr ((ad.eα_bdry z).mpr hz)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.bdry_e0X, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/CandidateAngles.lean:148-154, lib 73afa41051ce.
theorem bdry_e0X (hd : GoodImmersion q ρ d) :
    ∀ z : Disk, ‖(z : ℂ)‖ = 1 → ρ (q (e0X ad z)) = 0 := by
  intro z hz
  rw [e0X_apply]
  split_ifs
  · exact (hd.2.1 _).mpr ((ad.eα_bdry z).mpr hz)
  · exact (hd.2.1 _).mpr ((ad.eβ_bdry z).mpr hz)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.bdry_e0Y, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/CandidateAngles.lean:156-167, lib 73afa41051ce.
theorem bdry_e0Y (hd : GoodImmersion q ρ d) :
    ∀ w : Disk, ‖(w : ℂ)‖ = 1 → ρ (q (e0Y ad w)) = 0 := by
  intro w hw
  have hα : ‖(ad.eα.symm w : ℂ)‖ = 1 :=
    (ad.eα_bdry _).mp (by rw [Homeomorph.apply_symm_apply]; exact hw)
  have hβ : ‖(ad.eβ.symm w : ℂ)‖ = 1 :=
    (ad.eβ_bdry _).mp (by rw [Homeomorph.apply_symm_apply]; exact hw)
  rw [e0Y_apply]
  split_ifs
  · exact (hd.2.1 _).mpr ((ad.eβ_bdry _).mpr (by rw [diskReflect_norm]; exact hα))
  · exact (hd.2.1 _).mpr ((ad.eα_bdry _).mpr (by rw [diskReflect_norm]; exact hβ))
  · exact (hd.2.1 _).mpr hw

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.bdry_e0Yα, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/CandidateAngles.lean:169-171, lib 73afa41051ce.
theorem bdry_e0Yα (hd : GoodImmersion q ρ d) :
    ∀ z : Disk, ‖(z : ℂ)‖ = 1 → ρ (q (((e0Y ad).comp (ad.eα : C(Disk, Disk))) z)) = 0 :=
  fun z hz => ad.bdry_e0Y hd _ ((ad.eα_bdry z).mpr hz)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.angL, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/CandidateAngles.lean:173-175, lib 73afa41051ce.
/-- The boundary of `d ∘ eα` along the angle. -/
def angL (hq : Continuous q) (hd : GoodImmersion q ρ d) : C(ℝ, {x : E | ρ x = 0}) :=
  angleMap hq (d.comp (ad.eα : C(Disk, Disk))) (ad.bdry_dα hd)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.angX, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/CandidateAngles.lean:177-179, lib 73afa41051ce.
/-- The boundary of `e0X` along the angle. -/
def angX (hq : Continuous q) (hd : GoodImmersion q ρ d) : C(ℝ, {x : E | ρ x = 0}) :=
  angleMap hq (e0X ad) (ad.bdry_e0X hd)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.angY, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/CandidateAngles.lean:181-183, lib 73afa41051ce.
/-- The boundary of `e0Y ∘ eα` along the angle. -/
def angY (hq : Continuous q) (hd : GoodImmersion q ρ d) : C(ℝ, {x : E | ρ x = 0}) :=
  angleMap hq ((e0Y ad).comp (ad.eα : C(Disk, Disk))) (ad.bdry_e0Yα hd)

end ArcData
end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
section
variable {Y : Type*} [TopologicalSpace Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}
namespace ArcData
variable (ad : ArcData d)
variable (hq : Continuous q) (hd : GoodImmersion q ρ d)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.angL_two_pi, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/CandidateAngles.lean:194-195, lib 73afa41051ce.
theorem angL_two_pi : ad.angL hq hd (2 * Real.pi) = ad.angL hq hd 0 :=
  Subtype.ext (congrArg (fun z => q (d (ad.eα z))) diskExp_two_pi)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.angY_two_pi, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/CandidateAngles.lean:197-198, lib 73afa41051ce.
theorem angY_two_pi : ad.angY hq hd (2 * Real.pi) = ad.angY hq hd 0 :=
  Subtype.ext (congrArg (fun z => q (e0Y ad (ad.eα z))) diskExp_two_pi)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.angX_of_sin_nonpos, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/CandidateAngles.lean:200-202, lib 73afa41051ce.
theorem angX_of_sin_nonpos {θ : ℝ} (h : Real.sin θ ≤ 0) :
    ad.angX hq hd θ = ad.angL hq hd θ :=
  Subtype.ext (congrArg q (ad.e0X_diskExp_of_sin_nonpos h))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.angX_of_sin_nonneg, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/CandidateAngles.lean:204-206, lib 73afa41051ce.
theorem angX_of_sin_nonneg {s : ℝ} (h : 0 ≤ Real.sin s) :
    ad.angX hq hd s = ad.angL hq hd (ad.psi s) :=
  Subtype.ext (congrArg q (ad.e0X_diskExp_of_sin_nonneg h))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.angY_of_sin_nonpos, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/CandidateAngles.lean:208-210, lib 73afa41051ce.
theorem angY_of_sin_nonpos {θ : ℝ} (h : Real.sin θ ≤ 0) :
    ad.angY hq hd θ = ad.angL hq hd (ad.psi (2 * Real.pi - θ)) :=
  Subtype.ext (congrArg q (ad.e0Y_eα_diskExp_of_sin_nonpos h))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.angY_psi, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/CandidateAngles.lean:212-214, lib 73afa41051ce.
theorem angY_psi {s : ℝ} (h : 0 ≤ Real.sin s) :
    ad.angY hq hd (ad.psi s) = ad.angL hq hd (2 * Real.pi - s) :=
  Subtype.ext (congrArg q (ad.e0Y_eα_diskExp_psi h))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.angY_of_not_mem, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/CandidateAngles.lean:216-218, lib 73afa41051ce.
theorem angY_of_not_mem {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi)
    (hn : ∀ s ∈ Icc 0 Real.pi, ad.psi s ≠ θ) : ad.angY hq hd θ = ad.angL hq hd θ :=
  Subtype.ext (congrArg q (ad.e0Y_eα_diskExp_of_not_mem hθ hn))

end ArcData
end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

end
