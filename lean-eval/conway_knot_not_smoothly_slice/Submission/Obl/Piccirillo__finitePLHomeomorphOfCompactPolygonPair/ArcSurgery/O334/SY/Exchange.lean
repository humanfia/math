
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.ArcData
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Candidates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.CrosscutCoordinates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.HalfDisk
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Transfer

noncomputable section

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl


section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y] {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.yExch, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:21-25, lib 73afa41051ce.
/-- The exchange of the two outer pieces. -/
noncomputable def yExch (ad : ArcData d) (z : Disk) : Disk :=
  if (ad.eα.symm z : ℂ).im ≤ 0 then ad.eβ (diskReflect (ad.eα.symm z))
  else if 0 ≤ (ad.eβ.symm z : ℂ).im then ad.eα (diskReflect (ad.eβ.symm z))
  else z

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.yExch₁, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:27-29, lib 73afa41051ce.
/-- The exchange on `D₁`, as a homeomorphism of the disk. -/
noncomputable def yExch₁ (ad : ArcData d) : Disk ≃ₜ Disk :=
  ad.eα.symm.trans (diskReflect.trans ad.eβ)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.yExch₃, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:31-33, lib 73afa41051ce.
/-- The exchange on `D₃`, as a homeomorphism of the disk. -/
noncomputable def yExch₃ (ad : ArcData d) : Disk ≃ₜ Disk :=
  ad.eβ.symm.trans (diskReflect.trans ad.eα)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.yExch₁_apply, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:35-36, lib 73afa41051ce.
theorem yExch₁_apply (ad : ArcData d) (z : Disk) :
    yExch₁ ad z = ad.eβ (diskReflect (ad.eα.symm z)) := rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.yExch₃_apply, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:38-39, lib 73afa41051ce.
theorem yExch₃_apply (ad : ArcData d) (z : Disk) :
    yExch₃ ad z = ad.eα (diskReflect (ad.eβ.symm z)) := rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.yD₁, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:41-42, lib 73afa41051ce.
/-- The open outer piece `D₁°`. -/
def yD₁ (ad : ArcData d) : Set Disk := {z | (ad.eα.symm z : ℂ).im < 0}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.yD₃, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:44-45, lib 73afa41051ce.
/-- The open outer piece `D₃°`. -/
def yD₃ (ad : ArcData d) : Set Disk := {z | 0 < (ad.eβ.symm z : ℂ).im}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.yD₂, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:47-49, lib 73afa41051ce.
/-- The open middle piece `D₂°`. -/
def yD₂ (ad : ArcData d) : Set Disk :=
  {z | 0 < (ad.eα.symm z : ℂ).im ∧ (ad.eβ.symm z : ℂ).im < 0}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.mem_yD₁, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:51-52, lib 73afa41051ce.
theorem mem_yD₁ (ad : ArcData d) (z : Disk) :
    z ∈ yD₁ ad ↔ (ad.eα.symm z : ℂ).im < 0 := Iff.rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.mem_yD₃, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:54-55, lib 73afa41051ce.
theorem mem_yD₃ (ad : ArcData d) (z : Disk) :
    z ∈ yD₃ ad ↔ 0 < (ad.eβ.symm z : ℂ).im := Iff.rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.mem_yD₂, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:57-58, lib 73afa41051ce.
theorem mem_yD₂ (ad : ArcData d) (z : Disk) :
    z ∈ yD₂ ad ↔ 0 < (ad.eα.symm z : ℂ).im ∧ (ad.eβ.symm z : ℂ).im < 0 := Iff.rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_continuous_im_eα_symm, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:60-62, lib 73afa41051ce.
theorem sy_continuous_im_eα_symm (ad : ArcData d) :
    Continuous fun z : Disk => (ad.eα.symm z : ℂ).im :=
  Complex.continuous_im.comp (continuous_subtype_val.comp ad.eα.symm.continuous)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_continuous_im_eβ_symm, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:64-66, lib 73afa41051ce.
theorem sy_continuous_im_eβ_symm (ad : ArcData d) :
    Continuous fun z : Disk => (ad.eβ.symm z : ℂ).im :=
  Complex.continuous_im.comp (continuous_subtype_val.comp ad.eβ.symm.continuous)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.isOpen_yD₁, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:68-69, lib 73afa41051ce.
theorem isOpen_yD₁ (ad : ArcData d) : IsOpen (yD₁ ad) :=
  isOpen_lt (sy_continuous_im_eα_symm ad) continuous_const

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.isOpen_yD₃, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:71-72, lib 73afa41051ce.
theorem isOpen_yD₃ (ad : ArcData d) : IsOpen (yD₃ ad) :=
  isOpen_lt continuous_const (sy_continuous_im_eβ_symm ad)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.isOpen_yD₂, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:74-76, lib 73afa41051ce.
theorem isOpen_yD₂ (ad : ArcData d) : IsOpen (yD₂ ad) :=
  (isOpen_lt (continuous_const : Continuous (fun _ : Disk => (0 : ℝ))) (sy_continuous_im_eα_symm ad)).inter
    (isOpen_lt (sy_continuous_im_eβ_symm ad) (continuous_const : Continuous (fun _ : Disk => (0 : ℝ))))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_eα_symm_im_pos, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:78-83, lib 73afa41051ce.
/-- `D₃` misses `D₁`. -/
theorem sy_eα_symm_im_pos (ad : ArcData d) {z : Disk} (hz : 0 ≤ (ad.eβ.symm z : ℂ).im) :
    0 < (ad.eα.symm z : ℂ).im := by
  by_contra h
  exact ad.sides_disjoint _ _ (not_lt.mp h) hz
    (by rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply])

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_diskReflect_eq_self, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:91-96, lib 73afa41051ce.
theorem sy_diskReflect_eq_self {z : Disk} (h : (z : ℂ).im = 0) : diskReflect z = z := by
  apply Subtype.ext
  apply Complex.ext
  · rfl
  · change -(z : ℂ).im = (z : ℂ).im
    rw [h, neg_zero]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_mem_range_α_iff, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:98-105, lib 73afa41051ce.
theorem sy_mem_range_α_iff (ad : ArcData d) (z : Disk) :
    z ∈ range ad.α ↔ (ad.eα.symm z : ℂ).im = 0 := by
  rw [← mem_range_realDiameter_iff]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, by rw [← ad.eα_diam t, Homeomorph.symm_apply_apply]⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, by rw [← ad.eα_diam t, ht, Homeomorph.apply_symm_apply]⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_mem_range_β_iff, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:107-114, lib 73afa41051ce.
theorem sy_mem_range_β_iff (ad : ArcData d) (z : Disk) :
    z ∈ range ad.β ↔ (ad.eβ.symm z : ℂ).im = 0 := by
  rw [← mem_range_realDiameter_iff]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, by rw [← ad.eβ_diam t, Homeomorph.symm_apply_apply]⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, by rw [← ad.eβ_diam t, ht, Homeomorph.apply_symm_apply]⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.yExch_of_le, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:116-118, lib 73afa41051ce.
theorem yExch_of_le (ad : ArcData d) {z : Disk} (hz : (ad.eα.symm z : ℂ).im ≤ 0) :
    yExch ad z = yExch₁ ad z := by
  rw [yExch, ite_eq_left hz, yExch₁_apply]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.yExch_of_ge, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:120-122, lib 73afa41051ce.
theorem yExch_of_ge (ad : ArcData d) {z : Disk} (hz : 0 ≤ (ad.eβ.symm z : ℂ).im) :
    yExch ad z = yExch₃ ad z := by
  rw [yExch, ite_eq_right (not_le.mpr (sy_eα_symm_im_pos ad hz)), ite_eq_left hz, yExch₃_apply]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.yExch_of_mem_yD₂, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:124-126, lib 73afa41051ce.
theorem yExch_of_mem_yD₂ (ad : ArcData d) {z : Disk} (hz : z ∈ yD₂ ad) : yExch ad z = z := by
  rw [mem_yD₂] at hz
  rw [yExch, ite_eq_right (not_le.mpr hz.1), ite_eq_right (not_le.mpr hz.2)]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_e0Y_eq, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:128-131, lib 73afa41051ce.
/-- Candidate `Y` before rounding is `d` precomposed with the exchange. -/
theorem sy_e0Y_eq (ad : ArcData d) (z : Disk) : e0Y ad z = d (yExch ad z) := by
  rw [e0Y_apply, yExch]
  split_ifs <;> rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.eβ_symm_yExch_im, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:133-135, lib 73afa41051ce.
theorem eβ_symm_yExch_im (ad : ArcData d) {z : Disk} (hz : (ad.eα.symm z : ℂ).im ≤ 0) :
    (ad.eβ.symm (yExch ad z) : ℂ).im = -(ad.eα.symm z : ℂ).im := by
  rw [yExch_of_le ad hz, yExch₁_apply, Homeomorph.symm_apply_apply, diskReflect_im]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.eα_symm_yExch_im, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:137-139, lib 73afa41051ce.
theorem eα_symm_yExch_im (ad : ArcData d) {z : Disk} (hz : 0 ≤ (ad.eβ.symm z : ℂ).im) :
    (ad.eα.symm (yExch ad z) : ℂ).im = -(ad.eβ.symm z : ℂ).im := by
  rw [yExch_of_ge ad hz, yExch₃_apply, Homeomorph.symm_apply_apply, diskReflect_im]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.yExch_yExch, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:141-153, lib 73afa41051ce.
theorem yExch_yExch (ad : ArcData d) (z : Disk) : yExch ad (yExch ad z) = z := by
  by_cases h₁ : (ad.eα.symm z : ℂ).im ≤ 0
  · have h : 0 ≤ (ad.eβ.symm (yExch ad z) : ℂ).im := by
      rw [eβ_symm_yExch_im ad h₁]; linarith
    rw [yExch_of_ge ad h, yExch_of_le ad h₁, yExch₃_apply, yExch₁_apply,
      Homeomorph.symm_apply_apply, diskReflect_involutive, Homeomorph.apply_symm_apply]
  · by_cases h₃ : 0 ≤ (ad.eβ.symm z : ℂ).im
    · have h : (ad.eα.symm (yExch ad z) : ℂ).im ≤ 0 := by
        rw [eα_symm_yExch_im ad h₃]; linarith
      rw [yExch_of_le ad h, yExch_of_ge ad h₃, yExch₁_apply, yExch₃_apply,
        Homeomorph.symm_apply_apply, diskReflect_involutive, Homeomorph.apply_symm_apply]
    · have h₂ : z ∈ yD₂ ad := ⟨not_le.mp h₁, not_le.mp h₃⟩
      rw [yExch_of_mem_yD₂ ad h₂, yExch_of_mem_yD₂ ad h₂]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.yExch_injective, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:155-156, lib 73afa41051ce.
theorem yExch_injective (ad : ArcData d) : Function.Injective (yExch ad) :=
  Function.LeftInverse.injective (yExch_yExch ad)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.yExch_α, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:158-161, lib 73afa41051ce.
theorem yExch_α (ad : ArcData d) (t : unitInterval) : yExch ad (ad.α t) = ad.β t := by
  have h : (ad.eα.symm (ad.α t) : ℂ).im = 0 := (sy_mem_range_α_iff ad _).mp ⟨t, rfl⟩
  rw [yExch_of_le ad h.le, yExch₁_apply, sy_diskReflect_eq_self h, ← ad.eα_diam t,
    Homeomorph.symm_apply_apply, ad.eβ_diam]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.yExch_β, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:163-166, lib 73afa41051ce.
theorem yExch_β (ad : ArcData d) (t : unitInterval) : yExch ad (ad.β t) = ad.α t := by
  have h : (ad.eβ.symm (ad.β t) : ℂ).im = 0 := (sy_mem_range_β_iff ad _).mp ⟨t, rfl⟩
  rw [yExch_of_ge ad h.ge, yExch₃_apply, sy_diskReflect_eq_self h, ← ad.eβ_diam t,
    Homeomorph.symm_apply_apply, ad.eα_diam]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.yExch_mem_αβ_iff, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:168-176, lib 73afa41051ce.
theorem yExch_mem_αβ_iff (ad : ArcData d) (z : Disk) :
    yExch ad z ∈ range ad.α ∪ range ad.β ↔ z ∈ range ad.α ∪ range ad.β := by
  constructor
  · rintro (⟨t, ht⟩ | ⟨t, ht⟩)
    · exact Or.inr ⟨t, by rw [← yExch_α ad t, ht, yExch_yExch]⟩
    · exact Or.inl ⟨t, by rw [← yExch_β ad t, ht, yExch_yExch]⟩
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact Or.inr ⟨t, (yExch_α ad t).symm⟩
    · exact Or.inl ⟨t, (yExch_β ad t).symm⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_norm_eα_symm, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:178-182, lib 73afa41051ce.
theorem sy_norm_eα_symm (ad : ArcData d) (z : Disk) :
    ‖(ad.eα.symm z : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1 := by
  have h := ad.eα_bdry (ad.eα.symm z)
  rw [Homeomorph.apply_symm_apply] at h
  exact h.symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_norm_eβ_symm, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:184-188, lib 73afa41051ce.
theorem sy_norm_eβ_symm (ad : ArcData d) (z : Disk) :
    ‖(ad.eβ.symm z : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1 := by
  have h := ad.eβ_bdry (ad.eβ.symm z)
  rw [Homeomorph.apply_symm_apply] at h
  exact h.symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.norm_yExch₁, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:190-192, lib 73afa41051ce.
theorem norm_yExch₁ (ad : ArcData d) (z : Disk) :
    ‖(yExch₁ ad z : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1 := by
  rw [yExch₁_apply, ad.eβ_bdry, diskReflect_norm, sy_norm_eα_symm]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.norm_yExch₃, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:194-196, lib 73afa41051ce.
theorem norm_yExch₃ (ad : ArcData d) (z : Disk) :
    ‖(yExch₃ ad z : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1 := by
  rw [yExch₃_apply, ad.eα_bdry, diskReflect_norm, sy_norm_eβ_symm]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.norm_yExch, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:198-204, lib 73afa41051ce.
theorem norm_yExch (ad : ArcData d) (z : Disk) :
    ‖(yExch ad z : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1 := by
  by_cases h₁ : (ad.eα.symm z : ℂ).im ≤ 0
  · rw [yExch_of_le ad h₁, norm_yExch₁]
  · by_cases h₃ : 0 ≤ (ad.eβ.symm z : ℂ).im
    · rw [yExch_of_ge ad h₃, norm_yExch₃]
    · rw [yExch_of_mem_yD₂ ad ⟨not_le.mp h₁, not_le.mp h₃⟩]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_mem_pieces, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:206-215, lib 73afa41051ce.
/-- The disk is the union of the three open pieces and the two arcs. -/
theorem sy_mem_pieces (ad : ArcData d) (z : Disk) :
    z ∈ yD₁ ad ∨ z ∈ range ad.α ∨ z ∈ yD₂ ad ∨ z ∈ range ad.β ∨ z ∈ yD₃ ad := by
  rcases lt_trichotomy (ad.eα.symm z : ℂ).im 0 with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ((sy_mem_range_α_iff ad z).mpr h))
  · rcases lt_trichotomy (ad.eβ.symm z : ℂ).im 0 with h' | h' | h'
    · exact Or.inr (Or.inr (Or.inl ⟨h, h'⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((sy_mem_range_β_iff ad z).mpr h'))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h')))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_mem_pieces_of_not_mem, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:217-224, lib 73afa41051ce.
theorem sy_mem_pieces_of_not_mem (ad : ArcData d) {z : Disk}
    (hz : z ∉ range ad.α ∪ range ad.β) : z ∈ yD₁ ad ∨ z ∈ yD₂ ad ∨ z ∈ yD₃ ad := by
  rcases sy_mem_pieces ad z with h | h | h | h | h
  · exact Or.inl h
  · exact absurd (Or.inl h) hz
  · exact Or.inr (Or.inl h)
  · exact absurd (Or.inr h) hz
  · exact Or.inr (Or.inr h)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.continuousAt_yExch, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:226-237, lib 73afa41051ce.
theorem continuousAt_yExch (ad : ArcData d) {z : Disk} (hz : z ∉ range ad.α ∪ range ad.β) :
    ContinuousAt (yExch ad) z := by
  rcases sy_mem_pieces_of_not_mem ad hz with h | h | h
  · exact (yExch₁ ad).continuous.continuousAt.congr
      (Filter.eventually_of_mem ((isOpen_yD₁ ad).mem_nhds h)
        fun u hu => (yExch_of_le ad (le_of_lt ((mem_yD₁ ad u).mp hu))).symm)
  · exact continuousAt_id.congr
      (Filter.eventually_of_mem ((isOpen_yD₂ ad).mem_nhds h)
        fun u hu => (yExch_of_mem_yD₂ ad hu).symm)
  · exact (yExch₃ ad).continuous.continuousAt.congr
      (Filter.eventually_of_mem ((isOpen_yD₃ ad).mem_nhds h)
        fun u hu => (yExch_of_ge ad (le_of_lt ((mem_yD₃ ad u).mp hu))).symm)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.continuousOn_yExch, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:239-241, lib 73afa41051ce.
theorem continuousOn_yExch (ad : ArcData d) :
    ContinuousOn (yExch ad) (range ad.α ∪ range ad.β)ᶜ :=
  fun _ hz => (continuousAt_yExch ad hz).continuousWithinAt

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_localReparam_homeomorph, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:243-247, lib 73afa41051ce.
theorem sy_localReparam_homeomorph (h : Disk ≃ₜ Disk)
    (hn : ∀ z, ‖(h z : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1) {Ω : Set Disk} (hΩ : IsOpen Ω) :
    LocalReparam h Ω :=
  ⟨hΩ, h.continuous.continuousOn, h.injective.injOn, fun U _ hU => h.isOpenMap U hU,
    fun z _ => hn z⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_exists_localReparam, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Exchange.lean:249-265, lib 73afa41051ce.
/-- Off `α ∪ β` the exchange is, near each point, a local reparametrization. -/
theorem sy_exists_localReparam (ad : ArcData d) {z : Disk}
    (hz : z ∉ range ad.α ∪ range ad.β) {G : Set Disk} (hG : IsOpen G) (hzG : z ∈ G) :
    ∃ (σ : Disk → Disk) (Ω : Set Disk), LocalReparam σ Ω ∧ z ∈ Ω ∧ Ω ⊆ G ∧
      ∀ u ∈ Ω, σ u = yExch ad u := by
  rcases sy_mem_pieces_of_not_mem ad hz with h | h | h
  · exact ⟨yExch₁ ad, G ∩ yD₁ ad,
      sy_localReparam_homeomorph _ (norm_yExch₁ ad) (hG.inter (isOpen_yD₁ ad)), ⟨hzG, h⟩,
      inter_subset_left,
      fun u hu => (yExch_of_le ad (le_of_lt ((mem_yD₁ ad u).mp hu.2))).symm⟩
  · exact ⟨Homeomorph.refl Disk, G ∩ yD₂ ad,
      sy_localReparam_homeomorph _ (fun _ => Iff.rfl) (hG.inter (isOpen_yD₂ ad)), ⟨hzG, h⟩,
      inter_subset_left, fun u hu => (yExch_of_mem_yD₂ ad hu.2).symm⟩
  · exact ⟨yExch₃ ad, G ∩ yD₃ ad,
      sy_localReparam_homeomorph _ (norm_yExch₃ ad) (hG.inter (isOpen_yD₃ ad)), ⟨hzG, h⟩,
      inter_subset_left,
      fun u hu => (yExch_of_ge ad (le_of_lt ((mem_yD₃ ad u).mp hu.2))).symm⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

end
