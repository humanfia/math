
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.ArcData
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Candidates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.CrosscutCoordinates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.RoundModel
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Transfer
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.TubeData

noncomputable section

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl


section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.SX
open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.one_mul_one_real, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:22-22, lib 73afa41051ce.
theorem one_mul_one_real : (1 : ℝ) * 1 = 1 := one_mul 1

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.SX
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.SX
open Set Topology
section General
variable {Y : Type*} [TopologicalSpace Y]
variable {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.sigX, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:29-31, lib 73afa41051ce.
/-- The piecewise parametrization of `D₁ ∪ D₃` underlying `e0X`. -/
noncomputable def sigX (ad : ArcData d) (z : Disk) : Disk :=
  if (z : ℂ).im ≤ 0 then ad.eα z else ad.eβ z

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.sigX_of_nonpos, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:33-34, lib 73afa41051ce.
theorem sigX_of_nonpos (ad : ArcData d) {z : Disk} (hz : (z : ℂ).im ≤ 0) :
    sigX ad z = ad.eα z := ite_eq_left hz

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.sigX_of_pos, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:36-37, lib 73afa41051ce.
theorem sigX_of_pos (ad : ArcData d) {z : Disk} (hz : 0 < (z : ℂ).im) :
    sigX ad z = ad.eβ z := ite_eq_right (not_le.mpr hz)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.e0X_eq_sigX, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:39-41, lib 73afa41051ce.
theorem e0X_eq_sigX (ad : ArcData d) (z : Disk) : e0X ad z = d (sigX ad z) := by
  rw [e0X_apply, sigX]
  split_ifs <;> rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.e0X_of_nonpos, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:43-45, lib 73afa41051ce.
theorem e0X_of_nonpos (ad : ArcData d) {z : Disk} (hz : (z : ℂ).im ≤ 0) :
    e0X ad z = d (ad.eα z) := by
  rw [e0X_apply, ite_eq_left hz]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.e0X_of_pos, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:47-49, lib 73afa41051ce.
theorem e0X_of_pos (ad : ArcData d) {z : Disk} (hz : 0 < (z : ℂ).im) :
    e0X ad z = d (ad.eβ z) := by
  rw [e0X_apply, ite_eq_right (not_le.mpr hz)]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.sigX_injective, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:51-61, lib 73afa41051ce.
theorem sigX_injective (ad : ArcData d) : Function.Injective (sigX ad) := by
  intro z w h
  rcases le_or_gt (z : ℂ).im 0 with hz | hz <;> rcases le_or_gt (w : ℂ).im 0 with hw | hw
  · rw [sigX_of_nonpos ad hz, sigX_of_nonpos ad hw] at h
    exact ad.eα.injective h
  · rw [sigX_of_nonpos ad hz, sigX_of_pos ad hw] at h
    exact absurd h (ad.sides_disjoint z w hz hw.le)
  · rw [sigX_of_pos ad hz, sigX_of_nonpos ad hw] at h
    exact absurd h.symm (ad.sides_disjoint w z hw hz.le)
  · rw [sigX_of_pos ad hz, sigX_of_pos ad hw] at h
    exact ad.eβ.injective h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.norm_sigX, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:63-68, lib 73afa41051ce.
theorem norm_sigX (ad : ArcData d) (z : Disk) :
    ‖(sigX ad z : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1 := by
  rw [sigX]
  split_ifs
  · exact ad.eα_bdry z
  · exact ad.eβ_bdry z

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.im_pos_of_collision_D₃, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:70-84, lib 73afa41051ce.
/-- A double point of `d` with both parameters in the closed side `D₃` has both parameters in
the open side `eβ '' {0 < im}`: a parameter on `β` only pairs with `α`, which misses `D₃`. -/
theorem im_pos_of_collision_D₃ (ad : ArcData d) {z w : Disk} (hz : 0 ≤ (z : ℂ).im)
    (hw : 0 ≤ (w : ℂ).im) (hne : ad.eβ z ≠ ad.eβ w) (h : d (ad.eβ z) = d (ad.eβ w)) :
    0 < (z : ℂ).im := by
  rcases hz.lt_or_eq with hz | hz
  · exact hz
  · exfalso
    obtain ⟨t, ht⟩ := (mem_range_realDiameter_iff z).mpr hz.symm
    have hβ : ad.eβ z = ad.β t := by rw [← ht, ad.eβ_diam]
    rw [hβ, ← ad.d_αβ] at h
    rcases ad.partner t _ h with h' | h'
    · exact ad.away w hw t h'
    · rw [hβ] at hne
      exact hne h'.symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.localReparam_homeomorph, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:86-94, lib 73afa41051ce.
/-- Homeomorphisms of the disk preserving the boundary circle are local reparametrizations. -/
theorem localReparam_homeomorph (h : Disk ≃ₜ Disk)
    (hb : ∀ z : Disk, ‖(h z : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1) {Ω : Set Disk} (hΩ : IsOpen Ω) :
    LocalReparam h Ω where
  isOpen := hΩ
  continuousOn := h.continuous.continuousOn
  injOn := h.injective.injOn
  isOpen_image := fun U _ hU => h.isOpenMap U hU
  norm_iff := fun z _ => hb z

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.isOpen_im_neg, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:96-97, lib 73afa41051ce.
theorem isOpen_im_neg : IsOpen {z : Disk | (z : ℂ).im < 0} :=
  isOpen_lt (Complex.continuous_im.comp continuous_subtype_val) continuous_const

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.isOpen_im_pos, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:99-100, lib 73afa41051ce.
theorem isOpen_im_pos : IsOpen {z : Disk | 0 < (z : ℂ).im} :=
  isOpen_lt continuous_const (Complex.continuous_im.comp continuous_subtype_val)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.isClosed_im_nonneg, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:102-103, lib 73afa41051ce.
theorem isClosed_im_nonneg : IsClosed {z : Disk | 0 ≤ (z : ℂ).im} :=
  isClosed_le continuous_const (Complex.continuous_im.comp continuous_subtype_val)

end General
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.SX
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.SX
open Set Topology
section Tube
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.roundBox, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:112-114, lib 73afa41051ce.
/-- The compact part of the box where the rounding may move points. -/
def roundBox (L ε : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Icc 0 L ×ˢ (Icc (-(2 * ε)) (2 * ε) ×ˢ Icc (-(2 * ε)) (2 * ε))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.isCompact_roundBox, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:116-117, lib 73afa41051ce.
theorem isCompact_roundBox (L ε : ℝ) : IsCompact (roundBox L ε) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.roundBox_subset, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:119-122, lib 73afa41051ce.
theorem roundBox_subset {L r ε : ℝ} (hεr : 4 * ε < r) (hε : 0 < ε) :
    roundBox L ε ⊆ tubeBox L r := by
  rintro ⟨a, b, c⟩ ⟨⟨ha0, haL⟩, ⟨hb0, hb1⟩, ⟨hc0, hc1⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end Tube
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.SX
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.SX
open Set Topology
section Tube
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}
variable (ad : ArcData d) (T : TubeData q ρ d ad)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.mem_tubeBox_symm, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:126-128, lib 73afa41051ce.
theorem mem_tubeBox_symm {y : Y} (hy : y ∈ T.τ.target) : T.τ.symm y ∈ tubeBox T.L T.r := by
  rw [← T.source_eq]
  exact T.τ.map_target hy

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.mem_source_of_mem_tubeBox, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:130-133, lib 73afa41051ce.
theorem mem_source_of_mem_tubeBox {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeBox T.L T.r) :
    p ∈ T.τ.source := by
  rw [T.source_eq]
  exact hp

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.isClosed_image_roundBox, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:135-139, lib 73afa41051ce.
theorem isClosed_image_roundBox {ε : ℝ} (hε : 0 < ε) (hεr : 4 * ε < T.r) :
    IsClosed (T.τ '' roundBox T.L ε) :=
  ((isCompact_roundBox T.L ε).image_of_continuousOn (T.τ.continuousOn.mono
    (fun _ hp => mem_source_of_mem_tubeBox ad T
      (roundBox_subset hεr hε hp)))).isClosed

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.seamX, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:141-142, lib 73afa41051ce.
/-- The parameters where `e0X` enters the tube. -/
def seamX : Set Disk := (e0X ad) ⁻¹' T.τ.target

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.seamK, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:144-145, lib 73afa41051ce.
/-- The parameters where `e0X` enters the compact part of the tube moved by rounding. -/
def seamK (ε : ℝ) : Set Disk := (e0X ad) ⁻¹' (T.τ '' roundBox T.L ε)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.isClosed_seamK, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:150-151, lib 73afa41051ce.
theorem isClosed_seamK {ε : ℝ} (hε : 0 < ε) (hεr : 4 * ε < T.r) : IsClosed (seamK ad T ε) :=
  (isClosed_image_roundBox ad T hε hεr).preimage (e0X ad).continuous

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.seamK_subset_seamX, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:153-158, lib 73afa41051ce.
theorem seamK_subset_seamX {ε : ℝ} (hε : 0 < ε) (hεr : 4 * ε < T.r) :
    seamK ad T ε ⊆ seamX ad T := by
  rintro z ⟨p, hp, hpz⟩
  show e0X ad z ∈ T.τ.target
  rw [← hpz]
  exact T.τ.map_source (mem_source_of_mem_tubeBox ad T (roundBox_subset hεr hε hp))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.eα_mem_Nα, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:160-169, lib 73afa41051ce.
theorem eα_mem_Nα {z : Disk} (hz : (z : ℂ).im ≤ 0) (h : z ∈ seamX ad T) :
    ad.eα z ∈ T.Nα := by
  have h' : ad.eα z ∈ d ⁻¹' T.τ.target := by
    show d (ad.eα z) ∈ T.τ.target
    rw [← e0X_of_nonpos ad hz]
    exact h
  rw [T.preimage_eq] at h'
  rcases h' with h' | h'
  · exact h'
  · exact absurd h' (T.Nβ_D₁ z hz)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.eβ_mem_Nβ, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:171-180, lib 73afa41051ce.
theorem eβ_mem_Nβ {z : Disk} (hz : 0 < (z : ℂ).im) (h : z ∈ seamX ad T) :
    ad.eβ z ∈ T.Nβ := by
  have h' : ad.eβ z ∈ d ⁻¹' T.τ.target := by
    show d (ad.eβ z) ∈ T.τ.target
    rw [← e0X_of_pos ad hz]
    exact h
  rw [T.preimage_eq] at h'
  rcases h' with h' | h'
  · exact absurd h' (T.Nα_D₃ z hz.le)
  · exact h'

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.seamX_coords_of_nonpos, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:182-191, lib 73afa41051ce.
theorem seamX_coords_of_nonpos {z : Disk} (hz : (z : ℂ).im ≤ 0) (h : z ∈ seamX ad T) :
    (T.τ.symm (e0X ad z)).2.2 = 0 ∧ 0 ≤ (T.τ.symm (e0X ad z)).2.1 := by
  have hN := eα_mem_Nα ad T hz h
  obtain ⟨hc, hb, hb0⟩ := T.sheet_α _ hN
  rw [ad.eα.symm_apply_apply] at hb hb0
  rw [e0X_of_nonpos ad hz]
  refine ⟨hc, ?_⟩
  rcases hz.lt_or_eq with hlt | heq
  · exact (hb.mpr hlt).le
  · exact (hb0.mpr heq).ge

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.seamX_coords_of_pos, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:193-199, lib 73afa41051ce.
theorem seamX_coords_of_pos {z : Disk} (hz : 0 < (z : ℂ).im) (h : z ∈ seamX ad T) :
    (T.τ.symm (e0X ad z)).2.1 = 0 ∧ 0 < (T.τ.symm (e0X ad z)).2.2 := by
  have hN := eβ_mem_Nβ ad T hz h
  obtain ⟨hb, hc, -⟩ := T.sheet_β _ hN
  rw [ad.eβ.symm_apply_apply] at hc
  rw [e0X_of_pos ad hz]
  exact ⟨hb, hc.mpr hz⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.seamX_height, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:201-209, lib 73afa41051ce.
theorem seamX_height {z : Disk} (h : z ∈ seamX ad T) :
    0 ≤ (T.τ.symm (e0X ad z)).1 ∧ (T.τ.symm (e0X ad z)).1 ≤ T.L := by
  have h' : sigX ad z ∈ d ⁻¹' T.τ.target := by
    show d (sigX ad z) ∈ T.τ.target
    rw [← e0X_eq_sigX]
    exact h
  rw [T.preimage_eq] at h'
  rw [e0X_eq_sigX]
  exact T.height _ h'

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.onCorner_e0X, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:211-221, lib 73afa41051ce.
/-- `e0X` takes its values in the tube on the corner `(1, 1)` over `[0, L]`. -/
theorem onCorner_e0X (z : Disk) : OnCorner T 1 1 (e0X ad z) := by
  intro h
  refine ⟨?_, seamX_height ad T h⟩
  rcases le_or_gt (z : ℂ).im 0 with hz | hz
  · obtain ⟨hc, hb⟩ := seamX_coords_of_nonpos ad T hz h
    left
    exact ⟨hc, by rw [one_mul]; exact hb⟩
  · obtain ⟨hb, hc⟩ := seamX_coords_of_pos ad T hz h
    right
    exact ⟨hb, by rw [one_mul]; exact hc.le⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.continuous_tubeRound_e0X, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:223-226, lib 73afa41051ce.
theorem continuous_tubeRound_e0X {ε : ℝ} (hε : 0 < ε) (hεr : 4 * ε < T.r) :
    Continuous (tubeRound T ε 1 1 ∘ e0X ad) :=
  continuousOn_univ.mp (continuousOn_tubeRound T hε hεr one_mul_one_real one_mul_one_real
    isOpen_univ (e0X ad).continuous.continuousOn (fun z _ => onCorner_e0X ad T z))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.injOn_e0X_seamX, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:228-245, lib 73afa41051ce.
/-- `e0X` is injective on the seam. -/
theorem injOn_e0X_seamX : InjOn (e0X ad) (seamX ad T) := by
  intro z hz w hw h
  rcases le_or_gt (z : ℂ).im 0 with hz0 | hz0 <;> rcases le_or_gt (w : ℂ).im 0 with hw0 | hw0
  · have := T.injOn_α (eα_mem_Nα ad T hz0 hz) (eα_mem_Nα ad T hw0 hw)
      (by rw [← e0X_of_nonpos ad hz0, ← e0X_of_nonpos ad hw0]; exact h)
    exact ad.eα.injective this
  · have h1 := (seamX_coords_of_nonpos ad T hz0 hz).1
    have h2 := (seamX_coords_of_pos ad T hw0 hw).2
    rw [h] at h1
    linarith
  · have h1 := (seamX_coords_of_pos ad T hz0 hz).2
    have h2 := (seamX_coords_of_nonpos ad T hw0 hw).1
    rw [h] at h1
    linarith
  · have := T.injOn_β (eβ_mem_Nβ ad T hz0 hz) (eβ_mem_Nβ ad T hw0 hw)
      (by rw [← e0X_of_pos ad hz0, ← e0X_of_pos ad hw0]; exact h)
    exact ad.eβ.injective this

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.mem_seamK_of_im_eq_zero, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:247-271, lib 73afa41051ce.
/-- The real diameter lies in the compact rounding part of the seam. -/
theorem mem_seamK_of_im_eq_zero {ε : ℝ} (hε : 0 ≤ ε) {z : Disk} (hz : (z : ℂ).im = 0) :
    z ∈ seamK ad T ε := by
  obtain ⟨t, rfl⟩ := (mem_range_realDiameter_iff z).mpr hz
  have hN : ad.α t ∈ T.Nα := T.α_mem t
  have he0 : e0X ad (realDiameter t) = d (ad.α t) := by
    rw [e0X_of_nonpos ad hz.le, ad.eα_diam]
  have ht : d (ad.α t) ∈ T.τ.target := by
    have : ad.α t ∈ d ⁻¹' T.τ.target := by
      rw [T.preimage_eq]
      exact Or.inl hN
    exact this
  obtain ⟨hc, -, hb0⟩ := T.sheet_α _ hN
  have hsymm : ad.eα.symm (ad.α t) = realDiameter t := by
    rw [← ad.eα_diam, ad.eα.symm_apply_apply]
  rw [hsymm] at hb0
  have hb : (T.τ.symm (d (ad.α t))).2.1 = 0 := hb0.mpr hz
  obtain ⟨ha0, haL⟩ := T.height _ (Or.inl hN)
  show e0X ad (realDiameter t) ∈ T.τ '' roundBox T.L ε
  rw [he0]
  refine ⟨T.τ.symm (d (ad.α t)), ⟨⟨ha0, haL⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, T.τ.right_inv ht⟩
  · rw [hb]; linarith
  · rw [hb]; linarith
  · rw [hc]; linarith
  · rw [hc]; linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.mem_seamX_of_im_eq_zero, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Facts.lean:273-282, lib 73afa41051ce.
theorem mem_seamX_of_im_eq_zero {z : Disk} (hz : (z : ℂ).im = 0) : z ∈ seamX ad T := by
  have hK := mem_seamK_of_im_eq_zero ad T le_rfl hz
  obtain ⟨p, hp, hpz⟩ := hK
  show e0X ad z ∈ T.τ.target
  rw [← hpz]
  apply T.τ.map_source
  apply mem_source_of_mem_tubeBox ad T
  obtain ⟨⟨ha0, haL⟩, ⟨hb0, hb1⟩, ⟨hc0, hc1⟩⟩ := hp
  have hr := T.r_pos
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end Tube
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.SX
end

end
