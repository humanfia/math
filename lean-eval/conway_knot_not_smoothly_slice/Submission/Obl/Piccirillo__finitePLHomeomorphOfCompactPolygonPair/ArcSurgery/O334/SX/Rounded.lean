
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.ArcData
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Candidates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Immersion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.RoundModel
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.SX.Facts
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.TubeData

noncomputable section

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl


section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.SX
open Set Topology
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}
variable (ad : ArcData d) (T : TubeData q ρ d ad)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.tubeRound_of_not_mem, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Rounded.lean:22-25, lib 73afa41051ce.
theorem tubeRound_of_not_mem {ε s₁ s₂ : ℝ} {y : Y} (hy : y ∉ T.τ.target) :
    tubeRound T ε s₁ s₂ y = y := by
  unfold tubeRound
  exact ite_eq_right hy

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.seamX_mem, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Rounded.lean:27-27, lib 73afa41051ce.
theorem seamX_mem {z : Disk} (hz : z ∈ seamX ad T) : e0X ad z ∈ T.τ.target := hz

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.SX
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.SX
open Set Topology
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}
variable (ad : ArcData d) (T : TubeData q ρ d ad)
section Rounded
variable {ε : ℝ} {e : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.eX_of_not_mem_seamX, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Rounded.lean:33-36, lib 73afa41051ce.
theorem eX_of_not_mem_seamX (he : ∀ z, e z = tubeRound T ε 1 1 (e0X ad z)) {z : Disk}
    (hz : z ∉ seamX ad T) : e z = e0X ad z := by
  rw [he]
  exact tubeRound_of_not_mem ad T hz

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.eX_of_mem_seamX, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Rounded.lean:38-46, lib 73afa41051ce.
theorem eX_of_mem_seamX (hε : 0 < ε) (hεr : 4 * ε < T.r)
    (he : ∀ z, e z = tubeRound T ε 1 1 (e0X ad z)) {z : Disk} (hz : z ∈ seamX ad T) :
    ((T.τ.symm (e0X ad z)).1, roundCorner ε 1 1 (T.τ.symm (e0X ad z)).2) ∈ tubeBox T.L T.r ∧
      e z = T.τ ((T.τ.symm (e0X ad z)).1, roundCorner ε 1 1 (T.τ.symm (e0X ad z)).2) ∧
      e z ∈ T.τ.target ∧
      T.τ.symm (e z) = ((T.τ.symm (e0X ad z)).1, roundCorner ε 1 1 (T.τ.symm (e0X ad z)).2) := by
  rw [he]
  exact tubeRound_of_mem T hε hεr one_mul_one_real one_mul_one_real (seamX_mem ad T hz)
    (onCorner_e0X ad T z)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.eX_mem_target_iff, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Rounded.lean:48-57, lib 73afa41051ce.
theorem eX_mem_target_iff (hε : 0 < ε) (hεr : 4 * ε < T.r)
    (he : ∀ z, e z = tubeRound T ε 1 1 (e0X ad z)) {z : Disk} :
    e z ∈ T.τ.target ↔ z ∈ seamX ad T := by
  constructor
  · intro h
    by_contra hz
    rw [eX_of_not_mem_seamX ad T he hz] at h
    exact hz h
  · intro hz
    exact (eX_of_mem_seamX ad T hε hεr he hz).2.2.1

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.eq_of_eX_eq, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Rounded.lean:59-77, lib 73afa41051ce.
/-- No double point of the rounded map involves the seam. -/
theorem eq_of_eX_eq (hε : 0 < ε) (hεr : 4 * ε < T.r)
    (he : ∀ z, e z = tubeRound T ε 1 1 (e0X ad z)) {z w : Disk} (hz : z ∈ seamX ad T)
    (h : e z = e w) : z = w := by
  have hw : w ∈ seamX ad T := by
    rw [← eX_mem_target_iff ad T hε hεr he, ← h]
    exact (eX_mem_target_iff ad T hε hεr he).mpr hz
  have h1 := (eX_of_mem_seamX ad T hε hεr he hz).2.2.2
  have h2 := (eX_of_mem_seamX ad T hε hεr he hw).2.2.2
  rw [h, h2] at h1
  have ha := congrArg Prod.fst h1
  have hp := roundCorner_injOn hε one_mul_one_real one_mul_one_real
    (onCorner_e0X ad T w hw).1 (onCorner_e0X ad T z hz).1 (congrArg Prod.snd h1)
  have hP : T.τ.symm (e0X ad w) = T.τ.symm (e0X ad z) := Prod.ext ha hp
  have h0 : e0X ad w = e0X ad z := by
    calc e0X ad w = T.τ (T.τ.symm (e0X ad w)) := (T.τ.right_inv (seamX_mem ad T hw)).symm
      _ = T.τ (T.τ.symm (e0X ad z)) := by rw [hP]
      _ = e0X ad z := T.τ.right_inv (seamX_mem ad T hz)
  exact (injOn_e0X_seamX ad T hw hz h0).symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.eX_eq_of_not_mem_seamK, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Rounded.lean:79-95, lib 73afa41051ce.
/-- Rounding moves only points of the compact rounding region. -/
theorem eX_eq_of_not_mem_seamK (hε : 0 < ε)
    (he : ∀ z, e z = tubeRound T ε 1 1 (e0X ad z)) {z : Disk}
    (hz : z ∉ seamK ad T ε) : e z = e0X ad z := by
  rw [he]
  apply tubeRound_eq_self T hε one_mul_one_real one_mul_one_real (onCorner_e0X ad T z)
  intro hmem
  by_contra hlt
  replace hlt := not_le.mp hlt
  apply hz
  obtain ⟨-, ha0, haL⟩ := onCorner_e0X ad T z hmem
  have hb : |(T.τ.symm (e0X ad z)).2.1| < 2 * ε := lt_of_le_of_lt (le_max_left _ _) hlt
  have hc : |(T.τ.symm (e0X ad z)).2.2| < 2 * ε := lt_of_le_of_lt (le_max_right _ _) hlt
  rw [abs_lt] at hb hc
  show e0X ad z ∈ T.τ '' roundBox T.L ε
  exact ⟨T.τ.symm (e0X ad z), ⟨⟨ha0, haL⟩, ⟨hb.1.le, hb.2.le⟩, ⟨hc.1.le, hc.2.le⟩⟩,
    T.τ.right_inv hmem⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.double_eX, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Rounded.lean:97-120, lib 73afa41051ce.
/-- Double points of the rounded map: both parameters lie off the seam in the open upper half
disk, and they give a double point of `d ∘ eβ`. -/
theorem double_eX (hε : 0 < ε) (hεr : 4 * ε < T.r)
    (he : ∀ z, e z = tubeRound T ε 1 1 (e0X ad z)) {z w : Disk} (hzw : z ≠ w)
    (h : e z = e w) :
    0 < (z : ℂ).im ∧ 0 < (w : ℂ).im ∧ d (ad.eβ z) = d (ad.eβ w) ∧
      z ∉ seamX ad T ∧ w ∉ seamX ad T := by
  have hz : z ∉ seamX ad T := fun hz => hzw (eq_of_eX_eq ad T hε hεr he hz h)
  have hw : w ∉ seamX ad T := fun hw => hzw (eq_of_eX_eq ad T hε hεr he hw h.symm).symm
  have h0 : e0X ad z = e0X ad w := by
    rw [← eX_of_not_mem_seamX ad T he hz, ← eX_of_not_mem_seamX ad T he hw, h]
  rw [e0X_eq_sigX, e0X_eq_sigX] at h0
  have hne : sigX ad z ≠ sigX ad w := fun h' => hzw (sigX_injective ad h')
  have pos : ∀ {u v : Disk}, u ∉ seamX ad T → sigX ad u ≠ sigX ad v →
      d (sigX ad u) = d (sigX ad v) → 0 < (u : ℂ).im := by
    intro u v hu huv h'
    by_contra hle
    replace hle := not_lt.mp hle
    rw [sigX_of_nonpos ad hle] at huv h'
    exact hu (mem_seamX_of_im_eq_zero ad T (ad.outer u hle (sigX ad v) huv h'))
  have hz0 := pos hz hne h0
  have hw0 := pos hw (Ne.symm hne) h0.symm
  rw [sigX_of_pos ad hz0, sigX_of_pos ad hw0] at h0
  exact ⟨hz0, hw0, h0, hz, hw⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.eX_eq_of_double, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Rounded.lean:122-141, lib 73afa41051ce.
/-- Conversely, double points of `d ∘ eβ` in the open upper half disk are double points of
the rounded map. -/
theorem eX_eq_of_double (he : ∀ z, e z = tubeRound T ε 1 1 (e0X ad z)) {z w : Disk}
    (hz : 0 < (z : ℂ).im) (hw : 0 < (w : ℂ).im) (hzw : z ≠ w)
    (h : d (ad.eβ z) = d (ad.eβ w)) : e z = e w := by
  have h0 : e0X ad z = e0X ad w := by rw [e0X_of_pos ad hz, e0X_of_pos ad hw, h]
  have hzs : z ∉ seamX ad T := by
    intro hzs
    have hws : w ∈ seamX ad T := by
      show e0X ad w ∈ T.τ.target
      rw [← h0]
      exact hzs
    exact hzw (injOn_e0X_seamX ad T hzs hws h0)
  have hws : w ∉ seamX ad T := by
    intro hws
    apply hzs
    show e0X ad z ∈ T.τ.target
    rw [h0]
    exact hws
  rw [eX_of_not_mem_seamX ad T he hzs, eX_of_not_mem_seamX ad T he hws, h0]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.atMostDouble_eX, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Rounded.lean:143-155, lib 73afa41051ce.
theorem atMostDouble_eX (hd : AtMostDouble d) (hε : 0 < ε) (hεr : 4 * ε < T.r)
    (he : ∀ z, e z = tubeRound T ε 1 1 (e0X ad z)) : AtMostDouble e := by
  intro z w u hzw hzu
  by_cases h1 : z = w
  · exact Or.inl h1
  by_cases h2 : z = u
  · exact Or.inr (Or.inl h2)
  obtain ⟨-, -, hdw, -⟩ := double_eX ad T hε hεr he h1 hzw
  obtain ⟨-, -, hdu, -⟩ := double_eX ad T hε hεr he h2 hzu
  rcases hd _ _ _ hdw hdu with h | h | h
  · exact absurd (ad.eβ.injective h) h1
  · exact absurd (ad.eβ.injective h) h2
  · exact Or.inr (Or.inr (ad.eβ.injective h))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.level_e0X, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Rounded.lean:157-159, lib 73afa41051ce.
theorem level_e0X (hd2 : ∀ z : Disk, ρ (q (d z)) = 0 ↔ ‖(z : ℂ)‖ = 1) (z : Disk) :
    ρ (q (e0X ad z)) = 0 ↔ ‖(z : ℂ)‖ = 1 := by
  rw [e0X_eq_sigX, hd2, norm_sigX]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.level_eX, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Rounded.lean:161-172, lib 73afa41051ce.
theorem level_eX (hd2 : ∀ z : Disk, ρ (q (d z)) = 0 ↔ ‖(z : ℂ)‖ = 1) (hε : 0 < ε)
    (hεr : 4 * ε < T.r) (he : ∀ z, e z = tubeRound T ε 1 1 (e0X ad z)) (z : Disk) :
    ρ (q (e z)) = 0 ↔ ‖(z : ℂ)‖ = 1 := by
  rw [← level_e0X ad hd2 z]
  by_cases hz : z ∈ seamX ad T
  · obtain ⟨hbox, heq, -, -⟩ := eX_of_mem_seamX ad T hε hεr he hz
    have h1 := T.level _ hbox
    have h2 := T.level _ (mem_tubeBox_symm ad T (seamX_mem ad T hz))
    rw [T.τ.right_inv (seamX_mem ad T hz)] at h2
    rw [heq]
    exact h1.trans h2.symm
  · rw [eX_of_not_mem_seamX ad T he hz]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.essential_eX, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Rounded.lean:174-185, lib 73afa41051ce.
theorem essential_eX (hq : Continuous q) (hd2 : ∀ z : Disk, ρ (q (d z)) = 0 ↔ ‖(z : ℂ)‖ = 1)
    (hε : 0 < ε) (hεr : 4 * ε < T.r) (he : ∀ z, e z = tubeRound T ε 1 1 (e0X ad z))
    (hess : Essential q ρ (e0X ad)) : Essential q ρ e := by
  refine (essential_iff_of_tube_move hq T (isCompact_roundBox T.L ε) (roundBox_subset hεr hε)
    ?_ ?_ ?_).mp hess
  · intro z hz
    exact eX_eq_of_not_mem_seamK ad T hε he hz
  · intro z hz
    obtain ⟨-, -, hmem, hsymm⟩ := eX_of_mem_seamX ad T hε hεr he hz
    exact ⟨hmem, by rw [hsymm]⟩
  · intro z hz
    exact (level_e0X ad hd2 z).mpr hz

end Rounded
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.SX
end

end
