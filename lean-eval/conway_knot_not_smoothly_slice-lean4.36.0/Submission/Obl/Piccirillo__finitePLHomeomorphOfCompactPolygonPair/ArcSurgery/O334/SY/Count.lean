
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.ArcData
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Candidates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Collisions
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Complexity
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.CrossingConnected
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Immersion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.NormalCrossings
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.SY.Exchange
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.SY.Seam
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.TubeData

noncomputable section

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl


section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {ad : ArcData d}
section Count
variable (T : TubeData q ρ d ad)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_not_target_of_double, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Count.lean:24-38, lib 73afa41051ce.
/-- A double point of `d` off the selected arcs lies off the tube. -/
theorem sy_not_target_of_double {z w : Disk} (hzw : z ≠ w) (h : d z = d w)
    (hz : z ∉ range ad.α ∪ range ad.β) : d z ∉ T.τ.target := by
  intro ht
  have hw : d w ∈ T.τ.target := by rw [← h]; exact ht
  rcases (syT_mem_target_iff T z).mp ht with hzα | hzβ <;>
    rcases (syT_mem_target_iff T w).mp hw with hwα | hwβ
  · exact hzw (T.injOn_α hzα hwα h)
  · have h0 := (T.sheet_β w hwβ).1
    rw [← h] at h0
    exact hz (Or.inl ((sy_mem_range_α_iff ad z).mpr ((T.sheet_α z hzα).2.2.mp h0)))
  · have h0 := (T.sheet_α w hwα).1
    rw [← h] at h0
    exact hz (Or.inr ((sy_mem_range_β_iff ad z).mpr ((T.sheet_β z hzβ).2.2.mp h0)))
  · exact hzw (T.injOn_β hzβ hwβ h)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_partner_not_mem, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Count.lean:41-50, lib 73afa41051ce.
omit [T2Space Y] in
/-- The partner of a double point off the selected arcs is off them too. -/
theorem sy_partner_not_mem (ad : ArcData d) {z w : Disk} (h : d z = d w)
    (hz : z ∉ range ad.α ∪ range ad.β) : w ∉ range ad.α ∪ range ad.β := by
  rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
  · rcases ad.partner t z h.symm with h' | h'
    · exact hz (Or.inl ⟨t, h'.symm⟩)
    · exact hz (Or.inr ⟨t, h'.symm⟩)
  · rcases ad.partner t z (by rw [ad.d_αβ]; exact h.symm) with h' | h'
    · exact hz (Or.inl ⟨t, h'.symm⟩)
    · exact hz (Or.inr ⟨t, h'.symm⟩)

end Count
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {ad : ArcData d}
section Count
variable (T : TubeData q ρ d ad)
variable {ε : ℝ}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_e_yExch, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Count.lean:54-57, lib 73afa41051ce.
theorem sy_e_yExch {e : C(Disk, Y)} (he : ∀ z, e z = eYAux ad T ε z) {u : Disk}
    (hu : d u ∉ T.τ.target) : e (yExch ad u) = d u := by
  have h : e0Y ad (yExch ad u) = d u := by rw [sy_e0Y_eq, yExch_yExch]
  rw [he, eYAux_of_not_target T (by rw [h]; exact hu), h]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_collision_off, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Count.lean:59-71, lib 73afa41051ce.
/-- Double points of the rounded candidate are off the seam, and are double points of `d`
after the exchange. -/
theorem sy_collision_off (hε : 0 < ε) (hεr : 4 * ε < T.r) {e : C(Disk, Y)}
    (he : ∀ z, e z = eYAux ad T ε z) {z w : Disk} (hzw : z ≠ w) (h : e z = e w) :
    z ∉ range ad.α ∪ range ad.β ∧ w ∉ range ad.α ∪ range ad.β ∧
      d (yExch ad z) = d (yExch ad w) := by
  have heq : eYAux ad T ε z = eYAux ad T ε w := (he z).symm.trans (h.trans (he w))
  have hzt := eYAux_double_not_target T hε hεr hzw heq
  have hwt := eYAux_double_not_target T hε hεr (Ne.symm hzw) heq.symm
  refine ⟨fun h' => hzt (sy_αβ_target T h'), fun h' => hwt (sy_αβ_target T h'), ?_⟩
  have h2 := heq
  rw [eYAux_of_not_target T hzt, eYAux_of_not_target T hwt, sy_e0Y_eq, sy_e0Y_eq] at h2
  exact h2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_fwd_mem, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Count.lean:73-76, lib 73afa41051ce.
theorem sy_fwd_mem (hε : 0 < ε) (hεr : 4 * ε < T.r) {e : C(Disk, Y)}
    (he : ∀ z, e z = eYAux ad T ε z) (zw : collisionPairs id e) :
    (yExch ad zw.1.1, yExch ad zw.1.2) ∈ collisionPairs id d :=
  ⟨(yExch_injective ad).ne zw.2.1, (sy_collision_off T hε hεr he zw.2.1 zw.2.2).2.2⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_fwd_not, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Count.lean:78-81, lib 73afa41051ce.
theorem sy_fwd_not (hε : 0 < ε) (hεr : 4 * ε < T.r) {e : C(Disk, Y)}
    (he : ∀ z, e z = eYAux ad T ε z) (zw : collisionPairs id e) :
    ¬ (yExch ad zw.1.1 ∈ range ad.α ∨ yExch ad zw.1.1 ∈ range ad.β) := fun h =>
  (sy_collision_off T hε hεr he zw.2.1 zw.2.2).1 ((yExch_mem_αβ_iff ad _).mp h)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_bwd_mem, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Count.lean:83-92, lib 73afa41051ce.
theorem sy_bwd_mem {e : C(Disk, Y)} (he : ∀ z, e z = eYAux ad T ε z)
    (zw : collisionPairs id d) (hzw : ¬ (zw.1.1 ∈ range ad.α ∨ zw.1.1 ∈ range ad.β)) :
    (yExch ad zw.1.1, yExch ad zw.1.2) ∈ collisionPairs id e := by
  have h2 : d zw.1.1 = d zw.1.2 := zw.2.2
  have hz : d zw.1.1 ∉ T.τ.target := sy_not_target_of_double T zw.2.1 h2 hzw
  have hw : d zw.1.2 ∉ T.τ.target := by rw [← h2]; exact hz
  refine ⟨(yExch_injective ad).ne zw.2.1, ?_⟩
  show e (yExch ad zw.1.1) = e (yExch ad zw.1.2)
  rw [sy_e_yExch T he hz, sy_e_yExch T he hw]
  exact h2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.syCollisionHomeo, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Count.lean:94-119, lib 73afa41051ce.
/-- The ordered double points of candidate `Y` are, through the exchange, the ordered
double points of `d` off the selected arcs. -/
noncomputable def syCollisionHomeo (hε : 0 < ε) (hεr : 4 * ε < T.r) {e : C(Disk, Y)}
    (he : ∀ z, e z = eYAux ad T ε z) :
    collisionPairs id e ≃ₜ
      ↥({zw : collisionPairs id d | zw.1.1 ∈ range ad.α ∨ zw.1.1 ∈ range ad.β}ᶜ) where
  toFun zw := ⟨⟨(yExch ad zw.1.1, yExch ad zw.1.2), sy_fwd_mem T hε hεr he zw⟩,
    sy_fwd_not T hε hεr he zw⟩
  invFun zw := ⟨(yExch ad zw.1.1.1, yExch ad zw.1.1.2), sy_bwd_mem T he zw.1 zw.2⟩
  left_inv zw := Subtype.ext (Prod.ext (yExch_yExch ad _) (yExch_yExch ad _))
  right_inv zw := Subtype.ext (Subtype.ext (Prod.ext (yExch_yExch ad _) (yExch_yExch ad _)))
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact ((continuousOn_yExch ad).comp_continuous (continuous_fst.comp continuous_subtype_val)
      (fun zw => (sy_collision_off T hε hεr he zw.2.1 zw.2.2).1)).prodMk
      ((continuousOn_yExch ad).comp_continuous (continuous_snd.comp continuous_subtype_val)
      (fun zw => (sy_collision_off T hε hεr he zw.2.1 zw.2.2).2.1))
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact ((continuousOn_yExch ad).comp_continuous
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
      (fun zw => zw.2)).prodMk
      ((continuousOn_yExch ad).comp_continuous
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
      (fun zw => sy_partner_not_mem ad zw.1.2.2 zw.2))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_complexity_lt, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Count.lean:121-136, lib 73afa41051ce.
theorem sy_complexity_lt (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d)
    (hn : NormalCrossings q ρ d) (hε : 0 < ε) (hεr : 4 * ε < T.r) {e : C(Disk, Y)}
    (he : ∀ z, e z = eYAux ad T ε z) : diagramComplexity e < diagramComplexity d := by
  have := hn.finite_components hq hd
  refine diagramComplexity_lt_of_clopen_model ad.isClopen_arcs.compl ?_
    (syCollisionHomeo T hε hεr he)
  intro h
  have h0 : (ad.α 0, ad.β 0) ∈ collisionPairs id d := by
    refine ⟨fun h' => Set.disjoint_left.mp T.disjoint_N (T.α_mem 0) ?_, ad.d_αβ 0⟩
    rw [show ad.α 0 = ad.β 0 from h']
    exact T.β_mem 0
  have hmem : (⟨(ad.α 0, ad.β 0), h0⟩ : collisionPairs id d) ∈
      ({zw : collisionPairs id d | zw.1.1 ∈ range ad.α ∨ zw.1.1 ∈ range ad.β}ᶜ) := by
    rw [h]
    exact mem_univ _
  exact hmem (Or.inl ⟨0, rfl⟩)

end Count
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

end
