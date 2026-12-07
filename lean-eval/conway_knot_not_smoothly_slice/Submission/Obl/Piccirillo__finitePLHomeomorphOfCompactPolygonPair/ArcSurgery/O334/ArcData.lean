
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.ArcFamily
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Collisions
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.CrosscutCoordinates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.CrossingConnected
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.CutSides
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.HalfDisk
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Immersion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.InnermostCollision
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.NormalCrossings
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.OutermostCut
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.SheetTopology

noncomputable section

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl


section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/ArcData.lean:28-50, lib 73afa41051ce.
/-- An outermost double arc `α` of `d`, its partner `β`, and their diameter coordinates. -/
structure ArcData {Y : Type*} [TopologicalSpace Y] (d : C(Disk, Y)) where
  α : C(unitInterval, Disk)
  β : C(unitInterval, Disk)
  eα : Disk ≃ₜ Disk
  eβ : Disk ≃ₜ Disk
  eα_diam : ∀ t, eα (realDiameter t) = α t
  eβ_diam : ∀ t, eβ (realDiameter t) = β t
  eα_bdry : ∀ z : Disk, ‖(eα z : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1
  eβ_bdry : ∀ z : Disk, ‖(eβ z : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1
  d_αβ : ∀ t, d (α t) = d (β t)
  /-- The only double points on the closed side `D₁ = eα '' {im ≤ 0}` lie on `α`. -/
  outer : ∀ z : Disk, (z : ℂ).im ≤ 0 → ∀ w : Disk, eα z ≠ w → d (eα z) = d w →
    (z : ℂ).im = 0
  /-- The closed side `D₃ = eβ '' {0 ≤ im}` misses `α`. -/
  away : ∀ z : Disk, 0 ≤ (z : ℂ).im → ∀ t, eβ z ≠ α t
  /-- The two closed sides `D₁` and `D₃` are disjoint. -/
  sides_disjoint : ∀ z w : Disk, (z : ℂ).im ≤ 0 → 0 ≤ (w : ℂ).im → eα z ≠ eβ w
  /-- The partners of the points of `α` are the corresponding points of `β`. -/
  partner : ∀ t (w : Disk), d (α t) = d w → w = α t ∨ w = β t
  /-- The ordered double points over the selected arc form a clopen part of the
  double locus (a union of two of its components). -/
  isClopen_arcs : IsClopen {zw : collisionPairs id d | zw.1.1 ∈ range α ∨ zw.1.1 ∈ range β}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.diskReflect_realDiameter, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/ArcData.lean:52-60, lib 73afa41051ce.
private theorem diskReflect_realDiameter (t : unitInterval) :
    diskReflect (realDiameter t) = realDiameter t := by
  have hi : ((realDiameter t : Disk) : ℂ).im = 0 :=
    (mem_range_realDiameter_iff _).mp (mem_range_self t)
  apply Subtype.ext
  apply Complex.ext
  · rfl
  · change -((realDiameter t : Disk) : ℂ).im = ((realDiameter t : Disk) : ℂ).im
    rw [hi, neg_zero]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.exists_oriented_coordinates, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/ArcData.lean:62-82, lib 73afa41051ce.
/-- Diameter coordinates of a crosscut, reflected if necessary so that a chosen side
becomes the lower side. -/
private theorem exists_oriented_coordinates (e : Disk ≃ₜ Disk)
    (heB : ∀ z : Disk, ‖(e z : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1) (b : Bool) :
    ∃ e' : Disk ≃ₜ Disk, (∀ t, e' (realDiameter t) = e (realDiameter t)) ∧
      (∀ z : Disk, ‖(e' z : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1) ∧
      cutSide e' false = cutSide e b := by
  cases b
  · exact ⟨e, fun _ => rfl, heB, rfl⟩
  · refine ⟨diskReflect.trans e, ?_, ?_, ?_⟩
    · intro t
      change e (diskReflect (realDiameter t)) = e (realDiameter t)
      rw [diskReflect_realDiameter]
    · intro z
      change ‖(e (diskReflect z) : ℂ)‖ = 1 ↔ _
      rw [heB, diskReflect_norm]
    · ext z
      change ((diskReflect.symm (e.symm z) : Disk) : ℂ).im < 0 ↔
        0 < ((e.symm z : Disk) : ℂ).im
      change -((e.symm z : Disk) : ℂ).im < 0 ↔ 0 < ((e.symm z : Disk) : ℂ).im
      exact neg_neg_iff_pos

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.cutLocus_eq_range_of_diam, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/ArcData.lean:84-89, lib 73afa41051ce.
private theorem cutLocus_eq_range_of_diam {e : Disk ≃ₜ Disk} {a : C(unitInterval, Disk)}
    (h : ∀ t, e (realDiameter t) = a t) : cutLocus e = range a := by
  rw [cutLocus_eq_image, ← range_comp]
  congr 1
  funext t
  exact h t

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.exists_partner_arc, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/ArcData.lean:94-143, lib 73afa41051ce.
/-- The partner arc of an arc of double parameters. -/
private theorem exists_partner_arc (hd : GoodImmersion q ρ d) (α : C(unitInterval, Disk))
    (hα : ∀ t, ∃ w, α t ≠ w ∧ d (α t) = d w) (hαi : Function.Injective (d.comp α)) :
    ∃ β : C(unitInterval, Disk), (∀ t, d (α t) = d (β t)) ∧ (∀ t, α t ≠ β t) ∧
      (∀ t (w : Disk), d (α t) = d w → w = α t ∨ w = β t) ∧
      Function.Injective β ∧ Disjoint (range α) (range β) ∧
      (∀ t, ‖(β t : ℂ)‖ = 1 ↔ ‖(α t : ℂ)‖ = 1) := by
  have hemb := hd.collision_fst_isEmbedding
  let F := hemb.toHomeomorph
  have hmem : ∀ t, α t ∈ range (fun zw : collisionPairs id d => zw.1.1) := by
    intro t
    obtain ⟨w, hne, heq⟩ := hα t
    exact ⟨⟨(α t, w), hne, heq⟩, rfl⟩
  let γ : unitInterval → collisionPairs id d := fun t => F.symm ⟨α t, hmem t⟩
  have hγc : Continuous γ := F.symm.continuous.comp (α.continuous.subtype_mk _)
  have hγ1 : ∀ t, (γ t).1.1 = α t := by
    intro t
    exact congrArg Subtype.val (F.apply_symm_apply ⟨α t, hmem t⟩)
  let β : C(unitInterval, Disk) :=
    ⟨fun t => (γ t).1.2, (continuous_snd.comp continuous_subtype_val).comp hγc⟩
  have hdαβ : ∀ t, d (α t) = d (β t) := by
    intro t
    have h := (γ t).2.2
    rw [hγ1 t] at h
    exact h
  have hne : ∀ t, α t ≠ β t := by
    intro t
    have h := (γ t).2.1
    rw [hγ1 t] at h
    exact h
  refine ⟨β, hdαβ, hne, ?_, ?_, ?_, ?_⟩
  · intro t w hw
    rcases hd.1 (α t) (β t) w (hdαβ t) hw with h | h | h
    · exact (hne t h).elim
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · intro s t hst
    apply hαi
    change d (α s) = d (α t)
    rw [hdαβ s, hdαβ t, hst]
  · rw [disjoint_left]
    rintro _ ⟨t, rfl⟩ ⟨s, hs⟩
    have hst : s = t := by
      apply hαi
      change d (α s) = d (α t)
      rw [hdαβ s, hs]
    subst hst
    exact hne s hs.symm
  · intro t
    rw [← hd.2.1 (β t), ← hd.2.1 (α t), hdαβ t]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.isClopen_fst_mem_indexedSource, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/ArcData.lean:145-162, lib 73afa41051ce.
/-- First parameters in one component of the ordered double locus form a clopen set. -/
private theorem isClopen_fst_mem_indexedSource (hd : GoodImmersion q ρ d)
    [LocallyConnectedSpace (collisionPairs id d)] (i : ComponentIndex d) :
    IsClopen {zw : collisionPairs id d | zw.1.1 ∈ indexedSource d i} := by
  have heq : {zw : collisionPairs id d | zw.1.1 ∈ indexedSource d i} =
      ConnectedComponents.mk ⁻¹' {i} := by
    ext zw
    constructor
    · rintro ⟨v, hv, hvz⟩
      have hvzw : v = zw := hd.collision_fst_isEmbedding.injective hvz
      subst hvzw
      exact hv
    · intro hz
      exact ⟨zw, hz, rfl⟩
  rw [heq]
  obtain ⟨v, rfl⟩ := ConnectedComponents.surjective_coe i
  rw [connectedComponents_preimage_singleton]
  exact ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.exists_arcData, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/ArcData.lean:164-306, lib 73afa41051ce.
/-- An outermost arc and its partner exist when there are no entirely interior double
components and `d` is not injective. -/
theorem exists_arcData (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d)
    (hn : NormalCrossings q ρ d)
    (hno : ¬ ∃ zw : collisionPairs id d, ∀ v ∈ connectedComponent zw, ‖(v.1.1 : ℂ)‖ < 1)
    (hni : ¬ Function.Injective d) : Nonempty (ArcData d) := by
  classical
  have : Finite (ComponentIndex d) := hn.finite_components hq hd
  have : Nonempty (ComponentIndex d) := by
    obtain ⟨z, w, heq, hne⟩ := Function.not_injective_iff.mp hni
    exact ⟨ConnectedComponents.mk (⟨(z, w), hne, heq⟩ : collisionPairs id d)⟩
  have : LocallyConnectedSpace (collisionPairs id d) :=
    hn.locallyConnected_collisionPairs hq hd
  obtain ⟨a, ha, hai, hb, hr, hdis, hcover⟩ := hn.exists_indexed_proper_arcs hq hd hno
  have ha0 (i) : ‖(a i 0 : ℂ)‖ = 1 := (hb i 0).mpr (Or.inl rfl)
  have ha1 (i) : ‖(a i 1 : ℂ)‖ = 1 := (hb i 1).mpr (Or.inr rfl)
  have hain (i) (t) (h0 : t ≠ 0) (h1 : t ≠ 1) : ‖(a i t : ℂ)‖ < 1 := by
    apply lt_of_le_of_ne (mem_closedBall_zero_iff.mp (a i t).property)
    intro heq
    exact (hb i t).mp heq |>.elim h0 h1
  choose e hea heB using fun i =>
    exists_crosscut_coordinates (a i) (ha i) (ha0 i) (ha1 i) (hain i)
  have hC (i) : cutLocus (e i) = range (a i) := cutLocus_eq_range_of_diam (hea i)
  have hCdis : Pairwise fun i j => Disjoint (cutLocus (e i)) (cutLocus (e j)) := by
    intro i j hij
    rw [hC i, hC j]
    exact hdis i j hij
  -- an outermost arc `α = a i`, with its outer side as the lower side of `eα`
  obtain ⟨i, b, houter⟩ := exists_outermost_cutSide e hCdis
  obtain ⟨eα, heαd, heαB, heαS⟩ := exists_oriented_coordinates (e i) (heB i) b
  have hαdiam : ∀ t, eα (realDiameter t) = a i t := fun t => (heαd t).trans (hea i t)
  have hlocα : cutLocus eα = range (a i) := cutLocus_eq_range_of_diam hαdiam
  -- double parameters avoid the open outer side of `α`
  have hout : ∀ z : Disk, (∃ w, z ≠ w ∧ d z = d w) → z ∉ cutSide eα false := by
    intro z hz hzs
    have hz' : z ∈ ⋃ j, range (a j) := by rw [hcover]; exact hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz'
    rw [heαS] at hzs
    exact disjoint_left.mp (houter j) hzs ((hC j).symm ▸ hj)
  have hαdouble : ∀ t, ∃ w, a i t ≠ w ∧ d (a i t) = d w := by
    intro t
    have h : a i t ∈ ⋃ j, range (a j) := mem_iUnion.mpr ⟨i, t, rfl⟩
    rw [hcover] at h
    exact h
  -- the partner arc `β` and its coordinates, with `α` on the lower side of `eβ`
  obtain ⟨β, hdαβ, hne, hpartner, hβi, hαβ, hβB⟩ :=
    exists_partner_arc hd (a i) hαdouble (hai i)
  have hβb : ∀ t, ‖(β t : ℂ)‖ = 1 ↔ t = 0 ∨ t = 1 := fun t => (hβB t).trans (hb i t)
  have hβ0 : ‖(β 0 : ℂ)‖ = 1 := (hβb 0).mpr (Or.inl rfl)
  have hβ1 : ‖(β 1 : ℂ)‖ = 1 := (hβb 1).mpr (Or.inr rfl)
  have hβin (t) (h0 : t ≠ 0) (h1 : t ≠ 1) : ‖(β t : ℂ)‖ < 1 := by
    apply lt_of_le_of_ne (mem_closedBall_zero_iff.mp (β t).property)
    intro heq
    exact (hβb t).mp heq |>.elim h0 h1
  obtain ⟨eβ', heβ'd, heβ'B⟩ := exists_crosscut_coordinates β hβi hβ0 hβ1 hβin
  have hlocβ' : cutLocus eβ' = range β := cutLocus_eq_range_of_diam heβ'd
  obtain ⟨c, hc⟩ := exists_cutSide_of_preconnected eβ'
    (isPreconnected_range (a i).continuous) (by rw [hlocβ']; exact hαβ)
  obtain ⟨eβ, heβd, heβB, heβS⟩ := exists_oriented_coordinates eβ' heβ'B c
  have hβdiam : ∀ t, eβ (realDiameter t) = β t := fun t => (heβd t).trans (heβ'd t)
  have hlocβ : cutLocus eβ = range β := cutLocus_eq_range_of_diam hβdiam
  have hαside : range (a i) ⊆ cutSide eβ false := by rw [heβS]; exact hc
  -- the closed side of `β` away from `α` lies on the inner side of `α`
  have hD₃ : (cutSide eβ false)ᶜ ⊆ cutSide eα true := by
    obtain ⟨b', hb'⟩ := exists_cutSide_of_preconnected eα
      (preconnected_compl_cutSide eβ false) (by
        rw [hlocα, disjoint_left]
        intro z hz hzα
        exact hz (hαside hzα))
    cases b'
    · exfalso
      have hβ0mem : β 0 ∈ (cutSide eβ false)ᶜ := by
        intro h
        exact disjoint_left.mp (disjoint_cutSide_locus eβ false) h
          (hlocβ ▸ mem_range_self 0)
      exact hout (β 0) ⟨a i 0, (hne 0).symm, (hdαβ 0).symm⟩ (hb' hβ0mem)
    · exact hb'
  have hOuter : ∀ z : Disk, (z : ℂ).im ≤ 0 → ∀ w : Disk, eα z ≠ w → d (eα z) = d w →
      (z : ℂ).im = 0 := by
    intro z hz w hzw hdw
    by_contra hz0
    have hlt : (z : ℂ).im < 0 := lt_of_le_of_ne hz hz0
    apply hout (eα z) ⟨w, hzw, hdw⟩
    change ((eα.symm (eα z) : Disk) : ℂ).im < 0
    rw [eα.symm_apply_apply]
    exact hlt
  have hAway : ∀ z : Disk, 0 ≤ (z : ℂ).im → ∀ t, eβ z ≠ a i t := by
    intro z hz t hzt
    have h := hαside (mem_range_self t)
    change ((eβ.symm (a i t) : Disk) : ℂ).im < 0 at h
    rw [← hzt, eβ.symm_apply_apply] at h
    exact absurd hz (not_le.mpr h)
  have hSides : ∀ z w : Disk, (z : ℂ).im ≤ 0 → 0 ≤ (w : ℂ).im → eα z ≠ eβ w := by
    intro z w hz hw hzw
    have hmem : eβ w ∈ (cutSide eβ false)ᶜ := by
      intro h
      change ((eβ.symm (eβ w) : Disk) : ℂ).im < 0 at h
      rw [eβ.symm_apply_apply] at h
      exact absurd hw (not_le.mpr h)
    have h := hD₃ hmem
    change 0 < ((eα.symm (eβ w) : Disk) : ℂ).im at h
    rw [← hzw, eα.symm_apply_apply] at h
    exact absurd hz (not_le.mpr h)
  -- the double points over `α` and `β` are the component of `α` and its swap
  have hClopen : IsClopen {zw : collisionPairs id d | zw.1.1 ∈ range (a i) ∨
      zw.1.1 ∈ range β} := by
    have h1 : IsClopen {zw : collisionPairs id d | zw.1.1 ∈ range (a i)} := by
      rw [hr i]
      exact isClopen_fst_mem_indexedSource hd i
    have heq : {zw : collisionPairs id d | zw.1.1 ∈ range (a i) ∨ zw.1.1 ∈ range β} =
        {zw | zw.1.1 ∈ range (a i)} ∪ collisionSwap ⁻¹' {zw | zw.1.1 ∈ range (a i)} := by
      ext zw
      change zw.1.1 ∈ range (a i) ∨ zw.1.1 ∈ range β ↔
        zw.1.1 ∈ range (a i) ∨ zw.1.2 ∈ range (a i)
      apply or_congr Iff.rfl
      constructor
      · rintro ⟨t, ht⟩
        have hd2 : d (a i t) = d zw.1.2 := by rw [hdαβ t, ht]; exact zw.2.2
        rcases hpartner t zw.1.2 hd2 with h | h
        · exact ⟨t, h.symm⟩
        · exact (zw.2.1 (ht.symm.trans h.symm)).elim
      · rintro ⟨t, ht⟩
        have hd1 : d (a i t) = d zw.1.1 := by rw [ht]; exact zw.2.2.symm
        rcases hpartner t zw.1.1 hd1 with h | h
        · exact (zw.2.1 (h.trans ht)).elim
        · exact ⟨t, h.symm⟩
    rw [heq]
    exact h1.union (h1.preimage collisionSwap.continuous)
  exact ⟨{
    α := a i
    β := β
    eα := eα
    eβ := eβ
    eα_diam := hαdiam
    eβ_diam := hβdiam
    eα_bdry := heαB
    eβ_bdry := heβB
    d_αβ := hdαβ
    outer := hOuter
    away := hAway
    sides_disjoint := hSides
    partner := hpartner
    isClopen_arcs := hClopen }⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

end
