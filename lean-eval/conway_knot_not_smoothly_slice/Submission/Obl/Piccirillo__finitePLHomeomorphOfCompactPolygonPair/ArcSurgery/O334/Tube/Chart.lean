
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.ArcData
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Immersion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.Arc

noncomputable section

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl


section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology Filter
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y]
section QChart
variable {q : Y → E} (hq : IsLocalHomeomorph q) {O : Set Y} (hO : IsOpen O) (hi : InjOn q O) [Nonempty Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.qChart, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chart.lean:33-37, lib 73afa41051ce.
/-- `q` restricted to an open set on which it is injective, as an open partial
homeomorphism. -/
def qChart : OpenPartialHomeomorph Y E :=
  OpenPartialHomeomorph.ofContinuousOpen (hi.toPartialEquiv q O) hq.continuous.continuousOn
    hq.isOpenMap hO

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.qChart_symm_q, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chart.lean:45-46, lib 73afa41051ce.
theorem qChart_symm_q {x : Y} (hx : x ∈ O) : (qChart hq hO hi).symm (q x) = x :=
  (qChart hq hO hi).left_inv hx

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.q_qChart_symm, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chart.lean:48-49, lib 73afa41051ce.
theorem q_qChart_symm {x : E} (hx : x ∈ q '' O) : q ((qChart hq hO hi).symm x) = x :=
  (qChart hq hO hi).right_inv hx

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.qChart_symm_mem, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chart.lean:51-52, lib 73afa41051ce.
theorem qChart_symm_mem {x : E} (hx : x ∈ q '' O) : (qChart hq hO hi).symm x ∈ O :=
  (qChart hq hO hi).map_target hx

end QChart
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology Filter
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChartKind, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chart.lean:56-61, lib 73afa41051ce.
/-- The three kinds of tube charts: away from the level, at the start wall, at the finish
wall. -/
inductive ChartKind
  | interior
  | start
  | finish

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology Filter
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y]
namespace ChartKind

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChartKind.side, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chart.lean:65-69, lib 73afa41051ce.
/-- The part of the `a`-axis over which the sheets lie. -/
def side : ChartKind → ℝ → ℝ → Prop
  | interior, _, _ => True
  | start, w, a => w ≤ a
  | finish, w, a => a ≤ w

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChartKind.edge, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chart.lean:71-75, lib 73afa41051ce.
/-- Where the level surface lies on the `a`-axis. -/
def edge : ChartKind → ℝ → ℝ → Prop
  | interior, _, _ => False
  | start, w, a => a = w
  | finish, w, a => a = w

end ChartKind
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology Filter
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chart.lean:79-106, lib 73afa41051ce.
/-- A normalized smooth chart around a piece of the double arc. -/
structure TubeChart (q : Y → E) (ρ : E → ℝ) (d : C(Disk, Y)) (ad : ArcData d)
    (Gα Gβ : Set Disk) where
  O : Set Y
  U : Set Disk
  V : Set Disk
  Φ : OpenPartialHomeomorph E (ℝ × ℝ × ℝ)
  kind : ChartKind
  w : ℝ
  isOpen_O : IsOpen O
  injOn_q : InjOn q O
  source_eq : Φ.source = q '' O
  smooth : ContDiffOn ℝ ∞ Φ Φ.source
  smooth_symm : ContDiffOn ℝ ∞ Φ.symm Φ.target
  isOpen_U : IsOpen U
  isOpen_V : IsOpen V
  U_sub : U ⊆ Gα
  V_sub : V ⊆ Gβ
  preimage_eq : d ⁻¹' O = U ∪ V
  sheet_α : ∀ y ∈ O, y ∈ d '' U ↔ (Φ (q y)).2.2 = 0 ∧ kind.side w (Φ (q y)).1
  sheet_β : ∀ y ∈ O, y ∈ d '' V ↔ (Φ (q y)).2.1 = 0 ∧ kind.side w (Φ (q y)).1
  level : ∀ y ∈ O, ρ (q y) = 0 ↔ kind.edge w (Φ (q y)).1
  side_α : ∀ z ∈ U, (0 < (Φ (q (d z))).2.1 ↔ (ad.eα.symm z : ℂ).im < 0) ∧
    ((Φ (q (d z))).2.1 = 0 ↔ (ad.eα.symm z : ℂ).im = 0)
  side_β : ∀ z ∈ V, (0 < (Φ (q (d z))).2.2 ↔ 0 < (ad.eβ.symm z : ℂ).im) ∧
    ((Φ (q (d z))).2.2 = 0 ↔ (ad.eβ.symm z : ℂ).im = 0)
  mono : ∀ s t : unitInterval, ad.γ s ∈ O → ad.γ t ∈ O → s < t →
    (Φ (q (ad.γ s))).1 < (Φ (q (ad.γ t))).1

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology Filter
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y]
namespace TubeChart
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {ad : ArcData d} {Gα Gβ : Set Disk}
variable (C : TubeChart q ρ d ad Gα Gβ)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.restrict, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chart.lean:113-153, lib 73afa41051ce.
/-- Restriction of a tube chart to a smaller open set. -/
def restrict (hq : IsLocalHomeomorph q) (W : Set Y) (hW : IsOpen W) :
    TubeChart q ρ d ad Gα Gβ where
  O := C.O ∩ W
  U := C.U ∩ d ⁻¹' W
  V := C.V ∩ d ⁻¹' W
  Φ := C.Φ.restrOpen (q '' (C.O ∩ W)) (hq.isOpenMap _ (C.isOpen_O.inter hW))
  kind := C.kind
  w := C.w
  isOpen_O := C.isOpen_O.inter hW
  injOn_q := C.injOn_q.mono inter_subset_left
  source_eq := by
    rw [OpenPartialHomeomorph.restrOpen_source, C.source_eq]
    exact inter_eq_right.mpr (image_mono inter_subset_left)
  smooth := by
    rw [OpenPartialHomeomorph.coe_restrOpen, OpenPartialHomeomorph.restrOpen_source]
    exact C.smooth.mono inter_subset_left
  smooth_symm := C.smooth_symm.mono (fun _ hx => hx.1)
  isOpen_U := C.isOpen_U.inter (hW.preimage d.continuous)
  isOpen_V := C.isOpen_V.inter (hW.preimage d.continuous)
  U_sub := inter_subset_left.trans C.U_sub
  V_sub := inter_subset_left.trans C.V_sub
  preimage_eq := by rw [preimage_inter, C.preimage_eq, union_inter_distrib_right]
  sheet_α := fun y hy => by
    refine Iff.trans ?_ (C.sheet_α y hy.1)
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz.1, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, ⟨hz, hy.2⟩, rfl⟩
  sheet_β := fun y hy => by
    refine Iff.trans ?_ (C.sheet_β y hy.1)
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz.1, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, ⟨hz, hy.2⟩, rfl⟩
  level := fun y hy => C.level y hy.1
  side_α := fun z hz => C.side_α z hz.1
  side_β := fun z hz => C.side_β z hz.1
  mono := fun s t hs ht hst => C.mono s t hs.1 ht.1 hst

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.restrict_O, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chart.lean:155-156, lib 73afa41051ce.
@[simp] theorem restrict_O (hq : IsLocalHomeomorph q) (W : Set Y) (hW : IsOpen W) :
    (C.restrict hq W hW).O = C.O ∩ W := rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.coord_mem_target, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chart.lean:167-168, lib 73afa41051ce.
theorem coord_mem_target {y : Y} (hy : y ∈ C.O) : C.Φ (q y) ∈ C.Φ.target :=
  C.Φ.map_source (C.source_eq ▸ mem_image_of_mem q hy)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.continuousAt_coord, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chart.lean:170-172, lib 73afa41051ce.
theorem continuousAt_coord (hq : Continuous q) {y : Y} (hy : y ∈ C.O) :
    ContinuousAt (fun y => C.Φ (q y)) y :=
  (C.Φ.continuousAt (C.source_eq ▸ mem_image_of_mem q hy)).comp hq.continuousAt

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.symm_mem_image, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chart.lean:174-176, lib 73afa41051ce.
private theorem symm_mem_image {x : ℝ × ℝ × ℝ} (hx : x ∈ C.Φ.target) :
    C.Φ.symm x ∈ q '' C.O :=
  C.source_eq ▸ C.Φ.map_target hx

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.inv, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chart.lean:178-180, lib 73afa41051ce.
/-- The inverse of the chart, into `Y`. -/
def inv (hq : IsLocalHomeomorph q) [Nonempty Y] (x : ℝ × ℝ × ℝ) : Y :=
  (qChart hq C.isOpen_O C.injOn_q).symm (C.Φ.symm x)

end TubeChart
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology Filter
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y]
namespace TubeChart
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {ad : ArcData d} {Gα Gβ : Set Disk}
variable (C : TubeChart q ρ d ad Gα Gβ)
section Inv
variable (hq : IsLocalHomeomorph q) [Nonempty Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.inv_mem, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chart.lean:186-187, lib 73afa41051ce.
theorem inv_mem {x : ℝ × ℝ × ℝ} (hx : x ∈ C.Φ.target) : C.inv hq x ∈ C.O :=
  qChart_symm_mem hq C.isOpen_O C.injOn_q (C.symm_mem_image hx)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.q_inv, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chart.lean:189-190, lib 73afa41051ce.
theorem q_inv {x : ℝ × ℝ × ℝ} (hx : x ∈ C.Φ.target) : q (C.inv hq x) = C.Φ.symm x :=
  q_qChart_symm hq C.isOpen_O C.injOn_q (C.symm_mem_image hx)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.coord_inv, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chart.lean:192-193, lib 73afa41051ce.
theorem coord_inv {x : ℝ × ℝ × ℝ} (hx : x ∈ C.Φ.target) : C.Φ (q (C.inv hq x)) = x := by
  rw [C.q_inv hq hx, C.Φ.right_inv hx]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.inv_coord, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chart.lean:195-197, lib 73afa41051ce.
theorem inv_coord {y : Y} (hy : y ∈ C.O) : C.inv hq (C.Φ (q y)) = y := by
  rw [inv, C.Φ.left_inv (C.source_eq ▸ mem_image_of_mem q hy),
    qChart_symm_q hq C.isOpen_O C.injOn_q hy]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.continuousAt_inv, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chart.lean:199-202, lib 73afa41051ce.
theorem continuousAt_inv {x : ℝ × ℝ × ℝ} (hx : x ∈ C.Φ.target) :
    ContinuousAt (C.inv hq) x :=
  ((qChart hq C.isOpen_O C.injOn_q).continuousAt_symm (C.symm_mem_image hx)).comp
    (C.Φ.continuousAt_symm hx)

end Inv
end TubeChart
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology Filter
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y]
namespace TubeChart
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {ad : ArcData d} {Gα Gβ : Set Disk}
variable (C : TubeChart q ρ d ad Gα Gβ)
variable {C}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.mem_U_of_mem, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chart.lean:208-215, lib 73afa41051ce.
/-- Parameters of `Gα` over the chart lie in the `α`-patch. -/
theorem mem_U_of_mem (hG : ArcNbhds ad Gα Gβ) {z : Disk} (hz : z ∈ Gα) (h : d z ∈ C.O) :
    z ∈ C.U := by
  have h' : z ∈ d ⁻¹' C.O := h
  rw [C.preimage_eq] at h'
  rcases h' with h' | h'
  · exact h'
  · exact absurd (C.V_sub h') (disjoint_left.mp hG.disjoint hz)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.mem_V_of_mem, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chart.lean:217-224, lib 73afa41051ce.
/-- Parameters of `Gβ` over the chart lie in the `β`-patch. -/
theorem mem_V_of_mem (hG : ArcNbhds ad Gα Gβ) {z : Disk} (hz : z ∈ Gβ) (h : d z ∈ C.O) :
    z ∈ C.V := by
  have h' : z ∈ d ⁻¹' C.O := h
  rw [C.preimage_eq] at h'
  rcases h' with h' | h'
  · exact absurd (C.U_sub h') (disjoint_right.mp hG.disjoint hz)
  · exact h'

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.coord_γ, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chart.lean:226-233, lib 73afa41051ce.
/-- The arc lies on the `a`-axis of the chart. -/
theorem coord_γ (hG : ArcNbhds ad Gα Gβ) {t : unitInterval} (h : ad.γ t ∈ C.O) :
    (C.Φ (q (ad.γ t))).2 = 0 := by
  have hU : ad.α t ∈ C.U := mem_U_of_mem hG (hG.α_mem t) h
  have hV : ad.β t ∈ C.V := mem_V_of_mem hG (hG.β_mem t) (by rw [← ad.γ_eq_β]; exact h)
  have h1 := ((C.sheet_α _ h).mp ⟨ad.α t, hU, rfl⟩).1
  have h2 := ((C.sheet_β _ h).mp ⟨ad.β t, hV, (ad.γ_eq_β t).symm⟩).1
  exact Prod.ext h2 h1

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.side_γ, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chart.lean:235-238, lib 73afa41051ce.
/-- The arc lies on the side of the walls carrying the sheets. -/
theorem side_γ (hG : ArcNbhds ad Gα Gβ) {t : unitInterval} (h : ad.γ t ∈ C.O) :
    C.kind.side C.w (C.Φ (q (ad.γ t))).1 :=
  ((C.sheet_α _ h).mp ⟨ad.α t, mem_U_of_mem hG (hG.α_mem t) h, rfl⟩).2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.exists_γ_of_axis, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chart.lean:240-248, lib 73afa41051ce.
/-- Points of the `a`-axis on the sheet side are points of the arc. -/
theorem exists_γ_of_axis (hG : ArcNbhds ad Gα Gβ) {y : Y} (hy : y ∈ C.O)
    (hb : (C.Φ (q y)).2.1 = 0) (hc : (C.Φ (q y)).2.2 = 0)
    (hside : C.kind.side C.w (C.Φ (q y)).1) : ∃ t, y = ad.γ t := by
  obtain ⟨z, hz, rfl⟩ := (C.sheet_α y hy).mpr ⟨hc, hside⟩
  obtain ⟨w, hw, hwz⟩ := (C.sheet_β _ hy).mpr ⟨hb, hside⟩
  have hne : z ≠ w := fun h => disjoint_left.mp hG.disjoint (C.U_sub hz) (h ▸ C.V_sub hw)
  obtain ⟨t, rfl, -⟩ := hG.collide_α z (C.U_sub hz) w hne hwz.symm
  exact ⟨t, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.tubeChart_exists_pos_mem, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chart.lean:250-260, lib 73afa41051ce.
/-- An open neighbourhood of `0` in `[0, 1]` contains a positive point. -/
private theorem tubeChart_exists_pos_mem {S : Set unitInterval} (hS : S ∈ 𝓝 (0 : unitInterval)) :
    ∃ s ∈ S, (0 : unitInterval) < s := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hS
  have h0 : (0 : ℝ) ≤ min (ε / 2) 1 := le_min (by positivity) zero_le_one
  refine ⟨⟨min (ε / 2) 1, h0, min_le_right _ _⟩, hball ?_, ?_⟩
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero,
      abs_of_nonneg h0]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  · show (0 : ℝ) < min (ε / 2) 1
    exact lt_min (half_pos hε) one_pos

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.tubeChart_exists_lt_one_mem, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chart.lean:262-272, lib 73afa41051ce.
/-- An open neighbourhood of `1` in `[0, 1]` contains a point below `1`. -/
private theorem tubeChart_exists_lt_one_mem {S : Set unitInterval}
    (hS : S ∈ 𝓝 (1 : unitInterval)) : ∃ s ∈ S, s < (1 : unitInterval) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hS
  have h0 : (0 : ℝ) ≤ min (ε / 2) 1 := le_min (by positivity) zero_le_one
  refine ⟨⟨1 - min (ε / 2) 1, by linarith [min_le_right (ε / 2) 1], by linarith⟩, hball ?_, ?_⟩
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_one, sub_sub_cancel_left,
      abs_neg, abs_of_nonneg h0]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  · show 1 - min (ε / 2) 1 < (1 : ℝ)
    linarith [lt_min (half_pos hε) one_pos]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.kind_of_γ_zero, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chart.lean:274-294, lib 73afa41051ce.
/-- A chart through the start of the arc is a start chart with its wall at the start. -/
theorem kind_of_γ_zero [T2Space Y] (hd : GoodImmersion q ρ d) (hG : ArcNbhds ad Gα Gβ)
    (h : ad.γ 0 ∈ C.O) : C.kind = .start ∧ (C.Φ (q (ad.γ 0))).1 = C.w := by
  have hedge : C.kind.edge C.w (C.Φ (q (ad.γ 0))).1 :=
    (C.level _ h).mp ((level_γ_iff hd ad 0).mpr (Or.inl rfl))
  obtain ⟨s, hs, hs0⟩ := tubeChart_exists_pos_mem
    ((C.isOpen_O.preimage ad.continuous_γ).mem_nhds h)
  have hmono := C.mono 0 s h hs hs0
  have hside := side_γ hG hs (C := C)
  cases hk : C.kind with
  | interior =>
    rw [hk] at hedge
    exact False.elim hedge
  | start =>
    rw [hk] at hedge
    exact ⟨rfl, hedge⟩
  | finish =>
    rw [hk] at hedge hside
    simp only [ChartKind.edge, ChartKind.side] at hedge hside
    exfalso
    linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.kind_of_γ_one, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chart.lean:296-316, lib 73afa41051ce.
/-- A chart through the end of the arc is a finish chart with its wall at the end. -/
theorem kind_of_γ_one [T2Space Y] (hd : GoodImmersion q ρ d) (hG : ArcNbhds ad Gα Gβ)
    (h : ad.γ 1 ∈ C.O) : C.kind = .finish ∧ (C.Φ (q (ad.γ 1))).1 = C.w := by
  have hedge : C.kind.edge C.w (C.Φ (q (ad.γ 1))).1 :=
    (C.level _ h).mp ((level_γ_iff hd ad 1).mpr (Or.inr rfl))
  obtain ⟨s, hs, hs1⟩ := tubeChart_exists_lt_one_mem
    ((C.isOpen_O.preimage ad.continuous_γ).mem_nhds h)
  have hmono := C.mono s 1 hs h hs1
  have hside := side_γ hG hs (C := C)
  cases hk : C.kind with
  | interior =>
    rw [hk] at hedge
    exact False.elim hedge
  | start =>
    rw [hk] at hedge hside
    simp only [ChartKind.edge, ChartKind.side] at hedge hside
    exfalso
    linarith
  | finish =>
    rw [hk] at hedge
    exact ⟨rfl, hedge⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.tubeChart_eventually_side_edge, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chart.lean:318-333, lib 73afa41051ce.
/-- Off the walls, the sheet side is an open condition. -/
private theorem tubeChart_eventually_side_edge {X : Type*} [TopologicalSpace X] (k : ChartKind)
    (w : ℝ) {f : X → ℝ} {p : X} (hf : ContinuousAt f p) (hs : k.side w (f p))
    (he : ¬ k.edge w (f p)) : ∀ᶠ y in 𝓝 p, k.side w (f y) ∧ ¬ k.edge w (f y) := by
  cases k with
  | interior => exact Filter.Eventually.of_forall fun _ => ⟨trivial, id⟩
  | start =>
    simp only [ChartKind.edge, ChartKind.side] at hs he ⊢
    have hlt : w < f p := lt_of_le_of_ne hs (Ne.symm he)
    filter_upwards [Filter.Tendsto.eventually hf (lt_mem_nhds hlt)] with y hy
    exact ⟨hy.le, hy.ne'⟩
  | finish =>
    simp only [ChartKind.edge, ChartKind.side] at hs he ⊢
    have hlt : f p < w := lt_of_le_of_ne hs he
    filter_upwards [Filter.Tendsto.eventually hf (gt_mem_nhds hlt)] with y hy
    exact ⟨hy.le, hy.ne⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.eventually_side, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chart.lean:335-350, lib 73afa41051ce.
/-- Near an interior point of the arc, the whole chart lies strictly on the sheet side of
its walls, off the level. -/
theorem eventually_side [T2Space Y] (hq : Continuous q) (hd : GoodImmersion q ρ d)
    (hG : ArcNbhds ad Gα Gβ) {s : unitInterval} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (h : ad.γ s ∈ C.O) :
    ∀ᶠ y in 𝓝 (ad.γ s), y ∈ C.O ∧ C.kind.side C.w (C.Φ (q y)).1 ∧ ρ (q y) ≠ 0 := by
  have hρ : ρ (q (ad.γ s)) ≠ 0 := fun h0 => by
    rcases (level_γ_iff hd ad s).mp h0 with h0 | h0
    · exact hs0 h0
    · exact hs1 h0
  have hcont : ContinuousAt (fun y => (C.Φ (q y)).1) (ad.γ s) :=
    continuous_fst.continuousAt.comp (C.continuousAt_coord hq h)
  have hev := tubeChart_eventually_side_edge C.kind C.w hcont (side_γ hG h)
    (fun he => hρ ((C.level _ h).mpr he))
  filter_upwards [C.isOpen_O.mem_nhds h, hev] with y hy hy'
  exact ⟨hy, hy'.1, fun h0 => hy'.2 ((C.level y hy).mp h0)⟩

end TubeChart
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end
end

end
