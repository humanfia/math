
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ImmersedCharts, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Immersion.lean:15-25, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/Immersion.lean (namespace renamed).
/-- A local smooth sheet of a disk, including its neat boundary chart. -/
def ImmersedCharts (q : Y → E) (ρ : E → ℝ) (d : C(Disk, Y)) : Prop :=
  ∀ z : Disk, ∃ (U : Set Disk) (O : Set Y) (φ : OpenPartialHomeomorph E (ℂ × ℝ)),
    IsOpen U ∧ z ∈ U ∧ InjOn d U ∧ MapsTo d U O ∧
    IsOpen O ∧ d z ∈ O ∧ InjOn q O ∧ q '' O = φ.source ∧
      ContDiffOn ℝ (↑(⊤ : ENat)) φ φ.source ∧
      ContDiffOn ℝ (↑(⊤ : ENat)) φ.symm φ.target ∧
      (‖(z : ℂ)‖ < 1 → ∀ x ∈ O, (x ∈ d '' U ↔ (φ (q x)).2 = 0)) ∧
      (‖(z : ℂ)‖ = 1 → ∀ x ∈ O,
        (x ∈ d '' U ↔ (φ (q x)).2 = 0 ∧ (φ (q x)).1.re ≤ 0) ∧
        (ρ (q x) = 0 ↔ (φ (q x)).1.re = 0))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.AtMostDouble, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Immersion.lean:27-29, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/Immersion.lean (namespace renamed).
/-- Every fiber of a map has at most two points, without any cardinality convention. -/
def AtMostDouble {A B : Type*} (f : A → B) : Prop :=
  ∀ z w u : A, f z = f w → f z = f u → z = w ∨ z = u ∨ w = u

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.GoodImmersion, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Immersion.lean:31-35, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/Immersion.lean (namespace renamed).
/-- The properties retained between double-curve surgeries. -/
def GoodImmersion (q : Y → E) (ρ : E → ℝ) (d : C(Disk, Y)) : Prop :=
  AtMostDouble d ∧
    (∀ z : Disk, ρ (q (d z)) = 0 ↔ ‖(z : ℂ)‖ = 1) ∧
    Essential q ρ d ∧ ImmersedCharts q ρ d

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

end
