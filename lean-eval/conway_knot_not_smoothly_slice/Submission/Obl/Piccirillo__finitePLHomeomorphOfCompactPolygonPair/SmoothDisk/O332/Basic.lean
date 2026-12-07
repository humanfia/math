import Mathlib

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.E, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Basic.lean:10-10, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308/x0564, Basic.lean, Immersion.lean,
--     and NormalCrossings.lean.
abbrev E := EuclideanSpace ℝ (Fin 3)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.Disk, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Basic.lean:11-11, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308/x0564, Basic.lean, Immersion.lean,
--     and NormalCrossings.lean.
abbrev Disk := ↥(Metric.closedBall (0 : ℂ) 1)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.Essential, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Basic.lean:13-17, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308/x0564, Basic.lean, Immersion.lean,
--     and NormalCrossings.lean.
/-- The boundary loop, read in the regular level, does not extend to a disk. -/
def Essential {Y : Type*} [TopologicalSpace Y] (q : Y → E) (ρ : E → ℝ)
    (d : C(Disk, Y)) : Prop :=
  ¬ ∃ c : C(Disk, {x : E | ρ x = 0}),
    ∀ z : Disk, ‖(z : ℂ)‖ = 1 → (c z : E) = q (d z)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Topology
variable {Y : Type*} [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersedCharts, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Basic.lean:21-31, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308/x0564, Basic.lean, Immersion.lean,
--     and NormalCrossings.lean.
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
--   Submission.Obl.hs_neat_double_immersion_normal_position.AtMostDouble, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Basic.lean:33-35, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308/x0564, Basic.lean, Immersion.lean,
--     and NormalCrossings.lean.
/-- Every fiber of a map has at most two points, without any cardinality convention. -/
def AtMostDouble {A B : Type*} (f : A → B) : Prop :=
  ∀ z w u : A, f z = f w → f z = f u → z = w ∨ z = u ∨ w = u

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.GoodImmersion, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Basic.lean:37-41, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308/x0564, Basic.lean, Immersion.lean,
--     and NormalCrossings.lean.
/-- The properties retained between double-curve surgeries. -/
def GoodImmersion (q : Y → E) (ρ : E → ℝ) (d : C(Disk, Y)) (requireEssential : Bool := true) : Prop :=
  AtMostDouble d ∧
    (∀ z : Disk, ρ (q (d z)) = 0 ↔ ‖(z : ℂ)‖ = 1) ∧
    (if requireEssential then Essential q ρ d else True) ∧ ImmersedCharts q ρ d

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.NormalCrossings, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Basic.lean:43-61, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308/x0564, Basic.lean, Immersion.lean,
--     and NormalCrossings.lean.
/-- At every double point the two sheets are the two coordinate planes. At the
boundary they are the two half-planes with their edges in the level surface.
The two open parameter patches contain all preimages of the ambient patch. -/
def NormalCrossings (q : Y → E) (ρ : E → ℝ) (d : C(Disk, Y)) : Prop :=
  ∀ z w : Disk, z ≠ w → d z = d w →
    ∃ (U V : Set Disk) (O : Set Y) (φ : OpenPartialHomeomorph E (ℂ × ℝ)),
      IsOpen U ∧ IsOpen V ∧ z ∈ U ∧ w ∈ V ∧ Disjoint U V ∧
      InjOn d U ∧ InjOn d V ∧ d ⁻¹' O = U ∪ V ∧
      IsOpen O ∧ d z ∈ O ∧ InjOn q O ∧ q '' O = φ.source ∧
      φ (q (d z)) = (0, 0) ∧
      ContDiffOn ℝ (↑(⊤ : ENat)) φ φ.source ∧
      ContDiffOn ℝ (↑(⊤ : ENat)) φ.symm φ.target ∧
      (‖(z : ℂ)‖ < 1 → ∀ x ∈ O,
        (x ∈ d '' U ↔ (φ (q x)).2 = 0) ∧
        (x ∈ d '' V ↔ (φ (q x)).1.im = 0)) ∧
      (‖(z : ℂ)‖ = 1 → ∀ x ∈ O,
        (x ∈ d '' U ↔ (φ (q x)).2 = 0 ∧ (φ (q x)).1.re ≤ 0) ∧
        (x ∈ d '' V ↔ (φ (q x)).1.im = 0 ∧ (φ (q x)).1.re ≤ 0) ∧
        (ρ (q x) = 0 ↔ (φ (q x)).1.re = 0))

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end

end
