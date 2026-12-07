import Mathlib

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.E, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Basic.lean:17-17, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/{Basic,Collisions,Immersion,
--     NormalCrossings}.lean: the frozen disk conditions, packaged as definitions.
abbrev E := EuclideanSpace ℝ (Fin 3)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.Disk, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Basic.lean:18-18, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/{Basic,Collisions,Immersion,
--     NormalCrossings}.lean: the frozen disk conditions, packaged as definitions.
abbrev Disk := ↥(Metric.closedBall (0 : ℂ) 1)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.Essential, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Basic.lean:20-24, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/{Basic,Collisions,Immersion,
--     NormalCrossings}.lean: the frozen disk conditions, packaged as definitions.
/-- Circle surgery with a prescribed boundary retains its physical parametrization.
The boundary condition used here is injectivity on the rim. -/
def SimpleRim {Y : Type*} [TopologicalSpace Y] (q : Y → E) (d : C(Disk, Y)) : Prop :=
  InjOn (q ∘ d) {z : Disk | ‖(z : ℂ)‖ = 1}

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.collisionPairs, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Basic.lean:28-30, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/{Basic,Collisions,Immersion,
--     NormalCrossings}.lean: the frozen disk conditions, packaged as definitions.
/-- Ordered pairs of distinct parameter points with the same projected image. -/
def collisionPairs (p : X → Y) (d : C(Disk, X)) : Set (Disk × Disk) :=
  {zw | zw.1 ≠ zw.2 ∧ p (d zw.1) = p (d zw.2)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.collisionSwap, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Basic.lean:32-39, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/{Basic,Collisions,Immersion,
--     NormalCrossings}.lean: the frozen disk conditions, packaged as definitions.
/-- The involution on ordered double points exchanges the two branches. -/
def collisionSwap {p : X → Y} {d : C(Disk, X)} : collisionPairs p d ≃ₜ collisionPairs p d where
  toFun zw := ⟨(zw.1.2, zw.1.1), zw.2.1.symm, zw.2.2.symm⟩
  invFun zw := ⟨(zw.1.2, zw.1.1), zw.2.1.symm, zw.2.2.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.collisionSwap_ne, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Basic.lean:47-50, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/{Basic,Collisions,Immersion,
--     NormalCrossings}.lean: the frozen disk conditions, packaged as definitions.
theorem collisionSwap_ne {p : X → Y} {d : C(Disk, X)} (zw : collisionPairs p d) :
    collisionSwap zw ≠ zw := by
  intro h
  exact zw.2.1 (congrArg (fun t : collisionPairs p d => t.1.1) h).symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.AtMostDouble, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Basic.lean:52-54, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/{Basic,Collisions,Immersion,
--     NormalCrossings}.lean: the frozen disk conditions, packaged as definitions.
/-- Every fiber of a map has at most two points, without any cardinality convention. -/
def AtMostDouble {A B : Type*} (f : A → B) : Prop :=
  ∀ z w u : A, f z = f w → f z = f u → z = w ∨ z = u ∨ w = u

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.ImmersedCharts, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Basic.lean:56-66, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/{Basic,Collisions,Immersion,
--     NormalCrossings}.lean: the frozen disk conditions, packaged as definitions.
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
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.GoodImmersion, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Basic.lean:68-72, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/{Basic,Collisions,Immersion,
--     NormalCrossings}.lean: the frozen disk conditions, packaged as definitions.
/-- The properties retained between double-curve surgeries. -/
def GoodImmersion (q : Y → E) (ρ : E → ℝ) (d : C(Disk, Y)) : Prop :=
  AtMostDouble d ∧
    (∀ z : Disk, ρ (q (d z)) = 0 ↔ ‖(z : ℂ)‖ = 1) ∧
    ImmersedCharts q ρ d

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.NormalCrossings, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Basic.lean:74-92, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/{Basic,Collisions,Immersion,
--     NormalCrossings}.lean: the frozen disk conditions, packaged as definitions.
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

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.diagramComplexity, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Basic.lean:94-96, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/{Basic,Collisions,Immersion,
--     NormalCrossings}.lean: the frozen disk conditions, packaged as definitions.
/-- The number of connected ordered double-curve components. -/
noncomputable def diagramComplexity (d : C(Disk, Y)) : ℕ :=
  Nat.card (ConnectedComponents (collisionPairs id d))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.collision_boundary_iff, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Basic.lean:98-104, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/{Basic,Collisions,Immersion,
--     NormalCrossings}.lean: the frozen disk conditions, packaged as definitions.
/-- Neatness ensures a double curve never pairs a boundary parameter with an interior one. -/
theorem collision_boundary_iff {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}
    (hd : ∀ z : Disk, ρ (q (d z)) = 0 ↔ ‖(z : ℂ)‖ = 1)
    {zw : Disk × Disk} (hzw : zw ∈ collisionPairs id d) :
    ‖(zw.1 : ℂ)‖ = 1 ↔ ‖(zw.2 : ℂ)‖ = 1 := by
  rw [← hd zw.1, ← hd zw.2]
  exact Iff.of_eq (congrArg (fun x => ρ (q x) = 0) hzw.2)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end
end
