import Mathlib

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_double_cover_embedded_disk_descent
open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_embedded_disk_descent.E, obligation o308, Submission/Obl/hs_double_cover_embedded_disk_descent/Basic.lean:9-9, lib 73afa41051ce.
abbrev E := EuclideanSpace ℝ (Fin 3)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_embedded_disk_descent.Disk, obligation o308, Submission/Obl/hs_double_cover_embedded_disk_descent/Basic.lean:10-10, lib 73afa41051ce.
abbrev Disk := ↥(Metric.closedBall (0 : ℂ) 1)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_embedded_disk_descent.Essential, obligation o308, Submission/Obl/hs_double_cover_embedded_disk_descent/Basic.lean:12-16, lib 73afa41051ce.
/-- The boundary loop, read in the regular level, does not extend to a disk. -/
def Essential {Y : Type*} [TopologicalSpace Y] (q : Y → E) (ρ : E → ℝ)
    (d : C(Disk, Y)) : Prop :=
  ¬ ∃ c : C(Disk, {x : E | ρ x = 0}),
    ∀ z : Disk, ‖(z : ℂ)‖ = 1 → (c z : E) = q (d z)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_embedded_disk_descent.NeatCharts, obligation o308, Submission/Obl/hs_double_cover_embedded_disk_descent/Basic.lean:18-28, lib 73afa41051ce.
/-- Smooth plane charts at interior points and neat half-plane charts at the boundary. -/
def NeatCharts {Y : Type*} [TopologicalSpace Y] (q : Y → E) (ρ : E → ℝ)
    (d : C(Disk, Y)) : Prop :=
  ∀ z : Disk, ∃ (O : Set Y) (φ : OpenPartialHomeomorph E (ℂ × ℝ)),
    IsOpen O ∧ d z ∈ O ∧ InjOn q O ∧ q '' O = φ.source ∧
      ContDiffOn ℝ (↑(⊤ : ENat)) φ φ.source ∧
      ContDiffOn ℝ (↑(⊤ : ENat)) φ.symm φ.target ∧
      (‖(z : ℂ)‖ < 1 → ∀ x ∈ O, (x ∈ range d ↔ (φ (q x)).2 = 0)) ∧
      (‖(z : ℂ)‖ = 1 → ∀ x ∈ O,
        (x ∈ range d ↔ (φ (q x)).2 = 0 ∧ (φ (q x)).1.re ≤ 0) ∧
        (ρ (q x) = 0 ↔ (φ (q x)).1.re = 0))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_embedded_disk_descent.GoodDisk, obligation o308, Submission/Obl/hs_double_cover_embedded_disk_descent/Basic.lean:30-35, lib 73afa41051ce.
/-- All the conditions on a particular disk in the frozen statement. -/
def GoodDisk {Y : Type*} [TopologicalSpace Y] (q : Y → E) (ρ : E → ℝ)
    (d : C(Disk, Y)) : Prop :=
  Function.Injective d ∧
    (∀ z : Disk, ρ (q (d z)) = 0 ↔ ‖(z : ℂ)‖ = 1) ∧
    Essential q ρ d ∧ NeatCharts q ρ d

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_embedded_disk_descent.LevelDisk, obligation o308, Submission/Obl/hs_double_cover_embedded_disk_descent/Basic.lean:37-39, lib 73afa41051ce.
/-- The existence condition in the frozen statement. -/
def LevelDisk {Y : Type*} [TopologicalSpace Y] (q : Y → E) (ρ : E → ℝ) : Prop :=
  ∃ d : C(Disk, Y), GoodDisk q ρ d

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_embedded_disk_descent.localHomeomorph_of_covering_range, obligation o308, Submission/Obl/hs_double_cover_embedded_disk_descent/Basic.lean:41-46, lib 73afa41051ce.
/-- A covering over its own range is a local homeomorphism everywhere. -/
theorem localHomeomorph_of_covering_range {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y}
    (hp : IsCoveringMapOn p (range p)) : IsLocalHomeomorph p := by
  apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
  simpa only [preimage_range] using hp.isLocalHomeomorphOn

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_double_cover_embedded_disk_descent
end

end
