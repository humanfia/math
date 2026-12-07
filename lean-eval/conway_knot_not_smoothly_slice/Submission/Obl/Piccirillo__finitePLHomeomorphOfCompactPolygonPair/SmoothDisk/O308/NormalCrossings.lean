import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O308.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O308.Collisions
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O308.Immersion

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_double_cover_embedded_disk_descent
open Set Topology
variable {Y : Type*} [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_embedded_disk_descent.NormalCrossings, obligation o308, Submission/Obl/hs_double_cover_embedded_disk_descent/NormalCrossings.lean:11-29, lib 73afa41051ce.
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
--   Submission.Obl.hs_double_cover_embedded_disk_descent.FiniteDiagram, obligation o308, Submission/Obl/hs_double_cover_embedded_disk_descent/NormalCrossings.lean:31-34, lib 73afa41051ce.
/-- A finite regular diagram, the data between successive surgeries. -/
def FiniteDiagram (q : Y → E) (ρ : E → ℝ) (d : C(Disk, Y)) : Prop :=
  GoodImmersion q ρ d ∧ NormalCrossings q ρ d ∧
    Finite (ConnectedComponents (collisionPairs id d))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_embedded_disk_descent.diagramComplexity, obligation o308, Submission/Obl/hs_double_cover_embedded_disk_descent/NormalCrossings.lean:36-38, lib 73afa41051ce.
/-- The number of connected ordered double-curve components. -/
noncomputable def diagramComplexity (d : C(Disk, Y)) : ℕ :=
  Nat.card (ConnectedComponents (collisionPairs id d))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_embedded_disk_descent.levelDisk_of_finite_diagram_reduction, obligation o308, Submission/Obl/hs_double_cover_embedded_disk_descent/NormalCrossings.lean:40-59, lib 73afa41051ce.
/-- The final induction is independent of the details of circle and arc surgery. -/
theorem levelDisk_of_finite_diagram_reduction [T2Space Y]
    {q : Y → E} {ρ : E → ℝ} (hq : IsLocalHomeomorph q)
    (hstart : ∃ d : C(Disk, Y), FiniteDiagram q ρ d)
    (hstep : ∀ d : C(Disk, Y), FiniteDiagram q ρ d → ¬ Function.Injective d →
      ∃ e : C(Disk, Y), FiniteDiagram q ρ e ∧ diagramComplexity e < diagramComplexity d) :
    LevelDisk q ρ := by
  classical
  let P : ℕ → Prop := fun n => ∃ d : C(Disk, Y), FiniteDiagram q ρ d ∧ diagramComplexity d = n
  have hex : ∃ n, P n := by
    obtain ⟨d, hd⟩ := hstart
    exact ⟨diagramComplexity d, d, hd, rfl⟩
  obtain ⟨d, hd, hn⟩ := Nat.find_spec hex
  have hi : Function.Injective d := by
    by_contra hni
    obtain ⟨e, he, hlt⟩ := hstep d hd hni
    have hmin := Nat.find_min' hex (show P (diagramComplexity e) from ⟨e, he, rfl⟩)
    rw [← hn] at hmin
    exact (not_lt_of_ge hmin) hlt
  exact ⟨d, hd.1.to_goodDisk hq hi⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_embedded_disk_descent.descent_of_finite_position_and_reduction, obligation o308, Submission/Obl/hs_double_cover_embedded_disk_descent/NormalCrossings.lean:61-75, lib 73afa41051ce.
/-- The complete covering-space glue: the only remaining inputs are relative
finite position and a strict reduction of a nonembedded finite diagram. -/
theorem descent_of_finite_position_and_reduction
    {X : Type*} [TopologicalSpace X] [T2Space Y]
    {q : Y → E} {p : X → Y} {ρ : E → ℝ}
    (hq : IsLocalHomeomorph q) (hp : IsCoveringMapOn p (range p))
    (hc : ∀ y ∈ range p, Nat.card ↥(p ⁻¹' {y}) = 2)
    (hposition : ∀ d : C(Disk, Y), GoodImmersion q ρ d →
      ∃ e : C(Disk, Y), FiniteDiagram q ρ e)
    (hstep : ∀ d : C(Disk, Y), FiniteDiagram q ρ d → ¬ Function.Injective d →
      ∃ e : C(Disk, Y), FiniteDiagram q ρ e ∧ diagramComplexity e < diagramComplexity d)
    (h : LevelDisk (q ∘ p) ρ) : LevelDisk q ρ := by
  obtain ⟨d, hd⟩ := h
  apply levelDisk_of_finite_diagram_reduction hq _ hstep
  exact hposition _ (hd.project_goodImmersion hp hc)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_double_cover_embedded_disk_descent
end

end
