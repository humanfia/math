-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/P157/Model.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.TubeChart

/-
Ported to o209 by session x0827 from this LOT tree, o157 (parent of o209),
branch x0781 at commit c56162101101, file
Submission/Obl/br3_rw_point_excess_supercritical_window_gain/Model.lean.
Only the module and namespace prefix is renamed (to ...window_gain_narrow.P157);
all original attribution comments below are kept unchanged.
-/
namespace Submission.Obl.br3_ren_wang.SupercriticalChart.P157

/-- The exact configuration predicate used by the frozen R/A families. -/
def Cfg (ρ η s d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane) : Prop := by
  classical
  exact P.Nonempty ∧
    (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) ∧
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) ∧
    (∀ (z : Plane) (R : ℝ), ρ ≤ R → R ≤ 1 →
      ((P.filter (fun x => dist x z ≤ R)).card : ℝ) ≤ ρ ^ (-η) * R ^ d * P.card) ∧
    0 < m ∧
    (∀ x ∈ P, (T x).card = m ∧
      (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
      (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧
      (∀ (z : Plane) (R : ℝ), ρ ≤ R → R ≤ 1 →
        (((T x).filter (fun l => dist l z ≤ R)).card : ℝ) ≤
          ρ ^ (-η) * R ^ s * (T x).card) ∧
      (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ))

/-- The fixed-parameter R estimate, including its arbitrary output loss. -/
def RwEstimate (s d b : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < D → ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      Cfg ρ η s d P m T → c * ρ ^ (-b + α) * m ≤ ((P.biUnion T).card : ℝ)

/-- The actual physical hypotheses which make a straightened tube an R
configuration. Point separation and rectangle nonconcentration are explicit;
they must be verified after any collision or restriction step. -/
structure TubeConfiguration (ρ r η s d : ℝ) (anchor : Plane)
    (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane) : Prop where
  nonempty : P.Nonempty
  point_horizontal : ∀ x ∈ P, |x 0| ≤ 1
  point_tube : ∀ x ∈ P, |x 1 - anchor 0 * x 0 - anchor 1| ≤ r
  point_sep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
    ρ / r ≤ dist (tubePoint r anchor x) (tubePoint r anchor y)
  point_nc : ∀ (z : Plane) (R : ℝ), ρ / r ≤ R → R ≤ 1 →
    ((P.filter (fun x => |x 0 - z 0| ≤ R ∧
      |x 1 - z 1 - anchor 0 * (x 0 - z 0)| ≤ r * R)).card : ℝ) ≤
        (ρ / r) ^ (-η) * R ^ d * P.card
  mass_pos : 0 < m
  fiber_card : ∀ x ∈ P, (T x).card = m
  line_box : ∀ x ∈ P, ∀ l ∈ T x, |l 0 - anchor 0| ≤ r ∧ |l 1 - anchor 1| ≤ r
  line_sep : ∀ x ∈ P, ∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l'
  line_nc : ∀ x ∈ P, ∀ (z : Plane) (R : ℝ), ρ / r ≤ R → R ≤ 1 →
    (((T x).filter (fun l => dist l z ≤ r * R)).card : ℝ) ≤
      (ρ / r) ^ (-η) * R ^ s * (T x).card
  incident : ∀ x ∈ P, ∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ

end Submission.Obl.br3_ren_wang.SupercriticalChart.P157
