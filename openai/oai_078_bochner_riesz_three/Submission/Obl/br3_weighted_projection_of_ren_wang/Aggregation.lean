import Mathlib
import Submission.Obl.br3_weighted_projection_of_ren_wang.Grid
import Submission.Obl.br3_weighted_projection_of_ren_wang.Frostman
import Submission.Obl.br3_weighted_projection_of_ren_wang.Graph

namespace Submission.Obl.br3_weighted_projection_of_ren_wang

open Finset

/-- Aggregate into cells and select parity classes. The weights on the
selected original vertices still control all spatial occupancies. -/
theorem aggregate_graph {ρ η d s : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η)
    (hd : 0 ≤ d) (hd2 : d ≤ 2) (hs : 0 ≤ s) (hs2 : s ≤ 2)
    (X : Finset Plane) (μ : Plane → ℝ) (B : Finset ℕ) (ν a : ℕ → ℝ)
    (R : Plane → ℕ → Prop)
    (hX : ∀ x ∈ X, 0 ≤ μ x ∧ |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hμ : ∑ x ∈ X, μ x = 1)
    (hB : ∀ b ∈ B, 0 ≤ ν b ∧ |a b| ≤ 1)
    (hν : ∑ b ∈ B, ν b = 1)
    (hFX : ∀ z r, ρ ≤ r → r ≤ 1 →
      ∑ x ∈ X.filter (fun x => dist x z ≤ r), μ x ≤ ρ ^ (-η) * r ^ d)
    (hFB : ∀ t r, ρ ≤ r → r ≤ 1 →
      ∑ b ∈ B.filter (fun b => |a b - t| ≤ r), ν b ≤ ρ ^ (-η) * r ^ s)
    (hG : ρ ^ η ≤ edgeMass X B μ ν R) :
    ∃ (P : Finset Plane) (D : Finset ℕ) (w : Plane → ℝ) (u : ℕ → ℝ),
      P ⊆ X ∧ D ⊆ B ∧
      (∀ x ∈ P, 0 ≤ w x) ∧ (∑ x ∈ P, w x ≤ 1) ∧
      (∀ b ∈ D, 0 ≤ u b) ∧ (∑ b ∈ D, u b ≤ 1) ∧
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) ∧
      (∀ b ∈ D, ∀ b' ∈ D, b ≠ b' → ρ ≤ |a b - a b'|) ∧
      ((P.card : ℝ) ≤ 16 / ρ ^ 2) ∧ ((D.card : ℝ) ≤ 4 / ρ) ∧
      (∀ z r, ρ ≤ r →
        ∑ x ∈ P.filter (fun x => dist x z ≤ r), w x ≤ 9 * ρ ^ (-η) * r ^ d) ∧
      (∀ t r, ρ ≤ r →
        ∑ b ∈ D.filter (fun b => |a b - t| ≤ r), u b ≤ 9 * ρ ^ (-η) * r ^ s) ∧
      ρ ^ η / 8 ≤ edgeMass P D w u R := by
  classical
  let qX := pointCell ρ
  let qB := fun b => scalarCell ρ (a b)
  let w := cellWeight X qX μ
  let u := cellWeight B qB ν
  obtain ⟨P₀, D₀, hPX, hDB, hPinj, hDinj, hPcover, hDcover, hedge⟩ :=
    select_bipartite_cells X B qX qB μ ν
      (fun x b => if R x b then 1 else 0)
      (fun x hx => (hX x hx).1) (fun b hb => (hB b hb).1)
  have hedge' : edgeMass X B μ ν R ≤ edgeMass P₀ D₀ w u R := by
    simpa only [edgeMass, w, u, mul_ite, mul_one, mul_zero] using hedge
  have hw : ∀ x, 0 ≤ w x := cellWeight_nonneg X qX μ (fun x hx => (hX x hx).1)
  have hu : ∀ b, 0 ≤ u b := cellWeight_nonneg B qB ν (fun b hb => (hB b hb).1)
  have hw1 : ∑ x ∈ P₀, w x = 1 := (sum_cellWeight X P₀ qX μ hPinj hPcover.ge).trans hμ
  have hu1 : ∑ b ∈ D₀, u b = 1 := (sum_cellWeight B D₀ qB ν hDinj hDcover.ge).trans hν
  obtain ⟨c, e, hcolor⟩ := select_graph_colors P₀ D₀ (pointColor ρ)
    (fun b => slopeColor ρ (a b)) w u R
  let P := P₀.filter (fun x => pointColor ρ x = c)
  let D := D₀.filter (fun b => slopeColor ρ (a b) = e)
  have hPP₀ : P ⊆ P₀ := filter_subset _ _
  have hDD₀ : D ⊆ D₀ := filter_subset _ _
  have hPX' : P ⊆ X := hPP₀.trans hPX
  have hDB' : D ⊆ B := hDD₀.trans hDB
  have hPcard : (P₀.card : ℝ) ≤ 16 / ρ ^ 2 := by
    rw [← card_image_of_injOn hPinj, hPcover]
    exact pointCell_card hρ hρ1 X (fun x hx => (hX x hx).2)
  have hDcard : (D₀.card : ℝ) ≤ 4 / ρ := by
    rw [← card_image_of_injOn hDinj, hDcover]
    exact scalarCell_card hρ hρ1 B a (fun b hb => (hB b hb).2)
  refine ⟨P, D, w, u, hPX', hDB', (fun x _ => hw x),
    mass_subset_le_one (fun x _ => hw x) hw1.le hPP₀, (fun b _ => hu b),
    mass_subset_le_one (fun b _ => hu b) hu1.le hDD₀, ?_, ?_,
    (Nat.cast_le.mpr (card_le_card hPP₀)).trans hPcard,
    (Nat.cast_le.mpr (card_le_card hDD₀)).trans hDcard, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    apply pointCell_separated hρ
    · exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    · intro hcell
      exact hxy (hPinj (hPP₀ hx) (hPP₀ hy) hcell)
  · intro b hb b' hb' hbb'
    apply scalarCell_separated hρ
    · exact (mem_filter.mp hb).2.trans (mem_filter.mp hb').2.symm
    · intro hcell
      exact hbb' (hDinj (hDD₀ hb) (hDD₀ hb') hcell)
  · intro z r hr
    apply le_trans (sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ hPP₀) (fun x _ _ => hw x))
    exact cell_frostman X P₀ qX id μ hρ hρ1 hη hd hd2
      (fun x hx => (hX x hx).1) hμ.le hPinj
      (fun x _ y _ hcell => (pointCell_close hρ hcell).le) hFX z r hr
  · intro t r hr
    apply le_trans (sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ hDD₀) (fun b _ _ => hu b))
    have hFB' : ∀ t r, ρ ≤ r → r ≤ 1 →
        ∑ b ∈ B.filter (fun b => dist (a b) t ≤ r), ν b ≤ ρ ^ (-η) * r ^ s := by
      simpa only [Real.dist_eq] using hFB
    simpa only [Real.dist_eq] using
      (cell_frostman B D₀ qB a ν hρ hρ1 hη hs hs2
        (fun b hb => (hB b hb).1) hν.le hDinj
        (fun b _ b' _ hcell => by
          rw [Real.dist_eq]
          exact (scalarCell_close hρ hcell).le.trans (by linarith)) hFB' t r hr)
  · have hcolor' : edgeMass P₀ D₀ w u R ≤ 8 * edgeMass P D w u R := by
      norm_num [P, D, Fintype.card_fun] at hcolor
      exact hcolor
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr (by linarith)

end Submission.Obl.br3_weighted_projection_of_ren_wang
