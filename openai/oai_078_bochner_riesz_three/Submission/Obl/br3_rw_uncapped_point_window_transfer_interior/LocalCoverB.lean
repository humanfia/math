/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/LocalCoverB.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.CoarseB
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PencilCells
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointPopulation

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointWindow

open Finset
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)
open Submission.Obl.br3_rw_regularize (blockGrid)

/-- The local controlled-point estimate applies to the actual incidence
graph in a point-cell chart. The conclusion counts coarse chart line cells
and retains the original ratio of pencil mass to prefix-cell population. -/
theorem chart_covering_bound (N k p m J : ℕ)
    {s d b ψ ηB DB cB ρ r h A C : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hd : 0 < d) (hd2 : d ≤ 2)
    (hB : ∀ δ : ℝ, 0 < δ → δ < DB →
      ∀ (P : Finset Plane) (m' : ℕ) (T : Plane → Finset Plane),
        Cfg δ ηB s d P m' T → BinaryPrefixes δ ψ d P →
        cB * δ ^ (-b) * m' ≤ ((P.biUnion T).card : ℝ))
    (hcB : 0 ≤ cB) (hr : 0 < r) (hρ : 0 < ρ) (hρr : ρ ≤ r)
    (hh : h = 1 / (2 : ℝ) ^ (N * k)) (hρh : ρ ≤ h)
    (hincscale : ρ / (4 * r) ≤ h) (hDB : 3 * h < DB)
    (hA : 1 ≤ A) (hC : 1 ≤ C) (hCA : C * (6 : ℝ) ^ s ≤ A)
    (hp : 0 < p) (hm : 0 < m) (hJ : 1 ≤ J)
    (hloss : 128 * ((J : ℝ) * J) * A ≤ (3 * h) ^ (-ηB))
    (S : Finset Plane) (T : Plane → Finset Plane) (o : Plane)
    (hne : S.Nonempty) (hScard : S.card < 2 ^ J) (hmcard : m < 2 ^ J)
    (hcell : ∀ x ∈ S, ∀ i : Fin 2, 0 ≤ x i - o i ∧ x i - o i ≤ r)
    (hx0 : ∀ x ∈ S, |x 0| ≤ 1)
    (hT : ∀ x ∈ S, (T x).card = m ∧
      (∀ l ∈ T x, |l 0| ≤ 1) ∧
      Nonconcentrated ρ s C (T x) ∧
      (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ) ∧
      (∀ l ∈ T x, (T x |>.filter (fun l' => blockGrid N k l' = blockGrid N k l)).card ≤ p))
    (hpoint : Nonconcentrated h d A (S.image (pointChart r o)))
    (hprefix : ∀ Q : Finset Plane, Q ⊆ S.image (pointChart r o) →
      (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → 3 * h ≤ dist x y) →
      BinaryPrefixes (3 * h) ψ d Q) :
    cB * (3 * h) ^ (-b) * m / (7744 * J * p) ≤
      ((((S.biUnion T).image (pencilChart r o)).image
        (Submission.Obl.br3_rw_critical_endpoint.Boot.cell h)).card : ℝ) := by
  classical
  let Y := S.image (pointChart r o)
  let V := (S.biUnion T).image (pencilChart r o)
  let L : Plane → Finset Plane := fun y => (T (pointUnchart r o y)).image (pencilChart r o)
  have hhpos : 0 < h := by rw [hh]; positivity
  have hY : Y.Nonempty := hne.image _
  have hYcard : Y.card < 2 ^ J := by
    rw [card_image_of_injective _ (pointChart_injective hr o)]
    exact hScard
  have hYbox : ∀ y ∈ Y, |y 0| ≤ 1 ∧ |y 1| ≤ 1 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have hb := pointChart_box hr o x (hcell x hx)
    constructor
    · rw [abs_of_nonneg (hb 0).1]
      linarith [(hb 0).2]
    · rw [abs_of_nonneg (hb 1).1]
      linarith [(hb 1).2]
  have hVbox : ∀ l ∈ V, |l 0| ≤ 1 ∧ |l 1| ≤ 1 := by
    intro l hl
    obtain ⟨l', hl', rfl⟩ := mem_image.mp hl
    obtain ⟨x, hx, hlx⟩ := mem_biUnion.mp hl'
    exact pencilChart_box hr hρr o x l' (hcell x hx)
      ((hT x hx).2.1 l' hlx) ((hT x hx).2.2.2.1 l' hlx)
  have hL : ∀ y ∈ Y, L y ⊆ V ∧ (L y).card < 2 ^ J ∧ (m : ℝ) ≤ (L y).card ∧
      (∀ (z : Plane) (t : ℝ), h ≤ t →
        (((L y).filter (fun l => dist l z ≤ t)).card : ℝ) ≤ A * t ^ s * m) ∧
      (∀ l ∈ L y, |y 1 - l 0 * y 0 - l 1| ≤ h) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    dsimp only [L]
    simp only [pointUnchart_pointChart hr]
    have hcard : ((T x).image (pencilChart r o)).card = m := by
      rw [card_image_of_injective _ (pencilChart_injective hr o), (hT x hx).1]
    refine ⟨?_, by simpa only [hcard] using hmcard, by rw [hcard], ?_, ?_⟩
    · exact image_subset_image (subset_biUnion_of_mem T hx)
    · intro z t hht
      have hnc := (pencilChart_nonconcentrated hr hρ hρh hC hs.le o x (T x)
        (hx0 x hx) (hT x hx).2.2.2.1 (hT x hx).2.2.1).mono_constant hhpos hCA
      simpa only [hcard] using hnc.count_le hA hs.le z t hht
    · intro l hl
      obtain ⟨l', hl', rfl⟩ := mem_image.mp hl
      exact (incident hr o x l' ((hT x hx).2.2.2.1 l' hl')).trans hincscale
  have hlinecells : ∀ y ∈ Y, ∀ c : ℤ × ℤ,
      ((L y |>.filter (fun l => Submission.Obl.br3_rw_critical_endpoint.Boot.cell h l = c)).card : ℝ) ≤
        121 * p := by
    intro y hy c
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    change ((((T (pointUnchart r o (pointChart r o x))).image (pencilChart r o)).filter
      (fun l => Submission.Obl.br3_rw_critical_endpoint.Boot.cell h l = c)).card : ℝ) ≤ _
    rw [pointUnchart_pointChart hr, filter_image,
      card_image_of_injective _ (pencilChart_injective hr o), hh]
    exact pencilChart_cell_population_le N k p (hρh.trans_eq hh) o x (T x) (hx0 x hx)
      (hT x hx).2.2.2.1 (hT x hx).2.2.2.2 c
  have hbound := covering_bound_of_cell_populations hs hs1 hd hd2 hB hcB
    (δ := h) (h := h) (A := A) (μ := (m : ℝ)) (Q := 121 * p) (J := J)
    hhpos le_rfl hDB hA (Nat.cast_pos.mpr hm) (by positivity) hJ hloss
    Y hY hYbox hYcard hprefix (fun z t hht => hpoint.count_le hA hd.le z t hht)
    L V hVbox hL hlinecells
  have heq : 64 * (J : ℝ) * (121 * p) = 7744 * J * p := by ring
  rwa [heq] at hbound

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointWindow
