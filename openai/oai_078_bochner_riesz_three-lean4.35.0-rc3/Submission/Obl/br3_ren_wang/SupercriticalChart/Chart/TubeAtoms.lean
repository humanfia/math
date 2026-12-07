-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- SupercriticalChart/Chart/TubeAtoms.lean; existing attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 5a0d1d75a70ed279384f67557d4ab83d20e1752a.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Chart/TubeAtoms.lean.
-- Original attribution and proof retained; owned namespace/imports adapted.
import Submission.Obl.br3_ren_wang.SupercriticalChart.Chart.Prune
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.CanonicalPencils
import Submission.Obl.br3_ren_wang.SupercriticalChart.Chart.TubePoint
import Submission.Obl.br3_ren_wang.SupercriticalChart.Chart.Retained

/-!
# The retained atoms of a zoomed tube and their chart counts

Own code of session x0827. The atoms of a tube `κ` are the retained incidences `(x, l)`,
`l ∈ W x`, of the ORIGINAL incidence space `IΩ P T` whose tube key is `κ`; the chart maps are
`chartPt` and `chartLn`. This is the input format of a chart regularization on old atoms
(`H : Finset Ω`, `pt ln : Ω → Plane`). We prove:

* `card_tubeAtoms_filter`: atom counts are sums of retained row counts;
* `tube_atoms_ball_count`: the atoms with chart point in a chart ball of radius `r` number at
  most `81 H μ`, where `H` caps the canonical degrees at a spatial level `a` fitting the ball
  (`48 · 2^{-N a₀} r ≤ 2^{-N a}`) and `μ` caps the tube rows;
* `tube_atoms_line_count`: at a chart point, the atoms with chart line in a ball of radius `r`
  are at most `Apen r^S` of the atoms at that chart point;
* `rowIn_le_canonical` and `tubes_of_point_le`: rows of a tube are at most `7 μ_k` and a point
  meets at most `7 F_k` tubes, where `μ_k` and `F_k` are the level-`k` pencil cell population
  and cell count (x0781's `canonical_population_caps`, ported in `P157.CanonicalPencils`).
-/

namespace Submission.Obl.br3_ren_wang.SupercriticalChart.Chart

open scoped BigOperators
open Finset
open Submission.Lib.BR3Incidence (residual)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
open Submission.Obl.br3_ren_wang.SupercriticalChart.P157
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI (IΩ incPairs mem_incPairs)
open scoped Classical

variable {N a₀ k : ℕ} {σ : ℝ} {P : Finset Plane} {T W : Plane → Finset Plane}

/-- The retained atoms of a tube, on the original incidence space. -/
noncomputable def tubeAtoms (N a₀ k : ℕ) (P : Finset Plane) (T W : Plane → Finset Plane)
    (κ : (Fin 2 → ℤ) × (ℤ × ℤ)) : Finset (IΩ P T) :=
  Finset.univ.filter (fun ω => ω.1.2 ∈ W ω.1.1 ∧ tubeKey N a₀ k P ω.1.1 ω.1.2 = κ)

/-- Atom counts of a tube cut out by a predicate of the point and the line are sums of retained
row counts. -/
theorem card_tubeAtoms_filter (hW : ∀ x ∈ P, W x ⊆ T x) (κ : (Fin 2 → ℤ) × (ℤ × ℤ))
    (S : Plane → Plane → Prop) :
    (((tubeAtoms N a₀ k P T W κ).filter (fun ω => S ω.1.1 ω.1.2)).card : ℝ) =
      ∑ x ∈ P, (((W x).filter (fun l => tubeKey N a₀ k P x l = κ ∧ S x l)).card : ℝ) := by
  have h := sum_IΩ (P := P) (T := T)
    (fun x l => if l ∈ W x ∧ tubeKey N a₀ k P x l = κ ∧ S x l then (1 : ℝ) else 0)
  have hl : (((tubeAtoms N a₀ k P T W κ).filter (fun ω => S ω.1.1 ω.1.2)).card : ℝ) =
      ∑ ω : IΩ P T, if ω.1.2 ∈ W ω.1.1 ∧ tubeKey N a₀ k P ω.1.1 ω.1.2 = κ ∧ S ω.1.1 ω.1.2
        then (1 : ℝ) else 0 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext ω
    simp only [tubeAtoms, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  rw [hl, h]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfil : (T x).filter (fun l => l ∈ W x ∧ tubeKey N a₀ k P x l = κ ∧ S x l) =
      (W x).filter (fun l => tubeKey N a₀ k P x l = κ ∧ S x l) := by
    ext l
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨-, hlW, hk, hS⟩
      exact ⟨hlW, hk, hS⟩
    · rintro ⟨hlW, hk, hS⟩
      exact ⟨hW x hx hlW, hlW, hk, hS⟩
  rw [hfil]

/-- The number of atoms of a tube is its retained mass. -/
theorem card_tubeAtoms (hW : ∀ x ∈ P, W x ⊆ T x) (κ : (Fin 2 → ℤ) × (ℤ × ℤ)) :
    ((tubeAtoms N a₀ k P T W κ).card : ℝ) = tubeMass N a₀ k P W κ := by
  have h := sum_IΩ (P := P) (T := T)
    (fun x l => if l ∈ W x ∧ tubeKey N a₀ k P x l = κ then (1 : ℝ) else 0)
  have hl : ((tubeAtoms N a₀ k P T W κ).card : ℝ) =
      ∑ ω : IΩ P T, if ω.1.2 ∈ W ω.1.1 ∧ tubeKey N a₀ k P ω.1.1 ω.1.2 = κ
        then (1 : ℝ) else 0 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, tubeAtoms, Finset.sum_filter]
  rw [hl, h]
  unfold tubeMass rowIn
  apply Finset.sum_congr rfl
  intro x hx
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfil : (T x).filter (fun l => l ∈ W x ∧ tubeKey N a₀ k P x l = κ) =
      (W x).filter (fun l => tubeKey N a₀ k P x l = κ) := by
    ext l
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨-, hlW, hk⟩
      exact ⟨hlW, hk⟩
    · rintro ⟨hlW, hk⟩
      exact ⟨hW x hx hlW, hlW, hk⟩
  rw [hfil]

/-- Chart point balls of a tube: at most `81 H μ` atoms, at a spatial level `a` fitting the
ball whose canonical degrees are at most `H`. -/
theorem tube_atoms_ball_count (hW : ∀ x ∈ P, W x ⊆ T x)
    (hTbox : ∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1)
    (μ : ℕ) (hμ : ∀ x ∈ P, ∀ κ, rowIn N a₀ k P W κ x ≤ μ)
    {a : ℕ} {H r : ℝ} (hσ : 0 < σ) (hσr : σ ≤ r) (hH : 0 ≤ H)
    (hfit : 48 * cside N a₀ * r ≤ mesh N a)
    (hinc : ∀ x ∈ P, ∀ l ∈ W x, |residual x l| ≤ smesh N k * mesh N a)
    (hdeg : ∀ c ∈ P.image (blockGrid N a), ∀ j : ℤ × ℤ,
      ((P.filter (fun x => blockGrid N a x = c ∧ j ∈ (W x).image
        (canonicalCell (smesh N k * mesh N a) (smesh N k)
          (Coarse.rep P (blockGrid N a) c)))).card : ℝ) ≤ H)
    (κ : (Fin 2 → ℤ) × (ℤ × ℤ)) (z : Plane) :
    (((tubeAtoms N a₀ k P T W κ).filter
        (fun ω => dist (chartPt N a₀ k σ P ω.1.1 ω.1.2) z ≤ r)).card : ℝ) ≤ 81 * H * μ := by
  rw [card_tubeAtoms_filter hW κ (fun x l => dist (chartPt N a₀ k σ P x l) z ≤ r)]
  by_cases hκ : ∃ x ∈ P, ∃ l ∈ W x, tubeKey N a₀ k P x l = κ
  · have hM : (0 : ℝ) < (2 : ℝ) ^ (N * a) := by positivity
    have hmesh : mesh N a = 1 / (2 : ℝ) ^ (N * a) := rfl
    have hc0 := cside_pos N a₀
    have hr0 : 0 < r := hσ.trans_le hσr
    refine tube_ball_weight_le (M := (2 : ℝ) ^ (N * a)) hW hTbox μ hμ hκ hσ hσr hM hH
      ?_ ?_ ?_ ?_ z
    · rw [hmesh] at hfit
      rw [le_div_iff₀ hM] at hfit
      nlinarith
    · rw [← hmesh]
      nlinarith
    · simpa only [hmesh] using hinc
    · intro c hc j
      exact hdeg c hc j
  · push Not at hκ
    have h0 : ∀ x ∈ P, (W x).filter (fun l => tubeKey N a₀ k P x l = κ ∧
        dist (chartPt N a₀ k σ P x l) z ≤ r) = ∅ := by
      intro x hx
      apply Finset.filter_eq_empty_iff.mpr
      intro l hl hcond
      exact hκ x hx l hl hcond.1
    rw [Finset.sum_eq_zero (fun x hx => by rw [h0 x hx, Finset.card_empty, Nat.cast_zero])]
    have := Nat.cast_nonneg (α := ℝ) μ
    positivity

/-- Chart line balls at a chart point of a tube: at most `Apen r^S` of the atoms at that chart
point, when nonempty tube rows are at least `μmin` long and original pencils have at most
`Apen r^S μmin` lines in each slope interval of length `4 r 2^{-Nk}`. -/
theorem tube_atoms_line_count (hW : ∀ x ∈ P, W x ⊆ T x) {μmin : ℕ}
    {κ : (Fin 2 → ℤ) × (ℤ × ℤ)}
    (hrow : ∀ x ∈ P, ∀ l ∈ W x, tubeKey N a₀ k P x l = κ → μmin ≤ rowIn N a₀ k P W κ x)
    {r Apen S : ℝ} (hσ : 0 < σ) (hσr : σ ≤ r)
    (hpen : ∀ x ∈ P, ∀ c : ℝ,
      (((T x).filter (fun l => |l 0 - c| ≤ 2 * r * smesh N k)).card : ℝ) ≤ Apen * r ^ S * μmin)
    (hA : 0 ≤ Apen * r ^ S) (y ζ : Plane) :
    (((tubeAtoms N a₀ k P T W κ).filter (fun ω => chartPt N a₀ k σ P ω.1.1 ω.1.2 = y ∧
        dist (chartLn N a₀ k σ P ω.1.1 ω.1.2) ζ ≤ r)).card : ℝ) ≤
      Apen * r ^ S * (((tubeAtoms N a₀ k P T W κ).filter
        (fun ω => chartPt N a₀ k σ P ω.1.1 ω.1.2 = y)).card : ℝ) := by
  have e1 := card_tubeAtoms_filter (N := N) (a₀ := a₀) (k := k) hW κ
    (fun x l => chartPt N a₀ k σ P x l = y ∧ dist (chartLn N a₀ k σ P x l) ζ ≤ r)
  have e2 := card_tubeAtoms_filter (N := N) (a₀ := a₀) (k := k) hW κ
    (fun x l => chartPt N a₀ k σ P x l = y)
  have key := tube_line_weight_le (σ := σ) hW hrow hσ hσr hpen hA y ζ
  convert key using 2
  · convert e1
  · convert e2

/-- The `R`-grid cells of x0781's pencil fragmentation are the level-`k` block cells. -/
theorem cell_eq_iff_blockGrid {l l' : Plane} :
    Submission.Obl.br3_rw_critical_endpoint.Boot.cell (smesh N k) l =
        Submission.Obl.br3_rw_critical_endpoint.Boot.cell (smesh N k) l' ↔
      blockGrid N k l = blockGrid N k l' := by
  have hdiv : ∀ v : ℝ, v / smesh N k = (2 : ℝ) ^ (N * k) * v := by
    intro v
    unfold smesh
    rw [one_div, div_inv_eq_mul, mul_comm]
  unfold Submission.Obl.br3_rw_critical_endpoint.Boot.cell blockGrid
  simp only [hdiv, Prod.mk.injEq]
  constructor
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩

/-- The image of a pencil under the level-`k` block cells and under x0781's `R`-cells have the
same size. -/
theorem card_image_cell_eq (L : Finset Plane) :
    (L.image (Submission.Obl.br3_rw_critical_endpoint.Boot.cell (smesh N k))).card =
      (L.image (blockGrid N k)).card := by
  apply Finset.card_bij (fun c hc => blockGrid N k (Classical.choose (Finset.mem_image.mp hc)))
  · intro c hc
    exact Finset.mem_image_of_mem _ (Classical.choose_spec (Finset.mem_image.mp hc)).1
  · intro c hc c' hc' h
    have h1 := (Classical.choose_spec (Finset.mem_image.mp hc)).2
    have h2 := (Classical.choose_spec (Finset.mem_image.mp hc')).2
    rw [← h1, ← h2]
    exact (cell_eq_iff_blockGrid (N := N) (k := k)).mpr h
  · intro g hg
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hg
    refine ⟨Submission.Obl.br3_rw_critical_endpoint.Boot.cell (smesh N k) l,
      Finset.mem_image_of_mem _ hl, ?_⟩
    have hc := Finset.mem_image_of_mem
      (Submission.Obl.br3_rw_critical_endpoint.Boot.cell (smesh N k)) hl
    have h1 := (Classical.choose_spec (Finset.mem_image.mp hc)).2
    exact (cell_eq_iff_blockGrid (N := N) (k := k)).mp h1

/-- Rows of a tube are at most `7 μ_k`, where `μ_k` is the common population of the level-`k`
cells of the original pencil. -/
theorem rowIn_le_canonical {ρ : ℝ} (hW : ∀ x ∈ P, W x ⊆ T x)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1) (hinc : ∀ x ∈ P, ∀ l ∈ T x, |residual x l| ≤ ρ)
    (hρ : ρ ≤ twidth N a₀ k) {μk : ℕ}
    (hreg : ∀ x ∈ P, ∀ l ∈ T x, ((T x).filter (fun z => blockGrid N k z = blockGrid N k l)).card = μk)
    (κ : (Fin 2 → ℤ) × (ℤ × ℤ)) {x : Plane} (hx : x ∈ P) :
    (rowIn N a₀ k P W κ x : ℝ) ≤ 7 * μk := by
  have hq : cellRep N a₀ P x ∈ P := by
    unfold cellRep
    exact (Coarse.rep_spec (Finset.mem_image_of_mem (blockGrid N a₀) hx)).1
  have hcaps := CanonicalPencils.canonical_population_caps (twidth_pos N a₀ k) (smesh_pos N k)
    (cside_pos N a₀).le (cside_le_one N a₀) rfl (hPbox _ hq)
    (by rw [abs_sub_comm]; exact abs_sub_cellRep hx 0) (T x)
    ((T x).image (Submission.Obl.br3_rw_critical_endpoint.Boot.cell (smesh N k))).card μk
    (fun l hl => (hinc x hx l hl).trans hρ) rfl (by
      intro c hc
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
      rw [← hreg x hx l hl]
      congr 1
      ext z
      simp only [Finset.mem_filter]
      exact and_congr_right (fun _ => cell_eq_iff_blockGrid))
  refine le_trans ?_ (hcaps.2 κ.2)
  unfold rowIn
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro l hl
  obtain ⟨hlW, hk⟩ := Finset.mem_filter.mp hl
  refine Finset.mem_filter.mpr ⟨hW x hx hlW, ?_⟩
  have h2 : tubeTag N a₀ k P x l = κ.2 := congrArg Prod.snd hk
  exact h2

/-- A point meets at most `7 F_k` tubes, where `F_k` is the number of level-`k` cells of its
original pencil. -/
theorem tubes_of_point_le {ρ : ℝ} (hW : ∀ x ∈ P, W x ⊆ T x)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1) (hinc : ∀ x ∈ P, ∀ l ∈ T x, |residual x l| ≤ ρ)
    (hρ : ρ ≤ twidth N a₀ k) {μk : ℕ}
    (hreg : ∀ x ∈ P, ∀ l ∈ T x, ((T x).filter (fun z => blockGrid N k z = blockGrid N k l)).card = μk)
    {x : Plane} (hx : x ∈ P) :
    (((W x).image (tubeKey N a₀ k P x)).card : ℝ) ≤ 7 * ((T x).image (blockGrid N k)).card := by
  have hq : cellRep N a₀ P x ∈ P := by
    unfold cellRep
    exact (Coarse.rep_spec (Finset.mem_image_of_mem (blockGrid N a₀) hx)).1
  have hcaps := CanonicalPencils.canonical_population_caps (twidth_pos N a₀ k) (smesh_pos N k)
    (cside_pos N a₀).le (cside_le_one N a₀) rfl (hPbox _ hq)
    (by rw [abs_sub_comm]; exact abs_sub_cellRep hx 0) (T x)
    ((T x).image (Submission.Obl.br3_rw_critical_endpoint.Boot.cell (smesh N k))).card μk
    (fun l hl => (hinc x hx l hl).trans hρ) rfl (by
      intro c hc
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
      rw [← hreg x hx l hl]
      congr 1
      ext z
      simp only [Finset.mem_filter]
      exact and_congr_right (fun _ => cell_eq_iff_blockGrid))
  have h1 := hcaps.1
  rw [card_image_cell_eq] at h1
  refine le_trans ?_ h1
  apply Nat.cast_le.mpr
  -- the tube key of `x` is determined by the tube tag
  have himg : (W x).image (tubeKey N a₀ k P x) =
      ((W x).image (canonicalCell (twidth N a₀ k) (smesh N k) (cellRep N a₀ P x))).image
        (fun t => (blockGrid N a₀ x, t)) := by
    rw [Finset.image_image]
    rfl
  rw [himg]
  refine (Finset.card_image_le).trans ?_
  apply Finset.card_le_card
  exact Finset.image_subset_image (hW x hx)

end Submission.Obl.br3_ren_wang.SupercriticalChart.Chart
