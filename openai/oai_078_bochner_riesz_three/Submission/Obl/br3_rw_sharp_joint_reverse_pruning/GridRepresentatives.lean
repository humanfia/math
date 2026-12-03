/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/GridRepresentatives.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.TubeChart
import Submission.Obl.br3_rw_critical_endpoint.Cells
import Submission.Obl.br3_discrete_high_low.Packing

/-!
# Actual grid representatives and their populations

The accepted endpoint representative is reused. Each representative belongs
to the original set. Point representatives retain their integer population;
line representatives will be used without weights.
-/

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

open Finset
open scoped BigOperators

noncomputable abbrev grid := Submission.Obl.br3_rw_critical_endpoint.Boot.cell

noncomputable def gridRep (S : Finset Plane) (δ : ℝ) (x : Plane) : Plane :=
  Submission.Obl.br3_rw_critical_endpoint.Boot.cellRep S δ (grid δ x)

noncomputable def gridReps (S : Finset Plane) (δ : ℝ) : Finset Plane := by
  classical
  exact S.image (gridRep S δ)

noncomputable def gridMass (S : Finset Plane) (δ : ℝ) (x : Plane) : ℕ :=
  Submission.Obl.br3_rw_critical_endpoint.Boot.cellMass S δ x

theorem gridRep_spec {S : Finset Plane} {δ : ℝ} {x : Plane} (hx : x ∈ S) :
    gridRep S δ x ∈ S ∧ grid δ (gridRep S δ x) = grid δ x :=
  Submission.Obl.br3_rw_critical_endpoint.Boot.cellRep_spec ⟨x, hx, rfl⟩

theorem gridReps_subset (S : Finset Plane) (δ : ℝ) : gridReps S δ ⊆ S := by
  classical
  intro r hr
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
  exact (gridRep_spec hx).1

theorem gridRep_fixed {S : Finset Plane} {δ : ℝ} {r : Plane}
    (hr : r ∈ gridReps S δ) : gridRep S δ r = r := by
  classical
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
  exact congrArg (Submission.Obl.br3_rw_critical_endpoint.Boot.cellRep S δ)
    ((gridRep_spec hx).2)

theorem gridRep_fiber {S : Finset Plane} {δ : ℝ} {r : Plane}
    (hr : r ∈ gridReps S δ) :
    S.filter (fun x => gridRep S δ x = r) = S.filter (fun x => grid δ x = grid δ r) := by
  classical
  ext x
  simp only [mem_filter]
  constructor
  · rintro ⟨hx, hxr⟩
    exact ⟨hx, ((gridRep_spec hx).2).symm.trans (congrArg (grid δ) hxr)⟩
  · rintro ⟨hx, hxr⟩
    refine ⟨hx, ?_⟩
    calc
      gridRep S δ x = gridRep S δ r := by unfold gridRep; rw [hxr]
      _ = r := gridRep_fixed hr

theorem gridMass_pos {S : Finset Plane} {δ : ℝ} {r : Plane}
    (hr : r ∈ gridReps S δ) : 0 < gridMass S δ r :=
  Submission.Obl.br3_rw_critical_endpoint.Boot.cellMass_pos (gridReps_subset S δ hr)

theorem gridMass_le_card (S : Finset Plane) (δ : ℝ) (r : Plane) :
    gridMass S δ r ≤ S.card := card_filter_le _ _

theorem gridMass_rep {S : Finset Plane} {δ : ℝ} {x : Plane} (hx : x ∈ S) :
    gridMass S δ (gridRep S δ x) = gridMass S δ x := by
  unfold gridMass Submission.Obl.br3_rw_critical_endpoint.Boot.cellMass
  have hc : Submission.Obl.br3_rw_critical_endpoint.Boot.cell δ (gridRep S δ x) =
      Submission.Obl.br3_rw_critical_endpoint.Boot.cell δ x := (gridRep_spec hx).2
  rw [hc]

/-- Summing representative values with their original populations is exactly
the sum over all actual points, evaluated at their representatives. -/
theorem sum_gridReps_mass (S : Finset Plane) (δ : ℝ) (F : Plane → ℝ) :
    (∑ r ∈ gridReps S δ, (gridMass S δ r : ℝ) * F r) =
      ∑ x ∈ S, F (gridRep S δ x) := by
  classical
  have hsum := sum_fiberwise_of_maps_to
    (fun x (hx : x ∈ S) => mem_image_of_mem (gridRep S δ) hx) (fun x => F (gridRep S δ x))
  change (∑ r ∈ gridReps S δ, ∑ x ∈ S.filter (fun x => gridRep S δ x = r),
    F (gridRep S δ x)) = _ at hsum
  rw [← hsum]
  apply sum_congr rfl
  intro r hr
  calc
    _ = ∑ _x ∈ S.filter (fun x => gridRep S δ x = r), F r := by
      rw [sum_const]
      rw [gridRep_fiber hr]
      simp only [gridMass, Submission.Obl.br3_rw_critical_endpoint.Boot.cellMass,
        nsmul_eq_mul]
    _ = _ := sum_congr rfl (fun _ hx => by rw [(mem_filter.mp hx).2])

/-- Squared representative weights equal the actual point collision count. -/
theorem gridMass_square_sum (S : Finset Plane) (δ : ℝ) :
    (∑ r ∈ gridReps S δ, (gridMass S δ r : ℝ) ^ 2) =
      ∑ x ∈ S, (gridMass S δ x : ℝ) := by
  have h := sum_gridReps_mass S δ (fun x => (gridMass S δ x : ℝ))
  calc
    _ = ∑ x ∈ S, (gridMass S δ (gridRep S δ x) : ℝ) := by simpa only [← sq] using h
    _ = _ := sum_congr rfl (fun x hx => by rw [gridMass_rep hx])

/-- The endpoint's modulo-four separation lemma is applied at twice the fine
mesh. Fine modulo-eight colors therefore give separation beyond five meshes. -/
noncomputable def gridColor (δ : ℝ) (x : Plane) : ZMod 8 × ZMod 8 :=
  ((grid δ x).1, (grid δ x).2)

private theorem grid_double (δ : ℝ) (x : Plane) :
    (grid (2 * δ) x).1 = (grid δ x).1 / 2 ∧
      (grid (2 * δ) x).2 = (grid δ x).2 / 2 := by
  have hi (i : Fin 2) : ⌊x i / (2 * δ)⌋ = ⌊x i / δ⌋ / 2 := by
    rw [show x i / (2 * δ) = (x i / δ) / 2 by ring]
    exact Int.floor_div_natCast (x i / δ) 2
  exact ⟨hi 0, hi 1⟩

theorem gridColor_separated {δ : ℝ} (hδ : 0 < δ) {x y : Plane}
    (hcolor : gridColor δ x = gridColor δ y) (hne : grid δ x ≠ grid δ y) :
    5 * δ ≤ dist x y := by
  have hm₀ : (grid δ x).1 % 8 = (grid δ y).1 % 8 :=
    (ZMod.intCast_eq_intCast_iff' _ _ 8).mp (congrArg Prod.fst hcolor)
  have hm₁ : (grid δ x).2 % 8 = (grid δ y).2 % 8 :=
    (ZMod.intCast_eq_intCast_iff' _ _ 8).mp (congrArg Prod.snd hcolor)
  obtain ⟨hx₀, hx₁⟩ := grid_double δ x
  obtain ⟨hy₀, hy₁⟩ := grid_double δ y
  have hne' : grid (2 * δ) x ≠ grid (2 * δ) y := by
    intro heq
    have heq₀ := congrArg Prod.fst heq
    have heq₁ := congrArg Prod.snd heq
    rw [hx₀, hy₀] at heq₀
    rw [hx₁, hy₁] at heq₁
    apply hne
    apply Prod.ext <;> omega
  have hc₀ : (grid (2 * δ) x).1 % 4 = (grid (2 * δ) y).1 % 4 := by
    rw [hx₀, hy₀]; omega
  have hc₁ : (grid (2 * δ) x).2 % 4 = (grid (2 * δ) y).2 % 4 := by
    rw [hx₁, hy₁]; omega
  have h := Submission.Obl.br3_rw_critical_endpoint.Boot.three_lt_dist_of_cells
    (by positivity : 0 < 2 * δ) hne' hc₀ hc₁
  linarith

theorem gridReps_cell_injective {S : Finset Plane} {δ : ℝ} {r t : Plane}
    (hr : r ∈ gridReps S δ) (ht : t ∈ gridReps S δ) (hcell : grid δ r = grid δ t) :
    r = t := by
  calc
    r = gridRep S δ r := (gridRep_fixed hr).symm
    _ = gridRep S δ t := by unfold gridRep; rw [hcell]
    _ = t := gridRep_fixed ht

/-- Each of the sixty-four color classes is separated at five times the
fine mesh, using actual points from the original set. -/
theorem gridReps_color_separated {S : Finset Plane} {δ : ℝ} (hδ : 0 < δ)
    (c : ZMod 8 × ZMod 8) :
    ∀ r ∈ (gridReps S δ).filter (fun x => gridColor δ x = c),
    ∀ t ∈ (gridReps S δ).filter (fun x => gridColor δ x = c),
      r ≠ t → 5 * δ ≤ dist r t := by
  classical
  intro r hr t ht hne
  exact gridColor_separated hδ ((mem_filter.mp hr).2.trans (mem_filter.mp ht).2.symm)
    (fun hc => hne (gridReps_cell_injective (mem_filter.mp hr).1 (mem_filter.mp ht).1 hc))

/-- A separated attached family contributes only a fixed number of lines
to any fine cell. The global union need not be separated. -/
theorem grid_cell_card_le_of_separated {δ : ℝ} (hδ : 0 < δ) (S : Finset Plane)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y) (c : ℤ × ℤ) :
    ((S.filter (fun x => grid δ x = c)).card : ℝ) ≤ 400 := by
  classical
  by_cases hnon : (S.filter (fun x => grid δ x = c)).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hnon
    have hsub : S.filter (fun x => grid δ x = c) ⊆
        S.filter (fun x => dist x x₀ ≤ 2 * δ) := by
      intro x hx
      refine mem_filter.mpr ⟨(mem_filter.mp hx).1, ?_⟩
      exact (Submission.Obl.br3_rw_critical_endpoint.Boot.dist_lt_of_cell_eq hδ
        ((mem_filter.mp hx).2.trans (mem_filter.mp hx₀).2.symm)).le
    have hpack := Submission.Obl.br3_discrete_high_low.separated_ball_card hδ
      (by linarith : δ ≤ 2 * δ) S hsep x₀
    have heq : 2 * δ / δ = 2 := by field_simp
    rw [heq] at hpack
    norm_num at hpack
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans (by exact_mod_cast hpack)
  · rw [not_nonempty_iff_eq_empty.mp hnon, card_empty, Nat.cast_zero]
    norm_num

/-- Using the union's actual representatives loses only a constant in
each separated pencil, despite arbitrarily large global line collisions. -/
theorem card_le_gridRep_image {δ : ℝ} (hδ : 0 < δ) (S U : Finset Plane)
    (hSU : S ⊆ U) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y) :
    (S.card : ℝ) ≤ 400 * ((S.image (gridRep U δ)).card : ℝ) := by
  classical
  have hfiber r (hr : r ∈ S.image (gridRep U δ)) :
      ((S.filter (fun x => gridRep U δ x = r)).card : ℝ) ≤ 400 := by
    obtain ⟨x₀, hx₀, rfl⟩ := mem_image.mp hr
    have hsub : S.filter (fun x => gridRep U δ x = gridRep U δ x₀) ⊆
        S.filter (fun x => grid δ x = grid δ x₀) := by
      intro x hx
      refine mem_filter.mpr ⟨(mem_filter.mp hx).1, ?_⟩
      exact ((gridRep_spec (hSU (mem_filter.mp hx).1)).2).symm.trans
        ((congrArg (grid δ) (mem_filter.mp hx).2).trans (gridRep_spec (hSU hx₀)).2)
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans
      (grid_cell_card_le_of_separated hδ S hsep (grid δ x₀))
  calc
    (S.card : ℝ) = ∑ r ∈ S.image (gridRep U δ),
        ((S.filter (fun x => gridRep U δ x = r)).card : ℝ) := by
      exact_mod_cast card_eq_sum_card_image (gridRep U δ) S
    _ ≤ ∑ _r ∈ S.image (gridRep U δ), (400 : ℝ) := sum_le_sum hfiber
    _ = _ := by simp; ring

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
