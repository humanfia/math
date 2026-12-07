/- Adapted from same LOT tree o141, x0512 branch, CellZoom.lean.
   Source: Submission/Obl/br3_rw_ahlfors_two_scale_gain/CellZoom.lean.
   Own code of session x0512; see API posts 2026-10-20T17:00Z and 16:47Z. -/
import Submission.Obl.br3_rw_original_marginal_robust_completion.Interfaces
import Submission.Obl.br3_rw_two_scale_projection_exclusion.CoreHelpers

namespace Submission.Obl.br3_rw_original_marginal_robust_completion

open Finset

def cellOrigin (r : ℝ) (i : Fin 2 → ℤ) : Plane :=
  WithLp.toLp 2 (fun j => (i j : ℝ) * r)

noncomputable def cellZoom (r : ℝ) (i : Fin 2 → ℤ) (x : Plane) : Plane :=
  r⁻¹ • (x - cellOrigin r i)

def cellUnzoom (r : ℝ) (i : Fin 2 → ℤ) (y : Plane) : Plane :=
  r • y + cellOrigin r i

theorem cellZoom_cellUnzoom {r : ℝ} (hr : 0 < r) (i : Fin 2 → ℤ) (y : Plane) :
    cellZoom r i (cellUnzoom r i y) = y := by
  simp only [cellZoom, cellUnzoom, add_sub_cancel_right, smul_smul,
    inv_mul_cancel₀ hr.ne', one_smul]

theorem cellUnzoom_cellZoom {r : ℝ} (hr : 0 < r) (i : Fin 2 → ℤ) (x : Plane) :
    cellUnzoom r i (cellZoom r i x) = x := by
  simp only [cellZoom, cellUnzoom, smul_smul, mul_inv_cancel₀ hr.ne', one_smul,
    sub_add_cancel]

theorem cellZoom_injective {r : ℝ} (hr : 0 < r) (i : Fin 2 → ℤ) :
    Function.Injective (cellZoom r i) := by
  intro x y h
  have hh := congrArg (cellUnzoom r i) h
  simpa only [cellUnzoom_cellZoom hr] using hh

theorem cellZoom_dist {r : ℝ} (hr : 0 < r) (i : Fin 2 → ℤ) (x y : Plane) :
    dist (cellZoom r i x) (cellZoom r i y) = dist x y / r := by
  rw [dist_eq_norm]
  simp only [cellZoom, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_eq_div, ← dist_eq_norm]

theorem cellZoom_coord {r : ℝ} (hr : 0 < r) (i : Fin 2 → ℤ) (x : Plane) (j : Fin 2) :
    cellZoom r i x j = x j / r - (i j : ℝ) := by
  simp [cellZoom, cellOrigin]
  field_simp

/-- The ORIGINAL floor cell zooms into the unit square. -/
theorem cellZoom_support {r : ℝ} (hr : 0 < r) {i : Fin 2 → ℤ} {x : Plane}
    (hx : (fun j : Fin 2 => ⌊x j / r⌋) = i) :
    ∀ j, cellZoom r i x j ∈ Set.Icc (0 : ℝ) 1 := by
  intro j
  have hlo := Int.floor_le (x j / r)
  have hhi := Int.lt_floor_add_one (x j / r)
  rw [congrFun hx j] at hlo hhi
  rw [cellZoom_coord hr]
  constructor <;> linarith

/-- Fine projections in a zoomed original cell differ by a constant shift
from the original fine projections. There is no new slope parameter. -/
theorem cellZoom_projection {r : ℝ} (hr : 0 < r) (i : Fin 2 → ℤ)
    (w : ℝ) (x : Plane) :
    (cellZoom r i x 1 - w * cellZoom r i x 0) / r =
      (x 1 - w * x 0) / (r * r) - ((i 1 : ℝ) - w * (i 0 : ℝ)) / r := by
  rw [cellZoom_coord hr, cellZoom_coord hr]
  field_simp
  ring

/-- A shifted floor loses at most a factor two in the fine projection
count, preserving the ORIGINAL point subset. -/
theorem cellZoom_projection_bins {r : ℝ} (hr : 0 < r) (i : Fin 2 → ℤ)
    (w : ℝ) (Q : Finset Plane) :
    (((Q.image (cellZoom r i)).image
      (fun y => ⌊(y 1 - w * y 0) / r⌋)).card : ℝ) ≤
        2 * (Q.image (fun x => ⌊(x 1 - w * x 0) / (r * r)⌋)).card := by
  classical
  rw [image_image]
  dsimp only [Function.comp_def]
  simp_rw [cellZoom_projection hr]
  exact Submission.Obl.br3_rw_two_scale_projection_exclusion.card_image_floor_sub_le
    Q (fun x => (x 1 - w * x 0) / (r * r)) (((i 1 : ℝ) - w * (i 0 : ℝ)) / r)

/-- Cell normalization uses exactly its original mass, including for a
nonuniform original point law. -/
theorem cellZoom_mass {r M : ℝ} (hr : 0 < r) (hM : 0 < M) (i : Fin 2 → ℤ)
    (Q : Finset Plane) (μ : Plane → ℝ) (hmass : (∑ x ∈ Q, μ x) = M) :
    (∑ y ∈ Q.image (cellZoom r i), μ (cellUnzoom r i y) / M) = 1 := by
  classical
  rw [sum_image (fun x _ y _ h => cellZoom_injective hr i h)]
  simp only [cellUnzoom_cellZoom hr, ← sum_div, hmass, div_self hM.ne']

/-- Actual conditional ball bounds push forward to a normalized d-dimensional
point law at the relative precision r. -/
theorem cellZoom_nc {r d C M : ℝ} (hr : 0 < r) (hM : 0 < M)
    (i : Fin 2 → ℤ) (Q : Finset Plane) (μ : Plane → ℝ)
    (hnc : ∀ (z : Plane) (R : ℝ), r * r ≤ R → R ≤ r →
      (∑ x ∈ Q.filter (fun x => dist x z ≤ R), μ x) ≤ C * (R / r) ^ d * M) :
    ∀ (z : Plane) (R : ℝ), r ≤ R → R ≤ 1 →
      (∑ y ∈ (Q.image (cellZoom r i)).filter (fun y => dist y z ≤ R),
        μ (cellUnzoom r i y) / M) ≤ C * R ^ d := by
  classical
  intro z R hrR hR1
  have hf : (Q.image (cellZoom r i)).filter (fun y => dist y z ≤ R) =
      (Q.filter (fun x => dist x (cellUnzoom r i z) ≤ r * R)).image
        (cellZoom r i) := by
    rw [filter_image]
    congr 1
    apply filter_congr
    intro x hx
    have hd : dist (cellZoom r i x) z = dist x (cellUnzoom r i z) / r := by
      simpa only [cellZoom_cellUnzoom hr] using cellZoom_dist hr i x (cellUnzoom r i z)
    rw [hd, div_le_iff₀ hr]
    constructor <;> intro h <;> nlinarith
  rw [hf, sum_image (fun x _ y _ h => cellZoom_injective hr i h)]
  simp only [cellUnzoom_cellZoom hr, ← sum_div]
  apply (div_le_iff₀ hM).mpr
  have H := hnc (cellUnzoom r i z) (r * R)
    (mul_le_mul_of_nonneg_left hrR hr.le)
    (by nlinarith)
  simpa only [mul_div_cancel_left₀ R hr.ne'] using H

/-- Transform a finite graph by changing only its point coordinate. -/
noncomputable def cellZoomGraph (r : ℝ) (i : Fin 2 → ℤ)
    (H : Finset (Plane × ℕ)) : Finset (Plane × ℕ) := by
  classical
  exact H.image fun p => (cellZoom r i p.1, p.2)

/-- Graph mass changes only by the normalization of the original point
cell. Direction tags and the original direction law are preserved. -/
theorem cellZoom_graph_mass {r M : ℝ} (hr : 0 < r) (i : Fin 2 → ℤ)
    (Q : Finset Plane) (B : Finset ℕ) (H : Finset (Plane × ℕ))
    (μ : Plane → ℝ) (ν : ℕ → ℝ) :
    (∑ p ∈ (cellZoomGraph r i H).filter
      (fun p => p.1 ∈ Q.image (cellZoom r i) ∧ p.2 ∈ B),
      (μ (cellUnzoom r i p.1) / M) * ν p.2) =
      (∑ p ∈ H.filter (fun p => p.1 ∈ Q ∧ p.2 ∈ B), μ p.1 * ν p.2) / M := by
  classical
  have hmem (x : Plane) : cellZoom r i x ∈ Q.image (cellZoom r i) ↔ x ∈ Q := by
    constructor
    · intro hx
      obtain ⟨y, hy, hxy⟩ := mem_image.mp hx
      have heq := cellZoom_injective hr i hxy
      simpa only [← heq] using hy
    · exact fun hx => mem_image_of_mem _ hx
  have hinj : Function.Injective (fun p : Plane × ℕ => (cellZoom r i p.1, p.2)) := by
    intro p q hpq
    have hfst := congrArg Prod.fst hpq
    have hsnd := congrArg Prod.snd hpq
    exact Prod.ext (cellZoom_injective hr i hfst) hsnd
  rw [cellZoomGraph, filter_image, sum_image (fun p _ q _ h => hinj h)]
  simp only [hmem, cellUnzoom_cellZoom hr,
    div_mul_eq_mul_div, ← sum_div]

/-- A projection cover at the original fine scale becomes a cover at the
relative precision, using the same slope and the same original points. -/
theorem cellZoom_cover {r : ℝ} (hr : 0 < r) (i : Fin 2 → ℤ)
    (w : ℝ) (Q : Finset Plane) (S : Finset ℝ)
    (hcover : ∀ x ∈ Q, ∃ c ∈ S, |x 1 - w * x 0 - c| ≤ r * r) :
    ∃ S' : Finset ℝ, S'.card ≤ S.card ∧ ∀ y ∈ Q.image (cellZoom r i),
      ∃ c ∈ S', |y 1 - w * y 0 - c| ≤ r := by
  classical
  let center : ℝ → ℝ := fun c => c / r - ((i 1 : ℝ) - w * (i 0 : ℝ))
  refine ⟨S.image center, card_image_le, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  obtain ⟨c, hc, hxc⟩ := hcover x hx
  refine ⟨center c, mem_image_of_mem _ hc, ?_⟩
  have heq : cellZoom r i x 1 - w * cellZoom r i x 0 - center c =
      (x 1 - w * x 0 - c) / r := by
    rw [cellZoom_coord hr, cellZoom_coord hr]
    dsimp [center]
    ring
  rw [heq, abs_div, abs_of_pos hr, div_le_iff₀ hr]
  simpa only [mul_comm] using hxc

end Submission.Obl.br3_rw_original_marginal_robust_completion
