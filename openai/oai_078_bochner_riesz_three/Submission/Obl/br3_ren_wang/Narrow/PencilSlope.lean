-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/PencilSlope.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/PencilSlope.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.Model
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PencilChart
import Submission.Lib.BR3SpatialTrees

/-!
Actual attached pencils have one-dimensional grid growth above the
incidence width. No exact regularity or positive tail entropy is needed.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos mesh_mono)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection

/-- One coordinate has at most the exact dyadic number of descendants. -/
theorem coordinate_prefix_card_le (N a b : ℕ) (hab : a ≤ b)
    (L : Finset Plane) (i : Fin 2) :
    (L.image (fun l => blockGrid N b l i)).card ≤
      (L.image (fun l => blockGrid N a l i)).card * 2 ^ (N * (b - a)) := by
  classical
  apply Submission.Lib.BR3SpatialTrees.image_card_le_parents_mul_branch
    L L (Subset.refl _) (fun l => blockGrid N a l i) (fun l => blockGrid N b l i)
  intro x hx
  let R : ℤ := (2 ^ (N * (b - a)) : ℕ)
  have hR : 0 < R := by dsimp only [R]; positivity
  have hsub :
      (L.filter (fun y => blockGrid N a y i = blockGrid N a x i)).image
        (fun l => blockGrid N b l i) ⊆
      Ico (R * blockGrid N a x i) (R * blockGrid N a x i + R) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    have hd := Submission.Obl.br3_rw_regularize.blockGrid_div N a b hab y i
    change blockGrid N b y i / R = blockGrid N a y i at hd
    rw [(mem_filter.mp hy).2] at hd
    have hlo := Int.ediv_mul_le (blockGrid N b y i) hR.ne'
    have hhi := Int.emod_lt_of_pos (blockGrid N b y i) hR
    have heq := Int.emod_add_mul_ediv (blockGrid N b y i) R
    rw [hd] at hlo heq
    apply mem_Ico.mpr
    constructor <;> nlinarith
  calc
    _ ≤ (Ico (R * blockGrid N a x i) (R * blockGrid N a x i + R)).card :=
      card_le_card hsub
    _ = 2 ^ (N * (b - a)) := by
      simp only [Int.card_Ico, add_sub_cancel_left]
      exact Int.toNat_natCast _

/-- A slope bin meets only a fixed number of two-coordinate prefix
cells in an attached pencil. The incidence width is below this mesh. -/
theorem pencil_prefix_card_le_slope (N k : ℕ) {ρ : ℝ}
    (x : Plane) (L : Finset Plane) (hx : |x 0| ≤ 1)
    (hi : ∀ l ∈ L, |x 1 - l 0 * x 0 - l 1| ≤ ρ)
    (hρmesh : ρ ≤ 1 / (2 : ℝ) ^ (N * k)) :
    ((L.image (blockGrid N k)).card : ℝ) ≤
      121 * (L.image (fun l => blockGrid N k l 0)).card := by
  classical
  let C := (L.image (PointWindow.pencilChart 0 0)).image (blockGrid N k)
  have himage : C.image (fun c => c 0) =
      L.image (fun l => blockGrid N k l 0) := by
    simp only [C, image_image, Function.comp_def, blockGrid,
      PointWindow.pencilChart_zero]
  have hinj : Set.InjOn (fun c : Fin 2 → ℤ => c 0) (C : Set (Fin 2 → ℤ)) := by
    intro c hc c' hc' h0
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hc
    obtain ⟨v', hv', rfl⟩ := mem_image.mp hc'
    obtain ⟨l, _, rfl⟩ := mem_image.mp hv
    obtain ⟨l', _, rfl⟩ := mem_image.mp hv'
    funext i
    fin_cases i
    · exact h0
    · change blockGrid N k (PointWindow.pencilChart 0 0 l) 1 =
        blockGrid N k (PointWindow.pencilChart 0 0 l') 1
      simp only [blockGrid, PointWindow.pencilChart_one, mul_zero,
        div_zero, Int.floor_zero]
  have hcard : C.card = (L.image (fun l => blockGrid N k l 0)).card := by
    rw [← himage, card_image_of_injOn hinj]
  have hh := PointWindow.prefix_le_pencilChart (r := 0) N k 0 x L hx hi hρmesh
  change ((L.image (blockGrid N k)).card : ℝ) ≤ 121 * C.card at hh
  rwa [hcard] at hh

/-- An attached pencil has at most one-dimensional prefix growth,
with a single fixed geometric constant for the entire interval. -/
theorem pencil_prefix_growth_le (N a b : ℕ) (hab : a ≤ b) {ρ : ℝ}
    (x : Plane) (L : Finset Plane) (hx : |x 0| ≤ 1)
    (hi : ∀ l ∈ L, |x 1 - l 0 * x 0 - l 1| ≤ ρ)
    (hρmesh : ρ ≤ 1 / (2 : ℝ) ^ (N * b)) :
    ((L.image (blockGrid N b)).card : ℝ) ≤
      121 * (2 : ℝ) ^ (N * (b - a)) * (L.image (blockGrid N a)).card := by
  classical
  have hcoord := coordinate_prefix_card_le N a b hab L 0
  have hproj : (L.image (fun l => blockGrid N a l 0)).card ≤
      (L.image (blockGrid N a)).card := by
    simpa only [image_image, Function.comp_def] using
      (card_image_le : ((L.image (blockGrid N a)).image (fun c => c 0)).card ≤ _)
  have hcount := (pencil_prefix_card_le_slope N b x L hx hi hρmesh).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcoord) (by norm_num))
  push_cast at hcount
  calc
    _ ≤ 121 * ((L.image (fun l => blockGrid N a l 0)).card *
        (2 : ℝ) ^ (N * (b - a))) := hcount
    _ ≤ 121 * ((L.image (blockGrid N a)).card * (2 : ℝ) ^ (N * (b - a))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hproj) (by positivity)) (by norm_num)
    _ = _ := by ring

/-- The unnormalized pencil profile is one-Lipschitz, up to one fixed
geometric error for the whole interval. -/
theorem pencil_log_growth_le (N a b : ℕ) (hab : a ≤ b) {ρ : ℝ}
    (x : Plane) (L : Finset Plane) (hL : L.Nonempty) (hx : |x 0| ≤ 1)
    (hi : ∀ l ∈ L, |x 1 - l 0 * x 0 - l 1| ≤ ρ)
    (hρmesh : ρ ≤ 1 / (2 : ℝ) ^ (N * b)) :
    Real.log ((L.image (blockGrid N b)).card : ℝ) -
        Real.log ((L.image (blockGrid N a)).card : ℝ) ≤
      (N : ℝ) * ((b : ℝ) - a) * Real.log 2 + Real.log 121 := by
  have hF (j : ℕ) : (0 : ℝ) < (L.image (blockGrid N j)).card :=
    Nat.cast_pos.mpr (hL.image _).card_pos
  have hh := Real.log_le_log (hF b) (pencil_prefix_growth_le N a b hab x L hx hi hρmesh)
  rw [Real.log_mul (by positivity) (hF a).ne',
    Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    Nat.cast_mul, Nat.cast_sub hab] at hh
  linarith

/-- The same estimate in the canonical block units of the point-window
profile APIs. It includes arbitrary pencil root populations. -/
theorem pencil_gridLogProfile_growth_le {N a b : ℕ} (hN : 0 < N) (hab : a ≤ b)
    {ρ : ℝ} (x : Plane) (L : Finset Plane) (hL : L.Nonempty) (hx : |x 0| ≤ 1)
    (hi : ∀ l ∈ L, |x 1 - l 0 * x 0 - l 1| ≤ ρ)
    (hρmesh : ρ ≤ 1 / (2 : ℝ) ^ (N * b)) :
    gridLogProfile N L b - gridLogProfile N L a ≤
      ((b : ℝ) - a) + Real.log 121 / ((N : ℝ) * Real.log 2) := by
  have hA : 0 < (N : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))
  have hh := pencil_log_growth_le N a b hab x L hL hx hi hρmesh
  unfold gridLogProfile
  rw [← sub_div]
  apply (div_le_iff₀ hA).mpr
  rw [add_mul, div_mul_cancel₀ _ hA.ne']
  nlinarith only [hh]

/-- The one-dimensional estimate applies to each original attached
pencil of the frozen source, without changing that pencil. -/
theorem Source.pencil_gridLogProfile_growth_le {ρ η s d : ℝ} {N n a b : ℕ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (hsrc : Source ρ η s d N n P m T) (hN : 0 < N) (hab : a ≤ b)
    (hρmesh : ρ ≤ 1 / (2 : ℝ) ^ (N * b)) {x : Plane} (hx : x ∈ P) :
    gridLogProfile N (T x) b - gridLogProfile N (T x) a ≤
      ((b : ℝ) - a) + Real.log 121 / ((N : ℝ) * Real.log 2) := by
  have hL : (T x).Nonempty := card_pos.mp (by
    rw [(hsrc.cfg.2.2.2.2.2 x hx).1]
    exact hsrc.cfg.2.2.2.2.1)
  exact Submission.Obl.br3_ren_wang.Narrow.pencil_gridLogProfile_growth_le
    hN hab x (T x) hL (hsrc.cfg.2.1 x hx).1
    (hsrc.cfg.2.2.2.2.2 x hx).2.2.2.2 hρmesh

/-- Three terminal blocks suffice to move above the actual incidence
width, for every positive block length. -/
theorem incidence_width_le_reserved_mesh {ρ : ℝ} {N n : ℕ}
    (hN : 0 < N) (hn : 3 ≤ n)
    (hprevious : ρ / 4 < mesh N (n - 1)) : ρ ≤ mesh N (n - 3) := by
  have he : N * (n - 3) + 2 * N = N * (n - 1) := by
    calc
      _ = N * ((n - 3) + 2) := by ring
      _ = N * (n - 1) := by congr 1; omega
  have hm : mesh N (n - 3) = (2 : ℝ) ^ (2 * N) * mesh N (n - 1) := by
    unfold mesh
    rw [← he, pow_add]
    field_simp
  have hfactor : (4 : ℝ) ≤ 2 ^ (2 * N) := by
    calc
      (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      _ ≤ 2 ^ (2 * N) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [hm]
  have hh := mul_le_mul_of_nonneg_right hfactor (mesh_pos N (n - 1)).le
  linarith

/-- The actual source pencil profile is one-Lipschitz through the
terminal fine grid with one bounded block error. The constant is paid
once across the whole interval, rather than at every adjacent level. -/
theorem Source.pencil_profile_terminal_growth_le {ρ η s d : ℝ} {N n a b : ℕ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (hsrc : Source ρ η s d N n P m T) (hN : 0 < N) (hρ : 0 < ρ)
    (hscale : mesh N n ≤ ρ / 4) (hprevious : ρ / 4 < mesh N (n - 1))
    (hab : a ≤ b) (hb : b ≤ n) {x : Plane} (hx : x ∈ P) :
    gridLogProfile N (T x) b - gridLogProfile N (T x) a ≤
      ((b : ℝ) - a) + 3 + Real.log 121 / ((N : ℝ) * Real.log 2) := by
  have hL : (T x).Nonempty := card_pos.mp (by
    rw [(hsrc.cfg.2.2.2.2.2 x hx).1]
    exact hsrc.cfg.2.2.2.2.1)
  obtain ⟨hf⟩ := Submission.Obl.br3_rw_multiscale_of_expansion.exists_grid_exactProfile
    N n hρ hscale (T x) hL (hsrc.cfg.2.2.2.2.2 x hx).2.1
    (hsrc.cfg.2.2.2.2.2 x hx).2.2.1
    (fun k hk => hsrc.pencil_regular k hk x hx x hx)
  have htwo (u v : ℕ) (huv : u ≤ v) (hv : v ≤ n) :
      gridLogProfile N (T x) v - gridLogProfile N (T x) u ≤ 2 * ((v : ℝ) - u) :=
    (le_abs_self _).trans (gridLogProfile_lipschitz hN hf hL u v huv hv)
  have herror : 0 ≤ Real.log 121 / ((N : ℝ) * Real.log 2) := by positivity
  by_cases hn : 3 ≤ n
  · have hcoarse := incidence_width_le_reserved_mesh hN hn hprevious
    let k := min b (n - 3)
    have hk : k ≤ n - 3 := min_le_right _ _
    have hkb : k ≤ b := min_le_left _ _
    have hbk : b - k ≤ 3 := by dsimp only [k]; omega
    by_cases hak : a ≤ k
    · have hc := hsrc.pencil_gridLogProfile_growth_le hN hak
        (hcoarse.trans (mesh_mono N hk)) hx
      have ht := htwo k b hkb hb
      have hdist : (b : ℝ) - k ≤ 3 := by exact_mod_cast hbk
      linarith only [hc, ht, hdist]
    · have ht := htwo a b hab hb
      have hdist : (b : ℝ) - a ≤ 3 := by
        have : b - a ≤ 3 := by omega
        exact_mod_cast this
      linarith only [ht, hdist, herror]
  · have ht := htwo a b hab hb
    have hdist : (b : ℝ) - a ≤ 3 := by
      have : b - a ≤ 3 := by omega
      exact_mod_cast this
    linarith only [ht, hdist, herror]

end Submission.Obl.br3_ren_wang.Narrow
