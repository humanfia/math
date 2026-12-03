/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/MI/WindowPrefixes.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.WindowGeometry

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion
  (mesh cell windowPoint windowPoints windowPoints_card latticePoint_apply)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointWindow
open scoped Classical

/-- The corner and the actual affine point have exactly the same label at
the final binary level of the window. -/
theorem windowCorner_terminal_grid (N a b : ℕ) (hab : a ≤ b) (x z : Plane) :
    blockGrid 1 (N * (b - a) + 2) (windowCorner N a b x z) =
      blockGrid 1 (N * (b - a) + 2)
        (pointChart (mesh N a) (pointOrigin N a x) z) := by
  funext i
  simp only [mesh]
  rw [pointChart_grid, Nat.add_sub_of_le hab]
  have heq : (2 : ℝ) ^ (N * (b - a) + 2) * windowCorner N a b x z i =
      (((blockGrid N b z i - (2 : ℤ) ^ (N * (b - a)) * blockGrid N a x i : ℤ)) : ℝ) := by
    simp only [windowCorner_apply, windowPoint, latticePoint_apply,
      Nat.cast_pow, Nat.cast_ofNat, Int.cast_sub, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat, pow_add]
    norm_num
    field_simp
  change ⌊(2 : ℝ) ^ (1 * (N * (b - a) + 2)) * windowCorner N a b x z i⌋ = _
  rw [Nat.one_mul, heq, Int.floor_intCast]

/-- Rounding to the terminal corner preserves every earlier point label. -/
theorem windowCorner_grid (N a b j : ℕ) (hab : a ≤ b)
    (hj : j ≤ N * (b - a) + 2) (x z : Plane) :
    blockGrid 1 j (windowCorner N a b x z) =
      blockGrid 1 j (pointChart (mesh N a) (pointOrigin N a x) z) :=
  Submission.Obl.br3_rw_regularize.blockGrid_nesting 1 j _ hj _ _
    (windowCorner_terminal_grid N a b hab x z)

/-- The two actual window images have identical occupied coarse labels. -/
theorem wY_prefix_card (N a b k : ℕ) (hab : a ≤ b) (hk : k ≤ b - a)
    (P : Finset Plane) (x : Plane) :
    ((wY N a b P x).image (blockGrid N k)).card =
      (((cell P (blockGrid N a) x).image
        (pointChart (mesh N a) (pointOrigin N a x))).image (blockGrid N k)).card := by
  have heq : ∀ z : Plane, blockGrid N k (windowCorner N a b x z) =
      blockGrid N k (pointChart (mesh N a) (pointOrigin N a x) z) := by
    intro z
    have hh := windowCorner_grid N a b (N * k) hab
      (by have hh := Nat.mul_le_mul_left N hk; omega) x z
    funext i
    simpa only [blockGrid, Nat.one_mul] using congrFun hh i
  simp only [wY, image_image]
  apply congrArg Finset.card
  apply congrArg (fun f : Plane → Fin 2 → ℤ => (cell P (blockGrid N a) x).image f)
  funext z
  exact heq z

/-- No mass is lost when one corner replaces each original fine cell. -/
theorem wY_card (N a b : ℕ) (P : Finset Plane) (x : Plane) :
    (wY N a b P x).card =
      ((cell P (blockGrid N a) x).image (blockGrid N b)).card := by
  let f : Plane → Plane := fun y => (1 / 4 : ℝ) • y
  have hf : Function.Injective f := smul_right_injective _ (by norm_num : (1 / 4 : ℝ) ≠ 0)
  have hY : wY N a b P x = (windowPoints N a b P x).image f := by
    simp only [wY, windowPoints, image_image, f, Function.comp_def]
    rfl
  rw [hY, card_image_of_injective _ hf]
  exact windowPoints_card N a b P x

/-- Exact original point populations retain the original root in the
cardinality of the corner set. -/
theorem wY_count_mul (N a b : ℕ) (hab : a ≤ b) (P : Finset Plane)
    {x : Plane} (hx : x ∈ P)
    (hreg : ∀ j : ℕ, j ≤ b → ∀ y ∈ P, ∀ z ∈ P,
      (cell P (blockGrid N j) y).card = (cell P (blockGrid N j) z).card) :
    (wY N a b P x).card * (P.image (blockGrid N a)).card =
      (P.image (blockGrid N b)).card := by
  rw [wY_card]
  exact regular_window_count_mul N a b hab P hx
    (fun y hy => hreg a hab y hy x hx) (fun y hy => hreg b le_rfl y hy x hx)

/-- A conditional corner fibre is exactly one original fine point cell. -/
theorem wfib_corner_eq_cell (N a b : ℕ) (hab : a ≤ b) (P : Finset Plane)
    {x z : Plane} (hx : x ∈ P) (hz : z ∈ cell P (blockGrid N a) x) :
    wfib N a b P x (windowCorner N a b x z) = cell P (blockGrid N b) z := by
  unfold wfib
  simp_rw [windowCorner_eq_iff]
  exact Submission.Obl.br3_rw_multiscale_of_expansion.cell_of_refinement
    (fun y _ z _ h => Submission.Obl.br3_rw_regularize.blockGrid_nesting N a b hab y z h)
    hx hz

/-- Exact original populations make the corner point law uniform. -/
theorem wfib_card_eq_population (N a b : ℕ) (hab : a ≤ b) (P : Finset Plane)
    {x y : Plane} (hx : x ∈ P) (hy : y ∈ wY N a b P x)
    (p : ℕ) (hpop : ∀ z ∈ P, (cell P (blockGrid N b) z).card = p) :
    (wfib N a b P x y).card = p := by
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
  rw [wfib_corner_eq_cell N a b hab P hx hz]
  exact hpop z (Submission.Obl.br3_rw_multiscale_of_expansion.cell_subset _ _ _ hz)

theorem wY_card_mul_population (N a b : ℕ) (hab : a ≤ b) (P : Finset Plane)
    {x : Plane} (hx : x ∈ P) (p : ℕ)
    (hpop : ∀ z ∈ P, (cell P (blockGrid N b) z).card = p) :
    (wY N a b P x).card * p = (cell P (blockGrid N a) x).card := by
  rw [wY_card]
  have hh := Submission.Obl.br3_rw_multiscale_of_expansion.grid_population_eq_children_mul
    N a b hab P hx (fun y hy => (hpop y hy).trans (hpop x hx).symm)
  rw [hpop x hx] at hh
  exact hh.symm

/-- The corner set and all its subsets inherit every original window
prefix bound. No extra occupancy factor is introduced by rounding. -/
theorem wY_prefix_bound (N a b : ℕ) (hab : a ≤ b) (P : Finset Plane)
    {x : Plane} (hx : x ∈ P)
    (hreg : ∀ j : ℕ, j ≤ b → ∀ y ∈ P, ∀ z ∈ P,
      (cell P (blockGrid N j) y).card = (cell P (blockGrid N j) z).card)
    (G : ℕ → ℝ)
    (hcounts : ∀ k : ℕ, k ≤ b - a → ((P.image (blockGrid N (a + k))).card : ℝ) ≤
      G k * (P.image (blockGrid N a)).card)
    (Q : Finset Plane) (hQ : Q ⊆ wY N a b P x) :
    (∀ k : ℕ, k ≤ b - a → ((Q.image (blockGrid N k)).card : ℝ) ≤ G k) ∧
      (Q.card : ℝ) ≤ G (b - a) := by
  have hactual := pointChart_prefix_bound N a (b - a) P hx
    (by simpa only [Nat.add_sub_of_le hab] using hreg) G hcounts
    ((cell P (blockGrid N a) x).image (pointChart (mesh N a) (pointOrigin N a x)))
    (Subset.refl _)
  have hp : 0 < ((P.image (blockGrid N a)).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨_, mem_image_of_mem _ hx⟩)
  constructor
  · intro k hk
    have hsub := Nat.cast_le (α := ℝ).mpr (card_le_card (image_subset_image (f := blockGrid N k) hQ))
    rw [wY_prefix_card N a b k hab hk P x] at hsub
    exact hsub.trans (hactual k hk)
  · have hsize : ((wY N a b P x).card : ℝ) * (P.image (blockGrid N a)).card ≤
        G (b - a) * (P.image (blockGrid N a)).card := by
      rw [← Nat.cast_mul, wY_count_mul N a b hab P hx hreg]
      simpa only [Nat.add_sub_of_le hab] using hcounts (b - a) le_rfl
    exact (Nat.cast_le.mpr (card_le_card hQ)).trans ((mul_le_mul_iff_left₀ hp).mp hsize)

/-- Original finite prefix bounds give the all-binary prefix premise of B
for every subset of the actual corner set. -/
theorem wY_binary_prefixes (N a b : ℕ) (hN : 0 < N) (hab : a ≤ b)
    (P : Finset Plane) {x : Plane} (hx : x ∈ P)
    (hreg : ∀ j : ℕ, j ≤ b → ∀ y ∈ P, ∀ z ∈ P,
      (cell P (blockGrid N j) y).card = (cell P (blockGrid N j) z).card)
    {δ ψ ψ' d : ℝ} (hδ : 0 < δ) (hd : 0 ≤ d)
    (hbudget : δ ^ (-ψ') * ((2 : ℝ) ^ N) ^ d ≤ δ ^ (-ψ))
    (hcounts : ∀ k : ℕ, k ≤ b - a → ((P.image (blockGrid N (a + k))).card : ℝ) ≤
      (δ ^ (-ψ') * ((2 : ℝ) ^ (N * k)) ^ d) * (P.image (blockGrid N a)).card)
    (Q : Finset Plane) (hQ : Q ⊆ wY N a b P x) : BinaryPrefixes δ ψ d Q := by
  obtain ⟨hblock, hsize⟩ := wY_prefix_bound N a b hab P hx hreg
    (fun k => δ ^ (-ψ') * ((2 : ℝ) ^ (N * k)) ^ d) hcounts Q hQ
  exact binary_prefixes_of_finite_block hδ hd hN hbudget Q hsize hblock

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
