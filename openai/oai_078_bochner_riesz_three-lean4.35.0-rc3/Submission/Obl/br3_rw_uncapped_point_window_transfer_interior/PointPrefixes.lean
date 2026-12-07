/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/PointPrefixes.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PencilChart
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PrefixConversion
import Submission.Obl.br3_rw_multiscale_of_expansion.Profiles

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointWindow

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (cell cells)

/-- The actual lower corner of the point's occupied parent square. -/
noncomputable def pointOrigin (N a : ℕ) (x : Plane) : Plane :=
  WithLp.toLp 2 (fun i => (blockGrid N a x i : ℝ) / (2 : ℝ) ^ (N * a))

theorem pointOrigin_apply (N a : ℕ) (x : Plane) (i : Fin 2) :
    pointOrigin N a x i = (blockGrid N a x i : ℝ) / (2 : ℝ) ^ (N * a) := rfl

/-- Two additional binary levels account exactly for the quarter-square
normalization. The only change in an occupied label is an integer shift. -/
theorem pointChart_grid (N a k : ℕ) (x y : Plane) (i : Fin 2) :
    blockGrid 1 (N * k + 2)
        (pointChart (1 / (2 : ℝ) ^ (N * a)) (pointOrigin N a x) y) i =
      blockGrid N (a + k) y i - (2 : ℤ) ^ (N * k) * blockGrid N a x i := by
  have hcoord : (2 : ℝ) ^ (N * k + 2) *
        pointChart (1 / (2 : ℝ) ^ (N * a)) (pointOrigin N a x) y i =
      (2 : ℝ) ^ (N * (a + k)) * y i -
        (((2 : ℤ) ^ (N * k) * blockGrid N a x i : ℤ) : ℝ) := by
    simp only [pointChart_apply, pointOrigin_apply, Nat.mul_add, pow_add,
      Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    norm_num
    field_simp
  change ⌊(2 : ℝ) ^ (1 * (N * k + 2)) *
      pointChart (1 / (2 : ℝ) ^ (N * a)) (pointOrigin N a x) y i⌋ = _
  rw [Nat.one_mul, hcoord, Int.floor_sub_intCast]
  rfl

/-- Occupied fine labels of the actual point chart are exactly the original
occupied labels, translated by the parent corner. -/
theorem pointChart_fine_prefix_card (N a k : ℕ) (x : Plane) (S : Finset Plane) :
    (((S.image (pointChart (1 / (2 : ℝ) ^ (N * a)) (pointOrigin N a x))).image
      (blockGrid 1 (N * k + 2)))).card = (S.image (blockGrid N (a + k))).card := by
  classical
  let shift : (Fin 2 → ℤ) → Fin 2 → ℤ :=
    fun v i => v i - (2 : ℤ) ^ (N * k) * blockGrid N a x i
  have hshift : Function.Injective shift := by
    intro v w hvw
    funext i
    exact sub_left_injective (congrFun hvw i)
  have hmap : blockGrid 1 (N * k + 2) ∘
        pointChart (1 / (2 : ℝ) ^ (N * a)) (pointOrigin N a x) =
      shift ∘ blockGrid N (a + k) := by
    funext y i
    exact pointChart_grid N a k x y i
  rw [Finset.image_image, hmap, ← Finset.image_image]
  exact Finset.card_image_of_injective _ hshift

/-- The chart prefix at a given block is controlled by the original
children of the parent at that same block. -/
theorem pointChart_prefix_card_le (N a k : ℕ) (P S : Finset Plane) (x : Plane)
    (hS : S ⊆ cell P (blockGrid N a) x) :
    (((S.image (pointChart (1 / (2 : ℝ) ^ (N * a)) (pointOrigin N a x))).image
      (blockGrid N k))).card ≤
      ((cell P (blockGrid N a) x).image (blockGrid N (a + k))).card := by
  classical
  have hgrid : blockGrid 1 (N * k) = blockGrid N k := by
    funext y i
    simp only [blockGrid, Nat.one_mul]
  calc
    _ = (((S.image (pointChart (1 / (2 : ℝ) ^ (N * a))
        (pointOrigin N a x))).image (blockGrid 1 (N * k)))).card := by rw [hgrid]
    _ ≤ (((S.image (pointChart (1 / (2 : ℝ) ^ (N * a))
        (pointOrigin N a x))).image (blockGrid 1 (N * k + 2)))).card :=
      binary_grid_card_mono _ _ (by omega) _
    _ = (S.image (blockGrid N (a + k))).card := pointChart_fine_prefix_card N a k x S
    _ ≤ _ := Finset.card_le_card (Finset.image_subset_image hS)

/-- Exact point populations retain the root count in the window ratio.
This follows from the accepted total-population and child-population identities. -/
theorem regular_window_count_mul (N a b : ℕ) (hab : a ≤ b)
    (P : Finset Plane) {x : Plane} (hx : x ∈ P)
    (ha : ∀ y ∈ P, (cell P (blockGrid N a) y).card = (cell P (blockGrid N a) x).card)
    (hb : ∀ y ∈ P, (cell P (blockGrid N b) y).card = (cell P (blockGrid N b) x).card) :
    ((cell P (blockGrid N a) x).image (blockGrid N b)).card *
        (P.image (blockGrid N a)).card = (P.image (blockGrid N b)).card := by
  classical
  have hpa := Submission.Obl.br3_rw_multiscale_of_expansion.card_eq_cells_mul_population
    P (blockGrid N a) x hx ha
  have hpb := Submission.Obl.br3_rw_multiscale_of_expansion.card_eq_cells_mul_population
    P (blockGrid N b) x hx hb
  have hw := Submission.Obl.br3_rw_multiscale_of_expansion.grid_population_eq_children_mul
    N a b hab P hx hb
  have hp := Finset.card_pos.mpr
    (Submission.Obl.br3_rw_multiscale_of_expansion.cell_nonempty (q := blockGrid N b) hx)
  apply Nat.eq_of_mul_eq_mul_right hp
  change ((cell P (blockGrid N a) x).image (blockGrid N b)).card *
      (P.image (blockGrid N a)).card * (cell P (blockGrid N b) x).card =
    (P.image (blockGrid N b)).card * (cell P (blockGrid N b) x).card
  calc
    _ = (P.image (blockGrid N a)).card *
        (((cell P (blockGrid N a) x).image (blockGrid N b)).card *
          (cell P (blockGrid N b) x).card) := by ring
    _ = (P.image (blockGrid N a)).card * (cell P (blockGrid N a) x).card := by
      exact congrArg ((P.image (blockGrid N a)).card * ·) hw.symm
    _ = P.card := hpa.symm
    _ = _ := hpb

/-- Every actual subset of one parent cell has the original occupied-count
ratio as an upper bound for each of its normalized point prefixes. -/
theorem pointChart_prefix_mul_le (N a k : ℕ) (P S : Finset Plane)
    {x : Plane} (hx : x ∈ P) (hS : S ⊆ cell P (blockGrid N a) x)
    (ha : ∀ y ∈ P, (cell P (blockGrid N a) y).card = (cell P (blockGrid N a) x).card)
    (hb : ∀ y ∈ P,
      (cell P (blockGrid N (a + k)) y).card = (cell P (blockGrid N (a + k)) x).card) :
    (((S.image (pointChart (1 / (2 : ℝ) ^ (N * a)) (pointOrigin N a x))).image
      (blockGrid N k))).card * (P.image (blockGrid N a)).card ≤
        (P.image (blockGrid N (a + k))).card := by
  calc
    _ ≤ ((cell P (blockGrid N a) x).image (blockGrid N (a + k))).card *
        (P.image (blockGrid N a)).card :=
      Nat.mul_le_mul_right _ (pointChart_prefix_card_le N a k P S x hS)
    _ = _ := regular_window_count_mul N a (a + k) (by omega) P hx ha hb

/-- An upper profile for the original point window controls every subset of
the actual chart, with the original parent population canceled exactly. -/
theorem pointChart_prefix_bound (N a L : ℕ) (P : Finset Plane)
    {x : Plane} (hx : x ∈ P)
    (hreg : ∀ j : ℕ, j ≤ a + L → ∀ y ∈ P, ∀ z ∈ P,
      (cell P (blockGrid N j) y).card = (cell P (blockGrid N j) z).card)
    (G : ℕ → ℝ)
    (hcounts : ∀ k : ℕ, k ≤ L → ((P.image (blockGrid N (a + k))).card : ℝ) ≤
      G k * (P.image (blockGrid N a)).card)
    (Q : Finset Plane)
    (hQ : Q ⊆ (cell P (blockGrid N a) x).image
      (pointChart (1 / (2 : ℝ) ^ (N * a)) (pointOrigin N a x))) :
    ∀ k : ℕ, k ≤ L → ((Q.image (blockGrid N k)).card : ℝ) ≤ G k := by
  classical
  have hp : 0 < ((P.image (blockGrid N a)).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨blockGrid N a x,
      Finset.mem_image_of_mem _ hx⟩)
  intro k hk
  have hwin := pointChart_prefix_mul_le N a k P (cell P (blockGrid N a) x) hx
    (Finset.Subset.refl _) (fun y hy => hreg a (by omega) y hy x hx)
    (fun y hy => hreg (a + k) (by omega) y hy x hx)
  have hsub := Finset.card_le_card (Finset.image_subset_image (f := blockGrid N k) hQ)
  have hwinQ : (Q.image (blockGrid N k)).card * (P.image (blockGrid N a)).card ≤
      (P.image (blockGrid N (a + k))).card :=
    (Nat.mul_le_mul_right _ hsub).trans hwin
  have hwinR : ((Q.image (blockGrid N k)).card : ℝ) *
      (P.image (blockGrid N a)).card ≤ (P.image (blockGrid N (a + k))).card := by
    exact_mod_cast hwinQ
  exact (mul_le_mul_iff_left₀ hp).mp (hwinR.trans (hcounts k hk))

/-- Finite original window bounds suffice for every binary prefix of every
separated subset of the actual point chart. Endpoint separation controls
the total population, so no regularity of the selected subset is needed. -/
theorem pointChart_window_binary_prefixes (N a L : ℕ) (hN : 0 < N)
    (P : Finset Plane) {x : Plane} (hx : x ∈ P)
    (hreg : ∀ j : ℕ, j ≤ a + L → ∀ y ∈ P, ∀ z ∈ P,
      (cell P (blockGrid N j) y).card = (cell P (blockGrid N j) z).card)
    {ρ ψ ψ' d : ℝ} (hρ : 0 < ρ) (hd : 0 ≤ d)
    (hbudget : ρ ^ (-ψ') * ((2 : ℝ) ^ N) ^ d ≤ ρ ^ (-ψ))
    (hcounts : ∀ k : ℕ, k ≤ L → ((P.image (blockGrid N (a + k))).card : ℝ) ≤
      (ρ ^ (-ψ') * ((2 : ℝ) ^ (N * k)) ^ d) * (P.image (blockGrid N a)).card)
    (Q : Finset Plane)
    (hQ : Q ⊆ (cell P (blockGrid N a) x).image
      (pointChart (1 / (2 : ℝ) ^ (N * a)) (pointOrigin N a x)))
    (hsep : ∀ y ∈ Q, ∀ z ∈ Q, y ≠ z →
      2 / (2 : ℝ) ^ (N * L) ≤ dist y z) :
    BinaryPrefixes ρ ψ d Q := by
  classical
  have hblock := pointChart_prefix_bound N a L P hx hreg
    (fun k => ρ ^ (-ψ') * ((2 : ℝ) ^ (N * k)) ^ d) hcounts Q hQ
  have hinj : Set.InjOn (blockGrid N L) (Q : Set Plane) := by
    intro y hy z hz hq
    by_contra hyz
    have hclose := Submission.Obl.br3_rw_multiscale_of_expansion.grid_cell_dist_lt N L hq
    have hfar := hsep y hy z hz hyz
    have heq : 2 * (1 / (2 : ℝ) ^ (N * L)) = 2 / (2 : ℝ) ^ (N * L) := by ring
    rw [heq] at hclose
    linarith
  have hsize : (Q.card : ℝ) ≤ ρ ^ (-ψ') * ((2 : ℝ) ^ (N * L)) ^ d := by
    simpa only [Finset.card_image_of_injOn hinj] using hblock L le_rfl
  exact binary_prefixes_of_finite_block hρ hd hN hbudget Q hsize hblock

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointWindow
