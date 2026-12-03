/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/TerminalRounding.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.RoundedConfig
import Submission.Obl.br3_rw_regularize.Grid

/-!
# Terminal rounding preserves all original prefix populations

Only lines are rounded. A terminal cell is smaller than the original pencil
separation, so rounding is injective on each pencil and leaves all coarser
block labels unchanged. This permits two-ends pruning before choosing a global
line colour.
-/

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning
namespace Duality

open Finset
open scoped BigOperators
open Submission.Lib.BR3Incidence (residual)
open Submission.Obl.br3_rw_regularize (blockGrid blockGrid_nesting)

noncomputable def terminalPencil (h : ℝ) (P : Finset Plane)
    (T : Plane → Finset Plane) (x : Plane) : Finset Plane := by
  classical
  exact (T x).image (gridRep (P.biUnion T) h)

/-- A grid finer than the original separation identifies no two members of
one pencil, even when its global union has overlapping parameters. -/
theorem gridRep_injOn_of_separated {δ h : ℝ} (hh : 0 < h) (hsmall : 2 * h ≤ δ)
    (S U : Finset Plane) (hSU : S ⊆ U)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y) :
    Set.InjOn (gridRep U h) S := by
  intro x hx y hy hxy
  by_contra hne
  have hc : grid h x = grid h y :=
    ((gridRep_spec (hSU hx)).2).symm.trans
      ((congrArg (grid h) hxy).trans (gridRep_spec (hSU hy)).2)
  have hd := Submission.Obl.br3_rw_critical_endpoint.Boot.dist_lt_of_cell_eq hh hc
  exact (not_lt_of_ge ((hsep x hx y hy hne).trans' hsmall)) hd

/-- The rounded pencil has exactly the original degree. -/
theorem terminalPencil_card {δ h : ℝ} (hh : 0 < h) (hsmall : 2 * h ≤ δ)
    (P : Finset Plane) (T : Plane → Finset Plane) {x : Plane} (hx : x ∈ P)
    (hsep : ∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → δ ≤ dist l l') :
    (terminalPencil h P T x).card = (T x).card := by
  classical
  exact card_image_of_injOn (gridRep_injOn_of_separated hh hsmall (T x) (P.biUnion T)
    (subset_biUnion_of_mem T hx) hsep)

/-- A reciprocal block-mesh cell is exactly a block-grid label. -/
theorem grid_block_iff (N k : ℕ) (x y : Plane) :
    grid (1 / (2 : ℝ) ^ (N * k)) x = grid (1 / (2 : ℝ) ^ (N * k)) y ↔
      blockGrid N k x = blockGrid N k y := by
  have he (x : Plane) : grid (1 / (2 : ℝ) ^ (N * k)) x =
      (blockGrid N k x 0, blockGrid N k x 1) := by
    simp [grid, Submission.Obl.br3_rw_critical_endpoint.Boot.cell, blockGrid,
      div_eq_mul_inv, mul_comm]
  rw [he x, he y]
  constructor
  · intro h
    funext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  · intro h
    rw [h]

/-- Terminal representatives preserve every earlier original block label. -/
theorem terminal_gridRep_prefix (N k n : ℕ) (hkn : k ≤ n)
    (U : Finset Plane) {l : Plane} (hl : l ∈ U) :
    blockGrid N k (gridRep U (1 / (2 : ℝ) ^ (N * n)) l) = blockGrid N k l := by
  exact blockGrid_nesting N k n hkn _ _
    ((grid_block_iff N n _ _).mp (gridRep_spec hl).2)

/-- Any label preserved by rounding has exactly the same pencil populations.
Only injectivity on that pencil is required. -/
theorem terminalPencil_population {I : Type*} [DecidableEq I]
    {δ h : ℝ} (hh : 0 < h) (hsmall : 2 * h ≤ δ)
    (P : Finset Plane) (T : Plane → Finset Plane) {x : Plane} (hx : x ∈ P)
    (hsep : ∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → δ ≤ dist l l')
    (label : Plane → I) (b : I)
    (hlabel : ∀ l ∈ P.biUnion T, label (gridRep (P.biUnion T) h l) = label l) :
    ((terminalPencil h P T x).filter (fun l => label l = b)).card =
      ((T x).filter (fun l => label l = b)).card := by
  classical
  have hinj := gridRep_injOn_of_separated hh hsmall (T x) (P.biUnion T)
    (subset_biUnion_of_mem T hx) hsep
  have heq : (terminalPencil h P T x).filter (fun l => label l = b) =
      ((T x).filter (fun l => label l = b)).image (gridRep (P.biUnion T) h) := by
    rw [terminalPencil, filter_image]
    congr 1
    apply filter_congr
    intro l hl
    rw [hlabel l (mem_biUnion.mpr ⟨x, hx, hl⟩)]
  rw [heq]
  exact card_image_of_injOn (hinj.mono (filter_subset _ _))

/-- The entire occupied-label set is also preserved. -/
theorem terminalPencil_image {I : Type*} [DecidableEq I] {h : ℝ}
    (P : Finset Plane) (T : Plane → Finset Plane) {x : Plane} (hx : x ∈ P)
    (label : Plane → I)
    (hlabel : ∀ l ∈ P.biUnion T, label (gridRep (P.biUnion T) h l) = label l) :
    (terminalPencil h P T x).image label = (T x).image label := by
  classical
  rw [terminalPencil, image_image]
  exact image_congr (fun l hl => hlabel l (mem_biUnion.mpr ⟨x, hx, hl⟩))

/-- Each rounded edge remains an incidence at twice the original width.
Point parameters are left unchanged. -/
theorem terminalPencil_incident {δ h : ℝ} (hh : 0 < h) (hsmall : 2 * h ≤ δ)
    (P : Finset Plane) (T : Plane → Finset Plane)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hinc : ∀ x ∈ P, ∀ l ∈ T x, |residual x l| ≤ δ)
    {x l : Plane} (hx : x ∈ P) (hl : l ∈ terminalPencil h P T x) :
    |residual x l| ≤ 2 * δ := by
  classical
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hl
  have hc := Submission.Obl.br3_rw_critical_endpoint.Boot.coord_close_of_cell_eq hh
    (gridRep_spec (mem_biUnion.mpr ⟨_, hx, hv⟩)).2
  have hd := residual_line_change (hPbox x hx).1 hc.1.le hc.2.le
  have ht := abs_sub_le (residual x (gridRep (P.biUnion T) h v)) (residual x v) 0
  simp only [sub_zero] at ht
  have hi := hinc x hx v hv
  linarith

/-- The rounded pencil remains inside the original union's box. -/
theorem terminalPencil_box {h : ℝ} (P : Finset Plane) (T : Plane → Finset Plane)
    (hbox : ∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    {x l : Plane} (hx : x ∈ P) (hl : l ∈ terminalPencil h P T x) :
    |l 0| ≤ 1 ∧ |l 1| ≤ 1 := by
  classical
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hl
  obtain ⟨y, hy, hl⟩ := mem_biUnion.mp (gridRep_spec (mem_biUnion.mpr ⟨_, hx, hv⟩)).1
  exact hbox y hy _ hl

/-- Rounding charges a ball to the original pencil in a ball enlarged by two
terminal meshes. This also applies to an arbitrarily pruned pencil. -/
theorem terminalPencil_ball_le {h : ℝ} (hh : 0 < h)
    (P : Finset Plane) (T : Plane → Finset Plane) {x : Plane} (hx : x ∈ P)
    (z : Plane) (r : ℝ) :
    (((terminalPencil h P T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤
      (((T x).filter (fun l => dist l z ≤ r + 2 * h)).card : ℝ) := by
  classical
  have hsub : (T x).filter (fun l => dist (gridRep (P.biUnion T) h l) z ≤ r) ⊆
      (T x).filter (fun l => dist l z ≤ r + 2 * h) := by
    intro l hl
    obtain ⟨hlT, hlball⟩ := mem_filter.mp hl
    refine mem_filter.mpr ⟨hlT, ?_⟩
    have hd := dist_gridRep hh (mem_biUnion.mpr ⟨_, hx, hlT⟩)
    have ht := dist_triangle l (gridRep (P.biUnion T) h l) z
    linarith
  calc
    _ ≤ (((T x).filter (fun l => dist (gridRep (P.biUnion T) h l) z ≤ r)).card : ℝ) := by
      rw [terminalPencil, filter_image]
      exact Nat.cast_le.mpr card_image_le
    _ ≤ _ := Nat.cast_le.mpr (card_le_card hsub)

/-- The original normalized pencil upper bound survives terminal rounding
with a fixed factor; original point separation is not needed here. -/
theorem terminalPencil_frostman {δ h A s : ℝ} {m : ℕ}
    (hh : 0 < h) (hhδ : h ≤ δ) (hA : 0 ≤ A) (hs : 0 ≤ s)
    (P : Finset Plane) (T : Plane → Finset Plane) {x : Plane} (hx : x ∈ P)
    (hTnc : ∀ (z : Plane) (r : ℝ), δ ≤ r →
      (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ A * r ^ s * m)
    (z : Plane) (r : ℝ) (hr : δ ≤ r) :
    (((terminalPencil h P T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤
      (A * (3 : ℝ) ^ s) * r ^ s * m := by
  have hr0 : 0 < r := hh.trans_le (hhδ.trans hr)
  have hpow : (r + 2 * h) ^ s ≤ (3 : ℝ) ^ s * r ^ s := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hr0.le]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hs
  calc
    _ ≤ (((T x).filter (fun l => dist l z ≤ r + 2 * h)).card : ℝ) :=
      terminalPencil_ball_le hh P T hx z r
    _ ≤ A * (r + 2 * h) ^ s * m := hTnc z _ (by linarith)
    _ ≤ A * ((3 : ℝ) ^ s * r ^ s) * m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hA) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Exact common populations at every original prefix survive rounding at
the terminal mesh, without a new regularization step. -/
theorem terminalPencil_block_regular {δ : ℝ} (N n : ℕ)
    (hsmall : 2 * (1 / (2 : ℝ) ^ (N * n)) ≤ δ)
    (P : Finset Plane) (T : Plane → Finset Plane)
    (hsep : ∀ x ∈ P, ∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → δ ≤ dist l l')
    (hreg : ∀ k ≤ n, ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
      ((T x).filter (fun v => blockGrid N k v = blockGrid N k l)).card =
        ((T y).filter (fun v => blockGrid N k v = blockGrid N k l')).card) :
    ∀ k ≤ n, ∀ x ∈ P, ∀ y ∈ P,
      ∀ l ∈ terminalPencil (1 / (2 : ℝ) ^ (N * n)) P T x,
      ∀ l' ∈ terminalPencil (1 / (2 : ℝ) ^ (N * n)) P T y,
      (((terminalPencil (1 / (2 : ℝ) ^ (N * n)) P T x).filter
        (fun v => blockGrid N k v = blockGrid N k l)).card) =
      (((terminalPencil (1 / (2 : ℝ) ^ (N * n)) P T y).filter
        (fun v => blockGrid N k v = blockGrid N k l')).card) := by
  classical
  intro k hk x hx y hy l hl l' hl'
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hl
  obtain ⟨v', hv', rfl⟩ := mem_image.mp hl'
  have hlabel (u : Plane) (hu : u ∈ P.biUnion T) :
      blockGrid N k (gridRep (P.biUnion T) (1 / (2 : ℝ) ^ (N * n)) u) =
        blockGrid N k u := terminal_gridRep_prefix N k n hk (P.biUnion T) hu
  rw [terminalPencil_population (by positivity) hsmall P T hx (hsep x hx)
      (blockGrid N k) _ (fun v hv => hlabel v hv),
    terminalPencil_population (by positivity) hsmall P T hy (hsep y hy)
      (blockGrid N k) _ (fun v hv => hlabel v hv),
    hlabel v (mem_biUnion.mpr ⟨_, hx, hv⟩), hlabel v' (mem_biUnion.mpr ⟨_, hy, hv'⟩)]
  exact hreg k hk x hx y hy v hv v' hv'

/-- An arbitrary collection of rows retains exactly the same coarse union
support when the label is preserved by terminal rounding. -/
theorem terminalPencil_union_image {I : Type*} [DecidableEq I] {h : ℝ}
    (P : Finset Plane) (T : Plane → Finset Plane) (label : Plane → I)
    (hlabel : ∀ l ∈ P.biUnion T, label (gridRep (P.biUnion T) h l) = label l) :
    (P.biUnion (terminalPencil h P T)).image label = (P.biUnion T).image label := by
  classical
  ext b
  constructor
  · intro hb
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hb
    obtain ⟨x, hx, hl⟩ := mem_biUnion.mp hl
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hl
    rw [hlabel _ (mem_biUnion.mpr ⟨_, hx, hv⟩)]
    exact mem_image.mpr ⟨v, mem_biUnion.mpr ⟨_, hx, hv⟩, rfl⟩
  · intro hb
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hb
    obtain ⟨x, hx, hl⟩ := mem_biUnion.mp hl
    exact mem_image.mpr ⟨_, mem_biUnion.mpr
      ⟨x, hx, mem_image_of_mem (gridRep (P.biUnion T) h) hl⟩,
      hlabel _ (mem_biUnion.mpr ⟨_, hx, hl⟩)⟩

end Duality
end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
