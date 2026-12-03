import Submission.Obl.br3_rw_multiscale_of_expansion.Windows

namespace Submission.Obl.br3_rw_multiscale_of_expansion

open Finset
open Submission.Obl.br3_rw_regularize (blockGrid)

/-- Embed the integer cells of one parent square into the unit square. -/
noncomputable def latticePoint (M : ℕ) (c d : Fin 2 → ℤ) : Plane :=
  WithLp.toLp 2 (fun i => ((d i : ℝ) - (M : ℝ) * c i) / M)

theorem latticePoint_apply (M : ℕ) (c d : Fin 2 → ℤ) (i : Fin 2) :
    latticePoint M c d i = ((d i : ℝ) - (M : ℝ) * c i) / M := rfl

theorem latticePoint_injective {M : ℕ} (hM : 0 < M) (c : Fin 2 → ℤ) :
    Function.Injective (latticePoint M c) := by
  intro d e h
  funext i
  have hi := congrArg (fun p : Plane => p i) h
  simp only [latticePoint_apply,
    div_left_inj' (show (M : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)),
    sub_left_inj] at hi
  exact_mod_cast hi

theorem latticePoint_mem_unit {M : ℕ} (hM : 0 < M) {c d : Fin 2 → ℤ}
    (hdiv : ∀ i, d i / (M : ℤ) = c i) (i : Fin 2) :
    latticePoint M c d i ∈ Set.Ico (0 : ℝ) 1 := by
  have hMZ : (0 : ℤ) < M := Nat.cast_pos.mpr hM
  have hlo := Int.ediv_mul_le (d i) (ne_of_gt hMZ)
  have hhi := Int.emod_lt_of_pos (d i) hMZ
  have hsum := Int.emod_add_mul_ediv (d i) (M : ℤ)
  rw [hdiv i] at hlo hsum
  have hlo' : (0 : ℝ) ≤ (d i : ℝ) - (M : ℝ) * c i := by
    exact_mod_cast (by nlinarith : 0 ≤ d i - (M : ℤ) * c i)
  have hhi' : (d i : ℝ) - (M : ℝ) * c i < M := by
    exact_mod_cast (by nlinarith : d i - (M : ℤ) * c i < M)
  exact ⟨div_nonneg hlo' (Nat.cast_nonneg _),
    (div_lt_one (Nat.cast_pos.mpr hM)).mpr hhi'⟩

theorem latticePoint_separated {M : ℕ} (hM : 0 < M) (c : Fin 2 → ℤ)
    {d e : Fin 2 → ℤ} (hne : d ≠ e) :
    1 / (M : ℝ) ≤ dist (latticePoint M c d) (latticePoint M c e) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hunit : (1 : ℝ) ≤ |(d i : ℝ) - e i| := by
    exact_mod_cast (Int.one_le_abs (sub_ne_zero.mpr hi))
  have hcoord : |latticePoint M c d i - latticePoint M c e i| =
      |(d i : ℝ) - e i| / M := by
    simp only [latticePoint_apply, ← sub_div, sub_sub_sub_cancel_right,
      abs_div, abs_of_pos (show (0 : ℝ) < M from Nat.cast_pos.mpr hM)]
  calc
    1 / (M : ℝ) ≤ |(d i : ℝ) - e i| / M :=
      div_le_div_of_nonneg_right hunit (Nat.cast_nonneg _)
    _ = |latticePoint M c d i - latticePoint M c e i| := hcoord.symm
    _ ≤ _ := coordinate_dist_le _ _ i

/-- The lower corner of a level-`b` cell, expressed in level-`a` coordinates. -/
noncomputable def windowPoint (N a b : ℕ) (x y : Plane) : Plane :=
  latticePoint (2 ^ (N * (b - a))) (blockGrid N a x) (blockGrid N b y)

/-- One canonically located point for every occupied fine cell in a parent. -/
noncomputable def windowPoints (N a b : ℕ) (P : Finset Plane) (x : Plane) : Finset Plane := by
  classical
  exact (cell P (blockGrid N a) x).image (windowPoint N a b x)

theorem windowPoint_eq_iff (N a b : ℕ) (x y z : Plane) :
    windowPoint N a b x y = windowPoint N a b x z ↔ blockGrid N b y = blockGrid N b z :=
  (latticePoint_injective (by positivity : 0 < (2 : ℕ) ^ (N * (b - a))) _).eq_iff

theorem windowPoints_card (N a b : ℕ) (P : Finset Plane) (x : Plane) :
    (windowPoints N a b P x).card =
      (cells (cell P (blockGrid N a) x) (blockGrid N b)).card := by
  classical
  have hM : 0 < (2 : ℕ) ^ (N * (b - a)) := by positivity
  change ((cell P (blockGrid N a) x).image
    ((latticePoint (2 ^ (N * (b - a))) (blockGrid N a x)) ∘ blockGrid N b)).card = _
  rw [← image_image, card_image_of_injective _ (latticePoint_injective hM _)]
  rfl

theorem windowPoints_mem_unit (N a b : ℕ) (hab : a ≤ b) (P : Finset Plane) (x : Plane)
    {z : Plane} (hz : z ∈ windowPoints N a b P x) (i : Fin 2) :
    z i ∈ Set.Ico (0 : ℝ) 1 := by
  classical
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
  obtain ⟨hyP, hya⟩ := mem_cell.mp hy
  apply latticePoint_mem_unit (by positivity)
  intro j
  rw [Submission.Obl.br3_rw_regularize.blockGrid_div N a b hab y j, congrFun hya j]

theorem windowPoints_separated (N a b : ℕ) (P : Finset Plane) (x : Plane)
    {z w : Plane} (hz : z ∈ windowPoints N a b P x)
    (hw : w ∈ windowPoints N a b P x) (hne : z ≠ w) :
    1 / (2 : ℝ) ^ (N * (b - a)) ≤ dist z w := by
  classical
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
  obtain ⟨y', hy', rfl⟩ := mem_image.mp hw
  have hne' : blockGrid N b y ≠ blockGrid N b y' := by
    intro h
    exact hne (congrArg (latticePoint (2 ^ (N * (b - a))) (blockGrid N a x)) h)
  simpa only [windowPoint, Nat.cast_pow, Nat.cast_ofNat] using
    latticePoint_separated (by positivity : 0 < (2 : ℕ) ^ (N * (b - a)))
      (blockGrid N a x) hne'

theorem windowPoints_card_mul_population (N a b : ℕ) (hab : a ≤ b)
    (P : Finset Plane) {x : Plane} (hx : x ∈ P) (p : ℕ)
    (hpop : ∀ y ∈ P, (cell P (blockGrid N b) y).card = p) :
    (windowPoints N a b P x).card * p = (cell P (blockGrid N a) x).card := by
  classical
  rw [windowPoints_card]
  have h := grid_population_eq_children_mul N a b hab P hx (by
    intro y hy
    rw [hpop y hy, hpop x hx])
  rw [hpop x hx] at h
  exact h.symm

/-- Filtering the normalized cell set corresponds to keeping whole fine cells. -/
theorem windowPoints_filter_card_mul_population (N a b : ℕ) (hab : a ≤ b)
    (P : Finset Plane) {x : Plane} (hx : x ∈ P) (p : ℕ)
    (hpop : ∀ y ∈ P, (cell P (blockGrid N b) y).card = p)
    (F : Plane → Prop) [DecidablePred F] :
    ((windowPoints N a b P x).filter F).card * p =
      ((cell P (blockGrid N a) x).filter (fun y => F (windowPoint N a b x y))).card := by
  classical
  let S := cell P (blockGrid N a) x
  let f := windowPoint N a b x
  let V := (S.image f).filter F
  have hmass z (hz : z ∈ V) : (S.filter (fun y => f y = z)).card = p := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (mem_filter.mp hz).1
    have hf : S.filter (fun z => f z = f y) = cell P (blockGrid N b) y := by
      change S.filter (fun z => windowPoint N a b x z = windowPoint N a b x y) = _
      simp_rw [windowPoint_eq_iff]
      exact cell_of_refinement
        (fun z _ w _ h => Submission.Obl.br3_rw_regularize.blockGrid_nesting N a b hab z w h)
        hx hy
    rw [hf]
    exact hpop y (cell_subset _ _ _ hy)
  have hcount := Submission.Obl.br3_rw_regularize.card_filter_mem S f V p hmass
  have hfilt : S.filter (fun y => f y ∈ V) = S.filter (fun y => F (f y)) := by
    apply filter_congr
    intro y hy
    simp only [V, mem_filter, mem_image_of_mem f hy, true_and]
  rw [hfilt] at hcount
  exact hcount.symm

end Submission.Obl.br3_rw_multiscale_of_expansion
