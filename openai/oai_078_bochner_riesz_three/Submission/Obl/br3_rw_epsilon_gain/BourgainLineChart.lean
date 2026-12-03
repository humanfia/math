-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/BourgainLineChart.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.BourgainSizeGain
import Submission.Obl.br3_rw_epsilon_gain.ProjectionReflection

namespace Submission.Obl.br3_rw_epsilon_gain.TorusGrid

open Submission.Lib.BR3Incidence
open scoped Classical

/-- Inverse Lipschitz control transports normalized ball counts to a finer
mesh, including the radii whose inverse balls are larger than one. -/
theorem nonconcentrated_image_of_inverse {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {δ d C L : ℝ} (hδ : 0 ≤ δ) (hL : 0 < L) (hd : 0 ≤ d) (hC : 1 ≤ C)
    (f : E → F) (g : F → E) (hgf : Function.LeftInverse g f)
    (hinv : ∀ x y, dist (g x) (g y) ≤ L * dist x y)
    (P : Finset E) (hP : Nonconcentrated δ d C P) :
    Nonconcentrated (δ / L) d (C * L ^ d) (P.image f) := by
  classical
  intro z r hδr hr1
  have hδLr : δ ≤ L * r := by simpa only [mul_comm] using (div_le_iff₀ hL).mp hδr
  have hsub : (P.image f).filter (fun x => dist x z ≤ r) ⊆
      (P.filter (fun x => dist x (g z) ≤ L * r)).image f := by
    intro x hx
    obtain ⟨hxim, hdist⟩ := Finset.mem_filter.mp hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxim
    refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, ?_⟩, rfl⟩
    calc
      dist p (g z) = dist (g (f p)) (g z) := by rw [hgf p]
      _ ≤ L * dist (f p) z := hinv _ _
      _ ≤ L * r := mul_le_mul_of_nonneg_left hdist hL.le
  have hh := hP.count_le hC hd (g z) (L * r) hδLr
  have hcard : (P.image f).card = P.card := Finset.card_image_of_injective P hgf.injective
  calc
    (((P.image f).filter (fun x => dist x z ≤ r)).card : ℝ)
        ≤ ((P.filter (fun x => dist x (g z) ≤ L * r)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    _ ≤ C * (L * r) ^ d * P.card := hh
    _ = (C * L ^ d) * r ^ d * (P.image f).card := by
      rw [hcard, Real.mul_rpow hL.le ((div_nonneg hδ hL.le).trans hδr)]
      ring

/-- A fixed affine chart for bounded slope/intercept pairs. -/
noncomputable def lineBox (l : Plane) : Plane :=
  !₂[(1 - l 0) / 2, (l 1 - 4 * l 0 + 8) / 16]

noncomputable def unlineBox (z : Plane) : Plane :=
  !₂[1 - 2 * z 0, 16 * z 1 - 8 * z 0 - 4]

noncomputable def columnBox (y : ℝ) : ℝ := (y + 4) / 8

noncomputable def uncolumnBox (a : ℝ) : ℝ := 8 * a - 4

noncomputable def lineCodeBox (y u : ℝ) : ℝ := u / 16 + 1 / 2 - (y + 4) / 16

@[local simp] theorem lineBox_zero (l : Plane) : lineBox l 0 = (1 - l 0) / 2 := by simp [lineBox]
@[local simp] theorem lineBox_one (l : Plane) : lineBox l 1 = (l 1 - 4 * l 0 + 8) / 16 := by simp [lineBox]

@[local simp] theorem unlineBox_lineBox (l : Plane) : unlineBox (lineBox l) = l := by
  ext i
  fin_cases i <;> simp [unlineBox, lineBox] <;> ring

@[local simp] theorem lineBox_unlineBox (l : Plane) : lineBox (unlineBox l) = l := by
  ext i
  fin_cases i <;> simp [unlineBox, lineBox] <;> ring

@[local simp] theorem uncolumnBox_columnBox (y : ℝ) : uncolumnBox (columnBox y) = y := by
  simp [uncolumnBox, columnBox]
  ring

theorem lineBox_unit {l : Plane} (hc : |l 0| ≤ 1) (ha : |l 1 - 4 * l 0| ≤ 8) :
    ∀ i, lineBox l i ∈ Set.Icc (0 : ℝ) 1 := by
  have hcc := abs_le.mp hc
  have haa := abs_le.mp ha
  intro i
  fin_cases i
  · change 0 ≤ (1 - l 0) / 2 ∧ (1 - l 0) / 2 ≤ 1
    constructor <;> linarith
  · change 0 ≤ (l 1 - 4 * l 0 + 8) / 16 ∧ (l 1 - 4 * l 0 + 8) / 16 ≤ 1
    constructor <;> linarith

theorem columnBox_unit {y : ℝ} (hy : |y| ≤ 4) : columnBox y ∈ Set.Icc (0 : ℝ) 1 := by
  have hh := abs_le.mp hy
  dsimp [columnBox]
  constructor <;> linarith

theorem unlineBox_dist (x y : Plane) : dist (unlineBox x) (unlineBox y) ≤ 32 * dist x y := by
  have h0 := Submission.Lib.BR3AffineGain.Affine.NormalChart.coord_sub_le_dist x y 0
  have h1 := Submission.Lib.BR3AffineGain.Affine.NormalChart.coord_sub_le_dist x y 1
  have hfirst : |unlineBox x 0 - unlineBox y 0| = 2 * |x 0 - y 0| := by
    change |(1 - 2 * x 0) - (1 - 2 * y 0)| = 2 * |x 0 - y 0|
    rw [show (1 - 2 * x 0) - (1 - 2 * y 0) = -2 * (x 0 - y 0) by ring, abs_mul]
    norm_num
  have hsecond : |unlineBox x 1 - unlineBox y 1| ≤ 16 * |x 1 - y 1| + 8 * |x 0 - y 0| := by
    change |(16 * x 1 - 8 * x 0 - 4) - (16 * y 1 - 8 * y 0 - 4)| ≤ _
    rw [show (16 * x 1 - 8 * x 0 - 4) - (16 * y 1 - 8 * y 0 - 4) =
      16 * (x 1 - y 1) - 8 * (x 0 - y 0) by ring]
    simpa [abs_mul] using abs_sub (16 * (x 1 - y 1)) (8 * (x 0 - y 0))
  have hh := plane_dist_le (unlineBox x) (unlineBox y)
  rw [hfirst] at hh
  nlinarith [dist_nonneg (x := x) (y := y)]

theorem uncolumnBox_dist (a b : ℝ) : dist (uncolumnBox a) (uncolumnBox b) ≤ 32 * dist a b := by
  simp only [Real.dist_eq, uncolumnBox]
  rw [show (8 * a - 4) - (8 * b - 4) = 8 * (a - b) by ring, abs_mul]
  norm_num
  nlinarith [abs_nonneg (a - b)]

/-- The normalized minus projection is the original affine line height,
with only a column-dependent translation. -/
theorem lineBox_projection (l : Plane) (y : ℝ) :
    lineBox l 1 - columnBox y * lineBox l 0 = lineCodeBox y (l 0 * y + l 1) := by
  simp only [lineBox_zero, lineBox_one, columnBox, lineCodeBox]
  ring

theorem lineBox_code_close {l : Plane} {y u δ : ℝ}
    (h : |l 0 * y + l 1 - u| ≤ δ) :
    |lineBox l 1 - columnBox y * lineBox l 0 - lineCodeBox y u| ≤ 2 * (δ / 32) := by
  rw [lineBox_projection]
  have heq : lineCodeBox y (l 0 * y + l 1) - lineCodeBox y u = (l 0 * y + l 1 - u) / 16 := by
    dsimp [lineCodeBox]; ring
  rw [heq, abs_div]
  norm_num
  linarith

/-- Normalizing a column code costs at most a fixed factor in its occupied
bins, even though the normalization includes a column-dependent translation. -/
theorem lineBox_code_bins {ι : Type*} (F : Finset ι) (u : ι → ℝ) (y : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ((F.image (fun j => ⌊lineCodeBox y (u j) / (δ / 32)⌋)).card : ℝ) ≤
      142 * (F.image (fun j => ⌊u j / δ⌋)).card := by
  classical
  let b := 8 - (y + 4)
  have heq : (fun j => ⌊lineCodeBox y (u j) / (δ / 32)⌋) =
      (fun j => ⌊(u j + b) / (δ / 2)⌋) := by
    funext j
    congr 1
    dsimp [lineCodeBox, b]
    field_simp
    ring
  rw [heq]
  have ht := translated_bins_card_le F u (δ / 2) b
  have hf := GridRounding.bins_card_le_of_close F u u hδ (half_pos hδ)
    (by linarith) (fun _ _ => by rw [sub_self, abs_zero]; linarith)
  have ht' : ((F.image (fun j => ⌊(u j + b) / (δ / 2)⌋)).card : ℝ) ≤
      2 * (F.image (fun j => ⌊u j / (δ / 2)⌋)).card := by exact_mod_cast ht
  linarith

end Submission.Obl.br3_rw_epsilon_gain.TorusGrid
