-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/BourgainBoundedExclusion.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.BourgainGraphExclusion
import Submission.Obl.br3_rw_epsilon_gain.BourgainBoundedBins

namespace Submission.Obl.br3_rw_epsilon_gain.TorusGrid

open Submission.Lib.BR3Incidence
open scoped Classical

/-- The bounded line-graph interface for the actual Case A window.
The code budgets come from minimum pin degree and the window quadratic bound.
Directions are already coarse representatives of the heavy columns. -/
def BoundedLineGraphExclusion (d β γ η D : ℝ) : Prop := by
  classical
  exact ∀ δ : ℝ, 0 < δ → δ < D →
    ∀ {ι : Type*} (J : Finset ι) (p : ι → Plane), J.Nonempty →
    (∀ j ∈ J, |p j 0| ≤ 1 ∧ |p j 1 - 4 * p j 0| ≤ 8) →
    (∀ j ∈ J, ∀ k ∈ J, j ≠ k → δ / 1160 ≤ dist (p j) (p k)) →
    (∀ x y R : ℝ, δ ≤ R →
      ((J.filter (fun j => |p j 0 - x| ≤ R ∧ |p j 1 - y| ≤ R)).card : ℝ) ≤
        δ ^ (-η) * R ^ d * J.card) →
    ∀ S : Finset ℝ, S.Nonempty →
    (∀ y ∈ S, |y| ≤ 4) →
    (∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → δ ≤ |y - y'|) →
    (∀ x R : ℝ, δ ≤ R →
      ((S.filter (fun y => |y - x| ≤ R)).card : ℝ) ≤ δ ^ (-η) * R ^ β * S.card) →
    ∀ R : ℝ → ι → Prop,
    δ ^ η * (S.card : ℝ) * J.card ≤
      ((((S ×ˢ J).filter (fun q : ℝ × ι => R q.1 q.2))).card : ℝ) →
    ∀ code : ℝ → ι → ℝ,
    (∀ y ∈ S, ∀ j ∈ J, R y j → |p j 0 * y + p j 1 - code y j| ≤ δ) →
    (∀ y ∈ S, (((J.filter (R y)).image (fun j => ⌊code y j / δ⌋)).card : ℝ) ≤
      δ ^ (-(1 - γ))) →
    (∀ y ∈ S, (((J.filter (R y)).image (fun j => ⌊code y j / δ⌋)).card : ℝ) ^ 2 ≤
      δ ^ (-η) * J.card) → False

/-- The bounded affine line-graph exclusion for every positive parameter and
direction dimension, with no restriction that the parameter dimension exceed one. -/
theorem bounded_line_graph_exclusion {d β γ : ℝ}
    (hd : 0 < d) (hd2 : d ≤ 2) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧ D ≤ 1 ∧ BoundedLineGraphExclusion d β γ η D := by
  classical
  let κ := min (d / 4) (min β (min (γ / 8) (1 / 4)))
  have hκ : 0 < κ := lt_min (by linarith) (lt_min hβ (lt_min (by linarith) (by norm_num)))
  have hκd : κ ≤ d / 4 := min_le_left _ _
  have hκβ : κ ≤ β := (min_le_right _ _).trans (min_le_left _ _)
  have hκγ : κ ≤ γ / 8 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hκ1 : κ ≤ 1 / 4 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨η, D, hη, hD, hD1, hexcl⟩ := uniform_tagged_graph_exclusion hκ (by linarith)
  let η₀ := min (η / 4) (κ / 4)
  have hη₀ : 0 < η₀ := lt_min (by linarith) (by linarith)
  have hη₀η : η₀ ≤ η / 4 := min_le_left _ _
  have hη₀κ : η₀ ≤ κ / 4 := min_le_right _ _
  obtain ⟨D₁, hD₁, hD₁1, hpower⟩ :=
    Submission.Obl.br3_bourgain_subset_projection.Counting.exists_power_bound 2000000000 hη₀
  refine ⟨η₀, min D D₁, hη₀, lt_min hD hD₁, (min_le_left _ _).trans hD1, ?_⟩
  intro δ hδ hδD ι J p hJ hbox hsep hNC S hS hSbox hSsep hSNC R hdense code hclose hcap hquad
  let μ := δ / 37120
  let z (j : ι) := lineBox (p j)
  let S' := S.image columnBox
  let R' (a : ℝ) (j : ι) := R (uncolumnBox a) j
  let code' (a : ℝ) (j : ι) := z j 1 - a * z j 0
  have hδ1 : δ < 1 := hδD.trans_le ((min_le_left _ _).trans hD1)
  have hμ : 0 < μ := div_pos hδ (by norm_num)
  have hμδ : μ ≤ δ := by dsimp [μ]; linarith
  have hμ1 : μ ≤ 1 := hμδ.trans hδ1.le
  have hC : (2000000000 : ℝ) ≤ δ ^ (-η₀) :=
    hpower δ hδ (hδD.le.trans (min_le_right _ _))
  have hcost (X : ℝ) (hX : X ≤ 2000000000) : X * δ ^ (-η₀) ≤ μ ^ (-η) := by
    calc
      X * δ ^ (-η₀) ≤ 2000000000 * δ ^ (-η₀) :=
        mul_le_mul_of_nonneg_right hX (Real.rpow_nonneg hδ.le _)
      _ ≤ δ ^ (-η) :=
        Submission.Obl.br3_heavy_transverse_projection_grid.constant_mul_rpow_le
          hδ hδ1.le hC (by linarith)
      _ ≤ μ ^ (-η) := Real.rpow_le_rpow_of_nonpos hμ hμδ (by linarith)
  have hpinj : Set.InjOn p (↑J : Set ι) :=
    Submission.Lib.BR3AffineGain.Affine.NormalChart.image_injOn_of_separated
      (div_pos hδ (by norm_num)) hsep
  have hzleft : Function.LeftInverse unlineBox lineBox := unlineBox_lineBox
  have hzinj : Set.InjOn z (↑J : Set ι) := by
    intro j hj k hk h
    exact hpinj hj hk (hzleft.injective h)
  have hzcard : (J.image z).card = J.card := Finset.card_image_of_injOn hzinj
  have hzbox : ∀ x ∈ J.image z, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact lineBox_unit (hbox j hj).1 (hbox j hj).2
  have hzsep : ∀ x ∈ J.image z, ∀ y ∈ J.image z, x ≠ y → μ ≤ dist x y := by
    intro x hx y hy hxy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    have hjk : j ≠ k := fun h => hxy (congrArg z h)
    have hs := hsep j hj k hk hjk
    have hh := unlineBox_dist (z j) (z k)
    simp only [z, unlineBox_lineBox] at hh
    dsimp [μ]
    linarith
  have hzNC₀ : Nonconcentrated μ d (δ ^ (-η₀) * (37120 : ℝ) ^ d) (J.image z) := by
    intro x r hμr hr1
    have hr : 0 < r := hμ.trans_le hμr
    have hδr : δ ≤ 37120 * r := by dsimp [μ] at hμr; linarith
    let F := J.filter (fun j => |p j 0 - unlineBox x 0| ≤ 37120 * r ∧
      |p j 1 - unlineBox x 1| ≤ 37120 * r)
    have hsub : (J.image z).filter (fun y => dist y x ≤ r) ⊆ F.image z := by
      intro y hy
      obtain ⟨hyJ, hyx⟩ := Finset.mem_filter.mp hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hyJ
      have hh := unlineBox_dist (z j) x
      simp only [z, unlineBox_lineBox] at hh
      have hd' : dist (p j) (unlineBox x) ≤ 37120 * r := by
        nlinarith [dist_nonneg (x := z j) (y := x)]
      refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, ?_⟩, rfl⟩
      exact ⟨(Submission.Lib.BR3AffineGain.Affine.NormalChart.coord_sub_le_dist _ _ 0).trans hd',
        (Submission.Lib.BR3AffineGain.Affine.NormalChart.coord_sub_le_dist _ _ 1).trans hd'⟩
    calc
      (((J.image z).filter (fun y => dist y x ≤ r)).card : ℝ) ≤ F.card := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
      _ ≤ δ ^ (-η₀) * (37120 * r) ^ d * J.card := hNC _ _ _ hδr
      _ = (δ ^ (-η₀) * (37120 : ℝ) ^ d) * r ^ d * (J.image z).card := by
        rw [hzcard, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 37120) hr.le]
        ring
  have hzNC : Nonconcentrated μ d (μ ^ (-η)) (J.image z) := hzNC₀.mono_constant hμ (by
    rw [mul_comm]
    apply hcost
    calc
      (37120 : ℝ) ^ d ≤ (37120 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hd2
      _ ≤ 2000000000 := by norm_num)
  have hzfibre : ∀ x, ((J.filter (fun j => z j = x)).card : ℝ) ≤ μ ^ (-η) := by
    intro x
    have hh : (J.filter (fun j => z j = x)).card ≤ 1 := Finset.card_le_one.mpr (by
      intro j hj k hk
      exact hzinj (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hk).1
        ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2.symm))
    exact (show ((J.filter (fun j => z j = x)).card : ℝ) ≤ 1 by exact_mod_cast hh).trans
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hμ hμ1 (by linarith))
  have hcolleft : Function.LeftInverse uncolumnBox columnBox := uncolumnBox_columnBox
  have hS'card : S'.card = S.card := Finset.card_image_of_injective S hcolleft.injective
  have hS'NC₀ : Nonconcentrated μ β (δ ^ (-η₀) * (37120 : ℝ) ^ β) S' :=
    nonconcentrated_image_of_inverse hδ.le (by norm_num) hβ.le
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1.le (by linarith))
      columnBox uncolumnBox hcolleft
      (fun a b => (uncolumnBox_dist a b).trans (by nlinarith [dist_nonneg (x := a) (y := b)]))
      S (fun x r hδr _ => by simpa only [Real.dist_eq] using hSNC x r hδr)
  have hS'NC : Nonconcentrated μ β (μ ^ (-η)) S' := hS'NC₀.mono_constant hμ (by
    rw [mul_comm]
    apply hcost
    calc
      (37120 : ℝ) ^ β ≤ (37120 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ 2000000000 := by norm_num)
  have hS'box : ∀ a ∈ S', a ∈ Set.Icc (0 : ℝ) 1 := by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    exact columnBox_unit (hSbox y hy)
  have hS'sep : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → μ ≤ |a - b| := by
    intro a ha b hb hab
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hb
    have hyy' : y ≠ y' := fun h => hab (congrArg columnBox h)
    have hs := hSsep y hy y' hy' hyy'
    have hh := uncolumnBox_dist (columnBox y) (columnBox y')
    simp only [uncolumnBox_columnBox, Real.dist_eq] at hh
    dsimp [μ]
    linarith
  have hrelation :
      ((((S' ×ˢ J).filter (fun q : ℝ × ι => R' q.1 q.2))).card : ℝ) =
      ((((S ×ˢ J).filter (fun q : ℝ × ι => R q.1 q.2))).card : ℝ) := by
    rw [Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData.card_filter_product_eq_sum,
      Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData.card_filter_product_eq_sum]
    dsimp [S']
    rw [Finset.sum_image (fun a _ b _ hab => hcolleft.injective hab)]
    apply Finset.sum_congr rfl
    intro y hy
    simp only [R', uncolumnBox_columnBox]
  have hμdense : μ ^ η * (S'.card : ℝ) * J.card ≤
      ((((S' ×ˢ J).filter (fun q : ℝ × ι => R' q.1 q.2))).card : ℝ) := by
    rw [hrelation, hS'card]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans hdense
    exact (Real.rpow_le_rpow hμ.le hμδ hη.le).trans
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith))
  have hbins (y : ℝ) (hy : y ∈ S) :
      (((J.filter (R' (columnBox y))).image (fun j => ⌊code' (columnBox y) j / μ⌋)).card : ℝ) ≤
        9283 * (((J.filter (R y)).image (fun j => ⌊code y j / δ⌋)).card : ℝ) := by
    simpa only [R', code', z, uncolumnBox_columnBox] using
      bounded_line_projection_bins (J.filter (R y)) p (code y) y hδ
        (fun j hj => hclose y hy j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2)
  have hcap' : ∀ a ∈ S', (((J.filter (R' a)).image (fun j => ⌊code' a j / μ⌋)).card : ℝ) ≤
      μ ^ (-(1 - γ / 2)) := by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    calc
      _ ≤ 9283 * (((J.filter (R y)).image (fun j => ⌊code y j / δ⌋)).card : ℝ) := hbins y hy
      _ ≤ 9283 * δ ^ (-(1 - γ)) := mul_le_mul_of_nonneg_left (hcap y hy) (by norm_num)
      _ ≤ δ ^ (-(1 - γ / 2)) :=
        Submission.Obl.br3_heavy_transverse_projection_grid.constant_mul_rpow_le
          hδ hδ1.le ((by norm_num : (9283 : ℝ) ≤ 2000000000).trans hC) (by linarith)
      _ ≤ μ ^ (-(1 - γ / 2)) := Real.rpow_le_rpow_of_nonpos hμ hμδ (by linarith)
  have hquad' : ∀ a ∈ S', (((J.filter (R' a)).image (fun j => ⌊code' a j / μ⌋)).card : ℝ) ^ 2 ≤
      μ ^ (-η) * J.card := by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    have hh := (sq_le_sq₀ (Nat.cast_nonneg _)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9283) (Nat.cast_nonneg _))).mpr (hbins y hy)
    rw [mul_pow] at hh
    calc
      _ ≤ 9283 ^ 2 * (((J.filter (R y)).image (fun j => ⌊code y j / δ⌋)).card : ℝ) ^ 2 := hh
      _ ≤ 9283 ^ 2 * (δ ^ (-η₀) * J.card) := mul_le_mul_of_nonneg_left (hquad y hy) (by positivity)
      _ = (9283 ^ 2 * δ ^ (-η₀)) * J.card := by ring
      _ ≤ μ ^ (-η) * J.card := mul_le_mul_of_nonneg_right (hcost _ (by norm_num)) (Nat.cast_nonneg _)
  exact hexcl d β (γ / 2) μ (by linarith) hκβ (by linarith) hμ
    (hμδ.trans_lt (hδD.trans_le (min_le_left _ _))) J z (hJ.image z) hzbox hzsep hzNC hzfibre
    S' (hS.image columnBox) hS'box hS'sep hS'NC R' hμdense code'
    (fun a _ j _ _ => by dsimp [code']; rw [sub_self, abs_zero]; positivity) hcap' hquad'

end Submission.Obl.br3_rw_epsilon_gain.TorusGrid
