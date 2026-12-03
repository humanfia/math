-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/TranslationGraph.lean.
-- Existing source and provenance comments are retained below.
import Submission.Lib.BR3TwoSided.Basic
import Submission.Obl.br3_rw_epsilon_gain.BourgainLineChart
import Submission.Obl.br3_rw_degree_controlled_collision_localization.Thinning
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.GraphProjection

/-!
# Attached-line geometry for translated point restoration

The same affine map acts on every line in each translated copy. Thus its union
cost is the number of translations, while the line rows retain a common size.
-/

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.TranslationGraph

open Finset
open scoped BigOperators Classical
open Submission.Lib.BR3Incidence (Plane Nonconcentrated plane_dist_le)
open Submission.Lib.BR3TwoSided (Configuration)

noncomputable def pointMap (x : Plane) : Plane := (1 / 4 : ℝ) • x

noncomputable def lineMap (v l : Plane) : Plane :=
  !₂[l 0, (l 1 + v 1 - l 0 * v 0) / 4]

noncomputable def lineInv (v l : Plane) : Plane :=
  !₂[l 0, 4 * l 1 - v 1 + l 0 * v 0]

theorem line_leftInverse (v : Plane) : Function.LeftInverse (lineInv v) (lineMap v) := by
  intro l
  ext i
  fin_cases i <;> simp [lineInv, lineMap] <;> ring

theorem point_leftInverse : Function.LeftInverse (fun x : Plane => (4 : ℝ) • x) pointMap := by
  intro x
  simp [pointMap, smul_smul]

theorem point_dist (x y : Plane) : dist (pointMap x) (pointMap y) = dist x y / 4 := by
  simp [pointMap, dist_smul₀, Real.norm_eq_abs, mul_comm, div_eq_mul_inv]

theorem lineInv_lipschitz {v : Plane} (hv : |v 0| ≤ 1) (x y : Plane) :
    dist (lineInv v x) (lineInv v y) ≤ 6 * dist x y := by
  have h0 := Submission.Lib.BR3TwoSided.Packing.coordinate_dist_le x y 0
  have h1 := Submission.Lib.BR3TwoSided.Packing.coordinate_dist_le x y 1
  have hprod : |(x 0 - y 0) * v 0| ≤ dist x y := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans h0
  have hfour : |4 * (x 1 - y 1)| ≤ 4 * dist x y := by
    rw [abs_mul]
    norm_num
    linarith
  have hsum := abs_add_le (4 * (x 1 - y 1)) ((x 0 - y 0) * v 0)
  have hdist := plane_dist_le (lineInv v x) (lineInv v y)
  change dist (lineInv v x) (lineInv v y) ≤ |x 0 - y 0| +
    |(4 * x 1 - v 1 + x 0 * v 0) - (4 * y 1 - v 1 + y 0 * v 0)| at hdist
  have hid : (4 * x 1 - v 1 + x 0 * v 0) - (4 * y 1 - v 1 + y 0 * v 0) =
      4 * (x 1 - y 1) + (x 0 - y 0) * v 0 := by ring
  rw [hid] at hdist
  linarith

theorem line_box {v l : Plane} (hv : ∀ i : Fin 2, 0 ≤ v i ∧ v i ≤ 1)
    (hl : |l 0| ≤ 1 ∧ |l 1| ≤ 1) :
    |lineMap v l 0| ≤ 1 ∧ |lineMap v l 1| ≤ 1 := by
  have hv0 : |v 0| ≤ 1 := by rw [abs_of_nonneg (hv 0).1]; exact (hv 0).2
  have hv1 : |v 1| ≤ 1 := by rw [abs_of_nonneg (hv 1).1]; exact (hv 1).2
  change |l 0| ≤ 1 ∧ |(l 1 + v 1 - l 0 * v 0) / 4| ≤ 1
  refine ⟨hl.1, ?_⟩
  rw [abs_div]
  norm_num
  have hp : |l 0 * v 0| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hl.1 hv0 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h := (abs_sub (l 1 + v 1) (l 0 * v 0)).trans
    (add_le_add (abs_add_le (l 1) (v 1)) (le_refl _))
  linarith

theorem point_box {x : Plane} (hx : |x 0| ≤ 2 ∧ |x 1| ≤ 2) :
    |pointMap x 0| ≤ 1 ∧ |pointMap x 1| ≤ 1 := by
  change |(1 / 4 : ℝ) * x 0| ≤ 1 ∧ |(1 / 4 : ℝ) * x 1| ≤ 1
  simp only [abs_mul]
  norm_num
  constructor <;> linarith [hx.1, hx.2]

theorem residual_identity (x v l : Plane) :
    (pointMap (x + v)) 1 - (lineMap v l) 0 * (pointMap (x + v)) 0 - (lineMap v l) 1 =
      (x 1 - l 0 * x 0 - l 1) / 4 := by
  simp [pointMap, lineMap, PiLp.add_apply, PiLp.smul_apply]
  ring

theorem line_sep {ρ : ℝ} (hρ : 0 < ρ) {v : Plane} (hv : |v 0| ≤ 1)
    {l l' : Plane} (hsep : 2 * ρ ≤ dist l l') :
    ρ / 4 ≤ dist (lineMap v l) (lineMap v l') := by
  have h := lineInv_lipschitz hv (lineMap v l) (lineMap v l')
  rw [line_leftInverse v l, line_leftInverse v l'] at h
  linarith

noncomputable def fibreSize (m : ℕ) : ℕ := ⌈(m : ℝ) / 400⌉₊

theorem fibreSize_pos {m : ℕ} (hm : 0 < m) : 0 < fibreSize m := by
  apply Nat.ceil_pos.mpr
  exact div_pos (Nat.cast_pos.mpr hm) (by norm_num)

theorem fibreSize_mass (m : ℕ) : (m : ℝ) ≤ 400 * fibreSize m := by
  have h : (m : ℝ) / 400 ≤ fibreSize m := Nat.le_ceil _
  linarith

/-- Common cardinality can be restored after the fixed separation thinning. -/
theorem thin_pencil {ρ s C : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C)
    (S : Finset Plane) (m : ℕ) (hcard : S.card = m)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ρ ≤ dist x y)
    (hNC : Nonconcentrated ρ s C S) :
    ∃ U ⊆ S, U.card = fibreSize m ∧
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → 2 * ρ ≤ dist x y) ∧
      Nonconcentrated ρ s (400 * C) U := by
  classical
  obtain ⟨R, hRS, hRsep, hRcard⟩ :=
    Submission.Obl.br3_rw_degree_controlled_collision_localization.exists_double_separated_subset hρ S hsep
  have hsize : fibreSize m ≤ R.card := by
    apply Nat.ceil_le.mpr
    rw [hcard] at hRcard
    linarith
  obtain ⟨U, hUR, hUcard⟩ := exists_subset_card_eq hsize
  refine ⟨U, hUR.trans hRS, hUcard, fun x hx y hy hxy => hRsep x (hUR hx) y (hUR hy) hxy, ?_⟩
  apply Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.nonconcentrated_subset_card
    hNC hρ (hUR.trans hRS)
  rw [hcard, hUcard]
  have h := mul_le_mul_of_nonneg_left (fibreSize_mass m) hC
  nlinarith

theorem pointMap_nc {ρ d C : ℝ} (hρ : 0 ≤ ρ) (hd : 0 ≤ d) (hC : 1 ≤ C)
    (Q : Finset Plane) (hQ : Nonconcentrated ρ d C Q) :
    Nonconcentrated (ρ / 4) d (C * (4 : ℝ) ^ d) (Q.image pointMap) := by
  have hinv : ∀ x y : Plane, dist ((4 : ℝ) • x) ((4 : ℝ) • y) ≤ 4 * dist x y := by
    intro x y
    simp [dist_smul₀]
  have h := Submission.Obl.br3_rw_epsilon_gain.TorusGrid.nonconcentrated_image_of_inverse
    hρ (by norm_num : (0 : ℝ) < 4) hd hC pointMap (fun x : Plane => (4 : ℝ) • x)
    point_leftInverse hinv Q hQ
  convert h using 1 <;> congr 1 <;> exact Subsingleton.elim _ _

theorem lineMap_nc {ρ s C : ℝ} (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hC : 1 ≤ C)
    {v : Plane} (hv : |v 0| ≤ 1) (S : Finset Plane)
    (hS : Nonconcentrated ρ s C S) :
    Nonconcentrated (ρ / 4) s (C * (6 : ℝ) ^ s) (S.image (lineMap v)) := by
  have h := Submission.Obl.br3_rw_epsilon_gain.TorusGrid.nonconcentrated_image_of_inverse
    hρ (by norm_num : (0 : ℝ) < 6) hs hC (lineMap v) (lineInv v)
    (line_leftInverse v) (lineInv_lipschitz hv) S hS
  have h' : Nonconcentrated (ρ / 6) s (C * (6 : ℝ) ^ s) (S.image (lineMap v)) := by
    convert h using 1 <;> congr 1 <;> exact Subsingleton.elim _ _
  intro z r hr hr1
  have hr6 : ρ / 6 ≤ r := by linarith
  exact h' z r hr6 hr1

/-- An actual translated point restoration carries its original attached
pencils to a genuine configuration. Every line is charged to one of the same
ambient translates of the original union. -/
theorem configuration_of_translated_points {ρ η η' s d d' A : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hs : 0 ≤ s) (hd' : 0 ≤ d')
    (hA : 1 ≤ A)
    (hpoint : A * (4 : ℝ) ^ d' ≤ (ρ / 4) ^ (-η'))
    (hline : (400 * ρ ^ (-η)) * (6 : ℝ) ^ s ≤ (ρ / 4) ^ (-η'))
    (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane)
    (hcfg : Configuration ρ η s d P m T)
    (W Q : Finset Plane) (tag : Plane → Plane × Plane)
    (hW : ∀ v ∈ W, ∀ i : Fin 2, 0 ≤ v i ∧ v i ≤ 1)
    (hQ : Q.Nonempty)
    (htag : ∀ x ∈ Q, (tag x).1 ∈ W ∧ (tag x).2 ∈ P ∧ x = (tag x).2 + (tag x).1)
    (hQbox : ∀ x ∈ Q, |x 0| ≤ 2 ∧ |x 1| ≤ 2)
    (hQNC : Nonconcentrated ρ d' A Q)
    (hQsep : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ρ ≤ dist x y) :
    ∃ T' : Plane → Finset Plane,
      Configuration (ρ / 4) η' s d' (Q.image pointMap) (fibreSize m) T' ∧
      (m : ℝ) ≤ 400 * fibreSize m ∧
      ((Q.image pointMap).biUnion T').card ≤ W.card * (P.biUnion T).card := by
  classical
  have hpow : 1 ≤ ρ ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by linarith)
  have hC : 1 ≤ 400 * ρ ^ (-η) := by linarith
  have hex : ∀ x : Plane, ∃ U : Finset Plane, x ∈ P →
      U ⊆ T x ∧ U.card = fibreSize m ∧
      (∀ l ∈ U, ∀ l' ∈ U, l ≠ l' → 2 * ρ ≤ dist l l') ∧
      Nonconcentrated ρ s (400 * ρ ^ (-η)) U := by
    intro x
    by_cases hx : x ∈ P
    · obtain ⟨U, hUT, hUc, hUs, hUNC⟩ := thin_pencil hρ (by positivity) (T x) m
        (hcfg.2.2.2.2.2 x hx).1 (hcfg.2.2.2.2.2 x hx).2.2.1
        (hcfg.2.2.2.2.2 x hx).2.2.2.1
      exact ⟨U, fun _ => ⟨hUT, hUc, hUs, hUNC⟩⟩
    · exact ⟨∅, fun h => (hx h).elim⟩
  choose U hU using hex
  let T' : Plane → Finset Plane := fun p =>
    (U (tag ((4 : ℝ) • p)).2).image (lineMap (tag ((4 : ℝ) • p)).1)
  have hT' (q : Plane) : T' (pointMap q) =
      (U (tag q).2).image (lineMap (tag q).1) := by
    simp only [T', point_leftInverse q]
  have hcfg' : Configuration (ρ / 4) η' s d' (Q.image pointMap) (fibreSize m) T' := by
    refine ⟨?_, ?_, ?_, ?_, fibreSize_pos hcfg.2.2.2.2.1, ?_⟩
    · obtain ⟨q, hq⟩ := hQ
      exact ⟨pointMap q, mem_image_of_mem pointMap hq⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      exact point_box (hQbox q hq)
    · intro p hp p' hp' hpp'
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      obtain ⟨q', hq', rfl⟩ := mem_image.mp hp'
      rw [point_dist]
      exact div_le_div_of_nonneg_right (hQsep q hq q' hq' (fun h => hpp' (congrArg pointMap h)))
        (by norm_num)
    · exact (pointMap_nc hρ.le hd' hA Q hQNC).mono_constant (by positivity) hpoint
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      rw [hT']
      have hsrc := (htag q hq).2.1
      have hv := hW (tag q).1 (htag q hq).1
      have hv0 : |(tag q).1 0| ≤ 1 := by
        rw [abs_of_nonneg (hv 0).1]
        exact (hv 0).2
      obtain ⟨hUT, hUc, hUs, hUNC⟩ := hU (tag q).2 hsrc
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [card_image_of_injective _ (line_leftInverse (tag q).1).injective, hUc]
      · intro l hl
        obtain ⟨l₀, hl₀, rfl⟩ := mem_image.mp hl
        exact line_box hv ((hcfg.2.2.2.2.2 (tag q).2 hsrc).2.1 l₀ (hUT hl₀))
      · intro l hl l' hl' hll'
        obtain ⟨l₀, hl₀, rfl⟩ := mem_image.mp hl
        obtain ⟨l₁, hl₁, rfl⟩ := mem_image.mp hl'
        exact line_sep hρ hv0 (hUs l₀ hl₀ l₁ hl₁
          (fun h => hll' (congrArg (lineMap (tag q).1) h)))
      · exact (lineMap_nc hρ.le hs hC hv0 (U (tag q).2) hUNC).mono_constant (by positivity) hline
      · intro l hl
        obtain ⟨l₀, hl₀, rfl⟩ := mem_image.mp hl
        have hi := (hcfg.2.2.2.2.2 (tag q).2 hsrc).2.2.2.2 l₀ (hUT hl₀)
        have heq := residual_identity (tag q).2 (tag q).1 l₀
        rw [← (htag q hq).2.2] at heq
        rw [heq, abs_div]
        norm_num
        linarith
  refine ⟨T', hcfg', fibreSize_mass m, ?_⟩
  have hsub : (Q.image pointMap).biUnion T' ⊆
      W.biUnion (fun v => (P.biUnion T).image (lineMap v)) := by
    intro l hl
    obtain ⟨p, hp, hl⟩ := mem_biUnion.mp hl
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    rw [hT'] at hl
    obtain ⟨l₀, hl₀, rfl⟩ := mem_image.mp hl
    exact mem_biUnion.mpr ⟨(tag q).1, (htag q hq).1,
      mem_image.mpr ⟨l₀, mem_biUnion.mpr
        ⟨(tag q).2, (htag q hq).2.1, (hU (tag q).2 (htag q hq).2.1).1 hl₀⟩, rfl⟩⟩
  calc
    _ ≤ (W.biUnion (fun v => (P.biUnion T).image (lineMap v))).card := card_le_card hsub
    _ ≤ ∑ v ∈ W, ((P.biUnion T).image (lineMap v)).card := card_biUnion_le
    _ ≤ ∑ _v ∈ W, (P.biUnion T).card := sum_le_sum (fun _ _ => card_image_le)
    _ = _ := by simp

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.TranslationGraph
