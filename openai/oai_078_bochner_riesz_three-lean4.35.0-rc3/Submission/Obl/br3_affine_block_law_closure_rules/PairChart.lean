import Submission.Obl.br3_affine_block_law_closure_rules.LocalPairChart
import Submission.Obl.br3_affine_block_law_closure_rules.ParameterDirections
import Submission.Obl.br3_affine_block_law_closure_rules.ProjectiveCharts
import Submission.Obl.br3_affine_block_law_closure_rules.OriginalBinCaps

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset

/-- A single common dominant chart of separated original parameter pairs. -/
structure PairChart {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ : ℝ}
    (D : GroupedBlockLaw r A s σ ρ κ) (q : Fin D.M → Fin D.M → ℝ) (sep : ℝ) where
  vertical : Bool
  event : Finset (Fin D.M × Fin D.M)
  mass_lower : 1 / 4 ≤ ∑ ω ∈ event, q ω.1 ω.2
  separated : ∀ ω ∈ event,
    sep ≤ |frameX vertical (D.g ω.2 - D.g ω.1) (D.e ω.2 - D.e ω.1)| ∧
    |frameY vertical (D.g ω.2 - D.g ω.1) (D.e ω.2 - D.e ω.1)| ≤
      |frameX vertical (D.g ω.2 - D.g ω.1) (D.e ω.2 - D.e ω.1)|

namespace GroupedBlockLaw

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ : ℝ}
    (D : GroupedBlockLaw r A s σ ρ κ)

theorem exists_pairChart (hρ : 0 < ρ) (q : Fin D.M → Fin D.M → ℝ)
    (hq : ∀ a k, 0 ≤ q a k) (hq1 : ∑ a, ∑ k, q a k = 1)
    {C : ℝ} (hC : 0 ≤ C) (hdom : ∀ a k, q a k ≤ C * D.parameterPair a k)
    {sep : ℝ} (hρsep : ρ ≤ sep)
    (hsmall : (C * ρ ^ (-κ)) * (ρ ^ (-κ) * sep ^ s) ≤ 1 / 2) :
    Nonempty (PairChart D q sep) := by
  classical
  let good := fun ω : Fin D.M × Fin D.M =>
    sep ≤ max |D.g ω.2 - D.g ω.1| |D.e ω.2 - D.e ω.1|
  let chart := fun ω : Fin D.M × Fin D.M =>
    decide (|D.g ω.2 - D.g ω.1| < |D.e ω.2 - D.e ω.1|)
  have hrow (a : Fin D.M) :
      ∑ k ∈ univ.filter (fun k => ¬ good (a, k)), q a k ≤
        (C * ρ ^ (-κ)) * D.ν a * (ρ ^ (-κ) * sep ^ s) := by
    have hν : ∑ k ∈ univ.filter (fun k => ¬ good (a, k)), D.ν k ≤ ρ ^ (-κ) * sep ^ s := by
      apply le_trans _ (D.parameter_caps (D.g a) sep hρsep).1
      apply sum_le_sum_of_subset_of_nonneg
      · intro k hk
        have h := lt_of_not_ge (mem_filter.mp hk).2
        exact mem_filter.mpr ⟨mem_univ k, (le_max_left _ _).trans h.le⟩
      · intro k _ _
        exact D.label_nonneg k
    calc
      _ ≤ ∑ k ∈ univ.filter (fun k => ¬ good (a, k)), (C * ρ ^ (-κ)) * D.ν a * D.ν k := by
        apply sum_le_sum
        intro k _
        apply (hdom a k).trans
        have h := mul_le_mul_of_nonneg_left (D.parameterPair_product hρ a k) hC
        simpa only [mul_assoc] using h
      _ = (C * ρ ^ (-κ)) * D.ν a * ∑ k ∈ univ.filter (fun k => ¬ good (a, k)), D.ν k := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hν
        (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hρ.le _)) (D.label_nonneg a))
  have hbad : ∑ _ : Unit, ∑ ω ∈ univ.filter (fun ω => ¬ good ω), q ω.1 ω.2 ≤ 1 / 2 := by
    simp only [Fintype.sum_unique, sum_filter, Fintype.sum_prod_type]
    have h := sum_le_sum (s := univ) (fun a _ => hrow a)
    simp only [sum_filter, ← sum_mul, ← mul_sum, D.label_total, mul_one] at h
    exact h.trans (by simpa only [mul_comm, mul_left_comm, mul_assoc] using hsmall)
  obtain ⟨v, hv⟩ := exists_heavy_pin_chart (fun _ : Unit => fun ω : Fin D.M × Fin D.M => q ω.1 ω.2)
    (fun _ ω => hq ω.1 ω.2) (by simpa only [Fintype.sum_unique, Fintype.sum_prod_type] using hq1)
    good chart hbad
  refine ⟨{
    vertical := v, event := univ.filter (fun ω => good ω ∧ chart ω = v)
    mass_lower := by simpa only [Fintype.sum_unique] using hv
    separated := ?_ }⟩
  intro ω hω
  obtain ⟨hg, hc⟩ := (mem_filter.mp hω).2
  exact dominant_frame v hc hg

end GroupedBlockLaw

namespace PairChart

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ sep : ℝ}
    {D : GroupedBlockLaw r A s σ ρ κ} {q : Fin D.M → Fin D.M → ℝ}
    (L : PairChart D q sep)

noncomputable def law (k l : Fin D.M) : ℝ :=
  columnPair (fun _ : Unit => fun ω : Fin D.M × Fin D.M => q ω.1 ω.2) L.event () (k, l)

theorem law_nonneg (hq : ∀ k l, 0 ≤ q k l) (k l : Fin D.M) : 0 ≤ L.law k l :=
  parentPair_nonneg (fun (ω : Fin D.M × Fin D.M) (_ : Unit) => q ω.1 ω.2)
    (fun ω _ => hq ω.1 ω.2) L.event (k, l) ()

theorem law_total : ∑ k, ∑ l, L.law k l = 1 := by
  have h := columnPair_total (fun _ : Unit => fun ω : Fin D.M × Fin D.M => q ω.1 ω.2) L.event
    (by have h := L.mass_lower; simp only [Fintype.sum_unique]; linarith)
  simpa only [law, Fintype.sum_unique, Fintype.sum_prod_type] using h

theorem law_le (hq : ∀ k l, 0 ≤ q k l) (k l : Fin D.M) : L.law k l ≤ 4 * q k l := by
  exact columnPair_le_four (fun _ : Unit => fun ω : Fin D.M × Fin D.M => q ω.1 ω.2)
    (fun _ ω => hq ω.1 ω.2) L.event (by simpa only [Fintype.sum_unique] using L.mass_lower) () (k, l)

theorem law_support (hq : ∀ k l, 0 ≤ q k l) {k l : Fin D.M} (h : 0 < L.law k l) :
    (k, l) ∈ L.event ∧ 0 < q k l := by
  exact parentPair_support (fun (ω : Fin D.M × Fin D.M) (_ : Unit) => q ω.1 ω.2)
    (fun ω _ => hq ω.1 ω.2) L.event (k, l) () h

noncomputable def rawU (k l : Fin D.M) : ℝ := frameX L.vertical (D.g l - D.g k) (D.e l - D.e k)
noncomputable def rawV (k l : Fin D.M) : ℝ := frameY L.vertical (D.g l - D.g k) (D.e l - D.e k)
noncomputable def slope (k l : Fin D.M) : ℝ := if (k, l) ∈ L.event then L.rawV k l / L.rawU k l else 0

theorem slope_bound (hsep : 0 < sep) (k l : Fin D.M) : |L.slope k l| ≤ 1 := by
  unfold slope
  split_ifs with hkl
  · have h := L.separated (k, l) hkl
    simp only [abs_div, rawV, rawU]
    exact (div_le_one (hsep.trans_le h.1)).mpr h.2
  · norm_num

theorem code_in_frame (b : ℕ) (k l : Fin D.M) :
    ProjectiveDirection.dyadicCode b (directionInFrame L.vertical (L.rawU k l) (L.rawV k l)) =
      D.directionCode b k l := by
  cases hc : L.vertical <;> simp only [rawU, rawV, frameX, frameY, hc, directionInFrame,
    ite_true, Bool.false_eq_true, ite_false, GroupedBlockLaw.directionCode]

theorem row_event_code_count (hq : ∀ k l, 0 ≤ q k l) (hsep : 0 < sep) (b : ℕ)
    {R : ℝ} (hR : 0 ≤ R) (hRmesh : R ≤ 1 / (2 : ℝ) ^ b) (k : Fin D.M) (z : ℝ) :
    (((univ.filter (fun l => |L.slope k l - z| ≤ R ∧ 0 < L.law k l)).image
      (D.directionCode b k)).card : ℝ) ≤ 12 := by
  let S := univ.filter (fun l => |L.slope k l - z| ≤ R ∧ 0 < L.law k l)
  have h := frame_code_count_in_interval S L.vertical (L.rawU k) (L.rawV k) b hR
    (fun l hl => abs_pos.mp (hsep.trans_le
      (L.separated (k, l) (L.law_support hq (mem_filter.mp hl).2.2).1).1))
    (fun l hl => by
      have hkl := (L.law_support hq (mem_filter.mp hl).2.2).1
      simpa only [slope, ite_eq_left hkl] using (mem_filter.mp hl).2.1)
  simp_rw [L.code_in_frame] at h
  have hpow := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ b)).mp hRmesh
  exact h.trans (by nlinarith)

theorem row_slope_cap_at_depth (hq : ∀ k l, 0 ≤ q k l) (hsep : 0 < sep) (b : ℕ)
    {R C U : ℝ} (hR : 0 ≤ R) (hRmesh : R ≤ 1 / (2 : ℝ) ^ b)
    (hC : 0 ≤ C) (hU : 0 ≤ U) (hdom : ∀ k l, q k l ≤ C * D.parameterPair k l)
    (hcap : ∀ k l, 0 < q k l → D.directionMass b k l ≤ U * D.ν k) (k : Fin D.M) (z : ℝ) :
    ∑ l ∈ univ.filter (fun l => |L.slope k l - z| ≤ R), L.law k l ≤ 48 * C * U * D.ν k := by
  have h := event_mass_of_bin_cap (D.parameterPair k) (L.law k) (D.parameterPair_nonneg k)
    (L.law_nonneg hq k) (D.directionCode b k) (univ.filter (fun l => |L.slope k l - z| ≤ R))
    (show 0 ≤ 4 * C by positivity) (mul_nonneg hU (D.label_nonneg k))
    (fun l => (L.law_le hq k l).trans (by
      have h := mul_le_mul_of_nonneg_left (hdom k l) (by norm_num : (0 : ℝ) ≤ 4)
      simpa only [mul_assoc] using h))
    (fun l _ hl => hcap k l (L.law_support hq hl).2)
    (by simpa only [filter_filter, mem_univ, true_and] using L.row_event_code_count hq hsep b hR hRmesh k z)
  convert h using 1 <;> ring

end PairChart

end Submission.Obl.br3_affine_block_law_closure_rules
