/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/Localized/BoundPop.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Mathlib
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized.CoarseGen
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized.RescaleShift

/-!
# The R bound in a sheared point cell, with a population cap

The version of `localized_bound` that the sharp two-ends lemma needs. The bins are the
cells of side `h` of the rescaled lines translated by `(a₀, b₀)`, i.e. a shifted bin grid.
The lower bound uses an explicit cap `Mc` on the lines of one pencil in one bin, so it
counts the actual bins of the pencils rather than the Frostman lower bound `1/h^s`.
-/

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_critical_endpoint.Boot (cell)

/-- The inverse of the sheared point map. -/
noncomputable def ptInvS (z : Plane) (w a b : ℝ) (p : Plane) : Plane :=
  ptInv z w (WithLp.toLp 2 ![p 0, p 1 + a * p 0 + b])

theorem ptInvS_ptMapS {z : Plane} {w : ℝ} (a b : ℝ) (hw : 0 < w) (x : Plane) :
    ptInvS z w a b (ptMapS z w a b x) = x := by
  have h : (WithLp.toLp 2 ![ptMapS z w a b x 0,
      ptMapS z w a b x 1 + a * ptMapS z w a b x 0 + b] : Plane) = ptMap z w x := by
    apply plane_ext
    · simp
    · simp only [ptMapS_zero, ptMapS_one]; simp; ring
  simp only [ptInvS, h, ptInv_ptMap hw]

/-- The translated centre: `lnMapS l` is near `c` iff `lnMap l` is near `c + (a, b)`. -/
noncomputable def shiftPt (a b : ℝ) (c : Plane) : Plane := WithLp.toLp 2 ![c 0 + a, c 1 + b]

theorem dist_lnMapS_eq (z : Plane) (w a b : ℝ) (l c : Plane) :
    dist (lnMapS z w a b l) c = dist (lnMap z w l) (shiftPt a b c) := by
  have e1 := Submission.Lib.BR3Incidence.plane_dist_sq (lnMapS z w a b l) c
  have e2 := Submission.Lib.BR3Incidence.plane_dist_sq (lnMap z w l) (shiftPt a b c)
  have s0 : shiftPt a b c 0 = c 0 + a := by simp [shiftPt]
  have s1 : shiftPt a b c 1 = c 1 + b := by simp [shiftPt]
  rw [s0, s1] at e2
  simp only [lnMapS_zero, lnMapS_one] at e1
  have e : dist (lnMapS z w a b l) c ^ 2 = dist (lnMap z w l) (shiftPt a b c) ^ 2 := by
    rw [e1, e2]; ring
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp e

set_option maxHeartbeats 1600000 in
/-- The `R` bound in a sheared, rescaled point cell, with a cap on bin populations. -/
theorem localized_bound_pop {s d b α ηa ρa ca : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hd : 0 ≤ d)
    (hd2 : d ≤ 2)
    (hB : ∀ ρ : ℝ, 0 < ρ → ρ < ρa → ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      LCfg ρ ηa s d P m T → ca * ρ ^ (-b + α) * m ≤ ((P.biUnion T).card : ℝ))
    (hca : 0 ≤ ca)
    {ρ η w h A lam μ m Mc a₀ b₀ : ℝ} {J : ℕ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hρw : ρ ≤ w / 2) (hw4 : w ≤ 1 / 4)
    (hδh : ρ / (2 * w) ≤ h) (h3 : 3 * h < ρa)
    (hJ : 1 ≤ J) (hloss : 128 * ((J : ℝ) * J) * A ≤ (3 * h) ^ (-ηa))
    (hlam : 0 < lam) (hμ : 0 < μ) (hMc : 0 < Mc)
    (hAP : 144 * ρ ^ (-η) / lam ≤ A) (hAL : 13 * ρ ^ (-η) * m / μ ≤ A) (hA9 : 9 ≤ A)
    (ha₀ : |a₀| ≤ 1 / 4) (hb₀ : |b₀| ≤ 1 / 4)
    (z : Plane) (hz : |z 0| ≤ 2)
    (P : Finset Plane)
    (hPfrost : ∀ (c : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      ((P.filter (fun x => dist x c ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ d * P.card)
    (S : Finset Plane) (hSP : S ⊆ P) (hSne : S.Nonempty)
    (hScell : ∀ x ∈ S, |x 0 - z 0| ≤ w / 2 ∧ |x 1 - z 1| ≤ w / 2)
    (hSmass : lam * w ^ d * P.card ≤ S.card)
    (hScard : S.card < 2 ^ J)
    (L : Plane → Finset Plane)
    (hL : ∀ x ∈ S, (L x).card < 2 ^ J ∧ μ ≤ (L x).card ∧ ((L x).card : ℝ) ≤ m ∧
      (∀ l ∈ L x, |l 0| ≤ 1) ∧
      (∀ (c : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
        (((L x).filter (fun l => dist l c ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ s * m) ∧
      (∀ l ∈ L x, |x 1 - l 0 * x 0 - l 1| ≤ ρ))
    (hcap : ∀ x ∈ S, ∀ c : ℤ × ℤ,
      (((L x).filter (fun l => cell h (lnMapS z w a₀ b₀ l) = c)).card : ℝ) ≤ Mc) :
    ca * (3 * h) ^ (-b + α) * μ / (64 * J * Mc) ≤
      ((((S.biUnion L).image (lnMapS z w a₀ b₀)).image (cell h)).card : ℝ) := by
  classical
  have hw : 0 < w := by linarith
  have hw2 : 0 < 2 * w := by positivity
  have hδ : 0 < ρ / (2 * w) := by positivity
  have hρη : 1 ≤ ρ ^ (-η) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by linarith)
  have ha1 : |a₀| ≤ 1 := by linarith
  let P' := S.image (ptMapS z w a₀ b₀)
  let L' : Plane → Finset Plane := fun p => (L (ptInvS z w a₀ b₀ p)).image (lnMapS z w a₀ b₀)
  let V := (S.biUnion L).image (lnMapS z w a₀ b₀)
  have hL'x : ∀ x ∈ S, L' (ptMapS z w a₀ b₀ x) = (L x).image (lnMapS z w a₀ b₀) := by
    intro x _
    simp only [L', ptInvS_ptMapS a₀ b₀ hw]
  have hP'card : P'.card = S.card :=
    Finset.card_image_of_injective _ (ptMapS_injective a₀ b₀ hw)
  -- point counts
  have hP'frost : ∀ (c : Plane) (r : ℝ), ρ / (2 * w) ≤ r →
      ((P'.filter (fun p => dist p c ≤ r)).card : ℝ) ≤ A * r ^ d * P'.card := by
    intro c r hr
    have hr0 : 0 < r := hδ.trans_le hr
    rw [hP'card]
    by_cases hne : (S.filter (fun x => dist (ptMapS z w a₀ b₀ x) c ≤ r)).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hx₀c := (Finset.mem_filter.mp hx₀).2
      have hcount : ((P'.filter (fun p => dist p c ≤ r)).card : ℝ) ≤
          ((P.filter (fun x => dist x x₀ ≤ 12 * w * r)).card : ℝ) := by
        have hsub : P'.filter (fun p => dist p c ≤ r) ⊆
            (P.filter (fun x => dist x x₀ ≤ 12 * w * r)).image (ptMapS z w a₀ b₀) := by
          intro p hp
          obtain ⟨hpP', hpc⟩ := Finset.mem_filter.mp hp
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hpP'
          apply Finset.mem_image_of_mem
          refine Finset.mem_filter.mpr ⟨hSP hx, ?_⟩
          have h1 : dist (ptMapS z w a₀ b₀ x) (ptMapS z w a₀ b₀ x₀) ≤ 2 * r := by
            calc dist (ptMapS z w a₀ b₀ x) (ptMapS z w a₀ b₀ x₀) ≤
                dist (ptMapS z w a₀ b₀ x) c + dist c (ptMapS z w a₀ b₀ x₀) := dist_triangle _ _ _
              _ ≤ r + r := by rw [dist_comm c]; exact add_le_add hpc hx₀c
              _ = 2 * r := by ring
          have h2 := dist_ptMapS_ge (z := z) (w := w) (b := b₀) ha1 x x₀
          have h3 := dist_le_of_ptMap (z := z) hw x x₀
          calc dist x x₀ ≤ 2 * w * dist (ptMap z w x) (ptMap z w x₀) := h3
            _ ≤ 2 * w * (3 * dist (ptMapS z w a₀ b₀ x) (ptMapS z w a₀ b₀ x₀)) :=
                mul_le_mul_of_nonneg_left h2 hw2.le
            _ ≤ 2 * w * (3 * (2 * r)) := by
                apply mul_le_mul_of_nonneg_left _ hw2.le; linarith
            _ = 12 * w * r := by ring
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
      by_cases hbig : 12 * w * r ≤ 1
      · have hρr : ρ ≤ 12 * w * r := by
          rw [div_le_iff₀ hw2] at hr
          nlinarith
        have hPf := hPfrost x₀ (12 * w * r) hρr hbig
        have h12d : (12 * w * r) ^ d ≤ 144 * (w ^ d * r ^ d) := by
          rw [Real.mul_rpow (by positivity) hr0.le, Real.mul_rpow (by norm_num) hw.le]
          have h12 : (12 : ℝ) ^ d ≤ 144 := by
            calc (12 : ℝ) ^ d ≤ (12 : ℝ) ^ (2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) hd2
              _ = 144 := by norm_num
          have hwd : 0 ≤ w ^ d := Real.rpow_nonneg hw.le _
          have hrd : 0 ≤ r ^ d := Real.rpow_nonneg hr0.le _
          nlinarith [mul_nonneg hwd hrd]
        have hPcard : (P.card : ℝ) ≤ S.card / (lam * w ^ d) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        have hwd : 0 < w ^ d := Real.rpow_pos_of_pos hw _
        calc ((P'.filter (fun p => dist p c ≤ r)).card : ℝ) ≤
            ρ ^ (-η) * (12 * w * r) ^ d * P.card := hcount.trans hPf
          _ ≤ ρ ^ (-η) * (144 * (w ^ d * r ^ d)) * (S.card / (lam * w ^ d)) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left h12d (by positivity)) hPcard
              (Nat.cast_nonneg _) (by positivity)
          _ = (144 * ρ ^ (-η) / lam) * r ^ d * S.card := by field_simp
          _ ≤ A * r ^ d * S.card := by
            apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_right hAP (Real.rpow_nonneg hr0.le _)
      · push Not at hbig
        have hr13 : (1 / 3 : ℝ) ≤ r := by
          have : 1 < 12 * w * r := hbig
          nlinarith
        have hrd : (1 / 9 : ℝ) ≤ r ^ d := by
          by_cases hr1 : 1 ≤ r
          · have := Real.one_le_rpow hr1 hd; linarith
          · push Not at hr1
            calc (1 / 9 : ℝ) = (1 / 3 : ℝ) ^ (2 : ℝ) := by norm_num
              _ ≤ (1 / 3 : ℝ) ^ d := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hd2
              _ ≤ r ^ d := Real.rpow_le_rpow (by norm_num) hr13 hd
        calc ((P'.filter (fun p => dist p c ≤ r)).card : ℝ) ≤ (P'.card : ℝ) := by
              exact_mod_cast Finset.card_filter_le _ _
          _ = S.card := by rw [hP'card]
          _ ≤ A * r ^ d * S.card := by
            have : (1 : ℝ) ≤ A * r ^ d := by nlinarith
            nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : P'.filter (fun p => dist p c ≤ r) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp hpc
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
        have : x ∈ S.filter (fun x => dist (ptMapS z w a₀ b₀ x) c ≤ r) :=
          Finset.mem_filter.mpr ⟨hx, hpc⟩
        rw [hne] at this
        exact absurd this (Finset.notMem_empty _)
      rw [this, Finset.card_empty, Nat.cast_zero]
      have : 0 ≤ r ^ d := Real.rpow_nonneg hr0.le _
      positivity
  -- line counts
  have hL'frost : ∀ x ∈ S, ∀ (c : Plane) (r : ℝ), ρ / (2 * w) ≤ r →
      ((((L x).image (lnMapS z w a₀ b₀)).filter (fun l => dist l c ≤ r)).card : ℝ) ≤
        A * r ^ s * μ := by
    intro x hx c r hr
    obtain ⟨-, hμL, hLm, hLbox, hLfrost, hLinc⟩ := hL x hx
    have hr0 : 0 < r := hδ.trans_le hr
    have hcount : ((((L x).image (lnMapS z w a₀ b₀)).filter (fun l => dist l c ≤ r)).card : ℝ) =
        (((L x).filter (fun l => dist (lnMap z w l) (shiftPt a₀ b₀ c) ≤ r)).card : ℝ) := by
      have hfil : ((L x).image (lnMapS z w a₀ b₀)).filter (fun l => dist l c ≤ r) =
          ((L x).filter (fun l => dist (lnMap z w l) (shiftPt a₀ b₀ c) ≤ r)).image
            (lnMapS z w a₀ b₀) := by
        rw [Finset.filter_image]
        congr 1
        apply Finset.filter_congr
        intro l _
        rw [dist_lnMapS_eq]
      rw [hfil, Finset.card_image_of_injective _ (lnMapS_injective (z := z) a₀ b₀ hw)]
    rw [hcount]
    by_cases hne : ((L x).filter (fun l => dist (lnMap z w l) (shiftPt a₀ b₀ c) ≤ r)).Nonempty
    · obtain ⟨l₀, hl₀⟩ := hne
      have hl₀c := (Finset.mem_filter.mp hl₀).2
      have hsub : (L x).filter (fun l => dist (lnMap z w l) (shiftPt a₀ b₀ c) ≤ r) ⊆
          (L x).filter (fun l => dist l l₀ ≤ 13 * r) := by
        intro l hl
        obtain ⟨hlL, hlc⟩ := Finset.mem_filter.mp hl
        exact Finset.mem_filter.mpr ⟨hlL, dist_le_of_lnMap hw hw4 hz hlc hl₀c⟩
      have hsubc := Finset.card_le_card hsub
      have hm0 : 0 ≤ m := (Nat.cast_nonneg _).trans hLm
      by_cases hsmall : 13 * r ≤ 1
      · have h13 : ρ ≤ 13 * r := by
          have : ρ / (2 * w) ≥ 2 * ρ := by
            rw [ge_iff_le, le_div_iff₀ hw2]; nlinarith
          linarith
        have hf := hLfrost l₀ (13 * r) h13 hsmall
        have h13s : (13 * r) ^ s ≤ 13 * r ^ s := by
          rw [Real.mul_rpow (by norm_num) hr0.le]
          have : (13 : ℝ) ^ s ≤ 13 := by
            calc (13 : ℝ) ^ s ≤ (13 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
              _ = 13 := by norm_num
          exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hr0.le _)
        calc (((L x).filter (fun l => dist (lnMap z w l) (shiftPt a₀ b₀ c) ≤ r)).card : ℝ) ≤
            (((L x).filter (fun l => dist l l₀ ≤ 13 * r)).card : ℝ) := by exact_mod_cast hsubc
          _ ≤ ρ ^ (-η) * (13 * r) ^ s * m := hf
          _ ≤ ρ ^ (-η) * (13 * r ^ s) * m := by
            apply mul_le_mul_of_nonneg_right _ hm0
            exact mul_le_mul_of_nonneg_left h13s (by positivity)
          _ = (13 * ρ ^ (-η) * m / μ) * r ^ s * μ := by field_simp
          _ ≤ A * r ^ s * μ := by
            apply mul_le_mul_of_nonneg_right _ hμ.le
            exact mul_le_mul_of_nonneg_right hAL (Real.rpow_nonneg hr0.le _)
      · push Not at hsmall
        have hrs : (1 / 13 : ℝ) ≤ r ^ s := by
          have h19 : (1 / 13 : ℝ) ≤ r := by linarith
          by_cases hr1 : 1 ≤ r
          · have := Real.one_le_rpow hr1 hs
            linarith
          · push Not at hr1
            calc (1 / 13 : ℝ) ≤ r := h19
              _ ≤ r ^ s := Real.self_le_rpow_of_le_one hr0.le hr1.le hs1
        calc (((L x).filter (fun l => dist (lnMap z w l) (shiftPt a₀ b₀ c) ≤ r)).card : ℝ) ≤
            ((L x).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
          _ ≤ m := hLm
          _ ≤ ρ ^ (-η) * m := by nlinarith
          _ = (13 * ρ ^ (-η) * m / μ) * (1 / 13) * μ := by field_simp
          _ ≤ A * r ^ s * μ := by
            apply mul_le_mul_of_nonneg_right _ hμ.le
            exact mul_le_mul hAL hrs (by norm_num) (by linarith)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty, Nat.cast_zero]
      have : 0 ≤ r ^ s := Real.rpow_nonneg hr0.le _
      positivity
  -- apply the coarse bound with a population cap
  have hmain := coarse_bound_pop (s := s) (d := d) (b := b) (α := α) hs1 hd2 hB hca
    (δ := ρ / (2 * w)) (h := h) (A := A) (μ := μ) (J := J) hδ hδh h3 (by linarith) hμ hJ hloss P'
    (hSne.image _)
    (by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      exact ptMapS_box hw ha₀ hb₀ (hScell x hx))
    (by rw [hP'card]; exact hScard)
    hP'frost L' V
    (by
      intro l hl
      obtain ⟨l₀, hl₀, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨x, hx, hl₀x⟩ := Finset.mem_biUnion.mp hl₀
      obtain ⟨-, -, -, hLbox, -, hLinc⟩ := hL x hx
      exact lnMapS_box hw hρw ha₀ hb₀ (hScell x hx) (hLbox l₀ hl₀x) (hLinc l₀ hl₀x))
    (by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hLJ, hμL, hLm, hLbox, hLfrost, hLinc⟩ := hL x hx
      rw [hL'x x hx]
      have hcardimg : ((L x).image (lnMapS z w a₀ b₀)).card = (L x).card :=
        Finset.card_image_of_injective _ (lnMapS_injective a₀ b₀ hw)
      refine ⟨?_, ?_, ?_, hL'frost x hx, ?_⟩
      · intro l hl
        obtain ⟨l₀, hl₀, rfl⟩ := Finset.mem_image.mp hl
        exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨x, hx, hl₀⟩)
      · rw [hcardimg]; exact hLJ
      · rw [hcardimg]; exact hμL
      · intro l hl
        obtain ⟨l₀, hl₀, rfl⟩ := Finset.mem_image.mp hl
        exact abs_residual_mapS a₀ b₀ hw (hLinc l₀ hl₀))
    hMc
    (by
      intro p hp c
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      rw [hL'x x hx, Finset.filter_image]
      calc ((((L x).filter (fun l => cell h (lnMapS z w a₀ b₀ l) = c)).image
            (lnMapS z w a₀ b₀)).card : ℝ) ≤
          (((L x).filter (fun l => cell h (lnMapS z w a₀ b₀ l) = c)).card : ℝ) := by
            exact_mod_cast Finset.card_image_le
        _ ≤ Mc := hcap x hx c)
  exact hmain

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized
