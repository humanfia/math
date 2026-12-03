import Submission.Obl.br3_affine_block_law_closure_rules.StripGeometry
import Submission.Obl.br3_affine_block_law_closure_rules.MiddleEstimates

/-!
# The strip alternative of the test `z < 1 ⇒ q ≤ 2 - s`

Written by session x0840 for o211 (Mathlib and this tree's own code only), from
the supplied paper (Section 7, "Concentration in a strip", the last test).

Labels in a parameter strip of width `ρ` differ by multiples of its direction
`d₀ = (a₁, a₂)` up to `ρ`. Pin a label `k₀` of the strip and a finest `X` bin.
The point population `(B₀, Z₀)`, `B₀ = flip d₀ · U₀ = a₂ Y₀ + a₁ W₀`, has point
dimension `q - 1 + z` (a `B₀` strip is covered by `O(1/r)` middle squares), and
the free label `k` of the strip projects it along the slope `τ₀ - τ_k` onto
`Z_k` up to a translation and `O(ρ)`.
-/

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

namespace TiedBlockLaw

variable {x q z s σ ρ κ : ℝ} (D : TiedBlockLaw x q z s σ ρ κ)

/-- The projection of the strip coordinates onto the `Z` coordinate of a free label. -/
theorem stripC_shear {g₀ e₀ a₁ a₂ : ℝ} (ha : a₁ ^ 2 + a₂ ^ 2 = 1) (a : Fin D.N)
    (k₀ k : Fin D.M) :
    D.o a k₀ 3 - (stripPos g₀ e₀ a₁ a₂ (D.g k₀) (D.e k₀) -
        stripPos g₀ e₀ a₁ a₂ (D.g k) (D.e k)) * (a₂ * D.o a k₀ 1 + a₁ * D.o a k₀ 2) =
      D.o a k 3 - (stripNormal g₀ e₀ a₁ a₂ (D.g k) (D.e k) -
          stripNormal g₀ e₀ a₁ a₂ (D.g k₀) (D.e k₀)) * (a₁ * D.o a k₀ 1 - a₂ * D.o a k₀ 2) -
        (D.g k - D.g k₀) * (D.e k - D.e k₀) * D.o a k₀ 0 := by
  have hch := (D.change_label a k₀ k).2.2.2
  obtain ⟨h1, h2⟩ := stripPos_decomp (g₀ := g₀) (e₀ := e₀) (g := D.g k) (e := D.e k) ha
  obtain ⟨h3, h4⟩ := stripPos_decomp (g₀ := g₀) (e₀ := e₀) (g := D.g k₀) (e := D.e k₀) ha
  have hg : D.g k - D.g k₀ = a₁ * (stripPos g₀ e₀ a₁ a₂ (D.g k) (D.e k) -
      stripPos g₀ e₀ a₁ a₂ (D.g k₀) (D.e k₀)) - a₂ * (stripNormal g₀ e₀ a₁ a₂ (D.g k) (D.e k) -
      stripNormal g₀ e₀ a₁ a₂ (D.g k₀) (D.e k₀)) := by linarith
  have he : D.e k - D.e k₀ = a₂ * (stripPos g₀ e₀ a₁ a₂ (D.g k) (D.e k) -
      stripPos g₀ e₀ a₁ a₂ (D.g k₀) (D.e k₀)) + a₁ * (stripNormal g₀ e₀ a₁ a₂ (D.g k) (D.e k) -
      stripNormal g₀ e₀ a₁ a₂ (D.g k₀) (D.e k₀)) := by linarith
  rw [hch]
  have : (D.g k - D.g k₀) * D.o a k₀ 2 + (D.e k - D.e k₀) * D.o a k₀ 1 =
      (stripPos g₀ e₀ a₁ a₂ (D.g k) (D.e k) - stripPos g₀ e₀ a₁ a₂ (D.g k₀) (D.e k₀)) *
        (a₂ * D.o a k₀ 1 + a₁ * D.o a k₀ 2) +
      (stripNormal g₀ e₀ a₁ a₂ (D.g k) (D.e k) - stripNormal g₀ e₀ a₁ a₂ (D.g k₀) (D.e k₀)) *
        (a₁ * D.o a k₀ 1 - a₂ * D.o a k₀ 2) := by
    rw [hg, he]; ring
  linarith

/-- The window bound of the strip population `(B₀, Z₀)` inside one finest `X` bin. -/
theorem stripC_window (hρ : 0 < ρ) (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) {a₁ a₂ : ℝ} (ha : a₁ ^ 2 + a₂ ^ 2 = 1) (k₀ : Fin D.M) (hk₀ : 0 < D.ν k₀)
    (t : ℤ) (E : Finset (Fin D.N)) (hEt : ∀ a ∈ E, ⌊D.o a k₀ 0 / ρ⌋ = t)
    (z₀ z₁ r : ℝ) (hr : ρ ≤ r) (hr1 : r ≤ 1)
    (hEw : ∀ a ∈ E, |a₂ * D.o a k₀ 1 + a₁ * D.o a k₀ 2 - z₀| ≤ r ∧ |D.o a k₀ 3 - z₁| ≤ r) :
    ∑ a ∈ E, D.π a k₀ ≤
      360 * ρ ^ (-(3 * κ)) * (∑ a ∈ univ.filter (fun a => ⌊D.o a k₀ 0 / ρ⌋ = t), D.π a k₀) *
        r ^ (q - 1 + z) := by
  classical
  obtain ⟨ha1, ha2⟩ := abs_le_one_of_unit ha
  set p : Fin D.N → ℝ := fun a => D.π a k₀ with hp
  have hp0 : ∀ a, 0 ≤ p a := fun a => D.nonneg a k₀
  let T : Fin 3 → Finset (Fin 4 → ℤ) := fun i => E.image (fun a => D.groupBins k₀ a i)
  have hmain := mass_le_product p hp0 (D.groupBins k₀) (pow_nonneg (D.label_nonneg k₀) _)
    (D.groupBins_product k₀ hk₀ hρ) T E (fun a ha _ i => mem_image_of_mem _ ha)
  rw [Fin.prod_univ_three] at hmain
  simp only [sum_fiberIn_eq] at hmain
  have hr0 : 0 < r := hρ.trans_le hr
  -- the X factor: one finest bin
  have hX : ∑ a ∈ univ.filter (fun a => D.groupBins k₀ a 0 ∈ T 0), p a ≤
      ∑ a ∈ univ.filter (fun a => ⌊D.o a k₀ 0 / ρ⌋ = t), p a := by
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => hp0 a)
    intro a ha
    obtain ⟨b, hb, hab⟩ := mem_image.mp (mem_filter.mp ha).2
    have hbin := (D.groupBins_zero_eq_iff k₀ b a).mp hab
    exact mem_filter.mpr ⟨mem_univ a, by rw [← hbin]; exact hEt b hb⟩
  -- the middle factor: a strip of the middle plane
  have hU : ∑ a ∈ univ.filter (fun a => D.groupBins k₀ a 1 ∈ T 1), p a ≤
      (2 / (r + 2 * ρ) + 3) * (ρ ^ (-κ) * (2 * (r + 2 * ρ)) ^ q * D.ν k₀) := by
    refine le_trans ?_ (D.strip_mass_le hρ k₀ hk₀ (f₁ := a₂) (f₂ := a₁) (b := z₀)
      (R := r + 2 * ρ) (by linarith) (by linarith) (by linarith))
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => hp0 a)
    intro a ha
    obtain ⟨b, hb, hab⟩ := mem_image.mp (mem_filter.mp ha).2
    obtain ⟨hb1, hb2⟩ := (D.groupBins_one_eq_iff k₀ b a).mp hab
    have hc1 := abs_sub_lt_of_floor_eq hρ hb1
    have hc2 := abs_sub_lt_of_floor_eq hρ hb2
    refine mem_filter.mpr ⟨mem_univ a, ?_⟩
    have hw := (hEw b hb).1
    have e : a₂ * D.o a k₀ 1 + a₁ * D.o a k₀ 2 - z₀ =
        (a₂ * D.o b k₀ 1 + a₁ * D.o b k₀ 2 - z₀) - a₂ * (D.o b k₀ 1 - D.o a k₀ 1) -
          a₁ * (D.o b k₀ 2 - D.o a k₀ 2) := by ring
    rw [e]
    have t1 : |a₂ * (D.o b k₀ 1 - D.o a k₀ 1)| ≤ ρ := by
      rw [abs_mul]; nlinarith [abs_nonneg a₂, abs_nonneg (D.o b k₀ 1 - D.o a k₀ 1)]
    have t2 : |a₁ * (D.o b k₀ 2 - D.o a k₀ 2)| ≤ ρ := by
      rw [abs_mul]; nlinarith [abs_nonneg a₁, abs_nonneg (D.o b k₀ 2 - D.o a k₀ 2)]
    set A₀ := a₂ * D.o b k₀ 1 + a₁ * D.o b k₀ 2 - z₀
    set B₀ := a₂ * (D.o b k₀ 1 - D.o a k₀ 1)
    set C₀ := a₁ * (D.o b k₀ 2 - D.o a k₀ 2)
    have s1 := abs_sub (A₀ - B₀) C₀
    have s2 := abs_sub A₀ B₀
    linarith
  -- the Z factor
  have hZ : ∑ a ∈ univ.filter (fun a => D.groupBins k₀ a 2 ∈ T 2), p a ≤
      ρ ^ (-κ) * (r + ρ) ^ z * D.ν k₀ := by
    refine le_trans ?_ (D.z_cap k₀ hk₀ z₁ (r + ρ) (by linarith))
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => hp0 a)
    intro a ha
    obtain ⟨b, hb, hab⟩ := mem_image.mp (mem_filter.mp ha).2
    have hbin : ⌊D.o b k₀ 3 / ρ⌋ = ⌊D.o a k₀ 3 / ρ⌋ := by
      have := (D.groupBins_eq_iff k₀ b a 2).mp hab 3 rfl
      exact this
    have hc := abs_sub_lt_of_floor_eq hρ hbin
    refine mem_filter.mpr ⟨mem_univ a, ?_⟩
    have hw := (hEw b hb).2
    calc |D.o a k₀ 3 - z₁| = |(D.o b k₀ 3 - z₁) - (D.o b k₀ 3 - D.o a k₀ 3)| := by ring_nf
      _ ≤ |D.o b k₀ 3 - z₁| + |D.o b k₀ 3 - D.o a k₀ 3| := abs_sub _ _
      _ ≤ r + ρ := by linarith
  -- combine
  have hν := D.label_nonneg k₀
  have hK : 0 ≤ ρ ^ (-κ) := Real.rpow_nonneg hρ.le _
  have hXnn : 0 ≤ ∑ a ∈ univ.filter (fun a => D.groupBins k₀ a 0 ∈ T 0), p a :=
    sum_nonneg fun a _ => hp0 a
  have hUnn : 0 ≤ ∑ a ∈ univ.filter (fun a => D.groupBins k₀ a 1 ∈ T 1), p a :=
    sum_nonneg fun a _ => hp0 a
  have hWnn : 0 ≤ ∑ a ∈ univ.filter (fun a => ⌊D.o a k₀ 0 / ρ⌋ = t), p a :=
    sum_nonneg fun a _ => hp0 a
  -- simple bounds on the factors
  have hR : 2 / (r + 2 * ρ) + 3 ≤ 5 / r := by
    rw [div_add' _ _ _ (by positivity), div_le_div_iff₀ (by positivity) hr0]
    nlinarith
  have h2R : (2 * (r + 2 * ρ)) ^ q ≤ 36 * r ^ q := by
    calc (2 * (r + 2 * ρ)) ^ q ≤ (6 * r) ^ q := Real.rpow_le_rpow (by positivity)
          (by linarith) (by linarith)
      _ = 6 ^ q * r ^ q := Real.mul_rpow (by norm_num) hr0.le
      _ ≤ 6 ^ (2 : ℝ) * r ^ q := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr0.le _)
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hq2
      _ = 36 * r ^ q := by norm_num
  have hrz : (r + ρ) ^ z ≤ 2 * r ^ z := by
    calc (r + ρ) ^ z ≤ (2 * r) ^ z := Real.rpow_le_rpow (by positivity) (by linarith) hz0
      _ = 2 ^ z * r ^ z := Real.mul_rpow (by norm_num) hr0.le
      _ ≤ 2 * r ^ z := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr0.le _)
          calc (2 : ℝ) ^ z ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hz1
            _ = 2 := Real.rpow_one 2
  have hexp : r ^ q * r ^ z / r = r ^ (q - 1 + z) := by
    rw [← Real.rpow_add hr0, ← Real.rpow_sub_one hr0.ne']; ring_nf
  have hU' : ∑ a ∈ univ.filter (fun a => D.groupBins k₀ a 1 ∈ T 1), p a ≤
      5 / r * (ρ ^ (-κ) * (36 * r ^ q) * D.ν k₀) := by
    refine hU.trans ?_
    exact mul_le_mul hR (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2R hK) hν)
      (by positivity) (by positivity)
  have hZ' : ∑ a ∈ univ.filter (fun a => D.groupBins k₀ a 2 ∈ T 2), p a ≤
      ρ ^ (-κ) * (2 * r ^ z) * D.ν k₀ :=
    hZ.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrz hK) hν)
  have hstep : (∑ a ∈ E, p a) * D.ν k₀ ^ 2 ≤
      (360 * ρ ^ (-(3 * κ)) * (∑ a ∈ univ.filter (fun a => ⌊D.o a k₀ 0 / ρ⌋ = t), p a) *
        r ^ (q - 1 + z)) * D.ν k₀ ^ 2 := by
    have h3 : (∑ a ∈ E, p a) * D.ν k₀ ^ 2 ≤ ρ ^ (-κ) *
        ((∑ a ∈ univ.filter (fun a => ⌊D.o a k₀ 0 / ρ⌋ = t), p a) *
          (5 / r * (ρ ^ (-κ) * (36 * r ^ q) * D.ν k₀)) *
          (ρ ^ (-κ) * (2 * r ^ z) * D.ν k₀)) := by
      calc (∑ a ∈ E, p a) * D.ν k₀ ^ 2 = (∑ a ∈ E, p a) * D.ν k₀ ^ (3 - 1) := by norm_num
        _ ≤ _ := hmain
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hK
          refine mul_le_mul (mul_le_mul hX hU' hUnn hWnn) hZ'
            (sum_nonneg fun a _ => hp0 a) (by positivity)
    refine h3.trans (le_of_eq ?_)
    have e3 : ρ ^ (-(3 * κ)) = ρ ^ (-κ) * ρ ^ (-κ) * ρ ^ (-κ) := by
      rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]; ring_nf
    rw [e3, ← hexp]
    field_simp
    ring
  exact le_of_mul_le_mul_right hstep (pow_pos hk₀ 2)

end TiedBlockLaw

end Submission.Obl.br3_affine_block_law_closure_rules

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

namespace TiedBlockLaw

variable {x q z s σ ρ κ : ℝ} (D : TiedBlockLaw x q z s σ ρ κ)

/-- The labels of a parameter strip of width `ρ`. -/
def InStrip (g₀ e₀ a₁ a₂ : ℝ) (k : Fin D.M) : Prop :=
  |stripNormal g₀ e₀ a₁ a₂ (D.g k) (D.e k)| ≤ ρ

noncomputable scoped instance stripCInStripDecidable (g₀ e₀ a₁ a₂ : ℝ) (k : Fin D.M) :
    Decidable (D.InStrip g₀ e₀ a₁ a₂ k) := by
  unfold InStrip
  infer_instance

open scoped TiedBlockLaw

/-- The mass of the incidences whose label is in a set equals the label mass. -/
theorem class_mass_of_labels (S : Fin D.M → Prop) [DecidablePred S] :
    ∑ p ∈ univ.filter (fun p : Fin D.N × Fin D.M => 0 < D.pm p ∧ S p.2), D.pm p =
      ∑ k ∈ univ.filter S, D.ν k := by
  classical
  rw [sum_filter, Fintype.sum_prod_type_right, sum_filter]
  refine sum_congr rfl fun k _ => ?_
  rw [D.marginal k]
  split_ifs with hk
  · refine sum_congr rfl fun a _ => ?_
    simp only [pm, hk, and_true]
    split_ifs with h
    · rfl
    · exact (le_antisymm (not_lt.mp h) (D.nonneg a k)).symm
  · simp [hk]

/-- Positions along a parameter strip inherit the time cap. -/
theorem strip_pos_cap (hρ : 0 < ρ) {g₀ e₀ a₁ a₂ : ℝ} (ha : a₁ ^ 2 + a₂ ^ 2 = 1)
    (T r : ℝ) (hr : ρ ≤ r) :
    ∑ k ∈ univ.filter (fun k => |stripPos g₀ e₀ a₁ a₂ (D.g k) (D.e k) - T| ≤ r ∧
      D.InStrip g₀ e₀ a₁ a₂ k), D.ν k ≤ ρ ^ (-κ) * (2 * r) ^ s := by
  obtain ⟨ha1, ha2⟩ := abs_le_one_of_unit ha
  refine le_trans ?_ (D.parameter_caps (g₀ + a₁ * T) (2 * r) (by linarith)).1
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => D.label_nonneg k)
  intro k hk
  obtain ⟨h1, h2⟩ := (mem_filter.mp hk).2
  refine mem_filter.mpr ⟨mem_univ k, ?_⟩
  obtain ⟨hdec, -⟩ := stripPos_decomp (g₀ := g₀) (e₀ := e₀) (g := D.g k) (e := D.e k) ha
  have e : D.g k - (g₀ + a₁ * T) = a₁ * (stripPos g₀ e₀ a₁ a₂ (D.g k) (D.e k) - T) -
      a₂ * stripNormal g₀ e₀ a₁ a₂ (D.g k) (D.e k) := by linarith
  rw [e]
  have t1 : |a₁ * (stripPos g₀ e₀ a₁ a₂ (D.g k) (D.e k) - T)| ≤ r := by
    rw [abs_mul]
    nlinarith [abs_nonneg a₁, abs_nonneg (stripPos g₀ e₀ a₁ a₂ (D.g k) (D.e k) - T)]
  have t2 : |a₂ * stripNormal g₀ e₀ a₁ a₂ (D.g k) (D.e k)| ≤ ρ := by
    rw [abs_mul]
    have : |stripNormal g₀ e₀ a₁ a₂ (D.g k) (D.e k)| ≤ ρ := h2
    nlinarith [abs_nonneg a₂, abs_nonneg (stripNormal g₀ e₀ a₁ a₂ (D.g k) (D.e k))]
  have := abs_sub (a₁ * (stripPos g₀ e₀ a₁ a₂ (D.g k) (D.e k) - T))
    (a₂ * stripNormal g₀ e₀ a₁ a₂ (D.g k) (D.e k))
  linarith

/-- The point law of a pin: the pinned column restricted to a set of points. -/
theorem pin_law (pts : Finset (Fin D.N)) (k₀ : Fin D.M) (hM : 0 < ∑ a ∈ pts, D.π a k₀) :
    let μ : Fin D.N → ℝ := fun a => if a ∈ pts then D.π a k₀ / ∑ b ∈ pts, D.π b k₀ else 0
    (∀ a, 0 ≤ μ a) ∧ ∑ a, μ a = 1 ∧ (∀ a, a ∉ pts → μ a = 0) ∧
      ∀ F : Fin D.N → Prop, ∀ _ : DecidablePred F,
        ∑ a ∈ univ.filter F, μ a = (∑ a ∈ pts.filter F, D.π a k₀) / ∑ b ∈ pts, D.π b k₀ := by
  intro μ
  refine ⟨fun a => ?_, ?_, fun a ha => ?_, fun F _ => ?_⟩
  · show 0 ≤ (if a ∈ pts then D.π a k₀ / ∑ b ∈ pts, D.π b k₀ else 0)
    split_ifs
    · exact div_nonneg (D.nonneg a k₀) hM.le
    · exact le_rfl
  · show ∑ a, (if a ∈ pts then D.π a k₀ / ∑ b ∈ pts, D.π b k₀ else 0) = 1
    rw [← sum_filter]
    have : univ.filter (fun a => a ∈ pts) = pts := by ext a; simp
    rw [this, ← sum_div, div_self hM.ne']
  · show (if a ∈ pts then D.π a k₀ / ∑ b ∈ pts, D.π b k₀ else 0) = 0
    rw [if_neg ha]
  · show ∑ a ∈ univ.filter F, (if a ∈ pts then D.π a k₀ / ∑ b ∈ pts, D.π b k₀ else 0) = _
    rw [sum_div, ← sum_filter]
    congr 1
    ext a
    simp only [mem_filter, mem_univ, true_and]
    tauto

end TiedBlockLaw

end Submission.Obl.br3_affine_block_law_closure_rules

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

namespace TiedBlockLaw

variable {x q z s σ ρ κ : ℝ} (D : TiedBlockLaw x q z s σ ρ κ)

/-- The covering of the strip projections by few intervals. -/
theorem stripC_cover (hρ : 0 < ρ) (hρ1 : ρ < 1) {g₀ e₀ a₁ a₂ : ℝ}
    (ha : a₁ ^ 2 + a₂ ^ 2 = 1) (k₀ k : Fin D.M) (hk₀ : D.InStrip g₀ e₀ a₁ a₂ k₀)
    (hk : D.InStrip g₀ e₀ a₁ a₂ k) (hνk : 0 < D.ν k) (t : ℤ) (pts : Finset (Fin D.N))
    (hpts : ∀ a ∈ pts, ⌊D.o a k₀ 0 / ρ⌋ = t) :
    ∃ S : Finset ℝ, S.card ≤ 10 * ⌊ρ ^ (-κ) * ρ ^ (-z)⌋₊ ∧
      ∀ a, a ∈ pts → 0 < D.π a k → ∃ c ∈ S,
        |D.o a k₀ 3 - (stripPos g₀ e₀ a₁ a₂ (D.g k₀) (D.e k₀) -
          stripPos g₀ e₀ a₁ a₂ (D.g k) (D.e k)) * (a₂ * D.o a k₀ 1 + a₁ * D.o a k₀ 2) - c| ≤ ρ := by
  classical
  obtain ⟨ha1, ha2⟩ := abs_le_one_of_unit ha
  set Ks := (univ.filter (fun a => 0 < D.π a k)).image (fun a => ⌊D.o a k 3 / ρ⌋) with hKs
  have hKcard : (Ks.card : ℝ) ≤ ρ ^ (-κ) * ρ ^ (-z) :=
    D.z_support k hνk ρ le_rfl hρ1.le
  set T := (D.g k - D.g k₀) * (D.e k - D.e k₀) * ((t : ℝ) * ρ) with hT
  set A : Set ℝ := {v | ∃ a ∈ pts, 0 < D.π a k ∧ v = D.o a k₀ 3 -
      (stripPos g₀ e₀ a₁ a₂ (D.g k₀) (D.e k₀) - stripPos g₀ e₀ a₁ a₂ (D.g k) (D.e k)) *
        (a₂ * D.o a k₀ 1 + a₁ * D.o a k₀ 2)} with hA
  have hAcov : ∀ v ∈ A, ∃ m ∈ Ks, |v - (m * ρ - T)| ≤ ((4 : ℕ) : ℝ) * ρ := by
    rintro v ⟨a, ha_pts, hpos, rfl⟩
    refine ⟨⌊D.o a k 3 / ρ⌋, mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ a, hpos⟩), ?_⟩
    rw [D.stripC_shear ha a k₀ k]
    -- the three errors
    have hZ1 := Int.floor_le (D.o a k 3 / ρ)
    have hZ2 := Int.lt_floor_add_one (D.o a k 3 / ρ)
    have hZ : |D.o a k 3 - ⌊D.o a k 3 / ρ⌋ * ρ| ≤ ρ := by
      have e1 : D.o a k 3 = D.o a k 3 / ρ * ρ := by field_simp
      rw [abs_le]; constructor <;> nlinarith
    have hX := hpts a ha_pts
    have hX1 : (t : ℝ) ≤ D.o a k₀ 0 / ρ := by rw [← hX]; exact Int.floor_le _
    have hX2 : D.o a k₀ 0 / ρ < (t : ℝ) + 1 := by rw [← hX]; exact Int.lt_floor_add_one _
    have hXt : |D.o a k₀ 0 - t * ρ| ≤ ρ := by
      have e1 : D.o a k₀ 0 = D.o a k₀ 0 / ρ * ρ := by field_simp
      rw [abs_le]; constructor <;> nlinarith
    have hgk := D.parameter_bound k
    have hgk₀ := D.parameter_bound k₀
    have hdg : |D.g k - D.g k₀| ≤ 1 / 2 := by
      have := abs_sub (D.g k) (D.g k₀); linarith [hgk.1, hgk₀.1]
    have hde : |D.e k - D.e k₀| ≤ 1 / 2 := by
      have := abs_sub (D.e k) (D.e k₀); linarith [hgk.2, hgk₀.2]
    have hprod : |(D.g k - D.g k₀) * (D.e k - D.e k₀) * (D.o a k₀ 0 - t * ρ)| ≤ ρ / 4 := by
      rw [abs_mul, abs_mul]
      have h0 : |D.g k - D.g k₀| * |D.e k - D.e k₀| ≤ 1 / 4 := by
        nlinarith [abs_nonneg (D.g k - D.g k₀), abs_nonneg (D.e k - D.e k₀)]
      nlinarith [abs_nonneg (D.g k - D.g k₀), abs_nonneg (D.e k - D.e k₀),
        abs_nonneg (D.o a k₀ 0 - t * ρ), mul_nonneg (abs_nonneg (D.g k - D.g k₀))
          (abs_nonneg (D.e k - D.e k₀))]
    have hξ : |stripNormal g₀ e₀ a₁ a₂ (D.g k) (D.e k) -
        stripNormal g₀ e₀ a₁ a₂ (D.g k₀) (D.e k₀)| ≤ 2 * ρ := by
      have h1 : |stripNormal g₀ e₀ a₁ a₂ (D.g k) (D.e k)| ≤ ρ := hk
      have h2 : |stripNormal g₀ e₀ a₁ a₂ (D.g k₀) (D.e k₀)| ≤ ρ := hk₀
      have := abs_sub (stripNormal g₀ e₀ a₁ a₂ (D.g k) (D.e k))
        (stripNormal g₀ e₀ a₁ a₂ (D.g k₀) (D.e k₀))
      linarith
    have hBp : |a₁ * D.o a k₀ 1 - a₂ * D.o a k₀ 2| ≤ 1 := by
      have h1 := D.abs_o_le_half a k₀ 1
      have h2 := D.abs_o_le_half a k₀ 2
      have t1 : |a₁ * D.o a k₀ 1| ≤ 1 / 2 := by
        rw [abs_mul]; nlinarith [abs_nonneg a₁, abs_nonneg (D.o a k₀ 1)]
      have t2 : |a₂ * D.o a k₀ 2| ≤ 1 / 2 := by
        rw [abs_mul]; nlinarith [abs_nonneg a₂, abs_nonneg (D.o a k₀ 2)]
      have := abs_sub (a₁ * D.o a k₀ 1) (a₂ * D.o a k₀ 2)
      linarith
    have hξB : |(stripNormal g₀ e₀ a₁ a₂ (D.g k) (D.e k) -
        stripNormal g₀ e₀ a₁ a₂ (D.g k₀) (D.e k₀)) * (a₁ * D.o a k₀ 1 - a₂ * D.o a k₀ 2)| ≤
          2 * ρ := by
      rw [abs_mul]
      nlinarith [abs_nonneg (stripNormal g₀ e₀ a₁ a₂ (D.g k) (D.e k) -
        stripNormal g₀ e₀ a₁ a₂ (D.g k₀) (D.e k₀)), abs_nonneg (a₁ * D.o a k₀ 1 - a₂ * D.o a k₀ 2)]
    set P1 := D.o a k 3 - ⌊D.o a k 3 / ρ⌋ * ρ
    set P2 := (stripNormal g₀ e₀ a₁ a₂ (D.g k) (D.e k) -
        stripNormal g₀ e₀ a₁ a₂ (D.g k₀) (D.e k₀)) * (a₁ * D.o a k₀ 1 - a₂ * D.o a k₀ 2)
    set P3 := (D.g k - D.g k₀) * (D.e k - D.e k₀) * (D.o a k₀ 0 - t * ρ)
    have e : D.o a k 3 - P2 - (D.g k - D.g k₀) * (D.e k - D.e k₀) * D.o a k₀ 0 -
        (⌊D.o a k 3 / ρ⌋ * ρ - T) = P1 - P2 - P3 := by
      simp only [P1, P2, P3, hT]; ring
    rw [e]
    have s1 := abs_sub (P1 - P2) P3
    have s2 := abs_sub P1 P2
    push_cast
    linarith
  obtain ⟨S, hScard, hS⟩ := cover_of_bins hρ 4 Ks T A hAcov
  refine ⟨S, ?_, fun a ha_pts hpos => hS _ ⟨a, ha_pts, hpos, rfl⟩⟩
  refine hScard.trans ?_
  have : Ks.card ≤ ⌊ρ ^ (-κ) * ρ ^ (-z)⌋₊ := Nat.le_floor hKcard
  omega

end TiedBlockLaw

end Submission.Obl.br3_affine_block_law_closure_rules

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

namespace TiedBlockLaw

variable {x q z s σ ρ κ : ℝ} (D : TiedBlockLaw x q z s σ ρ κ)

set_option maxHeartbeats 800000 in
/-- **The strip test for `q ≤ 2 - s`.** A tied block law with a heavy parameter
strip of width `ρ` gives a finite projection test of point dimension `q-1+z`
and projected exponent `z`. -/
theorem stripC_test (hρ : 0 < ρ) (hρ1 : ρ < 1) (hκ : 0 ≤ κ) (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {g₀ e₀ a₁ a₂ c η : ℝ} (ha : a₁ ^ 2 + a₂ ^ 2 = 1)
    (hheavy : ρ ^ c ≤ ∑ k ∈ univ.filter (D.InStrip g₀ e₀ a₁ a₂), D.ν k)
    (hη1 : 720 * ρ ^ (-(3 * κ + c)) ≤ ρ ^ (-η))
    (hη2 : 2 * ρ ^ (-(κ + c)) ≤ ρ ^ (-η))
    (hη3 : ρ ^ η ≤ ρ ^ (κ + c) / 2)
    (hη4 : 10 * ρ ^ (-κ) ≤ ρ ^ (-η)) :
    FiniteTest ρ η (q - 1 + z) s z := by
  classical
  obtain ⟨ha1, ha2⟩ := abs_le_one_of_unit ha
  obtain ⟨νS, hνS⟩ : ∃ νS, νS = ∑ k ∈ univ.filter (D.InStrip g₀ e₀ a₁ a₂), D.ν k := ⟨_, rfl⟩
  rw [← hνS] at hheavy
  have hc0 : 0 < ρ ^ c := Real.rpow_pos_of_pos hρ c
  have hνS0 : 0 < νS := hc0.trans_le hheavy
  have hνS1 : νS ≤ 1 := by
    rw [hνS, ← D.label_total]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k _ _ => D.label_nonneg k)
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : Finset (Fin D.N × Fin D.M),
      Ω = univ.filter (fun p => 0 < D.pm p ∧ D.InStrip g₀ e₀ a₁ a₂ p.2) := ⟨_, rfl⟩
  have hΩpos : ∀ p ∈ Ω, 0 < D.pm p := fun p hp => by rw [hΩ] at hp; exact (mem_filter.mp hp).2.1
  have hΩmass : ρ ^ c ≤ ∑ p ∈ Ω, D.pm p := by
    rw [hΩ, D.class_mass_of_labels, ← hνS]; exact hheavy
  obtain ⟨k₀, t, pts, hpts, hMpos, hMlow, hPstar⟩ :=
    D.exists_sliced_pin (fun k a => ⌊D.o a k 0 / ρ⌋) Ω hΩpos hc0 hΩmass
  have hptsΩ : ∀ a ∈ pts, 0 < D.π a k₀ ∧ D.InStrip g₀ e₀ a₁ a₂ k₀ := fun a ha => by
    have := (hpts a ha).1; rw [hΩ] at this; exact (mem_filter.mp this).2
  obtain ⟨a₀, ha₀⟩ : pts.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, sum_empty] at hMpos
    exact lt_irrefl _ hMpos
  have hk₀S : D.InStrip g₀ e₀ a₁ a₂ k₀ := (hptsΩ a₀ ha₀).2
  have hk₀ : 0 < D.ν k₀ := D.label_pos (hptsΩ a₀ ha₀).1
  obtain ⟨hμ0, hμ1, hμsupp, hμF⟩ := D.pin_law pts k₀ hMpos
  set Mp := ∑ a ∈ pts, D.π a k₀ with hMp
  let lam : Fin D.M → ℝ := fun k => if D.InStrip g₀ e₀ a₁ a₂ k then D.ν k / νS else 0
  have hlam0 : ∀ k, 0 ≤ lam k := fun k => by
    show 0 ≤ (if D.InStrip g₀ e₀ a₁ a₂ k then D.ν k / νS else 0)
    split_ifs
    · exact div_nonneg (D.label_nonneg k) hνS0.le
    · exact le_rfl
  have hlam1 : ∑ k, lam k = 1 := by
    show ∑ k, (if D.InStrip g₀ e₀ a₁ a₂ k then D.ν k / νS else 0) = 1
    rw [← sum_filter, ← sum_div, ← hνS, div_self hνS0.ne']
  let τ : Fin D.M → ℝ := fun k => stripPos g₀ e₀ a₁ a₂ (D.g k) (D.e k)
  refine ⟨Fin D.N, Fin D.M, inferInstance, inferInstance, _,
    fun a => a₂ * D.o a k₀ 1 + a₁ * D.o a k₀ 2, fun a => D.o a k₀ 3, lam,
    fun k => τ k₀ - τ k, fun a k => a ∈ pts ∧ D.InStrip g₀ e₀ a₁ a₂ k ∧ 0 < D.π a k,
    inferInstance, 10 * ⌊ρ ^ (-κ) * ρ ^ (-z)⌋₊, hμ0, hμ1, ?_, hlam0, hlam1, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · -- coordinates
    intro a
    have h1 := D.abs_o_le_half a k₀ 1
    have h2 := D.abs_o_le_half a k₀ 2
    have h3 := D.abs_o_le_half a k₀ 3
    refine ⟨?_, by linarith⟩
    have t1 : |a₂ * D.o a k₀ 1| ≤ 1 / 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg a₂, abs_nonneg (D.o a k₀ 1)]
    have t2 : |a₁ * D.o a k₀ 2| ≤ 1 / 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg a₁, abs_nonneg (D.o a k₀ 2)]
    linarith [abs_add_le (a₂ * D.o a k₀ 1) (a₁ * D.o a k₀ 2)]
  · -- slopes
    intro k
    have hk1 := D.parameter_bound k
    have hk2 := D.parameter_bound k₀
    show |stripPos g₀ e₀ a₁ a₂ (D.g k₀) (D.e k₀) - stripPos g₀ e₀ a₁ a₂ (D.g k) (D.e k)| ≤ 1
    unfold stripPos
    have e : a₁ * (D.g k₀ - g₀) + a₂ * (D.e k₀ - e₀) - (a₁ * (D.g k - g₀) + a₂ * (D.e k - e₀)) =
        a₁ * (D.g k₀ - D.g k) + a₂ * (D.e k₀ - D.e k) := by ring
    rw [e]
    have hdg : |D.g k₀ - D.g k| ≤ 1 / 2 := by
      have := abs_sub (D.g k₀) (D.g k); linarith [hk1.1, hk2.1]
    have hde : |D.e k₀ - D.e k| ≤ 1 / 2 := by
      have := abs_sub (D.e k₀) (D.e k); linarith [hk1.2, hk2.2]
    have t1 : |a₁ * (D.g k₀ - D.g k)| ≤ 1 / 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg a₁, abs_nonneg (D.g k₀ - D.g k)]
    have t2 : |a₂ * (D.e k₀ - D.e k)| ≤ 1 / 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg a₂, abs_nonneg (D.e k₀ - D.e k)]
    linarith [abs_add_le (a₁ * (D.g k₀ - D.g k)) (a₂ * (D.e k₀ - D.e k))]
  · -- Frostman bound of the points
    intro z₀ z₁ r hr hr1
    rw [hμF]
    set E := pts.filter (fun a => |a₂ * D.o a k₀ 1 + a₁ * D.o a k₀ 2 - z₀| ≤ r ∧
      |D.o a k₀ 3 - z₁| ≤ r) with hE
    have hw := D.stripC_window hρ hq1 hq2 hz0 hz1 ha k₀ hk₀ t E
      (fun a ha => (hpts a (mem_filter.mp ha).1).2) z₀ z₁ r hr hr1
      (fun a ha => (mem_filter.mp ha).2)
    set W := ∑ a ∈ univ.filter (fun a => ⌊D.o a k₀ 0 / ρ⌋ = t), D.π a k₀ with hW
    have hWM : ρ ^ c * W ≤ 2 * Mp := by linarith
    have hr0 : 0 < r := hρ.trans_le hr
    have hrd : 0 ≤ r ^ (q - 1 + z) := Real.rpow_nonneg hr0.le _
    have hK3 : 0 ≤ ρ ^ (-(3 * κ)) := Real.rpow_nonneg hρ.le _
    have hsplit : ρ ^ (-(3 * κ + c)) * ρ ^ c = ρ ^ (-(3 * κ)) := by
      rw [← Real.rpow_add hρ]; ring_nf
    rw [div_le_iff₀ hMpos]
    calc ∑ a ∈ E, D.π a k₀ ≤ 360 * ρ ^ (-(3 * κ)) * W * r ^ (q - 1 + z) := hw
      _ = 360 * ρ ^ (-(3 * κ + c)) * (ρ ^ c * W) * r ^ (q - 1 + z) := by
          rw [← hsplit]; ring
      _ ≤ 360 * ρ ^ (-(3 * κ + c)) * (2 * Mp) * r ^ (q - 1 + z) := by
          gcongr
      _ = (720 * ρ ^ (-(3 * κ + c))) * r ^ (q - 1 + z) * Mp := by ring
      _ ≤ ρ ^ (-η) * r ^ (q - 1 + z) * Mp := by gcongr
  · -- Frostman bound of the slopes
    intro t' r hr hr1
    have hcap := D.strip_pos_cap hρ (g₀ := g₀) (e₀ := e₀) ha (τ k₀ - t') r hr
    have hr0 : 0 < r := hρ.trans_le hr
    have h2s : (2 * r) ^ s ≤ 2 * r ^ s := by
      calc (2 * r) ^ s = 2 ^ s * r ^ s := Real.mul_rpow (by norm_num) hr0.le
        _ ≤ 2 * r ^ s := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr0.le _)
            calc (2 : ℝ) ^ s ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
              _ = 2 := Real.rpow_one 2
    have hfilt : ∑ k ∈ univ.filter (fun k => |τ k₀ - τ k - t'| ≤ r), lam k =
        (∑ k ∈ univ.filter (fun k => |τ k - (τ k₀ - t')| ≤ r ∧ D.InStrip g₀ e₀ a₁ a₂ k),
          D.ν k) / νS := by
      show ∑ k ∈ univ.filter _, (if D.InStrip g₀ e₀ a₁ a₂ k then D.ν k / νS else 0) = _
      rw [sum_div, ← sum_filter, filter_filter]
      congr 1
      ext k
      simp only [mem_filter, mem_univ, true_and]
      rw [show τ k₀ - τ k - t' = -(τ k - (τ k₀ - t')) by ring, abs_neg]
    rw [hfilt, div_le_iff₀ hνS0]
    have hsplit : ρ ^ (-(κ + c)) * ρ ^ c = ρ ^ (-κ) := by
      rw [← Real.rpow_add hρ]; ring_nf
    calc ∑ k ∈ univ.filter (fun k => |τ k - (τ k₀ - t')| ≤ r ∧ D.InStrip g₀ e₀ a₁ a₂ k), D.ν k
        ≤ ρ ^ (-κ) * (2 * r) ^ s := hcap
      _ ≤ ρ ^ (-κ) * (2 * r ^ s) := mul_le_mul_of_nonneg_left h2s (Real.rpow_nonneg hρ.le _)
      _ = (2 * ρ ^ (-(κ + c))) * r ^ s * ρ ^ c := by rw [← hsplit]; ring
      _ ≤ ρ ^ (-η) * r ^ s * νS := by
          have hrs : 0 ≤ r ^ s := Real.rpow_nonneg hr0.le _
          exact mul_le_mul (mul_le_mul_of_nonneg_right hη2 hrs) hheavy hc0.le
            (mul_nonneg (Real.rpow_nonneg hρ.le _) hrs)
  · -- incidences
    have hinc := D.pts_incidence hρ Ω pts hc0.le
      (fun a ha => D.point_pos (hptsΩ a ha).1) hPstar _ hμ0 hμ1 hμsupp
    have heq : ∑ P, ∑ θ, (if P ∈ pts ∧ D.InStrip g₀ e₀ a₁ a₂ θ ∧ 0 < D.π P θ then
        (if P ∈ pts then D.π P k₀ / Mp else 0) *
          (if D.InStrip g₀ e₀ a₁ a₂ θ then D.ν θ / νS else 0) else 0) =
        (∑ a, ∑ k, (if a ∈ pts ∧ (a, k) ∈ Ω then
          (if a ∈ pts then D.π a k₀ / Mp else 0) * D.ν k else 0)) / νS := by
      rw [sum_div]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_div]
      refine sum_congr rfl fun k _ => ?_
      have hmem : (a, k) ∈ Ω ↔ 0 < D.π a k ∧ D.InStrip g₀ e₀ a₁ a₂ k := by
        rw [hΩ, mem_filter]
        simp only [mem_univ, true_and]
        exact Iff.rfl
      simp only [hmem]
      rcases em (a ∈ pts) with ha | ha <;> rcases em (D.InStrip g₀ e₀ a₁ a₂ k) with hk | hk <;>
        rcases em (0 < D.π a k) with hp | hp <;>
        simp only [ha, hk, hp, and_self, and_true, true_and, and_false, false_and,
          ite_true, ite_false, zero_div, mul_zero, zero_mul] <;> ring
    show ρ ^ η ≤ ∑ P, ∑ θ, (if P ∈ pts ∧ D.InStrip g₀ e₀ a₁ a₂ θ ∧ 0 < D.π P θ then
        (if P ∈ pts then D.π P k₀ / Mp else 0) *
          (if D.InStrip g₀ e₀ a₁ a₂ θ then D.ν θ / νS else 0) else 0)
    rw [heq, le_div_iff₀ hνS0]
    have hsplit : ρ ^ κ * ρ ^ c = ρ ^ (κ + c) := (Real.rpow_add hρ κ c).symm
    calc ρ ^ η * νS ≤ ρ ^ η * 1 := mul_le_mul_of_nonneg_left hνS1 (Real.rpow_nonneg hρ.le _)
      _ ≤ ρ ^ (κ + c) / 2 := by rw [mul_one]; exact hη3
      _ = ρ ^ κ * (ρ ^ c / 2) := by rw [← hsplit]; ring
      _ ≤ _ := hinc
  · -- covering
    intro k
    by_cases hk : D.InStrip g₀ e₀ a₁ a₂ k ∧ 0 < D.ν k
    · obtain ⟨S, hS, hcov⟩ := D.stripC_cover hρ hρ1 ha k₀ k hk₀S hk.1 hk.2 t pts
        (fun a ha => (hpts a ha).2) (κ := κ) (z := z)
      exact ⟨S, hS, fun a hG => hcov a hG.1 hG.2.2⟩
    · refine ⟨∅, Nat.zero_le _, fun a hG => ?_⟩
      exact absurd ⟨hG.2.1, D.label_pos hG.2.2⟩ hk
  · -- the count
    have hfl : ((10 * ⌊ρ ^ (-κ) * ρ ^ (-z)⌋₊ : ℕ) : ℝ) ≤ 10 * (ρ ^ (-κ) * ρ ^ (-z)) := by
      push_cast
      exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
    refine hfl.trans ?_
    have hsplit : ρ ^ (-(z + η)) = ρ ^ (-η) * ρ ^ (-z) := by
      rw [← Real.rpow_add hρ]; ring_nf
    rw [hsplit]
    calc 10 * (ρ ^ (-κ) * ρ ^ (-z)) = (10 * ρ ^ (-κ)) * ρ ^ (-z) := by ring
      _ ≤ ρ ^ (-η) * ρ ^ (-z) := mul_le_mul_of_nonneg_right hη4 (Real.rpow_nonneg hρ.le _)

end TiedBlockLaw

end Submission.Obl.br3_affine_block_law_closure_rules
