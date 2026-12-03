import Submission.Obl.br3_cartesian_projection_chart.Basic

/-!
# The closer-anchor Möbius chart and floor-bin stability

For anchors `b0 ≠ b1` and a slope `a` at least as close to `b0` as to `b1`,
`proj a = κ * (proj b0 + λ * proj b1)` with `κ = (b1 - a) / (b1 - b0) ≥ 1/2` and
`λ = lam b0 b1 a = (a - b0) / (b1 - a) ∈ [-1, 1]`.  Reflecting the second anchor bin by the
sign `ε` of `λ` turns a quarter of the slopes into a parameter set `C ⊆ [0,1]`
(`chart_select`).  The parameter map is expanding by `|b1 - b0|`, so the interval bound of
the slopes passes to `C`, and the projection bins of a graph in `chartMap` coordinates are
at most six times the original `proj a`-bins.
-/

namespace Submission.Obl.br3_cartesian_projection_chart

open Finset

/-- The Möbius parameter of the slope `a` in the chart anchored at `b0`, `b1`. -/
noncomputable def lam (b0 b1 a : ℝ) : ℝ := (a - b0) / (b1 - a)

/-- The two anchor bins, the second one reflected by the sign `ε`. -/
noncomputable def chartMap (δ b0 b1 ε : ℝ) (p : Plane) : ℝ × ℝ :=
  (bin δ b0 p, ε * bin δ b1 p)

theorem proj_eq_chart {b0 b1 a : ℝ} (h01 : b0 ≠ b1) (ha : a ≠ b1) (p : Plane) :
    proj a p = (b1 - a) / (b1 - b0) * (proj b0 p + lam b0 b1 a * proj b1 p) := by
  have h1 : b1 - b0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h01)
  have h2 : b1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  unfold proj lam
  field_simp
  ring

theorem lam_sub {b0 b1 a a' : ℝ} (ha : a ≠ b1) (ha' : a' ≠ b1) :
    lam b0 b1 a - lam b0 b1 a' = (a - a') * (b1 - b0) / ((b1 - a) * (b1 - a')) := by
  have h2 : b1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  have h3 : b1 - a' ≠ 0 := sub_ne_zero.mpr (Ne.symm ha')
  unfold lam
  field_simp
  ring

theorem ne_of_closer {b0 b1 a : ℝ} (h01 : b0 ≠ b1) (hcl : |a - b0| ≤ |a - b1|) : a ≠ b1 := by
  intro h
  rw [h, sub_self, abs_zero] at hcl
  exact h01 (sub_eq_zero.mp (abs_nonpos_iff.mp hcl)).symm

theorem abs_lam_le_one {b0 b1 a : ℝ} (h01 : b0 ≠ b1) (hcl : |a - b0| ≤ |a - b1|) :
    |lam b0 b1 a| ≤ 1 := by
  have ha := ne_of_closer h01 hcl
  have hpos : 0 < |b1 - a| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm ha))
  unfold lam
  rw [abs_div, div_le_one hpos, abs_sub_comm b1 a]
  exact hcl

theorem half_le_kappa {b0 b1 a : ℝ} (h01 : b0 ≠ b1) (hcl : |a - b0| ≤ |a - b1|) :
    1 / 2 ≤ (b1 - a) / (b1 - b0) := by
  have h1 : b1 - b0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h01)
  have hsq : (a - b0) ^ 2 ≤ (a - b1) ^ 2 := sq_le_sq.mpr hcl
  have key : (b1 - a) / (b1 - b0) - 1 / 2 =
      ((a - b1) ^ 2 - (a - b0) ^ 2) / (2 * (b1 - b0) ^ 2) := by
    field_simp
    ring
  have : 0 ≤ ((a - b1) ^ 2 - (a - b0) ^ 2) / (2 * (b1 - b0) ^ 2) := by
    apply div_nonneg
    · linarith
    · positivity
  linarith

theorem bin_le (δ a : ℝ) (hδ : 0 < δ) (p : Plane) : bin δ a p ≤ proj a p := by
  unfold bin
  have := Int.floor_le (proj a p / δ)
  calc δ * (⌊proj a p / δ⌋ : ℝ) ≤ δ * (proj a p / δ) := mul_le_mul_of_nonneg_left this hδ.le
    _ = proj a p := by field_simp

theorem lt_bin_add (δ a : ℝ) (hδ : 0 < δ) (p : Plane) : proj a p < bin δ a p + δ := by
  unfold bin
  have := Int.lt_floor_add_one (proj a p / δ)
  calc proj a p = δ * (proj a p / δ) := by field_simp
    _ < δ * ((⌊proj a p / δ⌋ : ℝ) + 1) := mul_lt_mul_of_pos_left this hδ
    _ = δ * (⌊proj a p / δ⌋ : ℝ) + δ := by ring

/-- Floor-bin stability for real numbers: rounding both anchor coordinates down moves the
chart value by less than `2δ`, and a `proj a`-bin divided by `κ ≥ 1/2` has length `≤ 2δ`. -/
theorem floor_window {δ κ l P0 P1 Pa u v : ℝ} (hδ : 0 < δ) (hκ : 1 / 2 ≤ κ) (hl : |l| ≤ 1)
    (hPa : Pa = κ * (P0 + l * P1)) (hu : u ≤ P0) (hu' : P0 < u + δ) (hv : v ≤ P1)
    (hv' : P1 < v + δ) :
    ⌊(u + l * v) / δ⌋ ∈ Icc (⌊(⌊Pa / δ⌋ : ℝ) / κ⌋ - 2) (⌊(⌊Pa / δ⌋ : ℝ) / κ⌋ + 3) := by
  have hκpos : 0 < κ := by linarith
  set m : ℤ := ⌊Pa / δ⌋ with hm
  set q : ℝ := (m : ℝ) / κ with hq
  have hma : (m : ℝ) * δ ≤ Pa := by
    have := Int.floor_le (Pa / δ)
    rw [← hm] at this
    calc (m : ℝ) * δ ≤ Pa / δ * δ := mul_le_mul_of_nonneg_right this hδ.le
      _ = Pa := by field_simp
  have hmb : Pa < ((m : ℝ) + 1) * δ := by
    have := Int.lt_floor_add_one (Pa / δ)
    rw [← hm] at this
    calc Pa = Pa / δ * δ := by field_simp
      _ < ((m : ℝ) + 1) * δ := mul_lt_mul_of_pos_right this hδ
  have hX : P0 + l * P1 = Pa / κ := by
    rw [hPa]
    field_simp
  have hXl : q * δ ≤ P0 + l * P1 := by
    rw [hX, hq, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hκpos]
    exact hma
  have hδκ : δ / κ ≤ 2 * δ := by
    rw [div_le_iff₀ hκpos]
    nlinarith
  have hXu : P0 + l * P1 < q * δ + 2 * δ := by
    rw [hX, hq]
    have h1 : Pa / κ < ((m : ℝ) + 1) * δ / κ := div_lt_div_of_pos_right hmb hκpos
    have h2 : ((m : ℝ) + 1) * δ / κ = (m : ℝ) / κ * δ + δ / κ := by
      field_simp
    linarith
  have hlv : |l * (v - P1)| < δ := by
    rw [abs_mul]
    have h1 : |v - P1| < δ := by
      rw [abs_lt]
      constructor <;> linarith
    calc |l| * |v - P1| ≤ 1 * |v - P1| := mul_le_mul_of_nonneg_right hl (abs_nonneg _)
      _ < δ := by linarith
  have hlv' := abs_lt.mp hlv
  have hsplit : u + l * v = (P0 + l * P1) + (u - P0) + l * (v - P1) := by ring
  set z := (u + l * v) / δ with hz
  have hzδ : z * δ = u + l * v := by
    rw [hz]
    field_simp
  have hzl : (q - 2) * δ < z * δ := by
    rw [hzδ, hsplit]
    nlinarith
  have hzu : z * δ < (q + 3) * δ := by
    rw [hzδ, hsplit]
    nlinarith
  have hzl' : q - 2 < z := lt_of_mul_lt_mul_right hzl hδ.le
  have hzu' : z < q + 3 := lt_of_mul_lt_mul_right hzu hδ.le
  rw [mem_Icc]
  constructor
  · rw [Int.le_floor]
    push_cast
    have := Int.floor_le q
    linarith
  · rw [Int.floor_le_iff]
    push_cast
    have := Int.lt_floor_add_one q
    linarith

theorem floor_chart_mem {δ b0 b1 a ε : ℝ} (hδ : 0 < δ) (h01 : b0 ≠ b1)
    (hcl : |a - b0| ≤ |a - b1|) (hε : ε = 1 ∨ ε = -1) (p : Plane) :
    ⌊((chartMap δ b0 b1 ε p).1 + ε * lam b0 b1 a * (chartMap δ b0 b1 ε p).2) / δ⌋ ∈
      Icc (⌊(⌊proj a p / δ⌋ : ℝ) / ((b1 - a) / (b1 - b0))⌋ - 2)
        (⌊(⌊proj a p / δ⌋ : ℝ) / ((b1 - a) / (b1 - b0))⌋ + 3) := by
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hval : (chartMap δ b0 b1 ε p).1 + ε * lam b0 b1 a * (chartMap δ b0 b1 ε p).2 =
      bin δ b0 p + lam b0 b1 a * bin δ b1 p := by
    simp only [chartMap]
    calc bin δ b0 p + ε * lam b0 b1 a * (ε * bin δ b1 p)
        = bin δ b0 p + (ε * ε) * lam b0 b1 a * bin δ b1 p := by ring
      _ = bin δ b0 p + lam b0 b1 a * bin δ b1 p := by rw [hεε, one_mul]
  rw [hval]
  exact floor_window hδ (half_le_kappa h01 hcl) (abs_lam_le_one h01 hcl)
    (proj_eq_chart h01 (ne_of_closer h01 hcl) p) (bin_le δ b0 hδ p) (lt_bin_add δ b0 hδ p)
    (bin_le δ b1 hδ p) (lt_bin_add δ b1 hδ p)

/-- Each original `proj a`-bin produces at most six bins of the chart projection. -/
theorem card_chart_bins_le {δ b0 b1 a ε : ℝ} (hδ : 0 < δ) (h01 : b0 ≠ b1)
    (hcl : |a - b0| ≤ |a - b1|) (hε : ε = 1 ∨ ε = -1) (F : Finset Plane) :
    (((F.image (chartMap δ b0 b1 ε)).image
        (fun z => ⌊(z.1 + ε * lam b0 b1 a * z.2) / δ⌋)).card : ℝ)
      ≤ 6 * (F.image (fun x => ⌊proj a x / δ⌋)).card := by
  classical
  set κ := (b1 - a) / (b1 - b0) with hκ
  have hsub : (F.image (chartMap δ b0 b1 ε)).image
        (fun z => ⌊(z.1 + ε * lam b0 b1 a * z.2) / δ⌋) ⊆
      (F.image (fun x => ⌊proj a x / δ⌋)).biUnion
        (fun m => Icc (⌊(m : ℝ) / κ⌋ - 2) (⌊(m : ℝ) / κ⌋ + 3)) := by
    intro w hw
    rw [image_image, mem_image] at hw
    obtain ⟨p, hp, rfl⟩ := hw
    rw [mem_biUnion]
    exact ⟨⌊proj a p / δ⌋, mem_image_of_mem _ hp, floor_chart_mem hδ h01 hcl hε p⟩
  have hcard := (card_le_card hsub).trans card_biUnion_le
  have h6 : ∀ m ∈ F.image (fun x => ⌊proj a x / δ⌋),
      (Icc (⌊(m : ℝ) / κ⌋ - 2) (⌊(m : ℝ) / κ⌋ + 3)).card = 6 := by
    intro m _
    rw [Int.card_Icc]
    omega
  rw [sum_congr rfl h6, sum_const, smul_eq_mul] at hcard
  have : (((F.image (chartMap δ b0 b1 ε)).image
        (fun z => ⌊(z.1 + ε * lam b0 b1 a * z.2) / δ⌋)).card : ℝ)
      ≤ ((F.image (fun x => ⌊proj a x / δ⌋)).card * 6 : ℕ) := by exact_mod_cast hcard
  push_cast at this
  linarith

/-- The parameter map expands distances by at least `|b1 - b0|` on `[0,1]`. -/
theorem lam_sep {b0 b1 a a' : ℝ} (hb1 : b1 ∈ Set.Icc (0 : ℝ) 1) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (ha' : a' ∈ Set.Icc (0 : ℝ) 1) (hab : a ≠ b1) (hab' : a' ≠ b1) :
    |b1 - b0| * |a - a'| ≤ |lam b0 b1 a - lam b0 b1 a'| := by
  rw [lam_sub hab hab', abs_div, abs_mul, abs_mul]
  have h1 : 0 < |b1 - a| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hab))
  have h2 : 0 < |b1 - a'| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hab'))
  have h1' : |b1 - a| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [ha.1, ha.2, hb1.1, hb1.2]
  have h2' : |b1 - a'| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [ha'.1, ha'.2, hb1.1, hb1.2]
  rw [le_div_iff₀ (mul_pos h1 h2)]
  have hY : |b1 - a| * |b1 - a'| ≤ 1 := by
    calc |b1 - a| * |b1 - a'| ≤ 1 * 1 := mul_le_mul h1' h2' h2.le zero_le_one
      _ = 1 := one_mul 1
  calc |b1 - b0| * |a - a'| * (|b1 - a| * |b1 - a'|) ≤ |b1 - b0| * |a - a'| :=
        mul_le_of_le_one_right (by positivity) hY
    _ = |a - a'| * |b1 - b0| := mul_comm _ _

/-- Half of the slopes are at least as close to one anchor as to the other. -/
theorem anchor_select (a0 a1 : ℝ) (T : Finset ℝ) :
    ∃ b0 b1 : ℝ, ((b0 = a0 ∧ b1 = a1) ∨ (b0 = a1 ∧ b1 = a0)) ∧
      ∃ T' ⊆ T, T.card ≤ 2 * T'.card ∧ ∀ a ∈ T', |a - b0| ≤ |a - b1| := by
  classical
  by_cases h : T.card ≤ 2 * (T.filter (fun a => |a - a0| ≤ |a - a1|)).card
  · exact ⟨a0, a1, Or.inl ⟨rfl, rfl⟩, _, filter_subset _ _, h,
      fun a ha => (mem_filter.mp ha).2⟩
  · refine ⟨a1, a0, Or.inr ⟨rfl, rfl⟩, T.filter (fun a => ¬ |a - a0| ≤ |a - a1|),
      filter_subset _ _, ?_, fun a ha => le_of_lt (not_le.mp (mem_filter.mp ha).2)⟩
    have := card_filter_add_card_filter_not (s := T) (fun a => |a - a0| ≤ |a - a1|)
    omega

/-- Half of the slopes have a Möbius parameter of one sign. -/
theorem sign_select (b0 b1 : ℝ) (T : Finset ℝ) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∃ T' ⊆ T, T.card ≤ 2 * T'.card ∧ ∀ a ∈ T', 0 ≤ ε * lam b0 b1 a := by
  classical
  by_cases h : T.card ≤ 2 * (T.filter (fun a => 0 ≤ lam b0 b1 a)).card
  · refine ⟨1, Or.inl rfl, _, filter_subset _ _, h, fun a ha => ?_⟩
    rw [one_mul]
    exact (mem_filter.mp ha).2
  · refine ⟨-1, Or.inr rfl, T.filter (fun a => ¬ 0 ≤ lam b0 b1 a), filter_subset _ _, ?_,
      fun a ha => ?_⟩
    · have := card_filter_add_card_filter_not (s := T) (fun a => 0 ≤ lam b0 b1 a)
      omega
    · have := not_le.mp (mem_filter.mp ha).2
      linarith

/-- The chart on a selected quarter of the slopes. -/
theorem chart_core {δ s M k : ℝ} (hδ : 0 < δ) (hs : 0 < s) (hs1 : s ≤ 1) (hk : 0 < k)
    (hk1 : k ≤ 1) (hM : 1 ≤ M) {b0 b1 ε : ℝ} (hb1 : b1 ∈ Set.Icc (0 : ℝ) 1)
    (htrans : s ≤ |b1 - b0|) (hε : ε = 1 ∨ ε = -1)
    (T T' : Finset ℝ) (hT'T : T' ⊆ T) (hcard : T.card ≤ 4 * T'.card) (hT : T.Nonempty)
    (hTI : ∀ a ∈ T, a ∈ Set.Icc (0 : ℝ) 1)
    (hTnc : ∀ y r : ℝ, δ ≤ r → r ≤ 1 →
      ((T.filter (fun a => |a - y| ≤ r)).card : ℝ) ≤ M * r ^ k * T.card)
    (hT' : ∀ a ∈ T', |a - b0| ≤ |a - b1| ∧ 0 ≤ ε * lam b0 b1 a) :
    ∃ (C : Finset ℝ) (τ : ℝ → ℝ), C.Nonempty ∧ (∀ c ∈ C, c ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ y r : ℝ, δ ≤ r → r ≤ 1 →
        ((C.filter (fun c => |c - y| ≤ r)).card : ℝ) ≤ 8 * M / s * r ^ k * C.card) ∧
      ∀ c ∈ C, τ c ∈ T ∧ ∀ F : Finset Plane,
        (((F.image (chartMap δ b0 b1 ε)).image (fun z => ⌊(z.1 + c * z.2) / δ⌋)).card : ℝ)
          ≤ 6 * (F.image (fun x => ⌊proj (τ c) x / δ⌋)).card := by
  classical
  have h01 : b0 ≠ b1 := by
    intro h
    rw [h, sub_self, abs_zero] at htrans
    linarith
  have hεabs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  set f : ℝ → ℝ := fun a => ε * lam b0 b1 a with hf
  have hsep : ∀ a ∈ T', ∀ a' ∈ T', s * |a - a'| ≤ |f a - f a'| := by
    intro a ha a' ha'
    have hne := ne_of_closer h01 (hT' a ha).1
    have hne' := ne_of_closer h01 (hT' a' ha').1
    have h := lam_sep (b0 := b0) hb1 (hTI a (hT'T ha)) (hTI a' (hT'T ha')) hne hne'
    have hfa : f a - f a' = ε * (lam b0 b1 a - lam b0 b1 a') := by
      simp only [hf]
      ring
    rw [hfa, abs_mul, hεabs, one_mul]
    calc s * |a - a'| ≤ |b1 - b0| * |a - a'| :=
          mul_le_mul_of_nonneg_right htrans (abs_nonneg _)
      _ ≤ _ := h
  have hinj : Set.InjOn f (T' : Set ℝ) := by
    intro a ha a' ha' h
    have h1 := hsep a ha a' ha'
    rw [h, sub_self, abs_zero] at h1
    have h2 : |a - a'| ≤ 0 := by
      by_contra hc
      have := mul_pos hs (not_le.mp hc)
      linarith
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h2)
  set C := T'.image f with hC
  have hCcard : C.card = T'.card := card_image_of_injOn hinj
  have hT'ne : T'.Nonempty := by
    rw [← card_pos]
    have := card_pos.mpr hT
    omega
  refine ⟨C, Function.invFunOn f (T' : Set ℝ), hT'ne.image f, ?_, ?_, ?_⟩
  · -- the parameters lie in `[0,1]`
    intro c hc
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hc
    have h1 := (hT' a ha).2
    have h2 : |f a| ≤ 1 := by
      simp only [hf]
      rw [abs_mul, hεabs, one_mul]
      exact abs_lam_le_one h01 (hT' a ha).1
    exact ⟨h1, le_trans (le_abs_self _) h2⟩
  · -- interval bound for the parameters
    intro y r hr hr1
    have hrpos : 0 < r := lt_of_lt_of_le hδ hr
    set S := T'.filter (fun a => |f a - y| ≤ r) with hS
    have hCS : (C.filter (fun c => |c - y| ≤ r)).card ≤ S.card := by
      rw [hC, filter_image]
      exact card_image_le
    have hSbound : (S.card : ℝ) ≤ M * (2 * r / s) ^ k * T.card := by
      rcases S.eq_empty_or_nonempty with hSe | ⟨a', ha'⟩
      · rw [hSe, card_empty, Nat.cast_zero]
        positivity
      · obtain ⟨ha'T', ha'y⟩ := mem_filter.mp ha'
        have hsub : S ⊆ T.filter (fun a => |a - a'| ≤ 2 * r / s) := by
          intro a ha
          obtain ⟨haT', hay⟩ := mem_filter.mp ha
          refine mem_filter.mpr ⟨hT'T haT', ?_⟩
          have h1 := hsep a haT' a' ha'T'
          have h2 : |f a - f a'| ≤ 2 * r := by
            calc |f a - f a'| = |(f a - y) - (f a' - y)| := by ring_nf
              _ ≤ |f a - y| + |f a' - y| := abs_sub _ _
              _ ≤ 2 * r := by linarith
          rw [le_div_iff₀ hs]
          linarith
        by_cases h2 : 2 * r / s ≤ 1
        · have hδ2 : δ ≤ 2 * r / s := by
            rw [le_div_iff₀ hs]
            nlinarith
          calc (S.card : ℝ) ≤ (T.filter (fun a => |a - a'| ≤ 2 * r / s)).card := by
                exact_mod_cast card_le_card hsub
            _ ≤ M * (2 * r / s) ^ k * T.card := hTnc a' (2 * r / s) hδ2 h2
        · have h1 : 1 ≤ (2 * r / s) ^ k := Real.one_le_rpow (not_le.mp h2).le hk.le
          have hST : S.card ≤ T.card := card_le_card ((filter_subset _ _).trans hT'T)
          calc (S.card : ℝ) ≤ T.card := by exact_mod_cast hST
            _ = 1 * 1 * T.card := by ring
            _ ≤ M * (2 * r / s) ^ k * T.card := by gcongr
    have hpow : (2 * r / s) ^ k ≤ 2 / s * r ^ k := by
      rw [show 2 * r / s = (2 / s) * r by ring, Real.mul_rpow (by positivity) hrpos.le]
      have h2s : 1 ≤ 2 / s := by
        rw [le_div_iff₀ hs]
        linarith
      have : (2 / s) ^ k ≤ 2 / s := by
        calc (2 / s) ^ k ≤ (2 / s) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2s hk1
          _ = 2 / s := Real.rpow_one _
      gcongr
    have hTC : (T.card : ℝ) ≤ 4 * C.card := by
      rw [hCcard]
      exact_mod_cast hcard
    calc ((C.filter (fun c => |c - y| ≤ r)).card : ℝ) ≤ S.card := by exact_mod_cast hCS
      _ ≤ M * (2 * r / s) ^ k * T.card := hSbound
      _ ≤ M * (2 / s * r ^ k) * (4 * C.card) := by gcongr
      _ = 8 * M / s * r ^ k * C.card := by ring
  · -- the chosen slope of a parameter, and floor-bin stability
    intro c hc
    have hex : ∃ a ∈ (T' : Set ℝ), f a = c := by
      obtain ⟨a, ha, hfa⟩ := mem_image.mp hc
      exact ⟨a, mem_coe.mpr ha, hfa⟩
    obtain ⟨hmem, hfc⟩ := Function.invFunOn_pos hex
    have hmem' : Function.invFunOn f (T' : Set ℝ) c ∈ T' := mem_coe.mp hmem
    refine ⟨hT'T hmem', fun F => ?_⟩
    have h := card_chart_bins_le hδ h01 (hT' _ hmem').1 hε F
    have hc' : ε * lam b0 b1 (Function.invFunOn f (T' : Set ℝ) c) = c := hfc
    rw [hc'] at h
    exact h

/-- **The Möbius parameter chart.**  From transverse anchors `a0`, `a1` and a nonempty slope
set `T ⊆ [0,1]` with an interval bound, choose the closer anchor `b0` (swapping the anchors if
needed), the sign `ε` of the parameter, a parameter set `C ⊆ [0,1]` with an interval bound,
and for each parameter `c` a slope `τ c ∈ T` whose projection bins control the bins of
`z.1 + c * z.2` on the `chartMap` image of every point set. -/
theorem chart_select {δ s M k : ℝ} (hδ : 0 < δ) (hs : 0 < s) (hs1 : s ≤ 1) (hk : 0 < k)
    (hk1 : k ≤ 1) (hM : 1 ≤ M) {a0 a1 : ℝ} (ha0 : a0 ∈ Set.Icc (0 : ℝ) 1)
    (ha1 : a1 ∈ Set.Icc (0 : ℝ) 1) (htrans : s ≤ |a1 - a0|)
    (T : Finset ℝ) (hT : T.Nonempty) (hTI : ∀ a ∈ T, a ∈ Set.Icc (0 : ℝ) 1)
    (hTnc : ∀ y r : ℝ, δ ≤ r → r ≤ 1 →
      ((T.filter (fun a => |a - y| ≤ r)).card : ℝ) ≤ M * r ^ k * T.card) :
    ∃ b0 b1 ε : ℝ, ((b0 = a0 ∧ b1 = a1) ∨ (b0 = a1 ∧ b1 = a0)) ∧ (ε = 1 ∨ ε = -1) ∧
      ∃ (C : Finset ℝ) (τ : ℝ → ℝ), C.Nonempty ∧ (∀ c ∈ C, c ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ y r : ℝ, δ ≤ r → r ≤ 1 →
          ((C.filter (fun c => |c - y| ≤ r)).card : ℝ) ≤ 8 * M / s * r ^ k * C.card) ∧
        ∀ c ∈ C, τ c ∈ T ∧ ∀ F : Finset Plane,
          (((F.image (chartMap δ b0 b1 ε)).image (fun z => ⌊(z.1 + c * z.2) / δ⌋)).card : ℝ)
            ≤ 6 * (F.image (fun x => ⌊proj (τ c) x / δ⌋)).card := by
  obtain ⟨b0, b1, hb, T1, hT1T, hT1card, hT1cl⟩ := anchor_select a0 a1 T
  obtain ⟨ε, hε, T2, hT21, hT2card, hT2sg⟩ := sign_select b0 b1 T1
  have hb1 : b1 ∈ Set.Icc (0 : ℝ) 1 := by
    rcases hb with ⟨_, h1⟩ | ⟨_, h1⟩
    · rw [h1]; exact ha1
    · rw [h1]; exact ha0
  have htrans' : s ≤ |b1 - b0| := by
    rcases hb with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]; exact htrans
    · rw [h0, h1, abs_sub_comm]; exact htrans
  exact ⟨b0, b1, ε, hb, hε, chart_core hδ hs hs1 hk hk1 hM hb1 htrans' hε T T2
    (hT21.trans hT1T) (by omega) hT hTI hTnc (fun a ha => ⟨hT1cl a (hT21 ha), hT2sg a ha⟩)⟩

/-- Reflecting the second coordinate does not change the number of graph edges. -/
theorem card_image_chartMap {δ b0 b1 ε : ℝ} (hε : ε = 1 ∨ ε = -1) (F : Finset Plane) :
    (F.image (chartMap δ b0 b1 ε)).card = (F.image (gridMap δ b0 b1)).card := by
  classical
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have heq : chartMap δ b0 b1 ε = (fun z : ℝ × ℝ => (z.1, ε * z.2)) ∘ gridMap δ b0 b1 := by
    funext p
    rfl
  rw [heq, ← image_image]
  apply card_image_of_injective
  intro z w h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 (mul_left_cancel₀ hε0 h.2)

/-- A reflection `x ↦ ε * x` keeps the cardinality of a finite set of reals. -/
theorem card_image_reflect {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (U : Finset ℝ) :
    (U.image (fun x => ε * x)).card = U.card := by
  classical
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  exact card_image_of_injective _ (fun x y h => mul_left_cancel₀ hε0 h)

/-- A reflection `x ↦ ε * x` moves interval counts to the reflected center. -/
theorem card_filter_image_reflect {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (U : Finset ℝ) (y r : ℝ) :
    ((U.image (fun x => ε * x)).filter (fun x => |x - y| ≤ r)).card =
      (U.filter (fun x => |x - ε * y| ≤ r)).card := by
  classical
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hεabs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [filter_image, card_image_of_injective _ (fun x y h => mul_left_cancel₀ hε0 h)]
  congr 1
  apply filter_congr
  intro x _
  have : ε * x - y = ε * (x - ε * y) := by
    calc ε * x - y = ε * x - (ε * ε) * y := by rw [hεε, one_mul]
      _ = ε * (x - ε * y) := by ring
  rw [this, abs_mul, hεabs, one_mul]

/-- A reflection `x ↦ ε * x` keeps separation. -/
theorem image_reflect_separated {ε ρ : ℝ} (hε : ε = 1 ∨ ε = -1) (U : Finset ℝ)
    (hU : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ρ ≤ |x - y|) :
    ∀ x ∈ U.image (fun x => ε * x), ∀ y ∈ U.image (fun x => ε * x), x ≠ y → ρ ≤ |x - y| := by
  classical
  have hεabs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  intro x hx y hy hxy
  obtain ⟨x', hx', rfl⟩ := mem_image.mp hx
  obtain ⟨y', hy', rfl⟩ := mem_image.mp hy
  have hne : x' ≠ y' := fun h => hxy (by rw [h])
  rw [← mul_sub, abs_mul, hεabs, one_mul]
  exact hU x' hx' y' hy' hne

end Submission.Obl.br3_cartesian_projection_chart
