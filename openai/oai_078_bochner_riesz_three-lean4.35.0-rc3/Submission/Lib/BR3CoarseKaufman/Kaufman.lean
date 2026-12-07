import Mathlib
import Submission.Lib.BR3Incidence

/-!
# A Kaufman-type bound inside one tube

Points `S` with attached line families `A x` (each of size `μ`, incident to its point at
width `ρ`).  If every family is nonconcentrated in slope at exponent `σ` relative to a
slope range `w`, and the points are spread in the first coordinate at an exponent `v > σ`
down to the scale `t₀ = 2ρ/w` (two-endedness along the tube), then the union has at least
`μ * (ρ/w)^(-σ) / K` elements.  No transverse nonconcentration of the points is used:
two lines through two points with first coordinates `t` apart have slopes within `2ρ/t`.
-/

namespace Submission.Lib.BR3CoarseKaufman.Kaufman

open scoped BigOperators
open Finset
open Submission.Lib.BR3Incidence (Plane)

/-- A line incident to two points has slope close to the slope of their segment. -/
theorem common_slope_close {ρ : ℝ} {x y l : Plane} (hxl : |x 1 - l 0 * x 0 - l 1| ≤ ρ)
    (hyl : |y 1 - l 0 * y 0 - l 1| ≤ ρ) (hxy : x 0 ≠ y 0) :
    |l 0 - (x 1 - y 1) / (x 0 - y 0)| ≤ 2 * ρ / |x 0 - y 0| := by
  have h : |(x 1 - y 1) - l 0 * (x 0 - y 0)| ≤ 2 * ρ := by
    have heq : (x 1 - y 1) - l 0 * (x 0 - y 0) =
        (x 1 - l 0 * x 0 - l 1) - (y 1 - l 0 * y 0 - l 1) := by ring
    rw [heq]
    have := abs_sub (x 1 - l 0 * x 0 - l 1) (y 1 - l 0 * y 0 - l 1)
    linarith
  have hne : x 0 - y 0 ≠ 0 := sub_ne_zero.mpr hxy
  have hd : 0 < |x 0 - y 0| := abs_pos.mpr hne
  rw [le_div_iff₀ hd]
  calc |l 0 - (x 1 - y 1) / (x 0 - y 0)| * |x 0 - y 0|
      = |(l 0 - (x 1 - y 1) / (x 0 - y 0)) * (x 0 - y 0)| := (abs_mul _ _).symm
    _ = |l 0 * (x 0 - y 0) - (x 1 - y 1)| := by
        congr 1
        field_simp
    _ = |(x 1 - y 1) - l 0 * (x 0 - y 0)| := abs_sub_comm _ _
    _ ≤ 2 * ρ := h

/-- The common attached lines of two spread points. -/
theorem pair_card_le {ρ w σ Cs : ℝ} {μ : ℕ} {A : Plane → Finset Plane} {x y : Plane}
    (hρ : 0 < ρ) (hw : 0 < w)
    (hxinc : ∀ l ∈ A x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)
    (hyinc : ∀ l ∈ A y, |y 1 - l 0 * y 0 - l 1| ≤ ρ)
    (hslope : ∀ (a r : ℝ), ρ ≤ r → (((A x).filter (fun l => |l 0 - a| ≤ r)).card : ℝ) ≤
      Cs * (r / w) ^ σ * μ)
    (hxy : x 0 ≠ y 0) (hfar : |x 0 - y 0| ≤ 2) :
    (((A x) ∩ (A y)).card : ℝ) ≤ Cs * (2 * ρ / (w * |x 0 - y 0|)) ^ σ * μ := by
  classical
  have hd : 0 < |x 0 - y 0| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  set a := (x 1 - y 1) / (x 0 - y 0)
  have hsub : (A x) ∩ (A y) ⊆ (A x).filter (fun l => |l 0 - a| ≤ 2 * ρ / |x 0 - y 0|) := by
    intro l hl
    obtain ⟨hlx, hly⟩ := mem_inter.mp hl
    exact mem_filter.mpr ⟨hlx, common_slope_close (hxinc l hlx) (hyinc l hly) hxy⟩
  have hr : ρ ≤ 2 * ρ / |x 0 - y 0| := by
    rw [le_div_iff₀ hd]
    nlinarith
  have h := hslope a (2 * ρ / |x 0 - y 0|) hr
  have heq : 2 * ρ / |x 0 - y 0| / w = 2 * ρ / (w * |x 0 - y 0|) := by
    field_simp
  rw [heq] at h
  calc (((A x) ∩ (A y)).card : ℝ)
      ≤ (((A x).filter (fun l => |l 0 - a| ≤ 2 * ρ / |x 0 - y 0|)).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ _ := h


/-! ### Dyadic summation of spread distances -/

theorem dyadic_index {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    (2 : ℝ) ^ (Nat.log 2 ⌊t / t₀⌋₊) ≤ t / t₀ ∧ t / t₀ < (2 : ℝ) ^ (Nat.log 2 ⌊t / t₀⌋₊ + 1) := by
  have hu : 1 ≤ t / t₀ := by rw [le_div_iff₀ ht₀]; linarith
  have hn : 1 ≤ ⌊t / t₀⌋₊ := (Nat.one_le_floor_iff _).mpr hu
  have h1 : 2 ^ (Nat.log 2 ⌊t / t₀⌋₊) ≤ ⌊t / t₀⌋₊ := Nat.pow_log_le_self 2 (by omega)
  have h2 : ⌊t / t₀⌋₊ < 2 ^ (Nat.log 2 ⌊t / t₀⌋₊ + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have hfl := Nat.floor_le (show (0 : ℝ) ≤ t / t₀ by linarith)
  have hfl2 := Nat.lt_floor_add_one (t / t₀)
  constructor
  · calc (2 : ℝ) ^ (Nat.log 2 ⌊t / t₀⌋₊) = ((2 ^ (Nat.log 2 ⌊t / t₀⌋₊) : ℕ) : ℝ) := by
          push_cast; ring
      _ ≤ (⌊t / t₀⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ t / t₀ := hfl
  · have h3 : ⌊t / t₀⌋₊ + 1 ≤ 2 ^ (Nat.log 2 ⌊t / t₀⌋₊ + 1) := h2
    calc t / t₀ < (⌊t / t₀⌋₊ : ℝ) + 1 := hfl2
      _ = ((⌊t / t₀⌋₊ + 1 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((2 ^ (Nat.log 2 ⌊t / t₀⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast h3
      _ = (2 : ℝ) ^ (Nat.log 2 ⌊t / t₀⌋₊ + 1) := by push_cast; ring

/-- Spread points: the sum of `(t₀ / distance)^σ` over points at distance at least `t₀`
is controlled by the spread exponent `v > σ`. -/
theorem dyadic_sum_le {S : Finset Plane} {x : Plane} {t₀ σ v Ce : ℝ} (ht₀ : 0 < t₀)
    (ht₀1 : t₀ ≤ 1) (hσ : 0 ≤ σ) (hvσ : σ < v) (hCe : 0 ≤ Ce)
    (hbox : ∀ y ∈ S, |y 0 - x 0| ≤ 2)
    (hspread : ∀ t : ℝ, t₀ ≤ t →
      ((S.filter (fun y => |y 0 - x 0| < t)).card : ℝ) ≤ Ce * t ^ v * S.card) :
    ∑ y ∈ S.filter (fun y => t₀ ≤ |y 0 - x 0|), (t₀ / |y 0 - x 0|) ^ σ ≤
      Ce * S.card * t₀ ^ σ * ((2 : ℝ) ^ v * (4 : ℝ) ^ (v - σ) / ((2 : ℝ) ^ (v - σ) - 1)) := by
  classical
  set S' := S.filter (fun y => t₀ ≤ |y 0 - x 0|) with hS'
  set idx : Plane → ℕ := fun y => Nat.log 2 ⌊|y 0 - x 0| / t₀⌋₊ with hidx
  set I := Nat.log 2 ⌊2 / t₀⌋₊ with hI
  have hv0 : 0 < v := lt_of_le_of_lt hσ hvσ
  have hmaps : ∀ y ∈ S', idx y ∈ range (I + 1) := by
    intro y hy
    have hyS := (mem_filter.mp hy).1
    rw [mem_range, Nat.lt_succ_iff]
    apply Nat.log_mono_right
    apply Nat.floor_le_floor
    exact div_le_div_of_nonneg_right (hbox y hyS) ht₀.le
  rw [← sum_fiberwise_of_maps_to hmaps]
  -- each dyadic layer
  have hlayer : ∀ i ∈ range (I + 1),
      ∑ y ∈ S'.filter (fun y => idx y = i), (t₀ / |y 0 - x 0|) ^ σ ≤
        Ce * ((2 : ℝ) ^ (i + 1) * t₀) ^ v * S.card * ((1 : ℝ) / 2 ^ i) ^ σ := by
    intro i _
    have hterm : ∀ y ∈ S'.filter (fun y => idx y = i), (t₀ / |y 0 - x 0|) ^ σ ≤ ((1 : ℝ) / 2 ^ i) ^ σ := by
      intro y hy
      obtain ⟨hyS', hyi⟩ := mem_filter.mp hy
      have hyt := (mem_filter.mp hyS').2
      have hd := dyadic_index ht₀ hyt
      simp only [hidx] at hyi
      rw [show Nat.log 2 ⌊|y 0 - x 0| / t₀⌋₊ = i from hyi] at hd
      have hpos : 0 < |y 0 - x 0| := lt_of_lt_of_le ht₀ hyt
      apply Real.rpow_le_rpow (by positivity) _ hσ
      rw [div_le_div_iff₀ hpos (by positivity), one_mul]
      have := hd.1
      rw [le_div_iff₀ ht₀] at this
      linarith
    have hcount : ((S'.filter (fun y => idx y = i)).card : ℝ) ≤ Ce * ((2 : ℝ) ^ (i + 1) * t₀) ^ v * S.card := by
      have hsub : (S'.filter (fun y => idx y = i)) ⊆ S.filter (fun y => |y 0 - x 0| < (2 : ℝ) ^ (i + 1) * t₀) := by
        intro y hy
        obtain ⟨hyS', hyi⟩ := mem_filter.mp hy
        obtain ⟨hyS, hyt⟩ := mem_filter.mp hyS'
        have hd := dyadic_index ht₀ hyt
        simp only [hidx] at hyi
        rw [show Nat.log 2 ⌊|y 0 - x 0| / t₀⌋₊ = i from hyi] at hd
        refine mem_filter.mpr ⟨hyS, ?_⟩
        have := hd.2
        rw [div_lt_iff₀ ht₀] at this
        exact this
      have h2 : t₀ ≤ (2 : ℝ) ^ (i + 1) * t₀ := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (i + 1) := one_le_pow₀ (by norm_num)
        nlinarith
      calc ((S'.filter (fun y => idx y = i)).card : ℝ)
          ≤ ((S.filter (fun y => |y 0 - x 0| < (2 : ℝ) ^ (i + 1) * t₀)).card : ℝ) := by
            exact_mod_cast card_le_card hsub
        _ ≤ _ := hspread _ h2
    calc ∑ y ∈ S'.filter (fun y => idx y = i), (t₀ / |y 0 - x 0|) ^ σ
        ≤ ∑ y ∈ S'.filter (fun y => idx y = i), ((1 : ℝ) / 2 ^ i) ^ σ := sum_le_sum hterm
      _ = ((S'.filter (fun y => idx y = i)).card : ℝ) * ((1 : ℝ) / 2 ^ i) ^ σ := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcount (by positivity)
  -- the geometric sum
  set q : ℝ := (2 : ℝ) ^ (v - σ) with hq
  have hq1 : 1 < q := Real.one_lt_rpow (by norm_num) (by linarith)
  have hterm_eq : ∀ i : ℕ, Ce * ((2 : ℝ) ^ (i + 1) * t₀) ^ v * S.card * ((1 : ℝ) / 2 ^ i) ^ σ =
      Ce * S.card * ((2 : ℝ) ^ v * t₀ ^ v) * q ^ i := by
    intro i
    have h2i : ((2 : ℝ) ^ (i + 1)) ^ v = (2 : ℝ) ^ v * ((2 : ℝ) ^ v) ^ i := by
      rw [← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_mul_natCast (by norm_num)]
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      push_cast; ring
    have h1i : ((1 : ℝ) / 2 ^ i) ^ σ = (((2 : ℝ) ^ σ) ^ i)⁻¹ := by
      rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul (by norm_num),
        ← Real.rpow_mul_natCast (by norm_num)]
      congr 2
      ring
    have hqi : q ^ i = ((2 : ℝ) ^ v) ^ i * (((2 : ℝ) ^ σ) ^ i)⁻¹ := by
      rw [hq, Real.rpow_sub (by norm_num), div_pow, div_eq_mul_inv]
    rw [Real.mul_rpow (by positivity) ht₀.le, h2i, h1i, hqi]
    ring
  calc ∑ i ∈ range (I + 1), ∑ y ∈ S'.filter (fun y => idx y = i), (t₀ / |y 0 - x 0|) ^ σ
      ≤ ∑ i ∈ range (I + 1), Ce * ((2 : ℝ) ^ (i + 1) * t₀) ^ v * S.card * ((1 : ℝ) / 2 ^ i) ^ σ :=
        sum_le_sum hlayer
    _ = ∑ i ∈ range (I + 1), Ce * S.card * ((2 : ℝ) ^ v * t₀ ^ v) * q ^ i := by
        apply sum_congr rfl
        intro i _
        exact hterm_eq i
    _ = Ce * S.card * ((2 : ℝ) ^ v * t₀ ^ v) * ∑ i ∈ range (I + 1), q ^ i := by
        rw [mul_sum]
    _ ≤ Ce * S.card * ((2 : ℝ) ^ v * t₀ ^ v) * (q ^ (I + 1) / (q - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [geom_sum_eq hq1.ne']
        apply div_le_div_of_nonneg_right _ (by linarith)
        linarith
    _ ≤ Ce * S.card * ((2 : ℝ) ^ v * t₀ ^ v) * ((4 / t₀) ^ (v - σ) / (q - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply div_le_div_of_nonneg_right _ (by linarith)
        -- `q^(I+1) = (2^(I+1))^(v-σ) ≤ (4/t₀)^(v-σ)`
        have hpowI : (2 : ℝ) ^ I ≤ 2 / t₀ := by
          have h1 : 2 ^ I ≤ ⌊2 / t₀⌋₊ := by
            apply Nat.pow_log_le_self
            have : 1 ≤ ⌊2 / t₀⌋₊ := (Nat.one_le_floor_iff _).mpr (by
              rw [le_div_iff₀ ht₀]; linarith)
            omega
          calc (2 : ℝ) ^ I = ((2 ^ I : ℕ) : ℝ) := by push_cast; ring
            _ ≤ (⌊2 / t₀⌋₊ : ℝ) := by exact_mod_cast h1
            _ ≤ 2 / t₀ := Nat.floor_le (by positivity)
        have hqI : q ^ (I + 1) = ((2 : ℝ) ^ (I + 1)) ^ (v - σ) := by
          rw [hq, ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast_mul (by norm_num)]
          congr 1; ring
        rw [hqI]
        apply Real.rpow_le_rpow (by positivity) _ (by linarith)
        calc (2 : ℝ) ^ (I + 1) = 2 * 2 ^ I := by ring
          _ ≤ 2 * (2 / t₀) := by linarith
          _ = 4 / t₀ := by ring
    _ = Ce * S.card * t₀ ^ σ * ((2 : ℝ) ^ v * (4 : ℝ) ^ (v - σ) / ((2 : ℝ) ^ (v - σ) - 1)) := by
        rw [Real.div_rpow (by norm_num) ht₀.le, ← hq]
        have ht0v : t₀ ^ v = t₀ ^ σ * t₀ ^ (v - σ) := by
          rw [← Real.rpow_add ht₀]; congr 1; ring
        rw [ht0v]
        have hne : t₀ ^ (v - σ) ≠ 0 := (Real.rpow_pos_of_pos ht₀ _).ne'
        field_simp


/-! ### The bound inside one tube -/

/-- The constant of the dyadic sum. -/
noncomputable def dyadicConst (σ v : ℝ) : ℝ :=
  (2 : ℝ) ^ v * (4 : ℝ) ^ (v - σ) / ((2 : ℝ) ^ (v - σ) - 1)

theorem dyadicConst_nonneg {σ v : ℝ} (hvσ : σ < v) : 0 ≤ dyadicConst σ v := by
  have hq1 : 1 < (2 : ℝ) ^ (v - σ) := Real.one_lt_rpow (by norm_num) (by linarith)
  unfold dyadicConst
  apply div_nonneg (by positivity) (by linarith)

/-- **Row bound.** The common attached lines of one point with all others. -/
theorem row_le {S : Finset Plane} {A : Plane → Finset Plane} {μ : ℕ}
    {ρ w σ v Cs Ce : ℝ} (hρ : 0 < ρ) (hw : 0 < w) (hρw : 2 * ρ ≤ w)
    (hσ : 0 ≤ σ) (hvσ : σ < v) (hCs : 0 ≤ Cs) (hCe : 0 ≤ Ce)
    (hcard : ∀ x ∈ S, (A x).card = μ)
    (hinc : ∀ x ∈ S, ∀ l ∈ A x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)
    (hslope : ∀ x ∈ S, ∀ (a r : ℝ), ρ ≤ r →
      (((A x).filter (fun l => |l 0 - a| ≤ r)).card : ℝ) ≤ Cs * (r / w) ^ σ * μ)
    (hbox : ∀ x ∈ S, |x 0| ≤ 1)
    (hspread : ∀ x ∈ S, ∀ t : ℝ, 2 * ρ / w ≤ t →
      ((S.filter (fun y => |y 0 - x 0| < t)).card : ℝ) ≤ Ce * t ^ v * S.card)
    {x : Plane} (hx : x ∈ S) :
    ∑ y ∈ S, (((A x) ∩ (A y)).card : ℝ) ≤
      μ * S.card * (Ce * (2 * ρ / w) ^ σ * (1 + Cs * dyadicConst σ v)) := by
  classical
  set t₀ := 2 * ρ / w with ht₀def
  have ht₀ : 0 < t₀ := by positivity
  have ht₀1 : t₀ ≤ 1 := by rw [ht₀def, div_le_one hw]; exact hρw
  have hμ : ((A x).card : ℝ) = μ := by exact_mod_cast hcard x hx
  have hSbox : ∀ y ∈ S, |y 0 - x 0| ≤ 2 := by
    intro y hy
    have h1 := hbox y hy
    have h2 := hbox x hx
    have := abs_sub (y 0) (x 0)
    linarith
  -- split near / far
  rw [← sum_filter_add_sum_filter_not S (fun y => t₀ ≤ |y 0 - x 0|)]
  have hfar : ∑ y ∈ S.filter (fun y => t₀ ≤ |y 0 - x 0|), (((A x) ∩ (A y)).card : ℝ) ≤
      Cs * μ * (Ce * S.card * t₀ ^ σ * dyadicConst σ v) := by
    calc ∑ y ∈ S.filter (fun y => t₀ ≤ |y 0 - x 0|), (((A x) ∩ (A y)).card : ℝ)
        ≤ ∑ y ∈ S.filter (fun y => t₀ ≤ |y 0 - x 0|), Cs * μ * (t₀ / |y 0 - x 0|) ^ σ := by
          apply sum_le_sum
          intro y hy
          obtain ⟨hyS, hyt⟩ := mem_filter.mp hy
          have hpos : 0 < |y 0 - x 0| := lt_of_lt_of_le ht₀ hyt
          have hxy : x 0 ≠ y 0 := by
            intro h
            rw [h, sub_self, abs_zero] at hpos
            exact lt_irrefl 0 hpos
          have hfar2 : |x 0 - y 0| ≤ 2 := by rw [abs_sub_comm]; exact hSbox y hyS
          have h := pair_card_le (μ := μ) (A := A) hρ hw (hinc x hx) (hinc y hyS)
            (hslope x hx) hxy hfar2
          have heq : 2 * ρ / (w * |x 0 - y 0|) = t₀ / |y 0 - x 0| := by
            rw [ht₀def, abs_sub_comm]; field_simp
          rw [heq] at h
          linarith
      _ = Cs * μ * ∑ y ∈ S.filter (fun y => t₀ ≤ |y 0 - x 0|), (t₀ / |y 0 - x 0|) ^ σ := by
          rw [mul_sum]
      _ ≤ Cs * μ * (Ce * S.card * t₀ ^ σ * dyadicConst σ v) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact dyadic_sum_le ht₀ ht₀1 hσ hvσ hCe hSbox (hspread x hx)
  have hnear : ∑ y ∈ S.filter (fun y => ¬ t₀ ≤ |y 0 - x 0|), (((A x) ∩ (A y)).card : ℝ) ≤
      μ * (Ce * t₀ ^ v * S.card) := by
    calc ∑ y ∈ S.filter (fun y => ¬ t₀ ≤ |y 0 - x 0|), (((A x) ∩ (A y)).card : ℝ)
        ≤ ∑ y ∈ S.filter (fun y => ¬ t₀ ≤ |y 0 - x 0|), (μ : ℝ) := by
          apply sum_le_sum
          intro y _
          rw [← hμ]
          exact_mod_cast card_le_card inter_subset_left
      _ = ((S.filter (fun y => ¬ t₀ ≤ |y 0 - x 0|)).card : ℝ) * μ := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (Ce * t₀ ^ v * S.card) * μ := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          have hsub : S.filter (fun y => ¬ t₀ ≤ |y 0 - x 0|) = S.filter (fun y => |y 0 - x 0| < t₀) := by
            ext y; simp only [mem_filter, not_le]
          rw [hsub]
          exact hspread x hx t₀ le_rfl
      _ = μ * (Ce * t₀ ^ v * S.card) := by ring
  have hv : t₀ ^ v ≤ t₀ ^ σ := Real.rpow_le_rpow_of_exponent_ge ht₀ ht₀1 hvσ.le
  have hD := dyadicConst_nonneg hvσ
  calc _ ≤ Cs * μ * (Ce * S.card * t₀ ^ σ * dyadicConst σ v) + μ * (Ce * t₀ ^ v * S.card) :=
        add_le_add hfar hnear
    _ ≤ Cs * μ * (Ce * S.card * t₀ ^ σ * dyadicConst σ v) + μ * (Ce * t₀ ^ σ * S.card) := by
        apply add_le_add le_rfl
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left hv hCe
    _ = μ * S.card * (Ce * t₀ ^ σ * (1 + Cs * dyadicConst σ v)) := by ring

/-- **Kaufman bound in a tube.**  `μ ≤ (Ce * (2ρ/w)^σ * (1 + Cs * dyadicConst σ v)) * #union`,
i.e. the union has at least `μ * (2ρ/w)^(-σ) / K` elements. -/
theorem tube_kaufman {S : Finset Plane} {A : Plane → Finset Plane} {μ : ℕ}
    {ρ w σ v Cs Ce : ℝ} (hρ : 0 < ρ) (hw : 0 < w) (hρw : 2 * ρ ≤ w)
    (hσ : 0 ≤ σ) (hvσ : σ < v) (hCs : 0 ≤ Cs) (hCe : 0 ≤ Ce)
    (hS : S.Nonempty) (hμ : 0 < μ)
    (hcard : ∀ x ∈ S, (A x).card = μ)
    (hinc : ∀ x ∈ S, ∀ l ∈ A x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)
    (hslope : ∀ x ∈ S, ∀ (a r : ℝ), ρ ≤ r →
      (((A x).filter (fun l => |l 0 - a| ≤ r)).card : ℝ) ≤ Cs * (r / w) ^ σ * μ)
    (hbox : ∀ x ∈ S, |x 0| ≤ 1)
    (hspread : ∀ x ∈ S, ∀ t : ℝ, 2 * ρ / w ≤ t →
      ((S.filter (fun y => |y 0 - x 0| < t)).card : ℝ) ≤ Ce * t ^ v * S.card) :
    (μ : ℝ) ≤ (Ce * (2 * ρ / w) ^ σ * (1 + Cs * dyadicConst σ v)) *
      ((S.biUnion A).card : ℝ) := by
  classical
  set K := Ce * (2 * ρ / w) ^ σ * (1 + Cs * dyadicConst σ v) with hK
  have hcs := Submission.Lib.BR3Incidence.incidence_cauchy S A
  have hsum : ∑ x ∈ S, ((A x).card : ℝ) = S.card * μ := by
    rw [sum_congr rfl (fun x hx => by rw [hcard x hx]), sum_const, nsmul_eq_mul]
  have henergy : ∑ x ∈ S, ∑ y ∈ S, (((A x) ∩ (A y)).card : ℝ) ≤ S.card * (μ * S.card * K) := by
    calc ∑ x ∈ S, ∑ y ∈ S, (((A x) ∩ (A y)).card : ℝ) ≤ ∑ x ∈ S, (μ * S.card * K) :=
          sum_le_sum (fun x hx => row_le hρ hw hρw hσ hvσ hCs hCe hcard hinc hslope hbox
            hspread hx)
      _ = S.card * (μ * S.card * K) := by rw [sum_const, nsmul_eq_mul]
  rw [hsum] at hcs
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
  have hμpos : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hU : (0 : ℝ) ≤ (S.biUnion A).card := Nat.cast_nonneg _
  have h1 : ((S.card : ℝ) * μ) ^ 2 ≤ (S.biUnion A).card * (S.card * (μ * S.card * K)) :=
    hcs.trans (mul_le_mul_of_nonneg_left henergy hU)
  have h2 : ((S.card : ℝ) * μ) ^ 2 = (S.card * μ * S.card) * μ := by ring
  have h3 : ((S.biUnion A).card : ℝ) * (S.card * (μ * S.card * K)) =
      (S.card * μ * S.card) * (K * (S.biUnion A).card) := by ring
  rw [h2, h3] at h1
  exact le_of_mul_le_mul_left h1 (by positivity)

end Submission.Lib.BR3CoarseKaufman.Kaufman

namespace Submission.Lib.BR3CoarseKaufman.Kaufman

open scoped BigOperators
open Finset
open Submission.Lib.BR3Incidence (Plane)

/-! ### Slope nonconcentration of a pencil from its cell counts -/

/-- Lines through one point (at width `ρ`) whose slopes lie within `r` of `a` occupy at
most `16` cells of side `1 / M` when `M * r ≤ 1/2` and `M * ρ ≤ 1/2`. -/
theorem slope_window_cells_le {M ρ r a : ℝ} (hM : 0 < M) (hMr : M * r ≤ 1 / 2)
    (hMρ : M * ρ ≤ 1 / 2) {g : Plane → Fin 2 → ℤ} (hg : ∀ x i, g x i = ⌊M * x i⌋)
    (S : Finset Plane) (p : Plane) (hp : |p 0| ≤ 1)
    (hinc : ∀ l ∈ S, |p 1 - l 0 * p 0 - l 1| ≤ ρ) :
    ((S.filter (fun l => |l 0 - a| ≤ r)).image g).card ≤ 16 := by
  classical
  set b : ℝ := p 1 - a * p 0
  set box : Finset (Fin 2 → ℤ) := Fintype.piFinset (fun i => Finset.Icc
    (⌊M * (![a, b] i)⌋ - 1) (⌊M * (![a, b] i)⌋ + 2))
  have hbox : box.card = 16 := by
    simp only [box, Fintype.card_piFinset, Int.card_Icc]
    have h : ∀ z : ℤ, z + 2 + 1 - (z - 1) = 4 := fun z => by ring
    simp [h]
  rw [← hbox]
  apply card_le_card
  intro c hc
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hc
  obtain ⟨hlS, hla⟩ := mem_filter.mp hl
  have hl1 : |l 1 - b| ≤ r + ρ := by
    have heq : l 1 - b = -(p 1 - l 0 * p 0 - l 1) - (l 0 - a) * p 0 := by
      simp only [b]; ring
    rw [heq]
    have h1 := hinc l hlS
    have h2 : |(l 0 - a) * p 0| ≤ r := by
      rw [abs_mul]
      calc |l 0 - a| * |p 0| ≤ r * 1 := mul_le_mul hla hp (abs_nonneg _) (by
            linarith [abs_nonneg (l 0 - a)])
        _ = r := mul_one r
    calc |-(p 1 - l 0 * p 0 - l 1) - (l 0 - a) * p 0|
        ≤ |-(p 1 - l 0 * p 0 - l 1)| + |(l 0 - a) * p 0| := abs_sub _ _
      _ = |p 1 - l 0 * p 0 - l 1| + |(l 0 - a) * p 0| := by rw [abs_neg]
      _ ≤ ρ + r := add_le_add h1 h2
      _ = r + ρ := by ring
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  rw [hg]
  have key : ∀ u v : ℝ, |u - v| ≤ 1 → ⌊v⌋ - 1 ≤ ⌊u⌋ ∧ ⌊u⌋ ≤ ⌊v⌋ + 2 := by
    intro u v huv
    have h1 := (abs_le.mp huv).1
    have h2 := (abs_le.mp huv).2
    constructor
    · have := Int.floor_le_floor (show v - 1 ≤ u by linarith)
      rwa [Int.floor_sub_one] at this
    · have := Int.floor_le_floor (show u ≤ v + 1 by linarith)
      rw [Int.floor_add_one] at this
      linarith
  fin_cases i
  · apply key
    show |M * l 0 - M * a| ≤ 1
    rw [← mul_sub, abs_mul, abs_of_pos hM]
    nlinarith
  · apply key
    show |M * l 1 - M * b| ≤ 1
    rw [← mul_sub, abs_mul, abs_of_pos hM]
    nlinarith

end Submission.Lib.BR3CoarseKaufman.Kaufman

namespace Submission.Lib.BR3CoarseKaufman.Kaufman

open scoped BigOperators
open Finset
open Submission.Lib.BR3Incidence (Plane)

/-- **Slope nonconcentration from cell counts.**  For lines `S` through one point, exactly
regular at levels `k ≤ j ≤ n` (populations `μ j`), with suffix growth
`(2^(N(j-k)))^σ * μ j ≤ B * μ k`, the lines in any level-`k` cell whose slopes lie within
`r ≥ ρ` of `a` number at most `16 B 2^((N+1)σ) (r 2^(Nk))^σ μ k`. -/
theorem slope_nc_of_levels {S : Finset Plane} {p : Plane} {q : ℕ → Plane → Fin 2 → ℤ}
    {N k n : ℕ} {ρ σ B : ℝ} {μ : ℕ → ℕ}
    (hN : 0 < N) (hq : ∀ j x i, q j x i = ⌊(2 : ℝ) ^ (N * j) * x i⌋)
    (hρ : 0 < ρ) (hn : 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4)
    (hp : |p 0| ≤ 1) (hinc : ∀ l ∈ S, |p 1 - l 0 * p 0 - l 1| ≤ ρ)
    (hμ : ∀ j, k ≤ j → j ≤ n → ∀ l ∈ S, (S.filter (fun z => q j z = q j l)).card = μ j)
    (hlev : ∀ j, k ≤ j → j ≤ n → ((2 : ℝ) ^ (N * (j - k))) ^ σ * μ j ≤ B * μ k)
    (hσ : 0 ≤ σ) (hB : 1 ≤ B) (hkn : k ≤ n)
    (c : Fin 2 → ℤ) (a r : ℝ) (hr : ρ ≤ r) :
    ((((S.filter (fun z => q k z = c))).filter (fun l => |l 0 - a| ≤ r)).card : ℝ) ≤
      (16 * B * (2 : ℝ) ^ (((N : ℝ) + 1) * σ)) * (r / (1 / (2 : ℝ) ^ (N * k))) ^ σ * μ k := by
  classical
  have hr0 : 0 < r := lt_of_lt_of_le hρ hr
  set Mk : ℝ := (2 : ℝ) ^ (N * k) with hMk
  have hMk0 : 0 < Mk := by positivity
  have hrM : r / (1 / Mk) = r * Mk := by field_simp
  rw [hrM]
  have h2σ : 1 ≤ (2 : ℝ) ^ (((N : ℝ) + 1) * σ) := Real.one_le_rpow (by norm_num) (by positivity)
  set W := ((S.filter (fun z => q k z = c))).filter (fun l => |l 0 - a| ≤ r) with hW
  -- the fiber over `c` has at most `μ k` lines
  have hWk : (W.card : ℝ) ≤ μ k := by
    by_cases hc : ∃ l ∈ S, q k l = c
    · obtain ⟨l, hl, rfl⟩ := hc
      have : W.card ≤ μ k := by
        rw [← hμ k le_rfl hkn l hl]
        exact card_le_card (filter_subset _ _)
      exact_mod_cast this
    · push Not at hc
      have : W = ∅ := by
        apply eq_empty_of_forall_notMem
        intro l hl
        obtain ⟨hlc, -⟩ := mem_filter.mp hl
        obtain ⟨hlS, hlq⟩ := mem_filter.mp hlc
        exact hc l hlS hlq
      rw [this, card_empty, Nat.cast_zero]
      exact Nat.cast_nonneg _
  have hμk0 : (0 : ℝ) ≤ μ k := Nat.cast_nonneg _
  by_cases hbig : 1 / 2 < r * Mk
  · -- trivial range
    have hpow : (1 / 2 : ℝ) ^ σ ≤ (r * Mk) ^ σ := Real.rpow_le_rpow (by norm_num) hbig.le hσ
    have hone : (1 : ℝ) ≤ (2 : ℝ) ^ (((N : ℝ) + 1) * σ) * (r * Mk) ^ σ := by
      have h1 : (2 : ℝ) ^ (((N : ℝ) + 1) * σ) * (1 / 2 : ℝ) ^ σ = (2 : ℝ) ^ ((N : ℝ) * σ) := by
        rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow, mul_one_div,
          ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * σ) := Real.one_le_rpow (by norm_num) (by positivity)
      calc (1 : ℝ) ≤ (2 : ℝ) ^ (((N : ℝ) + 1) * σ) * (1 / 2 : ℝ) ^ σ := by rw [h1]; exact h2
        _ ≤ (2 : ℝ) ^ (((N : ℝ) + 1) * σ) * (r * Mk) ^ σ :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    calc (W.card : ℝ) ≤ μ k := hWk
      _ = 1 * 1 * μ k := by ring
      _ ≤ (16 * B * (2 : ℝ) ^ (((N : ℝ) + 1) * σ)) * (r * Mk) ^ σ * μ k := by
          apply mul_le_mul_of_nonneg_right _ hμk0
          nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ r * Mk by positivity) σ]
  · push Not at hbig
    -- the coarsest level `j ≥ k` whose cells have side at least `2 r`
    have hex : ∃ i : ℕ, 1 / 2 < (2 : ℝ) ^ (N * (k + i + 1)) * r := by
      refine ⟨n - k, ?_⟩
      have hnρ : 4 ≤ (2 : ℝ) ^ (N * n) * ρ := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (N * n) := by positivity
        rw [div_le_div_iff₀ hpos (by norm_num)] at hn
        linarith
      have hmono : (2 : ℝ) ^ (N * n) ≤ (2 : ℝ) ^ (N * (k + (n - k) + 1)) :=
        pow_le_pow_right₀ (by norm_num) (by
          have : k + (n - k) = n := by omega
          rw [this]; nlinarith)
      have := mul_le_mul_of_nonneg_right hmono hr0.le
      nlinarith
    set i := Nat.find hex with hidef
    have hi1 : 1 / 2 < (2 : ℝ) ^ (N * (k + i + 1)) * r := Nat.find_spec hex
    have hile : (2 : ℝ) ^ (N * (k + i)) * r ≤ 1 / 2 := by
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · rw [h0, add_zero]; linarith
      · have := Nat.find_min hex (show i - 1 < i by omega)
        push Not at this
        have heq : k + (i - 1) + 1 = k + i := by omega
        rwa [heq] at this
    have hjn : k + i ≤ n := by
      by_contra hc
      push Not at hc
      have hnρ : 4 ≤ (2 : ℝ) ^ (N * n) * ρ := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (N * n) := by positivity
        rw [div_le_div_iff₀ hpos (by norm_num)] at hn
        linarith
      have hmono : (2 : ℝ) ^ (N * n) ≤ (2 : ℝ) ^ (N * (k + i)) :=
        pow_le_pow_right₀ (by norm_num) (by nlinarith)
      have := mul_le_mul_of_nonneg_right hmono hr0.le
      nlinarith
    set j := k + i with hjdef
    set Mj : ℝ := (2 : ℝ) ^ (N * j) with hMj
    have hMj0 : 0 < Mj := by positivity
    -- `#W ≤ 16 μ j`
    set V := S.filter (fun l => |l 0 - a| ≤ r) with hV
    have hWV : W ⊆ V := by
      intro l hl
      obtain ⟨hlc, hla⟩ := mem_filter.mp hl
      exact mem_filter.mpr ⟨(mem_filter.mp hlc).1, hla⟩
    have hcells := slope_window_cells_le (M := Mj) (ρ := ρ) (r := r) (a := a) hMj0 hile
      (by nlinarith) (fun x i => hq j x i) S p hp hinc
    have hVcard : V.card ≤ μ j * (V.image (q j)).card := by
      apply card_le_mul_card_image
      intro b hb
      obtain ⟨l, hl, rfl⟩ := mem_image.mp hb
      rw [← hμ j (by omega) hjn l (mem_filter.mp hl).1]
      apply card_le_card
      intro z hz
      obtain ⟨hzV, hzq⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨(mem_filter.mp hzV).1, hzq⟩
    have hW16 : (W.card : ℝ) ≤ 16 * μ j := by
      have : W.card ≤ 16 * μ j := by
        calc W.card ≤ V.card := card_le_card hWV
          _ ≤ μ j * (V.image (q j)).card := hVcard
          _ ≤ μ j * 16 := Nat.mul_le_mul_left _ hcells
          _ = 16 * μ j := by ring
      exact_mod_cast this
    -- suffix growth
    have hlevj := hlev j (by omega) hjn
    have hji : j - k = i := by omega
    rw [hji] at hlevj
    have hGpos : (0 : ℝ) < ((2 : ℝ) ^ (N * i)) ^ σ := by positivity
    -- `1 / 2^(N i) < 2^(N+1) * r * Mk`
    have hscale : 1 ≤ (2 : ℝ) ^ (N * i) * ((2 : ℝ) ^ (N + 1) * (r * Mk)) := by
      have h1 : (2 : ℝ) ^ (N * (k + i + 1)) = (2 : ℝ) ^ (N * i) * (2 : ℝ) ^ N * Mk := by
        rw [hMk, ← pow_add, ← pow_add]; congr 1; ring
      rw [h1] at hi1
      have h2 : (2 : ℝ) ^ (N * i) * ((2 : ℝ) ^ (N + 1) * (r * Mk)) =
          2 * ((2 : ℝ) ^ (N * i) * (2 : ℝ) ^ N * Mk * r) := by rw [pow_succ]; ring
      rw [h2]; linarith
    have hscaleσ : 1 ≤ ((2 : ℝ) ^ (N * i)) ^ σ * ((2 : ℝ) ^ (((N : ℝ) + 1) * σ) * (r * Mk) ^ σ) := by
      have h := Real.rpow_le_rpow (by norm_num) hscale hσ
      rw [Real.one_rpow, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)] at h
      have hN1 : ((2 : ℝ) ^ (N + 1)) ^ σ = (2 : ℝ) ^ (((N : ℝ) + 1) * σ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        push_cast; ring_nf
      rw [hN1] at h
      linarith
    calc (W.card : ℝ) ≤ 16 * μ j := hW16
      _ ≤ 16 * μ j * (((2 : ℝ) ^ (N * i)) ^ σ *
          ((2 : ℝ) ^ (((N : ℝ) + 1) * σ) * (r * Mk) ^ σ)) :=
          le_mul_of_one_le_right (by positivity) hscaleσ
      _ = 16 * (((2 : ℝ) ^ (N * i)) ^ σ * μ j) *
          ((2 : ℝ) ^ (((N : ℝ) + 1) * σ) * (r * Mk) ^ σ) := by ring
      _ ≤ 16 * (B * μ k) * ((2 : ℝ) ^ (((N : ℝ) + 1) * σ) * (r * Mk) ^ σ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hlevj (by norm_num)
      _ = (16 * B * (2 : ℝ) ^ (((N : ℝ) + 1) * σ)) * (r * Mk) ^ σ * μ k := by ring

end Submission.Lib.BR3CoarseKaufman.Kaufman

namespace Submission.Lib.BR3CoarseKaufman.Kaufman

open scoped BigOperators
open Finset
open Submission.Lib.BR3Incidence (Plane)

/-- **Kaufman bound from a spread projection.**  As `tube_kaufman`, but only the set of
occupied cells of the first coordinate at resolution `t₀ = 2ρ/w` has to be spread: one
representative per occupied cell is kept, with its whole attached family. -/
theorem tube_kaufman_of_cells {S : Finset Plane} {A : Plane → Finset Plane} {μ : ℕ}
    {ρ w σ v Cs Ce : ℝ} (hρ : 0 < ρ) (hw : 0 < w) (hρw : 2 * ρ ≤ w)
    (hσ : 0 ≤ σ) (hvσ : σ < v) (hCs : 0 ≤ Cs) (hCe : 0 ≤ Ce)
    (hS : S.Nonempty) (hμ : 0 < μ)
    (hcard : ∀ x ∈ S, (A x).card = μ)
    (hinc : ∀ x ∈ S, ∀ l ∈ A x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)
    (hslope : ∀ x ∈ S, ∀ (a r : ℝ), ρ ≤ r →
      (((A x).filter (fun l => |l 0 - a| ≤ r)).card : ℝ) ≤ Cs * (r / w) ^ σ * μ)
    (hbox : ∀ x ∈ S, |x 0| ≤ 1)
    (hcells : ∀ x ∈ S, ∀ t : ℝ, 2 * ρ / w ≤ t →
      (((S.image (fun y => ⌊y 0 / (2 * ρ / w)⌋)).filter
        (fun j => |((j - ⌊x 0 / (2 * ρ / w)⌋ : ℤ) : ℝ)| < t / (2 * ρ / w) + 1)).card : ℝ) ≤
        Ce * t ^ v * (S.image (fun y => ⌊y 0 / (2 * ρ / w)⌋)).card) :
    (μ : ℝ) ≤ (Ce * (2 * ρ / w) ^ σ * (1 + Cs * dyadicConst σ v)) *
      ((S.biUnion A).card : ℝ) := by
  classical
  set t₀ := 2 * ρ / w with ht₀def
  have ht₀ : 0 < t₀ := by positivity
  set cellOf : Plane → ℤ := fun y => ⌊y 0 / t₀⌋ with hcellOf
  set C := S.image cellOf with hC
  -- one representative per occupied cell
  have hrep : ∀ j : ℤ, ∃ y : Plane, j ∈ C → y ∈ S ∧ cellOf y = j := by
    intro j
    by_cases hj : j ∈ C
    · obtain ⟨y, hy, hyj⟩ := mem_image.mp hj
      exact ⟨y, fun _ => ⟨hy, hyj⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose rep hrep using hrep
  set S' := C.image rep with hS'
  have hS'S : S' ⊆ S := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    exact (hrep j hj).1
  have hS'card : S'.card = C.card := by
    apply card_image_of_injOn
    intro j hj j' hj' h
    have h1 := (hrep j hj).2
    have h2 := (hrep j' hj').2
    rw [← h1, ← h2]
    exact congrArg cellOf h
  have hS'ne : S'.Nonempty := by
    obtain ⟨x, hx⟩ := hS
    exact ⟨rep (cellOf x), mem_image.mpr ⟨cellOf x, mem_image_of_mem _ hx, rfl⟩⟩
  -- the spread of the representatives
  have hspread' : ∀ x ∈ S', ∀ t : ℝ, t₀ ≤ t →
      ((S'.filter (fun y => |y 0 - x 0| < t)).card : ℝ) ≤ Ce * t ^ v * S'.card := by
    intro x hx t ht
    have hxS := hS'S hx
    have hmap : ∀ y ∈ S'.filter (fun y => |y 0 - x 0| < t),
        cellOf y ∈ C.filter (fun j => |((j - cellOf x : ℤ) : ℝ)| < t / t₀ + 1) := by
      intro y hy
      obtain ⟨hyS', hyx⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨mem_image_of_mem _ (hS'S hyS'), ?_⟩
      have h1 := Int.floor_le (y 0 / t₀)
      have h2 := Int.lt_floor_add_one (y 0 / t₀)
      have h3 := Int.floor_le (x 0 / t₀)
      have h4 := Int.lt_floor_add_one (x 0 / t₀)
      have hq : |y 0 / t₀ - x 0 / t₀| < t / t₀ := by
        rw [← sub_div, abs_div, abs_of_pos ht₀]
        exact div_lt_div_of_pos_right hyx ht₀
      push_cast
      simp only [hcellOf]
      rw [abs_lt] at hq ⊢
      constructor <;> linarith [hq.1, hq.2]
    have hinj : Set.InjOn cellOf (S'.filter (fun y => |y 0 - x 0| < t) : Set Plane) := by
      intro y hy y' hy' h
      obtain ⟨j, hj, rfl⟩ := mem_image.mp (mem_filter.mp hy).1
      obtain ⟨j', hj', rfl⟩ := mem_image.mp (mem_filter.mp hy').1
      have h1 := (hrep j hj).2
      have h2 := (hrep j' hj').2
      have : j = j' := by rw [← h1, ← h2]; exact h
      rw [this]
    have hle := card_le_card_of_injOn cellOf hmap hinj
    have hc := hcells x hxS t ht
    rw [hS'card]
    calc ((S'.filter (fun y => |y 0 - x 0| < t)).card : ℝ)
        ≤ ((C.filter (fun j => |((j - cellOf x : ℤ) : ℝ)| < t / t₀ + 1)).card : ℝ) := by
          exact_mod_cast hle
      _ ≤ Ce * t ^ v * C.card := hc
  have hk := tube_kaufman (S := S') (A := A) (μ := μ) hρ hw hρw hσ hvσ hCs hCe hS'ne hμ
    (fun x hx => hcard x (hS'S hx)) (fun x hx => hinc x (hS'S hx))
    (fun x hx => hslope x (hS'S hx)) (fun x hx => hbox x (hS'S hx)) hspread'
  have hsub : S'.biUnion A ⊆ S.biUnion A := biUnion_subset_biUnion_of_subset_left A hS'S
  have hK0 : 0 ≤ Ce * (2 * ρ / w) ^ σ * (1 + Cs * dyadicConst σ v) := by
    have := dyadicConst_nonneg hvσ
    positivity
  calc (μ : ℝ) ≤ (Ce * (2 * ρ / w) ^ σ * (1 + Cs * dyadicConst σ v)) *
        ((S'.biUnion A).card : ℝ) := hk
    _ ≤ (Ce * (2 * ρ / w) ^ σ * (1 + Cs * dyadicConst σ v)) * ((S.biUnion A).card : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ hK0
        exact_mod_cast card_le_card hsub

end Submission.Lib.BR3CoarseKaufman.Kaufman

namespace Submission.Lib.BR3CoarseKaufman.Kaufman

open scoped BigOperators
open Finset
open Submission.Lib.BR3Incidence (Plane)

/-! ### Dyadic sums and Kaufman bounds on a segment of length `Rg` -/

/-- `dyadic_sum_le` with distances bounded by `Rg` instead of `2`. -/
theorem dyadic_sum_le_range {S : Finset Plane} {x : Plane} {t₀ σ v Ce Rg : ℝ} (ht₀ : 0 < t₀)
    (ht₀R : t₀ ≤ Rg) (hσ : 0 ≤ σ) (hvσ : σ < v) (hCe : 0 ≤ Ce)
    (hbox : ∀ y ∈ S, |y 0 - x 0| ≤ Rg)
    (hspread : ∀ t : ℝ, t₀ ≤ t →
      ((S.filter (fun y => |y 0 - x 0| < t)).card : ℝ) ≤ Ce * t ^ v * S.card) :
    ∑ y ∈ S.filter (fun y => t₀ ≤ |y 0 - x 0|), (t₀ / |y 0 - x 0|) ^ σ ≤
      Ce * S.card * t₀ ^ σ * ((2 : ℝ) ^ v * (2 * Rg) ^ (v - σ) / ((2 : ℝ) ^ (v - σ) - 1)) := by
  classical
  set S' := S.filter (fun y => t₀ ≤ |y 0 - x 0|) with hS'
  set idx : Plane → ℕ := fun y => Nat.log 2 ⌊|y 0 - x 0| / t₀⌋₊ with hidx
  set I := Nat.log 2 ⌊Rg / t₀⌋₊ with hI
  have hRg : 0 < Rg := lt_of_lt_of_le ht₀ ht₀R
  have hmaps : ∀ y ∈ S', idx y ∈ range (I + 1) := by
    intro y hy
    have hyS := (mem_filter.mp hy).1
    rw [mem_range, Nat.lt_succ_iff]
    apply Nat.log_mono_right
    apply Nat.floor_le_floor
    exact div_le_div_of_nonneg_right (hbox y hyS) ht₀.le
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hlayer : ∀ i ∈ range (I + 1),
      ∑ y ∈ S'.filter (fun y => idx y = i), (t₀ / |y 0 - x 0|) ^ σ ≤
        Ce * ((2 : ℝ) ^ (i + 1) * t₀) ^ v * S.card * ((1 : ℝ) / 2 ^ i) ^ σ := by
    intro i _
    have hterm : ∀ y ∈ S'.filter (fun y => idx y = i),
        (t₀ / |y 0 - x 0|) ^ σ ≤ ((1 : ℝ) / 2 ^ i) ^ σ := by
      intro y hy
      obtain ⟨hyS', hyi⟩ := mem_filter.mp hy
      have hyt := (mem_filter.mp hyS').2
      have hd := dyadic_index ht₀ hyt
      simp only [hidx] at hyi
      rw [show Nat.log 2 ⌊|y 0 - x 0| / t₀⌋₊ = i from hyi] at hd
      have hpos : 0 < |y 0 - x 0| := lt_of_lt_of_le ht₀ hyt
      apply Real.rpow_le_rpow (by positivity) _ hσ
      rw [div_le_div_iff₀ hpos (by positivity), one_mul]
      have := hd.1
      rw [le_div_iff₀ ht₀] at this
      linarith
    have hcount : ((S'.filter (fun y => idx y = i)).card : ℝ) ≤
        Ce * ((2 : ℝ) ^ (i + 1) * t₀) ^ v * S.card := by
      have hsub : (S'.filter (fun y => idx y = i)) ⊆
          S.filter (fun y => |y 0 - x 0| < (2 : ℝ) ^ (i + 1) * t₀) := by
        intro y hy
        obtain ⟨hyS', hyi⟩ := mem_filter.mp hy
        obtain ⟨hyS, hyt⟩ := mem_filter.mp hyS'
        have hd := dyadic_index ht₀ hyt
        simp only [hidx] at hyi
        rw [show Nat.log 2 ⌊|y 0 - x 0| / t₀⌋₊ = i from hyi] at hd
        refine mem_filter.mpr ⟨hyS, ?_⟩
        have := hd.2
        rw [div_lt_iff₀ ht₀] at this
        exact this
      have h2 : t₀ ≤ (2 : ℝ) ^ (i + 1) * t₀ := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (i + 1) := one_le_pow₀ (by norm_num)
        nlinarith
      calc ((S'.filter (fun y => idx y = i)).card : ℝ)
          ≤ ((S.filter (fun y => |y 0 - x 0| < (2 : ℝ) ^ (i + 1) * t₀)).card : ℝ) := by
            exact_mod_cast card_le_card hsub
        _ ≤ _ := hspread _ h2
    calc ∑ y ∈ S'.filter (fun y => idx y = i), (t₀ / |y 0 - x 0|) ^ σ
        ≤ ∑ y ∈ S'.filter (fun y => idx y = i), ((1 : ℝ) / 2 ^ i) ^ σ := sum_le_sum hterm
      _ = ((S'.filter (fun y => idx y = i)).card : ℝ) * ((1 : ℝ) / 2 ^ i) ^ σ := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcount (by positivity)
  set q : ℝ := (2 : ℝ) ^ (v - σ) with hq
  have hq1 : 1 < q := Real.one_lt_rpow (by norm_num) (by linarith)
  have hterm_eq : ∀ i : ℕ, Ce * ((2 : ℝ) ^ (i + 1) * t₀) ^ v * S.card * ((1 : ℝ) / 2 ^ i) ^ σ =
      Ce * S.card * ((2 : ℝ) ^ v * t₀ ^ v) * q ^ i := by
    intro i
    have h2i : ((2 : ℝ) ^ (i + 1)) ^ v = (2 : ℝ) ^ v * ((2 : ℝ) ^ v) ^ i := by
      rw [← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_mul_natCast (by norm_num)]
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      push_cast; ring
    have h1i : ((1 : ℝ) / 2 ^ i) ^ σ = (((2 : ℝ) ^ σ) ^ i)⁻¹ := by
      rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul (by norm_num),
        ← Real.rpow_mul_natCast (by norm_num)]
      congr 2
      ring
    have hqi : q ^ i = ((2 : ℝ) ^ v) ^ i * (((2 : ℝ) ^ σ) ^ i)⁻¹ := by
      rw [hq, Real.rpow_sub (by norm_num), div_pow, div_eq_mul_inv]
    rw [Real.mul_rpow (by positivity) ht₀.le, h2i, h1i, hqi]
    ring
  calc ∑ i ∈ range (I + 1), ∑ y ∈ S'.filter (fun y => idx y = i), (t₀ / |y 0 - x 0|) ^ σ
      ≤ ∑ i ∈ range (I + 1), Ce * ((2 : ℝ) ^ (i + 1) * t₀) ^ v * S.card * ((1 : ℝ) / 2 ^ i) ^ σ :=
        sum_le_sum hlayer
    _ = ∑ i ∈ range (I + 1), Ce * S.card * ((2 : ℝ) ^ v * t₀ ^ v) * q ^ i := by
        apply sum_congr rfl
        intro i _
        exact hterm_eq i
    _ = Ce * S.card * ((2 : ℝ) ^ v * t₀ ^ v) * ∑ i ∈ range (I + 1), q ^ i := by
        rw [mul_sum]
    _ ≤ Ce * S.card * ((2 : ℝ) ^ v * t₀ ^ v) * (q ^ (I + 1) / (q - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [geom_sum_eq hq1.ne']
        apply div_le_div_of_nonneg_right _ (by linarith)
        linarith
    _ ≤ Ce * S.card * ((2 : ℝ) ^ v * t₀ ^ v) * ((2 * Rg / t₀) ^ (v - σ) / (q - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply div_le_div_of_nonneg_right _ (by linarith)
        have hpowI : (2 : ℝ) ^ I ≤ Rg / t₀ := by
          have h1 : 2 ^ I ≤ ⌊Rg / t₀⌋₊ := by
            apply Nat.pow_log_le_self
            have : 1 ≤ ⌊Rg / t₀⌋₊ := (Nat.one_le_floor_iff _).mpr (by
              rw [le_div_iff₀ ht₀]; linarith)
            omega
          calc (2 : ℝ) ^ I = ((2 ^ I : ℕ) : ℝ) := by push_cast; ring
            _ ≤ (⌊Rg / t₀⌋₊ : ℝ) := by exact_mod_cast h1
            _ ≤ Rg / t₀ := Nat.floor_le (by positivity)
        have hqI : q ^ (I + 1) = ((2 : ℝ) ^ (I + 1)) ^ (v - σ) := by
          rw [hq, ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast_mul (by norm_num)]
          congr 1; ring
        rw [hqI]
        apply Real.rpow_le_rpow (by positivity) _ (by linarith)
        calc (2 : ℝ) ^ (I + 1) = 2 * 2 ^ I := by ring
          _ ≤ 2 * (Rg / t₀) := by linarith
          _ = 2 * Rg / t₀ := by ring
    _ = Ce * S.card * t₀ ^ σ * ((2 : ℝ) ^ v * (2 * Rg) ^ (v - σ) / ((2 : ℝ) ^ (v - σ) - 1)) := by
        rw [Real.div_rpow (by positivity) ht₀.le, ← hq]
        have ht0v : t₀ ^ v = t₀ ^ σ * t₀ ^ (v - σ) := by
          rw [← Real.rpow_add ht₀]; congr 1; ring
        rw [ht0v]
        have hne : t₀ ^ (v - σ) ≠ 0 := (Real.rpow_pos_of_pos ht₀ _).ne'
        field_simp

end Submission.Lib.BR3CoarseKaufman.Kaufman

namespace Submission.Lib.BR3CoarseKaufman.Kaufman

open scoped BigOperators
open Finset
open Submission.Lib.BR3Incidence (Plane)

/-- The constant of the segment version. -/
noncomputable def segConst (σ v : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 * v - σ) / ((2 : ℝ) ^ (v - σ) - 1)

theorem segConst_nonneg {σ v : ℝ} (hvσ : σ < v) : 0 ≤ segConst σ v := by
  have hq1 : 1 < (2 : ℝ) ^ (v - σ) := Real.one_lt_rpow (by norm_num) (by linarith)
  unfold segConst
  apply div_nonneg (by positivity) (by linarith)

/-- **Kaufman bound on a segment.**  Points whose first coordinates lie within `Rg ≤ 2` of
each other and are spread relative to the segment, `#{y : |y0-x0| < t} ≤ Ce (t/Rg)^v #S`
for `t ≥ t₀ = 2ρ/w`: then `μ ≤ Ce (t₀/Rg)^σ (1 + Cs segConst) #union`. -/
theorem tube_kaufman_seg {S : Finset Plane} {A : Plane → Finset Plane} {μ : ℕ}
    {ρ w σ v Cs Ce Rg : ℝ} (hρ : 0 < ρ) (hw : 0 < w) (htR : 2 * ρ / w ≤ Rg) (hRg2 : Rg ≤ 2)
    (hσ : 0 ≤ σ) (hvσ : σ < v) (hCs : 0 ≤ Cs) (hCe : 0 ≤ Ce)
    (hS : S.Nonempty) (hμ : 0 < μ)
    (hcard : ∀ x ∈ S, (A x).card = μ)
    (hinc : ∀ x ∈ S, ∀ l ∈ A x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)
    (hslope : ∀ x ∈ S, ∀ (a r : ℝ), ρ ≤ r →
      (((A x).filter (fun l => |l 0 - a| ≤ r)).card : ℝ) ≤ Cs * (r / w) ^ σ * μ)
    (hseg : ∀ x ∈ S, ∀ y ∈ S, |y 0 - x 0| ≤ Rg)
    (hspread : ∀ x ∈ S, ∀ t : ℝ, 2 * ρ / w ≤ t →
      ((S.filter (fun y => |y 0 - x 0| < t)).card : ℝ) ≤ Ce * (t / Rg) ^ v * S.card) :
    (μ : ℝ) ≤ (Ce * (2 * ρ / w / Rg) ^ σ * (1 + Cs * segConst σ v)) *
      ((S.biUnion A).card : ℝ) := by
  classical
  set t₀ := 2 * ρ / w with ht₀def
  have ht₀ : 0 < t₀ := by positivity
  have hRg : 0 < Rg := lt_of_lt_of_le ht₀ htR
  set Ce' := Ce / Rg ^ v with hCe'
  have hCe'0 : 0 ≤ Ce' := by positivity
  have hspread' : ∀ x ∈ S, ∀ t : ℝ, t₀ ≤ t →
      ((S.filter (fun y => |y 0 - x 0| < t)).card : ℝ) ≤ Ce' * t ^ v * S.card := by
    intro x hx t ht
    have h := hspread x hx t ht
    have ht0 : 0 ≤ t := le_trans ht₀.le ht
    have he : Ce * (t / Rg) ^ v = Ce' * t ^ v := by
      rw [hCe', Real.div_rpow ht0 hRg.le]; ring
    calc _ ≤ Ce * (t / Rg) ^ v * S.card := h
      _ = Ce' * t ^ v * S.card := by rw [he]
  have hratio : t₀ / Rg ≤ 1 := by rw [div_le_one hRg]; exact htR
  have hfar_eq : Ce' * t₀ ^ σ * ((2 : ℝ) ^ v * (2 * Rg) ^ (v - σ) /
      ((2 : ℝ) ^ (v - σ) - 1)) = Ce * (t₀ / Rg) ^ σ * segConst σ v := by
    have e1 : (2 : ℝ) ^ (2 * v - σ) = (2 : ℝ) ^ v * (2 : ℝ) ^ (v - σ) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have e2 : Rg ^ v = Rg ^ σ * Rg ^ (v - σ) := by
      rw [← Real.rpow_add hRg]; congr 1; ring
    have hq : (2 : ℝ) ^ (v - σ) - 1 ≠ 0 := by
      have := Real.one_lt_rpow (show (1 : ℝ) < 2 by norm_num) (show 0 < v - σ by linarith)
      linarith
    have hRs : Rg ^ σ ≠ 0 := (Real.rpow_pos_of_pos hRg σ).ne'
    have hRvs : Rg ^ (v - σ) ≠ 0 := (Real.rpow_pos_of_pos hRg _).ne'
    rw [hCe', segConst, e1, e2, Real.div_rpow ht₀.le hRg.le, Real.mul_rpow (by norm_num) hRg.le]
    field_simp
  have hnear_le : Ce' * t₀ ^ v ≤ Ce * (t₀ / Rg) ^ σ := by
    have h1 : Ce' * t₀ ^ v = Ce * (t₀ / Rg) ^ v := by
      rw [hCe', Real.div_rpow ht₀.le hRg.le]; ring
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ hCe
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hratio hvσ.le
  -- row bound
  have hrow : ∀ x ∈ S, ∑ y ∈ S, (((A x) ∩ (A y)).card : ℝ) ≤
      μ * S.card * (Ce * (t₀ / Rg) ^ σ * (1 + Cs * segConst σ v)) := by
    intro x hx
    have hμx : ((A x).card : ℝ) = μ := by exact_mod_cast hcard x hx
    rw [← sum_filter_add_sum_filter_not S (fun y => t₀ ≤ |y 0 - x 0|)]
    have hfar : ∑ y ∈ S.filter (fun y => t₀ ≤ |y 0 - x 0|), (((A x) ∩ (A y)).card : ℝ) ≤
        Cs * μ * (Ce * (t₀ / Rg) ^ σ * segConst σ v * S.card) := by
      calc ∑ y ∈ S.filter (fun y => t₀ ≤ |y 0 - x 0|), (((A x) ∩ (A y)).card : ℝ)
          ≤ ∑ y ∈ S.filter (fun y => t₀ ≤ |y 0 - x 0|), Cs * μ * (t₀ / |y 0 - x 0|) ^ σ := by
            apply sum_le_sum
            intro y hy
            obtain ⟨hyS, hyt⟩ := mem_filter.mp hy
            have hpos : 0 < |y 0 - x 0| := lt_of_lt_of_le ht₀ hyt
            have hxy : x 0 ≠ y 0 := by
              intro h
              rw [h, sub_self, abs_zero] at hpos
              exact lt_irrefl 0 hpos
            have hfar2 : |x 0 - y 0| ≤ 2 := by
              rw [abs_sub_comm]; exact (hseg x hx y hyS).trans hRg2
            have h := pair_card_le (μ := μ) (A := A) hρ hw (hinc x hx) (hinc y hyS)
              (hslope x hx) hxy hfar2
            have heq : 2 * ρ / (w * |x 0 - y 0|) = t₀ / |y 0 - x 0| := by
              rw [ht₀def, abs_sub_comm]; field_simp
            rw [heq] at h
            linarith
        _ = Cs * μ * ∑ y ∈ S.filter (fun y => t₀ ≤ |y 0 - x 0|), (t₀ / |y 0 - x 0|) ^ σ := by
            rw [mul_sum]
        _ ≤ Cs * μ * (Ce' * S.card * t₀ ^ σ *
            ((2 : ℝ) ^ v * (2 * Rg) ^ (v - σ) / ((2 : ℝ) ^ (v - σ) - 1))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact dyadic_sum_le_range ht₀ htR hσ hvσ hCe'0 (fun y hy => hseg x hx y hy)
              (hspread' x hx)
        _ = Cs * μ * ((Ce' * t₀ ^ σ *
            ((2 : ℝ) ^ v * (2 * Rg) ^ (v - σ) / ((2 : ℝ) ^ (v - σ) - 1))) * S.card) := by ring
        _ = Cs * μ * (Ce * (t₀ / Rg) ^ σ * segConst σ v * S.card) := by rw [hfar_eq]
    have hnear : ∑ y ∈ S.filter (fun y => ¬ t₀ ≤ |y 0 - x 0|), (((A x) ∩ (A y)).card : ℝ) ≤
        μ * (Ce * (t₀ / Rg) ^ σ * S.card) := by
      calc ∑ y ∈ S.filter (fun y => ¬ t₀ ≤ |y 0 - x 0|), (((A x) ∩ (A y)).card : ℝ)
          ≤ ∑ y ∈ S.filter (fun y => ¬ t₀ ≤ |y 0 - x 0|), (μ : ℝ) := by
            apply sum_le_sum
            intro y _
            rw [← hμx]
            exact_mod_cast card_le_card inter_subset_left
        _ = ((S.filter (fun y => ¬ t₀ ≤ |y 0 - x 0|)).card : ℝ) * μ := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (Ce' * t₀ ^ v * S.card) * μ := by
            apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
            have hsub : S.filter (fun y => ¬ t₀ ≤ |y 0 - x 0|) =
                S.filter (fun y => |y 0 - x 0| < t₀) := by
              ext y; simp only [mem_filter, not_le]
            rw [hsub]
            exact hspread' x hx t₀ le_rfl
        _ ≤ (Ce * (t₀ / Rg) ^ σ * S.card) * μ := by
            apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_right hnear_le (Nat.cast_nonneg _)
        _ = μ * (Ce * (t₀ / Rg) ^ σ * S.card) := by ring
    calc _ ≤ Cs * μ * (Ce * (t₀ / Rg) ^ σ * segConst σ v * S.card) +
          μ * (Ce * (t₀ / Rg) ^ σ * S.card) := add_le_add hfar hnear
      _ = μ * S.card * (Ce * (t₀ / Rg) ^ σ * (1 + Cs * segConst σ v)) := by ring
  -- Cauchy–Schwarz
  set K := Ce * (t₀ / Rg) ^ σ * (1 + Cs * segConst σ v) with hK
  have hcs := Submission.Lib.BR3Incidence.incidence_cauchy S A
  have hsum : ∑ x ∈ S, ((A x).card : ℝ) = S.card * μ := by
    rw [sum_congr rfl (fun x hx => by rw [hcard x hx]), sum_const, nsmul_eq_mul]
  have henergy : ∑ x ∈ S, ∑ y ∈ S, (((A x) ∩ (A y)).card : ℝ) ≤ S.card * (μ * S.card * K) := by
    calc ∑ x ∈ S, ∑ y ∈ S, (((A x) ∩ (A y)).card : ℝ) ≤ ∑ x ∈ S, (μ * S.card * K) :=
          sum_le_sum (fun x hx => hrow x hx)
      _ = S.card * (μ * S.card * K) := by rw [sum_const, nsmul_eq_mul]
  rw [hsum] at hcs
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
  have hμpos : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hU : (0 : ℝ) ≤ (S.biUnion A).card := Nat.cast_nonneg _
  have h1 : ((S.card : ℝ) * μ) ^ 2 ≤ (S.biUnion A).card * (S.card * (μ * S.card * K)) :=
    hcs.trans (mul_le_mul_of_nonneg_left henergy hU)
  have h2 : ((S.card : ℝ) * μ) ^ 2 = (S.card * μ * S.card) * μ := by ring
  have h3 : ((S.biUnion A).card : ℝ) * (S.card * (μ * S.card * K)) =
      (S.card * μ * S.card) * (K * (S.biUnion A).card) := by ring
  rw [h2, h3] at h1
  exact le_of_mul_le_mul_left h1 (by positivity)

end Submission.Lib.BR3CoarseKaufman.Kaufman

namespace Submission.Lib.BR3CoarseKaufman.Kaufman

open scoped BigOperators
open Finset
open Submission.Lib.BR3Incidence (Plane)

/-- **Two-ends segment.**  Among the windows `|y0 - x0| < t₀ 2^i` around points of `S`, one of
maximal density `#window / (t₀ 2^i)^v` carries at least `(t/8)^v` of `S` and is spread at
exponent `v` relative to its own length `t`. -/
theorem two_ends_segment {S : Finset Plane} {t₀ v : ℝ} (hS : S.Nonempty)
    (hbox : ∀ x ∈ S, |x 0| ≤ 1) (ht₀ : 0 < t₀) (ht₀1 : t₀ ≤ 1) (hv : 0 ≤ v) :
    ∃ x₀ ∈ S, ∃ t : ℝ, t₀ ≤ t ∧ t ≤ 8 ∧
      (t / 8) ^ v * S.card ≤ ((S.filter (fun y => |y 0 - x₀ 0| < t)).card : ℝ) ∧
      ∀ x ∈ S.filter (fun y => |y 0 - x₀ 0| < t), ∀ t' : ℝ, t₀ ≤ t' →
        (((S.filter (fun y => |y 0 - x₀ 0| < t)).filter (fun y => |y 0 - x 0| < t')).card : ℝ) ≤
          4 ^ v * (t' / t) ^ v * (S.filter (fun y => |y 0 - x₀ 0| < t)).card := by
  classical
  have hex : ∃ i : ℕ, 4 ≤ t₀ * 2 ^ i := by
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (4 / t₀) (show (1 : ℝ) < 2 by norm_num)
    refine ⟨i, ?_⟩
    rw [div_lt_iff₀ ht₀] at hi
    linarith
  set I := Nat.find hex with hIdef
  have hI4 : 4 ≤ t₀ * 2 ^ I := Nat.find_spec hex
  have hI8 : t₀ * 2 ^ I ≤ 8 := by
    rcases Nat.eq_zero_or_pos I with h0 | hpos
    · rw [h0] at hI4; simp at hI4; linarith
    · have := Nat.find_min hex (show I - 1 < I by omega)
      push Not at this
      have h2 : (2 : ℝ) ^ I = 2 * 2 ^ (I - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [h2]
      linarith
  let win : Plane → ℝ → Finset Plane := fun x t => S.filter (fun y => |y 0 - x 0| < t)
  have hwin : ∀ x t, win x t = S.filter (fun y => |y 0 - x 0| < t) := fun _ _ => rfl
  set ratio : Plane × ℕ → ℝ := fun p => ((win p.1 (t₀ * 2 ^ p.2)).card : ℝ) / (t₀ * 2 ^ p.2) ^ v
    with hratio
  obtain ⟨x₁, hx₁⟩ := hS
  obtain ⟨⟨x₀, i₀⟩, hmem, hmax⟩ := exists_max_image (S ×ˢ range (I + 1)) ratio
    ⟨(x₁, I), mem_product.mpr ⟨hx₁, mem_range.mpr (Nat.lt_succ_self I)⟩⟩
  obtain ⟨hx₀, hi₀⟩ := mem_product.mp hmem
  rw [mem_range] at hi₀
  set t := t₀ * 2 ^ i₀ with htdef
  have ht : 0 < t := by positivity
  have htv : 0 < t ^ v := Real.rpow_pos_of_pos ht v
  have ht₀t : t₀ ≤ t := by
    have : (1 : ℝ) ≤ 2 ^ i₀ := one_le_pow₀ (by norm_num)
    nlinarith
  have ht8 : t ≤ 8 := by
    have : (2 : ℝ) ^ i₀ ≤ 2 ^ I := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  -- the window of all of `S`
  have hall : ∀ x ∈ S, win x (t₀ * 2 ^ I) = S := by
    intro x hx
    rw [hwin]
    ext y
    simp only [mem_filter, and_iff_left_iff_imp]
    intro hy
    have := abs_sub (y 0) (x 0)
    have h1 := hbox y hy
    have h2 := hbox x hx
    linarith
  have hcardwin : ((win x₀ t).card : ℝ) = ratio (x₀, i₀) * t ^ v := by
    show ((win x₀ t).card : ℝ) = ((win x₀ t).card : ℝ) / t ^ v * t ^ v
    rw [div_mul_cancel₀ _ htv.ne']
  refine ⟨x₀, hx₀, t, ht₀t, ht8, ?_, ?_⟩
  · -- the share
    have h := hmax (x₀, I) (mem_product.mpr ⟨hx₀, mem_range.mpr (Nat.lt_succ_self I)⟩)
    simp only [hratio] at h
    rw [hall x₀ hx₀] at h
    have hTI : 0 < (t₀ * 2 ^ I) ^ v := Real.rpow_pos_of_pos (by positivity) v
    change ((win x₀ t).card : ℝ) ≥ _
    rw [hcardwin]
    calc (t / 8) ^ v * S.card ≤ (t / (t₀ * 2 ^ I)) ^ v * S.card := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          apply Real.rpow_le_rpow (by positivity) _ hv
          exact div_le_div_of_nonneg_left ht.le (by positivity) hI8
      _ = (S.card : ℝ) / (t₀ * 2 ^ I) ^ v * t ^ v := by
          rw [Real.div_rpow ht.le (by positivity)]; ring
      _ ≤ ratio (x₀, i₀) * t ^ v := mul_le_mul_of_nonneg_right h htv.le
  · -- the spread inside the window
    intro x hx t' ht'
    have hxS : x ∈ S := (mem_filter.mp hx).1
    have ht'0 : 0 < t' := lt_of_lt_of_le ht₀ ht'
    have ht't : 0 ≤ t' / t := div_nonneg ht'0.le ht.le
    have hsub : ∀ u : ℝ, (win x₀ t).filter (fun y => |y 0 - x 0| < t') ⊆ win x u ∨ u < t' →
        True := fun _ _ => trivial
    have hW0 : (0 : ℝ) ≤ (win x₀ t).card := Nat.cast_nonneg _
    by_cases hbig : t₀ * 2 ^ I < t'
    · -- large `t'`
      have hfac : (1 : ℝ) ≤ 4 ^ v * (t' / t) ^ v := by
        rw [← Real.mul_rpow (by norm_num) ht't]
        apply Real.one_le_rpow _ hv
        have : 4 ≤ t' := le_trans hI4 hbig.le
        rw [mul_div_assoc', le_div_iff₀ ht]
        linarith
      calc (((win x₀ t).filter (fun y => |y 0 - x 0| < t')).card : ℝ) ≤ (win x₀ t).card := by
            exact_mod_cast card_le_card (filter_subset _ _)
        _ = 1 * (win x₀ t).card := (one_mul _).symm
        _ ≤ 4 ^ v * (t' / t) ^ v * (win x₀ t).card := mul_le_mul_of_nonneg_right hfac hW0
    · push Not at hbig
      -- the least dyadic scale above `t'`
      have hex' : ∃ j : ℕ, t' ≤ t₀ * 2 ^ j := ⟨I, hbig⟩
      set j := Nat.find hex' with hjdef
      have hj1 : t' ≤ t₀ * 2 ^ j := Nat.find_spec hex'
      have hjI : j ≤ I := Nat.find_min' hex' hbig
      have hj2 : t₀ * 2 ^ j ≤ 2 * t' := by
        rcases Nat.eq_zero_or_pos j with h0 | hpos
        · rw [h0]; simp; linarith
        · have := Nat.find_min hex' (show j - 1 < j by omega)
          push Not at this
          have h2 : (2 : ℝ) ^ j = 2 * 2 ^ (j - 1) := by
            rw [← pow_succ']; congr 1; omega
          rw [h2]
          linarith
      have hrj := hmax (x, j) (mem_product.mpr ⟨hxS, mem_range.mpr (by omega)⟩)
      simp only [hratio] at hrj
      have hTj : 0 < (t₀ * 2 ^ j) ^ v := Real.rpow_pos_of_pos (by positivity) v
      have hcount : ((win x (t₀ * 2 ^ j)).card : ℝ) ≤ ratio (x₀, i₀) * (t₀ * 2 ^ j) ^ v := by
        rwa [div_le_iff₀ hTj] at hrj
      calc (((win x₀ t).filter (fun y => |y 0 - x 0| < t')).card : ℝ)
          ≤ ((win x (t₀ * 2 ^ j)).card : ℝ) := by
            apply Nat.cast_le.mpr
            apply card_le_card
            intro y hy
            obtain ⟨hyw, hyt⟩ := mem_filter.mp hy
            exact mem_filter.mpr ⟨(mem_filter.mp hyw).1, lt_of_lt_of_le hyt hj1⟩
        _ ≤ ratio (x₀, i₀) * (t₀ * 2 ^ j) ^ v := hcount
        _ = (win x₀ t).card * ((t₀ * 2 ^ j) / t) ^ v := by
            rw [hcardwin, Real.div_rpow (by positivity) ht.le]; field_simp
        _ ≤ (win x₀ t).card * ((2 * t') / t) ^ v := by
            apply mul_le_mul_of_nonneg_left _ hW0
            apply Real.rpow_le_rpow (by positivity) _ hv
            exact div_le_div_of_nonneg_right hj2 ht.le
        _ = 2 ^ v * (t' / t) ^ v * (win x₀ t).card := by
            rw [mul_div_assoc, Real.mul_rpow (by norm_num) ht't]; ring
        _ ≤ 4 ^ v * (t' / t) ^ v * (win x₀ t).card := by
            apply mul_le_mul_of_nonneg_right _ hW0
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg ht't v)
            exact Real.rpow_le_rpow (by norm_num) (by norm_num) hv

end Submission.Lib.BR3CoarseKaufman.Kaufman

namespace Submission.Lib.BR3CoarseKaufman.Kaufman

open scoped BigOperators
open Finset
open Submission.Lib.BR3Incidence (Plane)

/-- **Every tube: a two-ends segment and its Kaufman bound.**  There are a centre `x₀ ∈ S`
and a length `t ∈ [t₀, 8]` (`t₀ = 2ρ/w ≤ 1`) such that the segment `|y0 - x₀0| < t` holds at
least `(t/8)^v` of `S`, and the attached lines of its points number at least
`μ (min (2t) 2 / t₀)^σ / (8^v (1 + Cs segConst))`.  Without any spread assumption: a large
`t` is two-endedness along the tube, a small `t` is a localized population of share
`(t/8)^v` in a segment of length `2t`. -/
theorem tube_kaufman_two_ends {S : Finset Plane} {A : Plane → Finset Plane} {μ : ℕ}
    {ρ w σ v Cs : ℝ} (hρ : 0 < ρ) (hw : 0 < w) (hρw : 2 * ρ ≤ w)
    (hσ : 0 ≤ σ) (hvσ : σ < v) (hCs : 0 ≤ Cs)
    (hS : S.Nonempty) (hμ : 0 < μ)
    (hcard : ∀ x ∈ S, (A x).card = μ)
    (hinc : ∀ x ∈ S, ∀ l ∈ A x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)
    (hslope : ∀ x ∈ S, ∀ (a r : ℝ), ρ ≤ r →
      (((A x).filter (fun l => |l 0 - a| ≤ r)).card : ℝ) ≤ Cs * (r / w) ^ σ * μ)
    (hbox : ∀ x ∈ S, |x 0| ≤ 1) :
    ∃ x₀ ∈ S, ∃ t : ℝ, 2 * ρ / w ≤ t ∧ t ≤ 8 ∧
      (t / 8) ^ v * S.card ≤ ((S.filter (fun y => |y 0 - x₀ 0| < t)).card : ℝ) ∧
      (μ : ℝ) ≤ (8 ^ v * (2 * ρ / w / min (2 * t) 2) ^ σ * (1 + Cs * segConst σ v)) *
        (((S.filter (fun y => |y 0 - x₀ 0| < t)).biUnion A).card : ℝ) := by
  classical
  set t₀ := 2 * ρ / w with ht₀def
  have ht₀ : 0 < t₀ := by positivity
  have ht₀1 : t₀ ≤ 1 := by rw [ht₀def, div_le_one hw]; exact hρw
  have hv : 0 ≤ v := le_trans hσ hvσ.le
  obtain ⟨x₀, hx₀, t, ht₀t, ht8, hshare, hspread⟩ := two_ends_segment hS hbox ht₀ ht₀1 hv
  refine ⟨x₀, hx₀, t, ht₀t, ht8, hshare, ?_⟩
  set S' := S.filter (fun y => |y 0 - x₀ 0| < t) with hS'
  have hS'S : S' ⊆ S := filter_subset _ _
  have ht : 0 < t := lt_of_lt_of_le ht₀ ht₀t
  set Rg := min (2 * t) 2 with hRg
  have hRg0 : 0 < Rg := lt_min (by linarith) (by norm_num)
  have hRg2 : Rg ≤ 2 := min_le_right _ _
  have hRgt : Rg ≤ 2 * t := min_le_left _ _
  have htR : t₀ ≤ Rg := le_min (by linarith) (by linarith)
  have hS'ne : S'.Nonempty := mem_filter.mpr ⟨hx₀, by simp; exact ht⟩ |> fun h => ⟨x₀, h⟩
  have hseg : ∀ x ∈ S', ∀ y ∈ S', |y 0 - x 0| ≤ Rg := by
    intro x hx y hy
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    have hbx := hbox x (hS'S hx)
    have hby := hbox y (hS'S hy)
    apply le_min
    · have := abs_sub_le (y 0) (x₀ 0) (x 0)
      rw [abs_sub_comm (x₀ 0)] at this
      linarith
    · have := abs_sub (y 0) (x 0)
      linarith
  have hspread' : ∀ x ∈ S', ∀ t' : ℝ, t₀ ≤ t' →
      ((S'.filter (fun y => |y 0 - x 0| < t')).card : ℝ) ≤ 8 ^ v * (t' / Rg) ^ v * S'.card := by
    intro x hx t' ht'
    have h := hspread x hx t' ht'
    have ht'0 : 0 < t' := lt_of_lt_of_le ht₀ ht'
    have hle : (4 : ℝ) ^ v * (t' / t) ^ v ≤ 8 ^ v * (t' / Rg) ^ v := by
      rw [← Real.mul_rpow (by norm_num) (by positivity), ← Real.mul_rpow (by norm_num)
        (by positivity)]
      apply Real.rpow_le_rpow (by positivity) _ hv
      rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ ht hRg0]
      nlinarith
    calc ((S'.filter (fun y => |y 0 - x 0| < t')).card : ℝ)
        ≤ 4 ^ v * (t' / t) ^ v * S'.card := h
      _ ≤ 8 ^ v * (t' / Rg) ^ v * S'.card :=
          mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
  exact tube_kaufman_seg (S := S') (A := A) (μ := μ) hρ hw htR hRg2 hσ hvσ hCs (by positivity)
    hS'ne hμ (fun x hx => hcard x (hS'S hx)) (fun x hx => hinc x (hS'S hx))
    (fun x hx => hslope x (hS'S hx)) hseg hspread'

end Submission.Lib.BR3CoarseKaufman.Kaufman

namespace Submission.Lib.BR3CoarseKaufman.Kaufman

open scoped BigOperators
open Finset
open Submission.Lib.BR3Incidence (Plane)

/-- Slope nonconcentration at exponent `σ` implies it at any smaller exponent `σ'`
(the slope window larger than `w` is covered by the cardinality bound, `Cs ≥ 1`).  With this,
`tube_kaufman`, `tube_kaufman_seg` and `tube_kaufman_two_ends` apply with any slope exponent
`σ' < v` below the spread exponent `v`: Kaufman at exponent `min(σ, v)`. -/
theorem slope_nc_mono {A : Finset Plane} {ρ w σ σ' Cs μ : ℝ} (hρ : 0 < ρ) (hw : 0 < w)
    (hσ' : 0 ≤ σ') (hσσ' : σ' ≤ σ) (hCs : 1 ≤ Cs) (hcard : (A.card : ℝ) ≤ μ)
    (h : ∀ (a r : ℝ), ρ ≤ r → ((A.filter (fun l => |l 0 - a| ≤ r)).card : ℝ) ≤
      Cs * (r / w) ^ σ * μ) :
    ∀ (a r : ℝ), ρ ≤ r → ((A.filter (fun l => |l 0 - a| ≤ r)).card : ℝ) ≤
      Cs * (r / w) ^ σ' * μ := by
  intro a r hr
  have hμ : 0 ≤ μ := le_trans (Nat.cast_nonneg _) hcard
  have hr0 : 0 < r := lt_of_lt_of_le hρ hr
  by_cases hrw : r ≤ w
  · have hq : 0 ≤ r / w := div_nonneg hr0.le hw.le
    have hq1 : r / w ≤ 1 := by rw [div_le_one hw]; exact hrw
    have hpow : (r / w) ^ σ ≤ (r / w) ^ σ' :=
      Real.rpow_le_rpow_of_exponent_ge' hq hq1 hσ' hσσ'
    calc ((A.filter (fun l => |l 0 - a| ≤ r)).card : ℝ) ≤ Cs * (r / w) ^ σ * μ := h a r hr
      _ ≤ Cs * (r / w) ^ σ' * μ := by
          apply mul_le_mul_of_nonneg_right _ hμ
          exact mul_le_mul_of_nonneg_left hpow (by linarith)
  · push Not at hrw
    have hq : 1 ≤ r / w := by rw [le_div_iff₀ hw]; linarith
    have hpow : 1 ≤ (r / w) ^ σ' := Real.one_le_rpow hq hσ'
    calc ((A.filter (fun l => |l 0 - a| ≤ r)).card : ℝ) ≤ A.card := by
          exact_mod_cast card_le_card (filter_subset _ _)
      _ ≤ μ := hcard
      _ = 1 * 1 * μ := by ring
      _ ≤ Cs * (r / w) ^ σ' * μ := by
          apply mul_le_mul_of_nonneg_right _ hμ
          exact mul_le_mul hCs hpow zero_le_one (by linarith)

end Submission.Lib.BR3CoarseKaufman.Kaufman

namespace Submission.Lib.BR3CoarseKaufman.Kaufman

open scoped BigOperators
open Finset
open Submission.Lib.BR3Incidence (Plane)

/-- **Near/far Kaufman bound in a tube (no two-endedness).**  If every point has at most `Ψ`
points of `S` within first-coordinate distance `R` (`2ρ/w ≤ R`), then
`#S μ ≤ (Ψ + Cs (2ρ/(wR))^σ #S) #union`: near pairs share at most `μ` lines, far pairs at most
`Cs (2ρ/(wR))^σ μ`.  The near count `Ψ` is a property of the point set in `w × R`
parallelograms, not of the tube's own distribution. -/
theorem tube_kaufman_nearfar {S : Finset Plane} {A : Plane → Finset Plane} {μ : ℕ}
    {ρ w σ Cs Ψ R : ℝ} (hρ : 0 < ρ) (hw : 0 < w) (hRt : 2 * ρ / w ≤ R)
    (hσ : 0 ≤ σ) (hCs : 0 ≤ Cs)
    (hcard : ∀ x ∈ S, (A x).card = μ)
    (hinc : ∀ x ∈ S, ∀ l ∈ A x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)
    (hslope : ∀ x ∈ S, ∀ (a r : ℝ), ρ ≤ r →
      (((A x).filter (fun l => |l 0 - a| ≤ r)).card : ℝ) ≤ Cs * (r / w) ^ σ * μ)
    (hbox : ∀ x ∈ S, |x 0| ≤ 1)
    (hnear : ∀ x ∈ S, ((S.filter (fun y => |y 0 - x 0| < R)).card : ℝ) ≤ Ψ) :
    (S.card : ℝ) * μ ≤ (Ψ + Cs * (2 * ρ / w / R) ^ σ * S.card) * ((S.biUnion A).card : ℝ) := by
  classical
  set t₀ := 2 * ρ / w with ht₀def
  have ht₀ : 0 < t₀ := by positivity
  have hR : 0 < R := lt_of_lt_of_le ht₀ hRt
  set K := Cs * (t₀ / R) ^ σ with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hrow : ∀ x ∈ S, ∑ y ∈ S, (((A x) ∩ (A y)).card : ℝ) ≤ μ * (Ψ + K * S.card) := by
    intro x hx
    have hμx : ((A x).card : ℝ) = μ := by exact_mod_cast hcard x hx
    rw [← sum_filter_add_sum_filter_not S (fun y => R ≤ |y 0 - x 0|)]
    have hfar : ∑ y ∈ S.filter (fun y => R ≤ |y 0 - x 0|), (((A x) ∩ (A y)).card : ℝ) ≤
        μ * (K * S.card) := by
      calc ∑ y ∈ S.filter (fun y => R ≤ |y 0 - x 0|), (((A x) ∩ (A y)).card : ℝ)
          ≤ ∑ y ∈ S.filter (fun y => R ≤ |y 0 - x 0|), K * μ := by
            apply sum_le_sum
            intro y hy
            obtain ⟨hyS, hyR⟩ := mem_filter.mp hy
            have hpos : 0 < |y 0 - x 0| := lt_of_lt_of_le hR hyR
            have hxy : x 0 ≠ y 0 := by
              intro h
              rw [h, sub_self, abs_zero] at hpos
              exact lt_irrefl 0 hpos
            have hfar2 : |x 0 - y 0| ≤ 2 := by
              rw [abs_sub_comm]
              have := abs_sub (y 0) (x 0)
              linarith [hbox y hyS, hbox x hx]
            have h := pair_card_le (μ := μ) (A := A) hρ hw (hinc x hx) (hinc y hyS)
              (hslope x hx) hxy hfar2
            have heq : 2 * ρ / (w * |x 0 - y 0|) = t₀ / |y 0 - x 0| := by
              rw [ht₀def, abs_sub_comm]; field_simp
            rw [heq] at h
            have hmono : (t₀ / |y 0 - x 0|) ^ σ ≤ (t₀ / R) ^ σ := by
              apply Real.rpow_le_rpow (by positivity) _ hσ
              exact div_le_div_of_nonneg_left ht₀.le hR hyR
            calc (((A x) ∩ (A y)).card : ℝ) ≤ Cs * (t₀ / |y 0 - x 0|) ^ σ * μ := h
              _ ≤ Cs * (t₀ / R) ^ σ * μ := by
                  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
                  exact mul_le_mul_of_nonneg_left hmono hCs
        _ = ((S.filter (fun y => R ≤ |y 0 - x 0|)).card : ℝ) * (K * μ) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (S.card : ℝ) * (K * μ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast card_le_card (filter_subset _ _)
        _ = μ * (K * S.card) := by ring
    have hnear' : ∑ y ∈ S.filter (fun y => ¬ R ≤ |y 0 - x 0|), (((A x) ∩ (A y)).card : ℝ) ≤
        μ * Ψ := by
      calc ∑ y ∈ S.filter (fun y => ¬ R ≤ |y 0 - x 0|), (((A x) ∩ (A y)).card : ℝ)
          ≤ ∑ y ∈ S.filter (fun y => ¬ R ≤ |y 0 - x 0|), (μ : ℝ) := by
            apply sum_le_sum
            intro y _
            rw [← hμx]
            exact_mod_cast card_le_card inter_subset_left
        _ = ((S.filter (fun y => ¬ R ≤ |y 0 - x 0|)).card : ℝ) * μ := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ Ψ * μ := by
            apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
            have hsub : S.filter (fun y => ¬ R ≤ |y 0 - x 0|) =
                S.filter (fun y => |y 0 - x 0| < R) := by
              ext y; simp only [mem_filter, not_le]
            rw [hsub]
            exact hnear x hx
        _ = μ * Ψ := by ring
    calc _ ≤ μ * (K * S.card) + μ * Ψ := add_le_add hfar hnear'
      _ = μ * (Ψ + K * S.card) := by ring
  have hcs := Submission.Lib.BR3Incidence.incidence_cauchy S A
  have hsum : ∑ x ∈ S, ((A x).card : ℝ) = S.card * μ := by
    rw [sum_congr rfl (fun x hx => by rw [hcard x hx]), sum_const, nsmul_eq_mul]
  have henergy : ∑ x ∈ S, ∑ y ∈ S, (((A x) ∩ (A y)).card : ℝ) ≤
      S.card * (μ * (Ψ + K * S.card)) := by
    calc ∑ x ∈ S, ∑ y ∈ S, (((A x) ∩ (A y)).card : ℝ) ≤ ∑ x ∈ S, (μ * (Ψ + K * S.card)) :=
          sum_le_sum (fun x hx => hrow x hx)
      _ = S.card * (μ * (Ψ + K * S.card)) := by rw [sum_const, nsmul_eq_mul]
  rw [hsum] at hcs
  have hU : (0 : ℝ) ≤ (S.biUnion A).card := Nat.cast_nonneg _
  have h1 : ((S.card : ℝ) * μ) ^ 2 ≤ (S.biUnion A).card * (S.card * (μ * (Ψ + K * S.card))) :=
    hcs.trans (mul_le_mul_of_nonneg_left henergy hU)
  by_cases hSμ : (S.card : ℝ) * μ = 0
  · rw [hSμ]
    by_cases hS : S.Nonempty
    · obtain ⟨x, hx⟩ := hS
      have h0 : (0 : ℝ) ≤ ((S.filter (fun y => |y 0 - x 0| < R)).card : ℝ) := Nat.cast_nonneg _
      have hΨ0 : 0 ≤ Ψ := le_trans h0 (hnear x hx)
      positivity
    · rw [not_nonempty_iff_eq_empty.mp hS]
      simp
  · have hpos : 0 < (S.card : ℝ) * μ := lt_of_le_of_ne (by positivity) (Ne.symm hSμ)
    have h2 : ((S.card : ℝ) * μ) ^ 2 = ((S.card : ℝ) * μ) * ((S.card : ℝ) * μ) := by ring
    have h3 : ((S.biUnion A).card : ℝ) * (S.card * (μ * (Ψ + K * S.card))) =
        ((S.card : ℝ) * μ) * ((Ψ + K * S.card) * (S.biUnion A).card) := by ring
    rw [h2, h3] at h1
    have := le_of_mul_le_mul_left h1 hpos
    simpa [hKdef] using this

end Submission.Lib.BR3CoarseKaufman.Kaufman
