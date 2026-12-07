import Mathlib
import Submission.Obl.br3_isotropic_grid_projections.Counting

/-!
# Elementary helpers for the ABC model of o124

Floor shifts, enumeration of a finite set by natural numbers, and the
geometry of coordinate cells and strips. All own code (x0454).
-/

set_option linter.unusedVariables false

namespace Submission.Obl.br3_rw_two_scale_projection_exclusion

open Finset

/-- Shifting before or after rounding changes the integer part by at most one. -/
theorem floor_sub_mem_pair (t c : ℝ) :
    ⌊t - c⌋ = ⌊(⌊t⌋ : ℝ) - c⌋ ∨ ⌊t - c⌋ = ⌊(⌊t⌋ : ℝ) - c⌋ + 1 := by
  have h1 : ⌊(⌊t⌋ : ℝ) - c⌋ ≤ ⌊t - c⌋ := Int.floor_mono (by linarith [Int.floor_le t])
  have h2 : ⌊t - c⌋ ≤ ⌊(⌊t⌋ : ℝ) - c⌋ + 1 := by
    rw [← Int.floor_add_one]
    exact Int.floor_mono (by linarith [Int.lt_floor_add_one t])
  omega

/-- A shifted rounding takes at most twice as many values as the rounding itself. -/
theorem card_image_floor_sub_le {X : Type*} (S : Finset X) (f : X → ℝ) (c : ℝ) :
    ((S.image (fun x => ⌊f x - c⌋)).card : ℝ) ≤ 2 * (S.image (fun x => ⌊f x⌋)).card := by
  classical
  apply Submission.Obl.br3_isotropic_grid_projections.image_card_le_of_fibers
  intro m
  have hsub : (S.filter (fun x => ⌊f x⌋ = m)).image (fun x => ⌊f x - c⌋) ⊆
      {⌊(m : ℝ) - c⌋, ⌊(m : ℝ) - c⌋ + 1} := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
    have hxm := (mem_filter.mp hx).2
    rcases floor_sub_mem_pair (f x) c with h | h
    · rw [h, hxm]; simp
    · rw [h, hxm]; simp
  calc (((S.filter (fun x => ⌊f x⌋ = m)).image (fun x => ⌊f x - c⌋)).card : ℝ)
      ≤ (({⌊(m : ℝ) - c⌋, ⌊(m : ℝ) - c⌋ + 1} : Finset ℤ).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ 2 := by exact_mod_cast card_le_two

/-- The reverse comparison of a rounding and a shifted rounding. -/
theorem card_image_floor_le_of_sub {X : Type*} (S : Finset X) (f : X → ℝ) (c : ℝ) :
    ((S.image (fun x => ⌊f x⌋)).card : ℝ) ≤ 2 * (S.image (fun x => ⌊f x - c⌋)).card := by
  have h := card_image_floor_sub_le S (fun x => f x - c) (-c)
  simpa only [sub_neg_eq_add, sub_add_cancel] using h

/-- Every finite set admits an injective labelling by natural numbers. -/
theorem exists_injOn_nat {α : Type*} (Y : Finset α) : ∃ idx : α → ℕ, Set.InjOn idx Y := by
  classical
  refine ⟨fun y => if h : y ∈ Y then (Y.equivFin ⟨y, h⟩ : ℕ) else 0, ?_⟩
  intro y hy y' hy' hyy
  have hy1 : y ∈ Y := mem_coe.mp hy
  have hy2 : y' ∈ Y := mem_coe.mp hy'
  simp only [hy1, hy2, ↓reduceDIte] at hyy
  have := Y.equivFin.injective (Fin.ext hyy)
  exact congrArg Subtype.val this

/-- Two reals with the same integer part at mesh `r` are closer than `r`. -/
theorem abs_sub_lt_of_floor_div_eq {x y r : ℝ} (hr : 0 < r) (h : ⌊x / r⌋ = ⌊y / r⌋) :
    |x - y| < r := by
  have h1 := Int.floor_le (x / r)
  have h2 := Int.lt_floor_add_one (x / r)
  have h3 := Int.floor_le (y / r)
  have h4 := Int.lt_floor_add_one (y / r)
  rw [h] at h1 h2
  have h5 : |x / r - y / r| < 1 := by rw [abs_lt]; constructor <;> linarith
  rw [← sub_div, abs_div, abs_of_pos hr, div_lt_one hr] at h5
  exact h5

/-- The integer part at mesh `r` locates a real in its mesh interval. -/
theorem mem_Ico_of_floor_div_eq {u r : ℝ} {s : ℤ} (hr : 0 < r) (h : ⌊u / r⌋ = s) :
    (s : ℝ) * r ≤ u ∧ u < ((s : ℝ) + 1) * r := by
  have h1 := Int.floor_le (u / r)
  have h2 := Int.lt_floor_add_one (u / r)
  rw [h] at h1 h2
  constructor
  · have := (le_div_iff₀ hr).mp h1
    linarith
  · have := (div_lt_iff₀ hr).mp h2
    linarith

/-- Integer part at mesh `r` from bounds. -/
theorem floor_div_mem_Icc {u r : ℝ} {lo hi : ℤ} (hr : 0 < r)
    (hlo : (lo : ℝ) * r ≤ u) (hhi : u < ((hi : ℝ) + 1) * r) :
    ⌊u / r⌋ ∈ Icc lo hi := by
  rw [mem_Icc]
  constructor
  · apply Int.le_floor.mpr
    rw [le_div_iff₀ hr]
    exact hlo
  · have : u / r < (hi : ℝ) + 1 := (div_lt_iff₀ hr).mpr hhi
    have h2 := Int.floor_le (u / r)
    have h3 : ((⌊u / r⌋ : ℤ) : ℝ) < (hi : ℝ) + 1 := lt_of_le_of_lt h2 this
    exact_mod_cast (Int.lt_add_one_iff.mp (by exact_mod_cast h3))

/-- A point in the coordinate cell of a point of the strip `s` lies in the fat strip. -/
theorem tr_bounds_of_same_cell {r w0 : ℝ} {s : ℤ} {x y : EuclideanSpace ℝ (Fin 2)}
    (hr : 0 < r) (hw0 : w0 ∈ Set.Icc (0:ℝ) 1)
    (hy : ⌊(y 1 - w0 * y 0) / r⌋ = s)
    (hxy : (fun j : Fin 2 => ⌊x j / r⌋) = (fun j : Fin 2 => ⌊y j / r⌋)) :
    ((s:ℝ) - 2) * r < x 1 - w0 * x 0 ∧ x 1 - w0 * x 0 < ((s:ℝ) + 3) * r := by
  have h0 : |x 0 - y 0| < r := abs_sub_lt_of_floor_div_eq hr (congrFun hxy 0)
  have h1 : |x 1 - y 1| < r := abs_sub_lt_of_floor_div_eq hr (congrFun hxy 1)
  obtain ⟨hs1, hs2⟩ := mem_Ico_of_floor_div_eq hr hy
  have hw : |w0 * (x 0 - y 0)| < r := by
    rw [abs_mul, abs_of_nonneg hw0.1]
    calc w0 * |x 0 - y 0| ≤ 1 * |x 0 - y 0| := mul_le_mul_of_nonneg_right hw0.2 (abs_nonneg _)
      _ < r := by linarith
  rw [abs_lt] at h0 h1 hw
  have e1 : w0 * (x 0 - y 0) = w0 * x 0 - w0 * y 0 := by ring
  have e2 : ((s:ℝ) - 2) * r = (s:ℝ) * r - 2 * r := by ring
  have e3 : ((s:ℝ) + 3) * r = (s:ℝ) * r + 3 * r := by ring
  have e4 : ((s:ℝ) + 1) * r = (s:ℝ) * r + r := by ring
  constructor <;> linarith

/-- The shifted transverse position of a point of the fat strip. -/
theorem tpos_bounds {r δ u : ℝ} {s : ℤ} (hr : 0 < r) (hδ : δ = r * r)
    (h1 : ((s:ℝ) - 2) * r ≤ u) (h2 : u < ((s:ℝ) + 3) * r) :
    0 ≤ ⌊u / δ - ((s:ℝ) - 2) * r / δ⌋ ∧
      ((⌊u / δ - ((s:ℝ) - 2) * r / δ⌋ : ℤ) : ℝ) * (r / 5) < 1 := by
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have heq : u / δ - ((s:ℝ) - 2) * r / δ = (u - ((s:ℝ) - 2) * r) / δ := by ring
  rw [heq]
  constructor
  · apply Int.floor_nonneg.mpr
    apply div_nonneg _ hδ0.le
    linarith
  · have hlt : (u - ((s:ℝ) - 2) * r) / δ < 5 / r := by
      rw [div_lt_div_iff₀ hδ0 hr, hδ]
      have : u - ((s:ℝ) - 2) * r < 5 * r := by nlinarith
      nlinarith
    have hle := Int.floor_le ((u - ((s:ℝ) - 2) * r) / δ)
    have h5 : ((⌊(u - ((s:ℝ) - 2) * r) / δ⌋ : ℤ) : ℝ) < 5 / r := lt_of_le_of_lt hle hlt
    calc ((⌊(u - ((s:ℝ) - 2) * r) / δ⌋ : ℤ) : ℝ) * (r / 5) < 5 / r * (r / 5) :=
          mul_lt_mul_of_pos_right h5 (by positivity)
      _ = 1 := by field_simp

/-- The rounded ABC value of a pair is within two bins of the actual fine projection. -/
theorem abc_value_mem {r δ w0 wl : ℝ} {s : ℤ} {x y : EuclideanSpace ℝ (Fin 2)}
    (hr : 0 < r) (hδ : δ = r * r)
    (hwl : 0 ≤ w0 - wl) (hwl' : w0 - wl < r)
    (hxy : (fun j : Fin 2 => ⌊x j / r⌋) = (fun j : Fin 2 => ⌊y j / r⌋)) :
    ⌊(((⌊(x 1 - w0 * x 0) / δ - ((s:ℝ) - 2) * r / δ⌋ : ℤ) : ℝ) * (r / 5)
        + (w0 - wl) / (5 * r) * y 0) / (r / 5)⌋ ∈
      Icc (⌊((⌊(x 1 - wl * x 0) / δ⌋ : ℤ) : ℝ) - ((s:ℝ) - 2) * r / δ⌋ - 2)
        (⌊((⌊(x 1 - wl * x 0) / δ⌋ : ℤ) : ℝ) - ((s:ℝ) - 2) * r / δ⌋ + 2) := by
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have h0 : |x 0 - y 0| < r := abs_sub_lt_of_floor_div_eq hr (congrFun hxy 0)
  set c : ℝ := ((s:ℝ) - 2) * r / δ with hc
  set t : ℝ := (x 1 - w0 * x 0) / δ - c with ht
  set P : ℝ := ((⌊t⌋ : ℤ) : ℝ) with hP
  set F : ℝ := ((⌊(x 1 - wl * x 0) / δ⌋ : ℤ) : ℝ) with hF
  have hV : (P * (r / 5) + (w0 - wl) / (5 * r) * y 0) / (r / 5) =
      P + (w0 - wl) * y 0 / δ := by
    rw [hδ]; field_simp
  have hU : (x 1 - wl * x 0) / δ = t + c + (w0 - wl) * x 0 / δ := by
    rw [ht]; ring
  have hPt1 : P ≤ t := Int.floor_le t
  have hPt2 : t < P + 1 := Int.lt_floor_add_one t
  have hF1 : F ≤ (x 1 - wl * x 0) / δ := Int.floor_le _
  have hF2 : (x 1 - wl * x 0) / δ < F + 1 := Int.lt_floor_add_one _
  have hprod : |(w0 - wl) * (y 0 - x 0)| < δ := by
    rw [abs_mul, abs_of_nonneg hwl, abs_sub_comm, hδ]
    rcases hwl.lt_or_eq with hpos | hzero
    · exact mul_lt_mul'' hwl' h0 hwl (abs_nonneg _)
    · rw [← hzero, zero_mul]; positivity
  have hprod' : |(w0 - wl) * (y 0 - x 0) / δ| < 1 := by
    rw [abs_div, abs_of_pos hδ0, div_lt_one hδ0]; exact hprod
  rw [abs_lt] at hprod'
  have hdiff : P + (w0 - wl) * y 0 / δ =
      ((x 1 - wl * x 0) / δ - c) + (P - t) + (w0 - wl) * (y 0 - x 0) / δ := by
    rw [hU]; ring
  rw [hV, mem_Icc]
  constructor
  · have hlow : (F - c) - 2 ≤ P + (w0 - wl) * y 0 / δ := by
      rw [hdiff]; linarith
    have := Int.floor_mono hlow
    rw [Int.floor_sub_ofNat] at this
    exact this
  · have hup : P + (w0 - wl) * y 0 / δ ≤ (F - c) + 2 := by
      rw [hdiff]; linarith
    have := Int.floor_mono hup
    rw [Int.floor_add_ofNat] at this
    exact this

/-- A point of the fat strip near the strip `s` lies in one of nine strips of a
nearby direction. -/
theorem floor_tr_mem_of_near {r w0 wl : ℝ} {s : ℤ} {x y : EuclideanSpace ℝ (Fin 2)}
    (hr : 0 < r) (hr1 : r < 1)
    (hwl : 0 ≤ w0 - wl) (hwl' : w0 - wl < r)
    (hy0 : y 0 ∈ Set.Icc (0:ℝ) 1)
    (hxy : (fun j : Fin 2 => ⌊x j / r⌋) = (fun j : Fin 2 => ⌊y j / r⌋))
    (h1 : ((s:ℝ) - 2) * r < x 1 - w0 * x 0) (h2 : x 1 - w0 * x 0 < ((s:ℝ) + 3) * r) :
    ⌊(x 1 - wl * x 0) / r⌋ ∈ Icc (s - 4) (s + 4) := by
  have h0 : |x 0 - y 0| < r := abs_sub_lt_of_floor_div_eq hr (congrFun hxy 0)
  rw [abs_lt] at h0
  have hx0 : |x 0| < 2 := by
    rw [abs_lt]; constructor <;> linarith [hy0.1, hy0.2]
  have hb : |(w0 - wl) * x 0| < 2 * r := by
    rw [abs_mul, abs_of_nonneg hwl]
    rcases hwl.lt_or_eq with hpos | hzero
    · calc (w0 - wl) * |x 0| < r * 2 := mul_lt_mul'' hwl' hx0 hwl (abs_nonneg _)
        _ = 2 * r := by ring
    · rw [← hzero, zero_mul]; positivity
  rw [abs_lt] at hb
  have e : x 1 - wl * x 0 = (x 1 - w0 * x 0) + (w0 - wl) * x 0 := by ring
  apply floor_div_mem_Icc hr
  · push_cast
    have e2 : ((s:ℝ) - 4) * r = ((s:ℝ) - 2) * r - 2 * r := by ring
    rw [e, e2]; linarith
  · push_cast
    have e2 : ((s:ℝ) + 4 + 1) * r = ((s:ℝ) + 3) * r + 2 * r := by ring
    rw [e, e2]; linarith

end Submission.Obl.br3_rw_two_scale_projection_exclusion
