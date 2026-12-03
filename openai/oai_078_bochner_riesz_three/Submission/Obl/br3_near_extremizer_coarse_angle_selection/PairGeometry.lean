import Mathlib
import Submission.Lib.BR3Transport
import Submission.Lib.BR3RateModel

/-!
# Pair geometry for coarse angle selection

Grid covers of enlarged caps, and the two containments used by the two-copy
estimate: two particles sharing two labels whose directions are separated by
`ρ ^ d` lie in a cap of shape `(a - d, a)`, and all particles of labels that
share a particle with `j` and agree with its direction to depth `t` lie in a
fixed enlargement of one cap of shape `(0, t)` in the frame of `j`.
Written by session x0272 from Mathlib and the accepted lib rectangle lemmas
(`Submission.Lib.BR3Transport`).
-/

namespace Submission.Obl.br3_near_extremizer_coarse_angle_selection

open Finset
open Submission.Lib.BR3Transport
open Submission.Lib.BR3RateModel


/-- An interval of radius `M t` is covered by `M` intervals of radius `t`. -/
lemma exists_grid_index {x t : ℝ} {M : ℕ} (ht : 0 < t) (hM : 0 < M)
    (hx : |x| ≤ M * t) :
    ∃ l : Fin M, |x - (2 * (l : ℝ) + 1 - M) * t| ≤ t := by
  set y : ℝ := (x / t + M) / 2 with hy
  have hxt : |x / t| ≤ M := by
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]; exact hx
  have hy0 : 0 ≤ y := by
    have := neg_abs_le (x / t); rw [hy]; linarith
  have hyM : y ≤ M := by
    have := le_abs_self (x / t); rw [hy]; linarith
  have hx' : x = (2 * y - M) * t := by rw [hy]; field_simp; ring
  by_cases hfl : ⌊y⌋₊ < M
  · refine ⟨⟨⌊y⌋₊, hfl⟩, ?_⟩
    have h1 := Nat.floor_le hy0
    have h2 := Nat.lt_floor_add_one y
    simp only
    rw [abs_le, hx']
    constructor <;> nlinarith
  · push Not at hfl
    have hyM' : y = M := by
      have h1 := Nat.floor_le hy0
      have : (M:ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast hfl
      linarith
    refine ⟨⟨M - 1, by omega⟩, ?_⟩
    simp only
    rw [Nat.cast_sub (by omega : 1 ≤ M), hx', hyM', abs_le, Nat.cast_one]
    constructor <;> nlinarith

/-- A rectangle enlarged by integer factors is covered by a grid of translates. -/
lemma rect_grid_cover {v z r : ℂ} {M₁ M₂ : ℕ} {s t : ℝ} (hr : ‖r‖ = 1)
    (hs : 0 < s) (ht : 0 < t) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hv : InRectangle v z r (M₁ * s) (M₂ * t)) :
    ∃ l : Fin M₁ × Fin M₂, InRectangle v
      (z + Complex.mk ((2 * (l.1 : ℝ) + 1 - M₁) * s) ((2 * (l.2 : ℝ) + 1 - M₂) * t) / r)
      r s t := by
  obtain ⟨l₁, h₁⟩ := exists_grid_index hs hM₁ hv.1
  obtain ⟨l₂, h₂⟩ := exists_grid_index ht hM₂ hv.2
  refine ⟨(l₁, l₂), ?_⟩
  have hr0 : r ≠ 0 := by intro h; simp [h] at hr
  have heq : (v - (z + Complex.mk ((2 * ((l₁, l₂).1 : ℝ) + 1 - M₁) * s)
      ((2 * ((l₁, l₂).2 : ℝ) + 1 - M₂) * t) / r)) * r =
      (v - z) * r - Complex.mk ((2 * (l₁ : ℝ) + 1 - M₁) * s)
        ((2 * (l₂ : ℝ) + 1 - M₂) * t) := by
    field_simp
    ring
  unfold InRectangle
  rw [heq]
  simpa only [Complex.sub_re, Complex.sub_im] using And.intro h₁ h₂

/-- The total mass of a set of particles lying in an integer enlargement
of an admissible cap is at most the number of grid translates times the
cap bound. -/
lemma cap_cover {n : ℕ} {ρ γ L h B A : ℝ} {μ : Fin n → ℝ} {V A₀ : Fin n → ℂ}
    (hcap : CapMassBound ρ γ L μ V A₀ h) (hμ : ∀ i, 0 ≤ μ i) (hρ : 0 < ρ)
    (hB : 0 ≤ B) (hBA : B ≤ A) (hAL : A ≤ L) {R Z W : ℂ} (hR : ‖R‖ = 1)
    {M₁ M₂ M₃ M₄ : ℕ} (h₁ : 0 < M₁) (h₂ : 0 < M₂) (h₃ : 0 < M₃) (h₄ : 0 < M₄)
    (S : Finset (Fin n))
    (hS : ∀ i ∈ S, InRectangle (V i) Z R (M₁ * ρ ^ B) (M₂ * ρ ^ A) ∧
      InRectangle (A₀ i) W R (M₃ * ρ ^ B) (M₄ * ρ ^ A)) :
    ∑ i ∈ S, μ i ≤
      ((M₁ * M₂ * M₃ * M₄ : ℕ) : ℝ) * ρ ^ ((1 + γ) * B + (1 - γ) * A - h) := by
  classical
  have hsB : 0 < ρ ^ B := Real.rpow_pos_of_pos hρ B
  have hsA : 0 < ρ ^ A := Real.rpow_pos_of_pos hρ A
  let Zc : Fin M₁ × Fin M₂ → ℂ := fun l => Z + Complex.mk
    ((2 * (l.1 : ℝ) + 1 - M₁) * ρ ^ B) ((2 * (l.2 : ℝ) + 1 - M₂) * ρ ^ A) / R
  let Wc : Fin M₃ × Fin M₄ → ℂ := fun l => W + Complex.mk
    ((2 * (l.1 : ℝ) + 1 - M₃) * ρ ^ B) ((2 * (l.2 : ℝ) + 1 - M₄) * ρ ^ A) / R
  let cap : (Fin M₁ × Fin M₂) × (Fin M₃ × Fin M₄) → Finset (Fin n) := fun g =>
    univ.filter (fun i => |((V i - Zc g.1) * R).re| ≤ ρ ^ B ∧
      |((V i - Zc g.1) * R).im| ≤ ρ ^ A ∧ |((A₀ i - Wc g.2) * R).re| ≤ ρ ^ B ∧
      |((A₀ i - Wc g.2) * R).im| ≤ ρ ^ A)
  have hcov : ∀ i ∈ S, ∃ g, i ∈ cap g := by
    intro i hi
    obtain ⟨l, hl⟩ := rect_grid_cover hR hsB hsA h₁ h₂ (hS i hi).1
    obtain ⟨l', hl'⟩ := rect_grid_cover hR hsB hsA h₃ h₄ (hS i hi).2
    exact ⟨(l, l'), mem_filter.mpr ⟨mem_univ _, hl.1, hl.2, hl'.1, hl'.2⟩⟩
  have hcapb : ∀ g, ∑ i ∈ cap g, μ i ≤ ρ ^ ((1 + γ) * B + (1 - γ) * A - h) :=
    fun g => hcap B A R (Zc g.1) (Wc g.2) hB hBA hAL hR
  calc ∑ i ∈ S, μ i
      ≤ ∑ i ∈ S, ∑ g, if i ∈ cap g then μ i else 0 := by
        apply sum_le_sum
        intro i hi
        obtain ⟨g, hg⟩ := hcov i hi
        calc μ i = if i ∈ cap g then μ i else 0 := by simp [hg]
          _ ≤ ∑ g, if i ∈ cap g then μ i else 0 :=
            single_le_sum (f := fun g => if i ∈ cap g then μ i else 0)
              (fun g _ => by split_ifs <;> simp [hμ i]) (mem_univ g)
    _ = ∑ g, ∑ i ∈ S, if i ∈ cap g then μ i else 0 := sum_comm
    _ ≤ ∑ g, ∑ i ∈ cap g, μ i := by
        apply sum_le_sum
        intro g _
        calc ∑ i ∈ S, (if i ∈ cap g then μ i else 0)
            ≤ ∑ i, (if i ∈ cap g then μ i else 0) :=
              sum_le_sum_of_subset_of_nonneg (subset_univ S)
                (fun i _ _ => by split_ifs <;> simp [hμ i])
          _ = ∑ i ∈ cap g, μ i := by
              rw [← sum_filter]
              congr 1
              ext i
              simp
    _ ≤ ∑ _g : (Fin M₁ × Fin M₂) × (Fin M₃ × Fin M₄),
          ρ ^ ((1 + γ) * B + (1 - γ) * A - h) := sum_le_sum (fun g _ => hcapb g)
    _ = ((M₁ * M₂ * M₃ * M₄ : ℕ) : ℝ) * ρ ^ ((1 + γ) * B + (1 - γ) * A - h) := by
        simp [Fintype.card_prod, mul_assoc]



lemma inRectangle_mono {v z r : ℂ} {B A B' A' : ℝ} (h : InRectangle v z r B A)
    (hB : B ≤ B') (hA : A ≤ A') : InRectangle v z r B' A' :=
  ⟨h.1.trans hB, h.2.trans hA⟩

lemma inRectangle_trans {u v z r : ℂ} {B₁ A₁ B₂ A₂ : ℝ}
    (huv : InRectangle u v r B₁ A₁) (hvz : InRectangle v z r B₂ A₂) :
    InRectangle u z r (B₁ + B₂) (A₁ + A₂) := by
  have heq : (u - z) * r = (u - v) * r + (v - z) * r := by ring
  unfold InRectangle at *
  rw [heq]
  constructor
  · simp only [Complex.add_re]
    exact (abs_add_le _ _).trans (add_le_add huv.1 hvz.1)
  · simp only [Complex.add_im]
    exact (abs_add_le _ _).trans (add_le_add huv.2 hvz.2)

lemma unit_div_eq {r s : ℂ} (hr : ‖r‖ = 1) : s / r = s * star r := by
  have hr0 : r ≠ 0 := by intro h; simp [h] at hr
  have hn : Complex.normSq r = 1 := by
    rw [Complex.normSq_eq_norm_sq, hr]; norm_num
  rw [div_eq_mul_inv, Complex.inv_def, hn]
  simp

lemma abs_im_mul_star_comm (r s : ℂ) :
    |(r * star s).im| = |(s * star r).im| := by
  have : r * star s = star (s * star r) := by
    simp [star_mul]
  rw [this, Complex.star_def, Complex.conj_im, abs_neg]

lemma abs_im_mul_star_le_one {r s : ℂ} (hr : ‖r‖ = 1) (hs : ‖s‖ = 1) :
    |(r * star s).im| ≤ 1 := by
  calc |(r * star s).im| ≤ ‖r * star s‖ := Complex.abs_im_le_norm _
    _ = 1 := by rw [norm_mul, norm_star, hr, hs, one_mul]

section Geometry

variable {γ ρ a : ℝ} (F : FiniteCapData γ ρ a)

lemma vel_rect {i : Fin F.n} {j : Fin F.m} (hij : 0 < F.p i j) :
    InRectangle (F.V i) (F.z j) (F.r j) 1 (ρ ^ a) :=
  ⟨(F.compat i j hij).1, (F.compat i j hij).2.1⟩

lemma root_rect (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {i : Fin F.n} {j : Fin F.m}
    (hij : 0 < F.p i j) :
    InRectangle (F.A₀ i) (F.w j - F.c j • F.z j) (F.r j) 2 (2 * ρ ^ a) := by
  have h := F.compat i j hij
  have hp : InRectangle (F.A₀ i + F.c j • F.V i) (F.w j) (F.r j) (1 * ρ) (ρ ^ a * ρ) := by
    refine ⟨by simpa using h.2.2.1, ?_⟩
    have : ρ ^ (a + 1) = ρ ^ a * ρ := by rw [Real.rpow_add hρ, Real.rpow_one]
    rw [← this]
    exact h.2.2.2
  have := transport_rectangle_to_root (F.time j).1 hρ1 (vel_rect F hij) hp
  simpa using this

/-- Two particles on two common labels whose directions are separated by
at least `ρ ^ d` are close at the intersection scale. -/
lemma inter_rect (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {d : ℝ}
    {i i₀ : Fin F.n} {j l : Fin F.m} (hij : 0 < F.p i j) (hil : 0 < F.p i l)
    (hi₀j : 0 < F.p i₀ j) (hi₀l : 0 < F.p i₀ l)
    (hang : ρ ^ d ≤ |(F.r l * star (F.r j)).im|) :
    InRectangle (F.V i) (F.V i₀) (F.r j) (4 * ρ ^ (a - d)) (2 * ρ ^ a) ∧
    InRectangle (F.A₀ i) (F.A₀ i₀) (F.r j) (8 * ρ ^ (a - d)) (4 * ρ ^ a) := by
  have hrj := (F.time j).2
  have hrl := (F.time l).2
  have hdiv : F.r l / F.r j = F.r l * star (F.r j) := unit_div_eq hrj
  have hd : 0 < ρ ^ d := Real.rpow_pos_of_pos hρ d
  have hpos : 0 < |(F.r l / F.r j).im| := by rw [hdiv]; exact hd.trans_le hang
  have hsd : ρ ^ a / |(F.r l / F.r j).im| ≤ ρ ^ (a - d) := by
    rw [Real.rpow_sub hρ, hdiv]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hρ.le a) hd hang
  have hV := rectangle_intersection_cover hrj hrl hpos (vel_rect F hij) (vel_rect F hi₀j)
    (vel_rect F hil) (vel_rect F hi₀l)
  have hA := rectangle_intersection_cover hrj hrl hpos (root_rect F hρ hρ1 hij)
    (root_rect F hρ hρ1 hi₀j) (root_rect F hρ hρ1 hil) (root_rect F hρ hρ1 hi₀l)
  constructor
  · refine inRectangle_mono hV ?_ le_rfl
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hsd (by norm_num)
  · refine inRectangle_mono hA ?_ (by linarith)
    rw [show 4 * (2 * ρ ^ a) / |(F.r l / F.r j).im| =
      8 * (ρ ^ a / |(F.r l / F.r j).im|) by ring]
    exact mul_le_mul_of_nonneg_left hsd (by norm_num)

/-- Two particles on one common label are close at the label scale. -/
lemma same_rect (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {i i₀ : Fin F.n} {j : Fin F.m}
    (hij : 0 < F.p i j) (hi₀j : 0 < F.p i₀ j) :
    InRectangle (F.V i) (F.V i₀) (F.r j) 2 (2 * ρ ^ a) ∧
    InRectangle (F.A₀ i) (F.A₀ i₀) (F.r j) 4 (4 * ρ ^ a) := by
  have hV := rectangle_difference (vel_rect F hij) (vel_rect F hi₀j)
  have hA := rectangle_difference (root_rect F hρ hρ1 hij) (root_rect F hρ hρ1 hi₀j)
  exact ⟨inRectangle_mono hV (by norm_num) le_rfl,
    inRectangle_mono hA (by norm_num) (by linarith)⟩

/-- Every particle of a label whose direction agrees with `j` to depth `t`
and which shares a particle with `j` lies in a fixed enlargement of the
coarse cap of `j` at depth `t`. -/
lemma common_rect (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (ha : 0 ≤ a) {t : ℝ} (hta : t ≤ a)
    {i₀ i' : Fin F.n} {j l : Fin F.m} (hi₀j : 0 < F.p i₀ j) (hi₀l : 0 < F.p i₀ l)
    (hi'l : 0 < F.p i' l) (hang : |(F.r l * star (F.r j)).im| ≤ ρ ^ t) :
    InRectangle (F.V i') (F.z j) (F.r j) (5 * ρ ^ (0 : ℝ)) (5 * ρ ^ t) ∧
    InRectangle (F.A₀ i') (F.w j - F.c j • F.z j) (F.r j) (10 * ρ ^ (0 : ℝ))
      (10 * ρ ^ t) := by
  have hrj := (F.time j).2
  have hrl := (F.time l).2
  have hangle : |(F.r j / F.r l).im| ≤ ρ ^ t := by
    rw [unit_div_eq hrl, abs_im_mul_star_comm]
    exact hang
  have hat : ρ ^ a ≤ ρ ^ t := Real.rpow_le_rpow_of_exponent_ge hρ hρ1 hta
  have ha1 : ρ ^ a ≤ 1 := Real.rpow_le_one hρ.le hρ1 ha
  have hV := rectangle_common_cover (u := F.V i') hrj hrl hangle ha1
    (by linarith) (vel_rect F hi₀j) (vel_rect F hi₀l) (Or.inr (vel_rect F hi'l))
  have hA := rectangle_common_cover (u := F.A₀ i') hrj hrl hangle (by linarith)
    (by linarith) (root_rect F hρ hρ1 hi₀j) (root_rect F hρ hρ1 hi₀l)
    (Or.inr (root_rect F hρ hρ1 hi'l))
  have hV' := inRectangle_trans hV (vel_rect F hi₀j)
  have hA' := inRectangle_trans hA (root_rect F hρ hρ1 hi₀j)
  rw [Real.rpow_zero]
  constructor
  · exact inRectangle_mono hV' (by norm_num) (by linarith)
  · exact inRectangle_mono hA' (by norm_num) (by linarith)

end Geometry

end Submission.Obl.br3_near_extremizer_coarse_angle_selection
