import Mathlib
import ChallengeDeps

/-!
# Basic API for `IsSmoothKnot`, `HasQuadrisecant`, `standardCircle`

Seed library for `smooth_knot_has_quadrisecant` (δ-clean chord band route, see `NOTES.md`).

* regularity consequences of `IsSmoothKnot` (`⊤ = ω`, analytic, `C¹`, continuous derivative);
* injectivity modulo the period (`Knot.eq_of_apply_eq`, `Knot.apply_eq_iff`);
* the bridges to the official `HasQuadrisecant` witness: four collinear points with distinct
  images (`hasQuadrisecant_of_line`), two distinct hits inside one open chord
  (`hasQuadrisecant_of_mem_openSegment`), hence uniqueness of hits without quadrisecant
  (`apply_eq_of_not_hasQuadrisecant`);
* the farthest point of a knot exists and lies on no open chord (`exists_farthest`,
  `farthest_not_mem_openSegment`).
-/

open LeanEval.KnotTheory.Quadrisecant
open scoped ContDiff

namespace Submission.Seed.Quadrisecant

/-- The period `2π` is positive. -/
theorem period_pos : 0 < period := by
  unfold period; positivity

theorem period_eq : period = 2 * Real.pi := rfl

/-! ### Regularity -/

namespace Knot

variable {r : ℝ → Space}

/-- The `⊤` of `IsSmoothKnot` is `ω`: the curve is real-analytic. -/
theorem contDiff_omega (h : IsSmoothKnot r) : ContDiff ℝ ω r := h.smooth

theorem analyticOnNhd (h : IsSmoothKnot r) : AnalyticOnNhd ℝ r Set.univ :=
  contDiff_omega_iff_analyticOnNhd.mp h.smooth

theorem analyticAt (h : IsSmoothKnot r) (t : ℝ) : AnalyticAt ℝ r t :=
  Knot.analyticOnNhd h t (Set.mem_univ t)

theorem contDiff (h : IsSmoothKnot r) (n : WithTop ℕ∞) : ContDiff ℝ n r :=
  h.smooth.of_le le_top

theorem continuous (h : IsSmoothKnot r) : Continuous r := h.smooth.continuous

theorem differentiable (h : IsSmoothKnot r) : Differentiable ℝ r :=
  h.smooth.differentiable (by simp)

theorem hasDerivAt (h : IsSmoothKnot r) (t : ℝ) : HasDerivAt r (deriv r t) t :=
  (Knot.differentiable h t).hasDerivAt

theorem continuous_deriv (h : IsSmoothKnot r) : Continuous (deriv r) :=
  h.smooth.continuous_deriv (by simp)

theorem contDiff_deriv (h : IsSmoothKnot r) (n : WithTop ℕ∞) : ContDiff ℝ n (deriv r) :=
  (Knot.contDiff h ⊤).deriv' |>.of_le le_top

theorem deriv_ne_zero (h : IsSmoothKnot r) (t : ℝ) : deriv r t ≠ 0 := h.regular t

theorem deriv_periodic (h : IsSmoothKnot r) : Function.Periodic (deriv r) period := by
  intro t
  have h1 : HasDerivAt (fun s => r (s + period)) (deriv r (t + period)) t := by
    simpa using (Knot.hasDerivAt h (t + period)).comp_add_const t period
  have h2 : (fun s => r (s + period)) = r := funext fun s => h.periodic s
  rw [h2] at h1
  exact h1.deriv.symm

/-! ### Injectivity modulo the period -/

theorem apply_toIcoMod (h : IsSmoothKnot r) (c t : ℝ) :
    r (toIcoMod period_pos c t) = r t := by
  rw [← self_sub_toIcoDiv_zsmul]
  exact h.periodic.sub_zsmul_eq _

theorem apply_add_zsmul (h : IsSmoothKnot r) (t : ℝ) (n : ℤ) : r (t + n • period) = r t :=
  h.periodic.zsmul n t

theorem apply_add_int_mul (h : IsSmoothKnot r) (t : ℝ) (n : ℤ) : r (t + n * period) = r t := by
  simpa [zsmul_eq_mul] using Knot.apply_add_zsmul h t n

/-- Equal images force equal representatives in `[0, 2π)`. -/
theorem toIcoMod_eq_of_apply_eq (h : IsSmoothKnot r) {s t : ℝ} (hst : r s = r t) :
    toIcoMod period_pos 0 s = toIcoMod period_pos 0 t := by
  have hs := toIcoMod_mem_Ico period_pos 0 s
  have ht := toIcoMod_mem_Ico period_pos 0 t
  rw [zero_add] at hs ht
  exact h.injective_on_period hs ht (by rw [Knot.apply_toIcoMod h, Knot.apply_toIcoMod h, hst])

/-- `r s = r t` iff `s ≡ t` modulo `2π`. -/
theorem apply_eq_iff (h : IsSmoothKnot r) {s t : ℝ} :
    r s = r t ↔ ∃ n : ℤ, t - s = n • period := by
  constructor
  · intro hst
    exact (toIcoMod_eq_toIcoMod period_pos).1 (Knot.toIcoMod_eq_of_apply_eq h hst)
  · rintro ⟨n, hn⟩
    have : t = s + n • period := by linarith
    rw [this, Knot.apply_add_zsmul h]

/-- Two parameters at distance `< 2π` with the same image are equal. -/
theorem eq_of_apply_eq (h : IsSmoothKnot r) {s t : ℝ} (hst : r s = r t)
    (hlt : |t - s| < period) : s = t := by
  obtain ⟨n, hn⟩ := (Knot.apply_eq_iff h).1 hst
  rw [hn, zsmul_eq_mul, abs_mul, abs_of_pos period_pos] at hlt
  have hn0 : n = 0 := by
    by_contra hne
    have : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
    nlinarith [period_pos]
  rw [hn0] at hn
  simp at hn
  linarith

theorem injOn_Ico (h : IsSmoothKnot r) (c : ℝ) : Set.InjOn r (Set.Ico c (c + period)) := by
  intro s hs t ht hst
  apply Knot.eq_of_apply_eq h hst
  rw [abs_lt]
  constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]

theorem apply_ne_of_lt (h : IsSmoothKnot r) {s t : ℝ} (h1 : s < t) (h2 : t < s + period) :
    r s ≠ r t := by
  intro hst
  have := Knot.eq_of_apply_eq h hst (by rw [abs_lt]; constructor <;> linarith)
  linarith

end Knot

/-! ### Bridges to the official quadrisecant witness -/

/-- Four distinct representatives in `[0, 2π)` on a line give `HasQuadrisecant`. -/
theorem hasQuadrisecant_of_line_Ico {r : ℝ → Space} {t : Fin 4 → ℝ}
    (ht : ∀ i, t i ∈ Set.Ico (0 : ℝ) period) (hinj : Function.Injective t)
    {p v : Space} (hv : v ≠ 0) (a : Fin 4 → ℝ) (hline : ∀ i, r (t i) = p + a i • v) :
    HasQuadrisecant r := by
  refine ⟨t 0, t 1, t 2, t 3, p, v, a 0, a 1, a 2, a 3, ht 0, ht 1, ht 2, ht 3, ?_, hv,
    hline 0, hline 1, hline 2, hline 3⟩
  have h : [t 0, t 1, t 2, t 3] = List.ofFn t := by simp [List.ofFn_succ]
  rw [h]; exact List.nodup_ofFn.mpr hinj

/-- Four arbitrary real parameters whose images are pairwise distinct and lie on the line
`p + ℝ • v` (with `v ≠ 0`) give `HasQuadrisecant` (only periodicity is used). -/
theorem hasQuadrisecant_of_line {r : ℝ → Space} (hper : Function.Periodic r period)
    {t : Fin 4 → ℝ} (hinj : Function.Injective (fun i => r (t i)))
    {p v : Space} (hv : v ≠ 0) (a : Fin 4 → ℝ) (hline : ∀ i, r (t i) = p + a i • v) :
    HasQuadrisecant r := by
  have hrep : ∀ x : ℝ, r (toIcoMod period_pos 0 x) = r x := fun x => by
    rw [← self_sub_toIcoDiv_zsmul]; exact hper.sub_zsmul_eq _
  refine hasQuadrisecant_of_line_Ico (t := fun i => toIcoMod period_pos 0 (t i))
    (fun i => by simpa using toIcoMod_mem_Ico period_pos 0 (t i)) ?_ hv a
    (fun i => by simp only [hrep]; exact hline i)
  intro i j hij
  apply hinj
  simp only at hij ⊢
  rw [← hrep (t i), ← hrep (t j), hij]

/-- Two points of the curve with distinct images strictly inside the same chord give a
quadrisecant (the chord's endpoints are the other two points). -/
theorem hasQuadrisecant_of_mem_openSegment {r : ℝ → Space} (hper : Function.Periodic r period)
    {a b m₁ m₂ : ℝ} (h₁ : r m₁ ∈ openSegment ℝ (r a) (r b))
    (h₂ : r m₂ ∈ openSegment ℝ (r a) (r b)) (hne : r m₁ ≠ r m₂) : HasQuadrisecant r := by
  have hab : r a ≠ r b := by
    intro hab
    rw [hab, openSegment_same] at h₁ h₂
    exact hne (h₁.trans h₂.symm)
  rw [openSegment_eq_image'] at h₁ h₂
  obtain ⟨θ₁, ⟨hθ₁0, hθ₁1⟩, hθ₁⟩ := h₁
  obtain ⟨θ₂, ⟨hθ₂0, hθ₂1⟩, hθ₂⟩ := h₂
  set v := r b - r a with hvdef
  have hv : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hθ : θ₁ ≠ θ₂ := by
    rintro rfl; exact hne (hθ₁.symm.trans hθ₂)
  let c : Fin 4 → ℝ := ![0, 1, θ₁, θ₂]
  let t : Fin 4 → ℝ := ![a, b, m₁, m₂]
  have hline : ∀ i, r (t i) = r a + c i • v := by
    intro i
    fin_cases i
    · simp [t, c]
    · simp [t, c, v]
    · simpa [t, c] using hθ₁.symm
    · simpa [t, c] using hθ₂.symm
  have hcinj : Function.Injective c := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [c] at hij ⊢ <;>
      first
      | linarith
      | exact hθ hij
      | exact hθ hij.symm
  refine hasQuadrisecant_of_line hper (t := t) ?_ hv c hline
  intro i j hij
  simp only [hline] at hij
  exact hcinj (smul_left_injective ℝ hv (add_left_cancel hij))

/-- Without quadrisecants, all hits of the curve strictly inside one chord have the same image. -/
theorem apply_eq_of_not_hasQuadrisecant {r : ℝ → Space} (hper : Function.Periodic r period)
    (hq : ¬ HasQuadrisecant r) {a b m₁ m₂ : ℝ} (h₁ : r m₁ ∈ openSegment ℝ (r a) (r b))
    (h₂ : r m₂ ∈ openSegment ℝ (r a) (r b)) : r m₁ = r m₂ := by
  by_contra hne
  exact hq (hasQuadrisecant_of_mem_openSegment hper h₁ h₂ hne)

/-- Without quadrisecants, the hit parameter in a window of length `< 2π` is unique. -/
theorem eq_of_not_hasQuadrisecant {r : ℝ → Space} (hr : IsSmoothKnot r)
    (hq : ¬ HasQuadrisecant r) {a b m₁ m₂ : ℝ} (h₁ : r m₁ ∈ openSegment ℝ (r a) (r b))
    (h₂ : r m₂ ∈ openSegment ℝ (r a) (r b)) (hlt : |m₂ - m₁| < period) : m₁ = m₂ :=
  Knot.eq_of_apply_eq hr (apply_eq_of_not_hasQuadrisecant hr.periodic hq h₁ h₂) hlt

/-! ### The farthest point -/

/-- A continuous `2π`-periodic curve has a point of maximal norm. -/
theorem exists_farthest {r : ℝ → Space} (hc : Continuous r) (hper : Function.Periodic r period) :
    ∃ t₀ : ℝ, ∀ t, ‖r t‖ ≤ ‖r t₀‖ := by
  obtain ⟨t₀, -, ht₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := period)).exists_isMaxOn
    ⟨0, by simp [period_pos.le]⟩ (hc.norm.continuousOn)
  refine ⟨t₀, fun t => ?_⟩
  have hmem := toIcoMod_mem_Ico period_pos 0 t
  rw [zero_add] at hmem
  have hrep : r (toIcoMod period_pos 0 t) = r t := by
    rw [← self_sub_toIcoDiv_zsmul]; exact hper.sub_zsmul_eq _
  have := ht₀ (Set.Ico_subset_Icc_self hmem)
  simp only [Set.mem_ofPred_eq, hrep] at this
  exact this

/-- (B1c core.) A point of the curve of maximal norm is never strictly inside a chord. -/
theorem farthest_not_mem_openSegment {r : ℝ → Space} {t₀ a b : ℝ}
    (hmax : ∀ t, ‖r t‖ ≤ ‖r t₀‖) (hab : r a ≠ r b) :
    r t₀ ∉ openSegment ℝ (r a) (r b) := by
  intro h
  have hsub := openSegment_subset_ball_of_ne (z := (0 : Space)) (r := ‖r t₀‖)
    (by simpa using hmax a) (by simpa using hmax b) hab h
  simp at hsub

end Submission.Seed.Quadrisecant
