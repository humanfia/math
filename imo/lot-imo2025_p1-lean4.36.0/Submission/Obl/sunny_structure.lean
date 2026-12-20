import Mathlib
import ChallengeDeps

set_option linter.unusedVariables false

/-!
# `Submission.sunny_structure`

The non-sunny lines of any `n`-line cover of the triangular array are exactly the first `v`
columns, the first `h` rows and the last `d` diagonals `x + y = n + 2 - d, ..., n + 1`; the
remaining `k = n - v - h - d` sunny lines cover the residual triangle
`{(a,b) : a > v, b > h, a + b + d ≤ n + 1}`.

We work in the plane `EuclideanSpace ℝ (Fin 2)` with coordinates `p 0` and `p 1`.  The three
directions of the non-sunny lines are the spans of `(1,0)` (horizontal), `(0,1)` (vertical) and
`(1,-1)` (diagonal).  The proof follows the classical counting argument: a non-vertical line meets
a column in at most one point, a non-horizontal line meets a row in at most one point, and a
non-diagonal line meets a diagonal `x + y = s` in at most one point, so the columns / rows /
diagonals not covered by a whole parallel line are bounded by `n - v`, `n - h`, `n - d`
respectively.
-/

namespace Submission.Obl.sunny_structure

open scoped Affine Finset

noncomputable section

/-- The plane `ℝ²`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The point `(a,b)` of the plane. -/
def pt (a b : ℝ) : Plane := !₂[a, b]

/-- The lattice point `(a,b)`, for `a b : ℕ`. -/
def npt (a b : ℕ) : Plane := pt (a : ℝ) (b : ℝ)

@[simp] theorem pt_apply_zero (a b : ℝ) : pt a b 0 = a := rfl
@[simp] theorem pt_apply_one (a b : ℝ) : pt a b 1 = b := rfl
@[simp] theorem npt_apply_zero (a b : ℕ) : npt a b 0 = (a : ℝ) := rfl
@[simp] theorem npt_apply_one (a b : ℕ) : npt a b 1 = (b : ℝ) := rfl

@[simp] theorem sub_apply_zero (p q : Plane) : (p - q) 0 = p 0 - q 0 := rfl
@[simp] theorem sub_apply_one (p q : Plane) : (p - q) 1 = p 1 - q 1 := rfl
@[simp] theorem add_apply_zero (p q : Plane) : (p + q) 0 = p 0 + q 0 := rfl
@[simp] theorem add_apply_one (p q : Plane) : (p + q) 1 = p 1 + q 1 := rfl
@[simp] theorem smul_apply_zero (t : ℝ) (p : Plane) : (t • p) 0 = t * p 0 := rfl
@[simp] theorem smul_apply_one (t : ℝ) (p : Plane) : (t • p) 1 = t * p 1 := rfl

theorem npt_inj_right {a b₁ b₂ : ℕ} (h : npt a b₁ = npt a b₂) : b₁ = b₂ := by
  have h' := congrArg (fun p : Plane => p 1) h
  simpa using h'

theorem npt_ne_iff {a b₁ b₂ : ℕ} : npt a b₁ ≠ npt a b₂ ↔ b₁ ≠ b₂ :=
  ⟨fun h h' => h (by rw [h']), fun h h' => h (npt_inj_right h')⟩

theorem npt_ne_of_left_ne {a₁ a₂ b c : ℕ} (h : a₁ ≠ a₂) : npt a₁ b ≠ npt a₂ c := by
  intro he
  have hx : (a₁ : ℝ) = (a₂ : ℝ) := by
    have := congrArg (fun p : Plane => p 0) he
    simpa using this
  exact h (by exact_mod_cast hx)

theorem npt_ne_of_right_ne {a₁ a₂ b₁ b₂ : ℕ} (h : b₁ ≠ b₂) : npt a₁ b₁ ≠ npt a₂ b₂ := by
  intro he
  have hy : (b₁ : ℝ) = (b₂ : ℝ) := by
    have := congrArg (fun p : Plane => p 1) he
    simpa using this
  exact h (by exact_mod_cast hy)

theorem npt_sum_eq (s b : ℕ) (hb : b ≤ s) :
    (npt (s - b) b : Plane) 0 + (npt (s - b) b : Plane) 1 = (s : ℝ) := by
  simp only [npt_apply_zero, npt_apply_one]
  have h : s - b + b = s := Nat.sub_add_cancel hb
  exact_mod_cast h

/-- The unit vector `(1,0)`, giving the horizontal direction. -/
def e0 : Plane := pt 1 0

/-- The unit vector `(0,1)`, giving the vertical direction. -/
def e1 : Plane := pt 0 1

/-- The vector `(1,-1)`, giving the direction of the line `x + y = 0`. -/
def e2 : Plane := pt 1 (-1)

@[simp] theorem e0_zero : e0 0 = 1 := rfl
@[simp] theorem e0_one : e0 1 = 0 := rfl
@[simp] theorem e1_zero : e1 0 = 0 := rfl
@[simp] theorem e1_one : e1 1 = 1 := rfl
@[simp] theorem e2_zero : e2 0 = 1 := rfl
@[simp] theorem e2_one : e2 1 = -1 := rfl

theorem e0_ne_zero : e0 ≠ 0 := by
  intro h
  have := congrArg (fun p : Plane => p 0) h
  simp at this

theorem e1_ne_zero : e1 ≠ 0 := by
  intro h
  have := congrArg (fun p : Plane => p 1) h
  simp at this

theorem e2_ne_zero : e2 ≠ 0 := by
  intro h
  have := congrArg (fun p : Plane => p 0) h
  simp at this

/-- The direction of the `y`-axis is spanned by `(0,1)`. -/
theorem direction_yAxis : Imo2025P1.yAxis.direction = ℝ ∙ e1 := by
  have hne : (Imo2025P1.yAxis : Set Plane).Nonempty := ⟨0, by change (0 : Plane) 0 = 0; simp⟩
  ext v
  rw [AffineSubspace.mem_direction_iff_eq_vsub hne]
  constructor
  · rintro ⟨p₁, hp₁, p₂, hp₂, hveq⟩
    have h₁ : p₁ 0 = 0 := hp₁
    have h₂ : p₂ 0 = 0 := hp₂
    rw [hveq, Submodule.mem_span_singleton]
    refine ⟨(p₁ - p₂) 1, ?_⟩
    ext i
    fin_cases i <;> simp [e1, h₁, h₂]
  · intro hv
    rw [Submodule.mem_span_singleton] at hv
    obtain ⟨t, ht⟩ := hv
    refine ⟨t • e1, ?_, 0, ?_, ?_⟩
    · change (t • e1 : Plane) 0 = 0; simp [e1]
    · change (0 : Plane) 0 = 0; simp
    · rw [← ht]; simp

/-- The direction of the `x`-axis is spanned by `(1,0)`. -/
theorem direction_xAxis : Imo2025P1.xAxis.direction = ℝ ∙ e0 := by
  have hne : (Imo2025P1.xAxis : Set Plane).Nonempty := ⟨0, by change (0 : Plane) 1 = 0; simp⟩
  ext v
  rw [AffineSubspace.mem_direction_iff_eq_vsub hne]
  constructor
  · rintro ⟨p₁, hp₁, p₂, hp₂, hveq⟩
    have h₁ : p₁ 1 = 0 := hp₁
    have h₂ : p₂ 1 = 0 := hp₂
    rw [hveq, Submodule.mem_span_singleton]
    refine ⟨(p₁ - p₂) 0, ?_⟩
    ext i
    fin_cases i <;> simp [e0, h₁, h₂]
  · intro hv
    rw [Submodule.mem_span_singleton] at hv
    obtain ⟨t, ht⟩ := hv
    refine ⟨t • e0, ?_, 0, ?_, ?_⟩
    · change (t • e0 : Plane) 1 = 0; simp [e0]
    · change (0 : Plane) 1 = 0; simp
    · rw [← ht]; simp

/-- The direction of the line `x + y = 0` is spanned by `(1,-1)`. -/
theorem direction_linexy0 : Imo2025P1.linexy0.direction = ℝ ∙ e2 := by
  have hne : (Imo2025P1.linexy0 : Set Plane).Nonempty :=
    ⟨0, by change (0 : Plane) 0 + (0 : Plane) 1 = 0; simp⟩
  ext v
  rw [AffineSubspace.mem_direction_iff_eq_vsub hne]
  constructor
  · rintro ⟨p₁, hp₁, p₂, hp₂, hveq⟩
    have h₁ : p₁ 0 + p₁ 1 = 0 := hp₁
    have h₂ : p₂ 0 + p₂ 1 = 0 := hp₂
    rw [hveq, Submodule.mem_span_singleton]
    refine ⟨(p₁ - p₂) 0, ?_⟩
    ext i
    fin_cases i <;> simp [e2] <;> linarith
  · intro hv
    rw [Submodule.mem_span_singleton] at hv
    obtain ⟨t, ht⟩ := hv
    refine ⟨t • e2, ?_, 0, ?_, ?_⟩
    · change (t • e2 : Plane) 0 + (t • e2 : Plane) 1 = 0; simp [e2]
    · change (0 : Plane) 0 + (0 : Plane) 1 = 0; simp
    · rw [← ht]; simp

theorem finrank_yAxis : Module.finrank ℝ Imo2025P1.yAxis.direction = 1 := by
  rw [direction_yAxis, finrank_span_singleton e1_ne_zero]

theorem finrank_xAxis : Module.finrank ℝ Imo2025P1.xAxis.direction = 1 := by
  rw [direction_xAxis, finrank_span_singleton e0_ne_zero]

theorem finrank_linexy0 : Module.finrank ℝ Imo2025P1.linexy0.direction = 1 := by
  rw [direction_linexy0, finrank_span_singleton e2_ne_zero]

theorem yAxis_ne_xAxis : Imo2025P1.yAxis.direction ≠ Imo2025P1.xAxis.direction := by
  intro h
  have h1 : e1 ∈ Imo2025P1.yAxis.direction := by
    rw [direction_yAxis]
    exact Submodule.mem_span_singleton_self e1
  rw [h, direction_xAxis, Submodule.mem_span_singleton] at h1
  obtain ⟨t, ht⟩ := h1
  have := congrArg (fun p : Plane => p 1) ht
  simp [e1, e0] at this

theorem yAxis_ne_linexy0 : Imo2025P1.yAxis.direction ≠ Imo2025P1.linexy0.direction := by
  intro h
  have h1 : e1 ∈ Imo2025P1.yAxis.direction := by
    rw [direction_yAxis]
    exact Submodule.mem_span_singleton_self e1
  rw [h, direction_linexy0, Submodule.mem_span_singleton] at h1
  obtain ⟨t, ht⟩ := h1
  have := congrArg (fun p : Plane => p 0 + p 1) ht
  simp [e1, e2] at this

theorem xAxis_ne_linexy0 : Imo2025P1.xAxis.direction ≠ Imo2025P1.linexy0.direction := by
  intro h
  have h1 : e0 ∈ Imo2025P1.xAxis.direction := by
    rw [direction_xAxis]
    exact Submodule.mem_span_singleton_self e0
  rw [h, direction_linexy0, Submodule.mem_span_singleton] at h1
  obtain ⟨t, ht⟩ := h1
  have := congrArg (fun p : Plane => p 0 + p 1) ht
  simp [e0, e2] at this

theorem yAxis_direction_ne_bot : Imo2025P1.yAxis.direction ≠ ⊥ := by
  intro h
  have := finrank_yAxis
  rw [h] at this
  simp at this

theorem xAxis_direction_ne_bot : Imo2025P1.xAxis.direction ≠ ⊥ := by
  intro h
  have := finrank_xAxis
  rw [h] at this
  simp at this

theorem linexy0_direction_ne_bot : Imo2025P1.linexy0.direction ≠ ⊥ := by
  intro h
  have := finrank_linexy0
  rw [h] at this
  simp at this

/-- Membership in the direction of the `y`-axis: vectors with vanishing first coordinate. -/
theorem mem_yAxis_direction {v : Plane} : v ∈ Imo2025P1.yAxis.direction ↔ v 0 = 0 := by
  rw [direction_yAxis, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    rw [← ht]
    simp [e1]
  · intro hv
    exact ⟨v 1, by ext i; fin_cases i <;> simp [e1, hv]⟩

/-- Membership in the direction of the `x`-axis: vectors with vanishing second coordinate. -/
theorem mem_xAxis_direction {v : Plane} : v ∈ Imo2025P1.xAxis.direction ↔ v 1 = 0 := by
  rw [direction_xAxis, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    rw [← ht]
    simp [e0]
  · intro hv
    exact ⟨v 0, by ext i; fin_cases i <;> simp [e0, hv]⟩

/-- Membership in the direction of `x + y = 0`: vectors whose coordinates sum to zero. -/
theorem mem_linexy0_direction {v : Plane} : v ∈ Imo2025P1.linexy0.direction ↔ v 0 + v 1 = 0 := by
  rw [direction_linexy0, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    rw [← ht]
    simp [e2]
  · intro hv
    refine ⟨v 0, ?_⟩
    ext i
    fin_cases i <;> simp [e2] <;> linarith

/-- A line is vertical if it is parallel to the `y`-axis. -/
def IsVert (l : AffineSubspace ℝ Plane) : Prop := l.direction = Imo2025P1.yAxis.direction

/-- A line is horizontal if it is parallel to the `x`-axis. -/
def IsHoriz (l : AffineSubspace ℝ Plane) : Prop := l.direction = Imo2025P1.xAxis.direction

/-- A line is diagonal if it is parallel to the line `x + y = 0`. -/
def IsDiag (l : AffineSubspace ℝ Plane) : Prop := l.direction = Imo2025P1.linexy0.direction

theorem direction_ne_bot_of_finrank_one {l : AffineSubspace ℝ Plane}
    (hfin : Module.finrank ℝ l.direction = 1) : l.direction ≠ ⊥ := by
  intro h
  rw [h] at hfin
  simp at hfin

theorem parallel_iff_direction {l t : AffineSubspace ℝ Plane}
    (hfin : Module.finrank ℝ l.direction = 1) (ht : t.direction ≠ ⊥) :
    l ∥ t ↔ l.direction = t.direction := by
  rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
  have hl : l ≠ ⊥ := by
    intro h
    exact direction_ne_bot_of_finrank_one hfin (by rw [h]; simp)
  have ht' : t ≠ ⊥ := by
    intro h
    exact ht (by rw [h]; simp)
  exact ⟨fun h => h.1, fun h => ⟨h, by simp [hl, ht']⟩⟩

/-- A one-dimensional line is sunny exactly when it is neither vertical, horizontal nor
diagonal. -/
theorem sunny_iff {l : AffineSubspace ℝ Plane} (hfin : Module.finrank ℝ l.direction = 1) :
    Imo2025P1.Sunny l ↔ ¬ IsHoriz l ∧ ¬ IsVert l ∧ ¬ IsDiag l := by
  simp only [Imo2025P1.Sunny, IsHoriz, IsVert, IsDiag]
  rw [parallel_iff_direction hfin xAxis_direction_ne_bot,
    parallel_iff_direction hfin yAxis_direction_ne_bot,
    parallel_iff_direction hfin linexy0_direction_ne_bot]

/-- Parallelism to a line with nonzero direction is the same as equality of directions. -/
theorem parallel_iff_direction_ne_bot {l t : AffineSubspace ℝ Plane}
    (ht : t.direction ≠ ⊥) : l ∥ t ↔ l.direction = t.direction := by
  rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
  constructor
  · exact fun h => h.1
  · intro h
    have hl : l ≠ ⊥ := by
      intro hl
      apply ht
      rw [← h, hl]
      simp
    have ht' : t ≠ ⊥ := by
      intro htbot
      exact ht (by rw [htbot]; simp)
    exact ⟨h, by simp [hl, ht']⟩

/-- A line is sunny exactly when it is neither horizontal, vertical nor diagonal (for any affine
subspace, not only one-dimensional ones). -/
theorem sunny_iff_all (l : AffineSubspace ℝ Plane) :
    Imo2025P1.Sunny l ↔ ¬ IsHoriz l ∧ ¬ IsVert l ∧ ¬ IsDiag l := by
  simp only [Imo2025P1.Sunny, IsHoriz, IsVert, IsDiag]
  rw [parallel_iff_direction_ne_bot xAxis_direction_ne_bot,
    parallel_iff_direction_ne_bot yAxis_direction_ne_bot,
    parallel_iff_direction_ne_bot linexy0_direction_ne_bot]

/-- If two distinct points of a one-dimensional line have the same first coordinate, the line is
vertical. -/
theorem isVert_of_mem_of_x_eq {l : AffineSubspace ℝ Plane}
    (hfin : Module.finrank ℝ l.direction = 1) {p q : Plane}
    (hp : p ∈ l) (hq : q ∈ l) (hpq : p ≠ q) (hx : p 0 = q 0) : IsVert l := by
  have hmem : p -ᵥ q ∈ l.direction := AffineSubspace.vsub_mem_direction hp hq
  have hmem' : p - q ∈ l.direction := by simpa using hmem
  have hne : p - q ≠ 0 := sub_ne_zero.mpr hpq
  have hspan : ℝ ∙ (p - q) ≤ l.direction :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr hmem'
  have hfr : Module.finrank ℝ (ℝ ∙ (p - q)) = 1 := finrank_span_singleton hne
  have hdir : l.direction = ℝ ∙ (p - q) :=
    (Submodule.eq_of_le_of_finrank_eq hspan (by rw [hfr, hfin])).symm
  rw [IsVert, hdir]
  have hzero : (p - q) 0 = 0 := by simp [hx]
  have hle : ℝ ∙ (p - q) ≤ Imo2025P1.yAxis.direction := by
    rw [Submodule.span_singleton_le_iff_mem, mem_yAxis_direction]
    exact hzero
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hfr, finrank_yAxis])

/-- Points of a vertical line have equal first coordinates. -/
theorem x_eq_of_mem_of_isVert {l : AffineSubspace ℝ Plane} (hv : IsVert l) {p q : Plane}
    (hp : p ∈ l) (hq : q ∈ l) : p 0 = q 0 := by
  have hmem : p -ᵥ q ∈ l.direction := AffineSubspace.vsub_mem_direction hp hq
  have hmem' : p - q ∈ l.direction := by simpa using hmem
  rw [hv, mem_yAxis_direction] at hmem'
  exact sub_eq_zero.mp hmem' 

/-- A vertical line contains every point whose first coordinate equals that of one of its
points. -/
theorem mem_of_x_eq_of_isVert {l : AffineSubspace ℝ Plane} (hv : IsVert l) {p : Plane}
    (hp : p ∈ l) {q : Plane} (hx : q 0 = p 0) : q ∈ l := by
  have hmem : q - p ∈ l.direction := by
    rw [hv, mem_yAxis_direction]
    simp [hx]
  have h := AffineSubspace.vadd_mem_of_mem_direction hmem hp
  simpa using h

/-- If two distinct points of a one-dimensional line have the same second coordinate, the line is
horizontal. -/
theorem isHoriz_of_mem_of_y_eq {l : AffineSubspace ℝ Plane}
    (hfin : Module.finrank ℝ l.direction = 1) {p q : Plane}
    (hp : p ∈ l) (hq : q ∈ l) (hpq : p ≠ q) (hy : p 1 = q 1) : IsHoriz l := by
  have hmem : p -ᵥ q ∈ l.direction := AffineSubspace.vsub_mem_direction hp hq
  have hmem' : p - q ∈ l.direction := by simpa using hmem
  have hne : p - q ≠ 0 := sub_ne_zero.mpr hpq
  have hspan : ℝ ∙ (p - q) ≤ l.direction :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr hmem'
  have hfr : Module.finrank ℝ (ℝ ∙ (p - q)) = 1 := finrank_span_singleton hne
  have hdir : l.direction = ℝ ∙ (p - q) :=
    (Submodule.eq_of_le_of_finrank_eq hspan (by rw [hfr, hfin])).symm
  rw [IsHoriz, hdir]
  have hzero : (p - q) 1 = 0 := by simp [hy]
  have hle : ℝ ∙ (p - q) ≤ Imo2025P1.xAxis.direction := by
    rw [Submodule.span_singleton_le_iff_mem, mem_xAxis_direction]
    exact hzero
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hfr, finrank_xAxis])

/-- Points of a horizontal line have equal second coordinates. -/
theorem y_eq_of_mem_of_isHoriz {l : AffineSubspace ℝ Plane} (hh : IsHoriz l) {p q : Plane}
    (hp : p ∈ l) (hq : q ∈ l) : p 1 = q 1 := by
  have hmem : p -ᵥ q ∈ l.direction := AffineSubspace.vsub_mem_direction hp hq
  have hmem' : p - q ∈ l.direction := by simpa using hmem
  rw [hh, mem_xAxis_direction] at hmem'
  exact sub_eq_zero.mp hmem' 

/-- A horizontal line contains every point whose second coordinate equals that of one of its
points. -/
theorem mem_of_y_eq_of_isHoriz {l : AffineSubspace ℝ Plane} (hh : IsHoriz l) {p : Plane}
    (hp : p ∈ l) {q : Plane} (hy : q 1 = p 1) : q ∈ l := by
  have hmem : q - p ∈ l.direction := by
    rw [hh, mem_xAxis_direction]
    simp [hy]
  have h := AffineSubspace.vadd_mem_of_mem_direction hmem hp
  simpa using h

/-- If two distinct points of a one-dimensional line have equal coordinate sums, the line is
diagonal. -/
theorem isDiag_of_mem_of_sum_eq {l : AffineSubspace ℝ Plane}
    (hfin : Module.finrank ℝ l.direction = 1) {p q : Plane}
    (hp : p ∈ l) (hq : q ∈ l) (hpq : p ≠ q) (hs : p 0 + p 1 = q 0 + q 1) : IsDiag l := by
  have hmem : p -ᵥ q ∈ l.direction := AffineSubspace.vsub_mem_direction hp hq
  have hmem' : p - q ∈ l.direction := by simpa using hmem
  have hne : p - q ≠ 0 := sub_ne_zero.mpr hpq
  have hspan : ℝ ∙ (p - q) ≤ l.direction :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr hmem'
  have hfr : Module.finrank ℝ (ℝ ∙ (p - q)) = 1 := finrank_span_singleton hne
  have hdir : l.direction = ℝ ∙ (p - q) :=
    (Submodule.eq_of_le_of_finrank_eq hspan (by rw [hfr, hfin])).symm
  rw [IsDiag, hdir]
  have hzero : (p - q) 0 + (p - q) 1 = 0 := by
    simp only [sub_apply_zero, sub_apply_one]
    linarith
  have hle : ℝ ∙ (p - q) ≤ Imo2025P1.linexy0.direction := by
    rw [Submodule.span_singleton_le_iff_mem, mem_linexy0_direction]
    exact hzero
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hfr, finrank_linexy0])

/-- Points of a diagonal line have equal coordinate sums. -/
theorem sum_eq_of_mem_of_isDiag {l : AffineSubspace ℝ Plane} (hd : IsDiag l) {p q : Plane}
    (hp : p ∈ l) (hq : q ∈ l) : p 0 + p 1 = q 0 + q 1 := by
  have hmem : p -ᵥ q ∈ l.direction := AffineSubspace.vsub_mem_direction hp hq
  have hmem' : p - q ∈ l.direction := by simpa using hmem
  rw [hd, mem_linexy0_direction] at hmem'
  simp only [sub_apply_zero, sub_apply_one] at hmem'
  linarith

/-- A diagonal line contains every point whose coordinate sum equals that of one of its points. -/
theorem mem_of_sum_eq_of_isDiag {l : AffineSubspace ℝ Plane} (hd : IsDiag l) {p : Plane}
    (hp : p ∈ l) {q : Plane} (hs : q 0 + q 1 = p 0 + p 1) : q ∈ l := by
  have hmem : q - p ∈ l.direction := by
    rw [hd, mem_linexy0_direction]
    simp only [sub_apply_zero, sub_apply_one]
    linarith
  have h := AffineSubspace.vadd_mem_of_mem_direction hmem hp
  simpa using h

/-- Counting lemma: if four predicates are pairwise disjoint and exhaustive on a finset, the
cardinalities of the four filters add up to the cardinality of the finset. -/
theorem card_eq_sum_filters {α : Type*} (s : Finset α) (p q r t : α → Prop)
    [DecidablePred p] [DecidablePred q] [DecidablePred r] [DecidablePred t]
    (hpq : ∀ x, ¬ (p x ∧ q x)) (hpr : ∀ x, ¬ (p x ∧ r x)) (hpt : ∀ x, ¬ (p x ∧ t x))
    (hqr : ∀ x, ¬ (q x ∧ r x)) (hqt : ∀ x, ¬ (q x ∧ t x)) (hrt : ∀ x, ¬ (r x ∧ t x))
    (hex : ∀ x, p x ∨ q x ∨ r x ∨ t x) :
    s.card = (s.filter p).card + (s.filter q).card + (s.filter r).card + (s.filter t).card := by
  classical
  rw [Finset.card_eq_sum_ones, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have hx := hex x
  by_cases hp : p x <;> by_cases hq : q x <;> by_cases hr : r x <;> by_cases ht : t x <;>
    simp_all

/-- The vertical lines in a finite set of lines. -/
noncomputable def vertLines (lines : Finset (AffineSubspace ℝ Plane)) :
    Finset (AffineSubspace ℝ Plane) := by
  classical exact lines.filter IsVert

/-- The non-vertical lines in a finite set of lines. -/
noncomputable def nonVertLines (lines : Finset (AffineSubspace ℝ Plane)) :
    Finset (AffineSubspace ℝ Plane) := by
  classical exact lines.filter (fun l => ¬ IsVert l)

/-- The horizontal lines in a finite set of lines. -/
noncomputable def horizLines (lines : Finset (AffineSubspace ℝ Plane)) :
    Finset (AffineSubspace ℝ Plane) := by
  classical exact lines.filter IsHoriz

/-- The non-horizontal lines in a finite set of lines. -/
noncomputable def nonHorizLines (lines : Finset (AffineSubspace ℝ Plane)) :
    Finset (AffineSubspace ℝ Plane) := by
  classical exact lines.filter (fun l => ¬ IsHoriz l)

/-- The diagonal lines in a finite set of lines. -/
noncomputable def diagLines (lines : Finset (AffineSubspace ℝ Plane)) :
    Finset (AffineSubspace ℝ Plane) := by
  classical exact lines.filter IsDiag

/-- The non-diagonal lines in a finite set of lines. -/
noncomputable def nonDiagLines (lines : Finset (AffineSubspace ℝ Plane)) :
    Finset (AffineSubspace ℝ Plane) := by
  classical exact lines.filter (fun l => ¬ IsDiag l)

/-- The sunny lines in a finite set of lines. -/
noncomputable def sunnyLines (lines : Finset (AffineSubspace ℝ Plane)) :
    Finset (AffineSubspace ℝ Plane) := by
  classical exact lines.filter (fun l => Imo2025P1.Sunny l)

/-- The set of columns `a ∈ {1,…,n}` that some vertical line of `lines` meets. -/
noncomputable def vertCols (n : ℕ) (lines : Finset (AffineSubspace ℝ Plane)) : Finset ℕ := by
  classical exact (Finset.Icc 1 n).filter (fun a => ∃ l ∈ lines, IsVert l ∧ npt a 1 ∈ l)

/-- The set of rows `b ∈ {1,…,n}` that some horizontal line of `lines` meets. -/
noncomputable def horizRows (n : ℕ) (lines : Finset (AffineSubspace ℝ Plane)) : Finset ℕ := by
  classical exact (Finset.Icc 1 n).filter (fun b => ∃ l ∈ lines, IsHoriz l ∧ npt 1 b ∈ l)

/-- The set of coordinate sums `s ∈ {2,…,n+1}` that some diagonal line of `lines` meets. -/
noncomputable def diagSums (n : ℕ) (lines : Finset (AffineSubspace ℝ Plane)) : Finset ℕ := by
  classical exact (Finset.Icc 2 (n + 1)).filter (fun s => ∃ l ∈ lines, IsDiag l ∧ npt (s - 1) 1 ∈ l)

theorem mem_vertLines {lines : Finset (AffineSubspace ℝ Plane)} {l : AffineSubspace ℝ Plane} :
    l ∈ vertLines lines ↔ l ∈ lines ∧ IsVert l := by
  classical
  rw [vertLines]
  exact Finset.mem_filter

theorem mem_nonVertLines {lines : Finset (AffineSubspace ℝ Plane)}
    {l : AffineSubspace ℝ Plane} :
    l ∈ nonVertLines lines ↔ l ∈ lines ∧ ¬ IsVert l := by
  classical
  rw [nonVertLines]
  exact Finset.mem_filter

theorem mem_horizLines {lines : Finset (AffineSubspace ℝ Plane)}
    {l : AffineSubspace ℝ Plane} :
    l ∈ horizLines lines ↔ l ∈ lines ∧ IsHoriz l := by
  classical
  rw [horizLines]
  exact Finset.mem_filter

theorem mem_nonHorizLines {lines : Finset (AffineSubspace ℝ Plane)}
    {l : AffineSubspace ℝ Plane} :
    l ∈ nonHorizLines lines ↔ l ∈ lines ∧ ¬ IsHoriz l := by
  classical
  rw [nonHorizLines]
  exact Finset.mem_filter

theorem mem_diagLines {lines : Finset (AffineSubspace ℝ Plane)}
    {l : AffineSubspace ℝ Plane} :
    l ∈ diagLines lines ↔ l ∈ lines ∧ IsDiag l := by
  classical
  rw [diagLines]
  exact Finset.mem_filter

theorem mem_nonDiagLines {lines : Finset (AffineSubspace ℝ Plane)}
    {l : AffineSubspace ℝ Plane} :
    l ∈ nonDiagLines lines ↔ l ∈ lines ∧ ¬ IsDiag l := by
  classical
  rw [nonDiagLines]
  exact Finset.mem_filter

theorem mem_sunnyLines {lines : Finset (AffineSubspace ℝ Plane)}
    {l : AffineSubspace ℝ Plane} :
    l ∈ sunnyLines lines ↔ l ∈ lines ∧ Imo2025P1.Sunny l := by
  classical
  rw [sunnyLines]
  exact Finset.mem_filter

theorem mem_vertCols {n : ℕ} {lines : Finset (AffineSubspace ℝ Plane)} {a : ℕ} :
    a ∈ vertCols n lines ↔
      1 ≤ a ∧ a ≤ n ∧ ∃ l ∈ lines, IsVert l ∧ npt a 1 ∈ l := by
  classical
  rw [vertCols]
  exact Finset.mem_filter.trans ⟨fun h => ⟨(Finset.mem_Icc.mp h.1).1,
    (Finset.mem_Icc.mp h.1).2, h.2⟩, fun h => ⟨Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩, h.2.2⟩⟩

theorem mem_horizRows {n : ℕ} {lines : Finset (AffineSubspace ℝ Plane)} {b : ℕ} :
    b ∈ horizRows n lines ↔
      1 ≤ b ∧ b ≤ n ∧ ∃ l ∈ lines, IsHoriz l ∧ npt 1 b ∈ l := by
  classical
  rw [horizRows]
  exact Finset.mem_filter.trans ⟨fun h => ⟨(Finset.mem_Icc.mp h.1).1,
    (Finset.mem_Icc.mp h.1).2, h.2⟩, fun h => ⟨Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩, h.2.2⟩⟩

theorem mem_diagSums {n : ℕ} {lines : Finset (AffineSubspace ℝ Plane)} {s : ℕ} :
    s ∈ diagSums n lines ↔
      2 ≤ s ∧ s ≤ n + 1 ∧ ∃ l ∈ lines, IsDiag l ∧ npt (s - 1) 1 ∈ l := by
  classical
  rw [diagSums]
  exact Finset.mem_filter.trans ⟨fun h => ⟨(Finset.mem_Icc.mp h.1).1,
    (Finset.mem_Icc.mp h.1).2, h.2⟩, fun h => ⟨Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩, h.2.2⟩⟩

theorem card_vertLines_add_nonVert (lines : Finset (AffineSubspace ℝ Plane)) :
    (vertLines lines).card + (nonVertLines lines).card = lines.card := by
  classical
  rw [vertLines, nonVertLines]
  exact Finset.card_filter_add_card_filter_not IsVert

theorem card_horizLines_add_nonHoriz (lines : Finset (AffineSubspace ℝ Plane)) :
    (horizLines lines).card + (nonHorizLines lines).card = lines.card := by
  classical
  rw [horizLines, nonHorizLines]
  exact Finset.card_filter_add_card_filter_not IsHoriz

theorem card_diagLines_add_nonDiag (lines : Finset (AffineSubspace ℝ Plane)) :
    (diagLines lines).card + (nonDiagLines lines).card = lines.card := by
  classical
  rw [diagLines, nonDiagLines]
  exact Finset.card_filter_add_card_filter_not IsDiag

/-- If a finset `C ⊆ {1,…,n}` has at most `c` elements and every `a ∈ {1,…,n} \\ C` satisfies
`c + 1 ≤ a`, then `C = {1,…,c}`. -/
theorem eq_Icc_of_card_and_bound {n c : ℕ} {C : Finset ℕ}
    (hsub : C ⊆ Finset.Icc 1 n) (hc : c ≤ n)
    (hcard_le : C.card ≤ c)
    (hbound : ∀ a ∈ Finset.Icc 1 n, a ∉ C → c + 1 ≤ a) :
    C = Finset.Icc 1 c := by
  classical
  have hCn : C.card ≤ n := by
    have h := Finset.card_le_card hsub
    rwa [Nat.card_Icc] at h
  have hDsub : (Finset.Icc 1 n).filter (fun a => a ∉ C) ⊆ Finset.Icc (c + 1) n := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_Icc] at ha
    obtain ⟨⟨ha1, han⟩, haC⟩ := ha
    exact Finset.mem_Icc.mpr
      ⟨hbound a (Finset.mem_Icc.mpr ⟨ha1, han⟩) haC, han⟩
  have hDcard : ((Finset.Icc 1 n).filter (fun a => a ∉ C)).card = n - C.card := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 n)
      (p := fun a => a ∈ C)
    have hfilter : (Finset.Icc 1 n).filter (fun a => a ∈ C) = C := by
      apply Finset.Subset.antisymm
      · intro a ha
        exact (Finset.mem_filter.mp ha).2
      · intro a ha
        exact Finset.mem_filter.mpr ⟨hsub ha, ha⟩
    rw [hfilter, Nat.card_Icc] at hsplit
    omega
  have hDle : ((Finset.Icc 1 n).filter (fun a => a ∉ C)).card ≤ (Finset.Icc (c + 1) n).card :=
    Finset.card_le_card hDsub
  rw [hDcard, Nat.card_Icc] at hDle
  have hcard_ge : c ≤ C.card := by omega
  have hCcard : C.card = c := le_antisymm hcard_le hcard_ge
  have hEqSet : (Finset.Icc 1 n).filter (fun a => a ∉ C) = Finset.Icc (c + 1) n := by
    apply Finset.eq_of_subset_of_card_le hDsub
    rw [hDcard, Nat.card_Icc]
    omega
  ext a
  constructor
  · intro ha
    have han : a ∈ Finset.Icc 1 n := hsub ha
    rw [Finset.mem_Icc] at han ⊢
    refine ⟨han.1, ?_⟩
    by_cases hlt : a ≤ c
    · exact hlt
    · exfalso
      have ha2 : a ∈ Finset.Icc (c + 1) n := Finset.mem_Icc.mpr ⟨by omega, han.2⟩
      rw [← hEqSet, Finset.mem_filter] at ha2
      exact ha2.2 ha
  · intro ha
    rw [Finset.mem_Icc] at ha
    have haI : a ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨ha.1, by omega⟩
    by_cases haC : a ∈ C
    · exact haC
    · exfalso
      have ha2 : a ∈ Finset.Icc (c + 1) n := by
        rw [← hEqSet, Finset.mem_filter]
        exact ⟨haI, haC⟩
      rw [Finset.mem_Icc] at ha2
      omega

/-- **Vertical counting.**  If `n` distinct one-dimensional lines cover all lattice points of
the triangle `a, b ≥ 1`, `a + b ≤ n + 1`, then the `v` vertical lines among them are exactly the
columns `x = 1, …, x = v`: a column not covered by a vertical line is covered by the `n - v`
non-vertical lines, one point each. -/
theorem vertCols_eq {n : ℕ} {lines : Finset (AffineSubspace ℝ Plane)}
    (hcard : lines.card = n)
    (hfin : ∀ l ∈ lines, Module.finrank ℝ l.direction = 1)
    (hcover : ∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ n + 1 → ∃ l ∈ lines, npt a b ∈ l) :
    vertCols n lines = Finset.Icc 1 (vertLines lines).card := by
  classical
  set v := (vertLines lines).card with hv
  set C := vertCols n lines with hC
  -- `C ⊆ {1,…,n}`
  have hCsub : C ⊆ Finset.Icc 1 n := by
    intro a ha
    rw [hC, mem_vertCols] at ha
    exact Finset.mem_Icc.mpr ⟨ha.1, ha.2.1⟩
  -- at most `v` columns are met by vertical lines
  have hCle : C.card ≤ v := by
    have hP : ∀ a ∈ C, ∃ l ∈ lines, IsVert l ∧ npt a 1 ∈ l := by
      intro a ha
      rw [hC, mem_vertCols] at ha
      exact ha.2.2
    let g : {a // a ∈ C} → AffineSubspace ℝ Plane := fun a => Classical.choose (hP a.1 a.2)
    have hgspec : ∀ a : {a // a ∈ C}, g a ∈ lines ∧ IsVert (g a) ∧ npt a.1 1 ∈ g a :=
      fun a => Classical.choose_spec (hP a.1 a.2)
    have hgmap : Set.MapsTo g ↑C.attach ↑(vertLines lines) := by
      intro a _
      rw [Finset.mem_coe, mem_vertLines]
      exact ⟨(hgspec a).1, (hgspec a).2.1⟩
    have hginj : Set.InjOn g ↑C.attach := by
      intro a₁ _ a₂ _ heq
      by_cases hab : a₁ = a₂
      · exact hab
      · exfalso
        have hane : a₁.1 ≠ a₂.1 := fun h => hab (Subtype.ext h)
        have hq2 : npt a₂.1 1 ∈ g a₁ := by
          rw [heq]
          exact (hgspec a₂).2.2
        have hxreal : (a₁.1 : ℝ) = (a₂.1 : ℝ) := by
          have h := x_eq_of_mem_of_isVert (hgspec a₁).2.1 (hgspec a₁).2.2 hq2
          simpa using h
        exact hane (by exact_mod_cast hxreal)
    have hle := Finset.card_le_card_of_injOn g hgmap hginj
    rwa [Finset.card_attach] at hle
  -- a column not met by a vertical line has at most `n - v` points
  have hbound : ∀ a ∈ Finset.Icc 1 n, a ∉ C → n + 1 - a ≤ n - v := by
    intro a haI haCn
    rw [Finset.mem_Icc] at haI
    obtain ⟨ha1, han⟩ := haI
    set colIdx : Finset ℕ := Finset.Icc 1 (n + 1 - a) with hcolIdx
    have hP : ∀ b ∈ colIdx, ∃ l ∈ lines, npt a b ∈ l := by
      intro b hb
      rw [hcolIdx, Finset.mem_Icc] at hb
      exact hcover a b (by omega) (by omega) (by omega)
    let g : {b // b ∈ colIdx} → AffineSubspace ℝ Plane := fun b => Classical.choose (hP b.1 b.2)
    have hgspec : ∀ b : {b // b ∈ colIdx}, g b ∈ lines ∧ npt a b.1 ∈ g b :=
      fun b => Classical.choose_spec (hP b.1 b.2)
    have hgnot : ∀ b : {b // b ∈ colIdx}, ¬ IsVert (g b) := by
      intro b hv'
      have hmem : npt a 1 ∈ g b :=
        mem_of_x_eq_of_isVert hv' (hgspec b).2 (by simp)
      have haC : a ∈ C := by
        rw [hC, mem_vertCols]
        exact ⟨ha1, han, g b, (hgspec b).1, hv', hmem⟩
      exact haCn haC
    have hgmap : Set.MapsTo g ↑colIdx.attach ↑(nonVertLines lines) := by
      intro b _
      rw [Finset.mem_coe, mem_nonVertLines]
      exact ⟨(hgspec b).1, hgnot b⟩
    have hginj : Set.InjOn g ↑colIdx.attach := by
      intro b₁ _ b₂ _ heq
      by_cases hbb : b₁ = b₂
      · exact hbb
      · exfalso
        have hbne : b₁.1 ≠ b₂.1 := fun h => hbb (Subtype.ext h)
        have hq1 : npt a b₂.1 ∈ g b₁ := by
          rw [heq]
          exact (hgspec b₂).2
        have hx1 : (npt a b₁.1) 0 = (npt a b₂.1) 0 := by simp
        have hv' : IsVert (g b₁) :=
          isVert_of_mem_of_x_eq (l := g b₁) (p := npt a b₁.1) (q := npt a b₂.1)
            (hfin (g b₁) (hgspec b₁).1) (hgspec b₁).2 hq1 (npt_ne_iff.mpr hbne) hx1
        exact hgnot b₁ hv'
    have hle := Finset.card_le_card_of_injOn g hgmap hginj
    rw [Finset.card_attach, hcolIdx, Nat.card_Icc] at hle
    have hsplit := card_vertLines_add_nonVert lines
    rw [hcard] at hsplit
    omega
  have hvn : v ≤ n := by
    rw [hv]
    calc (vertLines lines).card ≤ lines.card := by
          rw [vertLines]; exact Finset.card_filter_le _ _
      _ = n := hcard
  have hCIcc : C = Finset.Icc 1 v := by
    refine eq_Icc_of_card_and_bound hCsub hvn hCle ?_
    intro a haI haC
    have := hbound a haI haC
    omega
  rw [hC] at hCIcc
  rw [← hCIcc, ← hC]

/-- **Horizontal counting.**  The `h` horizontal lines among `n` covering lines are exactly the
rows `y = 1, …, y = h`. -/
theorem horizRows_eq {n : ℕ} {lines : Finset (AffineSubspace ℝ Plane)}
    (hcard : lines.card = n)
    (hfin : ∀ l ∈ lines, Module.finrank ℝ l.direction = 1)
    (hcover : ∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ n + 1 → ∃ l ∈ lines, npt a b ∈ l) :
    horizRows n lines = Finset.Icc 1 (horizLines lines).card := by
  classical
  set h := (horizLines lines).card with hh
  set C := horizRows n lines with hC
  have hCsub : C ⊆ Finset.Icc 1 n := by
    intro b hb
    rw [hC, mem_horizRows] at hb
    exact Finset.mem_Icc.mpr ⟨hb.1, hb.2.1⟩
  have hCle : C.card ≤ h := by
    have hP : ∀ b ∈ C, ∃ l ∈ lines, IsHoriz l ∧ npt 1 b ∈ l := by
      intro b hb
      rw [hC, mem_horizRows] at hb
      exact hb.2.2
    let g : {b // b ∈ C} → AffineSubspace ℝ Plane := fun b => Classical.choose (hP b.1 b.2)
    have hgspec : ∀ b : {b // b ∈ C}, g b ∈ lines ∧ IsHoriz (g b) ∧ npt 1 b.1 ∈ g b :=
      fun b => Classical.choose_spec (hP b.1 b.2)
    have hgmap : Set.MapsTo g ↑C.attach ↑(horizLines lines) := by
      intro b _
      rw [Finset.mem_coe, mem_horizLines]
      exact ⟨(hgspec b).1, (hgspec b).2.1⟩
    have hginj : Set.InjOn g ↑C.attach := by
      intro b₁ _ b₂ _ heq
      by_cases hbb : b₁ = b₂
      · exact hbb
      · exfalso
        have hbne : b₁.1 ≠ b₂.1 := fun h => hbb (Subtype.ext h)
        have hq2 : npt 1 b₂.1 ∈ g b₁ := by
          rw [heq]
          exact (hgspec b₂).2.2
        have hyreal : (b₁.1 : ℝ) = (b₂.1 : ℝ) := by
          have h := y_eq_of_mem_of_isHoriz (hgspec b₁).2.1 (hgspec b₁).2.2 hq2
          simpa using h
        exact hbne (by exact_mod_cast hyreal)
    have hle := Finset.card_le_card_of_injOn g hgmap hginj
    rwa [Finset.card_attach] at hle
  have hbound : ∀ b ∈ Finset.Icc 1 n, b ∉ C → n + 1 - b ≤ n - h := by
    intro b hbI hbCn
    rw [Finset.mem_Icc] at hbI
    obtain ⟨hb1, hbn⟩ := hbI
    set rowIdx : Finset ℕ := Finset.Icc 1 (n + 1 - b) with hrowIdx
    have hP : ∀ a ∈ rowIdx, ∃ l ∈ lines, npt a b ∈ l := by
      intro a ha
      rw [hrowIdx, Finset.mem_Icc] at ha
      exact hcover a b (by omega) (by omega) (by omega)
    let g : {a // a ∈ rowIdx} → AffineSubspace ℝ Plane := fun a => Classical.choose (hP a.1 a.2)
    have hgspec : ∀ a : {a // a ∈ rowIdx}, g a ∈ lines ∧ npt a.1 b ∈ g a :=
      fun a => Classical.choose_spec (hP a.1 a.2)
    have hgnot : ∀ a : {a // a ∈ rowIdx}, ¬ IsHoriz (g a) := by
      intro a hh'
      have hmem : npt 1 b ∈ g a :=
        mem_of_y_eq_of_isHoriz hh' (hgspec a).2 (by simp)
      have hbC : b ∈ C := by
        rw [hC, mem_horizRows]
        exact ⟨hb1, hbn, g a, (hgspec a).1, hh', hmem⟩
      exact hbCn hbC
    have hgmap : Set.MapsTo g ↑rowIdx.attach ↑(nonHorizLines lines) := by
      intro a _
      rw [Finset.mem_coe, mem_nonHorizLines]
      exact ⟨(hgspec a).1, hgnot a⟩
    have hginj : Set.InjOn g ↑rowIdx.attach := by
      intro a₁ _ a₂ _ heq
      by_cases haa : a₁ = a₂
      · exact haa
      · exfalso
        have hane : a₁.1 ≠ a₂.1 := fun h => haa (Subtype.ext h)
        have hq1 : npt a₂.1 b ∈ g a₁ := by
          rw [heq]
          exact (hgspec a₂).2
        have hy1 : (npt a₁.1 b) 1 = (npt a₂.1 b) 1 := by simp
        have hv' : IsHoriz (g a₁) :=
          isHoriz_of_mem_of_y_eq (l := g a₁) (p := npt a₁.1 b) (q := npt a₂.1 b)
            (hfin (g a₁) (hgspec a₁).1) (hgspec a₁).2 hq1 (npt_ne_of_left_ne hane) hy1
        exact hgnot a₁ hv'
    have hle := Finset.card_le_card_of_injOn g hgmap hginj
    rw [Finset.card_attach, hrowIdx, Nat.card_Icc] at hle
    have hsplit := card_horizLines_add_nonHoriz lines
    rw [hcard] at hsplit
    omega
  have hhn : h ≤ n := by
    rw [hh]
    calc (horizLines lines).card ≤ lines.card := by
          rw [horizLines]; exact Finset.card_filter_le _ _
      _ = n := hcard
  have hCIcc : C = Finset.Icc 1 h := by
    refine eq_Icc_of_card_and_bound hCsub hhn hCle ?_
    intro b hbI hbC
    have := hbound b hbI hbC
    omega
  rw [hC] at hCIcc
  rw [← hCIcc, ← hC]

/-- If a finset `C ⊆ {2,…,n+1}` has at most `n + 2 - c` elements and every `s ∈ {2,…,n+1} \ C`
satisfies `s ≤ c - 1`, then `C = {c,…,n+1}`. -/
theorem eq_Icc_of_card_and_upper {n c : ℕ} {C : Finset ℕ}
    (hsub : C ⊆ Finset.Icc 2 (n + 1)) (hc2 : 2 ≤ c) (hcn : c ≤ n + 2)
    (hcard_le : C.card ≤ n + 2 - c)
    (hbound : ∀ s ∈ Finset.Icc 2 (n + 1), s ∉ C → s ≤ c - 1) :
    C = Finset.Icc c (n + 1) := by
  classical
  have hCn : C.card ≤ n := by
    have h := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h
    omega
  have hDsub : (Finset.Icc 2 (n + 1)).filter (fun s => s ∉ C) ⊆ Finset.Icc 2 (c - 1) := by
    intro s hs
    rw [Finset.mem_filter, Finset.mem_Icc] at hs
    obtain ⟨⟨hs2, hsn⟩, hsC⟩ := hs
    exact Finset.mem_Icc.mpr
      ⟨hs2, hbound s (Finset.mem_Icc.mpr ⟨hs2, hsn⟩) hsC⟩
  have hDcard : ((Finset.Icc 2 (n + 1)).filter (fun s => s ∉ C)).card = n - C.card := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.Icc 2 (n + 1))
      (p := fun s => s ∈ C)
    have hfilter : (Finset.Icc 2 (n + 1)).filter (fun s => s ∈ C) = C := by
      apply Finset.Subset.antisymm
      · intro s hs
        exact (Finset.mem_filter.mp hs).2
      · intro s hs
        exact Finset.mem_filter.mpr ⟨hsub hs, hs⟩
    rw [hfilter, Nat.card_Icc] at hsplit
    omega
  have hDle := Finset.card_le_card hDsub
  rw [hDcard, Nat.card_Icc] at hDle
  have hCcard : C.card = n + 2 - c := by omega
  have hEqSet : (Finset.Icc 2 (n + 1)).filter (fun s => s ∉ C) = Finset.Icc 2 (c - 1) := by
    apply Finset.eq_of_subset_of_card_le hDsub
    rw [hDcard, Nat.card_Icc, hCcard]
    omega
  ext s
  constructor
  · intro hs
    have hsn : s ∈ Finset.Icc 2 (n + 1) := hsub hs
    rw [Finset.mem_Icc] at hsn ⊢
    refine ⟨?_, hsn.2⟩
    by_cases hsc : c ≤ s
    · exact hsc
    · exfalso
      have hs2 : s ∈ Finset.Icc 2 (c - 1) :=
        Finset.mem_Icc.mpr ⟨hsn.1, by omega⟩
      have hsD : s ∈ (Finset.Icc 2 (n + 1)).filter (fun s => s ∉ C) := by
        rw [hEqSet]
        exact hs2
      exact (Finset.mem_filter.mp hsD).2 hs
  · intro hs
    rw [Finset.mem_Icc] at hs
    have hsI : s ∈ Finset.Icc 2 (n + 1) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    by_cases hsC : s ∈ C
    · exact hsC
    · exfalso
      have hs2 : s ∈ Finset.Icc 2 (c - 1) := by
        rw [← hEqSet, Finset.mem_filter]
        exact ⟨hsI, hsC⟩
      rw [Finset.mem_Icc] at hs2
      omega

/-- **Diagonal counting.**  The `d` diagonal lines among `n` covering lines are exactly the
diagonals `x + y = n + 2 - d, …, x + y = n + 1`. -/
theorem diagSums_eq {n : ℕ} {lines : Finset (AffineSubspace ℝ Plane)}
    (hcard : lines.card = n)
    (hfin : ∀ l ∈ lines, Module.finrank ℝ l.direction = 1)
    (hcover : ∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ n + 1 → ∃ l ∈ lines, npt a b ∈ l) :
    diagSums n lines = Finset.Icc (n + 2 - (diagLines lines).card) (n + 1) := by
  classical
  set d := (diagLines lines).card with hd
  set C := diagSums n lines with hC
  have hCsub : C ⊆ Finset.Icc 2 (n + 1) := by
    intro s hs
    rw [hC, mem_diagSums] at hs
    exact Finset.mem_Icc.mpr ⟨hs.1, hs.2.1⟩
  have hCle : C.card ≤ d := by
    have hP : ∀ s ∈ C, ∃ l ∈ lines, IsDiag l ∧ npt (s - 1) 1 ∈ l := by
      intro s hs
      rw [hC, mem_diagSums] at hs
      exact hs.2.2
    let g : {s // s ∈ C} → AffineSubspace ℝ Plane := fun s => Classical.choose (hP s.1 s.2)
    have hgspec : ∀ s : {s // s ∈ C}, g s ∈ lines ∧ IsDiag (g s) ∧ npt (s.1 - 1) 1 ∈ g s :=
      fun s => Classical.choose_spec (hP s.1 s.2)
    have hgmap : Set.MapsTo g ↑C.attach ↑(diagLines lines) := by
      intro s _
      rw [Finset.mem_coe, mem_diagLines]
      exact ⟨(hgspec s).1, (hgspec s).2.1⟩
    have hginj : Set.InjOn g ↑C.attach := by
      intro s₁ _ s₂ _ heq
      by_cases hss : s₁ = s₂
      · exact hss
      · exfalso
        have hsne : s₁.1 ≠ s₂.1 := fun h => hss (Subtype.ext h)
        have hs1 : 2 ≤ s₁.1 := (Finset.mem_Icc.mp (hCsub s₁.2)).1
        have hs2 : 2 ≤ s₂.1 := (Finset.mem_Icc.mp (hCsub s₂.2)).1
        have hq2 : npt (s₂.1 - 1) 1 ∈ g s₁ := by
          rw [heq]
          exact (hgspec s₂).2.2
        have hsum : ((s₁.1 - 1 : ℕ) : ℝ) + 1 = ((s₂.1 - 1 : ℕ) : ℝ) + 1 := by
          have h := sum_eq_of_mem_of_isDiag (hgspec s₁).2.1 (hgspec s₁).2.2 hq2
          simpa using h
        have hcast : ((s₁.1 - 1 : ℕ) : ℝ) = ((s₂.1 - 1 : ℕ) : ℝ) := by linarith
        have hnat : s₁.1 - 1 = s₂.1 - 1 := by exact_mod_cast hcast
        exact hsne (by omega)
    have hle := Finset.card_le_card_of_injOn g hgmap hginj
    rwa [Finset.card_attach] at hle
  have hbound : ∀ s ∈ Finset.Icc 2 (n + 1), s ∉ C → s ≤ n + 1 - d := by
    intro s hsI hsCn
    rw [Finset.mem_Icc] at hsI
    obtain ⟨hs2, hsn⟩ := hsI
    set diagIdx : Finset ℕ := Finset.Icc 1 (s - 1) with hdiagIdx
    have hP : ∀ b ∈ diagIdx, ∃ l ∈ lines, npt (s - b) b ∈ l := by
      intro b hb
      rw [hdiagIdx, Finset.mem_Icc] at hb
      exact hcover (s - b) b (by omega) (by omega) (by omega)
    let g : {b // b ∈ diagIdx} → AffineSubspace ℝ Plane := fun b =>
      Classical.choose (hP b.1 b.2)
    have hgspec : ∀ b : {b // b ∈ diagIdx}, g b ∈ lines ∧ npt (s - b.1) b.1 ∈ g b :=
      fun b => Classical.choose_spec (hP b.1 b.2)
    have hgnot : ∀ b : {b // b ∈ diagIdx}, ¬ IsDiag (g b) := by
      intro b hd'
      have hb_mem : b.1 ∈ Finset.Icc 1 (s - 1) := by
        rw [← hdiagIdx]
        exact b.2
      have hb_le : b.1 ≤ s - 1 := (Finset.mem_Icc.mp hb_mem).2
      have hsum_eq : (npt (s - 1) 1 : Plane) 0 + (npt (s - 1) 1 : Plane) 1
          = (npt (s - b.1) b.1 : Plane) 0 + (npt (s - b.1) b.1 : Plane) 1 := by
        rw [npt_sum_eq s 1 (by omega), npt_sum_eq s b.1 (by omega)]
      have hmem : npt (s - 1) 1 ∈ g b :=
        mem_of_sum_eq_of_isDiag hd' (hgspec b).2 hsum_eq
      have hsC : s ∈ C := by
        rw [hC, mem_diagSums]
        exact ⟨hs2, hsn, g b, (hgspec b).1, hd', hmem⟩
      exact hsCn hsC
    have hgmap : Set.MapsTo g ↑diagIdx.attach ↑(nonDiagLines lines) := by
      intro b _
      rw [Finset.mem_coe, mem_nonDiagLines]
      exact ⟨(hgspec b).1, hgnot b⟩
    have hginj : Set.InjOn g ↑diagIdx.attach := by
      intro b₁ _ b₂ _ heq
      by_cases hbb : b₁ = b₂
      · exact hbb
      · exfalso
        have hbne : b₁.1 ≠ b₂.1 := fun h => hbb (Subtype.ext h)
        have hb1_mem : b₁.1 ∈ Finset.Icc 1 (s - 1) := by
          rw [← hdiagIdx]
          exact b₁.2
        have hb2_mem : b₂.1 ∈ Finset.Icc 1 (s - 1) := by
          rw [← hdiagIdx]
          exact b₂.2
        have hb1_le : b₁.1 ≤ s - 1 := (Finset.mem_Icc.mp hb1_mem).2
        have hb2_le : b₂.1 ≤ s - 1 := (Finset.mem_Icc.mp hb2_mem).2
        have hq1 : npt (s - b₂.1) b₂.1 ∈ g b₁ := by
          rw [heq]
          exact (hgspec b₂).2
        have hsum_eq : (npt (s - b₁.1) b₁.1 : Plane) 0 + (npt (s - b₁.1) b₁.1 : Plane) 1
            = (npt (s - b₂.1) b₂.1 : Plane) 0 + (npt (s - b₂.1) b₂.1 : Plane) 1 := by
          rw [npt_sum_eq s b₁.1 (by omega), npt_sum_eq s b₂.1 (by omega)]
        have hneq : (npt (s - b₁.1) b₁.1 : Plane) ≠ npt (s - b₂.1) b₂.1 :=
          npt_ne_of_right_ne hbne
        have hv' : IsDiag (g b₁) :=
          isDiag_of_mem_of_sum_eq (l := g b₁) (p := npt (s - b₁.1) b₁.1)
            (q := npt (s - b₂.1) b₂.1) (hfin (g b₁) (hgspec b₁).1)
            (hgspec b₁).2 hq1 hneq hsum_eq
        exact hgnot b₁ hv'
    have hle := Finset.card_le_card_of_injOn g hgmap hginj
    rw [Finset.card_attach, hdiagIdx, Nat.card_Icc] at hle
    have hsplit := card_diagLines_add_nonDiag lines
    rw [hcard] at hsplit
    omega
  have hdn : d ≤ n := by
    rw [hd]
    calc (diagLines lines).card ≤ lines.card := by
          rw [diagLines]; exact Finset.card_filter_le _ _
      _ = n := hcard
  have hcn2 : 2 ≤ n + 2 - d := by omega
  have hcn : n + 2 - d ≤ n + 2 := by omega
  have hCIcc : C = Finset.Icc (n + 2 - d) (n + 1) := by
    refine eq_Icc_of_card_and_upper hCsub hcn2 hcn ?_ ?_
    · omega
    · intro s hsI hsC
      have := hbound s hsI hsC
      omega
  rw [hC] at hCIcc
  rw [← hCIcc, ← hC]

end

end Submission.Obl.sunny_structure

open Submission.Obl.sunny_structure

theorem Submission.sunny_structure : ∀ (n : ℕ) (lines : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))), 3 ≤ n → lines.card = n → (∀ l ∈ lines, Module.finrank ℝ l.direction = 1) → (∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ n + 1 → ∃ l ∈ lines, !₂[(a : ℝ), (b : ℝ)] ∈ l) → ∃ v h d : ℕ, ∃ S : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))), S ⊆ lines ∧ (∀ l ∈ S, Imo2025P1.Sunny l) ∧ (∀ l ∈ lines, Imo2025P1.Sunny l → l ∈ S) ∧ S.card + v + h + d = n ∧ (∀ a b : ℕ, 0 < a → 0 < b → v < a → h < b → a + b + d ≤ n + 1 → ∃ l ∈ S, !₂[(a : ℝ), (b : ℝ)] ∈ l) := by
  intro n lines hn hcard hfin hcover
  classical
  have hcover' : ∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ n + 1 → ∃ l ∈ lines, npt a b ∈ l :=
    fun a b ha hb hab => hcover a b ha hb hab
  set v := (vertLines lines).card with hv
  set h := (horizLines lines).card with hh
  set d := (diagLines lines).card with hd
  set S : Finset (AffineSubspace ℝ Plane) := lines.filter (fun l => Imo2025P1.Sunny l) with hS
  refine ⟨v, h, d, S, ?hsub, ?hsunny, ?hall, ?hcardeq, ?hres⟩
  · -- `S ⊆ lines`
    rw [hS]
    exact Finset.filter_subset _ _
  · -- every line in `S` is sunny
    intro l hl
    rw [hS] at hl
    exact (Finset.mem_filter.mp hl).2
  · -- every sunny line of `lines` is in `S`
    intro l hl hs
    rw [hS]
    exact Finset.mem_filter.mpr ⟨hl, hs⟩
  · -- `S.card + v + h + d = n`
    have hdisjHV : ∀ l, ¬ (IsHoriz l ∧ IsVert l) := by
      intro l hcon
      exact yAxis_ne_xAxis (by rw [← hcon.2, hcon.1])
    have hdisjHD : ∀ l, ¬ (IsHoriz l ∧ IsDiag l) := by
      intro l hcon
      exact xAxis_ne_linexy0 (by rw [← hcon.2, hcon.1])
    have hdisjHS : ∀ l, ¬ (IsHoriz l ∧ Imo2025P1.Sunny l) := by
      intro l hcon
      exact hcon.2.1 ((parallel_iff_direction_ne_bot xAxis_direction_ne_bot).mpr hcon.1)
    have hdisjVD : ∀ l, ¬ (IsVert l ∧ IsDiag l) := by
      intro l hcon
      exact yAxis_ne_linexy0 (by rw [← hcon.2, hcon.1])
    have hdisjVS : ∀ l, ¬ (IsVert l ∧ Imo2025P1.Sunny l) := by
      intro l hcon
      exact hcon.2.2.1 ((parallel_iff_direction_ne_bot yAxis_direction_ne_bot).mpr hcon.1)
    have hdisjDS : ∀ l, ¬ (IsDiag l ∧ Imo2025P1.Sunny l) := by
      intro l hcon
      exact hcon.2.2.2 ((parallel_iff_direction_ne_bot linexy0_direction_ne_bot).mpr hcon.1)
    have hexh : ∀ l, IsHoriz l ∨ IsVert l ∨ IsDiag l ∨ Imo2025P1.Sunny l := by
      intro l
      by_cases h1 : IsHoriz l
      · exact Or.inl h1
      by_cases h2 : IsVert l
      · exact Or.inr (Or.inl h2)
      by_cases h3 : IsDiag l
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr ((sunny_iff_all l).mpr ⟨h1, h2, h3⟩)))
    have hpart := card_eq_sum_filters lines IsHoriz IsVert IsDiag
      (fun l => Imo2025P1.Sunny l) hdisjHV hdisjHD hdisjHS hdisjVD hdisjVS hdisjDS hexh
    have hVeq : (lines.filter IsVert).card = v := by rw [hv]; rfl
    have hHeq : (lines.filter IsHoriz).card = h := by rw [hh]; rfl
    have hDeq : (lines.filter IsDiag).card = d := by rw [hd]; rfl
    have hSeq : (lines.filter (fun l => Imo2025P1.Sunny l)).card = S.card := by rw [hS]
    rw [hcard, hVeq, hHeq, hDeq, hSeq] at hpart
    omega
  · -- the residual triangle is covered by `S`
    intro a b ha hb hva hhb habd
    have hsum : a + b ≤ n + 1 := by omega
    obtain ⟨l, hl, hpl⟩ := hcover a b ha hb hsum
    have hpl' : npt a b ∈ l := hpl
    have han : a ≤ n := by omega
    have hbn : b ≤ n := by omega
    have hnotH : ¬ IsHoriz l := by
      intro hH
      have hmem : npt 1 b ∈ l :=
        mem_of_y_eq_of_isHoriz hH hpl' (by simp)
      have hbC : b ∈ horizRows n lines := by
        rw [mem_horizRows]
        exact ⟨hb, hbn, l, hl, hH, hmem⟩
      rw [horizRows_eq (n := n) (lines := lines) hcard hfin hcover'] at hbC
      have := (Finset.mem_Icc.mp hbC).2
      omega
    have hnotV : ¬ IsVert l := by
      intro hV
      have hmem : npt a 1 ∈ l :=
        mem_of_x_eq_of_isVert hV hpl' (by simp)
      have haC : a ∈ vertCols n lines := by
        rw [mem_vertCols]
        exact ⟨ha, han, l, hl, hV, hmem⟩
      rw [vertCols_eq (n := n) (lines := lines) hcard hfin hcover'] at haC
      have := (Finset.mem_Icc.mp haC).2
      omega
    have hnotD : ¬ IsDiag l := by
      intro hD
      have hs_eq : (npt (a + b - 1) 1 : Plane) 0 + (npt (a + b - 1) 1 : Plane) 1
          = (npt a b : Plane) 0 + (npt a b : Plane) 1 := by
        rw [npt_sum_eq (a + b) 1 (by omega)]
        simp only [npt_apply_zero, npt_apply_one]
        push_cast
        ring
      have hmem : npt (a + b - 1) 1 ∈ l :=
        mem_of_sum_eq_of_isDiag hD hpl' hs_eq
      have hsC : a + b ∈ diagSums n lines := by
        rw [mem_diagSums]
        exact ⟨by omega, by omega, l, hl, hD, hmem⟩
      rw [diagSums_eq (n := n) (lines := lines) hcard hfin hcover'] at hsC
      have := (Finset.mem_Icc.mp hsC).1
      omega
    refine ⟨l, ?_, hpl'⟩
    rw [hS]
    exact Finset.mem_filter.mpr ⟨hl, (sunny_iff_all l).mpr ⟨hnotH, hnotV, hnotD⟩⟩
