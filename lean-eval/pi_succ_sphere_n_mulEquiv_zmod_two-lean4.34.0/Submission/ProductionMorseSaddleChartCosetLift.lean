import Submission.ProductionMorseSaddleBandMarkingExistence

/-!
# From one chart-coset angle lift to a saddle band winding realization

`Submission.ProductionMorseSaddleBandWinding` evaluates the band comparison
loop of a saddle band marking from a `SaddleBandWindingRealization`: eight
separate angle lifts, one per constituent arc, with matching endpoints.
Geometrically, however, the embedded saddle chart produces a *single*
statement: the whole band boundary loop stays inside one chart coset
`U · SO(2) · V` and its block angle admits one continuous lift of odd
winding.

This file supplies the missing converse bookkeeping, so that the single
global statement is enough:

* **Splitting a lift across a concatenation.**  `lift_trans_left` and
  `lift_trans_right` cut a pointwise lift of `p.trans q` along a
  `Set.Icc.convexComb` reparametrization into pointwise lifts of `p` and of
  `q` along the two halves.  The right half is deduced from the left one by
  reversal (`Path.trans_symm` and `Set.Icc.convexComb_symm`), so only one
  interval computation occurs.

* **The eight dyadic marks.**  `bandMark1, …, bandMark7` are the seven
  interior eighths of the unit interval.  Applying the two splitting lemmas
  three times along the binary tree of the band comparison word
  `((L₁⁻¹ ∙ c₁) ∙ (B₁ ∙ c₂⁻¹)) ∙ ((L₂⁻¹ ∙ c₃) ∙ (B₂ ∙ c₀⁻¹))` distributes a
  global lift onto exactly the eight arcs of `SaddleBandWindingRealization`,
  each along its own eighth.

* **The converse constructor.**  `SaddleBandWindingRealization.ofCosetLift`
  builds a complete realization from chart frames `U`, `V`, one continuous
  angle `θ : C(I, ℝ)`, one odd integer `k` with `θ 1 = θ 0 + 2πk`, and the
  single pointwise identity `bandLoop t = so2Coset U V (θ t)`.  The angle
  arcs are the eight `Path.subpath` pieces of `θ`.

* **The model block.**  `modelFrameUnit_saddle_circle_eq_rotBlock` finally
  connects Pontryagin's formula (13) at a saddle to the `SO(2)` block used
  by `so2Point`/`so2Coset`: the planar frame unit at circle position `a` is
  the first row of `rotBlock 2 a`.  `standardModelSaddleBandRealization`'s
  angle ledger is then literally the four-quarter ledger
  `saddleQuarterIncrement` of `Submission.MorseEvents`
  (`standardModelSaddleBandRealization_quarter_ledger`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

open scoped unitInterval

namespace Submission

/-! ## Splitting a pointwise lift across a concatenation -/

/-- **Left half of a lift.**  If the concatenation `p.trans q` is pointwise
the value of `Φ` along the convex combination from `u` to `w`, and `v` is
the midpoint of `u` and `w`, then `p` is pointwise the value of `Φ` along
the convex combination from `u` to `v`. -/
theorem lift_trans_left {X : Type*} [TopologicalSpace X] {x y z : X}
    (Φ : I → X) {p : Path x y} {q : Path y z} {u v w : I}
    (hmid : 2 * (v : ℝ) = (u : ℝ) + (w : ℝ))
    (h : ∀ t : I, (p.trans q) t = Φ (Set.Icc.convexComb u w t)) :
    ∀ t : I, p t = Φ (Set.Icc.convexComb u v t) := by
  intro t
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  obtain ⟨s, hcoe⟩ : ∃ s : I, (s : ℝ) = (t : ℝ) / 2 :=
    ⟨⟨(t : ℝ) / 2, ⟨by linarith, by linarith⟩⟩, rfl⟩
  have hle : (s : ℝ) ≤ 1 / 2 := by rw [hcoe]; linarith
  have h1 : (p.trans q) s = p t := by
    rw [Path.trans_apply, dite_eq_left hle]
    refine congrArg _ (Subtype.ext ?_)
    show 2 * (s : ℝ) = (t : ℝ)
    rw [hcoe]; ring
  have h2 : Set.Icc.convexComb u w s = Set.Icc.convexComb u v t := by
    refine Subtype.ext ?_
    rw [Set.Icc.coe_convexComb, Set.Icc.coe_convexComb, hcoe]
    have hv : (v : ℝ) = ((u : ℝ) + (w : ℝ)) / 2 := by linarith
    rw [hv]; ring
  rw [← h1, h s, h2]

/-- **Right half of a lift.**  The mirror statement of `lift_trans_left`,
obtained from it by reversing both the path and the interval. -/
theorem lift_trans_right {X : Type*} [TopologicalSpace X] {x y z : X}
    (Φ : I → X) {p : Path x y} {q : Path y z} {u v w : I}
    (hmid : 2 * (v : ℝ) = (u : ℝ) + (w : ℝ))
    (h : ∀ t : I, (p.trans q) t = Φ (Set.Icc.convexComb u w t)) :
    ∀ t : I, q t = Φ (Set.Icc.convexComb v w t) := by
  have hmid' : 2 * (v : ℝ) = (w : ℝ) + (u : ℝ) := by linarith
  have h' : ∀ t : I, (q.symm.trans p.symm) t
      = Φ (Set.Icc.convexComb w u t) := by
    intro t
    have hstep : (q.symm.trans p.symm) t
        = (p.trans q) (unitInterval.symm t) := by
      rw [← Path.trans_symm]
      rfl
    rw [hstep, h, Set.Icc.convexComb_symm]
  have hq := lift_trans_left Φ (p := q.symm) (q := p.symm)
    (u := w) (v := v) (w := u) hmid' h'
  intro t
  have hqt := hq (unitInterval.symm t)
  rw [Set.Icc.convexComb_symm] at hqt
  have hback : q.symm (unitInterval.symm t) = q t := by
    show q (unitInterval.symm (unitInterval.symm t)) = q t
    rw [unitInterval.symm_symm]
  rw [← hback, hqt]

/-! ## The seven interior dyadic marks -/

/-- The mark `1/8` of the unit interval. -/
def bandMark1 : I := ⟨1 / 8, by constructor <;> norm_num⟩
/-- The mark `2/8` of the unit interval. -/
def bandMark2 : I := ⟨2 / 8, by constructor <;> norm_num⟩
/-- The mark `3/8` of the unit interval. -/
def bandMark3 : I := ⟨3 / 8, by constructor <;> norm_num⟩
/-- The mark `4/8` of the unit interval. -/
def bandMark4 : I := ⟨4 / 8, by constructor <;> norm_num⟩
/-- The mark `5/8` of the unit interval. -/
def bandMark5 : I := ⟨5 / 8, by constructor <;> norm_num⟩
/-- The mark `6/8` of the unit interval. -/
def bandMark6 : I := ⟨6 / 8, by constructor <;> norm_num⟩
/-- The mark `7/8` of the unit interval. -/
def bandMark7 : I := ⟨7 / 8, by constructor <;> norm_num⟩

@[simp] theorem coe_bandMark1 : ((bandMark1 : I) : ℝ) = 1 / 8 := rfl
@[simp] theorem coe_bandMark2 : ((bandMark2 : I) : ℝ) = 2 / 8 := rfl
@[simp] theorem coe_bandMark3 : ((bandMark3 : I) : ℝ) = 3 / 8 := rfl
@[simp] theorem coe_bandMark4 : ((bandMark4 : I) : ℝ) = 4 / 8 := rfl
@[simp] theorem coe_bandMark5 : ((bandMark5 : I) : ℝ) = 5 / 8 := rfl
@[simp] theorem coe_bandMark6 : ((bandMark6 : I) : ℝ) = 6 / 8 := rfl
@[simp] theorem coe_bandMark7 : ((bandMark7 : I) : ℝ) = 7 / 8 := rfl

theorem bandMark_mid_4 :
    2 * ((bandMark4 : I) : ℝ) = ((0 : I) : ℝ) + ((1 : I) : ℝ) := by
  rw [coe_bandMark4, Set.Icc.coe_zero, Set.Icc.coe_one]; norm_num

theorem bandMark_mid_2 :
    2 * ((bandMark2 : I) : ℝ) = ((0 : I) : ℝ) + ((bandMark4 : I) : ℝ) := by
  rw [coe_bandMark2, coe_bandMark4, Set.Icc.coe_zero]; norm_num

theorem bandMark_mid_6 :
    2 * ((bandMark6 : I) : ℝ) = ((bandMark4 : I) : ℝ) + ((1 : I) : ℝ) := by
  rw [coe_bandMark6, coe_bandMark4, Set.Icc.coe_one]; norm_num

theorem bandMark_mid_1 :
    2 * ((bandMark1 : I) : ℝ) = ((0 : I) : ℝ) + ((bandMark2 : I) : ℝ) := by
  rw [coe_bandMark1, coe_bandMark2, Set.Icc.coe_zero]; norm_num

theorem bandMark_mid_3 :
    2 * ((bandMark3 : I) : ℝ)
      = ((bandMark2 : I) : ℝ) + ((bandMark4 : I) : ℝ) := by
  rw [coe_bandMark3, coe_bandMark2, coe_bandMark4]; norm_num

theorem bandMark_mid_5 :
    2 * ((bandMark5 : I) : ℝ)
      = ((bandMark4 : I) : ℝ) + ((bandMark6 : I) : ℝ) := by
  rw [coe_bandMark5, coe_bandMark4, coe_bandMark6]; norm_num

theorem bandMark_mid_7 :
    2 * ((bandMark7 : I) : ℝ) = ((bandMark6 : I) : ℝ) + ((1 : I) : ℝ) := by
  rw [coe_bandMark7, coe_bandMark6, Set.Icc.coe_one]; norm_num

/-! ## Continuous maps as paths -/

/-- A continuous map on the unit interval, read as a path between its two
endpoint values. -/
def cmPath {X : Type*} [TopologicalSpace X] (f : C(I, X)) : Path (f 0) (f 1) where
  toContinuousMap := f
  source' := rfl
  target' := rfl

@[simp] theorem cmPath_apply {X : Type*} [TopologicalSpace X]
    (f : C(I, X)) (t : I) : cmPath f t = f t := rfl

/-! ## The converse constructor -/

variable {m : ℕ}

/-- **One global chart-coset lift suffices.**  A band comparison loop that
stays inside a single chart coset `U · SO(2) · V` and whose block angle
admits one continuous lift `θ` of odd winding `k` carries a complete
`SaddleBandWindingRealization`: the eight arc angle lifts are the eight
`Path.subpath` eighths of `θ`.

This is the converse bookkeeping to
`SaddleBandWindingRealization.band_class_eq`, and is the form in which the
embedded saddle chart actually produces the half-twist: the frame along the
whole band boundary is chart-conjugate to the planar model rotation, so
there is one angle function, not eight. -/
def SaddleBandWindingRealization.ofCosetLift
    {afterMark₀ afterMark₁ afterMark₂ afterMark₃
      beforeMark₀ beforeMark₁ beforeMark₂ beforeMark₃ : SOGroup m}
    {beforeLocal₁ : Path beforeMark₁ beforeMark₀}
    {beforeLocal₂ : Path beforeMark₃ beforeMark₂}
    {afterBand₁ : Path afterMark₁ afterMark₂}
    {afterBand₂ : Path afterMark₃ afterMark₀}
    {connector₀ : Path beforeMark₀ afterMark₀}
    {connector₁ : Path beforeMark₁ afterMark₁}
    {connector₂ : Path beforeMark₂ afterMark₂}
    {connector₃ : Path beforeMark₃ afterMark₃}
    (U V : SOGroup m) (θ : C(I, ℝ)) (k : ℤ) (hk : Odd k)
    (hθ : θ 1 = θ 0 + 2 * Real.pi * k)
    (hlift : ∀ t : I,
      (((beforeLocal₁.symm.trans connector₁).trans
          (afterBand₁.trans connector₂.symm)).trans
        ((beforeLocal₂.symm.trans connector₃).trans
          (afterBand₂.trans connector₀.symm))) t = so2Coset U V (θ t)) :
    SaddleBandWindingRealization beforeLocal₁ beforeLocal₂ afterBand₁
      afterBand₂ connector₀ connector₁ connector₂ connector₃ := by
  classical
  have hglobal : ∀ t : I,
      (((beforeLocal₁.symm.trans connector₁).trans
          (afterBand₁.trans connector₂.symm)).trans
        ((beforeLocal₂.symm.trans connector₃).trans
          (afterBand₂.trans connector₀.symm))) t
        = (fun s : I => so2Coset U V (θ s))
            (Set.Icc.convexComb (0 : I) (1 : I) t) := by
    intro t
    rw [Set.Icc.convexComb_zero_one]
    exact hlift t
  -- first level
  have hP := lift_trans_left (fun s : I => so2Coset U V (θ s))
    bandMark_mid_4 hglobal
  have hQ := lift_trans_right (fun s : I => so2Coset U V (θ s))
    bandMark_mid_4 hglobal
  -- second level
  have hA := lift_trans_left (fun s : I => so2Coset U V (θ s))
    bandMark_mid_2 hP
  have hB := lift_trans_right (fun s : I => so2Coset U V (θ s))
    bandMark_mid_2 hP
  have hC := lift_trans_left (fun s : I => so2Coset U V (θ s))
    bandMark_mid_6 hQ
  have hD := lift_trans_right (fun s : I => so2Coset U V (θ s))
    bandMark_mid_6 hQ
  -- third level
  have hL₁ := lift_trans_left (fun s : I => so2Coset U V (θ s))
    bandMark_mid_1 hA
  have hc₁ := lift_trans_right (fun s : I => so2Coset U V (θ s))
    bandMark_mid_1 hA
  have hB₁ := lift_trans_left (fun s : I => so2Coset U V (θ s))
    bandMark_mid_3 hB
  have hc₂ := lift_trans_right (fun s : I => so2Coset U V (θ s))
    bandMark_mid_3 hB
  have hL₂ := lift_trans_left (fun s : I => so2Coset U V (θ s))
    bandMark_mid_5 hC
  have hc₃ := lift_trans_right (fun s : I => so2Coset U V (θ s))
    bandMark_mid_5 hC
  have hB₂ := lift_trans_left (fun s : I => so2Coset U V (θ s))
    bandMark_mid_7 hD
  have hc₀ := lift_trans_right (fun s : I => so2Coset U V (θ s))
    bandMark_mid_7 hD
  exact
    { chartLeft := U
      chartRight := V
      angleMark₀ := θ 0
      angleMark₁ := θ bandMark1
      angleMark₂ := θ bandMark2
      angleMark₃ := θ bandMark3
      angleMark₄ := θ bandMark4
      angleMark₅ := θ bandMark5
      angleMark₆ := θ bandMark6
      angleMark₇ := θ bandMark7
      angleMark₈ := θ 1
      angleLocal₁ := (cmPath θ).subpath 0 bandMark1
      angleConnector₁ := (cmPath θ).subpath bandMark1 bandMark2
      angleBand₁ := (cmPath θ).subpath bandMark2 bandMark3
      angleConnector₂ := (cmPath θ).subpath bandMark3 bandMark4
      angleLocal₂ := (cmPath θ).subpath bandMark4 bandMark5
      angleConnector₃ := (cmPath θ).subpath bandMark5 bandMark6
      angleBand₂ := (cmPath θ).subpath bandMark6 bandMark7
      angleConnector₀ := (cmPath θ).subpath bandMark7 1
      winding := k
      winding_odd := hk
      winding_closed := hθ
      local₁_lift := hL₁
      connector₁_lift := hc₁
      band₁_lift := hB₁
      connector₂_lift := hc₂
      local₂_lift := hL₂
      connector₃_lift := hc₃
      band₂_lift := hB₂
      connector₀_lift := hc₀ }

/-- **Exact calibration.**  Conversely, every band winding realization *is*
a single chart-coset lift: the eight consecutive angle arcs share endpoints,
so their concatenation is one continuous angle whose winding is the recorded
one.  Together with `ofCosetLift` this shows the single-lift datum and the
eight-lift datum carry exactly the same information. -/
theorem SaddleBandWindingRealization.exists_cosetLift
    {afterMark₀ afterMark₁ afterMark₂ afterMark₃
      beforeMark₀ beforeMark₁ beforeMark₂ beforeMark₃ : SOGroup m}
    {beforeLocal₁ : Path beforeMark₁ beforeMark₀}
    {beforeLocal₂ : Path beforeMark₃ beforeMark₂}
    {afterBand₁ : Path afterMark₁ afterMark₂}
    {afterBand₂ : Path afterMark₃ afterMark₀}
    {connector₀ : Path beforeMark₀ afterMark₀}
    {connector₁ : Path beforeMark₁ afterMark₁}
    {connector₂ : Path beforeMark₂ afterMark₂}
    {connector₃ : Path beforeMark₃ afterMark₃}
    (R : SaddleBandWindingRealization beforeLocal₁ beforeLocal₂
      afterBand₁ afterBand₂ connector₀ connector₁ connector₂ connector₃) :
    ∃ (U V : SOGroup m) (θ : C(I, ℝ)) (k : ℤ), Odd k ∧
      θ 1 = θ 0 + 2 * Real.pi * k ∧
      ∀ t : I,
        (((beforeLocal₁.symm.trans connector₁).trans
            (afterBand₁.trans connector₂.symm)).trans
          ((beforeLocal₂.symm.trans connector₃).trans
            (afterBand₂.trans connector₀.symm))) t
          = so2Coset U V (θ t) := by
  set Θ : Path R.angleMark₀ R.angleMark₈ :=
    ((R.angleLocal₁.trans R.angleConnector₁).trans
        (R.angleBand₁.trans R.angleConnector₂)).trans
      ((R.angleLocal₂.trans R.angleConnector₃).trans
        (R.angleBand₂.trans R.angleConnector₀)) with hΘ
  have hA : ∀ t : I, (beforeLocal₁.symm.trans connector₁) t
      = so2Coset R.chartLeft R.chartRight
          ((R.angleLocal₁.trans R.angleConnector₁) t) :=
    trans_lift (so2Coset R.chartLeft R.chartRight)
      R.local₁_lift R.connector₁_lift
  have hB : ∀ t : I, (afterBand₁.trans connector₂.symm) t
      = so2Coset R.chartLeft R.chartRight
          ((R.angleBand₁.trans R.angleConnector₂) t) :=
    trans_lift (so2Coset R.chartLeft R.chartRight)
      R.band₁_lift R.connector₂_lift
  have hC : ∀ t : I, (beforeLocal₂.symm.trans connector₃) t
      = so2Coset R.chartLeft R.chartRight
          ((R.angleLocal₂.trans R.angleConnector₃) t) :=
    trans_lift (so2Coset R.chartLeft R.chartRight)
      R.local₂_lift R.connector₃_lift
  have hD : ∀ t : I, (afterBand₂.trans connector₀.symm) t
      = so2Coset R.chartLeft R.chartRight
          ((R.angleBand₂.trans R.angleConnector₀) t) :=
    trans_lift (so2Coset R.chartLeft R.chartRight)
      R.band₂_lift R.connector₀_lift
  have hAB : ∀ t : I,
      ((beforeLocal₁.symm.trans connector₁).trans
        (afterBand₁.trans connector₂.symm)) t
      = so2Coset R.chartLeft R.chartRight
          (((R.angleLocal₁.trans R.angleConnector₁).trans
            (R.angleBand₁.trans R.angleConnector₂)) t) :=
    trans_lift (so2Coset R.chartLeft R.chartRight) hA hB
  have hCD : ∀ t : I,
      ((beforeLocal₂.symm.trans connector₃).trans
        (afterBand₂.trans connector₀.symm)) t
      = so2Coset R.chartLeft R.chartRight
          (((R.angleLocal₂.trans R.angleConnector₃).trans
            (R.angleBand₂.trans R.angleConnector₀)) t) :=
    trans_lift (so2Coset R.chartLeft R.chartRight) hC hD
  have hloop : ∀ t : I,
      (((beforeLocal₁.symm.trans connector₁).trans
          (afterBand₁.trans connector₂.symm)).trans
        ((beforeLocal₂.symm.trans connector₃).trans
          (afterBand₂.trans connector₀.symm))) t
      = so2Coset R.chartLeft R.chartRight (Θ t) :=
    trans_lift (so2Coset R.chartLeft R.chartRight) hAB hCD
  refine ⟨R.chartLeft, R.chartRight, Θ.toContinuousMap, R.winding,
    R.winding_odd, ?_, hloop⟩
  show Θ 1 = Θ 0 + 2 * Real.pi * (R.winding : ℝ)
  rw [Θ.target, Θ.source]
  exact R.winding_closed

/-! ## The planar model block of formula (13) -/

/-- **Formula (13) at a saddle is the standard `SO(2)` block.**  The planar
frame unit at circle position `a` around a saddle critical point is exactly
the first row of the block rotation `rotBlock 2 a`, the generator used by
`so2Point` and hence by `so2Coset`.  This is the geometric meaning of the
chart-coset angle: it is the circle position in the embedded chart. -/
theorem modelFrameUnit_saddle_circle_eq_rotBlock {r : ℝ} (hr : 0 < r) (a : ℝ) :
    modelFrameUnit .saddle (morseCircle r a)
      = (rotBlock 2 a 0 0, rotBlock 2 a 0 1) := by
  have hblock : rotBlock 2 a
      = !![Real.cos a, -Real.sin a; Real.sin a, Real.cos a] := rfl
  rw [modelFrameUnit_saddle_circle hr, hblock]
  simp

/-- The angle ledger of the standard model band realization is exactly the
four-quarter ledger of `saddleQuarterIncrement`: the block angle decreases
by one full turn across the four hyperbola quarters. -/
theorem standardModelSaddleBandRealization_quarter_ledger (U V : SOGroup m) :
    (standardModelSaddleBandRealization U V).angleMark₀
        - (standardModelSaddleBandRealization U V).angleMark₈
      = ∑ q : SaddleQuarter, saddleQuarterIncrement q := by
  show (0 : ℝ) - -(2 * Real.pi) = ∑ q : SaddleQuarter, saddleQuarterIncrement q
  rw [sum_saddleQuarterIncrement]
  ring

end Submission
