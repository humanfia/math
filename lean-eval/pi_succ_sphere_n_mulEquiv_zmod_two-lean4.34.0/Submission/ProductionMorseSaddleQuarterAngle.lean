import Submission.ProductionMorseSaddleBandQuadrants

/-!
# The quarter-turn angle calculus, and the octagon ledger

`BandChartPolar` reduces a `FullChartWindingLoop` on the saddle band boundary to
eight independent chart readings *in polar form* whose nine marks close up with
a single turn.  This file supplies the missing arithmetic: an explicit,
elementary continuous angle for a chart arc confined to one open **coordinate
half-plane**, chosen so that the four half-planes met by the band circuit hand
their angles over to each other with **no shift at all**, except for the single
`2 π` incurred on the last handover.

## The four branches

For a punctured plane point `v` write `x = v 0`, `y = v 1`.  The four branches
are

```
qangE v = arctan (y / x)                on  x > 0,   values in (-π/2,  π/2)
qangN v = π/2     - arctan (x / y)      on  y > 0,   values in ( 0,    π  )
qangW v = π       + arctan (y / x)      on  x < 0,   values in ( π/2,  3π/2)
qangS v = 3π/2    - arctan (x / y)      on  y < 0,   values in ( π,    2π )
qangE v + 2π                            on  x > 0,   values in (3π/2,  5π/2)
```

Each satisfies `definiteCircleParam ‖v‖ (qang… v) = v` on its half-plane
(`definiteCircleParam_qangE` …), and on each *overlap* — that is, on each open
quadrant — two consecutive branches are **equal on the nose**:

* `qangE = qangN` on the first quadrant,
* `qangN = qangW` on the second,
* `qangW = qangS` on the third,
* `qangS = qangE + 2π` on the fourth.

All four identities come from the single reciprocal law
`arctan a⁻¹ = ±π/2 - arctan a`, and the `2 π` of the last one is exactly the
winding of the circuit.  No polar bookkeeping beyond this is needed anywhere:
the eight polar arcs are literally glued by `Path.trans`.

## What this buys

`ArcPolar M z` bundles one arc's chart map with a continuous angle realizing it;
`ArcPolar.ofEast`, `.ofNorth`, `.ofWest`, `.ofSouth`, `.ofEastTurn` build one
from a half-plane confinement, which is precisely what
`ProductionMorseSaddleBandQuadrants` proves for each of the eight band arcs (the
connectors stay in one open quadrant, the local segments keep one coordinate's
sign).  `BandChartPolar.ofArcPolars` then assembles eight of them into a
`BandChartPolar`, hence — through `BandChartPolar.toFullChartWindingLoop` — into
a `FullChartWindingLoop` on `SaddleFlowBandMarking.ambientBandCurve`.

The only remaining obligations at that point are the eight *junction* equalities
`Aᵢ.finish = Aᵢ₊₁.start`, which are the agreement identities above evaluated at
the shared endpoint, and the two closing scalars.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function
open scoped unitInterval

namespace Submission

/-! ## Arctangent of a reciprocal -/

/-- **The reciprocal law for `arctan`, positive case.** -/
theorem arctan_inv_of_pos {a : ℝ} (ha : 0 < a) :
    Real.arctan a⁻¹ = Real.pi / 2 - Real.arctan a := by
  have hlt : Real.arctan a < Real.pi / 2 := Real.arctan_lt_pi_div_two a
  have hgt : 0 < Real.arctan a := Real.arctan_pos.mpr ha
  have htan : Real.tan (Real.pi / 2 - Real.arctan a) = a⁻¹ := by
    rw [Real.tan_pi_div_two_sub, Real.tan_arctan]
  rw [← htan, Real.arctan_tan (by linarith) (by linarith)]

/-- **The reciprocal law for `arctan`, negative case.** -/
theorem arctan_inv_of_neg {a : ℝ} (ha : a < 0) :
    Real.arctan a⁻¹ = -(Real.pi / 2) - Real.arctan a := by
  have h := arctan_inv_of_pos (neg_pos.mpr ha)
  rw [inv_neg, Real.arctan_neg, Real.arctan_neg] at h
  linarith

/-! ## The Euclidean norm of a plane vector in coordinates -/

theorem norm_euclidean_two (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

theorem norm_euclidean_two_pos_of_fst {v : EuclideanSpace ℝ (Fin 2)}
    (h : v 0 ≠ 0) : 0 < ‖v‖ := by
  rw [norm_euclidean_two]
  apply Real.sqrt_pos.mpr
  have : 0 < v 0 ^ 2 := by positivity
  nlinarith [sq_nonneg (v 1)]

theorem norm_euclidean_two_pos_of_snd {v : EuclideanSpace ℝ (Fin 2)}
    (h : v 1 ≠ 0) : 0 < ‖v‖ := by
  rw [norm_euclidean_two]
  apply Real.sqrt_pos.mpr
  have : 0 < v 1 ^ 2 := by positivity
  nlinarith [sq_nonneg (v 0)]

theorem sqrt_one_add_sq_div_fst {v : EuclideanSpace ℝ (Fin 2)} (h : v 0 ≠ 0) :
    Real.sqrt (1 + (v 1 / v 0) ^ 2) = ‖v‖ / |v 0| := by
  have habs : |v 0| ≠ 0 := abs_ne_zero.mpr h
  rw [norm_euclidean_two, eq_div_iff habs,
    ← Real.sqrt_sq (abs_nonneg (v 0)),
    ← Real.sqrt_mul (by positivity)]
  congr 1
  rw [sq_abs]
  field_simp
  try ring

theorem sqrt_one_add_sq_div_snd {v : EuclideanSpace ℝ (Fin 2)} (h : v 1 ≠ 0) :
    Real.sqrt (1 + (v 0 / v 1) ^ 2) = ‖v‖ / |v 1| := by
  have habs : |v 1| ≠ 0 := abs_ne_zero.mpr h
  rw [norm_euclidean_two, eq_div_iff habs,
    ← Real.sqrt_sq (abs_nonneg (v 1)),
    ← Real.sqrt_mul (by positivity)]
  congr 1
  rw [sq_abs]
  field_simp
  try ring

/-! ## Recovering a plane vector from its norm and an angle -/

theorem definiteCircleParam_of_cos_sin {v : EuclideanSpace ℝ (Fin 2)} {θ : ℝ}
    (hc : ‖v‖ * Real.cos θ = v 0) (hs : ‖v‖ * Real.sin θ = v 1) :
    definiteCircleParam ‖v‖ θ = v := by
  have e0 : definiteCircleParam ‖v‖ θ 0 = v 0 := by
    rw [definiteCircleParam_apply_zero]; exact hc
  have e1 : definiteCircleParam ‖v‖ θ 1 = v 1 := by
    rw [definiteCircleParam_apply_one]; exact hs
  ext i
  fin_cases i
  · exact e0
  · exact e1

/-! ## The four half-plane angle branches -/

/-- The angle branch on the open half-plane `0 < v 0`. -/
def qangE (v : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.arctan (v 1 / v 0)

/-- The angle branch on the open half-plane `0 < v 1`. -/
def qangN (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.pi / 2 - Real.arctan (v 0 / v 1)

/-- The angle branch on the open half-plane `v 0 < 0`. -/
def qangW (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.pi + Real.arctan (v 1 / v 0)

/-- The angle branch on the open half-plane `v 1 < 0`. -/
def qangS (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  3 * Real.pi / 2 - Real.arctan (v 0 / v 1)

theorem cos_three_pi_div_two : Real.cos (3 * Real.pi / 2) = 0 := by
  rw [show (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 by ring, Real.cos_add,
    Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

theorem sin_three_pi_div_two : Real.sin (3 * Real.pi / 2) = -1 := by
  rw [show (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 by ring, Real.sin_add,
    Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

theorem definiteCircleParam_qangE {v : EuclideanSpace ℝ (Fin 2)}
    (h : 0 < v 0) : definiteCircleParam ‖v‖ (qangE v) = v := by
  have hne : v 0 ≠ 0 := ne_of_gt h
  have hn : 0 < ‖v‖ := norm_euclidean_two_pos_of_fst hne
  have hsq : Real.sqrt (1 + (v 1 / v 0) ^ 2) = ‖v‖ / v 0 := by
    rw [sqrt_one_add_sq_div_fst hne, abs_of_pos h]
  refine definiteCircleParam_of_cos_sin ?_ ?_
  · rw [qangE, Real.cos_arctan, hsq]
    field_simp
  · rw [qangE, Real.sin_arctan, hsq]
    field_simp

theorem definiteCircleParam_qangN {v : EuclideanSpace ℝ (Fin 2)}
    (h : 0 < v 1) : definiteCircleParam ‖v‖ (qangN v) = v := by
  have hne : v 1 ≠ 0 := ne_of_gt h
  have hn : 0 < ‖v‖ := norm_euclidean_two_pos_of_snd hne
  have hsq : Real.sqrt (1 + (v 0 / v 1) ^ 2) = ‖v‖ / v 1 := by
    rw [sqrt_one_add_sq_div_snd hne, abs_of_pos h]
  refine definiteCircleParam_of_cos_sin ?_ ?_
  · rw [qangN, Real.cos_pi_div_two_sub, Real.sin_arctan, hsq]
    field_simp
  · rw [qangN, Real.sin_pi_div_two_sub, Real.cos_arctan, hsq]
    field_simp

theorem definiteCircleParam_qangW {v : EuclideanSpace ℝ (Fin 2)}
    (h : v 0 < 0) : definiteCircleParam ‖v‖ (qangW v) = v := by
  have hne : v 0 ≠ 0 := ne_of_lt h
  have hn : 0 < ‖v‖ := norm_euclidean_two_pos_of_fst hne
  have hsq : Real.sqrt (1 + (v 1 / v 0) ^ 2) = -(‖v‖ / v 0) := by
    rw [sqrt_one_add_sq_div_fst hne, abs_of_neg h]
    field_simp
  have hcadd : ∀ t : ℝ, Real.cos (Real.pi + t) = -Real.cos t := by
    intro t; rw [Real.cos_add, Real.cos_pi, Real.sin_pi]; ring
  have hsadd : ∀ t : ℝ, Real.sin (Real.pi + t) = -Real.sin t := by
    intro t; rw [Real.sin_add, Real.cos_pi, Real.sin_pi]; ring
  refine definiteCircleParam_of_cos_sin ?_ ?_
  · rw [qangW, hcadd, Real.cos_arctan, hsq]
    field_simp
  · rw [qangW, hsadd, Real.sin_arctan, hsq]
    field_simp

theorem definiteCircleParam_qangS {v : EuclideanSpace ℝ (Fin 2)}
    (h : v 1 < 0) : definiteCircleParam ‖v‖ (qangS v) = v := by
  have hne : v 1 ≠ 0 := ne_of_lt h
  have hn : 0 < ‖v‖ := norm_euclidean_two_pos_of_snd hne
  have hsq : Real.sqrt (1 + (v 0 / v 1) ^ 2) = -(‖v‖ / v 1) := by
    rw [sqrt_one_add_sq_div_snd hne, abs_of_neg h]
    field_simp
  have hcsub : ∀ t : ℝ, Real.cos (3 * Real.pi / 2 - t) = -Real.sin t := by
    intro t; rw [Real.cos_sub, cos_three_pi_div_two, sin_three_pi_div_two]; ring
  have hssub : ∀ t : ℝ, Real.sin (3 * Real.pi / 2 - t) = -Real.cos t := by
    intro t; rw [Real.sin_sub, cos_three_pi_div_two, sin_three_pi_div_two]; ring
  refine definiteCircleParam_of_cos_sin ?_ ?_
  · rw [qangS, hcsub, Real.sin_arctan, hsq]
    field_simp
  · rw [qangS, hssub, Real.cos_arctan, hsq]
    field_simp

/-! ## The four handovers -/

/-- **First quadrant: the east and north branches agree.** -/
theorem qangE_eq_qangN {v : EuclideanSpace ℝ (Fin 2)} (h0 : 0 < v 0)
    (h1 : 0 < v 1) : qangE v = qangN v := by
  have hpos : 0 < v 0 / v 1 := div_pos h0 h1
  have hinv : v 1 / v 0 = (v 0 / v 1)⁻¹ := (inv_div _ _).symm
  rw [qangE, qangN, hinv, arctan_inv_of_pos hpos]

/-- **Second quadrant: the north and west branches agree.** -/
theorem qangN_eq_qangW {v : EuclideanSpace ℝ (Fin 2)} (h0 : v 0 < 0)
    (h1 : 0 < v 1) : qangN v = qangW v := by
  have hneg : v 0 / v 1 < 0 := div_neg_of_neg_of_pos h0 h1
  have hinv : v 1 / v 0 = (v 0 / v 1)⁻¹ := (inv_div _ _).symm
  rw [qangN, qangW, hinv, arctan_inv_of_neg hneg]
  ring

/-- **Third quadrant: the west and south branches agree.** -/
theorem qangW_eq_qangS {v : EuclideanSpace ℝ (Fin 2)} (h0 : v 0 < 0)
    (h1 : v 1 < 0) : qangW v = qangS v := by
  have hpos : 0 < v 0 / v 1 := div_pos_of_neg_of_neg h0 h1
  have hinv : v 1 / v 0 = (v 0 / v 1)⁻¹ := (inv_div _ _).symm
  rw [qangW, qangS, hinv, arctan_inv_of_pos hpos]
  ring

/-- **Fourth quadrant: the south branch is the east branch one turn on.**  This
single `2 π` is the winding of the band circuit. -/
theorem qangS_eq_qangE_add_two_pi {v : EuclideanSpace ℝ (Fin 2)} (h0 : 0 < v 0)
    (h1 : v 1 < 0) : qangS v = qangE v + 2 * Real.pi := by
  have hneg : v 0 / v 1 < 0 := div_neg_of_pos_of_neg h0 h1
  have hinv : v 1 / v 0 = (v 0 / v 1)⁻¹ := (inv_div _ _).symm
  rw [qangS, qangE, hinv, arctan_inv_of_neg hneg]
  ring

/-! ## Continuity of the branches along a chart map -/

theorem continuous_coord_zero :
    Continuous fun v : EuclideanSpace ℝ (Fin 2) => v 0 :=
  (EuclideanSpace.proj (0 : Fin 2)).continuous

theorem continuous_coord_one :
    Continuous fun v : EuclideanSpace ℝ (Fin 2) => v 1 :=
  (EuclideanSpace.proj (1 : Fin 2)).continuous

theorem continuous_qangE_comp (η : C(I, EuclideanSpace ℝ (Fin 2)))
    (h : ∀ u : I, η u 0 ≠ 0) : Continuous fun u : I => qangE (η u) :=
  Real.continuous_arctan.comp
    ((continuous_coord_one.comp η.continuous).div
      (continuous_coord_zero.comp η.continuous) h)

theorem continuous_qangN_comp (η : C(I, EuclideanSpace ℝ (Fin 2)))
    (h : ∀ u : I, η u 1 ≠ 0) : Continuous fun u : I => qangN (η u) :=
  continuous_const.sub
    (Real.continuous_arctan.comp
      ((continuous_coord_zero.comp η.continuous).div
        (continuous_coord_one.comp η.continuous) h))

theorem continuous_qangW_comp (η : C(I, EuclideanSpace ℝ (Fin 2)))
    (h : ∀ u : I, η u 0 ≠ 0) : Continuous fun u : I => qangW (η u) :=
  continuous_const.add
    (Real.continuous_arctan.comp
      ((continuous_coord_one.comp η.continuous).div
        (continuous_coord_zero.comp η.continuous) h))

theorem continuous_qangS_comp (η : C(I, EuclideanSpace ℝ (Fin 2)))
    (h : ∀ u : I, η u 1 ≠ 0) : Continuous fun u : I => qangS (η u) :=
  continuous_const.sub
    (Real.continuous_arctan.comp
      ((continuous_coord_zero.comp η.continuous).div
        (continuous_coord_one.comp η.continuous) h))

/-! ## Polar readings of a single arc -/

section ArcPolarSection

variable {n : ℕ}
variable {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}

/-- The polar path of a chart map together with a chosen continuous angle. -/
def normAngPath (η : C(I, EuclideanSpace ℝ (Fin 2))) (ang : C(I, ℝ)) :
    Path ((‖η 0‖, ang 0) : ℝ × ℝ) ((‖η 1‖, ang 1) : ℝ × ℝ) where
  toFun u := (‖η u‖, ang u)
  continuous_toFun := (η.continuous.norm).prodMk ang.continuous
  source' := rfl
  target' := rfl

@[simp] theorem normAngPath_apply (η : C(I, EuclideanSpace ℝ (Fin 2)))
    (ang : C(I, ℝ)) (u : I) : normAngPath η ang u = (‖η u‖, ang u) := rfl

/-- **A polar chart reading of one ambient arc.**  A chart map for the arc,
together with a continuous angle realizing it in polar form. -/
structure ArcPolar (M : StandardMorseEventAt (n := n) C center)
    {x y : ↥C.toLevelCobordismData.regularPoints} (z : Path x y) where
  /-- The chart parameter of the arc. -/
  chartMap : C(I, EuclideanSpace ℝ (Fin 2))
  /-- The chosen continuous angle of the chart parameter. -/
  ang : C(I, ℝ)
  ne_zero : ∀ u : I, chartMap u ≠ 0
  norm_lt : ∀ u : I, ‖chartMap u‖ < M.radius
  polar : ∀ u : I, definiteCircleParam ‖chartMap u‖ (ang u) = chartMap u
  chart : ∀ u : I, M.localPoint (chartMap u) = ambientOfRegularPath z u

namespace ArcPolar

variable {x y : ↥C.toLevelCobordismData.regularPoints} {z : Path x y}

/-- The polar mark at the start of the arc. -/
def start (A : ArcPolar M z) : ℝ × ℝ := (‖A.chartMap 0‖, A.ang 0)

/-- The polar mark at the end of the arc. -/
def finish (A : ArcPolar M z) : ℝ × ℝ := (‖A.chartMap 1‖, A.ang 1)

/-- The polar path of the arc. -/
def path (A : ArcPolar M z) : Path A.start A.finish :=
  normAngPath A.chartMap A.ang

theorem reads (A : ArcPolar M z) : ChartReads M z A.path := by
  intro u
  refine ⟨⟨norm_pos_iff.mpr (A.ne_zero u), A.norm_lt u⟩, ?_⟩
  show M.localPoint (definiteCircleParam ‖A.chartMap u‖ (A.ang u)) = _
  rw [A.polar u]
  exact A.chart u

/-- An arc confined to the open half-plane `0 < v 0`, read by the east
branch. -/
def ofEast (z : Path x y) (η : C(I, EuclideanSpace ℝ (Fin 2)))
    (hpos : ∀ u : I, 0 < η u 0) (hlt : ∀ u : I, ‖η u‖ < M.radius)
    (hchart : ∀ u : I, M.localPoint (η u) = ambientOfRegularPath z u) :
    ArcPolar M z where
  chartMap := η
  ang := ⟨fun u => qangE (η u), continuous_qangE_comp η fun u => (hpos u).ne'⟩
  ne_zero u := by
    intro hzero
    have := hpos u
    rw [hzero, show ((0 : EuclideanSpace ℝ (Fin 2)) 0) = (0 : ℝ) from rfl] at this
    exact lt_irrefl _ this
  norm_lt := hlt
  polar u := definiteCircleParam_qangE (hpos u)
  chart := hchart

/-- An arc confined to the open half-plane `0 < v 1`, read by the north
branch. -/
def ofNorth (z : Path x y) (η : C(I, EuclideanSpace ℝ (Fin 2)))
    (hpos : ∀ u : I, 0 < η u 1) (hlt : ∀ u : I, ‖η u‖ < M.radius)
    (hchart : ∀ u : I, M.localPoint (η u) = ambientOfRegularPath z u) :
    ArcPolar M z where
  chartMap := η
  ang := ⟨fun u => qangN (η u), continuous_qangN_comp η fun u => (hpos u).ne'⟩
  ne_zero u := by
    intro hzero
    have := hpos u
    rw [hzero, show ((0 : EuclideanSpace ℝ (Fin 2)) 1) = (0 : ℝ) from rfl] at this
    exact lt_irrefl _ this
  norm_lt := hlt
  polar u := definiteCircleParam_qangN (hpos u)
  chart := hchart

/-- An arc confined to the open half-plane `v 0 < 0`, read by the west
branch. -/
def ofWest (z : Path x y) (η : C(I, EuclideanSpace ℝ (Fin 2)))
    (hneg : ∀ u : I, η u 0 < 0) (hlt : ∀ u : I, ‖η u‖ < M.radius)
    (hchart : ∀ u : I, M.localPoint (η u) = ambientOfRegularPath z u) :
    ArcPolar M z where
  chartMap := η
  ang := ⟨fun u => qangW (η u), continuous_qangW_comp η fun u => (hneg u).ne⟩
  ne_zero u := by
    intro hzero
    have := hneg u
    rw [hzero, show ((0 : EuclideanSpace ℝ (Fin 2)) 0) = (0 : ℝ) from rfl] at this
    exact lt_irrefl _ this
  norm_lt := hlt
  polar u := definiteCircleParam_qangW (hneg u)
  chart := hchart

/-- An arc confined to the open half-plane `v 1 < 0`, read by the south
branch. -/
def ofSouth (z : Path x y) (η : C(I, EuclideanSpace ℝ (Fin 2)))
    (hneg : ∀ u : I, η u 1 < 0) (hlt : ∀ u : I, ‖η u‖ < M.radius)
    (hchart : ∀ u : I, M.localPoint (η u) = ambientOfRegularPath z u) :
    ArcPolar M z where
  chartMap := η
  ang := ⟨fun u => qangS (η u), continuous_qangS_comp η fun u => (hneg u).ne⟩
  ne_zero u := by
    intro hzero
    have := hneg u
    rw [hzero, show ((0 : EuclideanSpace ℝ (Fin 2)) 1) = (0 : ℝ) from rfl] at this
    exact lt_irrefl _ this
  norm_lt := hlt
  polar u := definiteCircleParam_qangS (hneg u)
  chart := hchart

/-- An arc confined to the open half-plane `0 < v 0`, read by the east branch
*one full turn on*.  This is the last arc of the circuit. -/
def ofEastTurn (z : Path x y) (η : C(I, EuclideanSpace ℝ (Fin 2)))
    (hpos : ∀ u : I, 0 < η u 0) (hlt : ∀ u : I, ‖η u‖ < M.radius)
    (hchart : ∀ u : I, M.localPoint (η u) = ambientOfRegularPath z u) :
    ArcPolar M z where
  chartMap := η
  ang := ⟨fun u => qangE (η u) + 2 * Real.pi,
    (continuous_qangE_comp η fun u => (hpos u).ne').add continuous_const⟩
  ne_zero u := by
    intro hzero
    have := hpos u
    rw [hzero, show ((0 : EuclideanSpace ℝ (Fin 2)) 0) = (0 : ℝ) from rfl] at this
    exact lt_irrefl _ this
  norm_lt := hlt
  polar u := by
    show definiteCircleParam ‖η u‖ (qangE (η u) + 2 * Real.pi) = η u
    rw [definiteCircleParam_add_two_pi]
    exact definiteCircleParam_qangE (hpos u)
  chart := hchart

@[simp] theorem ofEast_chartMap (z : Path x y)
    (η : C(I, EuclideanSpace ℝ (Fin 2))) (hpos : ∀ u : I, 0 < η u 0)
    (hlt : ∀ u : I, ‖η u‖ < M.radius)
    (hchart : ∀ u : I, M.localPoint (η u) = ambientOfRegularPath z u) :
    (ofEast (M := M) z η hpos hlt hchart).chartMap = η := rfl

@[simp] theorem ofEast_ang_apply (z : Path x y)
    (η : C(I, EuclideanSpace ℝ (Fin 2))) (hpos : ∀ u : I, 0 < η u 0)
    (hlt : ∀ u : I, ‖η u‖ < M.radius)
    (hchart : ∀ u : I, M.localPoint (η u) = ambientOfRegularPath z u) (u : I) :
    (ofEast (M := M) z η hpos hlt hchart).ang u = qangE (η u) := rfl

@[simp] theorem ofNorth_chartMap (z : Path x y)
    (η : C(I, EuclideanSpace ℝ (Fin 2))) (hpos : ∀ u : I, 0 < η u 1)
    (hlt : ∀ u : I, ‖η u‖ < M.radius)
    (hchart : ∀ u : I, M.localPoint (η u) = ambientOfRegularPath z u) :
    (ofNorth (M := M) z η hpos hlt hchart).chartMap = η := rfl

@[simp] theorem ofNorth_ang_apply (z : Path x y)
    (η : C(I, EuclideanSpace ℝ (Fin 2))) (hpos : ∀ u : I, 0 < η u 1)
    (hlt : ∀ u : I, ‖η u‖ < M.radius)
    (hchart : ∀ u : I, M.localPoint (η u) = ambientOfRegularPath z u) (u : I) :
    (ofNorth (M := M) z η hpos hlt hchart).ang u = qangN (η u) := rfl

@[simp] theorem ofWest_chartMap (z : Path x y)
    (η : C(I, EuclideanSpace ℝ (Fin 2))) (hneg : ∀ u : I, η u 0 < 0)
    (hlt : ∀ u : I, ‖η u‖ < M.radius)
    (hchart : ∀ u : I, M.localPoint (η u) = ambientOfRegularPath z u) :
    (ofWest (M := M) z η hneg hlt hchart).chartMap = η := rfl

@[simp] theorem ofWest_ang_apply (z : Path x y)
    (η : C(I, EuclideanSpace ℝ (Fin 2))) (hneg : ∀ u : I, η u 0 < 0)
    (hlt : ∀ u : I, ‖η u‖ < M.radius)
    (hchart : ∀ u : I, M.localPoint (η u) = ambientOfRegularPath z u) (u : I) :
    (ofWest (M := M) z η hneg hlt hchart).ang u = qangW (η u) := rfl

@[simp] theorem ofSouth_chartMap (z : Path x y)
    (η : C(I, EuclideanSpace ℝ (Fin 2))) (hneg : ∀ u : I, η u 1 < 0)
    (hlt : ∀ u : I, ‖η u‖ < M.radius)
    (hchart : ∀ u : I, M.localPoint (η u) = ambientOfRegularPath z u) :
    (ofSouth (M := M) z η hneg hlt hchart).chartMap = η := rfl

@[simp] theorem ofSouth_ang_apply (z : Path x y)
    (η : C(I, EuclideanSpace ℝ (Fin 2))) (hneg : ∀ u : I, η u 1 < 0)
    (hlt : ∀ u : I, ‖η u‖ < M.radius)
    (hchart : ∀ u : I, M.localPoint (η u) = ambientOfRegularPath z u) (u : I) :
    (ofSouth (M := M) z η hneg hlt hchart).ang u = qangS (η u) := rfl

@[simp] theorem ofEastTurn_chartMap (z : Path x y)
    (η : C(I, EuclideanSpace ℝ (Fin 2))) (hpos : ∀ u : I, 0 < η u 0)
    (hlt : ∀ u : I, ‖η u‖ < M.radius)
    (hchart : ∀ u : I, M.localPoint (η u) = ambientOfRegularPath z u) :
    (ofEastTurn (M := M) z η hpos hlt hchart).chartMap = η := rfl

@[simp] theorem ofEastTurn_ang_apply (z : Path x y)
    (η : C(I, EuclideanSpace ℝ (Fin 2))) (hpos : ∀ u : I, 0 < η u 0)
    (hlt : ∀ u : I, ‖η u‖ < M.radius)
    (hchart : ∀ u : I, M.localPoint (η u) = ambientOfRegularPath z u) (u : I) :
    (ofEastTurn (M := M) z η hpos hlt hchart).ang u =
      qangE (η u) + 2 * Real.pi := rfl

end ArcPolar

end ArcPolarSection

/-! ## Assembling the eight arcs -/

section Assembly

variable {n : ℕ}
variable {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {K : Set (EuclideanSpace ℝ (Fin (n + 2)))}
variable {R : CompactTimeTamedField C.toLevelCobordismData K}
variable {tbefore tafter : ℝ}
variable {hbefore : sliceRegular C.G tbefore}
variable {hafter : sliceRegular C.G tafter}
variable {Vbefore : TamedField
  (SlabTamedField.sliceFLSAt C.toLevelCobordismData tbefore hbefore)}
variable {Vafter : TamedField
  (SlabTamedField.sliceFLSAt C.toLevelCobordismData tafter hafter)}
variable {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
variable {M : StandardMorseEventAt (n := n) C center}
variable {F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat}

/-- **The eight-arc assembly.**  Eight polar readings of the eight arcs of the
band circuit, with matching marks at the seven interior junctions and a closing
radius and single turn at the eighth, give a `BandChartPolar`. -/
def BandChartPolar.ofArcPolars
    (A₁ : ArcPolar M
      (Submission.loopWrap F.ambientBefore₁Loop F.before₁Cut₁
        F.before₁Cut₀).symm)
    (A₂ : ArcPolar M F.ambientConnector₁)
    (A₃ : ArcPolar M (F.ambientAfterLoop.subpath F.afterCut₁ F.afterCut₂))
    (A₄ : ArcPolar M F.ambientConnector₂.symm)
    (A₅ : ArcPolar M
      (Submission.loopWrap F.ambientBefore₂Loop F.before₂Cut₁
        F.before₂Cut₀).symm)
    (A₆ : ArcPolar M F.ambientConnector₃)
    (A₇ : ArcPolar M
      (Submission.loopWrap F.ambientAfterLoop F.afterCut₃ F.afterCut₀))
    (A₈ : ArcPolar M F.ambientConnector₀.symm)
    (h12 : A₁.finish = A₂.start) (h23 : A₂.finish = A₃.start)
    (h34 : A₃.finish = A₄.start) (h45 : A₄.finish = A₅.start)
    (h56 : A₅.finish = A₆.start) (h67 : A₆.finish = A₇.start)
    (h78 : A₇.finish = A₈.start)
    (hrad : A₈.finish.1 = A₁.start.1)
    (hturn : A₈.finish.2 = A₁.start.2 + 2 * Real.pi) :
    BandChartPolar M F where
  p₀ := A₁.start
  p₁ := A₁.finish
  p₂ := A₂.finish
  p₃ := A₃.finish
  p₄ := A₄.finish
  p₅ := A₅.finish
  p₆ := A₆.finish
  p₇ := A₇.finish
  p₈ := A₈.finish
  arcLocal₁ := A₁.path
  arcConnector₁ := A₂.path.cast h12 rfl
  arcBand₁ := A₃.path.cast h23 rfl
  arcConnector₂ := A₄.path.cast h34 rfl
  arcLocal₂ := A₅.path.cast h45 rfl
  arcConnector₃ := A₆.path.cast h56 rfl
  arcBand₂ := A₇.path.cast h67 rfl
  arcConnector₀ := A₈.path.cast h78 rfl
  reads_local₁ := A₁.reads
  reads_connector₁ := ChartReads.castRight A₂.reads h12 rfl
  reads_band₁ := ChartReads.castRight A₃.reads h23 rfl
  reads_connector₂ := ChartReads.castRight A₄.reads h34 rfl
  reads_local₂ := ChartReads.castRight A₅.reads h45 rfl
  reads_connector₃ := ChartReads.castRight A₆.reads h56 rfl
  reads_band₂ := ChartReads.castRight A₇.reads h67 rfl
  reads_connector₀ := ChartReads.castRight A₈.reads h78 rfl
  radius_closed := hrad
  angle_turn := hturn

/-- **The winding loop from eight polar readings.** -/
def fullChartWindingLoop_ofArcPolars
    (A₁ : ArcPolar M
      (Submission.loopWrap F.ambientBefore₁Loop F.before₁Cut₁
        F.before₁Cut₀).symm)
    (A₂ : ArcPolar M F.ambientConnector₁)
    (A₃ : ArcPolar M (F.ambientAfterLoop.subpath F.afterCut₁ F.afterCut₂))
    (A₄ : ArcPolar M F.ambientConnector₂.symm)
    (A₅ : ArcPolar M
      (Submission.loopWrap F.ambientBefore₂Loop F.before₂Cut₁
        F.before₂Cut₀).symm)
    (A₆ : ArcPolar M F.ambientConnector₃)
    (A₇ : ArcPolar M
      (Submission.loopWrap F.ambientAfterLoop F.afterCut₃ F.afterCut₀))
    (A₈ : ArcPolar M F.ambientConnector₀.symm)
    (h12 : A₁.finish = A₂.start) (h23 : A₂.finish = A₃.start)
    (h34 : A₃.finish = A₄.start) (h45 : A₄.finish = A₅.start)
    (h56 : A₅.finish = A₆.start) (h67 : A₆.finish = A₇.start)
    (h78 : A₇.finish = A₈.start)
    (hrad : A₈.finish.1 = A₁.start.1)
    (hturn : A₈.finish.2 = A₁.start.2 + 2 * Real.pi) :
    FullChartWindingLoop M F.ambientBandCurve :=
  (BandChartPolar.ofArcPolars A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ h12 h23 h34 h45 h56 h67
    h78 hrad hturn).toFullChartWindingLoop

end Assembly

end Submission
