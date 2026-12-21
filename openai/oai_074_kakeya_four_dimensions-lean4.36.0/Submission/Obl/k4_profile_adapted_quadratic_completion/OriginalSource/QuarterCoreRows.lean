/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/QuarterCoreRows.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/QuarterCoreRows.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeSheetRows
import Submission.Obl.k4_scalar_grid_cartesian_field.LongRowField

/-! Exact quarter-core coordinates for the marked rows of an original native entry. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set MvPolynomial
open Submission.Obl.k4_quadratic_atlas_normalization
open scoped ENNReal

noncomputable section

/-- The real comparison coordinates inside a safe native core. -/
def nativeCoreCoordinates (c : Base) (r : ℝ) (u : Base) : Base :=
  (4*r)⁻¹ • (u-c)

theorem measurable_nativeCoreCoordinates (c : Base) (r : ℝ) :
    Measurable (nativeCoreCoordinates c r) := by
  unfold nativeCoreCoordinates
  fun_prop

theorem nativeCoreCoordinates_inverse (c : Base) {r : ℝ} (hr : r ≠ 0) (u : Base) :
    c + (4*r) • nativeCoreCoordinates c r u = u := by
  have hscale : (4:ℝ)*r ≠ 0 := mul_ne_zero (by norm_num) hr
  rw [nativeCoreCoordinates,smul_smul,mul_inv_cancel₀ hscale,one_smul]
  abel

theorem nativeCoreCoordinates_norm (c u : Base) {r : ℝ} (hr : 0 < r)
    (hnear : ‖u-c‖ ≤ r) : ‖nativeCoreCoordinates c r u‖ ≤ 1/4 := by
  rw [nativeCoreCoordinates,norm_smul,Real.norm_eq_abs,abs_inv,
    abs_of_pos (by positivity : 0 < 4*r)]
  calc
    (4*r)⁻¹ * ‖u-c‖ ≤ (4*r)⁻¹ * r := mul_le_mul_of_nonneg_left hnear (by positivity)
    _ = 1/4 := by field_simp

/-- The base Jacobian is exact; shrinking to a core does not introduce
an inverse power in the base density ceiling. -/
theorem nativeCoreCoordinates_map_volume (c : Base) {r : ℝ} (hr : 0 < r) :
    (volume : Measure Base).map (nativeCoreCoordinates c r) =
      ENNReal.ofReal ((4*r)^3) • volume := by
  have heq : nativeCoreCoordinates c r =
      (fun u : Base => (4*r)⁻¹ • u) ∘ (fun u : Base => u + -c) := rfl
  rw [heq,← Measure.map_map (by fun_prop) (by fun_prop),map_add_right_eq_self,
    Measure.map_addHaar_smul volume (inv_ne_zero (by positivity : 4*r ≠ 0))]
  simp only [finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv,
    abs_of_pos (by positivity : 0 < (4*r)^3)]

theorem nativeCoreCoordinates_cap (c : Base) {r : ℝ} (hr : 0 < r)
    (μ : Measure Base) (C : ENNReal) (hcap : μ ≤ C • volume) :
    μ.map (nativeCoreCoordinates c r) ≤
      (C * ENNReal.ofReal ((4*r)^3)) • volume := by
  calc
    _ ≤ (C • (volume : Measure Base)).map (nativeCoreCoordinates c r) :=
      Measure.map_mono hcap (measurable_nativeCoreCoordinates c r)
    _ = _ := by
      rw [Measure.map_smul _ (measurable_nativeCoreCoordinates c r).aemeasurable,
        nativeCoreCoordinates_map_volume c hr,smul_smul]

/-- Coordinates of an actual original incidence in a single quarter core. -/
def quarterNativePoint {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.frame b).det ≠ 0) (hκ : 0 < p.κ) (c : Base) (r : ℝ)
    (z : Incidence) : Base :=
  nativeCoreCoordinates c r (unitBasePoint p b hQ hκ z)

theorem measurable_quarterNativePoint {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.frame b).det ≠ 0) (hκ : 0 < p.κ) (c : Base) (r : ℝ) :
    Measurable (quarterNativePoint p b hQ hκ c r) :=
  (measurable_nativeCoreCoordinates c r).comp (measurable_unitBasePoint p b hQ hκ)

/-- The one named sheet signal, in these comparison coordinates. -/
def quarterNativeSignal {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (B σ : ℝ) (F : Poly) (c : Base) (r : ℝ) (x : Base) : ℝ :=
  nativeSheetSignal p b B σ F (c+(4*r) • x)

theorem quarterNativePoint_row {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.frame b).det ≠ 0) (hκ : 0 < p.κ) (c : Base) (r : ℝ)
    (l : Trajectory) (s t : ℝ) :
    quarterNativePoint p b hQ hκ c r ((nativeClockEncoding p b).symm (l,t)) =
      quarterNativePoint p b hQ hκ c r ((nativeClockEncoding p b).symm (l,s)) +
        ((t-s)/(8*p.κ*r)) • spacetimeVector (nativePlanarVelocity p b l) := by
  have hrow := unit_native_base_row p b hQ hκ l s t
  change unitBasePoint p b hQ hκ ((nativeClockEncoding p b).symm (l,t)) =
    unitBasePoint p b hQ hκ ((nativeClockEncoding p b).symm (l,s)) +
      ((t-s)/(2*p.κ)) • spacetimeVector (nativePlanarVelocity p b l) at hrow
  unfold quarterNativePoint nativeCoreCoordinates
  rw [hrow]
  ext j
  simp only [PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,smul_eq_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- Native marked times, translated and dilated about an actual marked event. -/
def quarterNativeTimes {W : ℕ} {p : OriginalPath W}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory} {b : Fin p.C}
    {ρ : Measure Incidence} {K : Set Incidence} {θ : ENNReal}
    (q : NativeLongRowSource p ω ν b ρ K θ) (r : ℝ) (l : Trajectory) (s : ℝ) : Set ℝ :=
  (fun t : ℝ => s+8*p.κ*r*t) ⁻¹' q.times l

theorem measurableSet_quarterNativeTimes {W : ℕ} {p : OriginalPath W}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory} {b : Fin p.C}
    {ρ : Measure Incidence} {K : Set Incidence} {θ : ENNReal}
    (q : NativeLongRowSource p ω ν b ρ K θ) (r : ℝ) (l : Trajectory) (s : ℝ) :
    MeasurableSet (quarterNativeTimes q r l s) :=
  (q.times_measurable l).preimage (by fun_prop)

theorem volume_quarterNativeTimes {W : ℕ} {p : OriginalPath W}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory} {b : Fin p.C}
    {ρ : Measure Incidence} {K : Set Incidence} {θ : ENNReal}
    (q : NativeLongRowSource p ω ν b ρ K θ) (hκ : 0 < p.κ)
    {r : ℝ} (hr : 0 < r) (l : Trajectory) (s : ℝ) :
    volume (quarterNativeTimes q r l s) =
      ENNReal.ofReal (8*p.κ*r)⁻¹ * volume (q.times l) :=
  Submission.Obl.k4_scalar_grid_cartesian_field.volume_affine_time_preimage s
    (by positivity) (q.times l)

theorem quarter_row_time_bound (x : Base) (v : Plane) {t : ℝ}
    (hx : ‖x‖ ≤ 1/4) (ht : ‖x+t • spacetimeVector v‖ ≤ 1/4) :
    t ∈ Icc (-1/2 : ℝ) (1/2) := by
  have hx0 : |x 0| ≤ 1/4 := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le x 0).trans hx
  have ht0 : |x 0+t| ≤ 1/4 := by
    simpa only [PiLp.add_apply,PiLp.smul_apply,spacetimeVector,PiLp.toLp_apply,
      Matrix.cons_val_zero,smul_eq_mul,mul_one,Real.norm_eq_abs] using
      (PiLp.norm_apply_le (x+t • spacetimeVector v) 0).trans ht
  obtain ⟨hxlo,hxhi⟩ := abs_le.mp hx0
  obtain ⟨htlo,hthi⟩ := abs_le.mp ht0
  constructor <;> linarith

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df 2 α e H)

include hp ha in
/-- The actual marked times give genuine quarter-core rows of the SAME
analytic signal, with the original line's unchanged own intercept. -/
theorem NativeLongRowSource.quarter_sheet_rows (hNk : 0 < Nk)
    (v : Fin a.n) (b : Fin p.C) (hw : p.world (a.original v) = p.world b)
    (hB : 0 < B (p.world b)) (c : Base) {r : ℝ} (hr : 0 < r) (σ : ℝ)
    {ρ : Measure Incidence} {K : Set Incidence} {θ : ENNReal}
    (q : NativeLongRowSource p ω ν b ρ K θ)
    (hK : K ⊆ (a.counted v ∩ p.counted b) ∩
      nativeCoreSignSet p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack)
        (B (p.world b)) c r σ)
    (hsmall : |curvature (p.test b) 3| ≤
      B (p.world b)^2/(8*p.κ^3*delta Nk (p.r (p.lev b))))
    (hgap : 2*p.κ^2*delta Nk (p.r (p.lev b)) ≤ delta Nk (p.r a.level)) :
    ∀ l, ∀ t₀ ∈ q.times l, ∀ t ∈ quarterNativeTimes q r l t₀,
      let x := quarterNativePoint p b (hp.chart b).1
        (zero_lt_one.trans_le hp.one_le_slack) c r ((nativeClockEncoding p b).symm (l,t₀))
      ‖x+t • spacetimeVector (nativePlanarVelocity p b l)‖ ≤ 1/4 ∧
      |quarterNativeSignal p b (B (p.world b)) σ
          (residualTest (p.test (a.original v)) (a.potential v) 0) c r
          (x+t • spacetimeVector (nativePlanarVelocity p b l)) - a.ownIntercept v l| ≤
        4*Nk^α*p.κ^2*delta Nk (p.r (p.lev b)) +
          Nk^α*delta Nk (p.r a.level + e*(Real.log ((2 : ℝ)^p.T a.level)/Real.log Nk)) := by
  intro l t₀ ht₀ t ht
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have ht' : t₀+8*p.κ*r*t ∈ q.times l := ht
  obtain ⟨hnear,hfit⟩ := q.sheet_rows hp ha hNk v b hw hB c r σ hK hsmall hgap l _ ht'
  have htime : ((t₀+8*p.κ*r*t)-t₀)/(8*p.κ*r)=t := by field_simp; ring
  have hrow := quarterNativePoint_row p b (hp.chart b).1 hκ c r l t₀
    (t₀+8*p.κ*r*t)
  rw [htime] at hrow
  dsimp only
  rw [← hrow]
  refine ⟨nativeCoreCoordinates_norm c _ hr hnear,?_⟩
  simpa only [quarterNativeSignal,quarterNativePoint,nativeCoreCoordinates_inverse c hr.ne']
    using hfit

include hp ha in
/-- Almost every event of the retained ORIGINAL law has an actual long
row in the quarter core. The time floor includes the exact clock/core
Jacobian, and every row uses the same named sheet signal. -/
theorem NativeLongRowSource.quarter_sheet_witnesses (hNk : 0 < Nk)
    (v : Fin a.n) (b : Fin p.C) (hw : p.world (a.original v) = p.world b)
    (hB : 0 < B (p.world b)) (c : Base) {r : ℝ} (hr : 0 < r) (σ : ℝ)
    {ρ : Measure Incidence} {K : Set Incidence} {θ : ENNReal}
    (q : NativeLongRowSource p ω ν b ρ K θ)
    (hK : K ⊆ (a.counted v ∩ p.counted b) ∩
      nativeCoreSignSet p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack)
        (B (p.world b)) c r σ)
    (hsmall : |curvature (p.test b) 3| ≤
      B (p.world b)^2/(8*p.κ^3*delta Nk (p.r (p.lev b))))
    (hgap : 2*p.κ^2*delta Nk (p.r (p.lev b)) ≤ delta Nk (p.r a.level)) :
    ∀ᵐ z ∂q.law, ∃ T : Set ℝ,
      let x := quarterNativePoint p b (hp.chart b).1
        (zero_lt_one.trans_le hp.one_le_slack) c r z
      MeasurableSet T ∧ ENNReal.ofReal (8*p.κ*r)⁻¹ * θ ≤ volume T ∧
      T ⊆ Icc (-1/2 : ℝ) (1/2) ∧ ‖x‖ ≤ 1/4 ∧
      ∀ t ∈ T, ‖x+t • spacetimeVector (nativePlanarVelocity p b z.1)‖ ≤ 1/4 ∧
        |quarterNativeSignal p b (B (p.world b)) σ
            (residualTest (p.test (a.original v)) (a.potential v) 0) c r
            (x+t • spacetimeVector (nativePlanarVelocity p b z.1)) - a.ownIntercept v z.1| ≤
          4*Nk^α*p.κ^2*delta Nk (p.r (p.lev b)) +
            Nk^α*delta Nk (p.r a.level + e*(Real.log ((2 : ℝ)^p.T a.level)/Real.log Nk)) := by
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  filter_upwards [q.supported] with z hz
  let t₀ := (nativeClockEncoding p b z).2
  have hid : (nativeClockEncoding p b).symm (z.1,t₀) = z :=
    (nativeClockEncoding p b).symm_apply_apply z
  have hnear := (hK (q.rows z.1 t₀ hz.1)).2.1
  rw [hid] at hnear
  have hx := nativeCoreCoordinates_norm c _ hr hnear
  have hrows := q.quarter_sheet_rows hp ha hNk v b hw hB c hr σ hK hsmall hgap
    z.1 t₀ hz.1
  rw [hid] at hrows
  refine ⟨quarterNativeTimes q r z.1 t₀,measurableSet_quarterNativeTimes q r z.1 t₀,?_,
    ?_,hx,hrows⟩
  · rw [volume_quarterNativeTimes q hκ hr]
    exact mul_le_mul' le_rfl hz.2
  · intro t ht
    exact quarter_row_time_bound _ _ hx (hrows t ht).1

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
