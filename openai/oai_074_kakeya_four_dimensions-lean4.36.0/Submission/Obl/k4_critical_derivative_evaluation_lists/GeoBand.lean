import Submission.Obl.k4_critical_derivative_evaluation_lists.GeoGood
import Submission.Obl.k4_critical_derivative_evaluation_lists.GeoNativeGroupBandCap

/-! The frozen finite-mesh joint caps at one sample, in the base-grid form of
the contact-box kernels, and the band cap of one initial-position/velocity
group: its incidences in a time window and a hidden band of width `r` cost
`K'·(window + padding)·D²·π(velocity bin)·r^d`. -/

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal
open Submission.Obl.k4_scalar_coefficient_clustering

namespace Data

variable {α : Type} [MeasurableSpace α] (cfg : Data α)

/-- The frozen joint caps at sample `k` for the exponent range `R`. -/
def CapsAt (k : ℕ) (R : ℝ) : Prop :=
  ∀ r s v : ℝ, R⁻¹ ≤ r → r ≤ R → 0 ≤ s → s ≤ R → R⁻¹ ≤ v → v ≤ R → (∀ a : ℤ, cfg.π k {w : ℝ | ⌊w / (cfg.N k ^ (-v))⌋ = a} ≤ ENNReal.ofReal (cfg.K k * cfg.N k ^ (-cfg.S * v))) ∧ (∀ h : Bool, ∀ (q : Fin 3 → ℤ) (a : ℤ), cfg.μ k {p | cfg.z k (cfg.N k) r p = q ∧ ⌊(if h then MvPolynomial.eval (cfg.x k p.1 p.2) (cfg.P k) else (cfg.x k p.1 p.2) 3) / (cfg.N k ^ (-s))⌋ = a} ≤ ENNReal.ofReal (cfg.K k * cfg.N k ^ (-3 * r - cfg.d * s))) ∧ (∀ h : Bool, ∀ (q : Fin 3 → ℤ) (a v₀ : ℤ), cfg.μ k {p | cfg.z k (cfg.N k) r p = q ∧ ⌊(if h then MvPolynomial.eval (cfg.x k p.1 p.2) (cfg.P k) else (cfg.x k p.1 p.2) 3) / (cfg.N k ^ (-s))⌋ = a ∧ ⌊cfg.b k p.1 3 / (cfg.N k ^ (-v))⌋ = v₀} ≤ ENNReal.ofReal (cfg.K k * cfg.N k ^ (-3 * r - cfg.d * s)) * cfg.π k {w : ℝ | ⌊w / (cfg.N k ^ (-v))⌋ = v₀})

variable {cfg}

theorem Valid.eventually_capsAt (h : cfg.Valid) {R : ℝ} (hR : 1 < R) :
    ∀ᶠ k in atTop, cfg.CapsAt k R :=
  h.caps R hR

theorem z_eq_baseGridCode (k : ℕ) (Nk r : ℝ) (p : α × ℝ) :
    cfg.z k Nk r p = baseGridCode (Nk ^ (-r)) (nativeHorizontalLine (cfg.b k p.1) p.2) := by
  funext e
  fin_cases e <;> rfl

/-- The joint cap with a velocity bin, in kernel form. -/
theorem CapsAt.velocity_cap (h : cfg.Valid) {k : ℕ} {R : ℝ} (hk : cfg.CapsAt k R)
    {re se v : ℝ} (hre : R⁻¹ ≤ re) (hre' : re ≤ R) (hse : 0 ≤ se) (hse' : se ≤ R)
    (hv : R⁻¹ ≤ v) (hv' : v ≤ R) (j : Fin 3 → ℤ) (n z : ℤ) :
    cfg.μ k {p | baseGridCode (cfg.N k ^ (-re)) (nativeHorizontalLine (cfg.b k p.1) p.2) = j ∧
        ⌊cfg.hidden k p / cfg.N k ^ (-se)⌋ = n ∧ ⌊cfg.b k p.1 3 / cfg.N k ^ (-v)⌋ = z} ≤
      ENNReal.ofReal (cfg.K k * (cfg.N k ^ (-re)) ^ 3 * (cfg.N k ^ (-se)) ^ cfg.d *
        (cfg.π k).real {w : ℝ | ⌊w / cfg.N k ^ (-v)⌋ = z}) := by
  have hN : 0 < cfg.N k := by linarith [h.scale k]
  have hK : 0 ≤ cfg.K k := by linarith [h.subpower.1 k]
  have : IsProbabilityMeasure (cfg.π k) := (h.basic k).2.2.1
  have hc := (hk re se v hre hre' hse hse' hv hv').2.2 false j n z
  have hset : {p : α × ℝ | cfg.z k (cfg.N k) re p = j ∧
      ⌊(if false = true then MvPolynomial.eval (cfg.x k p.1 p.2) (cfg.P k)
        else (cfg.x k p.1 p.2) 3) / (cfg.N k ^ (-se))⌋ = n ∧
      ⌊cfg.b k p.1 3 / (cfg.N k ^ (-v))⌋ = z} =
      {p | baseGridCode (cfg.N k ^ (-re)) (nativeHorizontalLine (cfg.b k p.1) p.2) = j ∧
        ⌊cfg.hidden k p / cfg.N k ^ (-se)⌋ = n ∧ ⌊cfg.b k p.1 3 / cfg.N k ^ (-v)⌋ = z} := by
    ext p
    simp only [z_eq_baseGridCode, Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq]
    rfl
  rw [hset] at hc
  refine hc.trans (le_of_eq ?_)
  rw [← ofReal_measureReal (measure_ne_top _ _), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e1 : cfg.N k ^ (-3 * re - cfg.d * se) = (cfg.N k ^ (-re)) ^ 3 * (cfg.N k ^ (-se)) ^ cfg.d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, ← Real.rpow_mul hN.le, ← Real.rpow_add hN]
    congr 1
    push_cast
    ring
  rw [e1]
  ring

/-- The joint cap with unit hidden bins and no velocity bin, in kernel form. -/
theorem CapsAt.unit_cap (h : cfg.Valid) {k : ℕ} {R : ℝ} (hk : cfg.CapsAt k R)
    {re : ℝ} (hR : 1 ≤ R) (hre : R⁻¹ ≤ re) (hre' : re ≤ R) (j : Fin 3 → ℤ) (n : ℤ) :
    cfg.μ k {p | baseGridCode (cfg.N k ^ (-re)) (nativeHorizontalLine (cfg.b k p.1) p.2) = j ∧
        ⌊cfg.hidden k p⌋ = n} ≤
      ENNReal.ofReal (cfg.K k * (cfg.N k ^ (-re)) ^ 3) := by
  have hN : 0 < cfg.N k := by linarith [h.scale k]
  have hRpos : 0 < R := by linarith
  have hc := (hk re 0 re hre hre' le_rfl hRpos.le hre hre').2.1 false j n
  have hset : {p : α × ℝ | cfg.z k (cfg.N k) re p = j ∧
      ⌊(if false = true then MvPolynomial.eval (cfg.x k p.1 p.2) (cfg.P k)
        else (cfg.x k p.1 p.2) 3) / (cfg.N k ^ (-(0 : ℝ)))⌋ = n} =
      {p | baseGridCode (cfg.N k ^ (-re)) (nativeHorizontalLine (cfg.b k p.1) p.2) = j ∧
        ⌊cfg.hidden k p⌋ = n} := by
    ext p
    simp only [z_eq_baseGridCode, Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq, neg_zero,
      Real.rpow_zero, div_one]
    rfl
  rw [hset] at hc
  refine hc.trans (le_of_eq ?_)
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
  congr 2
  push_cast
  ring

/-- **Group band cap.**  The good incidences of one initial-position/velocity
group (meshes `D`, `δv`) in a time window `[τ₁, τ₂]` and a quadratic hidden
band of half-width `3r` cost `K'·(τ₂ - τ₁ + w)·W_g·r^d`, where
`W_g = D² π(velocity bin)` and `K' = 81920·K·(4K+4)`.  The finite-mesh joint
cap at base mesh `δb` and hidden mesh `r` is the only density input. -/
theorem AssignmentLevel.group_band_cap (h : cfg.Valid) {k : ℕ} {s : ℝ}
    (a : cfg.AssignmentLevel k s)
    (D δv δb w r : ℝ) (hD : 0 < D) (hD1 : D ≤ 1) (hδv : 0 < δv) (hδvD : δv ≤ D)
    (hdefD : cfg.N k ^ (-cfg.e₀) ≤ D) (hδb : 0 < δb)
    (hδbD : (4 * cfg.K k + 4) * δb ≤ D) (hw : 2 * δb ≤ w)
    (hr : 0 < r) (hr1 : r ≤ 1) (h9 : 9 * δb ≤ r)
    (hcap : ∀ (j : Fin 3 → ℤ) (n z : ℤ),
      cfg.μ k {p | baseGridCode δb (nativeHorizontalLine (cfg.b k p.1) p.2) = j ∧
        ⌊cfg.hidden k p / r⌋ = n ∧ ⌊cfg.b k p.1 3 / δv⌋ = z} ≤
      ENNReal.ofReal (cfg.K k * δb ^ 3 * r ^ cfg.d * (cfg.π k).real {x : ℝ | ⌊x / δv⌋ = z}))
    (g : ℤ × ℤ × ℤ) (τ₁ τ₂ : ℝ) (c : Coeff)
    (hc : ‖c‖ ≤ 4 * cfg.K k + 4 + r) (hc2 : |c 2| ≤ r) :
    cfg.μ k (cfg.goodSet k s ∩ {p | cfg.groupCode k D δv p.1 = g ∧ p.2 ∈ Icc τ₁ τ₂ ∧
        |cfg.hidden k p - quadratic c p.2| ≤ 3 * r}) ≤
      ENNReal.ofReal (81920 * cfg.K k * (4 * cfg.K k + 4) * (τ₂ - τ₁ + w) *
        cfg.groupWeight k D δv g * r ^ cfg.d) := by
  classical
  have hK1 : 1 ≤ cfg.K k := h.subpower.1 k
  have hK0 : 0 ≤ cfg.K k := by linarith
  have : IsProbabilityMeasure (cfg.π k) := (h.basic k).2.2.1
  have hfin : IsFiniteMeasure (cfg.μ k) := h.incidence_finite k
  set U : Set (α × ℝ) := cfg.goodSet k s ∩ {p | cfg.groupCode k D δv p.1 = g ∧
    p.2 ∈ Icc τ₁ τ₂ ∧ |cfg.hidden k p - quadratic c p.2| ≤ 3 * r} with hUdef
  by_cases hUne : U.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hUne, measure_empty]
    exact zero_le
  obtain ⟨y₀, hy₀U⟩ := hUne
  have hy₀ : y₀ ∈ cfg.goodSet k s := hy₀U.1
  have hy₀t : y₀.2 ∈ Icc τ₁ τ₂ := hy₀U.2.2.1
  have hU : MeasurableSet U := by
    refine (measurableSet_goodSet h k s a.fitted_measurable).inter ?_
    have hq : Measurable (fun p : α × ℝ => quadratic c p.2) := by
      unfold quadratic
      fun_prop
    exact (measurableSet_group h k D δv g).inter ((measurable_snd measurableSet_Icc).inter
      (measurableSet_le ((measurable_hidden h k).sub hq).abs measurable_const))
  let center : Fin 3 → ℝ := ![(g.1 : ℝ) * D, (g.2.1 : ℝ) * D, (g.2.2 : ℝ) * δv]
  have hfl0 : ∀ p ∈ U, |cfg.b k p.1 0 - center 0| ≤ D := by
    intro p hp
    have hg : cfg.groupCode k D δv p.1 = g := hp.2.1
    show |cfg.b k p.1 0 - (g.1 : ℝ) * D| ≤ D
    rw [← hg]
    exact abs_sub_floor_mul_le (cfg.b k p.1 0) D hD
  have hfl1 : ∀ p ∈ U, |cfg.b k p.1 1 - center 1| ≤ D := by
    intro p hp
    have hg : cfg.groupCode k D δv p.1 = g := hp.2.1
    show |cfg.b k p.1 1 - (g.2.1 : ℝ) * D| ≤ D
    rw [← hg]
    exact abs_sub_floor_mul_le (cfg.b k p.1 1) D hD
  have hfl3 : ∀ p ∈ U, |cfg.b k p.1 3 - center 2| ≤ δv := by
    intro p hp
    have hg : cfg.groupCode k D δv p.1 = g := hp.2.1
    show |cfg.b k p.1 3 - (g.2.2 : ℝ) * δv| ≤ δv
    rw [← hg]
    exact abs_sub_floor_mul_le (cfg.b k p.1 3) δv hδv
  have hc0 : |center 0| ≤ cfg.K k + 1 := by
    have h1 := hfl0 y₀ hy₀U
    have h2 := goodSet_b0 hy₀
    calc |center 0| = |cfg.b k y₀.1 0 - (cfg.b k y₀.1 0 - center 0)| := by ring_nf
      _ ≤ |cfg.b k y₀.1 0| + |cfg.b k y₀.1 0 - center 0| := abs_sub _ _
      _ ≤ cfg.K k + 1 := by linarith
  have hc2' : |center 2| ≤ cfg.K k + 1 := by
    have h1 := hfl3 y₀ hy₀U
    have h2 := goodSet_b3 hy₀
    calc |center 2| = |cfg.b k y₀.1 3 - (cfg.b k y₀.1 3 - center 2)| := by ring_nf
      _ ≤ |cfg.b k y₀.1 3| + |cfg.b k y₀.1 3 - center 2| := abs_sub _ _
      _ ≤ cfg.K k + 1 := by linarith
  -- the clipped time window
  have ht₀ := goodSet_time hy₀
  set τ₁' := max τ₁ 0 with hτ₁'
  set τ₂' := min τ₂ 1 with hτ₂'
  have hτ' : τ₁' ≤ τ₂' := by
    apply max_le
    · exact le_min (hy₀t.1.trans hy₀t.2) (hy₀t.1.trans ht₀.2)
    · exact le_min (ht₀.1.trans hy₀t.2) zero_le_one
  have hτ₁0 : 0 ≤ τ₁' := le_max_right _ _
  have hτ₂1 : τ₂' ≤ 1 := min_le_right _ _
  set m := (τ₁' + τ₂') / 2 with hm
  set H := τ₂' - τ₁' + w with hH
  have hw0 : 0 ≤ w := by linarith
  have hmabs : |m| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have hHle : H ≤ τ₂ - τ₁ + w := by
    have : τ₂' ≤ τ₂ := min_le_left _ _
    have : τ₁ ≤ τ₁' := le_max_left _ _
    linarith
  have hcap' := original_native_group_band_cap (cfg.μ k) U hU (fun p => cfg.b k p.1) Prod.snd
    (fun p => ⌊cfg.b k p.1 3 / δv⌋) g.2.2 ((h.basic k).1.comp measurable_fst) measurable_snd
    (Int.measurable_floor.comp ((measurable_b_fst h k 3).div_const δv))
    0 c center m H D (4 * cfg.K k + 4) δb r cfg.d (cfg.K k)
    ((cfg.π k).real {x : ℝ | ⌊x / δv⌋ = g.2.2})
    (by linarith) hD.le (by linarith) hδb hr hr1 hK0 measureReal_nonneg
    (by linarith) hδbD h9 hmabs (by linarith)
    (by
      have : |m * center 2| ≤ cfg.K k + 1 := by
        rw [abs_mul]
        calc |m| * |center 2| ≤ 1 * (cfg.K k + 1) :=
              mul_le_mul hmabs hc2' (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      calc |center 0 + m * center 2| ≤ |center 0| + |m * center 2| := abs_add_le _ _
        _ ≤ _ := by linarith)
    (fun i => by simp; positivity) hc hc2
    (fun y hy => goodSet_time hy.1)
    (by
      intro y hy
      have hyt : y.2 ∈ Icc τ₁ τ₂ := hy.2.2.1
      have hyu := goodSet_time hy.1
      have h1 : τ₁' ≤ y.2 := max_le hyt.1 hyu.1
      have h2 : y.2 ≤ τ₂' := le_min hyt.2 hyu.2
      show |y.2 - m| ≤ H / 2
      rw [abs_le]; constructor <;> linarith)
    hfl0 hfl1 (fun y hy => (hfl3 y hy).trans hδvD)
    (fun y hy => (goodSet_defect hy.1).trans hdefD)
    (fun y hy => by
      have hg : cfg.groupCode k D δv y.1 = g := hy.2.1
      rw [← hg]
      rfl)
    (by
      intro y hy
      have hb := hy.2.2.2
      simpa [affineResidualIntercept, affineResidualSlope, hidden] using hb)
    (by
      intro j n
      simpa [hidden] using hcap j n g.2.2)
  refine hcap'.trans (ENNReal.ofReal_le_ofReal ?_)
  have hπ0 : 0 ≤ (cfg.π k).real {x : ℝ | ⌊x / δv⌋ = g.2.2} := measureReal_nonneg
  have hrd : 0 ≤ r ^ cfg.d := Real.rpow_nonneg hr.le _
  unfold groupWeight
  have hH0 : 0 ≤ H := by linarith
  calc 81920 * cfg.K k * (4 * cfg.K k + 4) * H * D ^ 2 * r ^ cfg.d *
        (cfg.π k).real {x : ℝ | ⌊x / δv⌋ = g.2.2}
      ≤ 81920 * cfg.K k * (4 * cfg.K k + 4) * (τ₂ - τ₁ + w) * D ^ 2 * r ^ cfg.d *
        (cfg.π k).real {x : ℝ | ⌊x / δv⌋ = g.2.2} := by gcongr
    _ = _ := by ring

end Data

end

end Submission.Obl.k4_critical_derivative_evaluation_lists
