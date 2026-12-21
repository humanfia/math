import Submission.Obl.k4_wide_velocity_lists_scalar_preparation.CapTests

namespace Submission.Obl.k4_wide_velocity_lists_scalar_preparation

open MeasureTheory Set Filter

noncomputable section

namespace Data

variable {α : Type} [MeasurableSpace α] {cfg : Data α}

/-- The two analytical cap requirements in ScalarAdmissible, with exact
fixed density and a positive angular interval independent of the loss. -/
structure ScalarBounds (cfg : Data α) (k : ℕ) (r v m η : ℝ)
    (coeff : α → Fin 5 → ℝ) (law : Measure (α × ℝ)) : Prop where
  pure : ∀ (s : ℝ) (β : Fin 2 → ℤ) (j : ℤ), 0 ≤ s → s ≤ r + v →
    law {p | scalarCell (coeff p.1) p.2 (cfg.N k ^ (-m)) = β ∧
      ⌊scalarX (coeff p.1) p.2 / cfg.N k ^ (-s)⌋ = j} ≤
      ENNReal.ofReal (cfg.N k ^ η * (cfg.N k ^ (-m)) ^ 2 * cfg.N k ^ (cfg.d * r) *
        (cfg.N k ^ (-s)) ^ cfg.d)
  angular : ∀ (θ : ℝ) (β : Fin 2 → ℤ) (j b : ℤ), 0 < θ → θ ≤ m / 2 →
    law {p | scalarCell (coeff p.1) p.2 (cfg.N k ^ (-m)) = β ∧
      ⌊scalarX (coeff p.1) p.2 / cfg.N k ^ (-(r + v))⌋ = j ∧
      ⌊coeff p.1 1 / cfg.N k ^ (-θ)⌋ = b} ≤
      ENNReal.ofReal (cfg.N k ^ η * (cfg.N k ^ (-m)) ^ 2 * cfg.N k ^ (cfg.d * r) *
        (cfg.N k ^ (-(r + v))) ^ cfg.d * cfg.N k ^ (-cfg.S * θ))

theorem ScalarBounds.mono {k : ℕ} {r v m η : ℝ}
    {coeff : α → Fin 5 → ℝ} {law law' : Measure (α × ℝ)}
    (h : ScalarBounds cfg k r v m η coeff law) (hle : law' ≤ law) :
    ScalarBounds cfg k r v m η coeff law' := by
  constructor
  · intro s β j hs hsv
    exact (hle _).trans (h.pure s β j hs hsv)
  · intro θ β j b hθ hθm
    exact (hle _).trans (h.angular θ β j b hθ hθm)

/-- Original pure and joint caps supply all scalar cap tests uniformly in
incoming frames. At very shallow angular scales, the final loss pays for
the requested decay directly from the pure cap. -/
theorem Valid.eventually_scalar_bounds (h : Valid cfg)
    {r v m : ℝ} (hr : 0 < r) (hv : 0 < v) (hm : 100 * (r + v) < m)
    (hrU : r ≤ cfg.U) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ∀ ε : ℝ, ∀ f : ListFrame cfg k r v m ε,
      ScalarBounds cfg k r v m η f.coeff f.law := by
  have hm0 : 0 < m := by linarith
  have hrv : 0 ≤ r + v := by linarith
  let angFloor := min (η / (2 * cfg.S)) (m / 4)
  have hangFloor : 0 < angFloor := lt_min (by exact div_pos hη (by linarith [h.palette_pos]))
    (by positivity)
  have hangFloorm : angFloor ≤ m / 2 := (min_le_right _ _).trans (by linarith)
  have hN1 : ∀ k, 1 ≤ cfg.N k := fun k => by linarith [h.scale k]
  have hcost := Submission.Obl.k4_profile_density_bounds.eventually_subpower_mul_rpow_lt
    hN1 h.scale_limit h.loss_lower h.loss_subpower 4
    (show (0 : ℝ) < η / 2 by positivity) (show (0 : ℝ) ≤ 42000 by norm_num)
  filter_upwards [h.eventually_parent_geometry hr hrU, h.eventually_frame_mesh hr hv hm,
    h.eventually_fine_caps (show 0 < 100 * m by positivity) hrv hangFloor hangFloorm, hcost]
    with k a mesh caps hcost
  intro ε f
  have hN : 0 < cfg.N k := by linarith [h.scale k]
  have hK : 1 ≤ cfg.K k := h.loss_lower k
  have hK0 : 0 ≤ cfg.K k := by linarith
  have hcost : 42000 * cfg.K k ^ 4 ≤ cfg.N k ^ (η / 2) := by
    simpa only [Real.rpow_zero, mul_one] using hcost.le
  have hsmallCost : 8400 * cfg.K k ^ 3 ≤ cfg.N k ^ (η / 2) := by
    have hpow34 := pow_le_pow_right₀ hK (show (3 : ℕ) ≤ 4 by norm_num)
    have hcompare : 8400 * cfg.K k ^ 3 ≤ 42000 * cfg.K k ^ 4 := by
      nlinarith [pow_nonneg hK0 4]
    exact hcompare.trans hcost
  have hηhalf : cfg.N k ^ (η / 2) ≤ cfg.N k ^ η :=
    Real.rpow_le_rpow_of_exponent_le (hN1 k) (by linarith)
  have hfmesh := mesh ε f a
  constructor
  · intro s β j hs hsv
    apply (f.pure_cell_cap h a hfmesh caps s hs hsv β j).trans
    apply ENNReal.ofReal_le_ofReal
    calc
      8400 * cfg.K k ^ 3 * cfg.N k ^ (cfg.d * r) *
          (cfg.N k ^ (-m)) ^ 2 * (cfg.N k ^ (-s)) ^ cfg.d ≤
          cfg.N k ^ η * cfg.N k ^ (cfg.d * r) *
            (cfg.N k ^ (-m)) ^ 2 * (cfg.N k ^ (-s)) ^ cfg.d := by
        gcongr
        exact hsmallCost.trans hηhalf
      _ = _ := by ring
  · intro θ β j b hθ hθm
    by_cases hθangFloor : angFloor ≤ θ
    · have hc := f.translated_velocity_bin_cap h a hfmesh caps (r + v) θ
        hrv le_rfl hθangFloor hθm β j b
      apply hc.trans
      apply ENNReal.ofReal_le_ofReal
      calc
        42000 * cfg.K k ^ 4 * cfg.N k ^ (cfg.d * r) * (cfg.N k ^ (-m)) ^ 2 *
            (cfg.N k ^ (-(r + v))) ^ cfg.d * cfg.N k ^ (-cfg.S * θ) ≤
            cfg.N k ^ η * cfg.N k ^ (cfg.d * r) * (cfg.N k ^ (-m)) ^ 2 *
              (cfg.N k ^ (-(r + v))) ^ cfg.d * cfg.N k ^ (-cfg.S * θ) := by
          gcongr
          exact hcost.trans hηhalf
        _ = _ := by ring
    · have hθsmall : cfg.S * θ ≤ η / 2 := by
        have hθangFloor : θ ≤ angFloor := le_of_not_ge hθangFloor
        have hangFloorη : angFloor ≤ η / (2 * cfg.S) := min_le_left _ _
        have hh := (le_div_iff₀ (by linarith [h.palette_pos] : 0 < 2 * cfg.S)).mp
          (hθangFloor.trans hangFloorη)
        linarith
      have hcoeff : 8400 * cfg.K k ^ 3 ≤ cfg.N k ^ η * cfg.N k ^ (-cfg.S * θ) := by
        calc
          _ ≤ cfg.N k ^ (η / 2) := hsmallCost
          _ ≤ cfg.N k ^ (η + -cfg.S * θ) :=
            Real.rpow_le_rpow_of_exponent_le (hN1 k) (by linarith)
          _ = _ := Real.rpow_add hN _ _
      have hmon : f.law {p | scalarCell (f.coeff p.1) p.2 (cfg.N k ^ (-m)) = β ∧
          ⌊scalarX (f.coeff p.1) p.2 / cfg.N k ^ (-(r + v))⌋ = j ∧
          ⌊f.coeff p.1 1 / cfg.N k ^ (-θ)⌋ = b} ≤
          f.law {p | scalarCell (f.coeff p.1) p.2 (cfg.N k ^ (-m)) = β ∧
            ⌊scalarX (f.coeff p.1) p.2 / cfg.N k ^ (-(r + v))⌋ = j} :=
        measure_mono (fun p hp => ⟨hp.1, hp.2.1⟩)
      apply hmon.trans
      apply (f.pure_cell_cap h a hfmesh caps (r + v) hrv le_rfl β j).trans
      apply ENNReal.ofReal_le_ofReal
      calc
        8400 * cfg.K k ^ 3 * cfg.N k ^ (cfg.d * r) * (cfg.N k ^ (-m)) ^ 2 *
            (cfg.N k ^ (-(r + v))) ^ cfg.d ≤
            (cfg.N k ^ η * cfg.N k ^ (-cfg.S * θ)) * cfg.N k ^ (cfg.d * r) *
              (cfg.N k ^ (-m)) ^ 2 * (cfg.N k ^ (-(r + v))) ^ cfg.d := by
          gcongr
        _ = _ := by ring

end Data

end

end Submission.Obl.k4_wide_velocity_lists_scalar_preparation
