import Mathlib
import Submission.Obl.br3_rw_two_scale_projection_exclusion.Final

/-!
# The two-scale exclusion of o124, inside the helper namespace

Own code (x0454); the selection it uses is x0452's (`Selection.lean`).
-/

set_option linter.unusedVariables false

namespace Submission.Obl.br3_rw_two_scale_projection_exclusion

open Finset

/-- The two-scale exclusion, from the weighted ABC principle: the parameters are
chosen before the scale, then the selection of x0452 and the ABC model core
give the contradiction. -/
theorem two_scale_exclusion (hWABC : WeightedABC) :
    ∀ a b g : ℝ, 0 < b → b ≤ a → a < 1 → a-b < g → g ≤ 1 → ∃ h : ℝ, 0 < h ∧ ∀ ζ : ℝ, 0 < ζ → ∃ ε D : ℝ, 0 < ε ∧ 1000*ε ≤ ζ ∧ ε ≤ h ∧ 0 < D ∧ ∀ r : ℝ, 0 < r → r < D → r < 1 → ∀ δ : ℝ, δ = r*r → ∀ (X : Finset (EuclideanSpace ℝ (Fin 2))) (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (C : Finset ℕ) (w ω : ℕ → ℝ) (F : ℕ → Finset (EuclideanSpace ℝ (Fin 2))), (∀ x ∈ X, 0 ≤ μ x ∧ x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1) → (∑ x ∈ X, μ x) = 1 → (∀ k ∈ C, 0 ≤ ω k ∧ w k ∈ Set.Icc (0 : ℝ) 1 ∧ F k ⊆ X) → (∑ k ∈ C, ω k) = 1 → δ ^ ε ≤ ∑ k ∈ C, ω k * (∑ x ∈ F k, μ x) → (∀ k ∈ C, 0 < ω k → ∀ Q : Finset (EuclideanSpace ℝ (Fin 2)), Q ⊆ F k → δ ^ ζ ≤ ∑ x ∈ Q, μ x → r ^ (-a+h) ≤ ((Q.image (fun x => ⌊(x 1-w k*x 0)/r⌋)).card : ℝ)) → (∀ k ∈ C, 0 < ω k → ∀ i : Fin 2 → ℤ, 0 < ∑ x ∈ X.filter (fun x => (fun j : Fin 2 => ⌊x j/r⌋) = i), μ x → ∀ Q : Finset (EuclideanSpace ℝ (Fin 2)), Q ⊆ (F k).filter (fun x => (fun j : Fin 2 => ⌊x j/r⌋) = i) → δ ^ ζ * (∑ x ∈ X.filter (fun x => (fun j : Fin 2 => ⌊x j/r⌋) = i), μ x) ≤ ∑ x ∈ Q, μ x → r ^ (-a+h) ≤ ((Q.image (fun x => ⌊(x 1-w k*x 0)/δ⌋)).card : ℝ)) → (∀ k ∈ C, 0 < ω k → (((F k).image (fun x => ⌊(x 1-w k*x 0)/δ⌋)).card : ℝ) ≤ δ ^ (-a-ε)) → (∀ k ∈ C, 0 < ω k → ∀ (i : ℤ) (z R : ℝ), r ≤ R → R ≤ 1 → ∑ x ∈ (F k).filter (fun x => ⌊(x 1-w k*x 0)/r⌋ = i ∧ |x 0-z| ≤ R), μ x ≤ δ ^ (-h) * R ^ b * (∑ x ∈ (F k).filter (fun x => ⌊(x 1-w k*x 0)/r⌋ = i), μ x)) → (∀ (i : ℤ) (z R : ℝ), δ ≤ R → R ≤ r → ∑ k ∈ C.filter (fun k => ⌊w k/r⌋ = i ∧ |w k-z| ≤ R), ω k ≤ δ ^ (-h) * (R/r) ^ g * (∑ k ∈ C.filter (fun k => ⌊w k/r⌋ = i), ω k)) → False := by
  intro a b g hb hba ha1 hgab hg1
  -- slack in the cardinality exponent
  obtain ⟨κ, hκ, hκ1, hκ2⟩ : ∃ κ : ℝ, 0 < κ ∧ a + κ < 1 ∧ a + κ - b < g := by
    have hmin : 0 < min (1 - a) (g - (a - b)) := lt_min (by linarith) (by linarith)
    have hm1 : min (1 - a) (g - (a - b)) ≤ 1 - a := min_le_left _ _
    have hm2 : min (1 - a) (g - (a - b)) ≤ g - (a - b) := min_le_right _ _
    exact ⟨min (1 - a) (g - (a - b)) / 2, by linarith, by linarith, by linarith⟩
  obtain ⟨e, hW, DW, he, hhW, hDW, hABC⟩ :=
    hWABC (a + κ) b g hb (by linarith) hκ1 hκ2 hg1
  -- the geometric tolerance
  obtain ⟨h, hh, hhe, hhW', hhκ⟩ :
      ∃ h : ℝ, 0 < h ∧ 16 * h ≤ e ∧ 16 * h ≤ hW ∧ 16 * h ≤ κ := by
    have hm0 : 0 < min (min e hW) κ := lt_min (lt_min he hhW) hκ
    have hm1 := min_le_left (min e hW) κ
    have hm2 := min_le_right (min e hW) κ
    have hm3 := min_le_left e hW
    have hm4 := min_le_right e hW
    exact ⟨min (min e hW) κ / 16, by positivity, by linarith, by linarith, by linarith⟩
  refine ⟨h, hh, fun ζ hζ => ?_⟩
  obtain ⟨ε, hε, hε1, hεh⟩ : ∃ ε : ℝ, 0 < ε ∧ 1000 * ε ≤ ζ ∧ ε ≤ h := by
    have hm1 := min_le_left (ζ / 1000) h
    exact ⟨min (ζ / 1000) h, lt_min (by positivity) hh, by linarith, min_le_right _ _⟩
  -- the small-scale thresholds
  obtain ⟨D1, hD1, hD1'⟩ := exists_small_rpow 40 (κ - h - 2 * ε) (by linarith)
  obtain ⟨D2, hD2, hD2'⟩ := exists_small_rpow 5 (hW - 2 * h) (by linarith)
  obtain ⟨D3, hD3, hD3'⟩ := exists_small_rpow 2560 (hW - 2 * h - 4 * ε) (by linarith)
  obtain ⟨D4, hD4, hD4'⟩ := exists_small_rpow 40960 (e - 2 * h - 6 * ε) (by linarith)
  obtain ⟨D5, hD5, hD5'⟩ := exists_small_rpow 720 (e - 2 * h - 2 * ε) (by linarith)
  obtain ⟨D6, hD6, hD6'⟩ := exists_small_rpow 2 (ζ - ε) (by linarith)
  obtain ⟨D7, hD7, hD7'⟩ := exists_small_rpow 64 (ζ - 2 * ε) (by linarith)
  refine ⟨ε, min (min (min D1 D2) (min D3 D4)) (min (min D5 D6) (min D7 DW)),
    hε, hε1, hεh, lt_min (lt_min (lt_min hD1 hD2) (lt_min hD3 hD4))
      (lt_min (lt_min hD5 hD6) (lt_min hD7 hDW)), ?_⟩
  intro r hr0 hrD hr1 δ hδ X μ C w ω F h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  simp only [lt_min_iff] at hrD
  obtain ⟨⟨⟨hr1', hr2'⟩, ⟨hr3', hr4'⟩⟩, ⟨⟨hr5', hr6'⟩, ⟨hr7', hrW⟩⟩⟩ := hrD
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδr : δ ≤ r := by
    rw [hδ]
    calc r * r ≤ r * 1 := mul_le_mul_of_nonneg_left hr1.le hr0.le
      _ = r := mul_one r
  let sys : ProjectionSystem a b g h ζ ε r δ :=
    ⟨X, μ, C, w, ω, F, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  -- the selection
  set T : ℝ := 4 * r ^ (-a - h - 2 * ε) with hT_def
  have hT : 0 < T := by positivity
  have hbudget : 2 * δ ^ (-a - ε) < r ^ (-a + h) * T := by
    rw [hδ, mul_self_rpow hr0, hT_def]
    have e1 : r ^ (-a + h) * (4 * r ^ (-a - h - 2 * ε)) = 4 * r ^ (2 * (-a - ε)) := by
      rw [mul_left_comm, ← Real.rpow_add hr0,
        show -a + h + (-a - h - 2 * ε) = 2 * (-a - ε) by ring]
    rw [e1]
    have := Real.rpow_pos_of_pos hr0 (2 * (-a - ε))
    linarith
  have hsmall : δ ^ ζ ≤ δ ^ ε / 2 := by
    have h6' := hD6' δ hδ0 (lt_of_le_of_lt hδr hr6')
    have h6'' := mul_rpow_add_le (x := ε) hδ0 h6'
    rw [show ε + (ζ - ε) = ζ by ring] at h6''
    linarith
  have hsq : (δ ^ ε) ^ 2 = δ ^ (2 * ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ0.le]
    ring_nf
  have hsmall₂ : δ ^ ζ ≤ (δ ^ ε) ^ 2 / 64 := by
    have h7' := hD7' δ hδ0 (lt_of_le_of_lt hδr hr7')
    have h7'' := mul_rpow_add_le (x := 2 * ε) hδ0 h7'
    rw [show 2 * ε + (ζ - 2 * ε) = ζ by ring] at h7''
    rw [hsq]
    linarith
  obtain ⟨sel⟩ := sys.select_strip hδ0 hδr hT hbudget hsmall hsmall₂
  -- the numerical budgets of the core
  have hθval : (δ ^ ε) ^ 2 / 512 = r ^ (4 * ε) / 512 := by
    rw [hsq, hδ, mul_self_rpow hr0]
    ring_nf
  have hθ : 0 < (δ ^ ε) ^ 2 / 512 := by positivity
  have hθ1 : (δ ^ ε) ^ 2 / 512 ≤ 1 := by
    have hq1 : δ ^ ε ≤ 1 := Real.rpow_le_one hδ0.le (by linarith) hε.le
    have hq2 : (δ ^ ε) ^ 2 ≤ 1 := pow_le_one₀ (Real.rpow_nonneg hδ0.le _) hq1
    linarith
  have hr5 : 0 < r / 5 := by positivity
  have hr5r : r / 5 ≤ r := by linarith
  have hneg : ∀ c : ℝ, 0 ≤ c → r ^ (-c) ≤ (r / 5) ^ (-c) := fun c hc =>
    Real.rpow_le_rpow_of_nonpos hr5 hr5r (by linarith)
  have hA : 10 * T ≤ (r / 5) ^ (-(a + κ)) := by
    have h1' := hD1' r hr0 hr1'
    have h1'' := mul_rpow_add_le (x := -(a + κ)) hr0 h1'
    rw [show -(a + κ) + (κ - h - 2 * ε) = -a - h - 2 * ε by ring] at h1''
    calc 10 * T = 40 * r ^ (-a - h - 2 * ε) := by rw [hT_def]; ring
      _ ≤ r ^ (-(a + κ)) := h1''
      _ ≤ (r / 5) ^ (-(a + κ)) := hneg _ (by linarith)
  have hδh : δ ^ (-h) = r ^ (-2 * h) := by
    rw [hδ, mul_self_rpow hr0]
    ring_nf
  have hKB' : 5 * δ ^ (-h) ≤ (r / 5) ^ (-hW) := by
    have h2' := hD2' r hr0 hr2'
    have h2'' := mul_rpow_add_le (x := -hW) hr0 h2'
    rw [show -hW + (hW - 2 * h) = -2 * h by ring] at h2''
    rw [hδh]
    exact h2''.trans (hneg _ (by linarith))
  have hKC' : 5 * (δ ^ (-h) / ((δ ^ ε) ^ 2 / 512)) ≤ (r / 5) ^ (-hW) := by
    have h3' := hD3' r hr0 hr3'
    have h3'' := mul_rpow_add_le (x := -hW) hr0 h3'
    rw [show -hW + (hW - 2 * h - 4 * ε) = -2 * h - 4 * ε by ring] at h3''
    have e1 : 5 * (δ ^ (-h) / ((δ ^ ε) ^ 2 / 512)) = 2560 * r ^ (-2 * h - 4 * ε) := by
      rw [hδh, hθval, Real.rpow_sub hr0]
      have : 0 < r ^ (4 * ε) := Real.rpow_pos_of_pos hr0 _
      field_simp
      ring
    rw [e1]
    exact h3''.trans (hneg _ (by linarith))
  have hmass : (r / 5) ^ e * (10 * T) ≤ (δ ^ ε) ^ 2 / 512 * (r ^ (-a + h) / 2) := by
    have h4' := hD4' r hr0 hr4'
    have h4'' := mul_rpow_add_le (x := 4 * ε - a + h) hr0 h4'
    rw [show 4 * ε - a + h + (e - 2 * h - 6 * ε) = e + (-a - h - 2 * ε) by ring] at h4''
    rw [hθval, hT_def]
    have hre : (r / 5) ^ e ≤ r ^ e := Real.rpow_le_rpow hr5.le hr5r he.le
    have e2 : r ^ (4 * ε) / 512 * (r ^ (-a + h) / 2) = r ^ (4 * ε - a + h) / 1024 := by
      rw [show 4 * ε - a + h = 4 * ε + (-a + h) by ring, Real.rpow_add hr0 (4 * ε) (-a + h)]
      ring
    rw [e2]
    calc (r / 5) ^ e * (10 * (4 * r ^ (-a - h - 2 * ε)))
        ≤ r ^ e * (10 * (4 * r ^ (-a - h - 2 * ε))) :=
          mul_le_mul_of_nonneg_right hre (by positivity)
      _ = 40 * r ^ (e + (-a - h - 2 * ε)) := by rw [Real.rpow_add hr0]; ring
      _ ≤ r ^ (4 * ε - a + h) / 1024 := by linarith
  have hfinal : 45 * T < (r / 5) ^ (-e) * (r ^ (-a + h) / 2) := by
    have h5' := hD5' r hr0 hr5'
    have h5'' := mul_rpow_add_le (x := -e - a + h) hr0 h5'
    rw [show -e - a + h + (e - 2 * h - 2 * ε) = -a - h - 2 * ε by ring] at h5''
    have hre : r ^ (-e) ≤ (r / 5) ^ (-e) := hneg e he.le
    have e3 : r ^ (-e) * (r ^ (-a + h) / 2) = r ^ (-e - a + h) / 2 := by
      rw [show -e - a + h = -e + (-a + h) by ring, Real.rpow_add hr0 (-e) (-a + h)]
      ring
    have hpos : 0 < r ^ (-e - a + h) := Real.rpow_pos_of_pos hr0 _
    calc 45 * T = 180 * r ^ (-a - h - 2 * ε) := by rw [hT_def]; ring
      _ < r ^ (-e - a + h) / 2 := by linarith
      _ = r ^ (-e) * (r ^ (-a + h) / 2) := e3.symm
      _ ≤ (r / 5) ^ (-e) * (r ^ (-a + h) / 2) :=
          mul_le_mul_of_nonneg_right hre (by positivity)
  have hABC' : WABCAt (a + κ) b g e hW (r / 5) :=
    hABC (r / 5) hr5 (lt_of_le_of_lt hr5r hrW)
  exact sel.false hABC' hr0 hr1 hδ hb.le (by linarith) (by linarith) hg1 hθ hθ1 hh.le
    hA hKB' hKC' hmass hfinal

end Submission.Obl.br3_rw_two_scale_projection_exclusion
