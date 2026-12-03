import Submission.Obl.br3_isotropic_uniform_rate_gap.LastContra
import Submission.Obl.br3_isotropic_uniform_rate_gap.StripExists

/-!
# The zero-aspect gap

From the universal rate `β > γ`, a near-saturated zero-aspect table at a small precision
has a velocity strip of constant mass (`strip_exists`); its strip part is near-saturated
(`near_saturated_part`); the last-block test of shape `(0, l)` and duration `1 - l` obeys
universality (`lastBlock_univ`); the two-slope inequality, the counting bounds and the
heavy-cell bound then contradict the saturation (`final_arith`).
-/

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset Submission.Lib.BR3Transport Submission.Obl.br3_fixed_shape_cap_standardization
open Obs

/-- A positive power of `ε` is small for small `ε`. -/
theorem eventually_rpow_le {a C : ℝ} (ha : 0 < a) (hC : 0 < C) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ε ^ a ≤ C := by
  refine ⟨C ^ (1 / a), Real.rpow_pos_of_pos hC _, ?_⟩
  intro ε hε hεlt
  have h1 : ε ^ a ≤ (C ^ (1 / a)) ^ a :=
    Real.rpow_le_rpow hε.le hεlt.le ha.le
  rw [← Real.rpow_mul hC.le, one_div_mul_cancel ha.ne', Real.rpow_one] at h1
  exact h1

/-- `log (1/ε)` is large for small `ε`. -/
theorem eventually_log_ge (L : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → L ≤ Real.log (1 / ε) := by
  refine ⟨Real.exp (-L), Real.exp_pos _, ?_⟩
  intro ε hε hεlt
  have h1 : Real.log ε < -L := by
    rw [← Real.log_exp (-L)]
    exact Real.log_lt_log hε hεlt
  rw [one_div, Real.log_inv]
  linarith

/-- No near-saturated zero-aspect table at a small precision. -/
theorem no_near_saturated {γ β : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hγβ : γ < β) (hβ2 : β ≤ 2)
    (H : ∀ E : ℝ, 0 ≤ E → UniformRate γ β E) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (h : ℝ) (n m : ℕ) (p : Fin n → Fin m → ℝ) (V A₀ : Fin n → ℂ) (c : Fin m → ℝ)
        (r z w : Fin m → ℂ),
        ZeroTable ε γ h p V A₀ c r z w → tabScore p c ≤ (h + β - δ) * Real.log (1 / ε) := by
  classical
  have hβ : 0 < β := hγ0.trans hγβ
  have hβγ : 0 < β - γ := by linarith
  -- constants
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 1000 / β ^ 2 ≤ (N : ℝ) := ⟨_, Nat.le_ceil _⟩
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hN250 : (250 : ℝ) ≤ N := by
    refine le_trans ?_ hN
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨l, hl_def⟩ : ∃ l : ℝ, l = β / (400 * N) := ⟨_, rfl⟩
  have hl : 0 < l := by rw [hl_def]; positivity
  have hl4 : l ≤ 1 / 4 := by
    rw [hl_def, div_le_iff₀ (by positivity)]
    nlinarith
  have h2l : β / (200 * (N : ℝ)) = 2 * l := by rw [hl_def]; field_simp; ring
  have hl2N : l < 1 / (2 * (N : ℝ)) := by
    rw [hl_def, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : ℝ, d₀ = (β - γ) / 40 := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (β - γ) / 40 := ⟨_, rfl⟩
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀ : ℝ, μ₀ = (β - γ) / 8 := ⟨_, rfl⟩
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℝ, m₀ = β ^ 2 / 12800 := ⟨_, rfl⟩
  have hm₀pos : 0 < m₀ := by rw [hm₀]; positivity
  have hm₀1 : m₀ ≤ 1 := by rw [hm₀, div_le_one (by norm_num)]; nlinarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = m₀ * β * (β - γ) ^ 2 * l / 5120 := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; positivity
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = δ := ⟨_, rfl⟩
  have hκpos : 0 < κ := by rw [hκ]; exact hδpos
  have hd₀pos : 0 < d₀ := by rw [hd₀]; positivity
  have hd₀1 : d₀ ≤ 1 := by rw [hd₀]; linarith
  have hηpos : 0 < η := by rw [hη]; positivity
  have hd : 0 < d₀ * l := mul_pos hd₀pos hl
  have hd2 : d₀ * l ≤ 1 / 2 := by
    have : d₀ * l ≤ 1 * (1 / 4) := mul_le_mul hd₀1 hl4 hl.le (by norm_num)
    linarith
  have hδβ : δ ≤ β / 8 := by
    have hb1 : β - γ ≤ 2 := by linarith
    have hsq : (β - γ) ^ 2 ≤ 4 := by nlinarith
    have h1 : m₀ * β * (β - γ) ^ 2 * l ≤ 1 * β * 4 * (1 / 4) := by
      have a1 : m₀ * β ≤ 1 * β := mul_le_mul_of_nonneg_right hm₀1 hβ.le
      have a2 : m₀ * β * (β - γ) ^ 2 ≤ 1 * β * 4 :=
        mul_le_mul a1 hsq (by positivity) (by positivity)
      exact mul_le_mul a2 hl4 hl.le (by positivity)
    rw [hδ]
    linarith
  -- thresholds
  obtain ⟨ε₁, hε₁, Huniv⟩ := univAt_of_uniform H hκpos
  obtain ⟨ε₂, hε₂, Hstrip⟩ := strip_exists hβ hβ2 N hN
  obtain ⟨ε₃, hε₃, H₃⟩ := eventually_rpow_le hl (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨ε₄, hε₄, H₄⟩ := eventually_rpow_le (sub_pos.mpr hl2N) (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨ε₅, hε₅, H₅⟩ := eventually_log_ge
    (max (finalThreshold β γ l m₀) (heavyThreshold β γ l m₀))
  have hε₀ : 0 < min (min (min ε₁ ε₂) (min ε₃ ε₄)) (min ε₅ (1 / 2)) :=
    lt_min (lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄)) (lt_min hε₅ (by norm_num))
  refine ⟨δ, hδpos, _, hε₀, ?_⟩
  intro ε hε hεlt h n m p V A₀ c r z w hT
  have hε1' : ε < min ε₁ 1 := by
    refine lt_min ?_ ?_
    · exact hεlt.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    · exact (hεlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))).trans (by norm_num)
  have hε1 : ε < 1 := hε1'.trans_le (min_le_right _ _)
  have hε2 : ε < ε₂ :=
    hεlt.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hε3 : ε < ε₃ :=
    hεlt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε4 : ε < ε₄ :=
    hεlt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hε5 : ε < ε₅ := hεlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hU := Huniv ε hε hε1'
  by_contra hcon
  rw [not_le] at hcon
  -- the strip
  obtain ⟨s, hs1, hs2, rS, zS, hrS, hzS, hmass⟩ :=
    Hstrip ε hε hε2 γ h δ n m p V A₀ c r z w hδβ hT hcon.le
  let Z : Fin n × Fin m → Bool := fun x => decide
    (|((V x.1 - zS (childCell s (c x.2) (w x.2))) * rS (childCell s (c x.2) (w x.2))).im| ≤
      ε ^ (β / (200 * (N : ℝ))))
  have hm1eq : fiberMass (lawOf p) Z true = ∑ i, ∑ j,
      if |((V i - zS (childCell s (c j) (w j))) * rS (childCell s (c j) (w j))).im| ≤
        ε ^ (β / (200 * (N : ℝ))) then p i j else 0 := by
    unfold fiberMass
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases hc : |((V i - zS (childCell s (c j) (w j))) * rS (childCell s (c j) (w j))).im| ≤
        ε ^ (β / (200 * (N : ℝ)))
    · have hZ : Z (i, j) = true := decide_eq_true hc
      rw [if_pos hZ, if_pos hc]
      rfl
    · have hZ : Z (i, j) ≠ true := fun h' => hc (of_decide_eq_true h')
      rw [if_neg hZ, if_neg hc]
  have hm₁ : m₀ ≤ fiberMass (lawOf p) Z true := by rw [hm1eq, hm₀]; exact hmass
  have hm₁pos : 0 < fiberMass (lawOf p) Z true := hm₀pos.trans_le hm₁
  -- the strip part
  have hT' := partTable_zero hε hε1 hT Z true hm₁pos
  have hS' := near_saturated_part hε hε1 hT hU hcon.le Z hm₁pos
  have hstrip' : ∀ i j, 0 < partTable p Z true i j →
      |((V i - zS (childCell s (c j) (w j))) * rS (childCell s (c j) (w j))).im| ≤
        ε ^ (2 * l) := by
    intro i j hij
    have hZ : Z (i, j) = true := by
      by_contra hZ
      have e : partTable p Z true i j =
          if Z (i, j) = true then lawOf p (i, j) / fiberMass (lawOf p) Z true else 0 := rfl
      rw [e, if_neg hZ] at hij
      exact lt_irrefl 0 hij
    rw [← h2l]
    exact of_decide_eq_true hZ
  have hεl : ε ^ l ≤ 1 / 8 := H₃ ε hε hε3
  have hs8 : 8 * ε ^ (1 - l) ≤ s := by
    have h4 := H₄ ε hε hε4
    have e : ε ^ (1 - l) = ε ^ (1 / (2 * (N : ℝ)) - l) * ε ^ (1 - 1 / (2 * (N : ℝ))) := by
      rw [← Real.rpow_add hε]; ring_nf
    have hpos : 0 < ε ^ (1 - 1 / (2 * (N : ℝ))) := Real.rpow_pos_of_pos hε _
    have hmul := mul_le_mul_of_nonneg_right h4 hpos.le
    have : 8 * ε ^ (1 - l) ≤ ε ^ (1 - 1 / (2 * (N : ℝ))) := by
      rw [e]
      linarith
    exact this.trans hs1
  have hL := H₅ ε hε hε5
  exact last_block_contradiction rS zS hrS hzS hε hε1 hβ2 hγ0 hγβ hl hl4 hεl hs8 hm₀pos hm₀1
    hm₁ hd₀ hη hμ₀ hδ hκ hT' hU hS' hstrip' (le_trans (le_max_left _ _) hL)
    (le_trans (le_max_right _ _) hL)

/-- The zero-aspect gap: a strict improvement of the universal rate at aspect zero. -/
theorem zero_gap {γ β : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hγβ : γ < β) (hβ2 : β ≤ 2)
    (H : ∀ E : ℝ, 0 ≤ E → UniformRate γ β E) :
    ∃ δ : ℝ, 0 < δ ∧ UniformRate γ (β - δ) 0 := by
  obtain ⟨δ, hδ, ε₀, hε₀, Hno⟩ := no_near_saturated hγ0 hγ1 hγβ hβ2 H
  refine ⟨δ, hδ, ?_⟩
  intro κ₀ hκ₀
  refine ⟨ε₀, hε₀, ?_⟩
  intro ρ hρ hρ1 a ha haE n m p μ ν V A₀ c r z w h hp hprob hrow hcol hnorm hc hsep hcompat
    hroot
  have ha0 : a = 0 := le_antisymm haE ha
  subst ha0
  have hρ0 : ρ < ε₀ := hρ1.trans_le (min_le_left _ _)
  have hρ1' : ρ < 1 := hρ1.trans_le (min_le_right _ _)
  have hμ : (fun i => ∑ j, p i j) = μ := funext fun i => (hrow i).symm
  have hT : ZeroTable ρ γ h p V A₀ c r z w := by
    refine ⟨hp, hprob, hnorm, hc, hsep, ?_, ?_⟩
    · intro i j hij
      obtain ⟨h1, h2, h3, h4⟩ := hcompat i j hij
      refine ⟨⟨h1, by simpa using h2⟩, ⟨h3, by simpa using h4⟩⟩
    · rw [hμ]
      intro B A R Z W hB hBA hA hR
      exact hroot B A R Z W hB hBA (by simpa using hA) hR
  have hb := Hno ρ hρ hρ0 h n m p V A₀ c r z w hT
  have hl : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1')
  have hsum := frozen_score_sum_eq p μ ν c hp hrow hcol
  have hts : tabScore p c = 2 * condEnt (tableLaw p) (fun x : Fin n × Fin m => c x.2)
      Prod.fst - mutInf (tableLaw p) Prod.fst Prod.snd := rfl
  rw [hsum]
  have : (2 * condEnt (tableLaw p) (fun x : Fin n × Fin m => c x.2) Prod.fst -
      mutInf (tableLaw p) Prod.fst Prod.snd) / Real.log (1 / ρ) ≤ h + β - δ := by
    rw [div_le_iff₀ hl, ← hts]
    exact hb
  have e : (1 - γ) * 0 - (mutInf (tableLaw p) Prod.fst Prod.snd -
      2 * condEnt (tableLaw p) (fun x : Fin n × Fin m => c x.2) Prod.fst) /
        Real.log (1 / ρ) = (2 * condEnt (tableLaw p) (fun x : Fin n × Fin m => c x.2)
      Prod.fst - mutInf (tableLaw p) Prod.fst Prod.snd) / Real.log (1 / ρ) := by ring
  rw [e]
  linarith

end Submission.Obl.br3_isotropic_uniform_rate_gap
