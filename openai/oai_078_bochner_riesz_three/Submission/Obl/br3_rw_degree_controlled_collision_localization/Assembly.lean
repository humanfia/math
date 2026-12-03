/- o190/x0699: parameter order and power bookkeeping for the localization.

The source family is localized in two steps: `exists_selected_cell`
(Selection.lean) picks one populous collision cell with a small ORIGINAL line
union, and a cell witness (`CellWitnessProperty`, x0693's part) zooms that cell
into an exact two-sided configuration at scale `h / 2`. -/
import Submission.Obl.br3_rw_degree_controlled_collision_localization.Selection

set_option autoImplicit false

namespace Submission.Obl.br3_rw_degree_controlled_collision_localization

open scoped BigOperators

/-- The frozen statement, in the names of `Interfaces.lean`. -/
def Statement : Prop :=
  ∀ s d t : ℝ, 0 < s → s < 1 → s < t → t < d → d < 2 → t < 1 →
    SourceFamily s d t → TargetFamily s d t

/-- The cell witness: one populous point cell of side `a` with collision at
slope scale `h` and an ORIGINAL line union `Γ m` zooms into an exact two-sided
configuration at scale `h / 2`, losing only powers `h ^ (C ε)`. -/
def CellWitnessProperty (s d C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧
    ∀ ρ a h η : ℝ, 0 < ρ → 0 < a → ρ = a * h → a ≤ h → h < D → 0 ≤ η →
    h ^ ε ≤ ρ ^ η →
    ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      ExactConfiguration ρ η s d P m T → LowerPopulation ρ η d P →
      (∀ x ∈ P, LowerPopulation ρ η s (T x)) →
    ∀ (i : Fin 2 → ℤ) (Γ : ℝ),
      h ^ ε * a ^ d * P.card ≤ ((P.filter (fun x => pointTag a x = i)).card : ℝ) →
      h ^ (s + ε) ≤
        incidenceCollision (P.filter (fun x => pointTag a x = i)) m T (slopeTag h) →
      (((P.filter (fun x => pointTag a x = i)).biUnion T).card : ℝ) ≤ Γ * m →
      ∃ (P' : Finset Plane) (m' : ℕ) (T' : Plane → Finset Plane),
        ExactConfiguration (h / 2) (C * ε) s d P' m' T' ∧
        LowerPopulation (h / 2) (C * ε) d P' ∧
        (∀ x ∈ P', LowerPopulation (h / 2) (C * ε) s (T' x)) ∧
        ((P'.biUnion T').card : ℝ) ≤ h ^ (-(C * ε)) * Γ * m' ∧
        (h / 2) ^ (s + C * ε) ≤ incidenceCollision P' m' T' (slopeTag (h / 2))

/-- Powers of `h = ρ ^ b` against powers of `ρ` at the smaller exponent `β ≤ b`. -/
theorem rpow_neg_le_of_le {ρ β b c : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hβb : β ≤ b)
    (hc : 0 ≤ c) : ρ ^ (-(β * c)) ≤ (ρ ^ b) ^ (-c) := by
  rw [← Real.rpow_mul hρ.le]
  apply Real.rpow_le_rpow_of_exponent_ge hρ hρ1
  nlinarith

theorem le_rpow_of_le {ρ β b c : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hβb : β ≤ b)
    (hc : 0 ≤ c) : (ρ ^ b) ^ c ≤ ρ ^ (β * c) := by
  rw [← Real.rpow_mul hρ.le]
  apply Real.rpow_le_rpow_of_exponent_ge hρ hρ1
  nlinarith

/-- The line budget of the selected cell, in powers of `h`. -/
theorem cell_budget_le {ρ h ηs ε ζ s t : ℝ} (hρ : 0 < ρ) (hh : 0 < h) (hζ : ζ = ε / 2)
    (hρη4 : ρ ^ (-(4 * ηs)) ≤ h ^ (-(ε / 2))) :
    32 * ρ ^ (-ηs) * h ^ s * (ρ ^ (-(3 * ηs)) * h ^ (-t)) / h ^ (s + ζ) ≤
      32 * h ^ (-(t + ε)) := by
  have hρρ : ρ ^ (-ηs) * ρ ^ (-(3 * ηs)) = ρ ^ (-(4 * ηs)) := by
    rw [← Real.rpow_add hρ]
    congr 1
    ring
  have hhh : h ^ s * h ^ (-t) = h ^ (-t - ζ) * h ^ (s + ζ) := by
    rw [← Real.rpow_add hh, ← Real.rpow_add hh]
    congr 1
    ring
  have hsplit : h ^ (-(t + ε)) = h ^ (-(ε / 2)) * h ^ (-t - ζ) := by
    rw [← Real.rpow_add hh]
    congr 1
    rw [hζ]
    ring
  have hpos : 0 < h ^ (s + ζ) := Real.rpow_pos_of_pos hh _
  have heq : 32 * ρ ^ (-ηs) * h ^ s * (ρ ^ (-(3 * ηs)) * h ^ (-t)) / h ^ (s + ζ) =
      32 * (ρ ^ (-(4 * ηs)) * h ^ (-t - ζ)) := by
    rw [div_eq_iff hpos.ne']
    calc
      32 * ρ ^ (-ηs) * h ^ s * (ρ ^ (-(3 * ηs)) * h ^ (-t)) =
          32 * (ρ ^ (-ηs) * ρ ^ (-(3 * ηs))) * (h ^ s * h ^ (-t)) := by ring
      _ = 32 * (ρ ^ (-(4 * ηs)) * h ^ (-t - ζ)) * h ^ (s + ζ) := by
        rw [hρρ, hhh]
        ring
  rw [heq, hsplit]
  have := mul_le_mul_of_nonneg_right hρη4 (Real.rpow_nonneg hh.le (-t - ζ))
  calc
    32 * (ρ ^ (-(4 * ηs)) * h ^ (-t - ζ)) ≤ 32 * (h ^ (-(ε / 2)) * h ^ (-t - ζ)) :=
      mul_le_mul_of_nonneg_left this (by norm_num)
    _ = 32 * (h ^ (-(ε / 2)) * h ^ (-t - ζ)) := rfl

/-- The final strict line budget at the scale `h / 2`. -/
theorem final_budget_lt {h Γ C ε t ν : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (htν : 0 ≤ t + ν)
    (hΓ : Γ ≤ 32 * h ^ (-(t + ε))) (hsmall : 64 * h ^ (ν / 2) ≤ 1)
    (hCε : (C + 1) * ε ≤ ν / 2) :
    h ^ (-(C * ε)) * Γ < (h / 2) ^ (-(t + ν)) := by
  have hδ : 0 < h / 2 := by positivity
  have hδpow : h ^ (-(t + ν)) ≤ (h / 2) ^ (-(t + ν)) :=
    Real.rpow_le_rpow_of_nonpos hδ (by linarith) (by linarith)
  have hgap : 64 * h ^ (-(t + ((C + 1) * ε))) ≤ h ^ (-(t + ν)) := by
    have hsplit : h ^ (-(t + ((C + 1) * ε))) =
        h ^ (ν / 2) * h ^ (-(t + ν)) * h ^ (ν / 2 - (C + 1) * ε) := by
      rw [← Real.rpow_add hh, ← Real.rpow_add hh]
      congr 1
      ring
    have hle1 : h ^ (ν / 2 - (C + 1) * ε) ≤ 1 :=
      Real.rpow_le_one hh.le hh1 (by linarith)
    rw [hsplit]
    have hp := Real.rpow_nonneg hh.le (-(t + ν))
    calc
      64 * (h ^ (ν / 2) * h ^ (-(t + ν)) * h ^ (ν / 2 - (C + 1) * ε)) =
          (64 * h ^ (ν / 2)) * (h ^ (-(t + ν)) * h ^ (ν / 2 - (C + 1) * ε)) := by ring
      _ ≤ 1 * (h ^ (-(t + ν)) * 1) :=
        mul_le_mul hsmall (mul_le_mul_of_nonneg_left hle1 hp) (by positivity) (by norm_num)
      _ = h ^ (-(t + ν)) := by ring
  have hfirst : h ^ (-(C * ε)) * Γ ≤ 32 * h ^ (-(t + ((C + 1) * ε))) := by
    have hsplit : h ^ (-(t + ((C + 1) * ε))) = h ^ (-(C * ε)) * h ^ (-(t + ε)) := by
      rw [← Real.rpow_add hh]
      congr 1
      ring
    rw [hsplit]
    have := mul_le_mul_of_nonneg_left hΓ (Real.rpow_nonneg hh.le (-(C * ε)))
    calc
      h ^ (-(C * ε)) * Γ ≤ h ^ (-(C * ε)) * (32 * h ^ (-(t + ε))) := this
      _ = 32 * (h ^ (-(C * ε)) * h ^ (-(t + ε))) := by ring
  have hpos : 0 < h ^ (-(t + ((C + 1) * ε))) := Real.rpow_pos_of_pos hh _
  calc
    h ^ (-(C * ε)) * Γ ≤ 32 * h ^ (-(t + ((C + 1) * ε))) := hfirst
    _ < 64 * h ^ (-(t + ((C + 1) * ε))) := by linarith only [hpos]
    _ ≤ h ^ (-(t + ν)) := hgap
    _ ≤ (h / 2) ^ (-(t + ν)) := hδpow

/-- The population penalty of the selection. -/
theorem population_penalty_le {ρ h a ηs ε ζ s d : ℝ} (hρ : 0 < ρ) (hh : 0 < h)
    (ha : 0 < a) (hζ : ζ = ε / 2) (hρη2 : ρ ^ (-(2 * ηs)) ≤ h ^ (-(ε / 4)))
    (hsmall : 288 * h ^ (ε / 4) ≤ 1) :
    4 * ρ ^ (-ηs) * h ^ s * ((h ^ ε * a ^ d) * (9 * (ρ ^ (-ηs) * a ^ (-d)))) ≤
      h ^ (s + ζ) / 8 := by
  have had : a ^ d * a ^ (-d) = 1 := by
    rw [← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero]
  have hρρ : ρ ^ (-ηs) * ρ ^ (-ηs) = ρ ^ (-(2 * ηs)) := by
    rw [← Real.rpow_add hρ]
    congr 1
    ring
  have hA : 0 ≤ h ^ (s + ζ) := Real.rpow_nonneg hh.le _
  calc
    4 * ρ ^ (-ηs) * h ^ s * ((h ^ ε * a ^ d) * (9 * (ρ ^ (-ηs) * a ^ (-d)))) =
        36 * (ρ ^ (-ηs) * ρ ^ (-ηs)) * (h ^ ε * h ^ s) * (a ^ d * a ^ (-d)) := by ring
    _ = 36 * ρ ^ (-(2 * ηs)) * (h ^ ε * h ^ s) := by rw [hρρ, had, mul_one]
    _ ≤ 36 * h ^ (-(ε / 4)) * (h ^ ε * h ^ s) := by
      have hn : 0 ≤ h ^ ε * h ^ s := by positivity
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hρη2 (by norm_num)) hn
    _ = (36 * h ^ (ε / 4)) * h ^ (s + ζ) := by
      have he : h ^ (-(ε / 4)) * (h ^ ε * h ^ s) = h ^ (ε / 4) * h ^ (s + ζ) := by
        rw [← Real.rpow_add hh, ← Real.rpow_add hh, ← Real.rpow_add hh]
        congr 1
        rw [hζ]
        ring
      calc
        36 * h ^ (-(ε / 4)) * (h ^ ε * h ^ s) =
            36 * (h ^ (-(ε / 4)) * (h ^ ε * h ^ s)) := by ring
        _ = 36 * (h ^ (ε / 4) * h ^ (s + ζ)) := by rw [he]
        _ = (36 * h ^ (ε / 4)) * h ^ (s + ζ) := by ring
    _ ≤ (1 / 8) * h ^ (s + ζ) :=
      mul_le_mul_of_nonneg_right (by linarith) hA
    _ = h ^ (s + ζ) / 8 := by ring

/-- The degree budget is exactly the scale-`h` line budget. -/
theorem degree_budget_eq {ρ b ηs t d : ℝ} (hρ : 0 < ρ) :
    ρ ^ (-ηs) * (ρ ^ (1 - b)) ^ d *
        (ρ ^ (-ηs) * (ρ ^ (1 - b)) ^ (t - d) * ρ ^ (-(t + ηs))) =
      ρ ^ (-(3 * ηs)) * (ρ ^ b) ^ (-t) := by
  rw [← Real.rpow_mul hρ.le, ← Real.rpow_mul hρ.le, ← Real.rpow_mul hρ.le]
  simp only [← Real.rpow_add hρ]
  congr 1
  ring

/-- The localization, assuming the cell witness. -/
theorem targetFamily_of_source {s d t C : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hst : s < t) (hC : 0 < C) (hW : CellWitnessProperty s d C)
    (hA : SourceFamily s d t) : TargetFamily s d t := by
  classical
  intro ν η' D' hν hη' hD'
  -- tolerances
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min ν η' / (4 * (C + 2)) := ⟨_, rfl⟩
  have hmin : 0 < min ν η' := lt_min hν hη'
  have hε : 0 < ε := by rw [hεdef]; exact div_pos hmin (by positivity)
  have hCε : (C + 2) * ε ≤ min ν η' / 4 := by
    rw [hεdef]
    have hC2 : 0 < C + 2 := by linarith
    field_simp
    nlinarith
  have hCεν : (C + 2) * ε ≤ ν / 4 := hCε.trans (by linarith [min_le_left ν η'])
  have hCεη : (C + 2) * ε ≤ η' / 4 := hCε.trans (by linarith [min_le_right ν η'])
  have hCεν' : C * ε ≤ ν := by nlinarith
  have hCεη' : C * ε ≤ η' := by nlinarith
  have hC1ε : (C + 1) * ε ≤ ν / 2 := by nlinarith
  obtain ⟨ζ, hζdef⟩ : ∃ ζ : ℝ, ζ = ε / 2 := ⟨_, rfl⟩
  have hζ : 0 < ζ := by rw [hζdef]; positivity
  obtain ⟨β, hβ, _hβ2, hsrc⟩ := hA ζ hζ
  obtain ⟨DW, hDW, hwit⟩ := hW ε hε
  obtain ⟨D₁, hD₁, hsmall₁⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      (t := ε / 4) (C := 288) (by positivity) (by norm_num)
  obtain ⟨D₂, hD₂, hsmall₂⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      (t := ε / 2) (C := 2) (by positivity) (by norm_num)
  obtain ⟨D₃, hD₃, hsmall₃⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      (t := ν / 2) (C := 64) (by positivity) (by norm_num)
  obtain ⟨Dh, hDhdef⟩ : ∃ Dh : ℝ, Dh = min (min DW D') (min D₁ (min D₂ D₃)) := ⟨_, rfl⟩
  have hDh : 0 < Dh := hDhdef ▸ lt_min (lt_min hDW hD') (lt_min hD₁ (lt_min hD₂ hD₃))
  obtain ⟨ηs, hηsdef⟩ : ∃ ηs : ℝ, ηs = β * ε / 8 := ⟨_, rfl⟩
  have hηs : 0 < ηs := by rw [hηsdef]; positivity
  obtain ⟨ρ, hρ, hρD, hρ1, P, m, T, hcfg, hLP, hLT, hunion, b, hβb, hb2, hcoll, hdeg⟩ :=
    hsrc ηs ηs (Dh ^ β⁻¹) hηs hηs (Real.rpow_pos_of_pos hDh _)
  -- the two scales
  have hb : 0 < b := hβ.trans_le hβb
  obtain ⟨h, hhdef⟩ : ∃ h : ℝ, h = ρ ^ b := ⟨_, rfl⟩
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = ρ ^ (1 - b) := ⟨_, rfl⟩
  rw [← hhdef, ← hadef] at hcoll
  rw [← hadef] at hdeg
  have hh : 0 < h := hhdef ▸ Real.rpow_pos_of_pos hρ b
  have ha : 0 < a := hadef ▸ Real.rpow_pos_of_pos hρ (1 - b)
  have hρah : ρ = a * h := by
    rw [hadef, hhdef, ← Real.rpow_add hρ, show 1 - b + b = 1 by ring, Real.rpow_one]
  have hah : a ≤ h := by
    rw [hadef, hhdef]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
  have hh1 : h ≤ 1 := hhdef ▸ Real.rpow_le_one hρ.le hρ1.le hb.le
  have ha1 : a ≤ 1 := hah.trans hh1
  have hρa : ρ ≤ a := by
    calc
      ρ = ρ ^ (1 : ℝ) := (Real.rpow_one ρ).symm
      _ ≤ a := hadef ▸ Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
  have hρh : ρ ≤ h := hρa.trans hah
  have hhD : h < Dh := by
    calc
      h ≤ ρ ^ β := hhdef ▸ Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le hβb
      _ < (Dh ^ β⁻¹) ^ β := Real.rpow_lt_rpow hρ.le hρD hβ
      _ = Dh := Real.rpow_inv_rpow hDh.le hβ.ne'
  rw [hDhdef] at hhD
  have hhDW : h < DW := hhD.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hhD' : h < D' := hhD.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hhD₁ : h < D₁ := hhD.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hhD₂ : h < D₂ := hhD.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hhD₃ : h < D₃ := hhD.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hs₁ := hsmall₁ h hh hhD₁
  have hs₂ := hsmall₂ h hh hhD₂
  have hs₃ := hsmall₃ h hh hhD₃
  -- source tolerances against powers of `h`
  have hρη2 : ρ ^ (-(2 * ηs)) ≤ h ^ (-(ε / 4)) := by
    have := rpow_neg_le_of_le (c := ε / 4) hρ hρ1.le hβb (by positivity)
    rw [hηsdef, hhdef]
    convert this using 3
    ring
  have hρη4 : ρ ^ (-(4 * ηs)) ≤ h ^ (-(ε / 2)) := by
    have := rpow_neg_le_of_le (c := ε / 2) hρ hρ1.le hβb (by positivity)
    rw [hηsdef, hhdef]
    convert this using 3
    ring
  have hηsh : h ^ ε ≤ ρ ^ ηs := by
    calc
      h ^ ε ≤ h ^ (ε / 8) := Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)
      _ ≤ ρ ^ (β * (ε / 8)) := hhdef ▸ le_rpow_of_le hρ hρ1.le hβb (by positivity)
      _ = ρ ^ ηs := by rw [hηsdef]; ring_nf
  -- the selection
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = h ^ (s + ζ) := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = ρ ^ (-(3 * ηs)) * h ^ (-t) := ⟨_, rfl⟩
  obtain ⟨wmin, hwmindef⟩ : ∃ wmin : ℝ, wmin = h ^ ε * a ^ d := ⟨_, rfl⟩
  have hApos : 0 < A := hAdef ▸ Real.rpow_pos_of_pos hh _
  have hBpos : 0 < B := by rw [hBdef]; positivity
  have hwmin : 0 ≤ wmin := by rw [hwmindef]; positivity
  have hunion' : ((P.biUnion T).card : ℝ) ≤ ρ ^ (-(t + ηs)) * m := hunion.le
  have hbudget : ρ ^ (-ηs) * a ^ d * (ρ ^ (-ηs) * a ^ (t - d) * ρ ^ (-(t + ηs))) ≤ B := by
    rw [hBdef, hadef, hhdef]
    exact (degree_budget_eq hρ).le
  have hcoll' : A ≤ spatialCollision h a P m T := by
    rw [hAdef, hhdef, ← Real.rpow_mul hρ.le]
    rw [hhdef] at hcoll
    exact hcoll
  have hpop : 4 * ρ ^ (-ηs) * h ^ s * (wmin * (9 * (ρ ^ (-ηs) * a ^ (-d)))) ≤ A / 8 := by
    rw [hwmindef, hAdef]
    exact population_penalty_le hρ hh ha hζdef hρη2 hs₁
  obtain ⟨i, _hi, hcolli, hcosti, hpopi⟩ := exists_selected_cell (A := A) (B := B)
    (Kdeg := ρ ^ (-ηs) * a ^ (t - d)) (Λ := ρ ^ (-(t + ηs))) (wmin := wmin)
    hcfg hLP hρ hρa ha1 hρh hρ1.le hηs.le hs.le hs1.le hApos hBpos hwmin
    hdeg hunion' hbudget hcoll' hpop
  -- the cell witness
  obtain ⟨Γ, hΓdef⟩ : ∃ Γ : ℝ, Γ = 32 * ρ ^ (-ηs) * h ^ s * B / A := ⟨_, rfl⟩
  rw [← hΓdef] at hcosti
  have hcolli' : h ^ (s + ε) ≤
      incidenceCollision (P.filter (fun x => pointTag a x = i)) m T (slopeTag h) := by
    refine le_trans ?_ hcolli
    have hsplit : h ^ (s + ε) = h ^ (ε / 2) * h ^ (s + ζ) := by
      rw [← Real.rpow_add hh]
      congr 1
      rw [hζdef]
      ring
    rw [hsplit, hAdef]
    calc
      h ^ (ε / 2) * h ^ (s + ζ) ≤ (1 / 2) * h ^ (s + ζ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hh.le _)
      _ = h ^ (s + ζ) / 2 := by ring
  have hpopi' : h ^ ε * a ^ d * P.card ≤
      ((P.filter (fun x => pointTag a x = i)).card : ℝ) := by
    simpa only [hwmindef] using hpopi
  obtain ⟨P', m', T', hC', hLP', hLT', hU', hV'⟩ :=
    hwit ρ a h ηs hρ ha hρah hah hhDW hηs.le hηsh P m T hcfg hLP hLT i Γ hpopi'
      hcolli' hcosti
  -- final bookkeeping at the scale `h / 2`
  have hδ : 0 < h / 2 := by positivity
  have hδ1 : h / 2 ≤ 1 := by linarith
  have hm' : 0 < (m' : ℝ) := Nat.cast_pos.mpr hC'.2.2.2.2.1
  have hΓ : Γ ≤ 32 * h ^ (-(t + ε)) := by
    rw [hΓdef, hBdef, hAdef]
    exact cell_budget_le hρ hh hζdef hρη4
  have hunionfinal : ((P'.biUnion T').card : ℝ) < (h / 2) ^ (-(t + ν)) * m' := by
    have hlt := final_budget_lt hh hh1 (by linarith) hΓ hs₃ hC1ε
    calc
      ((P'.biUnion T').card : ℝ) ≤ h ^ (-(C * ε)) * Γ * m' := hU'
      _ < (h / 2) ^ (-(t + ν)) * m' := mul_lt_mul_of_pos_right hlt hm'
  have hδD : h / 2 < D' := by linarith
  have hδlt1 : h / 2 < 1 := by linarith
  refine ⟨h / 2, hδ, hδD, hδlt1, P', m', T',
    hC'.weaken hδ hδ1 hCεη', fun x hx => ?_, fun x hx => ?_, hunionfinal, ?_⟩
  · exact (hLP'.weaken hδ hδ1 hCεη') x hx
  · exact (hLT' x hx).weaken hδ hδ1 hCεη'
  · refine le_trans ?_ hV'
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)

/-- The frozen statement from the cell witness. -/
theorem statement_of_cellWitness
    (hW : ∀ s d : ℝ, 0 < s → s < 1 → 0 < d → d < 2 → ∃ C : ℝ, 0 < C ∧ CellWitnessProperty s d C) :
    Statement := by
  intro s d t hs hs1 hst htd hd2 _ht1 hA
  obtain ⟨C, hC, hWC⟩ := hW s d hs hs1 (by linarith) hd2
  exact targetFamily_of_source hs hs1 hst hC hWC hA

end Submission.Obl.br3_rw_degree_controlled_collision_localization
