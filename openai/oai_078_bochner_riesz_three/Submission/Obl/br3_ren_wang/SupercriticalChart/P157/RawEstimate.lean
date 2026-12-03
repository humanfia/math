-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/P157/RawEstimate.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.Sampling
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.Separation
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.DeterministicSampling

/-
Ported to o209 by session x0827 from this LOT tree, o157 (parent of o209),
branch x0781 at commit c56162101101, file
Submission/Obl/br3_rw_point_excess_supercritical_window_gain/RawEstimate.lean.
Only the module and namespace prefix is renamed (to ...window_gain_narrow.P157);
all original attribution comments below are kept unchanged.
-/
namespace Submission.Obl.br3_ren_wang.SupercriticalChart.P157

/-- Once spatial nonconcentration is known, an arbitrary fixed polynomial
number of original point tags is harmless for R. Sampling and separation
keep the full original pencil at every retained tag. -/
theorem RwEstimate.on_raw_polynomial {s d b : ℝ} (hR : RwEstimate s d b)
    (hd : 0 < d) (hd2 : d ≤ 2) (A : ℝ) {α : ℝ} (hα : 0 < α) :
    ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ δ : ℝ, 0 < δ → δ < D → δ < 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        RawConfiguration δ η s d P m T → (P.card : ℝ) ≤ δ ^ (-A) →
        c * δ ^ (-b + α) * m ≤ ((P.biUnion T).card : ℝ) := by
  classical
  obtain ⟨ηC, DC, c, hηC, hDC, hc, hbound⟩ := hR.with_point_collisions hα
  let h := ηC / 4
  let η := h / 2
  have hh : 0 < h := by dsimp [h]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hηle : η ≤ ηC := by dsimp [η, h]; linarith
  have hmargin : 0 < ηC - h - η := by dsimp [η, h]; linarith
  obtain ⟨DS, hDS, hsamp⟩ := sample_polynomial_population hd hd2 hh A
  obtain ⟨D16, hD16, hsmall⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power hmargin
      (show (0 : ℝ) < 16 by norm_num)
  refine ⟨η, min DC (min DS D16), c, hη,
    lt_min hDC (lt_min hDS hD16), hc, ?_⟩
  intro δ hδ hδD hδ1 P m T cfg hPcap
  have hδC : δ < DC := hδD.trans_le (min_le_left _ _)
  have hδS : δ < DS := hδD.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ16 : δ < D16 := hδD.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Q, hQP, hQne, hQcap, hQlower, hQcounts⟩ :=
    hsamp δ η hδ hδS hδ1 hη.le (by dsimp [η]; rfl) P cfg.nonempty cfg.point_nc hPcap
  have hfactor : 16 * δ ^ (-h - η) ≤ δ ^ (-ηC) := by
    calc
      _ = (16 * δ ^ (ηC - h - η)) * δ ^ (-ηC) := by
        rw [mul_assoc, ← Real.rpow_add hδ]
        congr 1
        congr 1
        ring
      _ ≤ 1 * δ ^ (-ηC) := mul_le_mul_of_nonneg_right (hsmall δ hδ hδ16) (by positivity)
      _ = _ := one_mul _
  have hmass : δ ^ (-d) ≤ 8 * δ ^ (-η) * Q.card := by
    have h := mul_le_mul_of_nonneg_left hQlower
      (show 0 ≤ 8 * δ ^ (-η) by positivity)
    have heq : (8 * δ ^ (-η)) * (δ ^ (η - d) / 8) = δ ^ (-d) := by
      have hpow : δ ^ (-η) * δ ^ (η - d) = δ ^ (-d) := by
        rw [← Real.rpow_add hδ]
        congr 1
        ring
      nlinarith [hpow]
    simpa only [heq, mul_assoc] using h
  have hcfgQ : RawConfiguration δ ηC s d Q m T := by
    refine ⟨hQne, fun x hx => cfg.point_box x (hQP hx), ?_, cfg.mass_pos, ?_⟩
    · intro z R hδR hR1
      have hR0 : 0 ≤ R := hδ.le.trans hδR
      have hsplit : δ ^ (-d - h) = δ ^ (-h) * δ ^ (-d) := by
        rw [← Real.rpow_add hδ]
        congr 1
        ring
      calc
        _ ≤ 2 * δ ^ (-d - h) * R ^ d := hQcounts z R hδR
        _ = (2 * δ ^ (-h) * R ^ d) * δ ^ (-d) := by rw [hsplit]; ring
        _ ≤ (2 * δ ^ (-h) * R ^ d) * (8 * δ ^ (-η) * Q.card) :=
          mul_le_mul_of_nonneg_left hmass (by positivity)
        _ = (16 * δ ^ (-h - η)) * R ^ d * Q.card := by
          rw [show -h - η = -h + (-η) by ring, Real.rpow_add hδ]
          ring
        _ ≤ δ ^ (-ηC) * R ^ d * Q.card :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hfactor (by positivity)) (Nat.cast_nonneg _)
    · intro x hx
      obtain ⟨hm, hbox, hsep, hnc, hinc⟩ := cfg.fiber x (hQP hx)
      refine ⟨hm, hbox, hsep, ?_, hinc⟩
      intro z R hδR hR1
      refine (hnc z R hδR hR1).trans ?_
      have hηpow : δ ^ (-η) ≤ δ ^ (-ηC) :=
        Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (neg_le_neg hηle)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hηpow
          (Real.rpow_nonneg (hδ.le.trans hδR) _)) (Nat.cast_nonneg _)
  have hlocal : ∀ x ∈ Q, ((Q.filter (fun y => dist y x ≤ δ)).card : ℝ) ≤ δ ^ (-ηC) := by
    intro x hx
    have hc := hQcounts x δ le_rfl
    have heq : 2 * δ ^ (-d - h) * δ ^ d = 2 * δ ^ (-h) := by
      rw [mul_assoc, ← Real.rpow_add hδ]
      congr 1
      congr 1
      ring
    rw [heq] at hc
    have hηpow : 1 ≤ δ ^ (-η) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1.le (by linarith)
    have hfac : 2 * δ ^ (-h) ≤ 16 * δ ^ (-h - η) := by
      rw [show -h - η = -h + (-η) by ring, Real.rpow_add hδ]
      nlinarith [Real.rpow_pos_of_pos hδ (-h)]
    exact hc.trans (hfac.trans hfactor)
  have hresult := hbound δ hδ hδC hδ1 Q m T hcfgQ hlocal
  refine hresult.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
  intro l hl
  obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.mp hl
  exact Finset.mem_biUnion.mpr ⟨x, hQP hx, hl⟩

/-- R extends to every finite spatially nonconcentrated point population.
There is no separation, collision, or cardinality assumption on its points.
Retained points keep their entire original pencils. -/
theorem RwEstimate.on_raw {s d b : ℝ} (hR : RwEstimate s d b)
    (hd : 0 ≤ d) (hd2 : d ≤ 2) {α : ℝ} (hα : 0 < α) :
    ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ δ : ℝ, 0 < δ → δ < D → δ < 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        RawConfiguration δ η s d P m T →
        c * δ ^ (-b + α) * m ≤ ((P.biUnion T).card : ℝ) := by
  classical
  obtain ⟨ηC, DC, c, hηC, hDC, hc, hbound⟩ := hR.with_point_collisions hα
  let η := ηC / 2
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨DS, hDS, hsmall⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power hη
      (show (0 : ℝ) < 18432 by norm_num)
  refine ⟨η, min DC (min (1 / 4) DS), c, hη,
    lt_min hDC (lt_min (by norm_num) hDS), hc, ?_⟩
  intro δ hδ hδD hδ1 P m T cfg
  have hδC : δ < DC := hδD.trans_le (min_le_left _ _)
  have hδ4 : δ < 1 / 4 := hδD.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδS : δ < DS := hδD.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hfactor : 18432 * δ ^ (-η) ≤ δ ^ (-ηC) := by
    calc
      _ = (18432 * δ ^ η) * δ ^ (-ηC) := by
        rw [mul_assoc, ← Real.rpow_add hδ]
        congr 1
        congr 1
        dsimp [η]
        ring
      _ ≤ 1 * δ ^ (-ηC) := mul_le_mul_of_nonneg_right (hsmall δ hδ hδS) (by positivity)
      _ = _ := one_mul _
  have hC : 1 ≤ δ ^ (-η) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
    hδ hδ1.le (by linarith)
  obtain ⟨Q, hQP, hQne, _, hQnc, hQlocal⟩ := unseparated_frostman_selection
    hδ hδ4.le hd hd2 hC P cfg.nonempty cfg.point_nc
  have hcfgQ : RawConfiguration δ ηC s d Q m T := by
    refine ⟨hQne, fun x hx => cfg.point_box x (hQP hx), ?_, cfg.mass_pos, ?_⟩
    · intro z R hδR hR1
      exact (hQnc z R hδR hR1).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hfactor
          (Real.rpow_nonneg (hδ.le.trans hδR) _)) (Nat.cast_nonneg _))
    · intro x hx
      obtain ⟨hm, hbox, hsep, hnc, hinc⟩ := cfg.fiber x (hQP hx)
      refine ⟨hm, hbox, hsep, ?_, hinc⟩
      intro z R hδR hR1
      have hηpow : δ ^ (-η) ≤ δ ^ (-ηC) :=
        Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by dsimp [η]; linarith)
      exact (hnc z R hδR hR1).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hηpow
          (Real.rpow_nonneg (hδ.le.trans hδR) _)) (Nat.cast_nonneg _))
  have hlocal : ∀ x ∈ Q,
      ((Q.filter (fun y => dist y x ≤ δ)).card : ℝ) ≤ δ ^ (-ηC) := by
    intro x hx
    exact (hQlocal x).trans ((show (576 : ℝ) ≤ 18432 * δ ^ (-η) by
      nlinarith).trans hfactor)
  have h := hbound δ hδ hδC hδ1 Q m T hcfgQ hlocal
  refine h.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
  intro l hl
  obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.mp hl
  exact Finset.mem_biUnion.mpr ⟨x, hQP hx, hl⟩

end Submission.Obl.br3_ren_wang.SupercriticalChart.P157
