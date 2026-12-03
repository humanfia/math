import Submission.Obl.br3_eps_global_normalization.Sampling.Geometry
import Submission.Obl.br3_eps_global_normalization.Sampling.Scales
import Submission.Obl.br3_weighted_graph_separation.Scales

/-! Adapted from: here:o005, session x0114, branch x0114-sampling_lib,
commit 537c091, Submission/Lib/BR3Sampling/Families.lean -/

namespace Submission.Obl.br3_eps_global_normalization.Sampling

open Submission.Lib.BR3Incidence

/-- Global normalization for arbitrary planar Frostman families. No incidence
relation is needed. The same subset of the global population serves every fiber. -/
theorem sample_planar_families {s h : ℝ} (hs : 0 < s) (hs2 : s ≤ 2) (hh : 0 < h) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ η M : ℝ, 0 < ρ → ρ < D →
      0 ≤ η → η ≤ h / 2 → 0 < M →
      ∀ {I : Type*} (P : Finset I) (G : Finset Plane) (T : I → Finset Plane),
        P.Nonempty → (P.card : ℝ) ≤ 64 * ρ ^ (-2 : ℝ) →
        (G.card : ℝ) ≤ 4096 * ρ ^ (-4 : ℝ) →
        (∀ x ∈ P, T x ⊆ G ∧ M ≤ ((T x).card : ℝ) ∧ ((T x).card : ℝ) ≤ 2 * M ∧
          Nonconcentrated ρ s (ρ ^ (-η)) (T x)) →
        ∃ W ⊆ G, (W.card : ℝ) ≤ (4 * ρ ^ (-s) / M) * G.card ∧
          (∀ x ∈ P, ρ ^ (η - s) / 8 ≤ ((W ∩ T x).card : ℝ)) ∧
          ∀ x ∈ P, ∀ (z : Plane) (r : ℝ), ρ ≤ r →
            (((W ∩ T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤
              2 * ρ ^ (-s - h) * r ^ s := by
  classical
  obtain ⟨D₁, hD₁, hbudget⟩ := exists_sampling_budget_power 4 hs hh
  obtain ⟨D₂, hD₂, hpower⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power
      (t := h / 2) (C := 64) (by positivity) (by norm_num)
  refine ⟨min 1 (min D₁ D₂), lt_min zero_lt_one (lt_min hD₁ hD₂), ?_⟩
  intro ρ η M hρ hρD hη hηh hM I P G T hP hPbound hGbound hT
  have hρ1 : ρ ≤ 1 := (hρD.trans_le (min_le_left _ _)).le
  have hρD₁ : ρ < D₁ := hρD.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρD₂ : ρ < D₂ := hρD.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hC : 1 ≤ ρ ^ (-η) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (neg_nonpos.mpr hη)
  have hsmall : 64 * ρ ^ (h - η) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith : h / 2 ≤ h - η))
      (by norm_num : (0 : ℝ) ≤ 64)).trans (hpower ρ hρ hρD₂)
  have hfactor : 64 * ρ ^ (-s - η) ≤ ρ ^ (-s - h) := by
    calc
      _ = (64 * ρ ^ (h - η)) * ρ ^ (-s - h) := by
        rw [mul_assoc, ← Real.rpow_add hρ]
        congr 1
        congr 1
        ring
      _ ≤ 1 * ρ ^ (-s - h) := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = _ := one_mul _
  by_cases hsmallM : M ≤ ρ ^ (-s)
  · refine ⟨G, Finset.Subset.refl _, ?_, ?_, ?_⟩
    · apply le_mul_of_one_le_left (Nat.cast_nonneg _)
      apply (le_div_iff₀ hM).mpr
      nlinarith [Real.rpow_pos_of_pos hρ (-s)]
    · intro x hx
      rw [Finset.inter_eq_right.mpr (hT x hx).1]
      have hne : (T x).Nonempty := Finset.card_pos.mp (by
        exact_mod_cast hM.trans_le (hT x hx).2.1)
      have hmass := (hT x hx).2.2.2.card_lower hρ hρ1 hne
      nlinarith [Real.rpow_pos_of_pos hρ (η - s)]
    · intro x hx z r hr
      have hrpos : 0 < r := hρ.trans_le hr
      rw [Finset.inter_eq_right.mpr (hT x hx).1]
      have hc := (hT x hx).2.2.2.count_le hC hs.le z r hr
      calc
        _ ≤ ρ ^ (-η) * r ^ s * (T x).card := hc
        _ ≤ ρ ^ (-η) * r ^ s * (2 * ρ ^ (-s)) :=
          mul_le_mul_of_nonneg_left ((hT x hx).2.2.1.trans (by linarith)) (by positivity)
        _ = 2 * ρ ^ (-s - η) * r ^ s := by
          rw [show -s - η = -s + (-η) by ring, Real.rpow_add hρ]
          ring
        _ ≤ 2 * ρ ^ (-s - h) * r ^ s := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith [Real.rpow_pos_of_pos hρ (-s - η)]
  · let p := ρ ^ (-s) / M
    let H := ρ ^ (-s - h) / 2
    have hp : 0 ≤ p := by dsimp [p]; positivity
    have hp1 : p ≤ 1 := (div_le_one hM).mpr (le_of_not_ge hsmallM)
    have hpM : p * M = ρ ^ (-s) := by dsimp [p]; field_simp
    have h32 : 32 * ρ ^ (-s - η) ≤ H := by dsimp [H]; linarith
    have h2 : (2 : ℝ) ^ s ≤ 4 := by
      have hb := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs2
      norm_num at hb
      exact hb
    have hend : ∀ x ∈ P, ∀ u ∈ G, ∀ v ∈ G, ∀ w ∈ G, ∀ t ∈ G,
        4 * p * ((rectangleTrace (T x) (fun l => l 0) (fun l => l 1) u v w t).card : ℝ) ≤
          H * (max ρ (rectangleWidth (fun l => l 0) (fun l => l 1) u v w t)) ^ s := by
      intro x hx u hu v hv w hw t ht
      let q := max ρ (rectangleWidth (fun l => l 0) (fun l => l 1) u v w t)
      have hq : 0 < q := hρ.trans_le (le_max_left _ _)
      have hcount := rectangle_trace_count_le hρ hs.le hC (hT x hx).2.2.2 u v w t
      have hid : ρ ^ (-s - η) = ρ ^ (-s) * ρ ^ (-η) := by
        rw [← Real.rpow_add hρ]
        congr 1
      calc
        _ ≤ (4 * p) * (ρ ^ (-η) * (2 * q) ^ s * (2 * M)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hcount.trans (mul_le_mul_of_nonneg_left (hT x hx).2.2.1 (by positivity))
        _ = (8 * (2 : ℝ) ^ s * ρ ^ (-s - η)) * q ^ s := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hq.le, hid]
          dsimp [p]
          field_simp
          ring
        _ ≤ (32 * ρ ^ (-s - η)) * q ^ s := by gcongr; linarith
        _ ≤ H * q ^ s := mul_le_mul_of_nonneg_right h32 (by positivity)
    have hGM : M ≤ (G.card : ℝ) := by
      obtain ⟨x, hx⟩ := hP
      exact (hT x hx).2.1.trans (by exact_mod_cast Finset.card_le_card (hT x hx).1)
    have hpG : ρ ^ (-s) ≤ p * G.card := by
      rw [← hpM]
      exact mul_le_mul_of_nonneg_left hGM hp
    have hHpow : H * ρ ^ s = ρ ^ (-h) / 2 := by
      dsimp [H]
      have hid : ρ ^ (-s - h) * ρ ^ s = ρ ^ (-h) := by
        rw [← Real.rpow_add hρ]
        congr 1
        ring
      nlinarith [hid]
    have hb : (P.card : ℝ) * Real.exp (-(p * M) / 4) +
        (P.card : ℝ) * (G.card : ℝ) ^ 4 * Real.exp (-(H * ρ ^ s) / 2) +
          Real.exp (-2 * p * G.card) < 1 := by
      rw [hpM, hHpow, show -(ρ ^ (-h) / 2) / 2 = -(ρ ^ (-h)) / 4 by ring]
      have hbase := hbudget ρ hρ hρD₁ P.card G.card (by positivity) (by positivity) hPbound hGbound
      have he : Real.exp (-2 * p * G.card) ≤ Real.exp (-2 * ρ ^ (-s)) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    obtain ⟨W, hWG, hsize, hlow, hupp⟩ := exists_box_sample G P T (fun l => l 0) (fun l => l 1)
      hρ hs.le (by dsimp [H]; positivity) hp hp1
      (fun x hx => (hT x hx).1) (fun x hx => (hT x hx).2.1) hend hb
    refine ⟨W, hWG, ?_, ?_, ?_⟩
    · convert hsize using 1
      dsimp [p]
      ring
    · intro x hx
      have hpow : ρ ^ (η - s) ≤ ρ ^ (-s) :=
        Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
      exact (show ρ ^ (η - s) / 8 ≤ p * M / 4 by
        rw [hpM]; nlinarith [Real.rpow_pos_of_pos hρ (-s)]).trans (hlow x hx)
    · intro x hx z r hr
      have hrpos : 0 < r := hρ.trans_le hr
      calc
        _ ≤ (((W ∩ T x).filter (fun l => |l 0 - z 0| ≤ r ∧ |l 1 - z 1| ≤ r)).card : ℝ) :=
          metric_ball_count_le_box _ _ _
        _ ≤ H * (2 * r) ^ s := hupp x hx (z 0) (z 1) r hr
        _ = (H * (2 : ℝ) ^ s) * r ^ s := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hrpos.le, mul_assoc]
        _ ≤ (H * 4) * r ^ s := by gcongr
        _ = _ := by dsimp [H]; ring

end Submission.Obl.br3_eps_global_normalization.Sampling
