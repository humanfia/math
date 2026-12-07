import Submission.Obl.br3_eps_heavy_strip_energy.Energy
import Submission.Obl.br3_regular_time_mesh_transfer.Parameters

namespace Submission.Obl.br3_eps_heavy_strip_energy

open Submission.Lib.BR3Incidence

/-- The heavy-strip estimate, allowing arbitrary real bush mass. -/
theorem estimate {s d : ℝ} (hs : 0 < s) (hsd : s < d) (hd1 : d < 1) :
    ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D →
      ∀ (P : Finset Plane) (M : ℝ) (T : Plane → Finset Plane),
      Configuration ρ η s d M P T → 0 < M →
      (∃ n₀ n₁ b : ℝ, n₀ ^ 2 + n₁ ^ 2 = 1 ∧
        ρ ^ ((d - s) / 100) * P.card ≤
          ((P.filter (fun x => |n₀ * x 0 + n₁ * x 1 - b| ≤ ρ ^ (1 / 2 : ℝ))).card : ℝ)) →
      c * ρ ^ (-s - (d - s) / 8) * M ≤ ((P.biUnion T).card : ℝ) := by
  classical
  let η : ℝ := min (s / 16) ((d - s) / 100)
  let t : ℝ := (s + 3 * d) / 4
  have hη : 0 < η := lt_min (by positivity) (by linarith)
  have hηs : η ≤ s / 16 := min_le_left _ _
  have hηgap : η ≤ (d - s) / 100 := min_le_right _ _
  have hst : s ≤ t := by dsimp [t]; linarith
  have htd : t < d := by dsimp [t]; linarith
  have hexp : 0 < s / 4 - η := by linarith
  obtain ⟨D₁, hD₁, hquarter⟩ :=
    Submission.Obl.br3_regular_time_mesh_transfer.exists_rpow_threshold
      (d := (1 / 4 : ℝ)) (e := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨D₂, hD₂, hsmall⟩ :=
    Submission.Obl.br3_regular_time_mesh_transfer.exists_rpow_threshold
      (d := s / 4 - η) (e := 1 / (2 * (18 : ℝ) ^ s)) hexp (by positivity)
  let K : ℝ := 256 * energyConstant d t * (10 : ℝ) ^ (t - s)
  have hK : 0 < K := by
    have := energyConstant_pos htd
    dsimp [K]
    positivity
  refine ⟨η, min 1 (min D₁ D₂), K⁻¹, hη,
    lt_min zero_lt_one (lt_min hD₁ hD₂), inv_pos.mpr hK, ?_⟩
  intro ρ hρ hρD P M T h hM hstrip
  have hρ1 : ρ ≤ 1 := (hρD.trans_le (min_le_left _ _)).le
  have hρD₁ : ρ < D₁ := hρD.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρD₂ : ρ < D₂ := hρD.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let a : ℝ := ρ ^ (1 / 4 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hρ _
  have haquarter : a ≤ 1 / 4 := hquarter ρ hρ hρD₁
  have ha1 : a ≤ 1 := by linarith
  have hρa : ρ ≤ a := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (show (1 / 4 : ℝ) ≤ 1 by norm_num))
  have hρw : ρ ≤ ρ ^ (1 / 2 : ℝ) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (show (1 / 2 : ℝ) ≤ 1 by norm_num))
  have hwa : ρ ^ (1 / 2 : ℝ) = a * a := by
    dsimp [a]
    rw [← Real.rpow_add hρ]
    norm_num
  have hdiscard : ρ ^ (-η) * (18 * a) ^ s ≤ 1 / 2 := by
    have hpower : ρ ^ (-η) * (18 * a) ^ s = (18 : ℝ) ^ s * ρ ^ (s / 4 - η) := by
      dsimp [a]
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hρ.le]
      calc
        _ = (18 : ℝ) ^ s * (ρ ^ (-η) * ρ ^ ((1 / 4 : ℝ) * s)) := by ring
        _ = _ := by rw [← Real.rpow_add hρ]; congr 2; ring
    rw [hpower]
    calc
      _ ≤ (18 : ℝ) ^ s * (1 / (2 * (18 : ℝ) ^ s)) :=
        mul_le_mul_of_nonneg_left (hsmall ρ hρ hρD₂) (by positivity)
      _ = 1 / 2 := by field_simp
  obtain ⟨n₀, n₁, b, hn, hheavy⟩ := hstrip
  let Q := P.filter (fun x => |n₀ * x 0 + n₁ * x 1 - b| ≤ ρ ^ (1 / 2 : ℝ))
  let V : Plane → Finset Plane := fun x => (T x).filter (fun l => a < |n₀ + n₁ * l 0|)
  have hQP : Q ⊆ P := Finset.filter_subset _ _
  have hV (x : Plane) (hx : x ∈ Q) : V x ⊆ T x ∧ M / 2 ≤ ((V x).card : ℝ) := by
    exact ⟨Finset.filter_subset _ _, transverse_fiber_card h hρ hρ1 hη.le hs.le hn
      haquarter hρa hdiscard (hQP hx)⟩
  have hclose (x : Plane) (hx : x ∈ Q) (y : Plane) (hy : y ∈ Q)
      (hne : ((V x) ∩ (V y)).Nonempty) : dist x y ≤ 10 * a := by
    obtain ⟨l, hl⟩ := hne
    obtain ⟨hlx, hly⟩ := Finset.mem_inter.mp hl
    have hgood := (Finset.mem_filter.mp hlx).2
    have hxl := (Finset.mem_filter.mp hlx).1
    have hyl := (Finset.mem_filter.mp hly).1
    exact transverse_points_close hn ha ha1 hρ.le hρw hwa
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
      (h.line_bound x (hQP hx) l hxl).1 hgood.le
      (h.incident x (hQP hx) l hxl) (h.incident y (hQP hy) l hyl)
  have hlocal := localized_union_bound h hρ hρ1 hη.le hs.le hst htd
    (hsd.trans hd1).le (R := 10 * a) (by linarith) hM
    (Real.rpow_pos_of_pos hρ ((d - s) / 100)) hQP hheavy hV hclose
  let γ : ℝ := s + (t - s) / 4 - 2 * η
  have hfactor : (256 * energyConstant d t) * (ρ ^ (-η)) ^ 2 * ρ ^ s *
      (10 * a) ^ (t - s) = K * ρ ^ γ := by
    calc
      _ = K * (ρ ^ (-η) * ρ ^ (-η) * ρ ^ s * (ρ ^ (1 / 4 : ℝ)) ^ (t - s)) := by
        dsimp [K, a]
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        ring
      _ = _ := by
        rw [← Real.rpow_mul hρ.le, ← Real.rpow_add hρ,
          ← Real.rpow_add hρ, ← Real.rpow_add hρ]
        congr 2
        dsimp [γ]
        ring
  rw [hfactor] at hlocal
  have hbudget : (d - s) / 100 ≤ γ + (-s - (d - s) / 8) := by
    dsimp [γ, t]
    linarith
  apply (mul_le_mul_iff_right₀ (mul_pos hK (Real.rpow_pos_of_pos hρ γ))).mp
  calc
    (K * ρ ^ γ) * (K⁻¹ * ρ ^ (-s - (d - s) / 8) * M) =
        (K * K⁻¹) * (ρ ^ γ * ρ ^ (-s - (d - s) / 8)) * M := by ring
    _ = ρ ^ (γ + (-s - (d - s) / 8)) * M := by
      rw [mul_inv_cancel₀ hK.ne', one_mul, ← Real.rpow_add hρ]
    _ ≤ ρ ^ ((d - s) / 100) * M := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 hbudget) hM.le
    _ ≤ (K * ρ ^ γ) * ((P.biUnion T).card : ℝ) := hlocal

end Submission.Obl.br3_eps_heavy_strip_energy
