import Submission.P2M.Context_c12f1723e7ca4a52a48ad87d0ee35b05
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_bounded_activity_word_type_limit
import Submission.Theorems.Thm_Geometry_Equichordal_fanCharacteristicSet_semigroup
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCharacteristic_explicit_strict_maximum
import Mathlib.Tactic
                                                                                         
                                                                       
                                                                                      
                     

open Geometry.Equichordal Metric Set Filter Topology

theorem _root_.P2M_Sol_5d902e5d862d4c5b8a9d10b8850f181c.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (r : ℝ) (hr : 0 < r) (hrD : r < D.r)
    (K : ℕ) (u v : ℕ → List Bool)
    (hu : ∀ n, (fanWordActiveTrace (u n)).length ≤ K)
    (hv : ∀ n, (fanWordActiveTrace (v n)).length ≤ K)
    (hinj : Function.Injective (fun n => (fanWordCore (u n), fanWordCore (v n)))) :
    let Ψ := fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B)
    let ν := ((1 - 2 * cfg.b) / (1 + 2 * cfg.b)) *
      ((3 - 2 * cfg.b) / (3 + 2 * cfg.b))
    ∃ (σ : ℕ → ℕ) (u₀ v₀ : List Bool) (cu cv : ℝ),
      StrictMono σ ∧ cu ∈ fanCharacteristicSet cfg.b ∧ cv ∈ fanCharacteristicSet cfg.b ∧
      0 < cu ∧ cu ≤ 1 ∧ 0 < cv ∧ cv ≤ 1 ∧
      0 < cu * cv ∧ cu * cv ≤ ν ∧
      TendstoUniformlyOn (fun n z => Ψ (u (σ n)) z)
        (fun z => Ψ u₀ ((cu : ℂ) * z)) atTop (closedBall (0 : ℂ) r) ∧
      TendstoUniformlyOn (fun n z => Ψ (v (σ n)) z)
        (fun z => Ψ v₀ ((cv : ℂ) * z)) atTop (closedBall (0 : ℂ) r) := by
  dsimp only
  obtain ⟨σ, u₀, cu, hσ, hcu, hcu0, hcu1, hcoreu, hlu⟩ :=
    boundaryFanData_bounded_activity_word_type_limit cfg D r hr hrD K u hu
  obtain ⟨τ, v₀, cv, hτ, hcv, hcv0, hcv1, hcorev, hlv⟩ :=
    boundaryFanData_bounded_activity_word_type_limit cfg D r hr hrD K (v ∘ σ)
      (fun n => hv (σ n))
  have hnot : ¬ (cu = 1 ∧ cv = 1) := by
    rintro ⟨hu1, hv1⟩
    have heq : (fanWordCore (u (σ (τ 0))), fanWordCore (v (σ (τ 0)))) =
        (fanWordCore (u (σ (τ 1))), fanWordCore (v (σ (τ 1)))) :=
      Prod.ext ((hcoreu hu1 (τ 0)).trans (hcoreu hu1 (τ 1)).symm)
        ((hcorev hv1 0).trans (hcorev hv1 1).symm)
    have : (0 : ℕ) = 1 := (hσ.comp hτ).injective (hinj heq)
    omega
  have hprodne : cu * cv ≠ 1 := by
    intro hp
    have hleu : cu * cv ≤ cu := mul_le_of_le_one_right hcu0.le hcv1
    have hlev : cu * cv ≤ cv := mul_le_of_le_one_left hcv0.le hcu1
    apply hnot
    exact ⟨le_antisymm hcu1 (hp ▸ hleu), le_antisymm hcv1 (hp ▸ hlev)⟩
  have hprodset : cu * cv ∈ fanCharacteristicSet cfg.b :=
    (fanCharacteristicSet_semigroup cfg.b cfg.b_pos cfg.b_lt_half).2.2.1 cu hcu cv hcv
  obtain ⟨w, _, hw⟩ := hprodset
  have hmax := (fanWordCharacteristic_explicit_strict_maximum cfg.b cfg.b_pos cfg.b_lt_half).2.2.2
    w (by simpa only [hw] using hprodne)
  rw [hw] at hmax
  refine ⟨σ ∘ τ, u₀, v₀, cu, cv, hσ.comp hτ, hcu, hcv,
    hcu0, hcu1, hcv0, hcv1, mul_pos hcu0 hcv0, hmax, ?_, hlv⟩
  intro V hV
  exact hτ.tendsto_atTop.eventually (hlu V hV)

