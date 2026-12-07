import Submission.P2M.Context_82adc3d249f14605a67c0c4ff9bbb331
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_uncountable_pointwise_strict_endpoint_limit
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_uncountable_reciprocal_constant_product
import Submission.Theorems.Thm_Geometry_Equichordal_fanCharacteristicSet_semigroup
                                                                                                    
                                                                                                
                                                                       

open Geometry.Equichordal Metric Set Filter Topology

theorem _root_.P2M_Sol_e42ea05e94874e6c91eae7ac5d9b9789.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) :
    let ν := ((1 - 2 * cfg.b) / (1 + 2 * cfg.b)) *
      ((3 - 2 * cfg.b) / (3 + 2 * cfg.b))
    ∃ r : ℝ, 0 < r ∧ r < D.r ∧
      ∀ (N : ℕ) (S : Set ℂ) (c : ℂ), ¬ S.Countable → c ≠ 0 →
      ∀ (u v : ℂ → ℕ → List Bool) (p : ℂ → ℕ → ℂ × ℂ),
        (∀ z ∈ S, ∀ n, ‖(p z n).1‖ ≤ r ∧ ‖(p z n).2‖ ≤ r) →
        (∀ z ∈ S, Tendsto (p z) atTop (𝓝 (z, (D.B.μ : ℂ)^N * c / z))) →
        (∀ z ∈ S, Function.Injective (fun n =>
          (fanWordCore (u z n), fanWordCore (v z n)))) →
        (∀ z ∈ S, ∀ n, ∃ H : CartesianProjectiveHistory (cfg.b : ℂ) N,
          H.val 0 = affineToCP2 (-boundaryFanPhase D (u z n) (p z n).1) ∧
          H.val (Fin.last N) = affineToCP2 (boundaryFanPhase D (v z n) (p z n).2)) →
        ∃ a : ℝ, a ∈ fanCharacteristicSet cfg.b ∧ 0 < a ∧ a ≤ ν ∧
          (a : ℂ) * c ∈ boundaryHorizontalConstantProductSpectrum D := by
  classical
  obtain ⟨R, hR, _, hconstant⟩ := boundaryFanData_uncountable_reciprocal_constant_product cfg D
  obtain ⟨r, hr, hrR, hrD, hlimit⟩ :=
    boundaryFanData_uncountable_pointwise_strict_endpoint_limit cfg D R hR
  refine ⟨r, hr, hrD, ?_⟩
  intro N S c hS hc u v p hsmall hlim hinj hhist
  obtain ⟨u₀, v₀, cu, cv, hcu, hcv, hcu0, hcu1, hcv0, hcv1, hpos, hstrict, hunc⟩ :=
    hlimit S hS N u v p (fun z => (z, (D.B.μ : ℂ)^N * c / z))
      hsmall hlim hinj hhist
  let C : Set ℂ := {z ∈ S | ∃ H : CartesianProjectiveHistory (cfg.b : ℂ) N,
    H.val 0 = affineToCP2 (-boundaryFanPhase D u₀ ((cu : ℂ) * z)) ∧
    H.val (Fin.last N) = affineToCP2
      (boundaryFanPhase D v₀ ((cv : ℂ) * ((D.B.μ : ℂ)^N * c / z)))}
  have hcuC : (cu : ℂ) ≠ 0 := by exact_mod_cast hcu0.ne'
  have hμ : (D.B.μ : ℂ) ≠ 0 := by exact_mod_cast D.B.μ_mem.1.ne'
  let κ : ℂ := ((cu * cv : ℝ) : ℂ) * ((D.B.μ : ℂ)^N * c)
  have hκ : κ ≠ 0 := mul_ne_zero (by exact_mod_cast hpos.ne')
    (mul_ne_zero (pow_ne_zero N hμ) hc)
  have hmul (z : ℂ) : κ / ((cu : ℂ) * z) =
      (cv : ℂ) * ((D.B.μ : ℂ)^N * c / z) := by
    dsimp only [κ]
    push_cast
    by_cases hz : z = 0
    · simp [hz]
    · field_simp
  refine ⟨cu * cv,
    (fanCharacteristicSet_semigroup cfg.b cfg.b_pos cfg.b_lt_half).2.2.1 _ hcu _ hcv,
    hpos, hstrict, ?_⟩
  have hkval : κ / (D.B.μ : ℂ)^N = ((cu * cv : ℝ) : ℂ) * c := by
    dsimp only [κ]
    field_simp
  rw [← hkval]
  apply hconstant N u₀ v₀ κ hκ
  intro hcount
  apply hunc
  have hinj' : InjOn (fun z : ℂ => (cu : ℂ) * z) C :=
    fun x _ y _ h => mul_left_cancel₀ hcuC h
  apply countable_of_injective_of_countable_image hinj'
  apply hcount.mono
  rintro w ⟨z, hz, rfl⟩
  have hb : ‖z‖ ≤ r ∧ ‖(D.B.μ : ℂ)^N * c / z‖ ≤ r := by
    constructor
    · exact le_of_tendsto ((continuous_fst.tendsto _).comp (hlim z hz.1)).norm
        (Eventually.of_forall (fun n => (hsmall z hz.1 n).1))
    · exact le_of_tendsto ((continuous_snd.tendsto _).comp (hlim z hz.1)).norm
        (Eventually.of_forall (fun n => (hsmall z hz.1 n).2))
  have hnorm (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1) (t : ℂ) :
      ‖(d : ℂ) * t‖ ≤ ‖t‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
    exact mul_le_of_le_one_left (norm_nonneg t) hd1
  refine ⟨((hnorm cu hcu0 hcu1 z).trans hb.1).trans_lt hrR, ?_, ?_⟩
  · rw [hmul]
    exact ((hnorm cv hcv0 hcv1 _).trans hb.2).trans_lt hrR
  · simpa only [hmul] using hz.2

