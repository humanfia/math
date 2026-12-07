import Submission.P2M.Context_496a48539c4d4fb0b9c9051702aae4f2
import Submission.Theorems.Thm_Geometry_Equichordal_fanWord_exists_common_disk
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCurve_analytic_derivative
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCharacteristic_product_bounds
import Submission.Theorems.Thm_Geometry_Equichordal_principal_fan_predecessor_lipschitz
import Submission.Theorems.Thm_Geometry_Equichordal_rescaled_iterates_quadratic_contraction
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_quadratic_contact_bound
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCurve_principal_prefix
import Submission.Theorems.Thm_Geometry_Equichordal_fanMajorant_uniform_local_bounds
import Mathlib.Tactic
                                                                   
                                                                         
                                                                             
                                                                            
                                                                                
                                                                            
                                                                      
                                                                         
                     

open Geometry.Equichordal Metric Set Filter Topology

theorem _root_.P2M_Sol_a0a7be16f7d84334b2a1ddde5c383000.solution (b : ℝ) (hb : 0 < b) (hb1 : b < 1 / 2)
    (φ : ℂ → ℂ × ℂ) (hφ : AnalyticAt ℂ φ 0)
    (hφ0 : φ 0 = (fanHalfCenter 0, 0)) (hφd : HasDerivAt φ (0, 1) 0)
    (R : ℝ) (hR : 0 < R) :
    let μ := (1 - 2 * b) / (1 + 2 * b)
    let Ψ := fanWordCurve (b : ℂ) μ φ
    ∃ r C : ℝ, 0 < r ∧ r < R ∧ 0 < C ∧
      ∀ w : ℕ → List Bool, (∀ n, fanWordIndex 0 (w n) = 0) →
        (∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) r,
          ‖Ψ (List.replicate n false ++ w n) z -
            Ψ (List.replicate n false) ((fanWordCharacteristic b (w n) : ℂ) * z)‖ ≤
              C * ((1 + μ) / 2) ^ n * ‖z‖ ^ 2) ∧
        TendstoUniformlyOn
          (fun n z => Ψ (List.replicate n false ++ w n) z -
            Ψ (List.replicate n false) ((fanWordCharacteristic b (w n) : ℂ) * z))
          (fun _ => 0) atTop (ball (0 : ℂ) r) := by
  let μ : ℝ := (1 - 2 * b) / (1 + 2 * b)
  let Ψ := fanWordCurve (b : ℂ) μ φ
  let F := fanPredecessor (b : ℂ) false
  let L := (1 + μ) / (2 * μ ^ 2)
  change ∃ r C : ℝ, 0 < r ∧ r < R ∧ 0 < C ∧ _
  obtain ⟨hμ, hμ1, hL, hcontract, ρ, hρ, _, hlip⟩ :=
    principal_fan_predecessor_lipschitz b hb hb1
  change 0 < μ at hμ
  change μ < 1 at hμ1
  change 0 < L at hL
  change L * μ ^ 2 < 1 at hcontract
  obtain ⟨P, Q, A, R₀, hP, hQ, hA, hR₀, hR₀R, hsmall, hwords⟩ :=
    fanWord_exists_common_disk b hb hb1 0 φ R hR hφ hφ0 (by rw [hφd.deriv])
  obtain ⟨hbounded, hlocal⟩ := fanMajorant_uniform_local_bounds P Q A R₀ hP.le hQ.le hA.le hR₀ hsmall
  obtain ⟨r, hr, hrR₀, hrange⟩ := hlocal ρ hρ
  let M := max (4 * P * R₀ ^ 2) (2 * Q * R₀)
  let C := (2 * M) / R₀ ^ 2
  have hM : 0 < M := lt_of_lt_of_le (by positivity : 0 < 2 * Q * R₀) (le_max_right _ _)
  have hC : 0 < C := by dsimp [C]; positivity
  have hcoef : ∀ w : List Bool, 0 < fanWordCharacteristic b w ∧ fanWordCharacteristic b w ≤ 1 := by
    obtain ⟨hq, hq1, hh⟩ := fanWordCharacteristic_product_bounds b hb hb1
    intro w
    exact ⟨(hh w).2.1, (hh w).2.2.1.trans (pow_le_one₀ hq.le hq1.le)⟩
  have hscale : ∀ (s : ℝ), 0 ≤ s → s ≤ 1 → ∀ (t : ℝ) (z : ℂ),
      z ∈ ball (0 : ℂ) t → (s : ℂ) * z ∈ ball (0 : ℂ) t := by
    intro s hs hs1 t z hz
    simp only [mem_ball, dist_zero_right] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
    exact (mul_le_of_le_one_left (norm_nonneg z) hs1).trans_lt hz
  have hpower : ∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) r, (μ : ℂ) ^ n * z ∈ ball (0 : ℂ) r := by
    intro n z hz
    exact_mod_cast hscale (μ ^ n) (pow_nonneg hμ.le n) (pow_le_one₀ hμ.le hμ1.le) r z hz
  have hbase : FanMajorantBound P Q A R₀ 0 φ := by
    simpa [fanWordIndex, fanWordCurve] using (hwords []).2.1
  have hbasean : AnalyticOnNhd ℂ φ (ball 0 R₀) := by
    simpa [fanWordCurve] using (hwords []).1
  have hcontact : ∀ w : List Bool, fanWordIndex 0 w = 0 →
      ∀ z ∈ ball (0 : ℂ) R₀,
        ‖Ψ w z - φ ((fanWordCharacteristic b w : ℂ) * z)‖ ≤ C * ‖z‖ ^ 2 := by
    intro w hw
    let c := fanWordCharacteristic b w
    have hc : 0 < c ∧ c ≤ 1 := hcoef w
    have hder := (fanWordCurve_analytic_derivative b hb hb1 φ hφ hφ0 hφd w).2.2
    have hgder : HasDerivAt (fun z : ℂ => φ ((c : ℂ) * z)) (0, (c : ℂ)) 0 := by
      have hdφ : HasDerivAt φ (0, 1) ((c : ℂ) * id (0 : ℂ)) := by simpa using hφd
      simpa only [Function.comp_def, id_eq, mul_one, Prod.smul_mk,
        smul_zero, smul_eq_mul, mul_zero] using
        hdφ.scomp 0 ((hasDerivAt_id (0 : ℂ)).const_mul (c : ℂ))
    apply holomorphic_quadratic_contact_bound (Ψ w) (fun z => φ ((c : ℂ) * z)) R₀ (2 * M) hR₀
      (hwords w).1.differentiableOn
    · intro z hz
      exact ((hbasean _ (hscale c hc.1.le hc.2 R₀ z hz)).comp
        (analyticAt_const.mul analyticAt_id)).differentiableAt.differentiableWithinAt
    · simpa [Ψ, hw, hφ0] using (hwords w).2.2.1
    · exact hder
    · exact hgder
    · intro z hz
      have hf := (hbounded 0 (Ψ w) (by simpa [hw, Ψ] using (hwords w).2.1) z hz).2
      have hg := (hbounded 0 φ hbase _ (hscale c hc.1.le hc.2 R₀ z hz)).2
      calc
        ‖Ψ w z - φ ((c : ℂ) * z)‖ ≤
            ‖Ψ w z - (fanHalfCenter 0, 0)‖ + ‖φ ((c : ℂ) * z) - (fanHalfCenter 0, 0)‖ :=
          by simpa only [norm_sub_rev ((fanHalfCenter 0, 0) : ℂ × ℂ)] using
            norm_sub_le_norm_sub_add_norm_sub (Ψ w z) (fanHalfCenter 0, 0) (φ ((c : ℂ) * z))
        _ ≤ M + M := add_le_add hf hg
        _ = 2 * M := by ring
  have horbit : ∀ (w : List Bool) (n i : ℕ), i ≤ n → ∀ z : ℂ,
      F^[i] (Ψ w ((μ : ℂ) ^ n * z)) =
        Ψ (List.replicate i false ++ w) ((μ : ℂ) ^ (n - i) * z) := by
    -- Each intermediate orbit point belongs to an actual centered prefix word.
    intro w n i hi z
    change (fanPredecessor (b : ℂ) false)^[i]
      (fanWordCurve (b : ℂ) μ φ w ((μ : ℂ) ^ n * z)) =
        fanWordCurve (b : ℂ) μ φ (List.replicate i false ++ w) ((μ : ℂ) ^ (n - i) * z)
    rw [(fanWordCurve_principal_prefix (b : ℂ) μ φ w i).1]
    congr 2
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hi]
  refine ⟨r, C, hr, hrR₀.trans hR₀R, hC, ?_⟩
  intro w hw
  let f := fun n => Ψ (w n)
  let g := fun n z => φ ((fanWordCharacteristic b (w n) : ℂ) * z)
  obtain ⟨he, ht⟩ := rescaled_iterates_quadratic_contraction F
    (ball ((-1 / 2 : ℂ), (0 : ℂ)) ρ) L μ C r hL.le hμ.le hμ1.le hC.le hr hcontract
    hlip f g
    (fun n z hz => hcontact (w n) (hw n) z (ball_subset_ball hrR₀.le hz)) (by
      intro n i hi z hz
      constructor
      · rw [show f n = Ψ (w n) from rfl, horbit (w n) n i hi z]
        have hidx := (fanWordCurve_principal_prefix (b : ℂ) μ φ (w n) i).2 (hw n)
        have hh := hrange 0 (Ψ (List.replicate i false ++ w n))
          (by simpa [hidx, Ψ] using (hwords (List.replicate i false ++ w n)).2.1)
          _ (hpower (n - i) z hz)
        simpa [mem_ball, dist_eq_norm, fanHalfCenter] using hh
      · have heq : g n ((μ : ℂ) ^ n * z) =
            Ψ [] ((μ : ℂ) ^ n * ((fanWordCharacteristic b (w n) : ℂ) * z)) := by
          simp [g, Ψ, fanWordCurve, mul_left_comm]
        rw [heq, horbit [] n i hi]
        have hidx := (fanWordCurve_principal_prefix (b : ℂ) μ φ [] i).2 (by rfl)
        have hh := hrange 0 (Ψ (List.replicate i false ++ []))
          (by
            have hh := (hwords (List.replicate i false ++ [])).2.1
            rw [hidx] at hh
            exact hh)
          _ (hpower (n - i) _ (hscale _ (hcoef (w n)).1.le (hcoef (w n)).2 r z hz))
        simpa [mem_ball, dist_eq_norm, fanHalfCenter] using hh)
  have hLμ : L * μ ^ 2 = (1 + μ) / 2 := by dsimp [L]; field_simp
  have heq : ∀ n z,
      F^[n] (f n ((μ : ℂ) ^ n * z)) - F^[n] (g n ((μ : ℂ) ^ n * z)) =
        Ψ (List.replicate n false ++ w n) z -
          Ψ (List.replicate n false) ((fanWordCharacteristic b (w n) : ℂ) * z) := by
    intro n z
    rw [show f n = Ψ (w n) from rfl, horbit (w n) n n le_rfl]
    have hg : g n ((μ : ℂ) ^ n * z) =
        Ψ [] ((μ : ℂ) ^ n * ((fanWordCharacteristic b (w n) : ℂ) * z)) := by
      simp [g, Ψ, fanWordCurve, mul_left_comm]
    rw [hg, horbit [] n n le_rfl]
    simp
  constructor
  · intro n z hz
    simpa only [heq, hLμ] using he n z hz
  · simpa only [heq] using ht

