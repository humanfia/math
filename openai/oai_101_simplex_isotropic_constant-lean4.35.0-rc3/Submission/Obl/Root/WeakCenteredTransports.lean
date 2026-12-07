import Submission.Obl.Root.GaussianL2MapLimit
import Submission.Obl.Entropy__centered_slack_transports

/-! Centering transports and taking slack limits without classical smoothness. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.WeakCenteredTransports

open Submission.Obl.Entropy__centered_slack_transports
open Submission.Lib.EntropyTools

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "γ" => stdGaussian E

/-- A Lipschitz Gaussian transport of a linear image can be centered without
changing any of its derivatives. -/
theorem center_transport {f : E → ℝ}
    (hf0 : ∀ x, 0≤f x) (hf : Integrable f volume)
    (hf2 : Integrable (fun x => f x*‖x‖^2) volume)
    (P : E ≃ₗ[ℝ] E) {G : E → E} {K : NNReal} (hG : LipschitzWith K G)
    (hlaw : Measure.map G γ=Measure.map P (volume.withDensity (fun x => ENNReal.ofReal (f x)))) :
    ∃ F : E → E, LipschitzWith K F ∧ MemLp F 2 γ ∧ (∫ x, F x ∂γ)=0 ∧
      Measure.map F γ=Measure.map (fun x => P (x-∫ y, f y • y))
        (volume.withDensity (fun x => ENNReal.ofReal (f x))) ∧
      ∀ x, fderiv ℝ F x=fderiv ℝ G x := by
  let ν := volume.withDensity (fun x => ENNReal.ofReal (f x))
  let L := P.toContinuousLinearEquiv.toContinuousLinearMap
  let b := ∫ y, f y • y
  have hPc : Continuous P := P.toContinuousLinearEquiv.continuous
  have hGlp := GaussianL2MapLimit.memLp_of_lipschitz hG
  have hmean : (∫ x, G x ∂γ)=P b := by
    calc
      _ = ∫ x, id x ∂Measure.map G γ :=
        (integral_map hG.continuous.measurable.aemeasurable continuous_id.aestronglyMeasurable).symm
      _ = ∫ x, id x ∂Measure.map P ν := by rw [hlaw]
      _ = ∫ x, P x ∂ν := integral_map hPc.measurable.aemeasurable continuous_id.aestronglyMeasurable
      _ = ∫ x, f x • P x := by
        rw [integral_withDensity_eq_integral_toReal_smul₀
          hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal (by simp)]
        simp only [ENNReal.toReal_ofReal (hf0 _)]
      _ = P b := by
        simpa [L,b] using L.integral_comp_comm (integrable_density_smul hf0 hf hf2)
  refine ⟨fun x => G x-P b,?_,hGlp.sub (memLp_const _),?_,?_,fun x => fderiv_sub_const _⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_sub_right] using hG.dist_le_mul x y
  · rw [integral_sub (hGlp.integrable (by norm_num)) (integrable_const _),hmean]
    simp
  · have h := congrArg (Measure.map (fun x => x-P b)) hlaw
    rw [Measure.map_map (by fun_prop) hG.continuous.measurable,
      Measure.map_map (by fun_prop) hPc.measurable] at h
    simpa only [Function.comp_def,map_sub] using h

/-- Measurable essentially bounded fields have Gaussian square-integrable entries. -/
theorem field_memLp {A : E → Mat} (hc : ∀ i j, Measurable (fun x => A x i j))
    (hb : ∃ R : ℝ, 0<R ∧ ∀ᵐ x ∂γ, ∀ i j, |A x i j|≤R) (i j : Fin m) :
    MemLp (fun x => A x i j) 2 γ := by
  obtain ⟨R,_,hR⟩ := hb
  exact MemLp.of_bound (hc i j).aestronglyMeasurable R
    (hR.mono fun x hx => by simpa only [Real.norm_eq_abs] using hx i j)

/-- The spectral slack limit is independent of transport smoothness. -/
theorem slack_limits {A : ℕ → E → Mat}
    (hAh : ∀ n x, (A n x).IsHermitian)
    (X : ℕ → Fin m → Mat)
    (hX : ∀ n r, X n r=Matrix.of (fun i j => ∫ x, x r*A n x i j ∂γ))
    (B : ℕ → Mat) (hBdef : ∀ n, B n=∑ r, X n r*X n r)
    (hB : ∀ n, (B n).PosSemidef) {energy δ : ℕ → ℝ}
    (henergy : ∀ n, 0≤energy n) (hδ : Tendsto δ atTop (𝓝 0))
    (hbound : ∀ n, energy n/500+
      (∑ i, rigidityWeight ((hB n).isHermitian.eigenvalues i))/1000≤δ n) :
    (∀ n r, (X n r).IsHermitian) ∧ Tendsto energy atTop (𝓝 0) ∧ Tendsto B atTop (𝓝 1) := by
  have hh := vanish_of_slack energy δ (fun n => (hB n).isHermitian.eigenvalues)
    henergy (fun n i => (hB n).eigenvalues_nonneg i) hδ hbound
  refine ⟨fun n r => ?_,hh.1,?_⟩
  · rw [hX]
    exact coefficient_isHermitian (A n) (hAh n) r
  · exact tendsto_matrix_one_of_eigenvalues B (fun n => (hB n).isHermitian)
      (eigenvalue_limits_of_weight _ (fun n i => (hB n).eigenvalues_nonneg i) hh.2)

end Submission.Obl.Root.WeakCenteredTransports
