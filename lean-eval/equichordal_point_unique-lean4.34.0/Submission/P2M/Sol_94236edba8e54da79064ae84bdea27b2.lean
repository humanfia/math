import Submission.P2M.Context_921c64516d3c436cbbe188ec74e761a2
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_holomorphic_lift
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_isOpenMap_and_discrete_fibers
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Geometry.Manifold.Algebra.Monoid
                                                                     
                                                                                      
                                             
                                               

open Geometry.Equichordal Set Topology Filter Metric
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_94236edba8e54da79064ae84bdea27b2.solution (X : ℕ → Type*) [∀ n, TopologicalSpace (X n)]
    [∀ n, ChartedSpace ℂ (X n)] [∀ n, IsManifold 𝓘(ℂ, ℂ) ω (X n)]
    (f : ∀ i j, i ≤ j → C(X i, X j)) [DirectedSystem X (f · · ·)]
    (hf : ∀ i j h, IsOpenEmbedding (f i j h))
    [ChartedSpace ℂ (DirectLimit X f)] [IsManifold 𝓘(ℂ, ℂ) ω (DirectLimit X f)]
    (hj : ∀ n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun x : X n => (⟦⟨n, x⟩⟧ : DirectLimit X f)))
    (μ : ℂ) (hμ : μ ≠ 0) (hμlt : ‖μ‖ < 1)
    (p : ∀ n, X n → ℂ)
    (hp : ∀ n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (p n))
    (hstep : ∀ n x, p (n + 1) (f n (n + 1) (by omega) x) = μ * p n x)
    (hnonconst : ∀ n x, ¬ ∀ᶠ y in 𝓝 x, p n y = p n x)
    (r : ℝ) (hr : 0 < r) (hcover : ∀ n, ball (0 : ℂ) r ⊆ range (p n)) :
    ∃! Ψ : DirectLimit X f → ℂ,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Ψ ∧
      (∀ n (x : X n), Ψ ⟦⟨n, x⟩⟧ = (μ ^ n)⁻¹ * p n x) ∧
      Function.Surjective Ψ ∧ IsOpenMap Ψ ∧
      (∀ z : ℂ, IsDiscrete (Ψ ⁻¹' {z})) ∧
      (∀ x, ¬ ∀ᶠ y in 𝓝 x, Ψ y = Ψ x) := by
  let u : ∀ n, X n → ℂ := fun n x => (μ ^ n)⁻¹ * p n x
  have hua : ∀ n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (u n) := by
    intro n
    exact (contDiff_const.mul contDiff_id).contMDiff.comp (hp n)
  have hu : ∀ n x, u n x = u (n + 1) (f n (n + 1) (Nat.le_succ n) x) := by
    intro n x
    dsimp [u]
    rw [hstep, pow_succ]
    field_simp
  have hcompat : ∀ i j h x, u i x = u j (f i j h x) := by
    intro i j h x
    induction j, h using Nat.le_induction with
    | base => rw [DirectedSystem.map_self']
    | succ j h ih =>
        rw [← DirectedSystem.map_map' f h (Nat.le_succ j)]
        exact ih.trans (hu j _)
  obtain ⟨Ψ, hΨ, huniq⟩ := directLimit_holomorphic_lift X f hf hj u hua hcompat
  have hn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, Ψ y = Ψ x := by
    intro x hx
    obtain ⟨n, a, rfl⟩ := DirectLimit.exists_eq_mk f x
    apply hnonconst n a
    have he := (hj n).continuous.continuousAt.eventually hx
    filter_upwards [he] with y hy
    rw [hΨ.2, hΨ.2] at hy
    exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero n hμ)) hy
  obtain ⟨ho, hd⟩ := mdifferentiable_isOpenMap_and_discrete_fibers Ψ
    (hΨ.1.mdifferentiable (by simp)) hn
  refine ⟨Ψ, ⟨hΨ.1, hΨ.2, ?_, ho, hd, hn⟩, ?_⟩
  · intro z
    have ht : Tendsto (fun n : ℕ => μ ^ n * z) atTop (𝓝 (0 : ℂ)) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hμlt).mul_const z
    obtain ⟨n, hn⟩ := (ht.eventually (ball_mem_nhds (0 : ℂ) hr)).exists
    obtain ⟨x, hx⟩ := hcover n hn
    refine ⟨⟦⟨n, x⟩⟧, ?_⟩
    rw [hΨ.2]
    change (μ ^ n)⁻¹ * p n x = z
    rw [hx, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hμ), one_mul]
  · intro Φ hΦ
    exact huniq Φ ⟨hΦ.1, hΦ.2.1⟩

