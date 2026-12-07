import Submission.P2M.Context_b84120086b064de4ba2ed7fabc99adf9
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.DirectedInverseSystem
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Constructions
import Mathlib.Tactic
                                     
                                             
                                          
                                           
                                     
                     

open Set Topology Filter Metric

theorem _root_.P2M_Sol_e7756a1f42a949c78e5fa9dbfe77fc18.solution (X : ℕ → Type*) [∀ n, TopologicalSpace (X n)]
    (f : ∀ i j, i ≤ j → C(X i, X j)) [DirectedSystem X (f · · ·)]
    (μ : ℂ) (hμ : μ ≠ 0) (hμlt : ‖μ‖ < 1)
    (p : ∀ n, X n → ℂ) (hp : ∀ n, Continuous (p n))
    (hstep : ∀ n x, p (n + 1) (f n (n + 1) (Nat.le_succ n) x) = μ * p n x)
    (r : ℝ) (hr : 0 < r) (hcover : ∀ n, ball (0 : ℂ) r ⊆ range (p n)) :
    ∃! Ψ : DirectLimit X f → ℂ,
      Continuous Ψ ∧
      (∀ n (x : X n), Ψ ⟦⟨n, x⟩⟧ = (μ ^ n)⁻¹ * p n x) ∧
      Function.Surjective Ψ ∧
      (∀ (d : ∀ n, X (n + 1) → X n)
        (σ : DirectLimit X f → DirectLimit X f),
        (∀ n x, p n (d n x) = p (n + 1) x) →
        (∀ n (x : X (n + 1)), σ ⟦⟨n + 1, x⟩⟧ = ⟦⟨n, d n x⟩⟧) →
        ∀ x, Ψ (σ x) = μ * Ψ x) := by
  let u : ∀ n, X n → ℂ := fun n x => (μ ^ n)⁻¹ * p n x
  have huc (n : ℕ) : Continuous (u n) := continuous_const.mul (hp n)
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
  let Ψ := DirectLimit.lift f u hcompat
  have hΨc : Continuous Ψ := continuous_coinduced_dom.mpr
    (continuous_sigma_iff.mpr huc)
  have hΨ : ∀ n (x : X n), Ψ ⟦⟨n, x⟩⟧ = (μ ^ n)⁻¹ * p n x :=
    fun _ _ => rfl
  refine ⟨Ψ, ⟨hΨc, hΨ, ?_, ?_⟩, ?_⟩
  · intro z
    have ht : Tendsto (fun n : ℕ => μ ^ n * z) atTop (𝓝 (0 : ℂ)) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hμlt).mul_const z
    obtain ⟨n, hn⟩ := (ht.eventually (ball_mem_nhds (0 : ℂ) hr)).exists
    obtain ⟨x, hx⟩ := hcover n hn
    refine ⟨⟦⟨n, x⟩⟧, ?_⟩
    rw [hΨ, hx, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hμ), one_mul]
  · intro d σ hd hσ x
    obtain ⟨n, a, rfl⟩ := DirectLimit.exists_eq_mk f x
    rw [← DirectLimit.mk_apply n (n + 1) a (Nat.le_succ n)]
    rw [hσ, hΨ, hΨ, hd, pow_succ]
    field_simp
  · intro Φ hΦ
    funext x
    obtain ⟨n, a, rfl⟩ := DirectLimit.exists_eq_mk f x
    exact hΦ.2.1 n a

