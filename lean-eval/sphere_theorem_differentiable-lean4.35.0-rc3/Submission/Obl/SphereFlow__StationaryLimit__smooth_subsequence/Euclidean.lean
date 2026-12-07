import Submission.Obl.SphereFlow__StationaryLimit__smooth_subsequence.Compactness
import Submission.Obl.SphereFlow__StationaryLimit__smooth_subsequence.JetLimits

open Set Filter Topology Metric
open scoped ContDiff BoundedContinuousFunction

namespace Submission.Obl.SphereFlow__StationaryLimit__smooth_subsequence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local instance finiteDimensional_jets (m : ℕ) : FiniteDimensional ℝ (E [×m]→L[ℝ] ℝ) := by
  induction m with
  | zero => exact (continuousMultilinearCurryFin0 ℝ E ℝ).symm.toLinearEquiv.finiteDimensional
  | succ m ih =>
    let := ih
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => E) ℝ).symm.toLinearEquiv.finiteDimensional

/-- Simultaneous smooth compactness on a countable family of closed coordinate balls. -/
lemma euclidean_subsequence {A : Type*} [Countable A]
    (f : A → ℕ → E → ℝ) (c : A → E) (r : A → ℝ)
    (hf : ∀ a j x, x ∈ closedBall (c a) (r a) → ContDiffAt ℝ ∞ (f a j) x)
    (hb : ∀ a m, ∃ B : ℝ, ∀ j x, x ∈ closedBall (c a) (r a) →
      ‖iteratedFDeriv ℝ m (f a j) x‖ ≤ B) :
    ∃ (σ : ℕ → ℕ) (u : A → E → ℝ), StrictMono σ ∧ ∀ a,
      ContDiffOn ℝ ∞ (u a) (ball (c a) (r a)) ∧
      ∀ m, TendstoUniformlyOn (fun j => iteratedFDeriv ℝ m (f a (σ j)))
        (iteratedFDeriv ℝ m (u a)) atTop (ball (c a) (r a)) := by
  classical
  let (a : A) : CompactSpace (closedBall (c a) (r a)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (c a) (r a))
  let b : ℕ → (a : A × ℕ) →
      (closedBall (c a.1) (r a.1)) →ᵇ (E [×a.2]→L[ℝ] ℝ) :=
    fun j a => BoundedContinuousFunction.mkOfCompact
      ⟨fun x => iteratedFDeriv ℝ a.2 (f a.1 j) x,
        continuous_iff_continuousAt.mpr fun x =>
          ((hf a.1 j x x.property).differentiableAt_iteratedFDeriv
            (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top a.2))).continuousAt.comp
              continuous_subtype_val.continuousAt⟩
  have hcompact : ∀ a : A × ℕ, IsCompact (closure (range (fun j => b j a))) := by
    intro a
    obtain ⟨B, hB⟩ := hb a.1 a.2
    obtain ⟨L, hL⟩ := hb a.1 (a.2+1)
    apply compact_closure_of_lipschitz (fun j => b j a) L.toNNReal B
    · intro j
      apply lipschitzOnWith_iff_restrict.mp
      apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
        (f := iteratedFDeriv ℝ a.2 (f a.1 j))
      · intro x hx
        exact (hf a.1 j x hx).differentiableAt_iteratedFDeriv
          (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top a.2))
      · intro x hx
        apply NNReal.coe_le_coe.mp
        simpa only [coe_nnnorm, norm_fderiv_iteratedFDeriv] using
          (hL j x hx).trans (Real.le_coe_toNNReal L)
      · exact convex_closedBall (c a.1) (r a.1)
    · intro j x
      exact hB j x x.property
  obtain ⟨σ, g, hσ, hg⟩ := countable_subsequence b
    (fun a => closure (range (fun j => b j a))) hcompact
    (fun j a => subset_closure (mem_range_self j))
  let p : A → E → FormalMultilinearSeries ℝ E ℝ := fun a x m =>
    if hx : x ∈ closedBall (c a) (r a) then g (a,m) ⟨x,hx⟩ else 0
  have hp : ∀ a m, TendstoUniformlyOn (fun j => iteratedFDeriv ℝ m (f a (σ j)))
      (fun x => p a x m) atTop (closedBall (c a) (r a)) := by
    intro a m
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    have ht := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (hg (a,m))
    change TendstoUniformly (fun j (x : closedBall (c a) (r a)) =>
      iteratedFDeriv ℝ m (f a (σ j)) x) (fun x => g (a,m) x) atTop at ht
    simpa only [p, dite_eq_left, Subtype.coe_prop, Function.comp_def] using ht

  refine ⟨σ, fun a x => (p a x 0).curry0, hσ, fun a => ?_⟩
  exact smooth_of_uniform_jet_limits isOpen_ball (fun j => f a (σ j))
    (fun j x hx => hf a (σ j) x (ball_subset_closedBall hx)) (p a)
    (fun m => (hp a m).mono ball_subset_closedBall)

end Submission.Obl.SphereFlow__StationaryLimit__smooth_subsequence
