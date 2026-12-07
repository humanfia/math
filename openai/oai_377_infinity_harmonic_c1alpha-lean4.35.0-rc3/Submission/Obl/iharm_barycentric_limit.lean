import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_barycentric_regular
import Submission.Obl.iharm_barycentric_limit.Algebra
import Submission.Obl.iharm_barycentric_limit.Majorant
set_option linter.unusedVariables false

/-!
# `Submission.iharm_barycentric_limit`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.iharm_barycentric_limit`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/iharm_barycentric_limit/`
belong to this obligation.
-/

theorem Submission.iharm_barycentric_limit : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (C : ℝ → (E × ℝ → ℝ) → E × ℝ → ℝ), (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), C r f z = sSup {s : ℝ | ∃ (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E), (∀ i, 0 < θ i) ∧ Finset.univ.sum θ = 1 ∧ Finset.univ.sum (fun i => θ i • y i) = z.1 ∧ s = Finset.univ.sum (fun i => θ i * f (y i, z.2)) - Finset.univ.sum (fun i => θ i * ‖y i - z.1‖ ^ 2) / (2 * r)}) → ∀ (u : ℕ → E × ℝ → ℝ) (v : E × ℝ → ℝ) (G : ℝ), 0 < G → (∀ n, Continuous (u n)) → Continuous v → (∀ (n : ℕ) (K : ℝ), 2 ≤ K → ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K → |u n (x, t)| ≤ G * K * (1 + Real.log K) ^ 2) → TendstoLocallyUniformly u v Filter.atTop → ∀ (r : ℝ) (z : E × ℝ), 0 < r → Filter.Tendsto (fun n => C r (u n) z) Filter.atTop (nhds (C r v z)) := by
  classical
  intro E _ _ _ C hC u v G hG hu hv hgrowth hlim r z hr
  have hpt (w : E × ℝ) : Filter.Tendsto (fun n => u n w) Filter.atTop (nhds (v w)) :=
    (hlim.tendstoLocallyUniformlyOn (s := Set.univ)).tendsto_at (Set.mem_univ w)
  have hvgrowth : ∀ K : ℝ, 2 ≤ K → ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K →
      |v (x, t)| ≤ G * K * (1 + Real.log K) ^ 2 := by
    intro K hK x t hx ht
    exact le_of_tendsto (hpt (x, t)).abs
      (Filter.Eventually.of_forall (fun n => hgrowth n K hK x t hx ht))
  obtain ⟨m, θ, y, p, hpos, hsum, hmean, hvalue, hsupport⟩ :=
    (Submission.iharm_barycentric_regular E C hC v hv ⟨G, hG, hvgrowth⟩).2 r z hr
  have hregular (n : ℕ) :=
    (Submission.iharm_barycentric_regular E C hC (u n) (hu n)
      ⟨G, hG, hgrowth n⟩).2 r z hr
  have hlower (n : ℕ) :
      (∑ i, θ i * u n (y i, z.2)) -
        (∑ i, θ i * ‖y i - z.1‖ ^ 2) / (2 * r) ≤ C r (u n) z := by
    obtain ⟨k, σ, w, q, hσpos, hσsum, hw, hatt, hsup⟩ := hregular n
    have h := Submission.Obl.iharm_barycentric_limit.configuration_le_of_majorant
      θ y z.1 q r (C r (u n) z - ‖z.1‖ ^ 2 / (2 * r))
      (fun w => u n (w, z.2)) (fun i => (hpos i).le) hsum hmean hsup
    linarith
  have hconfig : Filter.Tendsto
      (fun n => (∑ i, θ i * u n (y i, z.2)) -
        (∑ i, θ i * ‖y i - z.1‖ ^ 2) / (2 * r)) Filter.atTop (nhds (C r v z)) := by
    rw [hvalue]
    exact (tendsto_finsetSum Finset.univ
      (fun i _ => tendsto_const_nhds.mul (hpt (y i, z.2)))).sub_const _
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [(tendsto_order.1 hconfig).1 a ha] with n hn
    exact hn.trans_le (hlower n)
  · intro a ha
    let ε := (a - C r v z) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hevent := Submission.Obl.iharm_barycentric_limit.eventually_quadratic_majorant
      u v G r z p (C r v z - ‖z.1‖ ^ 2 / (2 * r)) hr hgrowth hlim hsupport ε hε
    filter_upwards [hevent] with n hn
    obtain ⟨k, σ, w, q, hσpos, hσsum, hw, hatt, hsup⟩ := hregular n
    have h := Submission.Obl.iharm_barycentric_limit.configuration_le_of_majorant
      σ w z.1 p r (C r v z - ‖z.1‖ ^ 2 / (2 * r) + ε)
      (fun w => u n (w, z.2)) (fun i => (hσpos i).le) hσsum hw hn
    rw [← hatt] at h
    dsimp [ε] at h
    linarith
