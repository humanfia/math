import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_barycentric_regular
import Submission.Obl.iharm_contact_initial_slopes.Contact

/-!
# Assembly of o019 from the slope API

`main_of_api` proves the frozen statement of o019 for a fixed space `E` from the three envelope
slope facts `ForwardSlopeMono`, `BackwardLowerForwardLower` and `CommonLimitsOfForwardBddBelow`
(Lemmas 4.3-4.4), the stub of o015 and the contact analysis of `Contact.lean`.
-/

open Filter Set
open scoped Topology

namespace Submission.Obl.iharm_contact_initial_slopes

open Submission.Seed.IHarm

theorem main_of_api (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hA1 : ForwardSlopeMono E) (hA2 : BackwardLowerForwardLower E)
    (hA3 : CommonLimitsOfForwardBddBelow E) :
    ∀ (d : ((E × ℝ) →L[ℝ] ℝ) → E × ℝ) (P M C : ℝ → (E × ℝ → ℝ) → E × ℝ → ℝ), (∀ L : (E × ℝ) →L[ℝ] ℝ, d L = ((InnerProductSpace.toDual ℝ E).symm (L.comp (ContinuousLinearMap.inl ℝ E ℝ)), (1 : ℝ))) → (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), P r f z = sSup (Set.range fun y : E => f (y, z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r))) → (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), M r f z = sInf (Set.range fun y : E => f (y, z.2 - r) + ‖y - z.1‖ ^ 2 / (2 * r))) → (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), C r f z = sSup {s : ℝ | ∃ (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E), (∀ i, 0 < θ i) ∧ Finset.univ.sum θ = 1 ∧ Finset.univ.sum (fun i => θ i • y i) = z.1 ∧ s = Finset.univ.sum (fun i => θ i * f (y i, z.2)) - Finset.univ.sum (fun i => θ i * ‖y i - z.1‖ ^ 2) / (2 * r)}) → ∀ (κ : ℝ) (v W : E × ℝ → ℝ), 0 < κ → Continuous v → (∀ (z : E × ℝ) (φ : E × ℝ → ℝ), ContDiffAt ℝ 2 φ z → φ z = v z → ((∀ᶠ w in nhds z, v w ≤ φ w) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z))) ∧ ((∀ᶠ w in nhds z, φ w ≤ v w) → fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z)) ≤ 0)) → (∃ G : ℝ, 0 < G ∧ ∀ K : ℝ, 2 ≤ K → ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K → |v (x, t)| ≤ G * K * (1 + Real.log K) ^ 2) → (∀ (t : ℝ) (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E), (∀ i, 0 < θ i) → Finset.univ.sum θ = 1 → Finset.univ.sum (fun i => θ i * v (y i, t)) - v (Finset.univ.sum (fun i => θ i • y i), t) ≤ κ * Real.sqrt (Finset.univ.sum (fun i => θ i * ‖y i - Finset.univ.sum (fun j => θ j • y j)‖ ^ 2))) → C 1 v (0, 1) - v (0, 1) = κ ^ 2 / 2 → ContinuousOn W {z : E × ℝ | 0 < z.2} → (∀ z : E × ℝ, 0 < z.2 → W z = C z.2 v z - κ ^ 2 * z.2 / 2) → (∀ z : E × ℝ, 0 < z.2 → ∀ φ : E × ℝ → ℝ, ContDiffAt ℝ 2 φ z → φ z = W z → (∀ᶠ w in nhds z, W w ≤ φ w) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z))) → ∃ H : ℝ, Filter.Tendsto (fun r : ℝ => (P r v (0, 1) - v (0, 1)) / r) (nhdsWithin 0 (Set.Ioi 0)) (nhds H) ∧ Filter.Tendsto (fun r : ℝ => (v (0, 1) - M r v (0, 1)) / r) (nhdsWithin 0 (Set.Ioi 0)) (nhds H) ∧ Filter.Tendsto (fun r : ℝ => (P r W (0, 1) - W (0, 1)) / r) (nhdsWithin 0 (Set.Ioi 0)) (nhds H) := by
  intro d P M C hd hP hM hC κ v W hκ hv hsol hgrowth hJ hgap hWc hW hWsub
  have hdst : d = stDir := funext fun L => by rw [hd L]; rfl
  have hPe : P = Penv := funext fun r => funext fun f => funext fun z => hP r f z
  have hMe : M = Menv := funext fun r => funext fun f => funext fun z => hM r f z
  have hCe : C = Cenv := funext fun r => funext fun f => funext fun z => hC r f z
  subst hdst hPe hMe hCe
  obtain ⟨G, hG, hb⟩ := hgrowth
  have hvg : SubquadGrowth v Set.univ := subquadGrowth_of_log_bound hG hb
  have hJ' : JensenBound κ v := hJ
  -- the attaining configuration with its supporting paraboloid (o015)
  have hreg := Submission.iharm_barycentric_regular E Cenv (fun r f z => rfl) v hv ⟨G, hG, hb⟩
  obtain ⟨n, θ, y, p, hθ, hθ1, hy, hCeq, hp⟩ := hreg.2 1 ((0 : E), (1 : ℝ)) one_pos
  obtain ⟨hR, hD, hsupp, hatt⟩ := contact_config hJ' hκ hgap hθ hθ1 hy hCeq hp
  -- monotone forward slopes at `(b, 0)` and the endpoint backward bounds
  have hsub_v : IsDirSubsolution stDir {z : E × ℝ | (-1 : ℝ) < z.2} v :=
    fun z _ φ hφ h1 h2 => (hsol z φ hφ h1).1 h2
  have hvc : ContinuousOn v {z : E × ℝ | (-1 : ℝ) < z.2} := hv.continuousOn
  have hvg' : SubquadGrowth v (Set.Ioi (-1)) := hvg.mono (Set.subset_univ _)
  have hmono : ∀ ℓ : ℝ, 0 < ℓ → ℓ < 1 → (Penv (1 - ℓ) v (-p, 0) - v (-p, 0)) / (1 - ℓ) ≤
      (Penv 1 v (-p, 0) - v (-p, 0)) / 1 :=
    fun ℓ h0 h1 => hA1 v (-1) hsub_v hvc hvg' (-p, 0) (by norm_num) (1 - ℓ) 1 (by linarith)
      (by linarith)
  have hend : ∀ i, ∀ ℓ : ℝ, 0 < ℓ → ℓ < 1 → Cenv 1 v (0, 1) - ‖p‖ ^ 2 / 2 - v (-p, 0) ≤
      (v (y i, 1) - Menv ℓ v (y i, 1)) / ℓ :=
    fun i ℓ h0 h1 => endpoint_backward_lower hvg hsupp (hatt i) hmono h0 h1
  have hfwd : ∀ i, ∀ h : ℝ, 0 < h → Cenv 1 v (0, 1) - ‖p‖ ^ 2 / 2 - v (-p, 0) ≤
      (Penv h v (y i, 1) - v (y i, 1)) / h :=
    fun i => hA2 v (-1) hsub_v hvc hvg' (y i, 1) (by norm_num) _ 1 one_pos (hend i)
  -- transfer to the barycenter: the forward slopes of `v` at `z*` are bounded below
  have hlow : ∀ ℓ : ℝ, 0 < ℓ → Cenv 1 v (0, 1) - ‖p‖ ^ 2 / 2 - v (-p, 0) - κ ^ 2 / 2 ≤
      (Penv ℓ v (0, 1) - v (0, 1)) / ℓ := by
    intro ℓ hℓ
    have htr := transfer hJ' hvg hκ.le hθ hθ1 hy hR hD hℓ
    have hsum_lb : ℓ * (Cenv 1 v (0, 1) - ‖p‖ ^ 2 / 2 - v (-p, 0)) ≤
        Finset.univ.sum (fun i => θ i * (Penv ℓ v (y i, 1) - v (y i, 1))) := by
      calc ℓ * (Cenv 1 v (0, 1) - ‖p‖ ^ 2 / 2 - v (-p, 0))
          = Finset.univ.sum (fun i => θ i * (ℓ * (Cenv 1 v (0, 1) - ‖p‖ ^ 2 / 2 - v (-p, 0)))) := by
            rw [← Finset.sum_mul, hθ1, one_mul]
        _ ≤ Finset.univ.sum (fun i => θ i * (Penv ℓ v (y i, 1) - v (y i, 1))) := by
            apply Finset.sum_le_sum
            intro i _
            apply mul_le_mul_of_nonneg_left _ (hθ i).le
            have := hfwd i ℓ hℓ
            rw [le_div_iff₀ hℓ] at this
            linarith
    rw [le_div_iff₀ hℓ]
    linarith
  -- the common real limit of the two slopes of `v` at `z*`
  obtain ⟨H, hHP, hHM, hHle⟩ := hA3 v hsol hv hvg ((0 : E), (1 : ℝ)) _ hlow
  -- the subsolution `W` below `v`, touching at `z*`
  have hWle : ∀ z : E × ℝ, 0 < z.2 → W z ≤ v z := fun z hz => by
    rw [hW z hz]; have := (Cenv_bounds hJ' hz z).2; linarith
  have hWge : ∀ z : E × ℝ, 0 < z.2 → v z + (-(κ ^ 2 / 2)) * z.2 ≤ W z := fun z hz => by
    rw [hW z hz]; have := (Cenv_bounds hJ' hz z).1; linarith
  have hWg : SubquadGrowth W (Set.Ioi 0) :=
    SubquadGrowth.of_le_of_le ((hvg.mono (Set.subset_univ _)).add_time (-(κ ^ 2 / 2)))
      (hvg.mono (Set.subset_univ _)) (fun y t ht => hWge (y, t) ht) (fun y t ht => hWle (y, t) ht)
  have hWz : W (0, 1) = v (0, 1) := by
    have := hW ((0 : E), (1 : ℝ)) one_pos
    simp only at this
    rw [this]
    linarith
  have hWback : ∀ ℓ : ℝ, 0 < ℓ → ℓ < 1 → H ≤ (W (0, 1) - Menv ℓ W (0, 1)) / ℓ := by
    intro ℓ h0 h1
    have hm : Menv ℓ W ((0 : E), (1 : ℝ)) ≤ Menv ℓ v (0, 1) :=
      Menv_mono hWg h0 ((0 : E), (1 : ℝ)) (by show (0 : ℝ) < 1 - ℓ; linarith)
        (fun y => hWle (y, _) (by show (0 : ℝ) < 1 - ℓ; linarith))
    rw [hWz]
    calc H ≤ (v (0, 1) - Menv ℓ v (0, 1)) / ℓ := hHle ℓ h0
      _ ≤ (v (0, 1) - Menv ℓ W (0, 1)) / ℓ := by
        apply div_le_div_of_nonneg_right _ h0.le
        linarith
  have hWfwd := hA2 W 0 hWsub hWc hWg ((0 : E), (1 : ℝ)) one_pos H 1 one_pos hWback
  have hWP : ∀ h : ℝ, 0 < h →
      (Penv h W (0, 1) - W (0, 1)) / h ≤ (Penv h v (0, 1) - v (0, 1)) / h := by
    intro h hh
    have hpm : Penv h W ((0 : E), (1 : ℝ)) ≤ Penv h v (0, 1) :=
      Penv_mono hvg hh ((0 : E), (1 : ℝ)) (Set.mem_univ _)
        (fun y => hWle (y, _) (by show (0 : ℝ) < 1 + h; linarith))
    rw [hWz]
    apply div_le_div_of_nonneg_right _ hh.le
    linarith
  refine ⟨H, hHP, hHM, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hHP
  · exact eventually_nhdsWithin_of_forall fun h hh => hWfwd h hh
  · exact eventually_nhdsWithin_of_forall fun h hh => hWP h hh

end Submission.Obl.iharm_contact_initial_slopes
