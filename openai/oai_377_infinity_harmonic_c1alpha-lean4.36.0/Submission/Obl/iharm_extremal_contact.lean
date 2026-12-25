import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_extremal_contact.Barycentric
import Submission.Obl.iharm_barycentric_regular
import Submission.Obl.iharm_barycentric_limit
import Submission.Obl.iharm_jensen_extremizing_sequence
import Submission.Obl.iharm_barycentric_subsolution
import Submission.Obl.iharm_contact_initial_slopes
set_option linter.unusedVariables false

/-!
# `Submission.iharm_extremal_contact`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.iharm_extremal_contact`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/iharm_extremal_contact/`
belong to this obligation.
-/

namespace Submission.Obl.iharm_extremal_contact

/-- A finite Jensen inequality is closed under pointwise convergence. -/
lemma jensenBound_of_pointwise {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {κ : ℝ} {u : ℕ → E → ℝ} {v : E → ℝ}
    (hu : ∀ k, JensenBound κ (u k))
    (hlim : ∀ x, Filter.Tendsto (fun k => u k x) Filter.atTop (nhds (v x))) :
    JensenBound κ v := by
  intro n θ y hpos hsum
  have hs : Filter.Tendsto (fun k => ∑ i, θ i * u k (y i)) Filter.atTop
      (nhds (∑ i, θ i * v (y i))) :=
    tendsto_finsetSum Finset.univ (fun i _ => tendsto_const_nhds.mul (hlim (y i)))
  exact le_of_tendsto' (hs.sub (hlim (∑ i, θ i • y i)))
    (fun k => hu k n θ y hpos hsum)

end Submission.Obl.iharm_extremal_contact

open Submission.Obl.iharm_extremal_contact

theorem Submission.iharm_extremal_contact : (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (N : ℕ) (U : Fin N → Set V) (g : Fin N → V → ℝ) (ξ : Fin N → (V →L[ℝ] ℝ) → V) (Ψ : (Fin N → V) → ℝ) (zh : Fin N → V) (c : Fin N → ℝ), (∀ j, IsOpen (U j)) → (∀ j, ContinuousOn (g j) (U j)) → (∀ j, Continuous (ξ j)) → (∀ j, ∀ z ∈ U j, ∀ φ : V → ℝ, ContDiffAt ℝ 2 φ z → φ z = g j z → (∀ᶠ y in nhds z, g j y ≤ φ y) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (ξ j (fderiv ℝ φ z)) (ξ j (fderiv ℝ φ z))) → (∀ j, zh j ∈ U j) → ContDiffAt ℝ 2 Ψ zh → (∀ᶠ z in nhds zh, Finset.univ.sum (fun j => g j (z j)) - Ψ z ≤ Finset.univ.sum (fun j => g j (zh j)) - Ψ zh) → 0 ≤ fderiv ℝ (fderiv ℝ Ψ) zh (fun j => c j • ξ j (fderiv ℝ (fun y => Ψ (Function.update zh j y)) (zh j))) (fun j => c j • ξ j (fderiv ℝ (fun y => Ψ (Function.update zh j y)) (zh j)))) → ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (C0 : ℝ) (A : (E × ℝ → ℝ) → Prop) (d : ((E × ℝ) →L[ℝ] ℝ) → E × ℝ) (P M C : ℝ → (E × ℝ → ℝ) → E × ℝ → ℝ), (∀ L : (E × ℝ) →L[ℝ] ℝ, d L = ((InnerProductSpace.toDual ℝ E).symm (L.comp (ContinuousLinearMap.inl ℝ E ℝ)), (1 : ℝ))) → (∀ v : E × ℝ → ℝ, A v ↔ Continuous v ∧ (∀ (z : E × ℝ) (φ : E × ℝ → ℝ), ContDiffAt ℝ 2 φ z → φ z = v z → ((∀ᶠ w in nhds z, v w ≤ φ w) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z))) ∧ ((∀ᶠ w in nhds z, φ w ≤ v w) → fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z)) ≤ 0)) ∧ ∀ (x : E) (t r : ℝ), 0 < r → ∃ (p : E) (a : ℝ), (∀ (h : E) (ℓ : ℝ), |ℓ| ≤ r → ‖h - ℓ • p‖ ≤ r → |v (x + h, t + ℓ) - v (x, t) - inner ℝ p h - (a - ‖p‖ ^ 2 / 2) * ℓ| ≤ C0 * r)) → (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), P r f z = sSup (Set.range fun y : E => f (y, z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r))) → (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), M r f z = sInf (Set.range fun y : E => f (y, z.2 - r) + ‖y - z.1‖ ^ 2 / (2 * r))) → (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), C r f z = sSup {s : ℝ | ∃ (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E), (∀ i, 0 < θ i) ∧ Finset.univ.sum θ = 1 ∧ Finset.univ.sum (fun i => θ i • y i) = z.1 ∧ s = Finset.univ.sum (fun i => θ i * f (y i, z.2)) - Finset.univ.sum (fun i => θ i * ‖y i - z.1‖ ^ 2) / (2 * r)}) → (∃ G : ℝ, 0 < G ∧ ∀ v : E × ℝ → ℝ, A v → (v (0, 1) = 0 ∧ ∀ (h : E) (ℓ : ℝ), |ℓ| ≤ 1 → ‖h‖ ≤ 1 → |v (h, 1 + ℓ)| ≤ C0) → ∀ K : ℝ, 2 ≤ K → ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K → |v (x, t)| ≤ G * K * (1 + Real.log K) ^ 2) → (∀ v : ℕ → E × ℝ → ℝ, (∀ n, A (v n) ∧ ((v n) (0, 1) = 0 ∧ ∀ (h : E) (ℓ : ℝ), |ℓ| ≤ 1 → ‖h‖ ≤ 1 → |(v n) (h, 1 + ℓ)| ≤ C0)) → ∃ f : E × ℝ → ℝ, A f ∧ (f (0, 1) = 0 ∧ ∀ (h : E) (ℓ : ℝ), |ℓ| ≤ 1 → ‖h‖ ≤ 1 → |f (h, 1 + ℓ)| ≤ C0) ∧ ∃ s : ℕ → ℕ, StrictMono s ∧ TendstoLocallyUniformly (fun n => v (s n)) f Filter.atTop) → (∃ v : E × ℝ → ℝ, A v ∧ ¬ (∃ (p : E) (q c : ℝ), ∀ (x : E) (t : ℝ), v (x, t) = inner ℝ p x + q * t + c)) → ∃ (κ : ℝ) (v W : E × ℝ → ℝ), (0 < κ ∧ A v ∧ (v (0, 1) = 0 ∧ ∀ (h : E) (ℓ : ℝ), |ℓ| ≤ 1 → ‖h‖ ≤ 1 → |v (h, 1 + ℓ)| ≤ C0) ∧ (∀ z : E × ℝ, 0 < z.2 → W z = C z.2 v z - κ ^ 2 * z.2 / 2) ∧ ContinuousOn W {z : E × ℝ | 0 < z.2} ∧ (∀ z : E × ℝ, 0 < z.2 → v z - κ ^ 2 * z.2 / 2 ≤ W z ∧ W z ≤ v z) ∧ (∀ z : E × ℝ, 0 < z.2 → ∀ φ : E × ℝ → ℝ, ContDiffAt ℝ 2 φ z → φ z = W z → (∀ᶠ w in nhds z, W w ≤ φ w) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z))) ∧ W (0, 1) = v (0, 1) ∧ ∃ H : ℝ, Filter.Tendsto (fun r : ℝ => (P r v (0, 1) - v (0, 1)) / r) (nhdsWithin 0 (Set.Ioi 0)) (nhds H) ∧ Filter.Tendsto (fun r : ℝ => (v (0, 1) - M r v (0, 1)) / r) (nhdsWithin 0 (Set.Ioi 0)) (nhds H) ∧ Filter.Tendsto (fun r : ℝ => (P r W (0, 1) - W (0, 1)) / r) (nhdsWithin 0 (Set.Ioi 0)) (nhds H)) := by
  intro SR E _ _ _ C0 A d P M C hd hA hP hM hC hGrowth hCompact hNonaffine
  classical
  obtain ⟨κ, u, hκ, hu, hgap⟩ :=
    Submission.iharm_jensen_extremizing_sequence E C0 A d C hd hA hC hGrowth hNonaffine
  obtain ⟨v, hv, hvcenter, s, hs, hlim⟩ :=
    hCompact u (fun n => ⟨(hu n).1, (hu n).2.1⟩)
  obtain ⟨G, hG, hGrowth⟩ := hGrowth
  have hvcont := ((hA v).mp hv).1
  have hvgrowth := hGrowth v hv hvcenter
  have hpoint (z : E × ℝ) :
      Filter.Tendsto (fun k => u (s k) z) Filter.atTop (nhds (v z)) :=
    hlim.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ z)
  have hJ (t : ℝ) : JensenBound κ (fun y => v (y, t)) := by
    apply jensenBound_of_pointwise
      (u := fun k y => u (s k) (y, t))
    · intro k
      exact (hu (s k)).2.2 t
    · intro y
      exact hpoint (y, t)
  have hCgap : C 1 v (0, 1) - v (0, 1) = κ ^ 2 / 2 := by
    have hClim := Submission.iharm_barycentric_limit E C hC
      (fun k => u (s k)) v G hG
      (fun k => ((hA (u (s k))).mp (hu (s k)).1).1) hvcont
      (fun k => hGrowth (u (s k)) (hu (s k)).1 (hu (s k)).2.1)
      hlim 1 (0, 1) zero_lt_one
    exact tendsto_nhds_unique (hClim.sub (hpoint (0, 1)))
      (hgap.comp hs.tendsto_atTop)
  let W : E × ℝ → ℝ := fun z => C z.2 v z - κ ^ 2 * z.2 / 2
  have hWformula (z : E × ℝ) (_ : 0 < z.2) :
      W z = C z.2 v z - κ ^ 2 * z.2 / 2 := rfl
  have hCcont := (Submission.iharm_barycentric_regular E C hC v hvcont
    ⟨G, hG, hvgrowth⟩).1
  have hWcont : ContinuousOn W {z : E × ℝ | 0 < z.2} := by
    exact hCcont.sub (continuous_const.mul continuous_snd |>.div_const 2).continuousOn
  have hWsandwich (z : E × ℝ) (hz : 0 < z.2) :
      v z - κ ^ 2 * z.2 / 2 ≤ W z ∧ W z ≤ v z := by
    have hb := barycentricEnvelope_sandwich hz (hJ z.2) z.1
    have heq : C z.2 v z = barycentricEnvelope z.2 (fun y => v (y, z.2)) z.1 := by
      rw [hC]
      rfl
    rw [← heq] at hb
    dsimp [W]
    constructor <;> linarith [hb.1, hb.2]
  have hWsub : ∀ z : E × ℝ, 0 < z.2 → ∀ φ : E × ℝ → ℝ,
      ContDiffAt ℝ 2 φ z → φ z = W z → (∀ᶠ w in nhds z, W w ≤ φ w) →
        0 ≤ fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z)) := by
    have hsub := Submission.iharm_barycentric_subsolution SR E d C hd hC v hvcont
      (fun z φ hφ heq htouch => (((hA v).mp hv).2.1 z φ hφ heq).1 htouch)
      ⟨G, hG, hvgrowth⟩ (κ ^ 2 / 2)
    simpa only [W, div_mul_eq_mul_div] using hsub
  have hWcontact : W (0, 1) = v (0, 1) := by
    dsimp [W]
    linarith
  have hslopes := Submission.iharm_contact_initial_slopes E d P M C hd hP hM hC
    κ v W hκ hvcont ((hA v).mp hv).2.1 ⟨G, hG, hvgrowth⟩
    hJ hCgap hWcont hWformula hWsub
  exact ⟨κ, v, W, hκ, hv, hvcenter, hWformula, hWcont, hWsandwich,
    hWsub, hWcontact, hslopes⟩
