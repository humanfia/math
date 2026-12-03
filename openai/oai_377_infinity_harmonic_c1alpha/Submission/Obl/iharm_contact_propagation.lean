import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_propagation_envelope_tests
import Submission.Obl.iharm_propagation_step_certificate
import Submission.Obl.iharm_propagation_finite_laws
import Submission.Obl.iharm_propagation_joint_limit
import Submission.Obl.iharm_contact_propagation.Fits

set_option linter.unusedVariables false

open Filter
open scoped Topology

theorem Submission.iharm_contact_propagation : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (C0 : ℝ) (A : (E × ℝ → ℝ) → Prop) (d : ((E × ℝ) →L[ℝ] ℝ) → E × ℝ) (P M C : ℝ → (E × ℝ → ℝ) → E × ℝ → ℝ), (∀ L : (E × ℝ) →L[ℝ] ℝ, d L = ((InnerProductSpace.toDual ℝ E).symm (L.comp (ContinuousLinearMap.inl ℝ E ℝ)), (1 : ℝ))) → (∀ v : E × ℝ → ℝ, A v ↔ Continuous v ∧ (∀ (z : E × ℝ) (φ : E × ℝ → ℝ), ContDiffAt ℝ 2 φ z → φ z = v z → ((∀ᶠ w in nhds z, v w ≤ φ w) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z))) ∧ ((∀ᶠ w in nhds z, φ w ≤ v w) → fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z)) ≤ 0)) ∧ ∀ (x : E) (t r : ℝ), 0 < r → ∃ (p : E) (a : ℝ), (∀ (h : E) (ℓ : ℝ), |ℓ| ≤ r → ‖h - ℓ • p‖ ≤ r → |v (x + h, t + ℓ) - v (x, t) - inner ℝ p h - (a - ‖p‖ ^ 2 / 2) * ℓ| ≤ C0 * r)) → (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), P r f z = sSup (Set.range fun y : E => f (y, z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r))) → (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), M r f z = sInf (Set.range fun y : E => f (y, z.2 - r) + ‖y - z.1‖ ^ 2 / (2 * r))) → (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), C r f z = sSup {s : ℝ | ∃ (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E), (∀ i, 0 < θ i) ∧ Finset.univ.sum θ = 1 ∧ Finset.univ.sum (fun i => θ i • y i) = z.1 ∧ s = Finset.univ.sum (fun i => θ i * f (y i, z.2)) - Finset.univ.sum (fun i => θ i * ‖y i - z.1‖ ^ 2) / (2 * r)}) → (∃ G : ℝ, 0 < G ∧ ∀ v : E × ℝ → ℝ, A v → (v (0, 1) = 0 ∧ ∀ (h : E) (ℓ : ℝ), |ℓ| ≤ 1 → ‖h‖ ≤ 1 → |v (h, 1 + ℓ)| ≤ C0) → ∀ K : ℝ, 2 ≤ K → ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K → |v (x, t)| ≤ G * K * (1 + Real.log K) ^ 2) → ∀ (κ : ℝ) (v W : E × ℝ → ℝ), (0 < κ ∧ A v ∧ (v (0, 1) = 0 ∧ ∀ (h : E) (ℓ : ℝ), |ℓ| ≤ 1 → ‖h‖ ≤ 1 → |v (h, 1 + ℓ)| ≤ C0) ∧ (∀ z : E × ℝ, 0 < z.2 → W z = C z.2 v z - κ ^ 2 * z.2 / 2) ∧ ContinuousOn W {z : E × ℝ | 0 < z.2} ∧ (∀ z : E × ℝ, 0 < z.2 → v z - κ ^ 2 * z.2 / 2 ≤ W z ∧ W z ≤ v z) ∧ (∀ z : E × ℝ, 0 < z.2 → ∀ φ : E × ℝ → ℝ, ContDiffAt ℝ 2 φ z → φ z = W z → (∀ᶠ w in nhds z, W w ≤ φ w) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z))) ∧ W (0, 1) = v (0, 1) ∧ ∃ H : ℝ, Filter.Tendsto (fun r : ℝ => (P r v (0, 1) - v (0, 1)) / r) (nhdsWithin 0 (Set.Ioi 0)) (nhds H) ∧ Filter.Tendsto (fun r : ℝ => (v (0, 1) - M r v (0, 1)) / r) (nhdsWithin 0 (Set.Ioi 0)) (nhds H) ∧ Filter.Tendsto (fun r : ℝ => (P r W (0, 1) - W (0, 1)) / r) (nhdsWithin 0 (Set.Ioi 0)) (nhds H)) → (∃ (b : E) (K : ℝ) (r : ℕ → ℝ) (x p : ℕ → E) (a : ℕ → ℝ), 0 ≤ K ∧ (∀ n, 0 < r n) ∧ Filter.Tendsto r Filter.atTop (nhds 0) ∧ (∃ H : ℝ, Filter.Tendsto (fun ℓ : ℝ => (P ℓ v (b, 0) - v (b, 0)) / ℓ) (nhdsWithin 0 (Set.Ioi 0)) (nhds H) ∧ Filter.Tendsto (fun ℓ : ℝ => (v (b, 0) - M ℓ v (b, 0)) / ℓ) (nhdsWithin 0 (Set.Ioi 0)) (nhds H)) ∧ ∀ n, (∀ (h : E) (ℓ : ℝ), |ℓ| ≤ (r n) → ‖h - ℓ • (p n)‖ ≤ (r n) → |v ((x n) + h, (r n) + ℓ) - v ((x n), (r n)) - inner ℝ (p n) h - ((a n) - ‖(p n)‖ ^ 2 / 2) * ℓ| ≤ C0 * (r n)) ∧ C (r n) v (x n, r n) - v (x n, r n) = κ ^ 2 * r n / 2 ∧ ‖b - x n + r n • p n‖ ≤ K * r n) := by
  classical
  intro E _ _ _ C0 A d P M C hd hA hP hM hC hg κ v W h
  rcases h with ⟨hκ, hv, hcenter, hWeq, hWcont, hsand, hWsub, hcontact, H,
    hPv, hMv, hPW⟩
  obtain ⟨hvcont, hvsol, hvfits⟩ := (hA v).mp hv
  have hfits : ∀ (z : E × ℝ) (r : ℝ), 0 < r →
      ∃ (p : E) (a : ℝ),
        Submission.Obl.iharm_contact_propagation.IsFit v C0 z r p a := by
    intro z r hr
    exact hvfits z.1 z.2 r hr
  have hvgrowth : ∃ G : ℝ, 0 < G ∧ ∀ K : ℝ, 2 ≤ K →
      ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K →
        |v (x, t)| ≤ G * K * (1 + Real.log K) ^ 2 := by
    obtain ⟨G, hG, hbound⟩ := hg
    exact ⟨G, hG, hbound v hv hcenter⟩
  let J : ℝ → E × ℝ → ℝ := fun ε z => (P ε W z - M ε v z) / (2 * ε)
  let Φ : ℝ → E × ℝ → ℝ := fun ℓ z => (P ℓ v z - M ℓ v z) / (2 * ℓ)
  obtain ⟨CU, hfitbound, hstart, hJupper, hgap, hJphi, hphic, hphim, hphiu,
      hfinite⟩ :=
    Submission.iharm_propagation_envelope_tests E C0 κ H d P M v W J Φ hd hP hM
      hvcont hvsol hfits hcenter hvgrowth hWcont hsand hcontact ⟨hPv, hMv, hPW⟩
      (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨c, Cq, Qp, Qm, Q0, hc, hdrift, hqframe, hsmall⟩ :=
    Submission.iharm_propagation_step_certificate E C0 κ A d P M C v W J hd hA hP
      hM hC hg hv hcenter hWeq hWcont hsand hWsub (fun _ _ => rfl)
  have hcenterfit : Submission.Obl.iharm_contact_propagation.IsFit
      v C0 (0, 1) 1 0 0 := by
    intro h ℓ hℓ hh
    simpa [hcenter.1] using hcenter.2 h ℓ hℓ (by simpa using hh)
  let r : ℕ → ℝ := fun j => (1 / 2 : ℝ) ^ (j + 1)
  have hr : ∀ j, 0 < r j := by
    intro j
    dsimp [r]
    positivity
  have hrlim : Tendsto r atTop (𝓝 0) := by
    simpa only [r, pow_succ, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const
        (1 / 2 : ℝ)
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  obtain ⟨B, K, ε, S, μ, e, η, z, p, a, hB, hK, hε, hεlim, hS,
      he, hη, hz, hp, ha, hebox, hzbox, hmeanE, hmeanZ⟩ :=
    Submission.iharm_propagation_finite_laws E C0 c H Cq CU v J Qp Qm Q0 r hvcont
      hfits hfitbound hcenterfit hc hdrift hstart hJupper hqframe hsmall
      (fun _ => rfl)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨ω, hηω, htend, hterminal, hmarks, hlocalized⟩ :=
    Submission.iharm_propagation_joint_limit E S B K (H - 1) CU v W J Φ r ε μ e η z p
      hB hK hvcont hWcont (fun z ht => (hsand z ht).2) hr hrlim hε hεlim he hη hz hp
      hebox (fun j ω => ⟨(hzbox j ω).1, (hzbox j ω).2.1, (hzbox j ω).2.2.1⟩)
      hgap hJphi hphic hphim hphiu hmeanE hmeanZ
  have heω : e ω = ((e ω).1, 0) := by
    exact Prod.ext rfl htend
  have hterminal' : ∃ L : ℝ, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 →
      L ≤ Φ ℓ ((e ω).1, 0) := by
    rw [← heω]
    exact hterminal
  have hslope := hfinite (e ω).1 hterminal'
  have hzω : ∀ j, z j ω = ((z j ω).1, r j) := by
    intro j
    exact Prod.ext rfl (hmarks j).1
  have hmarkedfit : ∀ j, Submission.Obl.iharm_contact_propagation.IsFit
      v C0 ((z j ω).1, r j) (r j) (p j ω) (a j ω) := by
    intro j
    have hf : Submission.Obl.iharm_contact_propagation.IsFit
        v C0 (z j ω) (r j) (p j ω) (a j ω) := (hzbox j ω).2.2.2
    rw [hzω j] at hf
    exact hf
  have hmarkedcontact : ∀ j,
      C (r j) v ((z j ω).1, r j) - v ((z j ω).1, r j) = κ ^ 2 * r j / 2 := by
    intro j
    have hWj := hWeq (z j ω) (by rw [hzω j]; exact hr j)
    rw [hzω j] at hWj
    have hcj := (hmarks j).2
    rw [hzω j] at hcj
    linarith
  obtain ⟨r', x', p', a', hr', hr'lim, hall⟩ :=
    Submission.Obl.iharm_contact_propagation.select_localized_marks
      hr hrlim hmarkedfit hmarkedcontact hlocalized
  exact ⟨(e ω).1, K, r', x', p', a', hK, hr', hr'lim, hslope, hall⟩
