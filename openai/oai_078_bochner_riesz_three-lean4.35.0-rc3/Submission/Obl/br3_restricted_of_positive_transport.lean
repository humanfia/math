import Mathlib
import ChallengeDeps
import Submission.Obl.br3_restricted_root_packet_bounds
import Submission.Obl.br3_endpoint_packet_moment_of_positive_transport
import Submission.Obl.br3_measurable_endpoint_sampling
import Submission.Obl.br3_restricted_of_positive_transport.Glue
set_option linter.unusedVariables false

/-!
# `Submission.br3_restricted_of_positive_transport`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_restricted_of_positive_transport`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_restricted_of_positive_transport/`
belong to this obligation.
-/

theorem Submission.br3_restricted_of_positive_transport : (∀ γ κ K τ D : ℝ, 0 < γ → γ < 1 → 0 < κ → 0 < τ → τ ≤ K → 1 ≤ D → ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e < min e₀ 1 → ∀ t L : ℝ, τ ≤ t → t ≤ L → L ≤ K → ∀ n m : ℕ, ∀ (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ) (V A : Fin n → ℂ) (b a c : Fin m → ℝ) (r z w : Fin m → ℂ) (h : ℝ), (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 → (∀ i, μ i = ∑ j, p i j) → (∀ j, ν j = ∑ i, p i j) → (∀ i, ‖V i‖ ≤ D ∧ ‖A i‖ ≤ D) → (∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j + t ≤ L ∧ c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) → (∀ j k, c j ≠ c k → e ^ t ≤ |c j - c k|) → (∀ i j, 0 < p i j → |((V i - z j) * r j).re| ≤ e ^ b j ∧ |((V i - z j) * r j).im| ≤ e ^ a j ∧ |((A i + c j • V i - w j) * r j).re| ≤ e ^ (b j + t) ∧ |((A i + c j • V i - w j) * r j).im| ≤ e ^ (a j + t)) → (∀ k : ℕ, ∀ (q : Fin n → Fin k → ℝ) (b a : Fin k → ℝ) (r z w : Fin k → ℂ), (∀ i j, 0 ≤ q i j) → (∀ i, ∑ j, q i j = μ i) → (∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ L ∧ ‖r j‖ = 1) → (∀ i j, 0 < q i j → |((V i - z j) * r j).re| ≤ e ^ b j ∧ |((V i - z j) * r j).im| ≤ e ^ a j ∧ |((A i - w j) * r j).re| ≤ e ^ b j ∧ |((A i - w j) * r j).im| ≤ e ^ a j) → (∑ i, ∑ j, q i j * ((1 + γ) * b j + (1 - γ) * a j - Real.log (q i j / (μ i * ∑ l, q l j)) / Real.log (1 / e))) ≤ h) → (∑ j, ν j * ((1 + γ) * b j + (1 - γ) * a j)) - (∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) + 2 * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i))) / Real.log (1 / e) ≤ h + γ * t + κ) → ∀ (Kv Kx : Set (EuclideanSpace ℝ (Fin 2))), Bornology.IsBounded Kv → Bornology.IsBounded Kx → ∀ (a₀ a₁ A : ℝ), 0 < a₀ → 1 ≤ A → ∀ Mb : ℕ → ℝ, ∀ ν : ℝ, 0 < ν → ∃ C : ℝ, ∀ lam : ℝ, 2 ≤ lam → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ (ζ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (Φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ), Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => Φ q.1 q.2.1 q.2.2) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => ζ q.1 q.2) → (∀ (v p u w : EuclideanSpace ℝ (Fin 2)), inner ℝ (fderiv ℝ (ζ v) p u) w = inner ℝ u (fderiv ℝ (ζ v) p w)) → (∀ (v p u : EuclideanSpace ℝ (Fin 2)), a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ∧ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ≤ a₁ * ‖u‖ ^ 2) → (∀ (j : ℕ) (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)), ‖iteratedFDeriv ℝ j (fun r : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => fderiv ℝ (ζ r.1) r.2) q‖ ≤ A ^ (j + 1) * (Nat.factorial j : ℝ) ^ 3) → (∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ (x v : EuclideanSpace ℝ (Fin 2)), HasGradientAt (Φ c x) (ζ v (x - c • v)) v) → ∀ B : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B → (∀ q : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), B q ≠ 0 → q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.2.1 ∈ Kx ∧ q.2.2 ∈ Kv) → (∀ (k : ℕ) (q : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)), ‖iteratedFDeriv ℝ k B q‖ ≤ Mb k) → ∀ F : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet F → F ⊆ Kv → ∀ f : EuclideanSpace ℝ (Fin 2) → ℂ, MeasureTheory.MemLp f 3 MeasureTheory.volume → (∀ v, ‖f v‖ ≤ F.indicator (fun _ => (1 : ℝ)) v) → MeasureTheory.eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => ∫ v, Complex.exp (Complex.I * ((lam * Φ q.1 q.2 v : ℝ) : ℂ)) * B (q.1, q.2, v) * f v) 3 MeasureTheory.volume ≤ ENNReal.ofReal (C * lam ^ (-1 + ν)) * MeasureTheory.volume F ^ ((1 : ℝ) / 3) := by
  intro htransport Kv Kx hKv hKx a₀ a₁ A ha₀ hA Mb ν hν
  obtain ⟨R, Cs, M, hR, hCs, hKvR, hsampling⟩ :=
    Submission.br3_measurable_endpoint_sampling Kv Kx hKv hKx a₀ a₁ A ha₀ hA Mb
  obtain ⟨Br, hBr, hroot⟩ :=
    Submission.br3_restricted_root_packet_bounds R a₀ a₁ A hR ha₀ hA
  obtain ⟨Cm, hCm, hmoment⟩ :=
    Submission.br3_endpoint_packet_moment_of_positive_transport htransport
      R a₀ a₁ A Br (3 * ν) hR ha₀ hA hBr (by positivity) M
  refine ⟨(Cs * Cm) ^ ((1 : ℝ) / 3), ?_⟩
  intro lam hlam σ hσ ζ Φ hΦ hζ hsym hell hgev hgrad B hB hsupp hMb
    F hF hFKv f hf hbound
  by_cases hnull : MeasureTheory.volume F = 0
  · have hout (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
        (∫ v, Complex.exp (Complex.I * ((lam * Φ q.1 q.2 v : ℝ) : ℂ)) *
          B (q.1, q.2, v) * f v) = 0 :=
      Submission.Obl.br3_restricted_of_positive_transport.integral_eq_zero_of_null_restricted
        hnull hbound _
    have hzfun : (fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
        ∫ v, Complex.exp (Complex.I * ((lam * Φ q.1 q.2 v : ℝ) : ℂ)) *
          B (q.1, q.2, v) * f v) = 0 := funext hout
    have heLp := congrArg
      (fun g : ℝ × EuclideanSpace ℝ (Fin 2) → ℂ =>
        MeasureTheory.eLpNorm g 3 MeasureTheory.volume) hzfun
    rw [MeasureTheory.eLpNorm_zero] at heLp
    exact heLp.le.trans bot_le
  have hFtop : MeasureTheory.volume F ≠ ⊤ := (hKv.subset hFKv).measure_lt_top.ne
  let s : ℝ := (MeasureTheory.volume F).toReal
  have hs : 0 < s := ENNReal.toReal_pos hnull hFtop
  have hfKv : ∀ v, v ∉ Kv → f v = 0 := by
    intro v hv
    have hvF : v ∉ F := fun hvF => hv (hFKv hvF)
    have h := hbound v
    rw [Set.indicator_of_notMem hvF] at h
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  have hfR : ∀ v, v ∉ Metric.closedBall 0 R → f v = 0 :=
    fun v hv => hfKv v (fun hvKv => hv (hKvR hvKv))
  obtain ⟨Ψ, hΨ, hΨgrad, n, c, X, ψ, hsep, hdata, hsample⟩ :=
    hsampling lam hlam σ hσ ζ Φ hΦ hζ hsym hell hgev hgrad
      B hB hsupp hMb f hf hfKv
  obtain ⟨hf2, hnorm, hroots⟩ :=
    hroot lam hlam σ hσ ζ Ψ hΨ hζ hsym hell hgev hΨgrad
      F hF (hFKv.trans hKvR) f hf hbound s rfl
  have hm := hmoment lam hlam σ hσ ζ Ψ hΨ hζ hsym hell hgev hΨgrad
    f hf2 hfR s hs hnorm hroots n c X ψ hsep hdata
  have hcube := hsample.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hm))
  have h := Submission.Obl.br3_restricted_of_positive_transport.cube_bound_to_restricted
    hCs.le hCm.le (by linarith : 0 < lam) hcube
  simpa only [s, ENNReal.ofReal_toReal hFtop] using h
