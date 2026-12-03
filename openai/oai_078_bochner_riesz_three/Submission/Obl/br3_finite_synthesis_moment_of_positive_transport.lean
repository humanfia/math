import Submission.Obl.br3_intermediate_packet_decomposition
import Submission.Obl.br3_gevrey_unit_population_moment
import Submission.Obl.br3_weighted_coefficients_of_unit_populations
import Submission.Obl.br3_finite_synthesis_moment_of_positive_transport.Interfaces
import Submission.Obl.br3_finite_synthesis_moment_of_positive_transport.Pairing

open MeasureTheory Finset
open scoped BigOperators ContDiff ComplexConjugate
open Submission.Obl.br3_restricted_root_packet_bounds (IsRootWindow rootPacket)
open Submission.Obl.br3_finite_synthesis_moment_of_positive_transport

set_option maxRecDepth 4000
set_option maxHeartbeats 800000

theorem Submission.br3_finite_synthesis_moment_of_positive_transport : (∀ γ κ K τ D : ℝ, 0 < γ → γ < 1 → 0 < κ → 0 < τ → τ ≤ K → 1 ≤ D → ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e < min e₀ 1 → ∀ t L : ℝ, τ ≤ t → t ≤ L → L ≤ K → ∀ n m : ℕ, ∀ (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ) (V A : Fin n → ℂ) (b a c : Fin m → ℝ) (r z w : Fin m → ℂ) (h : ℝ), (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 → (∀ i, μ i = ∑ j, p i j) → (∀ j, ν j = ∑ i, p i j) → (∀ i, ‖V i‖ ≤ D ∧ ‖A i‖ ≤ D) → (∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j + t ≤ L ∧ c j ∈ Set.Icc 0 1 ∧ ‖r j‖ = 1) → (∀ j k, c j ≠ c k → e ^ t ≤ |c j - c k|) → (∀ i j, 0 < p i j → |((V i - z j) * r j).re| ≤ e ^ b j ∧ |((V i - z j) * r j).im| ≤ e ^ a j ∧ |((A i + c j • V i - w j) * r j).re| ≤ e ^ (b j + t) ∧ |((A i + c j • V i - w j) * r j).im| ≤ e ^ (a j + t)) → (∀ k : ℕ, ∀ (q : Fin n → Fin k → ℝ) (b a : Fin k → ℝ) (r z w : Fin k → ℂ), (∀ i j, 0 ≤ q i j) → (∀ i, ∑ j, q i j = μ i) → (∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ L ∧ ‖r j‖ = 1) → (∀ i j, 0 < q i j → |((V i - z j) * r j).re| ≤ e ^ b j ∧ |((V i - z j) * r j).im| ≤ e ^ a j ∧ |((A i - w j) * r j).re| ≤ e ^ b j ∧ |((A i - w j) * r j).im| ≤ e ^ a j) → (∑ i, ∑ j, q i j * ((1 + γ) * b j + (1 - γ) * a j - Real.log (q i j / (μ i * ∑ l, q l j)) / Real.log (1 / e))) ≤ h) → (∑ j, ν j * ((1 + γ) * b j + (1 - γ) * a j)) - (∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) + 2 * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i))) / Real.log (1 / e) ≤ h + γ * t + κ) → ∀ R a₀ a₁ A B δ : ℝ, 1 ≤ R → 0 < a₀ → 1 ≤ A → 1 ≤ B → 0 < δ → ∀ (J : ℕ), 0 < J → ∀ M : ℕ → ℝ, ∃ Cm : ℝ, 0 < Cm ∧ ∀ lam : ℝ, 2 ≤ lam → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ (ζ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (Φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry (fun c => Function.uncurry (Φ c))) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry ζ) → (∀ v p u w, inner ℝ (fderiv ℝ (ζ v) p u) w = inner ℝ u (fderiv ℝ (ζ v) p w)) → (∀ v p u, a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ∧ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ≤ a₁ * ‖u‖ ^ 2) → (∀ (k : ℕ) (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)), ‖iteratedFDeriv ℝ k (Function.uncurry (fun v => fderiv ℝ (ζ v))) q‖ ≤ A ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) → (∀ c ∈ Set.Icc 0 1, ∀ x v, HasGradientAt (Φ c x) (ζ v (x - c • v)) v) → ∀ ρ : ℝ, ρ = lam ^ (-(1 : ℝ) / 2) → ∀ (n : ℕ) (V X : Fin n → EuclideanSpace ℝ (Fin 2)) (η : Fin n → EuclideanSpace ℝ (Fin 2) → ℂ) (co : Fin n → ℂ) (col : Fin n → Fin J) (g : EuclideanSpace ℝ (Fin 2) → ℂ), (∀ i j, i ≠ j → col i = col j → ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖) → (∀ i, ‖V i‖ ≤ R ∧ ‖X i‖ ≤ R ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (η i) ∧ (∀ v, η i v ≠ 0 → ‖v‖ ≤ R) ∧ ∀ k v, ‖iteratedFDeriv ℝ k (η i) v‖ ≤ M k) → (∀ v, g v = ∑ i, co i * ((ρ⁻¹ : ℝ) : ℂ) * η i (ρ⁻¹ • (v - V i)) * Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) (X i) v : ℝ) : ℂ)))) → ∀ s : ℝ, 0 < s → (∑ i, ‖co i‖ ^ 2) ≤ B * s → (∑ i, ‖co i‖ ^ 2) ^ ((3 : ℝ) / 2) ≤ B * s → (∀ (cap : Finset (Fin n)) (b a : ℝ), 0 ≤ b → b ≤ a → a ≤ 1 / 2 → ∀ (U : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)), (∀ i ∈ cap, |(U (V i - z)) 0| ≤ lam ^ (-b) ∧ |(U (V i - z)) 1| ≤ lam ^ (-a)) → (∑ i ∈ cap, ‖co i‖ ^ 2) ≤ B * lam ^ (-(a + b))) → ∀ (m : ℕ) (c : Fin m → ℝ) (Y : Fin m → EuclideanSpace ℝ (Fin 2)) (ψ : Fin m → EuclideanSpace ℝ (Fin 2) → ℂ), (∀ i j, i ≠ j → lam⁻¹ ≤ |c i - c j| ∨ lam⁻¹ ≤ ‖Y i - Y j‖) → (∀ i, c i ∈ Set.Icc 0 1 ∧ ‖Y i‖ ≤ R ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ i) ∧ (∀ v, ψ i v ≠ 0 → ‖v‖ ≤ R) ∧ ∀ k v, ‖iteratedFDeriv ℝ k (ψ i) v‖ ≤ M k) → (∑ i, ‖∫ v, Complex.exp (Complex.I * ((lam * Φ (c i) (Y i) v : ℝ) : ℂ)) * ψ i v * g v‖ ^ 3) ≤ Cm * lam ^ (δ) * s := by

  classical
  intro hPT R a₀ a₁ A B δ hR ha₀ hA hB hδ J hJ M
  obtain ⟨B₁, hB₁, hcert⟩ := finite_synthesis_root_certificates
    R a₀ a₁ A B hR ha₀ hA hB J M
  have hd : Decomposition := Submission.br3_intermediate_packet_decomposition
  dsimp only [Decomposition] at hd
  obtain ⟨D, Cd, Q, Bcut, Jd, Htail, hRD, hD, hCd, hQ, hBcut, hJd, hHtail, hdec⟩ :=
    hd (2 * R) a₀ a₁ A 2 (by linarith) ha₀ hA (by norm_num) M
  obtain ⟨Cu, hCu, hunit⟩ := Submission.br3_gevrey_unit_population_moment
    hPT D a₀ a₁ A (δ / 2) hD ha₀ hA (by positivity) Jd hJd M
  let B₂ : ℝ := max 1 (max (Jd * Cd ^ 2 * B₁) (Cd ^ ((3 : ℝ) / 2) * B₁))
  have hB₂ : 1 ≤ B₂ := le_max_left _ _
  have hBt : Jd * Cd ^ 2 * B₁ ≤ B₂ := (le_max_left _ _).trans (le_max_right _ _)
  have hBn : Cd ^ ((3 : ℝ) / 2) * B₁ ≤ B₂ :=
    (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Cw, hCw, hweighted⟩ := Submission.br3_weighted_coefficients_of_unit_populations
    (max 1 Cd) Q Cu B₂ (δ / 2) (le_max_left _ _) hQ hCu hB₂ (by positivity)
  let Cp : ℝ := 100 * (8 * R + 2) ^ 2
  let Ce : ℝ := Cp * Cd ^ 3 * B₁
  refine ⟨4 * Cw + 4 * Ce, by dsimp [Ce, Cp]; positivity, ?_⟩
  intro lam hlam σ hσ ζ Φ hΦ hζ hsym hell hder hgrad ρ hρ
    n V X η co col g hsep hpack hg s hs htotal hnorm hcap
  have hlam0 : 0 < lam := by linarith
  have hlam1 : 1 ≤ lam := by linarith
  have hρ0 : 0 < ρ := by rw [hρ]; exact Real.rpow_pos_of_pos hlam0 _
  have hρ1 : ρ ≤ 1 := by
    rw [hρ]
    exact Real.rpow_le_one_of_one_le_of_nonpos hlam1 (by norm_num)
  obtain ⟨hf, hfs, hfnorm, hroot⟩ :=
    hcert lam hlam σ hσ ζ Φ hΦ hζ hsym hell hder hgrad
      ρ hρ n V X η co col g hsep hpack hg s hs htotal hnorm hcap
  obtain ⟨nd, Vd, Xd, ηd, cod, cold, hn, hsepd, hηd, hdual, henergy, hfloor, happ⟩ :=
    hdec lam hlam σ hσ ζ Φ ⟨hΦ, hζ, hsym, hell, hder, hgrad⟩ ρ hρ g hf hfs
  have hN : (eLpNorm g 2 volume).toReal ^ 3 ≤ B₁ * s := by
    have ht := ENNReal.toReal_mono (by finiteness) hfnorm
    simpa only [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ B₁ * s)] using ht
  let ψd : Fin nd → Plane → ℂ := fun i v => star (ηd i v) / (Cd : ℂ)
  have hψd : ∀ i, IsRootWindow (ψd i) := fun i => (hdual i).1
  have hcod : ∀ i, cod i = (Cd : ℂ) * (ρ⁻¹ : ℂ) *
      ∫ v, rootPacket lam ρ Φ (Vd i) (Xd i) (ψd i) v * g v := by
    intro i
    simpa only [ψd, rootPacket, mul_assoc, Complex.ofReal_inv] using (hdual i).2
  obtain ⟨hct, hcc⟩ := analysis_coefficients_bound hρ0 hCd Φ g
    (by
      intro k V₀ X₀ ψ hsep₀ hψ
      exact hroot k V₀ X₀ ψ hsep₀ hψ
        (fun i => (ρ⁻¹ * ‖∫ v, rootPacket lam ρ Φ (V₀ i) (X₀ i) (ψ i) v * g v‖) ^ 2)
        (fun _ => rfl))
    Vd Xd ψd cod cold hsepd hψd hcod
  have hct' : (∑ i, ‖cod i‖ ^ 2) ≤ B₂ * s :=
    hct.trans (mul_le_mul_of_nonneg_right hBt hs.le)
  have hcn' : (∑ i, ‖cod i‖ ^ 2) ^ ((3 : ℝ) / 2) ≤ B₂ * s :=
    (energy_three_halves_le (Finset.sum_nonneg (fun i _ => sq_nonneg _))
      hCd.le ENNReal.toReal_nonneg henergy hN).trans
        (mul_le_mul_of_nonneg_right hBn hs.le)
  have hcc' : ∀ (cap : Finset (Fin nd)) (b a : ℝ), 0 ≤ b → b ≤ a → a ≤ 1 / 2 →
      ∀ (U : Plane →ₗᵢ[ℝ] Plane) (z : Plane),
      (∀ i ∈ cap, |(U (Vd i - z)) 0| ≤ lam ^ (-b) ∧
        |(U (Vd i - z)) 1| ≤ lam ^ (-a)) →
      (∑ i ∈ cap, ‖cod i‖ ^ 2) ≤ B₂ * lam ^ (-(a + b)) := by
    intro cap b a hb hba ha U z hvcap
    exact (hcc cap b a hb hba ha U z hvcap).trans
      (mul_le_mul_of_nonneg_right hBt (Real.rpow_nonneg hlam0.le _))
  have hwin : ∀ i, IsModelWindow 4
      (fun k => D ^ (k + 1) * (Nat.factorial k : ℝ) ^ 5) (ηd i) :=
    fun i => (hηd i).2.2
  intro m c Y ψ hsepout hψ
  let K : Fin m → Plane → ℂ := fun j => endpointKernel Φ lam (c j) (Y j) (ψ j)
  let atom : Fin nd → Plane → ℂ :=
    fun i => modelAtom Φ lam (1 / 2) ρ (Vd i) (Xd i) (ηd i)
  let T : Fin nd → Fin m → ℂ := fun i j => ∫ v, K j v * atom i v
  have hK (j : Fin m) : Continuous (K j) :=
    endpointKernel_continuous hgrad (hψ j).1 lam (Y j) (hψ j).2.2.1.continuous
  have hi (i : Fin nd) (j : Fin m) : Integrable (fun v => K j v * atom i v) :=
    integrable_kernel_modelAtom hgrad lam hρ0 (Vd i) (Xd i) (hwin i) (hK j)
  have hpair (F : Finset (Fin nd)) (u : Fin nd → ℂ) (j : Fin m) :
      (∫ v, Complex.exp (Complex.I * ((lam * Φ (c j) (Y j) v : ℝ) : ℂ)) * ψ j v *
        (∑ i ∈ F, u i * ((ρ⁻¹ : ℝ) : ℂ) * ηd i (ρ⁻¹ • (v - Vd i)) *
          Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) (Xd i) v : ℝ) : ℂ))))) =
        ∑ i ∈ F, u i * T i j := by
    simpa only [K, T, atom, endpointKernel, modelAtom, mul_assoc, Complex.ofReal_inv] using
      integral_kernel_finset_sum (K j) atom u F (fun i => hi i j)
  have hψD : ∀ j, c j ∈ Set.Icc 0 1 ∧ ‖Y j‖ ≤ D ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ j) ∧
      (∀ v, ψ j v ≠ 0 → ‖v‖ ≤ D) ∧
      ∀ k v, ‖iteratedFDeriv ℝ k (ψ j) v‖ ≤ M k := by
    intro j
    exact ⟨(hψ j).1, (hψ j).2.1.trans (by linarith), (hψ j).2.2.1,
      fun v hv => ((hψ j).2.2.2.1 v hv).trans (by linarith), (hψ j).2.2.2.2⟩
  have hU := hunit lam hlam σ hσ ζ Φ hΦ hζ hsym hell hder hgrad
    ρ hρ nd Vd Xd ηd cold hsepd hηd
  have hw := hweighted lam hlam nd m Vd T
    (hn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hlam0.le _)))
    (by
      intro F u hu K₀ hK₀ hcount
      have hu' := hU F u hu K₀ hK₀ hcount m c Y ψ hsepout hψD
      simpa only [hpair] using hu')
    cod s hs hct' hcn' hcc'
  have hw' : (∑ j, ‖∑ i, cod i * T i j‖ ^ 3) ≤ Cw * lam ^ δ * s := by
    convert hw using 1 <;> ring_nf
  let fapp : Plane → ℂ := fun v => ∑ i, cod i * atom i v
  have hfapp : MemLp fapp 2 volume := memLp_modelSynthesis hgrad lam hρ0 Vd Xd ηd cod hwin 2
  have hpairapp (j : Fin m) : (∫ v, K j v * fapp v) = ∑ i, cod i * T i j := by
    exact integral_kernel_finset_sum (K j) atom cod univ (fun i => hi i j)
  have hintg (j : Fin m) : Integrable (fun v => K j v * g v) :=
    integrable_endpoint_input hgrad (hψ j).1 lam (Y j)
      (hψ j).2.2.1.continuous (hψ j).2.2.2.1 hf
  have hintapp (j : Fin m) : Integrable (fun v => K j v * fapp v) :=
    integrable_endpoint_input hgrad (hψ j).1 lam (Y j)
      (hψ j).2.2.1.continuous (hψ j).2.2.2.1 hfapp
  let err : ℝ := Cd * lam ^ (-(2 : ℝ)) * (eLpNorm g 2 volume).toReal
  have herr0 : 0 ≤ err := by dsimp [err]; positivity
  have herr (j : Fin m) :
      ‖(∫ v, K j v * g v) - ∑ i, cod i * T i j‖ ≤ err := by
    have hj := (happ (c j) 1 0 (Y j) (ψ j) (hψ j).1 hρ1 le_rfl
      (by simp; linarith) ((hψ j).2.1.trans (by linarith))
      ⟨(hψ j).2.2.1, fun v hv => ((hψ j).2.2.2.1 v hv).trans (by linarith),
        (hψ j).2.2.2.2⟩).1
    have hj' : ‖∫ v, K j v * (g v - fapp v)‖ ≤ err := by
      simpa only [inv_one, Complex.ofReal_one, one_mul, one_smul, sub_zero,
        atom, modelAtom, fapp, K, endpointKernel, err, mul_assoc, Complex.ofReal_inv] using hj
    simpa only [mul_sub, integral_sub (hintg j) (hintapp j), hpairapp] using hj'
  have hcount : (m : ℝ) ≤ Cp * lam ^ 4 :=
    endpoint_count_le hR hlam c Y hsepout (fun j => (hψ j).1) (fun j => (hψ j).2.1)
  have hfactor : lam ^ (4 : ℕ) * (lam ^ (-(2 : ℝ))) ^ 3 ≤ 1 := by
    rw [← Real.rpow_natCast lam 4, ← Real.rpow_natCast _ 3,
      ← Real.rpow_mul hlam0.le, ← Real.rpow_add hlam0]
    convert Real.rpow_le_one_of_one_le_of_nonpos hlam1
      (by norm_num : (-2 : ℝ) ≤ 0) using 1 <;> norm_num
  have herror : (m : ℝ) * err ^ 3 ≤ Ce * s := by
    calc
      _ ≤ (Cp * lam ^ 4) * err ^ 3 := mul_le_mul_of_nonneg_right hcount (pow_nonneg herr0 _)
      _ = (Cp * Cd ^ 3 * (eLpNorm g 2 volume).toReal ^ 3) *
          (lam ^ 4 * (lam ^ (-(2 : ℝ))) ^ 3) := by dsimp [err]; ring
      _ ≤ Cp * Cd ^ 3 * (eLpNorm g 2 volume).toReal ^ 3 :=
        mul_le_of_le_one_right (by dsimp [Cp]; positivity) hfactor
      _ ≤ Cp * Cd ^ 3 * (B₁ * s) :=
        mul_le_mul_of_nonneg_left hN (by dsimp [Cp]; positivity)
      _ = Ce * s := by dsimp [Ce]; ring
  have hsum : (∑ j, ‖∫ v, K j v * g v‖ ^ 3) ≤
      4 * (∑ j, ‖∑ i, cod i * T i j‖ ^ 3) + 4 * ((m : ℝ) * err ^ 3) := by
    calc
      _ ≤ ∑ j, (4 * ‖∑ i, cod i * T i j‖ ^ 3 + 4 * err ^ 3) :=
        Finset.sum_le_sum (fun j _ => norm_cube_le_four_of_error _ _ err herr0 (herr j))
      _ = _ := by simp [sum_add_distrib, ← mul_sum]; ring
  have hpδ : 1 ≤ lam ^ δ := Real.one_le_rpow hlam1 hδ.le
  have hfinal : (∑ j, ‖∫ v, K j v * g v‖ ^ 3) ≤
      (4 * Cw + 4 * Ce) * lam ^ δ * s := by
    have hCe : 0 ≤ Ce * s := by dsimp [Ce, Cp]; positivity
    have hCe' : Ce * s ≤ lam ^ δ * (Ce * s) := le_mul_of_one_le_left hCe hpδ
    nlinarith [hw', herror]
  simpa only [K, endpointKernel] using hfinal
