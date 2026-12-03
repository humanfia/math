import Mathlib
import Submission.Obl.br3_restricted_root_packet_bounds.Glue
import Submission.Obl.br3_restricted_root_packet_bounds.Cap
import Submission.Lib.BR3Packet.RestrictedRoot

/-!
Assembly of o043 from the analytic Gram estimate for root packets. The Gram
estimate (Lemma 9.2 of the supplied paper: equal-time nonstationary phase for two
root packets) is the interface `RootGramBound`; everything else here is the
finite Bessel bound on arbitrary separated sites, the restricted-input norm
bounds, and velocity-cap localization.
-/

namespace Submission.Obl.br3_restricted_root_packet_bounds

open MeasureTheory
open scoped ComplexConjugate ENNReal

/-- A root packet: the window at `(V, X)` with the equal-time canonical phase. -/
noncomputable def rootPacket (lam ρ : ℝ) (Φ : ℝ → Plane → Plane → ℝ) (V X : Plane)
    (ψ : Plane → ℂ) : Plane → ℂ :=
  fun v => Complex.exp (Complex.I * ((lam * Φ (1 / 2) X v : ℝ) : ℂ)) * ψ (ρ⁻¹ • (v - V))

/-- The window hypotheses of the frozen statement. -/
def IsRootWindow (ψ : Plane → ℂ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ (∀ v, ψ v ≠ 0 → ‖v‖ ≤ 100) ∧
    ∀ k v, ‖iteratedFDeriv ℝ k ψ v‖ ≤ (100 : ℝ) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 10

/-- The phase hypotheses of the frozen statement. -/
def IsRootPhase (a₀ a₁ A σ : ℝ) (ζ : Plane → Plane → Plane)
    (Φ : ℝ → Plane → Plane → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry (fun c => Function.uncurry (Φ c))) ∧
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry ζ) ∧
  (∀ v p u w, inner ℝ (fderiv ℝ (ζ v) p u) w = inner ℝ u (fderiv ℝ (ζ v) p w)) ∧
  (∀ v p u, a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ∧
    σ * inner ℝ (fderiv ℝ (ζ v) p u) u ≤ a₁ * ‖u‖ ^ 2) ∧
  (∀ (k : ℕ) (q : Plane × Plane),
    ‖iteratedFDeriv ℝ k (Function.uncurry (fun v => fderiv ℝ (ζ v))) q‖ ≤
      A ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) ∧
  (∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x v, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)

/-- The analytic Gram estimate for two root packets, with a constant `D` that
depends only on the ellipticity and Gevrey constants. -/
def RootGramBound (a₀ a₁ A D : ℝ) : Prop :=
  ∀ lam : ℝ, 2 ≤ lam → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
  ∀ (ζ : Plane → Plane → Plane) (Φ : ℝ → Plane → Plane → ℝ), IsRootPhase a₀ a₁ A σ ζ Φ →
  ∀ ρ : ℝ, ρ = lam ^ (-(1 : ℝ) / 2) → ∀ (V₁ V₂ X₁ X₂ : Plane) (ψ₁ ψ₂ : Plane → ℂ),
  IsRootWindow ψ₁ → IsRootWindow ψ₂ →
  ‖∫ v, rootPacket lam ρ Φ V₁ X₁ ψ₁ v * conj (rootPacket lam ρ Φ V₂ X₂ ψ₂ v)‖ ≤
    if ‖V₁ - V₂‖ ≤ 200 * ρ then ρ ^ 2 * D / (1 + ‖X₁ - X₂‖ / ρ) ^ 3 else 0

theorem rootPacket_continuous {lam ρ : ℝ} {Φ : ℝ → Plane → Plane → ℝ} {V X : Plane}
    {ψ : Plane → ℂ}
    (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (Function.uncurry (fun c => Function.uncurry (Φ c))))
    (hψ : Continuous ψ) : Continuous (rootPacket lam ρ Φ V X ψ) := by
  have hc : Continuous fun v : Plane => Φ (1 / 2) X v := by
    have h := hΦ.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id) :
      Continuous fun v : Plane => ((1 / 2 : ℝ), (X, v)))
    exact h
  unfold rootPacket
  exact ((continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_const.mul hc))).cexp).mul
    (hψ.comp (by fun_prop : Continuous fun v : Plane => ρ⁻¹ • (v - V)))

theorem rootPacket_eq_zero {lam ρ : ℝ} (hρ : 0 < ρ) {Φ : ℝ → Plane → Plane → ℝ} {V X : Plane}
    {ψ : Plane → ℂ} (hψ : ∀ v, ψ v ≠ 0 → ‖v‖ ≤ 100) {v : Plane} (hv : 100 * ρ < ‖v - V‖) :
    rootPacket lam ρ Φ V X ψ v = 0 := by
  have hψv : ψ (ρ⁻¹ • (v - V)) = 0 := by
    by_contra h
    have h1 := hψ _ h
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ, inv_mul_le_iff₀ hρ] at h1
    linarith
  simp [rootPacket, hψv]

theorem rootPacket_hasCompactSupport {lam ρ : ℝ} (hρ : 0 < ρ) {Φ : ℝ → Plane → Plane → ℝ}
    {V X : Plane} {ψ : Plane → ℂ} (hψ : ∀ v, ψ v ≠ 0 → ‖v‖ ≤ 100) :
    HasCompactSupport (rootPacket lam ρ Φ V X ψ) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall V (100 * ρ))
  intro v hv
  rw [Function.mem_support] at hv
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_contra h
  exact hv (rootPacket_eq_zero hρ hψ (lt_of_not_ge h))

/-- The square root of the volume of the input ball bounds the norm option. -/
theorem rpow_half_le_ofReal {U : ℝ≥0∞} (hU : U ≠ ⊤) {B : ℝ}
    (hB : U.toReal ^ ((1 : ℝ) / 2) ≤ B) : U ^ ((1 : ℝ) / 2) ≤ ENNReal.ofReal B := by
  rw [← ENNReal.ofReal_toReal hU, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
    (by norm_num)]
  exact ENNReal.ofReal_le_ofReal hB

/-- The frozen statement, from the analytic Gram estimate. -/
theorem root_packet_bounds_of_gram (R a₀ a₁ A D : ℝ) (hD : 0 ≤ D)
    (hgram : RootGramBound a₀ a₁ A D) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ lam : ℝ, 2 ≤ lam → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ (ζ : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))) (Φ : ℝ → (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry (fun c => Function.uncurry (Φ c))) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry ζ) → (∀ v p u w, inner ℝ (fderiv ℝ (ζ v) p u) w = inner ℝ u (fderiv ℝ (ζ v) p w)) → (∀ v p u, a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ∧ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ≤ a₁ * ‖u‖ ^ 2) → (∀ (k : ℕ) (q : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))), ‖iteratedFDeriv ℝ k (Function.uncurry (fun v => fderiv ℝ (ζ v))) q‖ ≤ A ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) → (∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x v, HasGradientAt (Φ c x) (ζ v (x - c • v)) v) → ∀ F : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet F → F ⊆ Metric.closedBall 0 R → ∀ f : (EuclideanSpace ℝ (Fin 2)) → ℂ, MeasureTheory.MemLp f 3 MeasureTheory.volume → (∀ v, ‖f v‖ ≤ F.indicator (fun _ => (1 : ℝ)) v) → ∀ s : ℝ, s = (MeasureTheory.volume F).toReal → MeasureTheory.MemLp f 2 MeasureTheory.volume ∧ MeasureTheory.eLpNorm f 2 MeasureTheory.volume ^ (3 : ℕ) ≤ ENNReal.ofReal (B * s) ∧ (∀ ρ : ℝ, ρ = lam ^ (-(1 : ℝ) / 2) → ∀ (n : ℕ) (V X : Fin n → (EuclideanSpace ℝ (Fin 2))) (ψ : Fin n → (EuclideanSpace ℝ (Fin 2)) → ℂ), (∀ i j, i ≠ j → ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖) → (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ i) ∧ (∀ v, ψ i v ≠ 0 → ‖v‖ ≤ 100) ∧ ∀ k v, ‖iteratedFDeriv ℝ k (ψ i) v‖ ≤ (100 : ℝ) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 10) → ∀ m : Fin n → ℝ, (∀ i, m i = (ρ⁻¹ * ‖∫ v, Complex.exp (Complex.I * ((lam * Φ (1 / 2) (X i) v : ℝ) : ℂ)) * ψ i (ρ⁻¹ • (v - V i)) * f v‖) ^ 2) → (∑ i, m i) ≤ B * s ∧ ∀ b a : ℝ, 0 ≤ b → b ≤ a → a ≤ 1 / 2 → ∀ (U : (EuclideanSpace ℝ (Fin 2)) →ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 2))) (z : (EuclideanSpace ℝ (Fin 2))), (∀ i, |(U (V i - z)) 0| ≤ lam ^ (-b) ∧ |(U (V i - z)) 1| ≤ lam ^ (-a)) → (∑ i, m i) ≤ B * lam ^ (-(a + b))) := by
  set K : ℝ := D * (800 * (8 * 200 + 2) ^ 2) with hKdef
  have hK : 0 ≤ K := by positivity
  set UR : ℝ≥0∞ := volume (Metric.closedBall (0 : Plane) R) with hURdef
  have hURt : UR ≠ ⊤ := measure_closedBall_lt_top.ne
  refine ⟨max 1 (max (UR.toReal ^ ((1 : ℝ) / 2)) (K * 40804)), le_max_left _ _, ?_⟩
  set B := max 1 (max (UR.toReal ^ ((1 : ℝ) / 2)) (K * 40804)) with hBdef
  have hB0 : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  have hBU : UR.toReal ^ ((1 : ℝ) / 2) ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBK : K * 40804 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  intro lam hlam σ hσ ζ Φ hΦ hζ hsym hell hgev hgrad F hF hFR f hf3 hfb s hs
  have hFt : volume F ≠ ⊤ := ne_top_of_le_ne_top hURt (measure_mono hFR)
  have hfm : AEStronglyMeasurable f volume := hf3.aestronglyMeasurable
  have hf2 : MemLp f 2 volume := memLp_two_of_restricted hfm hF hFt hfb
  have hsF : volume F = ENNReal.ofReal s := by rw [hs, ENNReal.ofReal_toReal hFt]
  have hs0 : 0 ≤ s := by rw [hs]; exact ENNReal.toReal_nonneg
  refine ⟨hf2, ?_, ?_⟩
  · have h := Submission.Lib.BR3Packet.restricted_root_norm_bound hfm hF hfb
      (U := UR) (measure_mono hFR)
    calc
      eLpNorm f 2 volume ^ (3 : ℕ) ≤ UR ^ ((1 : ℝ) / 2) * volume F := h
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal s := by
        rw [hsF]
        exact mul_le_mul' (rpow_half_le_ofReal hURt hBU) le_rfl
      _ = ENNReal.ofReal (B * s) := (ENNReal.ofReal_mul hB0).symm
  intro ρ hρ n V X ψ hsep hψ m hm
  have hlam0 : 0 < lam := by linarith
  have hρpos : 0 < ρ := hρ ▸ Real.rpow_pos_of_pos hlam0 _
  let W : Fin n → Plane → ℂ := fun i => rootPacket lam ρ Φ (V i) (X i) (ψ i)
  have hWc (i : Fin n) : Continuous (W i) := rootPacket_continuous hΦ (hψ i).1.continuous
  have hWs (i : Fin n) : HasCompactSupport (W i) := rootPacket_hasCompactSupport hρpos (hψ i).2.1
  have hgram' : ∀ i j, ‖∫ v, W i v * conj (W j v)‖ ≤
      if ‖V i - V j‖ ≤ 200 * ρ then ρ ^ 2 * D / (1 + ‖X i - X j‖ / ρ) ^ 3 else 0 :=
    fun i j => hgram lam hlam σ hσ ζ Φ ⟨hΦ, hζ, hsym, hell, hgev, hgrad⟩ ρ hρ (V i) (V j)
      (X i) (X j) (ψ i) (ψ j) (hψ i) (hψ j)
  have hcore : ∀ F' : Set Plane, MeasurableSet F' → volume F' ≠ ⊤ → ∀ f' : Plane → ℂ,
      MemLp f' 2 volume → (∀ v, ‖f' v‖ ≤ F'.indicator (fun _ => (1 : ℝ)) v) →
      ∑ i, (ρ⁻¹ * ‖∫ v, W i v * f' v‖) ^ 2 ≤ K * (volume F').toReal := by
    intro F' hF' hF't f' hf' hb'
    exact (root_mass_le_of_gram W hWc hWs V X hρpos hD hsep hgram' f' hf').trans
      (mul_le_mul_of_nonneg_left (eLpNorm_two_toReal_sq_le hf'.aestronglyMeasurable hF' hF't hb')
        hK)
  have hmW : ∑ i, m i = ∑ i, (ρ⁻¹ * ‖∫ v, W i v * f v‖) ^ 2 :=
    Finset.sum_congr rfl fun i _ => hm i
  constructor
  · rw [hmW]
    calc
      _ ≤ K * (volume F).toReal := hcore F hF hFt f hf2 hfb
      _ = K * s := by rw [hs]
      _ ≤ B * s := mul_le_mul_of_nonneg_right
          (le_trans (by nlinarith) hBK) hs0
  · intro b a hb hba ha U z hcap
    have hρa : ρ ≤ lam ^ (-a) := by
      rw [hρ]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hab : lam ^ (-a) ≤ lam ^ (-b) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    set α := lam ^ (-b) + 100 * ρ with hα
    set β := lam ^ (-a) + 100 * ρ with hβ
    have hWN : ∀ i v, v ∉ capSet U z α β → W i v = 0 := by
      intro i v hv
      by_contra hne
      apply hv
      apply mem_capSet_of_near (hcap i)
      by_contra hfar
      exact hne (rootPacket_eq_zero hρpos (hψ i).2.1 (lt_of_not_ge hfar))
    have hNvol := volume_capSet U z α β
    have hNt : volume (capSet U z α β) ≠ ⊤ := by
      rw [hNvol]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have h := mass_le_of_localized W hcore (measurableSet_capSet U z α β) hNt hWN hF hf2 hfb hK
    have hα0 : 0 ≤ α := by positivity
    have hβ0 : 0 ≤ β := by positivity
    have hNreal : (volume (capSet U z α β)).toReal = (2 * α) * (2 * β) := by
      rw [hNvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (by positivity)]
    have hαb : 2 * α ≤ 202 * lam ^ (-b) := by rw [hα]; linarith
    have hβa : 2 * β ≤ 202 * lam ^ (-a) := by rw [hβ]; linarith
    have hprod : lam ^ (-(a + b)) = lam ^ (-b) * lam ^ (-a) := by
      rw [← Real.rpow_add hlam0]
      ring_nf
    have hlb : 0 ≤ lam ^ (-b) := (Real.rpow_pos_of_pos hlam0 _).le
    have hla : 0 ≤ lam ^ (-a) := (Real.rpow_pos_of_pos hlam0 _).le
    rw [hmW]
    calc
      _ ≤ K * (volume (capSet U z α β)).toReal := h
      _ = K * ((2 * α) * (2 * β)) := by rw [hNreal]
      _ ≤ K * ((202 * lam ^ (-b)) * (202 * lam ^ (-a))) := by
        apply mul_le_mul_of_nonneg_left _ hK
        exact mul_le_mul hαb hβa (by positivity) (by positivity)
      _ = (K * 40804) * lam ^ (-(a + b)) := by rw [hprod]; ring
      _ ≤ B * lam ^ (-(a + b)) :=
          mul_le_mul_of_nonneg_right hBK (Real.rpow_pos_of_pos hlam0 _).le

end Submission.Obl.br3_restricted_root_packet_bounds
