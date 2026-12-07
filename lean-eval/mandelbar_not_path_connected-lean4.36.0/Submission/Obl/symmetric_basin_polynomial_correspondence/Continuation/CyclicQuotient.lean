import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.EntirePeriods
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.ParabolicClassification

open Set Filter Topology Function
open scoped ContDiff Manifold

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- The exponential coordinate for a cyclic translation quotient. -/
noncomputable def cyclicExp (τ w : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * w / τ)

theorem cyclicExp_ne_zero (τ w : ℂ) : cyclicExp τ w ≠ 0 := Complex.exp_ne_zero _

theorem cyclicExp_hasDerivAt (τ w : ℂ) :
    HasDerivAt (cyclicExp τ) (cyclicExp τ w * (2 * Real.pi * Complex.I / τ)) w := by
  simpa only [cyclicExp, mul_one, id_eq] using!
    (((hasDerivAt_id w).const_mul (2 * Real.pi * Complex.I)).div_const τ).cexp

theorem cyclicExp_eq_iff {τ : ℂ} (hτ : τ ≠ 0) (a b : ℂ) :
    cyclicExp τ a = cyclicExp τ b ↔ ∃ n : ℤ, b = a + n * τ := by
  rw [cyclicExp, cyclicExp, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    have hn' := congrArg (fun z : ℂ => z * τ / (2 * Real.pi * Complex.I)) hn
    field_simp [hτ, Complex.two_pi_I_ne_zero] at hn'
    push_cast
    linear_combination -hn'
  · rintro ⟨n, rfl⟩
    refine ⟨-n, ?_⟩
    push_cast
    field_simp
    ring

theorem cyclicExp_qParam {τ : ℂ} (w : ℂ) :
    cyclicExp τ w = Periodic.qParam 1 (w / τ) := by
  simp only [cyclicExp, Periodic.qParam, Complex.ofReal_one, div_one]
  congr 1
  ring

theorem cyclicExp_scaled {τ : ℂ} (hτ : τ ≠ 0) (w : ℂ) :
    cyclicExp τ (τ * w) = Periodic.qParam 1 w := by
  rw [cyclicExp_qParam]
  congr 1
  field_simp

theorem entire_periodic_descends {f : ℂ → ℂ} {τ : ℂ} (hτ : τ ≠ 0)
    (hf : Differentiable ℂ f) (hper : Periodic f τ) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g ({0}ᶜ : Set ℂ) ∧
      ∀ w : ℂ, g (cyclicExp τ w) = f w := by
  let F : ℂ → ℂ := fun z => f (τ * z)
  have hF : Differentiable ℂ F := hf.comp (differentiable_id.const_mul τ)
  have hFper : Periodic F (1 : ℂ) := by
    intro w
    simpa [F, mul_add] using hper (τ * w)
  refine ⟨Periodic.cuspFunction 1 F, ?_, ?_⟩
  · intro z hz
    have he : Periodic.qParam 1 (Periodic.invQParam 1 z) = z :=
      Periodic.qParam_right_inv (by norm_num) hz
    exact (he ▸ Periodic.differentiableAt_cuspFunction (by norm_num) hFper
      (hF (Periodic.invQParam 1 z))).differentiableWithinAt
  · intro w
    rw [cyclicExp_qParam, Periodic.eq_cuspFunction (by norm_num) hFper]
    dsimp [F]
    congr 1
    field_simp

/-- Descending a finite-valent self-map through a cyclic plane covering
preserves the finite-valence bound. -/
theorem cyclic_quotient_finite_valence
    {S : Type*} {π : ℂ → S} {H : ℂ → ℂ} {h : S → S} {K : ℂ → ℂ} {τ : ℂ}
    (hτ : τ ≠ 0)
    (hfib : ∀ a b : ℂ, π a = π b ↔ ∃ n : ℤ, b = a + n * τ)
    (hlift : ∀ w : ℂ, π (H w) = h (π w))
    (hK : ∀ w : ℂ, K (cyclicExp τ w) = cyclicExp τ (H w)) {N : ℕ}
    (hN : ∀ (s : Finset S) (y : S), (∀ x ∈ s, h x = y) → s.card ≤ N) :
    ∀ (s : Finset ℂ) (y : ℂ), (∀ x ∈ s, x ≠ 0 ∧ K x = y) → s.card ≤ N := by
  classical
  let a : ℂ → ℂ := fun z => τ * Periodic.invQParam 1 z
  have ha : ∀ z : ℂ, z ≠ 0 → cyclicExp τ (a z) = z := by
    intro z hz
    dsimp only [a]
    rw [cyclicExp_scaled hτ]
    exact Periodic.qParam_right_inv (by norm_num) hz
  have hrel (u v : ℂ) : π u = π v ↔ cyclicExp τ u = cyclicExp τ v :=
    (hfib u v).trans (cyclicExp_eq_iff hτ u v).symm
  intro s y hs
  by_cases hy : y = 0
  · have hse : s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      have he := hK (a z)
      rw [ha z (hs z hz).1, (hs z hz).2, hy] at he
      exact cyclicExp_ne_zero τ _ he.symm
    simp [hse]
  · have hinj : Set.InjOn (fun z => π (a z)) (s : Set ℂ) := by
      intro u hu v hv he
      have he' := (hrel _ _).mp he
      simpa [ha u (hs u hu).1, ha v (hs v hv).1] using he'
    rw [← Finset.card_image_of_injOn hinj]
    apply hN (s.image (fun z => π (a z))) (π (a y))
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    rw [← hlift]
    apply (hrel _ _).mpr
    rw [← hK, ha z (hs z hz).1, (hs z hz).2, ha y hy]

/-- A nontrivial cyclic quotient cannot carry a finite-valent map with a
simple parabolic lift. -/
theorem no_simple_parabolic_cyclic_lift
    {S : Type*} {π : ℂ → S} {H : ℂ → ℂ} {h : S → S} {τ a : ℂ}
    (hτ : τ ≠ 0)
    (hfib : ∀ u v : ℂ, π u = π v ↔ ∃ n : ℤ, v = u + n * τ)
    (hH : Differentiable ℂ H) (hlift : ∀ w : ℂ, π (H w) = h (π w))
    (hfix : H a = a) (hHd : deriv H a = 1) (hHdd : deriv (deriv H) a ≠ 0)
    {N : ℕ} (hN : ∀ (s : Finset S) (y : S), (∀ x ∈ s, h x = y) → s.card ≤ N) :
    False := by
  have he : Differentiable ℂ (cyclicExp τ) := fun w => (cyclicExp_hasDerivAt τ w).differentiableAt
  have heH : Differentiable ℂ (fun w => cyclicExp τ (H w)) := he.comp hH
  have heHper : Periodic (fun w => cyclicExp τ (H w)) τ := by
    intro w
    apply (cyclicExp_eq_iff hτ _ _).mpr
    apply (hfib _ _).mp
    rw [hlift, hlift]
    congr 1
    exact ((hfib w (w + τ)).mpr ⟨1, by simp⟩).symm
  obtain ⟨K, hKd, hK⟩ := entire_periodic_descends hτ heH heHper
  have hK0 : ∀ w : ℂ, w ≠ 0 → K w ≠ 0 := by
    intro w hw
    have hrepr : cyclicExp τ (τ * Periodic.invQParam 1 w) = w := by
      rw [cyclicExp_scaled hτ]
      exact Periodic.qParam_right_inv (by norm_num) hw
    rw [← hrepr, hK]
    exact cyclicExp_ne_zero _ _
  have hKfix : K (cyclicExp τ a) = cyclicExp τ a := by rw [hK, hfix]
  have hKan : AnalyticAt ℂ K (cyclicExp τ a) :=
    hKd.analyticAt (isClosed_singleton.isOpen_compl.mem_nhds (cyclicExp_ne_zero _ _))
  have hderE : deriv (cyclicExp τ) a ≠ 0 := by
    rw [(cyclicExp_hasDerivAt τ a).deriv]
    exact mul_ne_zero (cyclicExp_ne_zero _ _) (div_ne_zero Complex.two_pi_I_ne_zero hτ)
  have hKe : (K ∘ cyclicExp τ) =ᶠ[𝓝 a] (cyclicExp τ ∘ H) := Eventually.of_forall hK
  have hKder : deriv K (cyclicExp τ a) = 1 := by
    have hd := hKe.deriv_eq
    rw [deriv_comp a hKan.differentiableAt (he a),
      deriv_comp a (he (H a)) (hH a), hfix, hHd, mul_one] at hd
    exact (mul_eq_right₀ hderE).mp hd
  have hKne : ∃ s t : ℂ, s ≠ 0 ∧ t ≠ 0 ∧ K s ≠ K t := by
    by_contra hc
    push Not at hc
    have heq : K =ᶠ[𝓝 (cyclicExp τ a)] (fun _ => K (cyclicExp τ a)) := by
      filter_upwards [eventually_ne_nhds (cyclicExp_ne_zero τ a)] with w hw
      exact hc w (cyclicExp τ a) hw (cyclicExp_ne_zero _ _)
    have hd0 : deriv K (cyclicExp τ a) = 0 := by rw [heq.deriv_eq, deriv_const]
    exact zero_ne_one (hd0.symm.trans hKder)
  have hid := punctured_finite_valence_eq_id_of_parabolic hKd hK0 hKne
    (cyclic_quotient_finite_valence hτ hfib hlift hK hN)
    (cyclicExp_ne_zero τ a) hKfix hKder
  have hEE : (cyclicExp τ ∘ H) =ᶠ[𝓝 a] (cyclicExp τ) :=
    Eventually.of_forall fun w => (hK w).symm.trans (hid _ (cyclicExp_ne_zero _ _))
  have hEE' := hEE.deriv.deriv_eq
  have htwo (g : ℂ → ℂ) : iteratedDeriv 2 g = deriv (deriv g) := by
    rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [← htwo, iteratedDeriv_comp_two (he.analyticAt (H a)).contDiffAt
    (hH.analyticAt a).contDiffAt, hfix, hHd] at hEE'
  simp only [htwo, one_pow, mul_one] at hEE'
  have hz : deriv (cyclicExp τ) a * deriv (deriv H) a = 0 := by linear_combination hEE'
  exact mul_ne_zero hderE hHdd hz

/-- A plane covering of a surface carrying finite-valent simple
parabolic dynamics and a nonconstant holomorphic coordinate has no
nontrivial deck translations. -/
theorem plane_cover_injective_of_simple_parabolic_lift
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {π : ℂ → S} (hcov : IsCoveringMap π)
    (hπ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω π)
    (hπn : ∀ w : ℂ, mfderiv 𝓘(ℂ) 𝓘(ℂ) π w ≠ 0)
    (p : S → ℂ) (hp : Differentiable ℂ (p ∘ π))
    (hne : ∃ z, p (π z) ≠ p (π 0))
    {H : ℂ → ℂ} {h : S → S} {a : ℂ}
    (hH : Differentiable ℂ H) (hlift : ∀ w : ℂ, π (H w) = h (π w))
    (hfix : H a = a) (hHd : deriv H a = 1) (hHdd : deriv (deriv H) a ≠ 0)
    {N : ℕ} (hN : ∀ (s : Finset S) (y : S), (∀ x ∈ s, h x = y) → s.card ≤ N) :
    Function.Injective π := by
  obtain ⟨τ, hτ⟩ := plane_cover_fibers_cyclic hcov hπ hπn p hp hne
  have hτ0 : τ = 0 := by
    by_contra hn
    exact no_simple_parabolic_cyclic_lift hn hτ hH hlift hfix hHd hHdd hN
  intro u v huv
  obtain ⟨n, hn⟩ := (hτ u v).mp huv
  simpa [hτ0] using hn.symm

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
