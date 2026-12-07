import Submission.P2M.Context_d56615a58f8743fa8472e8085a070cf6
import Submission.Theorems.Thm_Geometry_Equichordal_coprime_monomial_curve_analytic_lift
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_eq_rootOfUnity_mul_of_pow_eq
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Int.GCD
                                                                             
                                                                                
                                                
                           

open Geometry.Equichordal Set Filter Topology

theorem _root_.P2M_Sol_073317e8a38f4c88a7090f4f233be3bf.solution (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (q : ℂ → ℂ × ℂ) (a : ℂ) (hq : AnalyticAt ℂ q a)
    (hrel : ∀ᶠ z in 𝓝 a, (q z).1 ^ n = (q z).2 ^ m) :
    let d := m.gcd n
    ∃ (α : ℂ) (t : ℂ → ℂ), α ^ n = 1 ∧ AnalyticAt ℂ t a ∧
      (∀ᶠ z in 𝓝 a, q z = (α * t z ^ (m / d), t z ^ (n / d))) ∧
      (∀ r : ℂ → ℂ,
        (∀ᶠ z in 𝓝 a, q z = (α * r z ^ (m / d), r z ^ (n / d))) →
        ∀ᶠ z in 𝓝 a, r z = t z) ∧
      ((¬ ∀ᶠ z in 𝓝 a, q z = 0) → ∀ (β : ℂ) (r : ℂ → ℂ),
        (∀ᶠ z in 𝓝 a, q z = (β * r z ^ (m / d), r z ^ (n / d))) →
        β ^ (n / d) = α ^ (n / d)) := by
  let d := m.gcd n
  let M := m / d
  let N := n / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left n hm
  have hmdiv : d ∣ m := Nat.gcd_dvd_left m n
  have hndiv : d ∣ n := Nat.gcd_dvd_right m n
  have hM : 0 < M := Nat.div_pos (Nat.le_of_dvd hm hmdiv) hd
  have hN : 0 < N := Nat.div_pos (Nat.le_of_dvd hn hndiv) hd
  have hMd : M * d = m := Nat.div_mul_cancel hmdiv
  have hNd : N * d = n := Nat.div_mul_cancel hndiv
  have hcop : M.Coprime N := Nat.coprime_div_gcd_div_gcd hd
  have hpowers : ∀ᶠ z in 𝓝 a, ((q z).1 ^ N) ^ d = ((q z).2 ^ M) ^ d := by
    simpa only [← pow_mul, hMd, hNd] using hrel
  obtain ⟨ζ, hζ, heq, hζuniq⟩ := analyticAt_eq_rootOfUnity_mul_of_pow_eq
    (fun z => (q z).1 ^ N) (fun z => (q z).2 ^ M) a d hd
    ((analyticAt_fst.comp hq).pow N) ((analyticAt_snd.comp hq).pow M) hpowers
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq ζ hN
  have hαroot : α ^ n = 1 := by rw [← hNd, pow_mul, hα, hζ]
  have hαne : α ≠ 0 := by
    intro hzero
    simpa [hzero, hn.ne'] using hαroot
  let q' : ℂ → ℂ × ℂ := fun z => ((q z).1 / α, (q z).2)
  have hq' : AnalyticAt ℂ q' a :=
    (analyticAt_fst.comp hq).div_const.prod (analyticAt_snd.comp hq)
  have hrel' : ∀ᶠ z in 𝓝 a, (q' z).1 ^ N = (q' z).2 ^ M := by
    filter_upwards [heq] with z hz
    change ((q z).1 / α) ^ N = (q z).2 ^ M
    rw [div_pow, hz, ← hα, mul_div_cancel_left₀ _ (pow_ne_zero _ hαne)]
  obtain ⟨t, ht, hqt, htuniq⟩ :=
    coprime_monomial_curve_analytic_lift M N hM hN hcop q' a hq' hrel'
  have hparam : ∀ᶠ z in 𝓝 a, q z = (α * t z ^ M, t z ^ N) := by
    filter_upwards [hqt] with z hz
    have h₁ : (q z).1 / α = t z ^ M := congrArg Prod.fst hz
    have h₂ : (q z).2 = t z ^ N := congrArg Prod.snd hz
    exact Prod.ext (by simpa only [mul_comm] using (div_eq_iff hαne).mp h₁) h₂
  refine ⟨α, t, hαroot, ht, hparam, ?_, ?_⟩
  · intro r hr
    apply htuniq r
    filter_upwards [hr] with z hz
    change ((q z).1 / α, (q z).2) = (r z ^ M, r z ^ N)
    rw [hz]
    simp only [M, N, d, mul_div_cancel_left₀ _ hαne]
  · intro hnon β r hr
    have hg : ¬ ∀ᶠ z in 𝓝 a, (q z).2 ^ M = 0 := by
      intro hzero
      apply hnon
      filter_upwards [hzero, heq] with z hz he
      have hy : (q z).2 = 0 := (pow_eq_zero_iff hM.ne').mp hz
      have hx : (q z).1 = 0 := (pow_eq_zero_iff hN.ne').mp (by rw [he, hz, mul_zero])
      exact Prod.ext hx hy
    have hβ : ∀ᶠ z in 𝓝 a, (q z).1 ^ N = β ^ N * (q z).2 ^ M := by
      filter_upwards [hr] with z hz
      rw [hz]
      dsimp only
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm M N]
    exact (hζuniq hg (β ^ N) hβ).trans hα.symm

