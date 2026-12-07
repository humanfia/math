import Submission.P2M.Context_6162d00f68cf4a1fb53497cb32d9903a
import Submission.Theorems.Thm_Geometry_Equichordal_coprime_monomial_curve_analytic_lift
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_eq_rootOfUnity_mul_of_pow_eq
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Separation.Basic
                                                                             
                                                                                
                                                
                                        

open Geometry.Equichordal Set Filter Topology

theorem _root_.P2M_Sol_78354fdac88a48c1bba173f6da531aa9.solution (m n d : ℕ) (hm : 0 < m) (hn : 0 < n) (hd : 0 < d)
    (hcop : m.Coprime n)
    (α : {ζ : ℂ | ζ ^ d = 1} → ℂ) (hα : ∀ ζ, α ζ ^ n = ζ.val)
    (q : ℂ → ℂ × ℂ) (a : ℂ) (hq : AnalyticAt ℂ q a)
    (hrel : ∀ᶠ z in 𝓝 a, (q z).1 ^ (n * d) = (q z).2 ^ (m * d)) :
    let R : Set ℂ := {ζ | ζ ^ d = 1}
    let ν : R × ℂ → ℂ × ℂ := fun p => (α p.1 * p.2 ^ m, p.2 ^ n)
    ∃ (ζ : R) (t : ℂ → ℂ), AnalyticAt ℂ t a ∧
      (∀ᶠ z in 𝓝 a, q z = ν (ζ, t z)) ∧
      (q a = 0 → t a = 0) ∧
      (∀ r : ℂ → ℂ, (∀ᶠ z in 𝓝 a, q z = ν (ζ, r z)) →
        ∀ᶠ z in 𝓝 a, r z = t z) ∧
      ((¬ ∀ᶠ z in 𝓝 a, q z = 0) →
        ∀ (η : R) (r : ℂ → ℂ), (∀ᶠ z in 𝓝 a, q z = ν (η, r z)) →
          η = ζ ∧ ∀ᶠ z in 𝓝 a, r z = t z) ∧
      ((¬ ∀ᶠ z in 𝓝 a, q z = 0) →
        ∀ k : ℂ → R × ℂ, ContinuousAt k a → (∀ᶠ z in 𝓝 a, q z = ν (k z)) →
          ∀ᶠ z in 𝓝 a, k z = (ζ, t z)) := by
  let R : Set ℂ := {ζ | ζ ^ d = 1}
  let ν : R × ℂ → ℂ × ℂ := fun p => (α p.1 * p.2 ^ m, p.2 ^ n)
  have hpowers : ∀ᶠ z in 𝓝 a, ((q z).1 ^ n) ^ d = ((q z).2 ^ m) ^ d := by
    simpa only [← pow_mul] using hrel
  obtain ⟨ζ₀, hζ₀, heq, hζuniq⟩ := analyticAt_eq_rootOfUnity_mul_of_pow_eq
    (fun z => (q z).1 ^ n) (fun z => (q z).2 ^ m) a d hd
    ((analyticAt_fst.comp hq).pow n) ((analyticAt_snd.comp hq).pow m) hpowers
  let ζ : R := ⟨ζ₀, hζ₀⟩
  have hαζ : α ζ ^ n = ζ₀ := hα ζ
  have hαne : α ζ ≠ 0 := by
    intro hz
    have hζzero : ζ₀ = 0 := by simpa only [hz, zero_pow hn.ne'] using (hα ζ).symm
    exact zero_ne_one (by simpa only [hζzero, zero_pow hd.ne'] using hζ₀)
  let q' : ℂ → ℂ × ℂ := fun z => ((q z).1 / α ζ, (q z).2)
  have hq' : AnalyticAt ℂ q' a :=
    (analyticAt_fst.comp hq).div_const.prod (analyticAt_snd.comp hq)
  have hrel' : ∀ᶠ z in 𝓝 a, (q' z).1 ^ n = (q' z).2 ^ m := by
    filter_upwards [heq] with z hz
    change ((q z).1 / α ζ) ^ n = (q z).2 ^ m
    rw [div_pow, hz, ← hαζ, mul_div_cancel_left₀ _ (pow_ne_zero _ hαne)]
  obtain ⟨t, ht, hqt, htuniq⟩ :=
    coprime_monomial_curve_analytic_lift m n hm hn hcop q' a hq' hrel'
  have hparam : ∀ᶠ z in 𝓝 a, q z = ν (ζ, t z) := by
    filter_upwards [hqt] with z hz
    have h₁ : (q z).1 / α ζ = t z ^ m := congrArg Prod.fst hz
    have h₂ : (q z).2 = t z ^ n := congrArg Prod.snd hz
    exact Prod.ext (by simpa only [ν, mul_comm] using (div_eq_iff hαne).mp h₁) h₂
  have huniq : ∀ r : ℂ → ℂ, (∀ᶠ z in 𝓝 a, q z = ν (ζ, r z)) →
      ∀ᶠ z in 𝓝 a, r z = t z := by
    intro r hr
    apply htuniq r
    filter_upwards [hr] with z hz
    change ((q z).1 / α ζ, (q z).2) = (r z ^ m, r z ^ n)
    rw [hz]
    simp only [ν, mul_div_cancel_left₀ _ hαne]
  have hbranch : (¬ ∀ᶠ z in 𝓝 a, q z = 0) →
      ∀ (η : R) (r : ℂ → ℂ), (∀ᶠ z in 𝓝 a, q z = ν (η, r z)) →
        η = ζ ∧ ∀ᶠ z in 𝓝 a, r z = t z := by
    intro hnon η r hr
    have hnon₂ : ¬ ∀ᶠ z in 𝓝 a, (q z).2 ^ m = 0 := by
      intro hzero
      apply hnon
      filter_upwards [hzero, heq] with z hz he
      exact Prod.ext (eq_zero_of_pow_eq_zero (he.trans (by rw [hz, mul_zero])))
        (eq_zero_of_pow_eq_zero hz)
    have hη : ∀ᶠ z in 𝓝 a, (q z).1 ^ n = η.val * (q z).2 ^ m := by
      filter_upwards [hr] with z hz
      rw [hz]
      change (α η * r z ^ m) ^ n = η.val * (r z ^ n) ^ m
      rw [mul_pow, hα, ← pow_mul, ← pow_mul, Nat.mul_comm m n]
    have hηζ : η = ζ := Subtype.ext (hζuniq hnon₂ η.val hη)
    exact ⟨hηζ, huniq r (hηζ ▸ hr)⟩
  refine ⟨ζ, t, ht, hparam, ?_, huniq, hbranch, ?_⟩
  · intro hzero
    have hnzero : t a ^ n = 0 := by
      have hh := congrArg Prod.snd (hparam.self_of_nhds)
      simpa [hzero, ν] using hh.symm
    exact eq_zero_of_pow_eq_zero hnzero
  · intro hnon k hk hqk
    have hR : R.Finite := by
      have he : R = (Polynomial.nthRootsFinset d (1 : ℂ) : Set ℂ) := by
        ext η
        exact (Polynomial.mem_nthRootsFinset hd _).symm
      rw [he]
      exact Finset.finite_toSet _
    let : Fintype R := hR.fintype
    have hklabel : ∀ᶠ z in 𝓝 a, (k z).1 = (k a).1 :=
      (continuous_fst.continuousAt.comp hk).preimage_mem_nhds
        ((isOpen_discrete {(k a).1}).mem_nhds rfl)
    have hkparam : ∀ᶠ z in 𝓝 a, q z = ν ((k a).1, (k z).2) := by
      filter_upwards [hklabel, hqk] with z hz hqz
      simpa only [← hz, Prod.mk.eta] using hqz
    obtain ⟨hlabel, hpar⟩ := hbranch hnon (k a).1 (fun z => (k z).2) hkparam
    filter_upwards [hklabel, hpar] with z hz ht
    exact Prod.ext (hz.trans hlabel) ht

