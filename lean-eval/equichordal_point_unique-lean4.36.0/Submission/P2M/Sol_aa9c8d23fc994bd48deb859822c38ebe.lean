import Submission.P2M.Context_997c2971b7c64131b5deeadd04b2ec68
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Order.Filter.Finite
                                              
                                                
                                              
                                  

open Set Filter Topology

theorem _root_.P2M_Sol_aa9c8d23fc994bd48deb859822c38ebe.solution (f g : ℂ → ℂ) (a : ℂ) (d : ℕ) (hd : 0 < d)
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (hpow : ∀ᶠ z in 𝓝 a, f z ^ d = g z ^ d) :
    ∃ ζ : ℂ, ζ ^ d = 1 ∧ (∀ᶠ z in 𝓝 a, f z = ζ * g z) ∧
      ((¬ ∀ᶠ z in 𝓝 a, g z = 0) →
        ∀ η : ℂ, (∀ᶠ z in 𝓝 a, f z = η * g z) → η = ζ) := by
  let R := Polynomial.nthRootsFinset d (1 : ℂ)
  have hpoint : ∀ x y : ℂ, x ^ d = y ^ d → ∃ ζ ∈ R, x = ζ * y := by
    intro x y hxy
    by_cases hy : y = 0
    · have hx : x = 0 := by simpa [hy, hd.ne'] using hxy
      exact ⟨1, (Polynomial.mem_nthRootsFinset hd _).mpr (one_pow d), by simp [hx, hy]⟩
    · refine ⟨x / y, (Polynomial.mem_nthRootsFinset hd _).mpr ?_, ?_⟩
      · rw [div_pow, hxy, div_self (pow_ne_zero _ hy)]
      · exact (div_mul_cancel₀ x hy).symm
  have hfreq : ∃ᶠ z in 𝓝[≠] a, ∃ ζ ∈ R, f z = ζ * g z :=
    ((hpow.mono fun z hz => hpoint (f z) (g z) hz).filter_mono nhdsWithin_le_nhds).frequently
  obtain ⟨ζ, hζ, hζfreq⟩ := R.frequently_exists.mp hfreq
  have heq : ∀ᶠ z in 𝓝 a, f z = ζ * g z :=
    (hf.frequently_eq_iff_eventually_eq (analyticAt_const.mul hg)).mp hζfreq
  refine ⟨ζ, (Polynomial.mem_nthRootsFinset hd _).mp hζ, heq, ?_⟩
  intro hnon η hη
  have hne : ∀ᶠ z in 𝓝[≠] a, g z ≠ 0 :=
    hg.eventually_eq_zero_or_eventually_ne_zero.resolve_left hnon
  obtain ⟨z, hz, hζz, hηz⟩ :=
    (hne.and ((heq.and hη).filter_mono nhdsWithin_le_nhds)).exists
  exact mul_right_cancel₀ hz (hηz.symm.trans hζz)

