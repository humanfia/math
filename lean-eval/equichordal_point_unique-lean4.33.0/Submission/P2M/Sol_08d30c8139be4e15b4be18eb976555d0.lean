import Submission.P2M.Context_66669a2c5733455aa025ae97c7c0b583
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
                                              
                                       
                                     
                               

open Filter Topology

theorem _root_.P2M_Sol_08d30c8139be4e15b4be18eb976555d0.solution (n : ℕ) (P Q : ℂ → Fin n → ℂ) (a : ℂ)
    (hP : AnalyticAt ℂ P a) (hQ : AnalyticAt ℂ Q a)
    (hP0 : P a ≠ 0) (hQ0 : Q a ≠ 0)
    (hcross : ∀ᶠ z in 𝓝[≠] a, ∀ i j, P z i * Q z j = P z j * Q z i) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a ≠ 0 ∧
      (∀ᶠ z in 𝓝 a, Q z = g z • P z) ∧
      ∀ h : ℂ → ℂ, (∀ᶠ z in 𝓝 a, Q z = h z • P z) →
        h =ᶠ[𝓝 a] g := by
  obtain ⟨i, hi⟩ : ∃ i, P a i ≠ 0 := by
    classical
    by_contra hn
    apply hP0
    funext i
    exact not_ne_iff.mp (fun hi => hn ⟨i, hi⟩)
  have hPi : AnalyticAt ℂ (fun z => P z i) a := (analyticAt_pi_iff.mp hP) i
  have hQi : AnalyticAt ℂ (fun z => Q z i) a := (analyticAt_pi_iff.mp hQ) i
  let g : ℂ → ℂ := fun z => Q z i / P z i
  have hg : AnalyticAt ℂ g a := hQi.div hPi hi
  have hPn : ∀ᶠ z in 𝓝 a, P z i ≠ 0 := hPi.continuousAt.eventually_ne hi
  have heq : ∀ᶠ z in 𝓝[≠] a, Q z = g z • P z := by
    filter_upwards [hcross, hPn.filter_mono nhdsWithin_le_nhds] with z hz hnz
    funext j
    change Q z j = Q z i / P z i * P z j
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hnz).mpr
    simpa only [mul_comm] using hz i j
  have hfull : ∀ᶠ z in 𝓝 a, Q z = g z • P z :=
    (hQ.frequently_eq_iff_eventually_eq (hg.smul hP)).mp heq.frequently
  have hg0 : g a ≠ 0 := by
    intro hz
    exact hQ0 (by simpa [hz] using hfull.self_of_nhds)
  refine ⟨g, hg, hg0, hfull, ?_⟩
  intro h hh
  filter_upwards [hh, hfull, hPn] with z hhz hgz hnz
  have he : h z * P z i = g z * P z i := congrFun (hhz.symm.trans hgz) i
  exact mul_right_cancel₀ hnz he

