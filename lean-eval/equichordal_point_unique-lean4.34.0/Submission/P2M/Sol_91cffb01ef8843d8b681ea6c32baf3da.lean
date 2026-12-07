import Submission.P2M.Context_cd743387907f4dcd87ff633f01e99b69
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Data.Int.GCD
                                       
                                              
                                     
                                          
                                         
                           

open Set Topology

theorem _root_.P2M_Sol_91cffb01ef8843d8b681ea6c32baf3da.solution (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n) :
    AnalyticOnNhd ℂ (fun t : ℂ => (t ^ m, t ^ n)) univ ∧
      IsClosedEmbedding (fun t : ℂ => (t ^ m, t ^ n)) ∧
      range (fun t : ℂ => (t ^ m, t ^ n)) =
        {p : ℂ × ℂ | p.1 ^ n = p.2 ^ m} ∧
      ∃ e : ℂ ≃ₜ {p : ℂ × ℂ | p.1 ^ n = p.2 ^ m},
        ∀ t, (e t).val = (t ^ m, t ^ n) := by
  let γ : ℂ → ℂ × ℂ := fun t => (t ^ m, t ^ n)
  have ha : AnalyticOnNhd ℂ γ univ := by
    intro t _
    exact (analyticAt_id.pow m).prod (analyticAt_id.pow n)
  have hc : Continuous γ := continuousOn_univ.mp ha.continuousOn
  have hinj : Function.Injective γ := by
    intro s t h
    have hsm : s ^ m = t ^ m := congrArg Prod.fst h
    have hsn : s ^ n = t ^ n := congrArg Prod.snd h
    by_cases ht : t = 0
    · rw [ht, zero_pow hm.ne'] at hsm
      exact (eq_zero_of_pow_eq_zero hsm).trans ht.symm
    · have hm' : (s / t) ^ m = 1 := by rw [div_pow, hsm, div_self (pow_ne_zero _ ht)]
      have hn' : (s / t) ^ n = 1 := by rw [div_pow, hsn, div_self (pow_ne_zero _ ht)]
      exact (div_eq_one_iff_eq ht).mp ((pow_eq_one_iff_of_coprime hcop).mp ⟨hm', hn'⟩)
  have hproper : IsProperMap γ := by
    apply isProperMap_of_comp_of_t2 hc continuous_fst
    have hh := (Polynomial.X ^ m : Polynomial ℂ).isProperMap_eval
      (by simpa using hm : 0 < (Polynomial.X ^ m : Polynomial ℂ).degree)
    simpa only [γ, Function.comp_def, Polynomial.eval_pow, Polynomial.eval_X] using hh
  have hemb : IsClosedEmbedding γ :=
    IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
      ⟨hc, hinj, hproper.isClosedMap⟩
  have hrange : range γ = {p : ℂ × ℂ | p.1 ^ n = p.2 ^ m} := by
    ext p
    constructor
    · rintro ⟨t, rfl⟩
      change (t ^ m) ^ n = (t ^ n) ^ m
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    · intro hp
      obtain ⟨t, ht₁, ht₂⟩ := (pow_eq_pow_iff_of_coprime hcop.symm).mp hp
      exact ⟨t, Prod.ext ht₁.symm ht₂.symm⟩
  refine ⟨ha, hemb, hrange, ?_⟩
  exact ⟨hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange), fun _ => rfl⟩

