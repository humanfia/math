import Submission.P2M.Context_46f00c2f5ebf4a4c9c02f7b0cabaffd0
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic
import Submission.Theorems.Thm_Geometry_Equichordal_entire_nonvanishing_meromorphic_at_infinity_constant
import Submission.Theorems.Thm_Geometry_Equichordal_meromorphic_divisor_finite_of_meromorphic_at_infinity
                                                      
                                         
                     
                                                                                             
                                                                                              

open Filter Topology Set Function
open Geometry.Equichordal

set_option backward.isDefEq.respectTransparency false

theorem _root_.P2M_Sol_6546e2edb2c74cfeb24d0579f416ead4.solution (f : ℂ → ℂ) (hf : Meromorphic f)
    (hinf : MeromorphicAt (fun z => f z⁻¹) 0)
    (hne : ∃ a : ℂ, meromorphicOrderAt f a ≠ ⊤) :
    ∃ (S : Finset ℂ) (d : ℂ → ℤ) (c : ℂ), c ≠ 0 ∧
      (∀ a, d a = (MeromorphicOn.divisor f univ) a) ∧
      (∀ a, d a ≠ 0 ↔ a ∈ S) ∧
      f =ᶠ[cofinite] (fun z => c * ∏ a ∈ S, (z - a) ^ d a) := by
  classical
  let D := MeromorphicOn.divisor f univ
  have hD : D.support.Finite :=
    meromorphic_divisor_finite_of_meromorphic_at_infinity f hf hinf
  have hord : ∀ u : (univ : Set ℂ), meromorphicOrderAt f u ≠ ⊤ := by
    apply (hf.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall
      isConnected_univ).mp
    obtain ⟨a, ha⟩ := hne
    exact ⟨⟨a, trivial⟩, ha⟩
  obtain ⟨g, hga, hgzero, heq⟩ := hf.meromorphicOn.extract_zeros_poles hord hD
  let φ : ℂ → ℂ := ∏ᶠ a, (· - a) ^ D a
  have hφeq : φ = fun z => ∏ a ∈ hD.toFinset, (z - a) ^ D a := by
    dsimp only [φ]
    rw [finprod_eq_prod_of_mulSupport_subset (s := hD.toFinset)]
    · ext z
      simp only [Finset.prod_apply, Pi.pow_apply]
    · simpa only [FactorizedRational.mulSupport, Set.Finite.coe_toFinset]
        using (Subset.rfl : D.support ⊆ D.support)
  have hφinf : MeromorphicAt (fun z => φ z⁻¹) 0 := by
    simp only [hφeq]
    apply MeromorphicAt.fun_prod
    intro a ha
    exact ((MeromorphicAt.id 0).inv.sub (MeromorphicAt.const a 0)).zpow (D a)
  have heqgerm (z : ℂ) : f =ᶠ[𝓝[≠] z] (fun w => φ w * g w) := by
    have h := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp heq) z (mem_univ z)
    simpa only [compl_univ, union_empty, Pi.smul_apply', smul_eq_mul,
      Filter.EventuallyEq, Filter.Eventually, φ, D] using h
  have hnear : ∀ᶠ z in Bornology.cobounded ℂ,
      f z = φ z * g z ∧ φ z ≠ 0 := by
    have havoid : ∀ᶠ z in Bornology.cobounded ℂ, z ∉ D.support := by
      change D.supportᶜ ∈ Bornology.cobounded ℂ
      rw [Metric.cobounded_eq_cocompact]
      exact hD.isCompact.compl_mem_cocompact
    filter_upwards [havoid,
      tendsto_inv₀_cobounded'.eventually hinf.eventually_analyticAt,
      tendsto_inv₀_cobounded'.eventually self_mem_nhdsWithin] with z hz haz hzne
    have hDz : D z = 0 := notMem_support.mp hz
    have hφa : AnalyticAt ℂ φ z := FactorizedRational.analyticAt (by rw [hDz])
    have hfa : AnalyticAt ℂ f z := by
      have hz0 : z ≠ 0 := by simpa using hzne
      have h := haz.comp (analyticAt_id.inv hz0)
      simpa only [Function.comp_def, inv_inv] using h
    refine ⟨?_, FactorizedRational.ne_zero hDz⟩
    exact (hfa.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (hφa.mul (hga z trivial)).continuousAt).mp (heqgerm z) |>.eq_of_nhds
  have hginf : MeromorphicAt (fun z => g z⁻¹) 0 := by
    apply (hinf.div hφinf).congr
    filter_upwards [tendsto_inv₀_nhdsNE_zero.eventually hnear] with z hz
    exact (div_eq_iff hz.2).mpr (by simpa only [mul_comm] using hz.1)
  obtain ⟨c, hc, hgc⟩ := entire_nonvanishing_meromorphic_at_infinity_constant g
    (fun z => (hga z trivial).differentiableAt) (fun z => hgzero ⟨z, trivial⟩) hginf
  refine ⟨hD.toFinset, D, c, hc, fun _ => rfl, ?_, ?_⟩
  · intro a
    simp only [Set.Finite.mem_toFinset, Function.mem_support]
  · have hevent : f =ᶠ[Bornology.cobounded ℂ] (fun z => c * φ z) := by
      filter_upwards [hnear] with z hz
      simpa only [hgc, mul_comm] using hz.1
    have hcod : f =ᶠ[codiscrete ℂ] (fun z => c * φ z) := by
      filter_upwards [heq] with z hz
      simpa only [Pi.smul_apply', smul_eq_mul, hgc, mul_comm] using hz
    have hclosed : IsClosed {z | f z ≠ c * φ z} := by
      exact (mem_codiscrete'.mp hcod).1.isClosed_compl
    have hdiscrete : IsDiscrete {z | f z ≠ c * φ z} := by
      exact (mem_codiscrete'.mp hcod).2
    have hbounded : Bornology.IsBounded {z | f z ≠ c * φ z} := by
      change ∀ᶠ z in Bornology.cobounded ℂ, ¬ f z ≠ c * φ z
      filter_upwards [hevent] with z hz
      exact not_not.mpr hz
    have hfinite := (Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨hclosed, hbounded⟩).finite hdiscrete
    change ∀ᶠ z in cofinite, f z = c * ∏ a ∈ hD.toFinset, (z - a) ^ D a
    rw [Filter.eventually_cofinite] 
    simpa only [hφeq] using hfinite

