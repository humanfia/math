import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordAngular
import Submission.Lib.CliffordPolynomial
import Submission.Lib.CliffordProfile
import Submission.Obl.Clifford__angularPerturbation.Representation
import Submission.Obl.Clifford__localGraphStep
import Submission.Obl.Clifford__interiorJetBounds
import Submission.Obl.Clifford__collarJetBounds
import Submission.Obl.Clifford__angularPerturbation.Strong
import Submission.Obl.Clifford__angularPerturbation.Transfer

/-! # Angular perturbations from continuation on the closed section

The uniform continuation estimates apply to the signed profile. After
descent through both block lengths, the implicit equation recovers smooth
heights with uniform bounds. The cubic factor law transfers the profile
equation to their zeros, including those on the degenerate face.
-/

open Filter Set CliffordGaussianReturn
open Submission.Lib Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordStrip (Regular Signed strip)
open Submission.Lib.CliffordAngularCenter (defect)
open Submission.Lib.CliffordGauge
open scoped ContDiff Topology
set_option autoImplicit false

namespace Submission.Obl.Clifford__angularPerturbation

theorem constant_bounds {V : Profile} (hv : Variation V) :
    JetBounds (range (fun _ : ℕ => V)) 0 := by
  intro j
  have hc : ContinuousOn (iteratedFDeriv ℝ j V) unitSection := by
    intro p hp
    have h := hv.1.contDiffAt (isOpen_compl_singleton.mem_nhds (Submission.Obl.Clifford__continueProfile.section_ne hp))
    exact (h.continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  obtain ⟨C,hC⟩ :=
    Submission.Obl.Clifford__continueProfile.compact_section.exists_bound_of_continuousOn hc
  refine ⟨C,?_⟩
  rintro _ ⟨k,rfl⟩ p hp _
  exact hC p hp

theorem small_derivative {B : ℕ → ℝ × ℝ × ℝ → ℝ}
    (hb : ∀ j : ℕ, ∃ C : ℝ, ∀ k p, ‖iteratedFDeriv ℝ j (B k) p‖ ≤ C) :
    ∀ᶠ k in atTop, ∀ p, |Real.sqrt (scale k)| * ‖iteratedFDeriv ℝ 1 (B k) p‖ < 1 := by
  obtain ⟨C,hC⟩ := hb 1
  have ht : Tendsto (fun k => |Real.sqrt (scale k)| * C) atTop (𝓝 0) := by
    simpa using! CliffordMean.scale_limit.sqrt.abs.mul_const C
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with k hk p
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hC k p) (abs_nonneg _)) hk

end Submission.Obl.Clifford__angularPerturbation

open Submission.Obl.Clifford__angularPerturbation

theorem Submission.Clifford.angularPerturbation : ∀ G : Submission.Lib.CliffordAngular.Angular.Function2, ((ContDiff ℝ ((⊤ : ENat) : WithTop ENat) G ∧ (∀ r t : ℝ, G (r,-t) = -G (r,t))) ∧ (0 < Submission.Lib.CliffordAngular.Angular.dt G (0,0) ∧ ∀ r t : ℝ, 0 < r → r ≤ 1 → |G (r,t)| ≤ r - t^2 → 0 < Submission.Lib.CliffordAngular.Angular.gram (Submission.Lib.CliffordAngular.Angular.dt G (r,t)) r t (G (r,t))) ∧ (∀ r t : ℝ, r ≤ 1 → |G (r,t)| ≤ r - t^2 → Submission.Lib.CliffordAngular.Angular.value 0 (Submission.Lib.CliffordAngular.Angular.jet G (r,t)) r t (G (r,t)) = 0)) → (∀ U : Submission.Lib.CliffordAngular.Angular.Function2, (ContDiff ℝ ((⊤ : ENat) : WithTop ENat) U ∧ (∀ r t : ℝ, U (r,-t) = -U (r,t))) → (∀ r t : ℝ, r ≤ 1 → |G (r,t)| ≤ r - t^2 → deriv (fun a : ℝ => Submission.Lib.CliffordAngular.Angular.value 0 (Submission.Lib.CliffordAngular.Angular.jet (G + a • U) (r,t)) r t ((G + a • U) (r,t))) 0 = 0) → ∀ r t : ℝ, r ≤ 1 → |G (r,t)| ≤ r - t^2 → U (r,t) = 0) → ∃ A : ℕ → Submission.Lib.CliffordAngular.Angular.Function2, (∀ k : ℕ, (ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (A k) ∧ (∀ r t : ℝ, (A k) (r,-t) = -(A k) (r,t)))) ∧ (∀ j : ℕ, j ≤ 1 → TendstoUniformlyOn (fun k => iteratedFDeriv ℝ j (A k)) (iteratedFDeriv ℝ j G) Filter.atTop {z : ℝ × ℝ | z.2^2 ≤ z.1 ∧ z.1 ≤ 2}) ∧ (∀ j : ℕ, j ≤ 3 → ∃ L : ℝ, ∀ k : ℕ, ∀ r t : ℝ, t^2 ≤ r → r ≤ 4 → ‖iteratedFDeriv ℝ j (A k) (r,t)‖ ≤ L) ∧ (∀ i j : ℕ, ∃ L : ℝ, ∀ k : ℕ, ∀ r t : ℝ, t^2 ≤ r → r ≤ 1 - Submission.Lib.CliffordPolynomial.error i → ‖iteratedFDeriv ℝ j (A k) (r,t)‖ ≤ L) ∧ (∀ᶠ k in Filter.atTop, (∀ r t : ℝ, r ≤ 1 → |(A k) (r,t)| ≤ r - t^2 → Submission.Lib.CliffordAngular.Angular.value (Submission.Lib.CliffordProfile.scale k) (Submission.Lib.CliffordAngular.Angular.jet (A k) (r,t)) r t ((A k) (r,t)) = 0)) := by
  intro G hG hker
  have hg : Regular G :=
    ⟨⟨hG.1.1,hG.1.2⟩,hG.2.1.1,fun z hz hp => hG.2.1.2 z.1 z.2 hp hz.1 hz.2⟩
  have he : ∀ z ∈ strip G, defect 0 G z = 0 :=
    fun z hz => hG.2.2 z.1 z.2 hz.1 hz.2
  have hn : ∀ U : Function2, Signed U →
      (∀ z ∈ strip G, deriv (fun a : ℝ => defect 0 (G + a • U) z) 0 = 0) →
      ∀ z ∈ strip G, U z = 0 := by
    intro U hu hd z hz
    exact hker U ⟨hu.smooth,hu.odd⟩ (fun r t hr ht => hd (r,t) ⟨hr,ht⟩)
      z.1 z.2 hz.1 hz.2
  let H := CliffordGraph.profile (CliffordAngularProfile.change G)
  -- Use the constant sequence to descend an arbitrary signed variation.
  have hh : Admissible H ∧ Transverse H ∧ Solves 0 H ∧ Nondegenerate H := by
    apply CliffordAngularProfile.solution hg he hn
    intro V hv
    obtain ⟨B,hs,ho,_,hb⟩ := Representation.family (fun _ => hv) (constant_bounds hv)
    exact ⟨B 0,hs 0,ho 0,hb 0⟩
  obtain ⟨ha,ht,hs,hnd⟩ := hh
  obtain ⟨V,hv,hj,hsol,_⟩ := Strong.strongContinuation H ha ht hs hnd
    (Submission.Clifford.interiorJetBounds H ha ht hs)
    (Submission.Clifford.collarJetBounds H ha ht hs)
    (Submission.Clifford.localGraphStep H ha ht hs)
  obtain ⟨B,hb,ho,hbound,hval⟩ := Representation.family hv hj
  obtain ⟨A,hA,hconv,hfull,hint,hfix⟩ := CliffordImplicit.recover G hg.toSigned B hb ho hbound
  refine ⟨A,hA,hconv,hfull,hint,?_⟩
  filter_upwards [hsol,hfix,small_derivative hbound] with k hk hfixk hsmall
  exact Transfer.transfer G (A k) (V k) (B k) (Real.sqrt (scale k)) (scale k)
    hg.smooth (hA k).1 (hv k) (hb k) (hval k) hsmall hfixk hk.2.2
