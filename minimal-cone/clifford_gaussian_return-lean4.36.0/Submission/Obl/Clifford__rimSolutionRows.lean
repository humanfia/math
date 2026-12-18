import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordGauge
import Submission.Lib.CliffordProfile
import Submission.Lib.CliffordRim
import Submission.Lib.CliffordRimJets
import Submission.Obl.Clifford__rimSolutionRows.Principal

open Filter Set
open scoped Topology ContDiff
open Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordRim Submission.Lib.CliffordRimJets
open Submission.Obl.Clifford__rimDirectionRows.Direction
open Submission.Obl.Clifford__rimSolutionRows

/-!
# `Submission.Clifford.rimSolutionRows`

Choose the compact range for the scaled and zero first jets before the
order of differentiation. Then apply the word estimates to the finitely
many rows of the chosen order and all lower orders.
-/

theorem Submission.Clifford.rimSolutionRows :
    ∀ o : Submission.Lib.CliffordGauge.Point, o.2 = 0 →
    ∀ L : Submission.Lib.CliffordRim.Law,
    Submission.Lib.CliffordRim.Regular L o → ∀ M : ℝ,
    ∃ U ∈ nhds (o,(0:ℝ)), ∀ n : ℕ, 4 ≤ n → ∀ K : ℝ,
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ p : Submission.Lib.CliffordGauge.Point, ∀ e : ℝ, (p,e) ∈ U →
    0 ≤ p.2 → 0 < e → ∀ t ∈ Set.Icc (0:ℝ) 1,
    ∀ V : Submission.Lib.CliffordProfile.Profile,
    (∀ᶠ y in nhds p, ContDiffAt ℝ (↑(⊤ : ENat) : WithTop ENat) V y) →
    Submission.Lib.CliffordRimJets.Size 3 V p M →
    Submission.Lib.CliffordRimJets.Size (n-1) V p K →
    (∀ᶠ y in nhdsWithin p {z : Submission.Lib.CliffordGauge.Point | 0 ≤ z.2},
      Submission.Lib.CliffordRim.Law.eval L (e^2) t (e • V) y = 0) →
    Submission.Lib.CliffordRimJets.Remainder L (e^2) t (e • V) V p n C := by
  intro o _ L h M
  obtain ⟨S,hS,hpatch,hU⟩ := compact_near h M
  have hbase : Tendsto (fun z : Point × ℝ => (z.1,(0:ℝ))) (𝓝 (o,(0:ℝ))) (𝓝 (o,(0:ℝ))) :=
    (continuous_fst.prodMk continuous_const).tendsto _
  have hz : ∀ᶠ z in 𝓝 (o,(0:ℝ)), ∀ᶠ y in 𝓝 z.1,
      0 ≤ y.2 → ∀ t ∈ Icc (0:ℝ) 1, L.lower (y,0,t,0) = 0 :=
    (continuous_fst.tendsto _).eventually (eventually_eventually_nhds.mpr h.zero)
  obtain ⟨U,hU',hu⟩ := eventually_iff_exists_mem.mp
    (hU.and ((hbase.eventually hU).and hz))
  refine ⟨U,hU',?_⟩
  intro n hn K
  let R : Region := {
    L := L
    S := Prod.fst '' S
    compact := hS.image continuous_fst
    regular := by
      rintro _ ⟨x,hx,rfl⟩
      exact hpatch _ hx
    n := n
    hn := hn
    K := K }
  obtain ⟨C,hC,hc⟩ := Bd.uniform (List.finite_length_le Index n)
    (fun s : Trial R => s.one) (fun w hw => row_bd (R := R) w hw)
  refine ⟨C,hC,?_⟩
  intro p e hpe hp he t ht V hv hm hk hsol B hB hb w hw
  obtain ⟨⟨he',h₁⟩,⟨_,h₂⟩,h₃⟩ := hu (p,e) hpe
  have hzero : ∀ᶠ y in 𝓝[side] p, L.lower (args 0 t V y) = 0 := by
    filter_upwards [self_mem_nhdsWithin, h₃.filter_mono nhdsWithin_le_nhds] with y hy h₀
    simp only [args,jet,zero_pow (show 2 ≠ 0 by decide),zero_smul,fderiv_zero,Pi.zero_apply]
    exact h₀ hy t ht
  let s : Trial R := ⟨p,e,t,V,B,hp,he,he',hv,hk,hB,hb,
    ⟨_,h₁ t ht V hv.self_of_nhds hm,rfl⟩,⟨_,h₂ t ht V hv.self_of_nhds hm,rfl⟩,hsol,hzero⟩
  exact hc w hw s
