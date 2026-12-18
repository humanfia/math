import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordChart
import Submission.Lib.CliffordProfile
import Submission.Lib.CliffordReturn
import Submission.Lib.CliffordGauge
import Submission.Obl.Clifford__continueProfile.Compact
import Submission.Obl.Clifford__interiorJetBounds
import Submission.Obl.Clifford__collarJetBounds
import Submission.Obl.Clifford__localGraphStep

/-! # Continuation of transverse profiles via compactness of signed graph variations -/

open Filter Set
open Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Obl.Clifford__continueProfile

theorem Submission.Clifford.continueProfile : ∀ H : Submission.Lib.CliffordProfile.Profile, Submission.Lib.CliffordProfile.Admissible H → Submission.Lib.CliffordReturn.Transverse H → Submission.Lib.CliffordProfile.Solves 0 H → Submission.Lib.CliffordReturn.Nondegenerate H → ∃ (P : ℕ → Submission.Lib.CliffordProfile.Profile) (N : ℕ), 2 ≤ N ∧ (∀ k ≥ N, Submission.Lib.CliffordProfile.Admissible (P k) ∧ Submission.Lib.CliffordReturn.Transverse (P k) ∧ Submission.Lib.CliffordProfile.Solves (Submission.Lib.CliffordProfile.scale k) (P k)) ∧ Submission.Lib.CliffordChart.SliceConvergence P H := by
  intro H h ht hs hn
  -- Choose the tube and tail before taking any derivative bounds.
  obtain ⟨δ, hint, hend, hstep⟩ := ((Submission.Clifford.interiorJetBounds H h ht hs).and
    ((Submission.Clifford.collarJetBounds H h ht hs).and
      (Submission.Clifford.localGraphStep H h ht hs))).exists
  obtain ⟨N, hi, hc⟩ := (hint.and hend).exists
  obtain ⟨B, i, j, m, A, K, ha, hk, h0, hb, cover⟩ :=
    compactGraphs H δ (samples H δ N) (fun _ hv => hv.1) (hc hi)
  let W := K ∩ {a | ¬ StrictBall (A a)}
  have hw : IsCompact W := compact_edge ha hk
  refine continuation_of_local_step h ht hs hn ha hk hw h0 (fun a h₁ => (hb a h₁).1)
    (fun b h₂ => ⟨(hb b h₂.1).1,edge_moves (hb b h₂.1) h₂.2⟩) ?_
  filter_upwards [hstep, eventually_ge_atTop N] with k hl hN
  let e := Real.sqrt (scale k)
  intro t h₁ a h₂ hy hne hdet
  have strict : StrictBall (A a) := of_not_not (fun he => hne ⟨h₂,he⟩)
  -- Any undetected edge direction has a representative in W.
  have test : ∀ V : Profile, InBall H δ V → ¬ StrictBall V →
      Detected H (e^2) t (H + e • A a) V := by
    intro V hv hn'
    by_contra bad
    have mem : V ∈ samples H δ N :=
      ⟨hv,k,hN,t,h₁,Or.inr ⟨hn',A a,hb a h₂,hy,bad⟩⟩
    obtain ⟨b,hb',heq⟩ := cover V mem
    have eq : EqOn V (A b) domain := heq.mono inter_subset_left
    have vb := (hb b hb').1
    have bw : b ∈ W := ⟨hb',fun hm => hn' (strict_congr vb hv.1 eq.symm hm)⟩
    exact bad (detected_congr
      (variation_add_smul (variation_admissible h) (hb a h₂).1 e) vb hv.1 eq.symm (hdet b bw))
  -- Each nearby solution is also covered, including its jets at s = 0.
  filter_upwards [hl e rfl t h₁ (A a) (hb a h₂) hy strict test] with r hr hrt
  obtain ⟨V,hv,hv'⟩ := hr hrt
  obtain ⟨b,hb',heq⟩ := cover V ⟨hv,k,hN,r,hrt,Or.inl hv'⟩
  have vh := variation_admissible h
  exact ⟨b,hb',path_congr (variation_add_smul vh hv.1 e)
    (variation_add_smul vh (hb b hb').1 e) (add_eq (heq.mono inter_subset_left) H e) hv'⟩
