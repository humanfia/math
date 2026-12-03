-- Adapted from this LOT tree, obligation o060, session x0568, commit d286eaef7fc8a792cb438b28444aef30f52fd5f2
-- Source: Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/Direct/RetainedEarlierMetadata.lean
-- Earlier attributions retained; existing owned canonical-score/refinement and
-- reference-cap modules are imported in place of duplicated local lemmas.

import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.Fixed.AssignedRootTest
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.Fixed.EarlierCoverMetadata

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.Fixed

open scoped BigOperators Classical
open Submission.Obl.br3_packet_preliminary_rate
open Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

/-- The actual retained earlier endpoint law, using the SAME assigned cap
family as the numerical marks made before the winner. It exposes both the
uniform retained row law and the exact parent cap's frame and depths. -/
theorem retained_earlier_endpoint_of_fixed_family {Key : Type*}
    (S : PacketSystem) (he : 0 < S.ε) (hℓ : 0 < S.ℓ)
    (r Cr b₀ : ℝ) (V X : E2) (Vi Xi : Fin S.m → E2)
    (ht : S.t = r) (hc : ∀ i, S.c i = Cr) (hCr : Cr ∈ Set.Icc (0 : ℝ) 1)
    (hV : ∀ i, S.W i = localVelocity (S.ε ^ b₀) V (Vi i))
    (hX : ∀ i, S.Y i = localVelocity (S.ε ^ r * S.ε ^ b₀) X (Xi i))
    (hb₀ : 0 ≤ b₀) {C : ℝ} (hC : 0 < C) (co : Fin S.m → ℂ)
    (hco : ∀ i, co i = (C : ℂ) * S.pairing i S.input)
    {γ ξ g mk : ℝ} (pop whole ret : Finset (Fin S.m))
    (hwhole : whole ⊆ pop) (hret : ret ⊆ whole) (hne : ret.Nonempty)
    (E : Fin S.m → Key) {k : ℕ} (κ : Fin k → Key) (hinj : Function.Injective κ)
    (hcov : ∀ T ∈ whole, ∃ j, κ j = E T)
    (U : Fin k → E2 →ₗᵢ[ℝ] E2) (z w : Fin k → E2) (b a : Fin k → ℝ)
    (hshape : ∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ (S.HP - r - 2 * b₀) / 2)
    (hgeom : ∀ T ∈ whole, ∀ j, E T = κ j →
      InRect (U j) (z j) (S.ε ^ b j) (S.ε ^ a j) (Vi T) ∧
      InRect (U j) (w j) (S.ε ^ b j) (S.ε ^ a j) (Xi T))
    (weight : Key → ℝ) (hweight : ∀ j, apWeight γ (b j) (a j) = weight (κ j))
    (hfib : ∀ T ∈ whole, pop.filter (fun y => E y = E T) ⊆ whole ∧
      g - ξ - weight (E T) < Real.log ((pop.filter (fun y => E y = E T)).card : ℝ) / S.ℓ)
    (hmk : 0 < mk) (hmass : ∀ T ∈ ret, mk * Real.exp (-(ξ * S.ℓ)) < ‖co T‖ ^ 2) :
    ∃ (N : ℕ) (p : Fin S.m → Fin N → ℝ) (A : Fin N → Aperture)
      (parent : Fin N → Fin k),
      (∀ T, (∑ j, p T j) = if T ∈ ret then 1 / (ret.card : ℝ) else 0) ∧
      S.EndpointLaw p A ∧
      (∀ j, (A j).U = U (parent j) ∧ (A j).b = b₀ + b (parent j) ∧
        (A j).a = b₀ + a (parent j)) ∧
      (∀ T j, 0 < p T j → T ∈ ret ∧ E T = κ (parent j)) ∧
      Real.log (whole.card : ℝ) + (3 / 2) * Real.log mk + (1 / 2) * g * S.ℓ -
        (3 / 2) * Real.log ((whole.card : ℝ) / ret.card) + b₀ * S.ℓ ≤
          S.scoreNat γ p A + 2 * ξ * S.ℓ + 3 * Real.log C + (1 / 2 : ℝ) * Real.log 4 := by
  obtain ⟨hq, hqsum, hshape', hassign, hsupp, hrow, hscore⟩ := retained_assigned_root_query
    hℓ pop whole ret hwhole hret hne E κ hinj hcov U z w b a hshape hgeom
      weight hweight hfib hmk hmass
  obtain ⟨N, p, A, parent, hrows, hlaw, hmeta, hpos, hcompare⟩ :=
    canonical_root_earlier_metadata S he r Cr b₀ V X Vi Xi ht hc hCr hV hX hb₀ hC co hco
      (keyTable ret E κ) γ U z w b a hq hqsum hshape' hsupp
  refine ⟨N, p, A, parent, ?_, hlaw, hmeta, ?_, ?_⟩
  · intro T
    rw [hrows, hrow]
  · intro T j hTj
    exact hassign T (parent j) (hpos T j hTj)
  · linarith only [hscore, hcompare]

/-- The completed assignment interface: `cap` may, for example, be a
table on `Option (Fin k)` fixed before numerical marking. Every positive
earlier query has the EXACT frame and shifted depths of its atom's cap. -/
theorem retained_earlier_endpoint_of_assignment {Key : Type*} [Fintype Key]
    (S : PacketSystem) (he : 0 < S.ε) (hℓ : 0 < S.ℓ)
    (r Cr b₀ : ℝ) (V X : E2) (Vi Xi : Fin S.m → E2)
    (ht : S.t = r) (hc : ∀ i, S.c i = Cr) (hCr : Cr ∈ Set.Icc (0 : ℝ) 1)
    (hV : ∀ i, S.W i = localVelocity (S.ε ^ b₀) V (Vi i))
    (hX : ∀ i, S.Y i = localVelocity (S.ε ^ r * S.ε ^ b₀) X (Xi i))
    (hb₀ : 0 ≤ b₀) {C : ℝ} (hC : 0 < C) (co : Fin S.m → ℂ)
    (hco : ∀ i, co i = (C : ℂ) * S.pairing i S.input)
    {γ ξ g mk : ℝ} (pop whole ret : Finset (Fin S.m))
    (hwhole : whole ⊆ pop) (hret : ret ⊆ whole) (hne : ret.Nonempty)
    (assign : Fin S.m → Key) (cap : Key → Aperture)
    (hshape : ∀ j, 0 ≤ (cap j).b ∧ (cap j).b ≤ (cap j).a ∧
      (cap j).a ≤ (S.HP - r - 2 * b₀) / 2)
    (hgeom : ∀ T ∈ whole,
      InRect (cap (assign T)).U (cap (assign T)).z
        (S.ε ^ (cap (assign T)).b) (S.ε ^ (cap (assign T)).a) (Vi T) ∧
      InRect (cap (assign T)).U (cap (assign T)).w
        (S.ε ^ (cap (assign T)).b) (S.ε ^ (cap (assign T)).a) (Xi T))
    (hfib : ∀ T ∈ whole, pop.filter (fun y => assign y = assign T) ⊆ whole ∧
      g - ξ - apWeight γ (cap (assign T)).b (cap (assign T)).a <
        Real.log ((pop.filter (fun y => assign y = assign T)).card : ℝ) / S.ℓ)
    (hmk : 0 < mk) (hmass : ∀ T ∈ ret, mk * Real.exp (-(ξ * S.ℓ)) < ‖co T‖ ^ 2) :
    ∃ (N : ℕ) (p : Fin S.m → Fin N → ℝ) (A : Fin N → Aperture),
      (∀ T, (∑ j, p T j) = if T ∈ ret then 1 / (ret.card : ℝ) else 0) ∧
      S.EndpointLaw p A ∧
      (∀ T j, 0 < p T j → T ∈ ret ∧
        (A j).U = (cap (assign T)).U ∧ (A j).b = b₀ + (cap (assign T)).b ∧
        (A j).a = b₀ + (cap (assign T)).a) ∧
      Real.log (whole.card : ℝ) + (3 / 2) * Real.log mk + (1 / 2) * g * S.ℓ -
        (3 / 2) * Real.log ((whole.card : ℝ) / ret.card) + b₀ * S.ℓ ≤
          S.scoreNat γ p A + 2 * ξ * S.ℓ + 3 * Real.log C + (1 / 2 : ℝ) * Real.log 4 := by
  classical
  let e := Fintype.equivFin Key
  let κ := e.symm
  have hcov : ∀ T ∈ whole, ∃ j, κ j = assign T := by
    intro T _
    exact ⟨e (assign T), e.symm_apply_apply (assign T)⟩
  have hgeom' : ∀ T ∈ whole, ∀ j, assign T = κ j →
      InRect (cap (κ j)).U (cap (κ j)).z (S.ε ^ (cap (κ j)).b) (S.ε ^ (cap (κ j)).a) (Vi T) ∧
      InRect (cap (κ j)).U (cap (κ j)).w (S.ε ^ (cap (κ j)).b) (S.ε ^ (cap (κ j)).a) (Xi T) := by
    intro T hT j hassign
    simpa only [hassign] using hgeom T hT
  obtain ⟨N, p, A, parent, hrow, hlaw, hmeta, hassign, hscore⟩ :=
    retained_earlier_endpoint_of_fixed_family S he hℓ r Cr b₀ V X Vi Xi ht hc hCr hV hX hb₀
      hC co hco pop whole ret hwhole hret hne assign κ e.symm.injective hcov
      (fun j => (cap (κ j)).U) (fun j => (cap (κ j)).z) (fun j => (cap (κ j)).w)
      (fun j => (cap (κ j)).b) (fun j => (cap (κ j)).a) (fun j => hshape (κ j)) hgeom'
      (fun key => apWeight γ (cap key).b (cap key).a) (fun _ => rfl) hfib hmk hmass
  refine ⟨N, p, A, hrow, hlaw, ?_, hscore⟩
  intro T j hTj
  obtain ⟨hT, hkey⟩ := hassign T j hTj
  refine ⟨hT, ?_⟩
  rw [hkey]
  exact hmeta j

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.Fixed
