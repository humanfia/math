-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/FiniteCut/RootClassEarlier.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o133, session x0474, branch x0474,
commit 270e36b1bcdeda3392531c0a2273622a918162ae, file Submission/Obl/br3_critical_rate_exclusion_of_normal_strip_l2/RootClassEarlier.lean.
Earlier source attributions are preserved. Shared coordinate lemmas are
imported through aliases, and all packet systems are the accepted o110 type.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.RootClassTest
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.RetainedClassTest
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.EarlierComparison

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

open scoped BigOperators

/-- The actual earlier endpoint law of a greedy whole cap class. Its row
marginal is uniform on that class, so its localizer can subsequently be
mixed using the current localizer marginal. -/
theorem exists_class_earlier_endpoint (S : PacketSystem)
    (he : 0 < S.ε) (hℓ : 0 < (PacketSystem.ℓ S))
    (r Cr b₀ : ℝ) (V X : E2) (Vi Xi : Fin S.m → E2)
    (ht : S.t = r) (hc : ∀ i, S.c i = Cr) (hCr : Cr ∈ Set.Icc (0 : ℝ) 1)
    (hV : ∀ i, S.W i = localVelocity (S.ε ^ b₀) V (Vi i))
    (hX : ∀ i, S.Y i = localVelocity (S.ε ^ r * S.ε ^ b₀) X (Xi i))
    (hb₀ : 0 ≤ b₀) (hH : 0 ≤ ((PacketSystem.HP S) - r - 2 * b₀) / 2)
    {C : ℝ} (hC : 0 < C) (co : Fin S.m → ℂ)
    (hco : ∀ i, co i = (C : ℂ) * (PacketSystem.pairing S) i (PacketSystem.input S))
    {γ ξ g mk : ℝ} (hξ : 0 < ξ)
    (pop cls : Finset (Fin S.m)) (hcls : cls ⊆ pop) (hne : cls.Nonempty)
    (E : Fin S.m → CapKey S.m)
    (hE : ∀ T ∈ cls,
      E T ∈ meshMenu Vi Xi pop S.ε ξ (((PacketSystem.HP S) - r - 2 * b₀) / 2) ∧ T ∈ (E T).1)
    (hfib : ∀ T ∈ cls, pop.filter (fun y => E y = E T) ⊆ cls ∧
      g - ξ - keyWeight γ ξ (E T) <
        Real.log ((pop.filter (fun y => E y = E T)).card : ℝ) / (PacketSystem.ℓ S))
    (hmk : 0 < mk) (hmass : ∀ T ∈ cls, mk * Real.exp (-(ξ * (PacketSystem.ℓ S))) < ‖co T‖ ^ 2) :
    ∃ (N : ℕ) (p : Fin S.m → Fin N → ℝ) (D : Fin N → Aperture),
      (∀ T, (∑ j, p T j) = if T ∈ cls then 1 / (cls.card : ℝ) else 0) ∧
      (PacketSystem.EndpointLaw S) p D ∧
      Real.log (cls.card : ℝ) + (3 / 2) * Real.log mk + (1 / 2) * g * (PacketSystem.ℓ S) +
        b₀ * (PacketSystem.ℓ S) ≤ (PacketSystem.scoreNat S) γ p D + 2 * ξ * (PacketSystem.ℓ S) + 3 * Real.log C +
          (1 / 2 : ℝ) * Real.log 4 := by
  obtain ⟨k, q, U, z, w, b, a, hq, hqsum, hshape, hsupp, hrow, hscore⟩ :=
    exists_class_root_test hℓ hH hξ pop cls hcls hne E hE hfib hmk hmass
  obtain ⟨N, p, D, hrows, hlaw, hcompare⟩ :=
    canonical_root_le_earlier_endpoint S he r Cr b₀ V X Vi Xi ht hc hCr hV hX hb₀
      hC co hco q γ U z w b a hq hqsum hshape hsupp
  refine ⟨N, p, D, ?_, hlaw, ?_⟩
  · intro T
    rw [hrows, hrow]
  · linarith


/-- The actual earlier endpoint law on an arbitrary retained subset of
a greedy class. Its row marginal is uniform on that retained set, and the
loss is the full logarithmic retention cost, without a fiberwise floor. -/
theorem exists_retained_class_earlier_endpoint (S : PacketSystem)
    (he : 0 < S.ε) (hℓ : 0 < (PacketSystem.ℓ S))
    (r Cr b₀ : ℝ) (V X : E2) (Vi Xi : Fin S.m → E2)
    (ht : S.t = r) (hc : ∀ i, S.c i = Cr) (hCr : Cr ∈ Set.Icc (0 : ℝ) 1)
    (hV : ∀ i, S.W i = localVelocity (S.ε ^ b₀) V (Vi i))
    (hX : ∀ i, S.Y i = localVelocity (S.ε ^ r * S.ε ^ b₀) X (Xi i))
    (hb₀ : 0 ≤ b₀) (hH : 0 ≤ ((PacketSystem.HP S) - r - 2 * b₀) / 2)
    {C : ℝ} (hC : 0 < C) (co : Fin S.m → ℂ)
    (hco : ∀ i, co i = (C : ℂ) * (PacketSystem.pairing S) i (PacketSystem.input S))
    {γ ξ g mk : ℝ} (hξ : 0 < ξ)
    (pop cls ret : Finset (Fin S.m)) (hcls : cls ⊆ pop) (hret : ret ⊆ cls)
    (hne : ret.Nonempty)
    (E : Fin S.m → CapKey S.m)
    (hE : ∀ T ∈ cls,
      E T ∈ meshMenu Vi Xi pop S.ε ξ (((PacketSystem.HP S) - r - 2 * b₀) / 2) ∧ T ∈ (E T).1)
    (hfib : ∀ T ∈ cls, pop.filter (fun y => E y = E T) ⊆ cls ∧
      g - ξ - keyWeight γ ξ (E T) <
        Real.log ((pop.filter (fun y => E y = E T)).card : ℝ) / (PacketSystem.ℓ S))
    (hmk : 0 < mk) (hmass : ∀ T ∈ ret, mk * Real.exp (-(ξ * (PacketSystem.ℓ S))) < ‖co T‖ ^ 2) :
    ∃ (N : ℕ) (p : Fin S.m → Fin N → ℝ) (D : Fin N → Aperture),
      (∀ T, (∑ j, p T j) = if T ∈ ret then 1 / (ret.card : ℝ) else 0) ∧
      (PacketSystem.EndpointLaw S) p D ∧
      Real.log (cls.card : ℝ) + (3 / 2) * Real.log mk + (1 / 2) * g * (PacketSystem.ℓ S) -
        (3 / 2) * Real.log ((cls.card : ℝ) / ret.card) + b₀ * (PacketSystem.ℓ S) ≤ (PacketSystem.scoreNat S) γ p D + 2 * ξ * (PacketSystem.ℓ S) + 3 * Real.log C +
          (1 / 2 : ℝ) * Real.log 4 := by
  obtain ⟨k, q, U, z, w, b, a, hq, hqsum, hshape, hsupp, hrow, hscore⟩ :=
    exists_retained_class_root_test hℓ hH hξ pop cls ret hcls hret hne E hE hfib hmk hmass
  obtain ⟨N, p, D, hrows, hlaw, hcompare⟩ :=
    canonical_root_le_earlier_endpoint S he r Cr b₀ V X Vi Xi ht hc hCr hV hX hb₀
      hC co hco q γ U z w b a hq hqsum hshape hsupp
  refine ⟨N, p, D, ?_, hlaw, ?_⟩
  · intro T
    rw [hrows, hrow]
  · linarith

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
