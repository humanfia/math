import Submission.Port.RealIrreducible
import Mathlib

namespace Submission.Obl.repelling_equator_orbit_meets_basin

/-- Reversing cyclic order five times still reverses cyclic order. -/
lemma reverse_btw_five {X : Type*} [Btw X] {σ : X → X}
    (hrev : ∀ a b c : X, btw (σ a) (σ b) (σ c) ↔ btw c b a) (a b c : X) :
    btw (σ^[5] a) (σ^[5] b) (σ^[5] c) ↔ btw c b a := by
  change btw (σ (σ (σ (σ (σ a))))) (σ (σ (σ (σ (σ b)))))
    (σ (σ (σ (σ (σ c))))) ↔ btw c b a
  simp only [hrev]

/-- A cyclic-order-reversing map cannot fix three distinct points under an odd
fifth return. This is the combinatorial obstruction for three invariant accesses. -/
lemma no_three_fifth_fixed_of_reverse_btw {X : Type*} [CircularOrder X] {σ : X → X}
    (hrev : ∀ a b c : X, btw (σ a) (σ b) (σ c) ↔ btw c b a)
    {a b c : X} (ha : σ^[5] a = a) (hb : σ^[5] b = b) (hc : σ^[5] c = c) :
    a = b ∨ b = c ∨ c = a := by
  have hflip : btw a b c ↔ btw c b a := by
    simpa only [ha, hb, hc] using reverse_btw_five hrev a b c
  rcases btw_total a b c with h | h
  · exact btw_antisymm h (hflip.mp h)
  · exact btw_antisymm (hflip.mpr h) h

/-- For a fixed endpoint in a finite circular order, the size of a strict
interval determines its other endpoint, provided the endpoints are distinct. -/
lemma circular_interval_ncard_injective {X : Type*} [Finite X] [CircularOrder X]
    {a b c : X} (hab : a ≠ b) (hcb : c ≠ b)
    (hcard : (Set.cIoo a b).ncard = (Set.cIoo c b).ncard) : a = c := by
  classical
  by_contra hac
  have hproper {u v : X} (h : sbtw u v b) :
      (Set.cIoo v b).ncard < (Set.cIoo u b).ncard := by
    refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
    refine ⟨?_, ?_⟩
    · intro x hx
      exact h.trans_left hx
    · intro hsub
      exact sbtw_irrefl_left (hsub h)
  rcases btw_total a c b with h | h
  · have hs : sbtw a c b := by
      apply h.sbtw_of_not_btw
      intro hr
      rcases h.antisymm hr with h | h | h
      · exact hac h
      · exact hcb h
      · exact hab h.symm
    have := hproper hs
    omega
  · have hs : sbtw c a b := by
      apply h.cyclic_left.sbtw_of_not_btw
      intro hr
      rcases h.cyclic_left.antisymm hr with h | h | h
      · exact hac h.symm
      · exact hab h
      · exact hcb h.symm
    have := hproper hs
    omega

/-- A permutation reversing a finite circular order is an involution. -/
lemma reverse_btw_perm_involutive {X : Type*} [Finite X] [CircularOrder X]
    (σ : Equiv.Perm X)
    (hrev : ∀ a b c : X, btw (σ a) (σ b) (σ c) ↔ btw c b a) :
    Function.Involutive σ := by
  classical
  have hstrict : ∀ a b c : X, sbtw (σ a) (σ b) (σ c) ↔ sbtw c b a := by
    intro a b c
    simp only [sbtw_iff_btw_not_btw, hrev]
  intro a
  by_cases ha : σ a = a
  · rw [ha, ha]
  have hmap : Set.BijOn σ (Set.cIoo a (σ a)) (Set.cIoo (σ (σ a)) (σ a)) := by
    refine ⟨?_, σ.injective.injOn, ?_⟩
    · intro t ht
      exact (hstrict (σ a) t a).mpr ht
    · intro t ht
      refine ⟨σ.symm t, ?_, σ.apply_symm_apply t⟩
      apply (hstrict (σ a) (σ.symm t) a).mp
      simpa using ht
  have hneq : σ (σ a) ≠ σ a := fun h => ha (σ.injective h)
  exact circular_interval_ncard_injective hneq (Ne.symm ha) hmap.ncard_eq.symm

end Submission.Obl.repelling_equator_orbit_meets_basin
