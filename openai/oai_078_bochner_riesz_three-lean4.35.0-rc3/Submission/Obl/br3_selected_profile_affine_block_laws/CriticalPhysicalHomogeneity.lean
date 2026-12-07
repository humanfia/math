/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/CriticalPhysicalHomogeneity.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/CriticalPhysicalHomogeneity.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 50d9ef21321ffbd83252e32dedb364ddc289bf54.
Source: Submission/Obl/br3_transport_of_cap_bounds/CriticalPhysicalHomogeneity.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousCriticalSelection
import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalTuplePartitions

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset Filter Topology
open Submission.Lib.BR3RateModel
open Submission.Lib.BR3DepthProfiles

abbrev CriticalTupleAlphabet {γ β m : ℝ} (S : CriticalSequence γ β m)
    (normal : ∀ l, Fin (S.data l).m → ℝ)
    (k : ℕ → ℕ) (v : ∀ j, Fin (k j) → ℝ) (L : ∀ j, Fin (k j) → Fin 4 → ℝ) (l j : ℕ) :=
  PhysicalTupleAlphabet (S.ρ l) m (k j) (v j) (L j)
    (fun ω : Fin (S.data l).n × Fin (S.data l).m => (S.data l).c ω.2)
    (fun ω : Fin (S.data l).n × Fin (S.data l).m => normal l ω.2)
    (Prod.fst : Fin (S.data l).n × Fin (S.data l).m → Fin (S.data l).n) (S.data l).V (S.data l).A₀

noncomputable def criticalTupleObservation {γ β m : ℝ} (S : CriticalSequence γ β m)
    (normal : ∀ l, Fin (S.data l).m → ℝ)
    (k : ℕ → ℕ) (v : ∀ j, Fin (k j) → ℝ) (L : ∀ j, Fin (k j) → Fin 4 → ℝ)
    (l j : ℕ) (ω : Fin (S.data l).n × Fin (S.data l).m) : CriticalTupleAlphabet S normal k v L l j :=
  physicalTupleObservation (S.ρ l) m (k j) (v j) (L j)
    (fun ω : Fin (S.data l).n × Fin (S.data l).m => (S.data l).c ω.2)
    (fun ω : Fin (S.data l).n × Fin (S.data l).m => normal l ω.2)
    (Prod.fst : Fin (S.data l).n × Fin (S.data l).m → Fin (S.data l).n) (S.data l).V (S.data l).A₀ ω

/-- Actual physical finite tuples admit an initially homogenized critical
sequence, without assuming any homogeneous or saturated limiting profile.
The time and particle data are the original finite cap data. -/
theorem exists_homogeneousCriticalPhysicalSelection {γ β m : ℝ}
    (S : CriticalSequence γ β m) (Hbase : FiniteBound γ β m)
    {Parent : ℕ → ℕ → Type*} [∀ l j, Fintype (Parent l j)]
    (normal : ∀ l, Fin (S.data l).m → ℝ) (hnormal : ∀ l j, |normal l j| ≤ 1)
    (k : ℕ → ℕ) (v : ∀ j, Fin (k j) → ℝ) (L : ∀ j, Fin (k j) → Fin 4 → ℝ)
    (B : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j)
    (hL : ∀ j i c, L j i c ≤ B j) (hv : ∀ j i, v j i ≤ B j) (hmv : ∀ j i, m * v j i ≤ B j)
    (X : ∀ l j, Fin (S.data l).n × Fin (S.data l).m → Parent l j) :
    Nonempty (HomogeneousCriticalSelection (Child := CriticalTupleAlphabet S normal k v L)
      S (fun j => (k j : ℝ) * (6 * B j + 1)) X (criticalTupleObservation S normal k v L)) := by
  classical
  haveI : ∀ l, Nonempty (Fin (S.data l).n × Fin (S.data l).m) := fun l => by
    by_contra h
    haveI : IsEmpty (Fin (S.data l).n × Fin (S.data l).m) := not_nonempty_iff.mp h
    have hsum : (∑ ω : Fin (S.data l).n × Fin (S.data l).m, (S.data l).p ω.1 ω.2) = 1 := by
      simpa only [Fintype.sum_prod_type] using (S.data l).prob
    simpa only [sum_of_isEmpty, zero_ne_one] using hsum
  have hp1 (l : ℕ) : ∑ ω, Function.uncurry (S.data l).p ω = 1 := by
    simpa only [Fintype.sum_prod_type, Function.uncurry_apply_pair] using (S.data l).prob
  have htime (l : ℕ) (ω : Fin (S.data l).n × Fin (S.data l).m) : |(S.data l).c ω.2| ≤ 1 := by
    obtain ⟨h0, h1⟩ := ((S.data l).time ω.2).1
    exact abs_le.mpr ⟨by linarith only [h0], h1⟩
  obtain ⟨P⟩ := exists_physical_tuple_partition S.precision_pos S.precision_lt_one S.precision_tendsto
    (fun l => Function.uncurry (S.data l).p) (fun l ω => (S.data l).nonneg ω.1 ω.2) hp1
    (fun l ω => (S.data l).c ω.2) (fun l ω => normal l ω.2) (fun _ => Prod.fst)
    (fun l => (S.data l).V) (fun l => (S.data l).A₀) (fun l => (S.data l).norm)
    htime (fun l ω => hnormal l ω.2) k v L B hB hL hv hmv X
  exact exists_homogeneousCriticalSelection Hbase
    (fun j => mul_nonneg (Nat.cast_nonneg _) (by linarith only [hB j])) P

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
