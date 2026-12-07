/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MixedCriticalSelection.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.DenseCriticalSelection
import Submission.Obl.br3_selected_profile_affine_block_laws.ScalarObservationAlphabet

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset Filter Topology
open Submission.Lib.BR3RateModel Submission.Lib.BR3DepthProfiles
open Submission.Lib.BR3Homogenization.CountablePartitions
open scoped Classical

/-- A physical test, the choice of original scalar (time or normal),
and a scalar depth. All metadata are selected before precision limits. -/
abbrev MixedDenseTest := DensePhysicalTest × Bool × ℕ

noncomputable def mixedDenseTest (j : ℕ) : MixedDenseTest :=
  (Encodable.decode (α := MixedDenseTest) j).getD default

theorem mixedDenseTest_encode (T : MixedDenseTest) :
    mixedDenseTest (Encodable.encode T) = T := by
  simp only [mixedDenseTest, Encodable.encodek, Option.getD_some]

noncomputable abbrev mixedPhysicalIndex (j : ℕ) : ℕ :=
  Encodable.encode (mixedDenseTest j).1

/-- The depth-zero test is included exactly, as well as a dense family
of every real scalar depth. -/
theorem exists_dense_scalar_depths : ∃ E : ℕ → ℝ, E 0 = 0 ∧ DenseRange E := by
  obtain ⟨D, hD⟩ := TopologicalSpace.exists_dense_seq ℝ
  refine ⟨fun n => Nat.casesOn n 0 D, rfl, ?_⟩
  apply hD.mono
  rintro x ⟨n, rfl⟩
  exact ⟨n + 1, rfl⟩

variable {γ β m : ℝ} (S : CriticalSequence γ β m)
  (normal : ∀ l, Fin (S.data l).m → ℝ)
  (D : ℕ → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m}) (E : ℕ → ℝ)

noncomputable abbrev mixedScalarValue (l j : ℕ)
    (ω : Fin (S.data l).n × Fin (S.data l).m) : ℝ :=
  if (mixedDenseTest j).2.1 then normal l ω.2 else (S.data l).c ω.2

noncomputable abbrev mixedScalarDepth (j : ℕ) : ℝ := E (mixedDenseTest j).2.2

noncomputable abbrev MixedChildAlphabet (l j : ℕ) :=
  CriticalTupleAlphabet S normal denseChildSize (denseChildTime D) (denseChildDepth D) l
    (mixedPhysicalIndex j) ×
  ScalarGridAlphabet (S.ρ l) (mixedScalarDepth E j) (mixedScalarValue S normal l j)

noncomputable abbrev mixedChildObservation (l j : ℕ)
    (ω : Fin (S.data l).n × Fin (S.data l).m) : MixedChildAlphabet S normal D E l j :=
  (criticalTupleObservation S normal denseChildSize (denseChildTime D) (denseChildDepth D)
    l (mixedPhysicalIndex j) ω,
   scalarGridObservation (S.ρ l) (mixedScalarDepth E j) (mixedScalarValue S normal l j) ω)

noncomputable abbrev mixedParentObservation (l j : ℕ) :=
  denseParentObservation S normal D l (mixedPhysicalIndex j)

noncomputable def mixedTestCapacity (j : ℕ) : ℝ :=
  denseTestCapacity D (mixedPhysicalIndex j) + max (mixedScalarDepth E j) 0 + 1

theorem criticalSource_nonempty (l : ℕ) : Nonempty (Fin (S.data l).n × Fin (S.data l).m) := by
  by_contra hn
  letI : IsEmpty (Fin (S.data l).n × Fin (S.data l).m) := not_nonempty_iff.mp hn
  have hh : (∑ ω : Fin (S.data l).n × Fin (S.data l).m, (S.data l).p ω.1 ω.2) = 1 := by
    simpa only [Fintype.sum_prod_type] using (S.data l).prob
  simpa only [sum_of_isEmpty, zero_ne_one] using hh

/-- Jointly select ALL dense physical tests and ALL independent scalar
children at once. Only the requested child grids are polynomially
bounded; no size condition is placed on any parent or particle. -/
theorem exists_mixedCriticalSelection (hm : 0 ≤ m) (Hbase : FiniteBound γ β m)
    (hnormal : ∀ l j, |normal l j| ≤ 1) :
    Nonempty (HomogeneousCriticalSelection S (mixedTestCapacity D E)
      (mixedParentObservation S normal D) (mixedChildObservation S normal D E)) := by
  letI := criticalSource_nonempty S
  have hp1 (l : ℕ) : ∑ ω, Function.uncurry (S.data l).p ω = 1 := by
    simpa only [Fintype.sum_prod_type, Function.uncurry_apply_pair] using (S.data l).prob
  have htime (l : ℕ) (ω : Fin (S.data l).n × Fin (S.data l).m) : |(S.data l).c ω.2| ≤ 1 := by
    obtain ⟨h0, h1⟩ := ((S.data l).time ω.2).1
    exact abs_le.mpr ⟨by linarith only [h0], h1⟩
  have hvalue (l j : ℕ) (ω : Fin (S.data l).n × Fin (S.data l).m) :
      |mixedScalarValue S normal l j ω| ≤ 1 := by
    dsimp only [mixedScalarValue]
    split_ifs
    · exact hnormal l ω.2
    · exact htime l ω
  have hcap (j : ℕ) : 0 ≤ mixedTestCapacity D E j := by
    have hB := (testCap_bounds D hm (densePhysicalTest (mixedPhysicalIndex j)).child).1
    have hphys : 0 ≤ denseTestCapacity D (mixedPhysicalIndex j) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith only [hB])
    exact add_nonneg (add_nonneg hphys (le_max_right _ _)) zero_le_one
  have hcard (j : ℕ) : ∀ᶠ l in atTop,
      (Fintype.card (MixedChildAlphabet S normal D E l j) : ℝ) ≤
        (S.ρ l) ^ (-mixedTestCapacity D E j) := by
    let i := mixedPhysicalIndex j
    let B := testCap D (densePhysicalTest i).child
    have hB := testCap_bounds D hm (densePhysicalTest i).child
    have hphys := finite_tuple_eventually_power_card_bound S.precision_pos
      (fun _ : Fin (denseChildSize i) => 6 * B + 1)
      (fun k => physicalGridAlphabet_eventually_power_bound
        (Ω := fun l => Fin (S.data l).n × Fin (S.data l).m) (n := fun l => (S.data l).n)
        S.precision_pos S.precision_lt_one S.precision_tendsto hB.1
        (denseChildDepth D i k) (hB.2 k).1 (hB.2 k).2.1 (hB.2 k).2.2
        (fun l ω => (S.data l).c ω.2) (fun l ω => normal l ω.2)
        (fun _ => Prod.fst) (fun l => (S.data l).V) (fun l => (S.data l).A₀)
        (fun l => (S.data l).norm) htime (fun l ω => hnormal l ω.2))
    have hscalar := scalarGridAlphabet_eventually_power_bound
      S.precision_pos S.precision_lt_one S.precision_tendsto
      (le_max_right (mixedScalarDepth E j) 0) (le_max_left (mixedScalarDepth E j) 0)
      (fun l => mixedScalarValue S normal l j) (fun l => hvalue l j)
    filter_upwards [hphys, hscalar] with l hl hs
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hl
    rw [Fintype.card_prod, Nat.cast_mul]
    have hprod := mul_le_mul hl hs (Nat.cast_nonneg _) (Real.rpow_nonneg (S.precision_pos l).le _)
    have heq : (S.ρ l) ^ (-((denseChildSize i : ℝ) * (6 * B + 1))) *
        (S.ρ l) ^ (-(max (mixedScalarDepth E j) 0 + 1)) =
        (S.ρ l) ^ (-mixedTestCapacity D E j) := by
      rw [← Real.rpow_add (S.precision_pos l)]
      congr 1
      dsimp only [mixedTestCapacity, denseTestCapacity, i, B]
      ring
    rw [heq] at hprod
    convert hprod using 1
    simp only [CriticalTupleAlphabet, PhysicalTupleAlphabet, denseChildTime, i,
      Fintype.card_pi, Fintype.card_prod, Fintype.card_coe]
  obtain ⟨P⟩ := exists_partition (mixedTestCapacity D E) S.ρ hcap
    (fun l => Function.uncurry (S.data l).p) (fun l ω => (S.data l).nonneg ω.1 ω.2) hp1
    (mixedParentObservation S normal D) (mixedChildObservation S normal D E)
    S.precision_pos S.precision_lt_one S.precision_tendsto
    (log_precision_tendsto S.precision_pos S.precision_tendsto) hcard
  exact exists_homogeneousCriticalSelection Hbase hcap P

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
