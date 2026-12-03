/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MixedScalarInheritance.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MixedPhysicalInheritance

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset Filter Topology
open Submission.Lib.BR3DepthProfiles Submission.Lib.BR3Homogenization.ProfileSelection
open scoped Classical

def scalarPhysicalTest {kp : ℕ} (parent : Fin kp → ℕ) (flag : Bool) : DensePhysicalTest :=
  ⟨kp, 0, parent, Fin.elim0, flag⟩

def scalarMixedTest {kp : ℕ} (parent : Fin kp → ℕ) (flag kind : Bool) (j : ℕ) : MixedDenseTest :=
  (scalarPhysicalTest parent flag, kind, j)

/-- Separate original time and normal children, with arbitrary finite
physical parent tuples and an optional exact particle. -/
def DenseScalarHomogeneity {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] {N : ℕ → ℕ}
    (ρ : ℕ → ℝ) {m : ℝ} (D : ℕ → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m})
    (E : ℕ → ℝ) (p : ∀ n, Ω n → ℝ) (particle : ∀ n, Ω n → Fin (N n))
    (V A : ∀ n, Fin (N n) → ℂ) (time normal : ∀ n, Ω n → ℝ) (profile : ℕ → ℝ) : Prop :=
  ∀ (kp : ℕ) (parent : Fin kp → ℕ) (flag kind : Bool) (j : ℕ),
    Homogeneous ρ p
      (fun n => physicalParentAt (ρ n) m flag (testPoint D parent)
        (time n) (normal n) (particle n) (V n) (A n))
      (fun n => scalarGridObservation (ρ n) (E j) (if kind then normal n else time n))
      (profile (Encodable.encode (scalarMixedTest parent flag kind j)))

variable {γ β m : ℝ} (S : CriticalSequence γ β m)
  (normal : ∀ l, Fin (S.data l).m → ℝ)
  (D : ℕ → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m}) (E : ℕ → ℝ)
  (H : HomogeneousCriticalSelection S (mixedTestCapacity D E)
    (mixedParentObservation S normal D) (mixedChildObservation S normal D E))

private theorem parentDepth_eta (j : ℕ) (i : Fin (denseParentSize j)) :
    denseParentDepth D j i = fun c => testPoint D (densePhysicalTest j).parent i c.castSucc := rfl

private theorem childDepth_eta (j : ℕ) (i : Fin (denseChildSize j)) :
    denseChildDepth D j i = fun c => testPoint D (densePhysicalTest j).child i c.castSucc := rfl

/-- Independent scalar children inherit their initially fixed profiles
under every later subpower density change, on the SAME source laws as
the full physical profile. -/
theorem mixedScalar_test (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
    (K : ℕ → ℝ) (q : ∀ l, Fin (S.data (H.index (ψ l))).n × Fin (S.data (H.index (ψ l))).m → ℝ)
    (hK : ∀ l, 0 < K l) (hq : ∀ l ω, 0 ≤ q l ω) (hq1 : ∀ l, ∑ ω, q l ω = 1)
    (hcost : Tendsto (fun l => Real.log (K l) / Real.log (1 / S.ρ (H.index (ψ l)))) atTop (𝓝 0))
    (hdom : ∀ l ω, q l ω ≤ K l * (H.partition.parts (H.index (ψ l)) (H.tag (ψ l))).law ω)
    (T : DensePhysicalTest) (hzero : T.childSize = 0) (kind : Bool) (j : ℕ) :
    Homogeneous (fun l => S.ρ (H.index (ψ l))) q
      (fun l => testParentAt
        (Ω := Fin (S.data (H.index (ψ l))).n × Fin (S.data (H.index (ψ l))).m)
        (n := (S.data (H.index (ψ l))).n) (S.ρ (H.index (ψ l))) D T
        (fun ω => (S.data (H.index (ψ l))).c ω.2)
        (fun ω => normal (H.index (ψ l)) ω.2) Prod.fst
        (S.data (H.index (ψ l))).V (S.data (H.index (ψ l))).A₀)
      (fun l => scalarGridObservation
        (Ω := Fin (S.data (H.index (ψ l))).n × Fin (S.data (H.index (ψ l))).m)
        (S.ρ (H.index (ψ l))) (E j)
        (if kind then (fun ω => normal (H.index (ψ l)) ω.2)
          else (fun ω => (S.data (H.index (ψ l))).c ω.2)))
      (H.profile (Encodable.encode ((T, kind, j) : MixedDenseTest))) := by
  let J := Encodable.encode ((T, kind, j) : MixedDenseTest)
  have hh := H.inherited_reindex ψ hψ K q hK hq hq1 hcost hdom J
  refine homogeneous_congr_partitions _ _ _ _ _ _ ?_ ?_ hh
  · intro l ω ω'
    dsimp only [mixedParentObservation, denseParentObservation, criticalTupleObservation, physicalParentAt, testParentAt]
    simp only [Prod.mk.injEq, physicalTupleObservation_eq_iff_raw, physicalTupleAt_eq_iff_raw]
    simp only [parentDepth_eta, denseParentTime, denseParentSize, testPoint, mixedPhysicalIndex, J]
    rw [mixedDenseTest_encode (T, kind, j), densePhysicalTest_encode T]
  · intro l ω ω'
    dsimp only [mixedChildObservation, criticalTupleObservation]
    simp only [Prod.mk.injEq, physicalTupleObservation_eq_iff_raw, scalarGridObservation_eq_iff]
    simp only [childDepth_eta, denseChildTime, denseChildSize, testPoint,
      mixedPhysicalIndex, mixedScalarDepth, mixedScalarValue, J]
    rw [mixedDenseTest_encode (T, kind, j), densePhysicalTest_encode T]
    letI : IsEmpty (Fin T.childSize) := ⟨fun k => by
      exact Nat.not_lt_zero k.val (k.isLt.trans_eq hzero)⟩
    cases kind <;> simp

theorem mixedScalar_inherited (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
    (K : ℕ → ℝ) (q : ∀ l, Fin (S.data (H.index (ψ l))).n × Fin (S.data (H.index (ψ l))).m → ℝ)
    (hK : ∀ l, 0 < K l) (hq : ∀ l ω, 0 ≤ q l ω) (hq1 : ∀ l, ∑ ω, q l ω = 1)
    (hcost : Tendsto (fun l => Real.log (K l) / Real.log (1 / S.ρ (H.index (ψ l)))) atTop (𝓝 0))
    (hdom : ∀ l ω, q l ω ≤ K l * (H.partition.parts (H.index (ψ l)) (H.tag (ψ l))).law ω) :
    DenseScalarHomogeneity (fun l => S.ρ (H.index (ψ l))) D E q
      (fun _ => Prod.fst) (fun l => (S.data (H.index (ψ l))).V)
      (fun l => (S.data (H.index (ψ l))).A₀)
      (fun l ω => (S.data (H.index (ψ l))).c ω.2)
      (fun l ω => normal (H.index (ψ l)) ω.2) H.profile := by
  intro kp parent flag kind j
  have hh := mixedScalar_test S normal D E H ψ hψ K q hK hq hq1 hcost hdom
    (scalarPhysicalTest parent flag) rfl kind j
  simpa only [testParentAt, scalarMixedTest, scalarPhysicalTest, DensePhysicalTest.parent,
    DensePhysicalTest.particle, DensePhysicalTest.parentSize] using! hh

theorem mixedScalar_initial :
    DenseScalarHomogeneity (fun l => S.ρ (H.index l)) D E
      (fun l => Function.uncurry (H.seq.data l).p)
      (fun _ => Prod.fst) (fun l => (S.data (H.index l)).V) (fun l => (S.data (H.index l)).A₀)
      (fun l ω => (S.data (H.index l)).c ω.2) (fun l ω => normal (H.index l) ω.2) H.profile := by
  apply mixedScalar_inherited S normal D E H id strictMono_id (fun _ => 1)
    (fun l => Function.uncurry (H.seq.data l).p) (fun _ => zero_lt_one)
    (fun l ω => (H.seq.data l).nonneg ω.1 ω.2)
    (fun l => by rw [Fintype.sum_prod_type]; exact (H.seq.data l).prob)
  · simpa only [Real.log_one, zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · intro l ω
    rw [← H.seq_law]
    simp only [one_mul]
    exact le_rfl

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
