/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ScheduledPredecessor.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ScheduledPredecessor.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ObservationExtension
import Submission.Obl.br3_selected_profile_affine_block_laws.PredecessorNesting
import Submission.Obl.br3_selected_profile_affine_block_laws.ShapeRetention

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap

namespace ApertureObservation

variable {Ω : Type*} [Fintype Ω] {n : ℕ} {ρ t L : ℝ}
  {p : Ω → ℝ} {particle : Ω → Fin n} {V A : Fin n → ℂ}

def extendHorizon (F : ApertureObservation ρ t L p particle V A)
    {L' : ℝ} (hL : L ≤ L') : ApertureObservation ρ t L' p particle V A :=
  { F with shape := fun j =>
      ⟨(F.shape j).1, (F.shape j).2.1, (F.shape j).2.2.1.trans hL,
        (F.shape j).2.2.2⟩ }

theorem extendHorizon_score (F : ApertureObservation ρ t L p particle V A)
    {L' : ℝ} (hL : L ≤ L') (γ : ℝ) : (F.extendHorizon hL).score γ = F.score γ := rfl

/-- A constant-shape observation can be used in the finite localization
construction without replacing the particle by the complete joint sample. -/
noncomputable def toConstantTable (F : ApertureObservation ρ t L p particle V A)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) {γ h b a : ℝ}
    (hb : ∀ j, F.b j = b) (ha : ∀ j, F.a j = a)
    (hcap : CapMassBound ρ γ L (fiberMass p particle) V A h) :
    ApertureTable γ ρ t L b a where
  n := n
  m := F.k
  p := (F.toAperture hp hp1).p
  μ := fiberMass p particle
  ν := fiberMass p F.label
  V := V
  A₀ := A
  c := F.c
  r := F.r
  z := F.z
  w := F.w
  level := h
  nonneg := (F.toAperture hp hp1).nonneg
  prob := (F.toAperture hp hp1).prob
  row := (F.toAperture hp hp1).row
  col := (F.toAperture hp hp1).col
  time := fun j => (F.shape j).2.2.2
  sep := F.sep
  width := by
    intro i j hij
    have hh := (F.toAperture hp hp1).compat i j hij
    change InRectangle (V i) (F.z j) (F.r j) (ρ ^ F.b j) (ρ ^ F.a j) ∧
      InRectangle (A i + F.c j • V i) (F.w j) (F.r j)
        (ρ ^ (F.b j + t)) (ρ ^ (F.a j + t)) at hh
    simpa only [hb j, ha j] using hh
  cap := hcap

theorem toConstantTable_score (F : ApertureObservation ρ t L p particle V A)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) {γ h b a : ℝ}
    (hb : ∀ j, F.b j = b) (ha : ∀ j, F.a j = a)
    (hcap : CapMassBound ρ γ L (fiberMass p particle) V A h) :
    (F.toConstantTable hp hp1 hb ha hcap).score = F.score γ := by
  let q : Fin n → Fin F.k → ℝ := fun i j =>
    Obs.push p (fun ω => (particle ω, F.label ω)) (i, j)
  have hshapeB : F.b = fun _ => b := funext hb
  have hshapeA : F.a = fun _ => a := funext ha
  have hscore := F.toAperture_score hp hp1 γ
  change apertureTableScore γ ρ F.b F.a F.c q = F.score γ at hscore
  rw [← hscore]
  change apertureWeight γ b a -
      logTransport q (fiberMass p particle)
        (fiberMass p F.label) F.c / Real.log (1 / ρ) =
    apertureTableScore γ ρ F.b F.a F.c q
  rw [hshapeB, hshapeA]
  unfold apertureTableScore
  have hr (i : Fin n) : (∑ j, q i j) = fiberMass p particle i :=
    ((F.toAperture hp hp1).row i).symm
  have hc (j : Fin F.k) : (∑ i, q i j) = fiberMass p F.label j :=
    ((F.toAperture hp hp1).col j).symm
  simp_rw [hr, hc]
  rw [← sum_mul]
  have hm : (∑ j, fiberMass p F.label j) = 1 :=
    (conditional_cell_mass_sum p F.label).trans hp1
  rw [hm, one_mul]

end ApertureObservation

section Incoming

variable {Ω : Type*} [Fintype Ω] {γ ρ t L b a : ℝ}
  (F : ApertureTable γ ρ t L b a) (N : ℕ) (O : CoarseRootFamily F N)
  (p : Ω → ℝ) (f : Ω → Fin F.n × Fin F.m)

/-- The finite code of the incoming root label used by the composed aperture. -/
noncomputable def incomingRootCode : IncomingRootLabel F N O →
    Fin (Fintype.card (IncomingRootLabel F N O)) := Fintype.equivFin _

theorem incomingRootCode_symm (d : IncomingRootLabel F N O) :
    (Fintype.equivFin (IncomingRootLabel F N O)).symm (incomingRootCode F N O d) = d :=
  (Fintype.equivFin _).symm_apply_apply d

/-- On the whole extended sample the incoming aperture has exactly the
particle/label table of the composed predecessor. -/
theorem scheduled_wholePredecessorLaw_push_incoming
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (hpush : Obs.push p f = Function.uncurry F.p)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hb : 0 ≤ b)
    (hnorm : ∀ i, ‖F.V i‖ ≤ 2 ∧ ‖F.A₀ i‖ ≤ 2) :
    Obs.push (wholePredecessorLaw F N O p f)
      (fun z => ((f z.1).1, incomingRootCode F N O z.2)) =
      Function.uncurry (coarseRootPredecessor F hρ hρ1 hb N hnorm O).p := by
  classical
  let E := Fintype.equivFin (IncomingRootLabel F N O)
  funext z
  rcases z with ⟨i, k⟩
  unfold Obs.push fiberMass
  rw [Fintype.sum_prod_type, sum_comm]
  have hsum : (∑ d : IncomingRootLabel F N O, ∑ ω : Ω,
      if ((f ω).1, incomingRootCode F N O d) = (i, k) then
        wholePredecessorLaw F N O p f (ω, d) else 0) =
      ∑ ω : Ω, if (f ω).1 = i then
        wholePredecessorLaw F N O p f (ω, E.symm k) else 0 := by
    rw [sum_eq_single (E.symm k)]
    · apply sum_congr rfl
      intro ω _
      simp only [incomingRootCode, E, Equiv.apply_symm_apply, Prod.mk.injEq, and_true]
    · intro d _ hd
      have hd' : incomingRootCode F N O d ≠ k := by
        intro heq
        change E d = k at heq
        exact hd (by apply E.injective; simpa only [Equiv.apply_symm_apply] using heq)
      simp only [Prod.mk.injEq, hd', and_false, ite_false, sum_const_zero]
    · simp
  rw [hsum, wholePredecessorLaw_incoming F N O p f hp hp1 hpush]
  rfl

/-- The incoming geometric observation is realized on the extended old law.
Every previous observable is still a function of the first projection. -/
noncomputable def incomingObservation
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (hpush : Obs.push p f = Function.uncurry F.p)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hb : 0 ≤ b)
    (hnorm : ∀ i, ‖F.V i‖ ≤ 2 ∧ ‖F.A₀ i‖ ≤ 2) :
    ApertureObservation ρ (dyadicTimeDepth ρ N) L
      (wholePredecessorLaw F N O p f) (fun z => (f z.1).1) F.V F.A₀ := by
  classical
  let G := coarseRootPredecessor F hρ hρ1 hb N hnorm O
  have hnew := scheduled_wholePredecessorLaw_push_incoming F N O p f hp hp1 hpush hρ hρ1 hb hnorm
  have hpnew := (wholePredecessorLaw_spec F N O p f hp hp1 hpush).1
  refine {
    k := G.m
    label := fun z => incomingRootCode F N O z.2
    b := G.b
    a := G.a
    c := G.c
    r := G.r
    z := G.z
    w := G.w
    norm := G.norm
    shape := G.shape
    sep := G.sep
    compat := ?_ }
  intro ω hω
  apply G.compat ((f ω.1).1) (incomingRootCode F N O ω.2)
  have hterm : wholePredecessorLaw F N O p f ω ≤
      Obs.push (wholePredecessorLaw F N O p f)
        (fun z => ((f z.1).1, incomingRootCode F N O z.2))
        ((f ω.1).1, incomingRootCode F N O ω.2) := by
    unfold Obs.push fiberMass
    simpa only [ite_true] using single_le_sum
      (f := fun z => if ((f z.1).1, incomingRootCode F N O z.2) =
        ((f ω.1).1, incomingRootCode F N O ω.2) then
        wholePredecessorLaw F N O p f z else 0)
      (fun z _ => ite_nonneg (hpnew z) le_rfl) (mem_univ ω)
  have hh := hω.trans_le hterm
  rw [hnew] at hh
  exact hh

theorem incomingObservation_score
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (hpush : Obs.push p f = Function.uncurry F.p)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hb : 0 ≤ b)
    (hnorm : ∀ i, ‖F.V i‖ ≤ 2 ∧ ‖F.A₀ i‖ ≤ 2) :
    (incomingObservation F N O p f hp hp1 hpush hρ hρ1 hb hnorm).score γ =
      (coarseRootPredecessor F hρ hρ1 hb N hnorm O).score γ := by
  classical
  let G := coarseRootPredecessor F hρ hρ1 hb N hnorm O
  have hscore := observationScore_push (wholePredecessorLaw F N O p f)
    (fun z => ((f z.1).1, incomingRootCode F N O z.2)) Prod.fst Prod.snd
    (fun z => G.c z.2) (fun z => apertureWeight γ (G.b z.2) (G.a z.2))
    (Real.log (1 / ρ))
  rw [scheduled_wholePredecessorLaw_push_incoming F N O p f hp hp1 hpush hρ hρ1 hb hnorm]
    at hscore
  exact hscore.symm.trans (ApertureData.score_eq_observationScore G γ).symm

/-- The incoming time is a prefix of the very same old sampled time.
This identity is asserted on positive samples, including after any later
restriction whose support is contained in this law. -/
theorem incomingObservation_time
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (hpush : Obs.push p f = Function.uncurry F.p)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hb : 0 ≤ b)
    (hnorm : ∀ i, ‖F.V i‖ ≤ 2 ∧ ‖F.A₀ i‖ ≤ 2)
    (z : Ω × IncomingRootLabel F N O) (hz : 0 < wholePredecessorLaw F N O p f z) :
    let G := incomingObservation F N O p f hp hp1 hpush hρ hρ1 hb hnorm
    G.c (G.label z) = dyadicTimeRep N (F.c (f z.1).2) := by
  classical
  have hkernel := ((wholePredecessorLaw_spec F N O p f hp hp1 hpush).2.2.2.2 z hz).2
  have hbase : (wholePredecessorBase F N f z.1).2 = z.2.1 := by
    by_contra h
    simp only [incomingCoarseKernel, h, ite_false] at hkernel
    exact lt_irrefl _ hkernel
  change coarseTimeCenter F N
    ((Fintype.equivFin (IncomingRootLabel F N O)).symm (incomingRootCode F N O z.2)).1 = _
  rw [incomingRootCode_symm, ← hbase]
  rfl

theorem incomingObservation_min_depth
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (hpush : Obs.push p f = Function.uncurry F.p)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hb : 0 ≤ b)
    (hnorm : ∀ i, ‖F.V i‖ ≤ 2 ∧ ‖F.A₀ i‖ ≤ 2)
    (j : Fin (incomingObservation F N O p f hp hp1 hpush hρ hρ1 hb hnorm).k) :
    b ≤ (incomingObservation F N O p f hp hp1 hpush hρ hρ1 hb hnorm).b j :=
  coarseRootPredecessor_min_depth F hρ hρ1 hb N hnorm O j

end Incoming

end Submission.Obl.br3_selected_profile_affine_block_laws
