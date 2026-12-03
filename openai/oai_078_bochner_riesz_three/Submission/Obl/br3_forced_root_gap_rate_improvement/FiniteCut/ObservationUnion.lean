-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/FiniteCut/ObservationUnion.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.Atoms
/-
Adapted from this LOT tree, obligation o133, session x0474, branch x0474,
commit 270e36b1bcdeda3392531c0a2273622a918162ae, file Submission/Obl/br3_critical_rate_exclusion_of_normal_strip_l2/ObservationUnion.lean.
Earlier source attributions are preserved. Shared coordinate lemmas are
imported through aliases, and all packet systems are the accepted o110 type.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.ObservationClass
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.PairingRescale
import Submission.Lib.BR3PacketScore.FrozenScore
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.ScoreReindex

/-! An actual packet system for the full finite union of earlier tests.
Observation labels and their times may vary across localizers. Reindexing
preserves the literal input and pairings. The class enlargement is fixed
before the number of observations or localizers is chosen. -/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

open scoped BigOperators

noncomputable def PacketSystem.withFiniteObservations (S : PacketSystem)
    {O : Type*} [Fintype O] (r : ℝ) (c : O → ℝ) (W Y : O → E2)
    (ψ : O → E2 → ℂ) (col : O → ℕ) : PacketSystem :=
  let e := (Fintype.equivFin O).symm
  { S with
    t := r
    m := Fintype.card O
    c := fun i => c (e i)
    W := fun i => W (e i)
    Y := fun i => Y (e i)
    ψ := fun i => ψ (e i)
    scol := fun i => col (e i) }

theorem PacketSystem.withFiniteObservations_input (S : PacketSystem)
    {O : Type*} [Fintype O] (r : ℝ) (c : O → ℝ) (W Y : O → E2)
    (ψ : O → E2 → ℂ) (col : O → ℕ) :
    ((PacketSystem.withFiniteObservations S) r c W Y ψ col).input = (PacketSystem.input S) := rfl

/-- The reindexed test is the same physical integral at its own time,
with its independently chosen window. -/
theorem PacketSystem.withFiniteObservations_pairing (S : PacketSystem)
    {O : Type*} [Fintype O] (r : ℝ) (c : O → ℝ) (W Y : O → E2)
    (ψ : O → E2 → ℂ) (col : O → ℕ) (o : O) (f : E2 → ℂ) :
    ((PacketSystem.withFiniteObservations S) r c W Y ψ col).pairing ((Fintype.equivFin O) o) f =
      packetTest S.lam S.Φ (c o) ((PacketSystem.atDuration S) r).ρt (W o) (Y o) (ψ o) f := by
  simp only [PacketSystem.pairing, PacketSystem.withFiniteObservations,
    Equiv.symm_apply_apply, packetTest, PacketSystem.ρt, PacketSystem.atDuration]

/-- Already separated physical tests, indexed by any finite union, give
observations in the one deterministic enlarged class. Separation is checked
at the actual dyadic reference positions and only within a common time box. -/
theorem finite_observation_union_inClass {B : ClassBounds} {S : PacketSystem}
    (hS : (PacketSystem.InClass S) B) (D : ℝ) {J : ℕ} {O : Type*} [Fintype O]
    (r : ℝ) (c : O → ℝ) (W Y : O → E2) (ψ : O → E2 → ℂ) (col : O → Fin J)
    (hrlo : B.tlo ≤ r) (hrHP : r ≤ (PacketSystem.HP S))
    (hc : ∀ o, c o ∈ Set.Icc (0 : ℝ) 1)
    (hcenters : ∀ o, ‖W o‖ ≤ D ∧ ‖Y o‖ ≤ D)
    (hψ : ∀ o, PacketWindow 100
      (fun k => (100 : ℝ) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 10) (ψ o))
    (hsep : ∀ o o', o ≠ o' → col o = col o' →
      ((PacketSystem.atDuration S) r).box (c o) = ((PacketSystem.atDuration S) r).box (c o') →
      ((PacketSystem.atDuration S) r).ρt ≤ ‖W o - W o'‖ ∨
        ((PacketSystem.atDuration S) r).σt ≤
          ‖(Y o + (((PacketSystem.atDuration S) r).boxCenter (((PacketSystem.atDuration S) r).box (c o)) - c o) • W o) -
            (Y o' + (((PacketSystem.atDuration S) r).boxCenter (((PacketSystem.atDuration S) r).box (c o')) - c o') • W o')‖) :
    ((PacketSystem.withFiniteObservations S) r c W Y ψ (fun o => (col o).val)).InClass
      ((ClassBounds.withCanonicalTests B) D J) := by
  classical
  obtain ⟨he, he1, hlam, hHlo, hHhi, _, _, hphase,
    hcol, hrootsep, hroot, _, _, _⟩ := hS
  let e := (Fintype.equivFin O).symm
  refine ⟨he, he1, hlam, hHlo, hHhi, hrlo, hrHP, hphase,
    ?_, hrootsep, ?_, ?_, ?_, ?_⟩
  · intro i
    have hi := hcol i
    change S.col i < B.J + (J * 104976 + 1)
    omega
  · intro i
    obtain ⟨hV, hX, hsm, hsupp, hjets⟩ := hroot i
    refine ⟨hV.trans (le_max_left _ _), hX.trans (le_max_left _ _), hsm,
      (fun v hv => (hsupp v hv).trans (le_max_left _ _)), ?_⟩
    intro k v
    exact (hjets k v).trans (le_max_left _ _)
  · intro i
    have hi := (col (e i)).isLt
    change (col (e i)).val < B.J + (J * 104976 + 1)
    omega
  · intro i j hij hcolor hbox
    exact hsep (e i) (e j) (fun h => hij (e.injective h)) (Fin.ext hcolor) hbox
  · intro i
    obtain ⟨hsm, hsupp, hjets⟩ := hψ (e i)
    have hD : D ≤ max B.R (max D 100) :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h100 : (100 : ℝ) ≤ max B.R (max D 100) :=
      (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨hc (e i), (hcenters (e i)).1.trans hD,
      (hcenters (e i)).2.trans hD, hsm,
      (fun v hv => (hsupp v hv).trans h100), ?_⟩
    intro k v
    exact (hjets k v).trans (le_max_right _ _)

/-- The score is preserved under the two finite alphabet equivalences.
This lets the exact score-splitting theorem apply before reindexing. -/
theorem PacketSystem.withFiniteObservations_score (S : PacketSystem)
    {O A : Type*} [Fintype O] [Fintype A] (r γ : ℝ)
    (c : O → ℝ) (W Y : O → E2) (ψ : O → E2 → ℂ) (col : O → ℕ)
    (p : O → A → ℝ) (ap : A → Aperture) (hp : ∀ o a, 0 ≤ p o a) :
    let T := (PacketSystem.withFiniteObservations S) r c W Y ψ col
    let e := (Fintype.equivFin O).symm
    let f := (Fintype.equivFin A).symm
    (PacketSystem.scoreNat T) γ (fun i j => p (e i) (f j)) (fun j => ap (f j)) =
      Submission.Lib.BR3PacketScore.packetScoreNat p
        (fun o => ‖packetTest S.lam S.Φ (c o) ((PacketSystem.atDuration S) r).ρt
          (W o) (Y o) (ψ o) (PacketSystem.input S)‖ ^ 2)
        (fun a => apWeight γ (ap a).b (ap a).a) (PacketSystem.ℓ S) := by
  classical
  dsimp only
  rw [← packetScoreNat_reindex (Fintype.equivFin O).symm (Fintype.equivFin A).symm]
  rw [Submission.Lib.BR3PacketScore.packetScoreNat_eq_frozen _
    (fun i j => hp _ _)]
  rfl

/-- A law on the actual finite physical observations is an endpoint law
after the same alphabet equivalences used for the score. -/
theorem PacketSystem.withFiniteObservations_endpointLaw (S : PacketSystem)
    {O A : Type*} [Fintype O] [Fintype A] (r : ℝ)
    (c : O → ℝ) (W Y : O → E2) (ψ : O → E2 → ℂ) (col : O → ℕ)
    (p : O → A → ℝ) (ap : A → Aperture)
    (hp : ∀ o a, 0 ≤ p o a) (hprob : (∑ o, ∑ a, p o a) = 1)
    (hsupp : ∀ o a, 0 < p o a →
      (0 ≤ (ap a).b ∧ (ap a).b ≤ (ap a).a ∧ (ap a).a ≤ ((PacketSystem.HP S) - r) / 2) ∧
      (((PacketSystem.atDuration S) r).box (c o) = (ap a).k ∧
        InRect (ap a).U (ap a).z (S.ε ^ (ap a).b) (S.ε ^ (ap a).a) (W o) ∧
        InRect (ap a).U (ap a).w (S.ε ^ ((ap a).b + r)) (S.ε ^ ((ap a).a + r))
          (Y o + (((PacketSystem.atDuration S) r).boxCenter (((PacketSystem.atDuration S) r).box (c o)) - c o) • W o)) ∧
      0 < ‖packetTest S.lam S.Φ (c o) ((PacketSystem.atDuration S) r).ρt
        (W o) (Y o) (ψ o) (PacketSystem.input S)‖ ^ 2) :
    let T := (PacketSystem.withFiniteObservations S) r c W Y ψ col
    let e := (Fintype.equivFin O).symm
    let f := (Fintype.equivFin A).symm
    (PacketSystem.EndpointLaw T) (fun i j => p (e i) (f j)) (fun j => ap (f j)) := by
  classical
  let e := (Fintype.equivFin O).symm
  let f := (Fintype.equivFin A).symm
  refine ⟨(fun i j => hp _ _), ?_, ?_⟩
  · calc
      _ = ∑ i, ∑ a, p (e i) a :=
        Finset.sum_congr rfl (fun i _ => f.sum_comp (p (e i)))
      _ = ∑ o, ∑ a, p o a := e.sum_comp (fun o => ∑ a, p o a)
      _ = 1 := hprob
  · intro i j hij
    exact hsupp (e i) (f j) hij

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
