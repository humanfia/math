/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/FiniteMeshes.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/- Original terminal-frame invariant and its preservation additionally adapted
from this LOT tree, o080/x0559, commit f5e5a654358a127b507c113a82365eb1f7ac5a9f,
FiniteMeshes.lean. Original attributions below are retained. -/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/FiniteMeshes.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.FixedObservations
import Submission.Obl.br3_selected_profile_affine_block_laws.PredecessorReferences

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- A finite family on one actual joint law. The source is always an
original particle/time sample. Every pair has its own original independent
kernel reference, retained through all later restrictions. -/
structure FiniteApertureMesh {I : Type} [Fintype I] {n m : ℕ}
    (γ ρ L : ℝ) (V A : Fin n → ℂ) (c : Fin m → ℝ)
    (originalLaw : (Fin n × Fin m) → ℝ) (stages : I → Option ℕ) where
  Ω : Type
  [finite : Fintype Ω]
  [decidable : DecidableEq Ω]
  p : Ω → ℝ
  source : Ω → Fin n × Fin m
  originalFrame : Fin m → ℂ
  originalFrame_unit : ∀ j, ‖originalFrame j‖ = 1
  nonneg : ∀ ω, 0 ≤ p ω
  prob : ∑ ω, p ω = 1
  level : ℝ
  cap : CapMassBound ρ γ L (fiberMass p (fun ω => (source ω).1)) V A level
  observation : ∀ i, FixedApertureObservation ρ (stageDuration ρ (stages i)) L p
    (fun ω => (source ω).1) V A
  terminal_shape : ∀ i, stages i = none →
    (observation i).b = 0 ∧ (observation i).a = L - 1
  terminal_frame : ∀ i ω, stages i = none →
    (observation i).obs.r ((observation i).obs.label ω) = originalFrame (source ω).2
  clock : ∀ i ω, 0 < p ω → (observation i).obs.c ((observation i).obs.label ω) =
    stageTime (stages i) (c (source ω).2)
  time_range : ∀ i, 0 < stageDuration ρ (stages i) ∧ stageDuration ρ (stages i) ≤ 1
  nesting : ∀ i j, StageLT (stages i) (stages j) →
    (observation j).b ≤ (observation i).b ∧
      (observation i).a + stageDuration ρ (stages i) ≤
        (observation j).a + stageDuration ρ (stages j)
  densityBound : ℝ
  one_le_density : 1 ≤ densityBound
  original_domination : ∀ z, Obs.push p source z ≤ densityBound * originalLaw z
  reference : ∀ i j, StageLT (stages i) (stages j) →
    KernelPairReference p (fun ω => (source ω).1) (fun ω => c (source ω).2)
      ((stages i).getD 0) (observation i).obs.label (observation j).obs.label
  reference_bound : ∀ i j (hij : StageLT (stages i) (stages j)),
    (reference i j hij).density ≤ densityBound

namespace FiniteApertureMesh

variable {I : Type} [Fintype I] {n m : ℕ} {γ ρ L : ℝ}
  {V A : Fin n → ℂ} {c : Fin m → ℝ}
  {originalLaw : (Fin n × Fin m) → ℝ} {stages : I → Option ℕ}

scoped instance sampleFintype (M : FiniteApertureMesh γ ρ L V A c originalLaw stages) :
    Fintype M.Ω := M.finite

scoped instance sampleDecidableEq (M : FiniteApertureMesh γ ρ L V A c originalLaw stages) :
    DecidableEq M.Ω := M.decidable

open scoped FiniteApertureMesh

def Saturated (M : FiniteApertureMesh γ ρ L V A c originalLaw stages) (β δ : ℝ) : Prop :=
  ∀ i, M.level + β * stageDuration ρ (stages i) - δ ≤ (M.observation i).score γ

/-- Retain the entire old mesh on an extension of its sample space. Every
reference law and the original particle/time comparison are preserved. -/
noncomputable def pullback (M : FiniteApertureMesh γ ρ L V A c originalLaw stages)
    {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] (q : Ψ → ℝ) (f : Ψ → M.Ω)
    (hq : ∀ ω, 0 ≤ q ω) (hpush : Obs.push q f = M.p) :
    FiniteApertureMesh γ ρ L V A c originalLaw stages := by
  classical
  have hsupport (ω : Ψ) (hω : 0 < q ω) : 0 < M.p (f ω) := by
    rw [← hpush]
    exact hω.trans_le (le_fiberMass q f hq ω)
  have hparticle : fiberMass q (fun ω => (M.source (f ω)).1) =
      fiberMass M.p (fun ω => (M.source ω).1) := by
    funext i
    have hh := Obs.fiberMass_push q f (fun ω => (M.source ω).1) i
    rw [hpush] at hh
    exact hh.symm
  refine {
    Ω := Ψ
    p := q
    source := fun ω => M.source (f ω)
    originalFrame := M.originalFrame
    originalFrame_unit := M.originalFrame_unit
    nonneg := hq
    prob := by rw [← Obs.sum_push q f, hpush, M.prob]
    level := M.level
    cap := by rw [hparticle]; exact M.cap
    observation := fun i => (M.observation i).pullback q f hsupport
    terminal_shape := M.terminal_shape
    terminal_frame := fun i ω => M.terminal_frame i (f ω)
    clock := fun i ω hω => M.clock i (f ω) (hsupport ω hω)
    time_range := M.time_range
    nesting := M.nesting
    densityBound := M.densityBound
    one_le_density := M.one_le_density
    original_domination := ?_
    reference := fun i j hij => (M.reference i j hij).pullback q f hpush hsupport
    reference_bound := M.reference_bound }
  intro z
  have hh := Obs.fiberMass_push q f M.source z
  rw [hpush] at hh
  exact (hh.symm.le).trans (M.original_domination z)

theorem pullback_saturated (M : FiniteApertureMesh γ ρ L V A c originalLaw stages)
    {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] (q : Ψ → ℝ) (f : Ψ → M.Ω)
    (hq : ∀ ω, 0 ≤ q ω) (hpush : Obs.push q f = M.p) {β δ : ℝ}
    (hsat : M.Saturated β δ) : (M.pullback q f hq hpush).Saturated β δ := by
  intro i
  have hsupport (ω : Ψ) (hω : 0 < q ω) : 0 < M.p (f ω) := by
    rw [← hpush]
    exact hω.trans_le (le_fiberMass q f hq ω)
  change M.level + β * stageDuration ρ (stages i) - δ ≤
    ((M.observation i).pullback q f hsupport).score γ
  rw [FixedApertureObservation.pullback_score _ q f hsupport hpush]
  exact hsat i

/-- One common restriction preserves all source and reference comparisons.
The cap level and the density bounds use the same selected-cell mass. -/
noncomputable def condition (M : FiniteApertureMesh γ ρ L V A c originalLaw stages)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) {Q : Type} [DecidableEq Q]
    (tag : M.Ω → Q) (q : Q) (hq : 0 < fiberMass M.p tag q) :
    FiniteApertureMesh γ ρ L V A c originalLaw stages := by
  classical
  let mass := fiberMass M.p tag q
  have hmass1 : mass ≤ 1 := (Obs.fiberMass_le_sum M.nonneg tag q).trans_eq M.prob
  refine {
    Ω := M.Ω
    p := Obs.condLaw M.p tag q
    source := M.source
    originalFrame := M.originalFrame
    originalFrame_unit := M.originalFrame_unit
    nonneg := Obs.condLaw_nonneg M.nonneg tag q
    prob := Obs.sum_condLaw tag hq.ne'
    level := M.level - Real.log mass / Real.log (1 / ρ)
    cap := conditional_particle_cap M.p M.nonneg (fun ω => (M.source ω).1) V A
      tag q hρ hρ1 hq M.cap
    observation := fun i => (M.observation i).condition M.nonneg tag q
    terminal_shape := M.terminal_shape
    terminal_frame := M.terminal_frame
    clock := fun i ω hω => M.clock i ω (conditional_law_support M.p M.nonneg tag q ω hω)
    time_range := M.time_range
    nesting := M.nesting
    densityBound := M.densityBound / mass
    one_le_density := by
      apply (le_div_iff₀ hq).mpr
      simpa only [one_mul] using hmass1.trans M.one_le_density
    original_domination := ?_
    reference := fun i j hij => (M.reference i j hij).condition M.nonneg tag q
    reference_bound := ?_ }
  · intro z
    have hfirst := conditional_particle_domination M.p M.nonneg tag q M.source z
    have hsecond := div_le_div_of_nonneg_right (M.original_domination z) hq.le
    calc
      _ ≤ Obs.push M.p M.source z / mass := hfirst
      _ ≤ (M.densityBound * originalLaw z) / mass := hsecond
      _ = _ := by ring
  · intro i j hij
    change (M.reference i j hij).density / mass ≤ M.densityBound / mass
    exact div_le_div_of_nonneg_right (M.reference_bound i j hij) hq.le

end FiniteApertureMesh

namespace ApertureObservation

variable {Ω : Type} [Fintype Ω] {n : ℕ} {ρ t L : ℝ}
  {p : Ω → ℝ} {particle : Ω → Fin n} {V A : Fin n → ℂ}

/-- Shape rounding retains every stronger upper-depth envelope of the
incoming observation, even when selection used the larger global horizon. -/
theorem shapeTag_upper (F : ApertureObservation ρ t L p particle V A)
    (hp : ∀ ω, 0 ≤ p ω) {η b₀ L₀ : ℝ} (hη : 0 < η) (hb₀ : 0 ≤ b₀) (ht : 0 ≤ t)
    (hmin : ∀ j, b₀ ≤ F.b j) (hupper : ∀ j, F.a j + t ≤ L₀)
    (q : Fin (⌊L / η⌋₊ + 1) × Fin (⌊L / η⌋₊ + 1))
    (hq : 0 < fiberMass p (F.shapeTag hη hb₀ ht) q) :
    b₀ + η * (q.2.val : ℝ) + t ≤ L₀ := by
  classical
  obtain ⟨ω, _, hω⟩ := (sum_pos_iff_of_nonneg
    (fun ω _ => ite_nonneg (hp ω) le_rfl)).mp hq
  have heq : F.shapeTag hη hb₀ ht ω = q := by
    by_contra h
    simp only [ite_eq_right h] at hω
    exact lt_irrefl _ hω
  rw [← heq]
  change depthGridRound η b₀ (F.a (F.label ω)) + t ≤ L₀
  have ha := depthGridRound_bounds hη ((hmin (F.label ω)).trans (F.shape _).2.1)
  linarith [ha.2.1, hupper (F.label ω)]

end ApertureObservation

namespace FiniteApertureMesh

variable {I : Type} [Fintype I] {n m : ℕ} {γ ρ L : ℝ}
  {V A : Fin n → ℂ} {c : Fin m → ℝ}
  {originalLaw : (Fin n × Fin m) → ℝ} {stages : I → Option ℕ}

open scoped FiniteApertureMesh

def prependStages (stages : I → Option ℕ) (N : ℕ) : Option I → Option ℕ
  | none => some N
  | some i => stages i

/-- Adjoin one earlier observation, then select its shape on the whole
extended law. All previous observations, source comparisons and reference
kernel laws survive on the same selected cell. -/
noncomputable def prepend
    (M : FiniteApertureMesh γ ρ L V A c originalLaw stages)
    {D : Type} [Fintype D] [DecidableEq D]
    (q : M.Ω × D → ℝ) (hq : ∀ z, 0 ≤ q z) (hpush : Obs.push q Prod.fst = M.p)
    (N : ℕ) (hafter : ∀ i, StageLT (some N) (stages i))
    (hNt : 0 < dyadicTimeDepth ρ N ∧ dyadicTimeDepth ρ N ≤ 1)
    (G : ApertureObservation ρ (dyadicTimeDepth ρ N) L q (fun z => (M.source z.1).1) V A)
    {b₀ L₀ η : ℝ} (hb₀ : 0 ≤ b₀) (hη : 0 < η)
    (hmin : ∀ j, b₀ ≤ G.b j) (hupper : ∀ j, G.a j + dyadicTimeDepth ρ N ≤ L₀)
    (hanchor : ∀ i, (M.observation i).b ≤ b₀ ∧
      L₀ ≤ (M.observation i).a + stageDuration ρ (stages i))
    (hclock : ∀ z, 0 < q z → G.c (G.label z) = dyadicTimeRep N (c (M.source z.1).2))
    (R : ∀ i, KernelPairReference q (fun z => (M.source z.1).1)
      (fun z => c (M.source z.1).2) N G.label (fun z => (M.observation i).obs.label z.1))
    (hR : ∀ i, (R i).density ≤ M.densityBound)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (atom : Fin (⌊L / η⌋₊ + 1) × Fin (⌊L / η⌋₊ + 1))
    (hatom : 0 < fiberMass q (G.shapeTag hη hb₀ hNt.1.le) atom) :
    FiniteApertureMesh γ ρ L V A c originalLaw (prependStages stages N) := by
  classical
  let tag := G.shapeTag hη hb₀ hNt.1.le
  let M₀ := M.pullback q Prod.fst hq hpush
  let M₁ := M₀.condition hρ hρ1 tag atom hatom
  have hshape := G.shapeTag_valid hq hη hb₀ hNt.1.le hmin atom hatom
  have htop := G.shapeTag_upper hq hη hb₀ hNt.1.le hmin hupper atom hatom
  let incoming : FixedApertureObservation ρ (dyadicTimeDepth ρ N) L M₁.p
      (fun z => (M₁.source z).1) V A := {
    b := b₀ + η * (atom.1.val : ℝ)
    a := b₀ + η * (atom.2.val : ℝ)
    obs := G.selectShape hq hη hb₀ hNt.1.le hmin hρ hρ1.le atom hatom
    b_eq := fun _ => rfl
    a_eq := fun _ => rfl
    bounds := ⟨hb₀.trans hshape.1, hshape.2.1, hshape.2.2⟩ }
  let observations : ∀ i : Option I,
      FixedApertureObservation ρ (stageDuration ρ (prependStages stages N i)) L M₁.p
        (fun z => (M₁.source z).1) V A := fun i =>
    match i with
    | none => incoming
    | some j => M₁.observation j
  refine {
    Ω := M₁.Ω
    p := M₁.p
    source := M₁.source
    originalFrame := M₁.originalFrame
    originalFrame_unit := M₁.originalFrame_unit
    nonneg := M₁.nonneg
    prob := M₁.prob
    level := M₁.level
    cap := M₁.cap
    observation := observations
    terminal_shape := by
      intro i hi
      cases i with
      | none => cases hi
      | some j => exact M₁.terminal_shape j hi
    terminal_frame := by
      intro i ω hi
      cases i with
      | none => cases hi
      | some j => exact M₁.terminal_frame j ω hi
    clock := ?_
    time_range := ?_
    nesting := ?_
    densityBound := M₁.densityBound
    one_le_density := M₁.one_le_density
    original_domination := M₁.original_domination
    reference := ?_
    reference_bound := ?_ }
  · intro i z hz
    cases i with
    | none => exact hclock z (conditional_law_support q hq tag atom z hz)
    | some j => exact M₁.clock j z hz
  · intro i
    cases i with
    | none => exact hNt
    | some j => exact M₁.time_range j
  · intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact False.elim (Nat.lt_irrefl N hij)
      | some j =>
        change (M.observation j).b ≤ b₀ + η * (atom.1.val : ℝ) ∧
          b₀ + η * (atom.2.val : ℝ) + dyadicTimeDepth ρ N ≤
            (M.observation j).a + stageDuration ρ (stages j)
        exact ⟨(hanchor j).1.trans hshape.1, htop.trans (hanchor j).2⟩
    | some i =>
      cases j with
      | none => exact False.elim (StageLT.asymm (hafter i) hij)
      | some j => exact M₁.nesting i j hij
  · intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact False.elim (Nat.lt_irrefl N hij)
      | some j => exact (R j).condition hq tag atom
    | some i =>
      cases j with
      | none => exact False.elim (StageLT.asymm (hafter i) hij)
      | some j => exact M₁.reference i j hij
  · intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact False.elim (Nat.lt_irrefl N hij)
      | some j =>
        change (R j).density / fiberMass q tag atom ≤ M.densityBound / fiberMass q tag atom
        exact div_le_div_of_nonneg_right (hR j) hatom.le
    | some i =>
      cases j with
      | none => exact False.elim (StageLT.asymm (hafter i) hij)
      | some j => exact M₁.reference_bound i j hij

end FiniteApertureMesh

end Submission.Obl.br3_selected_profile_affine_block_laws
