/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshIncoming.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshIncoming.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteMeshes

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped FiniteApertureMesh

/-- The concrete output of one backward kernel construction, before the
incoming variable shape is selected. -/
structure MeshIncoming {I : Type} [Fintype I] {n m : ℕ} {γ ρ L : ℝ}
    {V A : Fin n → ℂ} {c : Fin m → ℝ} {p₀ : (Fin n × Fin m) → ℝ}
    {stages : I → Option ℕ} (M : FiniteApertureMesh γ ρ L V A c p₀ stages) (N : ℕ) where
  D : Type
  [finite : Fintype D]
  [decidable : DecidableEq D]
  q : M.Ω × D → ℝ
  nonneg : ∀ z, 0 ≤ q z
  old_push : Obs.push q Prod.fst = M.p
  after : ∀ i, StageLT (some N) (stages i)
  duration : 0 < dyadicTimeDepth ρ N ∧ dyadicTimeDepth ρ N ≤ 1
  obs : ApertureObservation ρ (dyadicTimeDepth ρ N) L q (fun z => (M.source z.1).1) V A
  b₀ : ℝ
  L₀ : ℝ
  b₀_nonneg : 0 ≤ b₀
  min_depth : ∀ j, b₀ ≤ obs.b j
  max_depth : ∀ j, obs.a j + dyadicTimeDepth ρ N ≤ L₀
  anchor : ∀ i, (M.observation i).b ≤ b₀ ∧ L₀ ≤
    (M.observation i).a + stageDuration ρ (stages i)
  clock : ∀ z, 0 < q z → obs.c (obs.label z) = dyadicTimeRep N (c (M.source z.1).2)
  reference : ∀ i, KernelPairReference q (fun z => (M.source z.1).1)
    (fun z => c (M.source z.1).2) N obs.label (fun z => (M.observation i).obs.label z.1)
  reference_bound : ∀ i, (reference i).density ≤ M.densityBound

namespace MeshIncoming

variable {I : Type} [Fintype I] {n m : ℕ} {γ ρ L : ℝ}
  {V A : Fin n → ℂ} {c : Fin m → ℝ} {p₀ : (Fin n × Fin m) → ℝ}
  {stages : I → Option ℕ} {M : FiniteApertureMesh γ ρ L V A c p₀ stages} {N : ℕ}

scoped instance labelFintype (E : MeshIncoming M N) : Fintype E.D := E.finite
scoped instance labelDecidableEq (E : MeshIncoming M N) : DecidableEq E.D := E.decidable

open scoped MeshIncoming

noncomputable def oldMesh (E : MeshIncoming M N) :
    FiniteApertureMesh γ ρ L V A c p₀ stages :=
  M.pullback E.q Prod.fst E.nonneg E.old_push

noncomputable def family (E : MeshIncoming M N) : ∀ i : Option I,
    ApertureObservation ρ (stageDuration ρ (FiniteApertureMesh.prependStages stages N i)) L
      E.q (fun z => (M.source z.1).1) V A
  | none => E.obs
  | some i => (E.oldMesh.observation i).obs

noncomputable def tag (E : MeshIncoming M N) {η : ℝ} (hη : 0 < η) :=
  E.obs.shapeTag hη E.b₀_nonneg E.duration.1.le

noncomputable def select (E : MeshIncoming M N) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    {η : ℝ} (hη : 0 < η) (atom : Fin (⌊L / η⌋₊ + 1) × Fin (⌊L / η⌋₊ + 1))
    (hatom : 0 < fiberMass E.q (E.tag hη) atom) :
    FiniteApertureMesh γ ρ L V A c p₀ (FiniteApertureMesh.prependStages stages N) :=
  M.prepend E.q E.nonneg E.old_push N E.after E.duration E.obs E.b₀_nonneg hη
    E.min_depth E.max_depth E.anchor E.clock E.reference E.reference_bound hρ hρ1 atom hatom

theorem family_saturated (E : MeshIncoming M N) {β δ err : ℝ} (i₀ : I)
    (hsat : M.Saturated β δ) (herr : 0 ≤ err)
    (hnew : (M.observation i₀).score γ ≤ E.obs.score γ +
      β * (stageDuration ρ (stages i₀) - dyadicTimeDepth ρ N) + err) :
    ∀ i : Option I,
      M.level + β * stageDuration ρ (FiniteApertureMesh.prependStages stages N i) -
        (δ + err) ≤ (E.family i).score γ := by
  intro i
  cases i with
  | none =>
    change M.level + β * dyadicTimeDepth ρ N - (δ + err) ≤ E.obs.score γ
    linarith only [hsat i₀, hnew]
  | some i =>
    have hh := M.pullback_saturated E.q Prod.fst E.nonneg E.old_push hsat i
    change M.level + β * stageDuration ρ (stages i) - δ ≤
      (E.oldMesh.observation i).score γ at hh
    change M.level + β * stageDuration ρ (stages i) - (δ + err) ≤
      (E.oldMesh.observation i).score γ
    linarith only [hh, herr]

theorem select_level_bounds (E : MeshIncoming M N) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    {η C : ℝ} (hη : 0 < η) (hC : 0 < C)
    (atom : Fin (⌊L / η⌋₊ + 1) × Fin (⌊L / η⌋₊ + 1))
    (hatom : 0 < fiberMass E.q (E.tag hη) atom)
    (hmass : 1 / C ≤ fiberMass E.q (E.tag hη) atom) :
    M.level ≤ (E.select hρ hρ1 hη atom hatom).level ∧
      (E.select hρ hρ1 hη atom hatom).level ≤ M.level + Real.log C / Real.log (1 / ρ) := by
  have hell : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hmass1 : fiberMass E.q (E.tag hη) atom ≤ 1 :=
    (Obs.fiberMass_le_sum E.nonneg (E.tag hη) atom).trans_eq E.oldMesh.prob
  have hlog0 := Real.log_nonpos hatom.le hmass1
  have hlog := Real.log_le_log (one_div_pos.mpr hC) hmass
  simp only [one_div, Real.log_inv] at hlog
  have hlower : 0 ≤ -Real.log (fiberMass E.q (E.tag hη) atom) / Real.log (1 / ρ) :=
    div_nonneg (neg_nonneg.mpr hlog0) hell.le
  have hupper : -Real.log (fiberMass E.q (E.tag hη) atom) / Real.log (1 / ρ) ≤
      Real.log C / Real.log (1 / ρ) := div_le_div_of_nonneg_right (by linarith) hell.le
  simp only [neg_div] at hlower hupper
  change M.level ≤ M.level - Real.log (fiberMass E.q (E.tag hη) atom) / Real.log (1 / ρ) ∧
    M.level - Real.log (fiberMass E.q (E.tag hη) atom) / Real.log (1 / ρ) ≤ _
  constructor <;> linarith only [hlower, hupper]

/-- A shape selection retains the common saturation of the entire family;
the incoming rounding contributes exactly the displayed `2 * η` loss. -/
theorem select_saturated (E : MeshIncoming M N) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    {η β ν : ℝ} (hη : 0 < η)
    (atom : Fin (⌊L / η⌋₊ + 1) × Fin (⌊L / η⌋₊ + 1))
    (hatom : 0 < fiberMass E.q (E.tag hη) atom)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hsat : ∀ i : Option I, M.level - Real.log (fiberMass E.q (E.tag hη) atom) /
        Real.log (1 / ρ) + β * stageDuration ρ (FiniteApertureMesh.prependStages stages N i) - ν ≤
      ((E.family i).condition E.nonneg (E.tag hη) atom).score γ) :
    (E.select hρ hρ1 hη atom hatom).Saturated β (ν + 2 * η) := by
  intro i
  cases i with
  | none =>
    have hloss := E.obs.selectShape_score E.nonneg hη E.b₀_nonneg E.duration.1.le
      E.min_depth hρ hρ1.le hγ hγ1 atom hatom
    change (E.obs.condition E.nonneg (E.tag hη) atom).score γ ≤
      (E.obs.selectShape E.nonneg hη E.b₀_nonneg E.duration.1.le E.min_depth
        hρ hρ1.le atom hatom).score γ + 2 * η at hloss
    have hh := hsat none
    change M.level - Real.log (fiberMass E.q (E.tag hη) atom) / Real.log (1 / ρ) +
      β * dyadicTimeDepth ρ N - (ν + 2 * η) ≤
        (E.obs.selectShape E.nonneg hη E.b₀_nonneg E.duration.1.le E.min_depth
          hρ hρ1.le atom hatom).score γ
    change M.level - Real.log (fiberMass E.q (E.tag hη) atom) / Real.log (1 / ρ) +
      β * dyadicTimeDepth ρ N - ν ≤
        (E.obs.condition E.nonneg (E.tag hη) atom).score γ at hh
    linarith only [hloss, hh]
  | some i =>
    have hh := hsat (some i)
    change M.level - Real.log (fiberMass E.q (E.tag hη) atom) / Real.log (1 / ρ) +
      β * stageDuration ρ (stages i) - (ν + 2 * η) ≤
        (((E.oldMesh.observation i).obs).condition E.nonneg (E.tag hη) atom).score γ
    change M.level - Real.log (fiberMass E.q (E.tag hη) atom) / Real.log (1 / ρ) +
      β * stageDuration ρ (stages i) - ν ≤
        (((E.oldMesh.observation i).obs).condition E.nonneg (E.tag hη) atom).score γ at hh
    linarith only [hh, hη]

/-- Universal cap estimates select one actual shape cell retaining every
old saturation and the incoming one, with one density bound for all
recorded kernel laws. -/
theorem exists_saturated_selection (E : MeshIncoming M N)
    {β κ K τ δ ε ν η : ℝ} (H : ApertureBoundAt γ β κ ρ K τ)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hτ : 0 < τ) (hLK : L ≤ K) (hη : 0 < η)
    (ht : ∀ i : Option I, τ ≤ stageDuration ρ (FiniteApertureMesh.prependStages stages N i) ∧
      stageDuration ρ (FiniteApertureMesh.prependStages stages N i) ≤ L)
    (hε : 0 ≤ ε) (hν : 0 < ν) (hκε : κ ≤ ε)
    (hδε : δ + 4 * Real.log (Fintype.card
      (Fin (⌊L / η⌋₊ + 1) × Fin (⌊L / η⌋₊ + 1)) : ℝ) / Real.log (1 / ρ) ≤ ε)
    (hsat : ∀ i : Option I,
      M.level + β * stageDuration ρ (FiniteApertureMesh.prependStages stages N i) - δ ≤
        (E.family i).score γ)
    (hsmall : 2 * (Fintype.card (Option I) : ℝ) * ε ≤ ν / 2) :
    ∃ (atom : Fin (⌊L / η⌋₊ + 1) × Fin (⌊L / η⌋₊ + 1))
      (hatom : 0 < fiberMass E.q (E.tag hη) atom),
      1 / (2 * (Fintype.card
        (Fin (⌊L / η⌋₊ + 1) × Fin (⌊L / η⌋₊ + 1)) : ℝ)) ≤
          fiberMass E.q (E.tag hη) atom ∧
      (E.select hρ hρ1 hη atom hatom).Saturated β (ν + 2 * η) ∧
      (E.select hρ hρ1 hη atom hatom).densityBound ≤ M.densityBound *
        (2 * (Fintype.card (Fin (⌊L / η⌋₊ + 1) × Fin (⌊L / η⌋₊ + 1)) : ℝ)) := by
  classical
  have hcap : CapMassBound ρ γ L (fiberMass E.q (fun z => (M.source z.1).1)) V A M.level :=
    E.oldMesh.cap
  obtain ⟨atom, hatom, hmass, hsatall, _⟩ := select_shape_retaining_saturation H hρ hρ1
    hγ hγ1 hτ hLK E.q E.nonneg E.oldMesh.prob (fun z => (M.source z.1).1) V A
    (fun i => stageDuration ρ (FiniteApertureMesh.prependStages stages N i)) E.family ht hcap
    none hη E.b₀_nonneg E.min_depth hε hν hκε hδε hsat hsmall
  change 0 < fiberMass E.q (E.tag hη) atom at hatom
  change 1 / (2 * (Fintype.card
      (Fin (⌊L / η⌋₊ + 1) × Fin (⌊L / η⌋₊ + 1)) : ℝ)) ≤
    fiberMass E.q (E.tag hη) atom at hmass
  refine ⟨atom, hatom, hmass, E.select_saturated hρ hρ1 hη atom hatom hγ hγ1 ?_, ?_⟩
  · intro i
    have hh := hsatall i
    change M.level + β * stageDuration ρ (FiniteApertureMesh.prependStages stages N i) -
      Real.log (fiberMass E.q (E.tag hη) atom) / Real.log (1 / ρ) - ν ≤
        ((E.family i).condition E.nonneg (E.tag hη) atom).score γ at hh
    linarith only [hh]
  · have hC : 0 < 2 * (Fintype.card
        (Fin (⌊L / η⌋₊ + 1) × Fin (⌊L / η⌋₊ + 1)) : ℝ) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      positivity
    change M.densityBound / fiberMass E.q (E.tag hη) atom ≤ _
    apply (div_le_iff₀ hatom).mpr
    have hmass' := (div_le_iff₀ hC).mp hmass
    have hM : 0 ≤ M.densityBound := zero_le_one.trans M.one_le_density
    nlinarith [mul_nonneg hM (by linarith [hmass'] : 0 ≤
      (2 * (Fintype.card (Fin (⌊L / η⌋₊ + 1) × Fin (⌊L / η⌋₊ + 1)) : ℝ)) *
        fiberMass E.q (E.tag hη) atom - 1)]

end MeshIncoming

end Submission.Obl.br3_selected_profile_affine_block_laws
