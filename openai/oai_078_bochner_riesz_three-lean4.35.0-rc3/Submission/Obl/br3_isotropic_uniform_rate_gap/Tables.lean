import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsScore

/-!
# Scores of observations and their splitting

On a finite weighted space `(Ω, P)` with a particle `T`, a column `J` and a time
`C`, the score is `2 H(C | T) - I(T ; J)`.  For a finite label `Z`, the score is
at most the average score of the conditional laws on the fibers of `Z` plus
`3 H(Z)`.  Entropies only depend on the law of the observations, so they are
invariant under pushforward of the weights.
-/

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

namespace Obs

open Finset Submission.Lib.BR3Transport

variable {Ω : Type*} [Fintype Ω]

/-- The score `2 H(C | T) - I(T ; J)`. -/
noncomputable def score {τ ι κ : Type*} [DecidableEq τ] [DecidableEq ι] [DecidableEq κ]
    (P : Ω → ℝ) (T : Ω → τ) (J : Ω → ι) (C : Ω → κ) : ℝ :=
  2 * condEnt P C T - mutInf P T J

section Pushforward

/-- The pushforward of weights along a map of finite spaces. -/
noncomputable def push {Ω' : Type*} [DecidableEq Ω'] (P : Ω → ℝ) (f : Ω → Ω') : Ω' → ℝ :=
  fun ω' => fiberMass P f ω'

theorem push_nonneg {Ω' : Type*} [DecidableEq Ω'] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω)
    (f : Ω → Ω') (ω' : Ω') : 0 ≤ push P f ω' :=
  fiberMass_nonneg P f hP ω'

theorem sum_push {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω'] (P : Ω → ℝ) (f : Ω → Ω') :
    ∑ ω', push P f ω' = ∑ ω, P ω := by
  unfold push fiberMass
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  simp

theorem fiberMass_push {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω'] {α : Type*}
    [DecidableEq α] (P : Ω → ℝ) (f : Ω → Ω') (X : Ω' → α) (x : α) :
    fiberMass (push P f) X x = fiberMass P (fun ω => X (f ω)) x := by
  unfold push fiberMass
  have hrw : ∀ x₁ : Ω', (if X x₁ = x then ∑ j, (if f j = x₁ then P j else 0) else 0) =
      ∑ j, (if f j = x₁ then (if X x₁ = x then P j else 0) else 0) := by
    intro x₁
    by_cases h : X x₁ = x <;> simp [h]
  simp_rw [hrw]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single (f j)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- Entropy only depends on the law: it is invariant under pushforward. -/
theorem ent_push {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω'] {α : Type*} [DecidableEq α]
    (P : Ω → ℝ) (f : Ω → Ω') (X : Ω' → α) :
    ent (push P f) X = ent P (fun ω => X (f ω)) := by
  unfold ent
  simp_rw [fiberMass_push]
  have hp : ∀ x, push P f x = ∑ j, if f j = x then P j else 0 := fun x => rfl
  simp_rw [hp, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single (f j)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem condEnt_push {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω'] {α β : Type*}
    [DecidableEq α] [DecidableEq β] (P : Ω → ℝ) (f : Ω → Ω') (X : Ω' → α) (Y : Ω' → β) :
    condEnt (push P f) X Y = condEnt P (fun ω => X (f ω)) (fun ω => Y (f ω)) := by
  unfold condEnt
  rw [ent_push, ent_push]

theorem mutInf_push {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω'] {α β : Type*}
    [DecidableEq α] [DecidableEq β] (P : Ω → ℝ) (f : Ω → Ω') (X : Ω' → α) (Y : Ω' → β) :
    mutInf (push P f) X Y = mutInf P (fun ω => X (f ω)) (fun ω => Y (f ω)) := by
  unfold mutInf
  rw [ent_push, ent_push, ent_push]

theorem score_push {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω'] {τ ι κ : Type*}
    [DecidableEq τ] [DecidableEq ι] [DecidableEq κ] (P : Ω → ℝ) (f : Ω → Ω')
    (T : Ω' → τ) (J : Ω' → ι) (C : Ω' → κ) :
    score (push P f) T J C =
      score P (fun ω => T (f ω)) (fun ω => J (f ω)) (fun ω => C (f ω)) := by
  unfold score
  rw [condEnt_push, mutInf_push]

end Pushforward

section Split

variable {P : Ω → ℝ}

/-- Averaging entropies over the fibers of a label. -/
theorem sum_fiber_ent (hP : ∀ ω, 0 ≤ P ω) {α ζ : Type*} [DecidableEq α] [DecidableEq ζ]
    (X : Ω → α) (Z : Ω → ζ) :
    ∑ z ∈ univ.image Z, fiberMass P Z z * ent (condLaw P Z z) X =
      ent P (fun ω => (X ω, Z ω)) - ent P Z := by
  rw [ent_pair_eq_add_sum_condLaw hP X Z]
  ring

/-- The fiber average of mutual informations is the conditional mutual information. -/
theorem sum_fiber_mutInf (hP : ∀ ω, 0 ≤ P ω) {α β ζ : Type*} [DecidableEq α]
    [DecidableEq β] [DecidableEq ζ] (X : Ω → α) (Y : Ω → β) (Z : Ω → ζ) :
    ∑ z ∈ univ.image Z, fiberMass P Z z * mutInf (condLaw P Z z) X Y =
      condMutInf P X Y Z := by
  have hX := sum_fiber_ent hP X Z
  have hY := sum_fiber_ent hP Y Z
  have hXY := sum_fiber_ent hP (fun ω => (X ω, Y ω)) Z
  unfold mutInf condMutInf
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  rw [hX, hY, hXY]
  have e : ent P (fun ω => ((X ω, Y ω), Z ω)) = ent P (fun ω => (X ω, Y ω, Z ω)) :=
    ent_congr P _ _ fun _ _ => by simp only [Prod.mk.injEq, and_assoc]
  rw [e]
  ring

/-- The fiber average of conditional entropies is the conditional entropy given the
pair of the condition and the label. -/
theorem sum_fiber_condEnt (hP : ∀ ω, 0 ≤ P ω) {α β ζ : Type*} [DecidableEq α]
    [DecidableEq β] [DecidableEq ζ] (X : Ω → α) (Y : Ω → β) (Z : Ω → ζ) :
    ∑ z ∈ univ.image Z, fiberMass P Z z * condEnt (condLaw P Z z) X Y =
      condEnt P X (fun ω => (Y ω, Z ω)) := by
  have hXY := sum_fiber_ent hP (fun ω => (X ω, Y ω)) Z
  have hY := sum_fiber_ent hP Y Z
  unfold condEnt
  simp only [mul_sub, sum_sub_distrib]
  rw [hXY, hY]
  have e : ent P (fun ω => ((X ω, Y ω), Z ω)) = ent P (fun ω => (X ω, (Y ω, Z ω))) :=
    ent_congr P _ _ fun _ _ => by simp only [Prod.mk.injEq, and_assoc]
  rw [e]
  ring

/-- Splitting a score along a label: the score is at most the average score on the
fibers plus three times the entropy of the label. -/
theorem score_le_split (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    {τ ι κ ζ : Type*} [DecidableEq τ] [DecidableEq ι] [DecidableEq κ] [DecidableEq ζ]
    (T : Ω → τ) (J : Ω → ι) (C : Ω → κ) (Z : Ω → ζ) :
    score P T J C ≤
      ∑ z ∈ univ.image Z, fiberMass P Z z * score (condLaw P Z z) T J C + 3 * ent P Z := by
  have hC := sum_fiber_condEnt hP C T Z
  have hI := sum_fiber_mutInf hP T J Z
  have hsum : ∑ z ∈ univ.image Z, fiberMass P Z z * score (condLaw P Z z) T J C =
      2 * condEnt P C (fun ω => (T ω, Z ω)) - condMutInf P T J Z := by
    unfold score
    simp only [mul_sub, sum_sub_distrib]
    rw [← hC, ← hI, mul_sum]
    congr 1
    apply sum_congr rfl
    intro z _
    ring
  rw [hsum]
  -- `H(C | T) ≤ H(C | T, Z) + H(Z)`
  have h1 : condEnt P C T ≤ condEnt P C (fun ω => (T ω, Z ω)) + ent P Z := by
    have a := condEnt_le_ent hP hP1 Z T
    have b : ent P (fun ω => (C ω, T ω)) ≤ ent P (fun ω => (C ω, (T ω, Z ω))) :=
      ent_le_of_factor hP _ _ fun ω ω' h => by
        simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.1⟩
    have c : ent P (fun ω => (T ω, Z ω)) = ent P (fun ω => (Z ω, T ω)) := ent_pair_comm P T Z
    unfold condEnt at a ⊢
    linarith
  -- `I(T ; J | Z) ≤ I(T ; J) + H(Z)`
  have h2 : condMutInf P T J Z ≤ mutInf P T J + ent P Z := by
    have a := mutInf_pair P T J Z
    have b := mutInf_nonneg hP hP1 T (fun ω => (Z ω, J ω))
    have c := condMutInf_le_condEnt hP T Z J
    have d := condEnt_le_ent hP hP1 Z J
    have e1 := mutInf_pair P T Z J
    have e2 : mutInf P T (fun ω => (J ω, Z ω)) = mutInf P T (fun ω => (Z ω, J ω)) := by
      unfold mutInf
      rw [ent_pair_comm P J Z]
      congr 1
      exact ent_congr P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    have f := mutInf_nonneg hP hP1 T Z
    linarith
  have h3 := ent_nonneg hP hP1 Z
  unfold score
  linarith

end Split

end Obs

end Submission.Obl.br3_isotropic_uniform_rate_gap
