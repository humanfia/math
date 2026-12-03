import Submission.Obl.br3_critical_packet_forced_root_reduction.EndpointSample
import Submission.Obl.br3_critical_packet_forced_root_reduction.IsotropicState

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information (fiberMass)

noncomputable def isotropicVelocityBin (T : ScoreTest) (O : Fin T.system.m) : Fin 2 → ℤ :=
  fun j => ⌊T.system.W O j / T.system.ε ^ ((T.system.HP - T.system.t) / 2)⌋

theorem fiberMass_endpoint_rows {m n : ℕ} (p : Fin m → Fin n → ℝ)
    {Z : Type*} (f : Fin m → Z) (z : Z) :
    fiberMass (fun ω : Fin m × Fin n => p ω.1 ω.2) (fun ω => f ω.1) z =
      fiberMass (fun O => ∑ a, p O a) f z := by
  classical
  unfold fiberMass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro O _
  by_cases hf : f O = z
  · simp only [if_pos hf]
  · simp only [if_neg hf, Finset.sum_const_zero]

/-- Physical row credit and physical grid centres give the actual full
sample credit state. Infinite raw grid keys are encoded by their finite
ranges; the fine index remains injective and exactly the absolute bin. -/
theorem isotropicGeometry_of_row_credit {T : ScoreTest} {B : ClassBounds} {γ k η h C : ℝ}
    (hT : T.Valid B γ) {P : Type} (coarse : Fin T.system.m → P)
    (anchor : P → ℝ) (vc xc : P → E2)
    (hgeom : ∀ O, 0 < ∑ a, T.law O a →
      |anchor (coarse O) - T.system.c O| ≤ C * T.system.ε ^ T.system.t ∧
      ‖T.system.W O - vc (coarse O)‖ ≤
        C * T.system.ε ^ ((T.system.HP - T.system.t) / 2 - h) ∧
      ‖T.system.Y O + (anchor (coarse O) - T.system.c O) • T.system.W O - xc (coarse O)‖ ≤
        C * T.system.ε ^ ((T.system.HP - T.system.t) / 2 + T.system.t - h))
    (hcredit : ∀ O, 0 < ∑ a, T.law O a →
      fiberMass (fun O => ∑ a, T.law O a) (fun O => (isotropicVelocityBin T O, coarse O))
          (isotropicVelocityBin T O, coarse O) ≤ T.system.ε ^ (k - η) *
        fiberMass (fun O => ∑ a, T.law O a) coarse (coarse O)) :
    IsotropicGeometricCredit T k η h C := by
  classical
  let x := ExtendedLaw.ofEndpointLaw hT.2.2
  let P' := Set.range coarse
  let W' := Set.range (isotropicVelocityBin T)
  let pc : Fin T.system.m → P' := Set.rangeFactorization coarse
  let wf : Fin T.system.m → W' := Set.rangeFactorization (isotropicVelocityBin T)
  have hsum : 0 < ∑ ω, x.probability ω := by rw [x.total]; norm_num
  obtain ⟨ω₀, -, hω₀⟩ := (Finset.sum_pos_iff_of_nonneg (fun ω _ => x.nonneg ω)).mp hsum
  letI : Nonempty W' := ⟨wf ω₀.1⟩
  have hrow (ω : Fin T.system.m × Fin T.labels) (hω : 0 < x.probability ω) :
      0 < ∑ a, T.law ω.1 a :=
    lt_of_lt_of_le hω (Finset.single_le_sum (fun a _ => hT.2.2.1 ω.1 a) (Finset.mem_univ ω.2))
  refine ⟨_, inferInstance, P', W', inferInstance, inferInstance, inferInstance,
    x, fun ω => pc ω.1, fun ω => wf ω.1, Subtype.val,
    fun p => anchor p.1, fun p => vc p.1, fun p => xc p.1,
    ExtendedLaw.ofEndpointLaw_physicalTable hT.2.2, Subtype.val_injective,
    fun _ _ _ => rfl, fun ω hω => hgeom ω.1 (hrow ω hω), ?_⟩
  intro ω hω
  change fiberMass (fun ω : Fin T.system.m × Fin T.labels => T.law ω.1 ω.2)
      (fun v => (wf v.1, pc v.1)) (wf ω.1, pc ω.1) ≤ T.system.ε ^ (k - η) *
    fiberMass (fun ω : Fin T.system.m × Fin T.labels => T.law ω.1 ω.2)
      (fun v => pc v.1) (pc ω.1)
  rw [fiberMass_endpoint_rows T.law (fun O => (wf O, pc O)) (wf ω.1, pc ω.1),
    fiberMass_endpoint_rows T.law pc (pc ω.1)]
  have hf : fiberMass (fun O => ∑ a, T.law O a) (fun O => (wf O, pc O)) (wf ω.1, pc ω.1) =
      fiberMass (fun O => ∑ a, T.law O a)
        (fun O => (isotropicVelocityBin T O, coarse O)) (isotropicVelocityBin T ω.1, coarse ω.1) := by
    unfold fiberMass
    apply Finset.sum_congr rfl
    intro O _
    have he : (wf O, pc O) = (wf ω.1, pc ω.1) ↔
        (isotropicVelocityBin T O, coarse O) = (isotropicVelocityBin T ω.1, coarse ω.1) := by
      simp only [Prod.mk.injEq, wf, pc, Set.rangeFactorization, Subtype.mk.injEq]
    simp only [he]
  have hp : fiberMass (fun O => ∑ a, T.law O a) pc (pc ω.1) =
      fiberMass (fun O => ∑ a, T.law O a) coarse (coarse ω.1) := by
    unfold fiberMass
    apply Finset.sum_congr rfl
    intro O _
    have he : pc O = pc ω.1 ↔ coarse O = coarse ω.1 := by
      simp only [pc, Set.rangeFactorization, Subtype.mk.injEq]
    simp only [he]
  rw [hf, hp]
  exact hcredit ω.1 (hrow ω hω)

end Submission.Obl.br3_critical_packet_forced_root_reduction
