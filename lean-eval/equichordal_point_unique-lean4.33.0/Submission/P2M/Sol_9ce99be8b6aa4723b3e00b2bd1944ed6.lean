import Submission.P2M.Context_2fc44959f8fa4261a41f233d4d079e0d
import Submission.Definitions.Def_Geometry_Equichordal_ComplexProjective
import Mathlib.LinearAlgebra.Projectivization.Basic
                                                             
                                                   

namespace Geometry.Equichordal

private theorem unitVector_ne_zero (n : ℕ) (v : UnitVector n) : v.1 ≠ 0 := by
  intro hv
  have := v.2
  simp [hv] at this

private theorem projectivize_unitVector (n : ℕ) (v : UnitVector n) :
    projectivizeVector n v.1 (unitVector_ne_zero n v) =
      Quotient.mk (unitComplexOrbitRel n) v := by
  apply Quotient.sound
  change (unitComplexOrbitRel n).r (unitNormalize n v.1
    (unitVector_ne_zero n v)) v
  rw [unitComplexOrbitRel, MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff]
  refine ⟨1, ?_⟩
  apply Subtype.ext
  simp [unitNormalize, v.2]
private noncomputable def toMathlibProjectivization (n : ℕ) :
    CP n → Projectivization ℂ (Fin (n + 1) → ℂ) :=
  Quotient.lift
    (fun v : UnitVector n =>
      Projectivization.mk ℂ v.1 (unitVector_ne_zero n v))
    (by
      intro v w hvw
      change (unitComplexOrbitRel n).r v w at hvw
      apply (Projectivization.mk_eq_mk_iff ℂ v.1 w.1
        (unitVector_ne_zero n v) (unitVector_ne_zero n w)).2
      rw [unitComplexOrbitRel, MulAction.orbitRel_apply,
        MulAction.mem_orbit_iff] at hvw
      obtain ⟨u, hu⟩ := hvw
      refine ⟨u.1, ?_⟩
      exact congrArg Subtype.val hu)
private theorem toMathlibProjectivization_projectivize
    (n : ℕ) (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) :
    toMathlibProjectivization n (projectivizeVector n v hv) =
      Projectivization.mk ℂ v hv := by
  apply (Projectivization.mk_eq_mk_iff' ℂ
    (unitNormalize n v hv).1 v
    (unitVector_ne_zero n (unitNormalize n v hv)) hv).2
  exact ⟨(‖v‖ : ℂ)⁻¹, rfl⟩
private theorem toMathlibProjectivization_injective (n : ℕ) :
    Function.Injective (toMathlibProjectivization n) := by
  intro p q hpq
  induction p using Quotient.inductionOn with
  | _ v =>
      induction q using Quotient.inductionOn with
      | _ w =>
          change Projectivization.mk ℂ v.1 (unitVector_ne_zero n v) =
            Projectivization.mk ℂ w.1 (unitVector_ne_zero n w) at hpq
          obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ v.1 w.1
            (unitVector_ne_zero n v) (unitVector_ne_zero n w)).mp hpq
          have hnorm : ‖(a : ℂ)‖ = 1 := by
            change ((a : ℂ) • w.1) = v.1 at ha
            have h := congrArg norm ha
            simpa only [norm_smul, v.2, w.2, mul_one] using h
          apply Quotient.sound
          change (unitComplexOrbitRel n).r v w
          rw [unitComplexOrbitRel, MulAction.orbitRel_apply,
            MulAction.mem_orbit_iff]
          refine ⟨⟨a, hnorm⟩, ?_⟩
          apply Subtype.ext
          exact ha
private theorem toMathlibProjectivization_surjective (n : ℕ) :
    Function.Surjective (toMathlibProjectivization n) := by
  intro p
  induction p using Projectivization.ind with
  | h v hv =>
      exact ⟨projectivizeVector n v hv,
        toMathlibProjectivization_projectivize n v hv⟩
private noncomputable def canonicalProjectivizationEquiv (n : ℕ) :
    CP n ≃ Projectivization ℂ (Fin (n + 1) → ℂ) :=
  Equiv.ofBijective (toMathlibProjectivization n)
    ⟨toMathlibProjectivization_injective n,
      toMathlibProjectivization_surjective n⟩
end Geometry.Equichordal

open Geometry.Equichordal

theorem _root_.P2M_Sol_9ce99be8b6aa4723b3e00b2bd1944ed6.solution (n : ℕ) :
    ∃! e : CP n ≃ Projectivization ℂ (Fin (n+1) → ℂ),
      ∀ v : Fin (n+1) → ℂ, ∀ hv : v ≠ 0,
        e (projectivizeVector n v hv) = Projectivization.mk ℂ v hv := by
  refine ⟨canonicalProjectivizationEquiv n, ?_, ?_⟩
  · exact toMathlibProjectivization_projectivize n
  · intro e he
    apply Equiv.ext
    intro p
    induction p using Quotient.inductionOn with
    | _ v =>
        rw [← projectivize_unitVector n v]
        change e (projectivizeVector n v.1 (unitVector_ne_zero n v)) =
          toMathlibProjectivization n
            (projectivizeVector n v.1 (unitVector_ne_zero n v))
        rw [toMathlibProjectivization_projectivize]
        exact he v.1 (unitVector_ne_zero n v)

