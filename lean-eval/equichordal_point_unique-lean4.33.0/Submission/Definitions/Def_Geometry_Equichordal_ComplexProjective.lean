import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Data.Fin.VecNotation

namespace Geometry.Equichordal

def UnitComplex : Subgroup ℂˣ where
  carrier := {u | ‖(u : ℂ)‖ = 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change ‖(a : ℂ)‖ = 1 at ha
    change ‖(b : ℂ)‖ = 1 at hb
    simp [ha, hb]
  inv_mem' := by
    intro a ha
    change ‖(a : ℂ)‖ = 1 at ha
    simp [norm_inv, ha]
def UnitVector (n : ℕ) : Type := {v : Fin (n+1) → ℂ // ‖v‖ = 1}
noncomputable instance unitComplexTopologicalSpace :
    TopologicalSpace UnitComplex :=
  inferInstanceAs (TopologicalSpace {u : ℂˣ // ‖(u : ℂ)‖ = 1})
noncomputable instance unitVectorTopologicalSpace (n : ℕ) :
    TopologicalSpace (UnitVector n) :=
  inferInstanceAs (TopologicalSpace {v : Fin (n+1) → ℂ // ‖v‖ = 1})
noncomputable instance unitComplexMulAction (n : ℕ) :
    MulAction UnitComplex (UnitVector n) where
  smul u v := ⟨((u.1 : ℂˣ) : ℂ) • v.1, by
    rw [norm_smul, u.property, one_mul, v.property]⟩
  one_smul v := by
    apply Subtype.ext
    change (1 : ℂ) • v.1 = v.1
    exact one_smul ℂ v.1
  mul_smul u v w := by
    apply Subtype.ext
    change (((u.1 : ℂˣ) : ℂ) * ((v.1 : ℂˣ) : ℂ)) • w.1 =
      ((u.1 : ℂˣ) : ℂ) • (((v.1 : ℂˣ) : ℂ) • w.1)
    exact mul_smul _ _ _
noncomputable def unitComplexOrbitRel (n : ℕ) : Setoid (UnitVector n) :=
  MulAction.orbitRel UnitComplex (UnitVector n)
def CP (n : ℕ) : Type := Quotient (unitComplexOrbitRel n)
abbrev CP1 := CP 1
abbrev CP2 := CP 2
noncomputable instance cpTopologicalSpace (n : ℕ) : TopologicalSpace (CP n) :=
  inferInstanceAs (TopologicalSpace (Quotient (unitComplexOrbitRel n)))
noncomputable def unitNormalize (n : ℕ) (v : Fin (n+1) → ℂ)
    (hv : v ≠ 0) : UnitVector n :=
  ⟨(‖v‖ : ℂ)⁻¹ • v, by
    rw [norm_smul]
    simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)⟩
noncomputable def projectivizeVector (n : ℕ)
    (v : Fin (n+1) → ℂ) (hv : v ≠ 0) : CP n :=
  Quotient.mk (unitComplexOrbitRel n) (unitNormalize n v hv)

end Geometry.Equichordal
