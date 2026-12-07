import Submission.P2M.Context_24ebd3e445204eb7987ee5ed5a564dac
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_homogeneous_scaling_iff
                                                               
                                                                          

open Geometry.Equichordal

private theorem unitVector_ne_zero (v : UnitVector 2) : v.val ≠ 0 := by
  intro h
  have hh := v.property
  simp [h] at hh

private theorem sphere_relation (b : ℂ) (u v : UnitVector 2) :
    CartesianProjectiveRelation b (Quotient.mk (unitComplexOrbitRel 2) u)
      (Quotient.mk (unitComplexOrbitRel 2) v) ↔
      CartesianHomogeneousEquationsOn b u.val v.val := by
  constructor
  · rintro ⟨u',v',hu,hv,h⟩
    have hu' := Quotient.eq.mp hu
    have hv' := Quotient.eq.mp hv
    rw [unitComplexOrbitRel, MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hu' hv'
    obtain ⟨a,ha⟩ := hu'
    obtain ⟨c,hc⟩ := hv'
    have hau := congrArg Subtype.val ha
    have hcv := congrArg Subtype.val hc
    change ((a.val : ℂ) • u.val) = u'.val at hau
    change ((c.val : ℂ) • v.val) = v'.val at hcv
    rw [← hau, ← hcv] at h
    exact (cartesian_homogeneous_scaling_iff b u.val v.val
      a.val c.val (Units.ne_zero a.val) (Units.ne_zero c.val)).mp h
  · intro h
    exact ⟨u,v,rfl,rfl,h⟩

theorem _root_.P2M_Sol_6a2bbae7eb27404b97d4b8bf550a4c5b.solution (b : ℂ) (p q : Fin 3 → ℂ) (hp : p ≠ 0) (hq : q ≠ 0) :
    CartesianProjectiveRelation b (projectivizeVector 2 p hp) (projectivizeVector 2 q hq) ↔
      CartesianHomogeneousEquationsOn b p q := by
  change CartesianProjectiveRelation b
    (Quotient.mk (unitComplexOrbitRel 2) (unitNormalize 2 p hp))
    (Quotient.mk (unitComplexOrbitRel 2) (unitNormalize 2 q hq)) ↔ _
  rw [sphere_relation]
  exact cartesian_homogeneous_scaling_iff b p q (‖p‖ : ℂ)⁻¹ (‖q‖ : ℂ)⁻¹
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hp)))
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hq)))

