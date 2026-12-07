import Mathlib
-- Adapted from: here:root (x0001, 88852e7, Submission/Obl/Root/DoublingDescent.lean)
namespace Submission.Lib.TwoIsogenyDescent
open WeierstrassCurve.Affine
/-- Weak two-descent implies rank zero when torsion represents every class
modulo doubling. Northcott and the approximate parallelogram law supply finite
generation, so an infinite point group would have a quotient isomorphic to ℤ. -/
theorem finite_points_of_torsion_mod_doubles (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (h : ∀ P : E.toAffine.Point, ∃ T Q : E.toAffine.Point, IsOfFinAddOrder T ∧ P = T + 2 • Q) :
    Finite E.toAffine.Point := by
  classical
  let D := (nsmulAddMonoidHom (α := E.toAffine.Point) 2).range
  let A := AddCommGroup.torsion E.toAffine.Point
  have : Finite A := finite_torsion
  have hsur : Function.Surjective (fun T : A => QuotientAddGroup.mk' D T.1) := by
    intro q
    obtain ⟨P,rfl⟩ := QuotientAddGroup.mk'_surjective D q
    obtain ⟨T,Q,hT,hP⟩ := h P
    have hz : QuotientAddGroup.mk' D (2 • Q) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨Q,rfl⟩
    exact ⟨⟨T,hT⟩, by rw [hP, map_add, hz, add_zero]⟩
  have : Finite (E.toAffine.Point ⧸ D) := Finite.of_surjective _ hsur
  obtain ⟨C,hC⟩ := approx_parallelogram_law E.toAffine
  have : AddGroup.FG E.toAffine.Point := AddCommGroup.fg_of_descent' (h := Point.naiveHeight)
    (AddSubgroup.finiteIndex_of_finite_quotient (H := D))
    (fun P => Height.logHeight_nonneg P.xRep) hC
  obtain ⟨k,ι,_,p,hp,e,⟨φ⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod E.toAffine.Point
  cases k with
  | zero =>
    have (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
    have : Finite (DirectSum ι fun i => ZMod (p i ^ e i)) :=
      Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
    exact Finite.of_equiv _ (φ.trans AddEquiv.uniqueProd).symm.toEquiv
  | succ k =>
    let v : E.toAffine.Point →+ ℤ :=
      ((Finsupp.applyAddHom (M := ℤ) (0 : Fin (k+1))).comp (AddMonoidHom.fst _ _)).comp φ.toAddMonoidHom
    let P := φ.symm (Finsupp.single 0 1, 0)
    have hP : v P = 1 := by simp [P,v]
    obtain ⟨T,Q,hT,he⟩ := h P
    obtain ⟨n,hn,hnt⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hT
    have hzero := congrArg v hnt
    rw [map_nsmul, map_zero, nsmul_eq_mul] at hzero
    have hz : v T = 0 := (mul_eq_zero.mp hzero).resolve_left (by exact_mod_cast hn.ne')
    rw [he, map_add, hz, zero_add, map_nsmul, two_nsmul] at hP
    omega
end Submission.Lib.TwoIsogenyDescent
