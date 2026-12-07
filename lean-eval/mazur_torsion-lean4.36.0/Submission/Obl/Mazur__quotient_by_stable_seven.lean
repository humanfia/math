import ChallengeDeps
import Submission.Obl.Mazur__quotient_by_stable_seven.Assembly
import Submission.Obl.Mazur__quotient_by_stable_seven.Descent
import Submission.Obl.Mazur__quotient_by_stable_seven.Geometry
import Submission.Lib.VeluSevenPoints.Trace
namespace Submission.Obl.Mazur__quotient_by_stable_seven
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open Submission.Lib.VeluSevenChart Submission.Lib.VeluSevenPoints Submission.Lib.TateNormalForm
theorem geometry_of_seven {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (E : WeierstrassCurve K) [E.IsElliptic] (R : E.toAffine.Point) (h7 : addOrderOf R = 7) :
    ∀ [Fintype (AddSubgroup.zmultiples R)], Geometry E (AddSubgroup.zmultiples R) := by
  intro _
  refine induction_on_chart
    (fun W P => ∀ [Fintype (AddSubgroup.zmultiples P)], Geometry W (AddSubgroup.zmultiples P))
    ?_ ?_ E R h7
  · intro W _ C P hp hg _
    let H := AddSubgroup.zmultiples P
    have hfin : IsOfFinAddOrder P := addOrderOf_ne_zero_iff.mp (by omega)
    let : Fintype H := Fintype.ofEquiv _ (finEquivZMultiples hfin)
    exact of_change W C H _ (equiv_mem_zmultiples _ P) hg
  · intro t _ hb h ht _
    refine on_chart t (curve t) rfl _ ?_ (model_chart t hb h ht) ?_
    · rw [← Nat.card_eq_fintype_card, Nat.card_zmultiples, ht]
    · rintro (_ | ⟨x,y,hp⟩) hout
      · exact (hout (AddSubgroup.zero_mem _)).elim
      · exact ⟨den_ne_of_outside t hb h hp hout, trace_chart t hb h ht hp hout⟩
end Submission.Obl.Mazur__quotient_by_stable_seven
open WeierstrassCurve WeierstrassCurve.Affine
open Submission.Obl.Mazur__quotient_by_stable_seven
theorem Submission.Mazur.quotient_by_stable_seven : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] [DecidableEq (AlgebraicClosure ℚ)] (R : WeierstrassCurve.Affine.Point (E.baseChange (AlgebraicClosure ℚ))), addOrderOf R = 7 → (∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, WeierstrassCurve.Affine.Point.map σ.toAlgHom R ∈ AddSubgroup.zmultiples R) → ∃ (W : WeierstrassCurve ℚ) (_ : W.IsElliptic) (φ : WeierstrassCurve.Affine.Point (E.baseChange (AlgebraicClosure ℚ)) →+ WeierstrassCurve.Affine.Point (W.baseChange (AlgebraicClosure ℚ))), φ.ker = AddSubgroup.zmultiples R ∧ ∀ (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (T : WeierstrassCurve.Affine.Point (E.baseChange (AlgebraicClosure ℚ))), WeierstrassCurve.Affine.Point.map σ.toAlgHom (φ T) = φ (WeierstrassCurve.Affine.Point.map σ.toAlgHom T) := by
  intro E _ _ R hR hs
  let K := AlgebraicClosure ℚ
  let S := E.baseChange K
  have : S.IsElliptic := inferInstanceAs (E.map (algebraMap ℚ K)).IsElliptic
  let H := AddSubgroup.zmultiples R
  have hfin : IsOfFinAddOrder R := addOrderOf_ne_zero_iff.mp (by omega)
  let : Fintype H := Fintype.ofEquiv _ (finEquivZMultiples hfin)
  have : Infinite S.toAffine.Point := infinite_points S
  have hH (σ : K ≃ₐ[ℚ] K) (P : S.toAffine.Point) (hP : P ∈ H) :
      Point.map σ.toAlgHom P ∈ H := by
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hP
    rw [map_zsmul]
    exact H.zsmul_mem (hs σ) n
  obtain ⟨W, hW⟩ := descends_model E H hH
  have g : Geometry S H := geometry_of_seven S R hR
  have hEll : W.IsElliptic := by
    rw [isElliptic_iff, isUnit_iff_ne_zero]
    intro h
    have hΔ := isUnit_iff_ne_zero.mp ((isElliptic_iff _).mp g.smooth)
    apply hΔ
    rw [← hW, WeierstrassCurve.baseChange, map_Δ, h, map_zero]
  obtain ⟨f, hk, ht⟩ := hom_of_trace_secants H g.smooth g.equation g.secant hW
  exact ⟨W, hEll, f, hk, equivariant_of_trace E H hH W f hk ht⟩
