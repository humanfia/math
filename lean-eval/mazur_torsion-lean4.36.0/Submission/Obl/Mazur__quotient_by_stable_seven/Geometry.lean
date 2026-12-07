import Submission.Lib.VeluChange
import Submission.Lib.VeluSevenSecant.Secant
namespace Submission.Obl.Mazur__quotient_by_stable_seven
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point Filter
open Submission.Lib.Velu Submission.Lib.VeluChange Submission.Lib.VeluSevenChart
open Submission.Lib.TateNormalForm
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
structure Geometry (E : WeierstrassCurve K) (H : AddSubgroup E.toAffine.Point) [Fintype H] : Prop where
  smooth : (model E H).IsElliptic
  equation : ∀ P ∉ H, (model E H).toAffine.Equation (traceCoords H P).1 (traceCoords H P).2
  secant : ∀ P ∉ H, ∀ᶠ Q in cofinite, let A := traceCoords H P; let B := traceCoords H Q
    let l := (A.2-B.2)/(A.1-B.1)
    A.1 ≠ B.1 ∧ traceCoords H (P+Q) =
      (E.toAffine.addX A.1 B.1 l, E.toAffine.addY A.1 B.1 A.2 l)
omit [CharZero K] [DecidableEq K] in
private theorem chart_discriminants (t : K) :
    (⟨0,qa t,0,qb t,qc t⟩ : WeierstrassCurve K).Δ =
      4096*(t*(t-1))^7*(t^3-8*t^2+5*t+1) ∧
    (⟨0,qa t,0,newB t,newC t⟩ : WeierstrassCurve K).Δ =
      4096*(t*(t-1))*(t^3-8*t^2+5*t+1)^7 := by
  simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, newB, newC, totalT, totalW, vw,
    vt, vu, cubic, qa, qb, qc, q₁, q₂, tb, tc]
  constructor <;> ring
theorem on_chart (t : K) (E : WeierstrassCurve K) [E.IsElliptic]
    (hE : E = ⟨0,qa t,0,qb t,qc t⟩) (H : AddSubgroup E.toAffine.Point) [Fintype H]
    (hc : Fintype.card H = 7) (hmodel : model E H = ⟨0,qa t,0,newB t,newC t⟩)
    (hform : ∀ P ∉ H, den t (coords P).1 ≠ 0 ∧ traceCoords H P =
      (imageX t (coords P).1, imageY t (coords P).1 (coords P).2)) : Geometry E H := by
  refine ⟨?_, ?_, Submission.Lib.VeluSevenSecant.chart_secant t E hE H hc hform⟩
  · have hΔ := isUnit_iff_ne_zero.mp E.isUnit_Δ
    rw [hE, (chart_discriminants t).1] at hΔ
    rw [hmodel, isElliptic_iff, isUnit_iff_ne_zero, (chart_discriminants t).2]
    simpa [mul_ne_zero_iff] using hΔ
  · rintro (_ | ⟨x,y,h⟩) hp
    · exact (hp H.zero_mem).elim
    obtain ⟨hd, hh⟩ := hform _ hp
    have he := (equation_iff ..).mp h.1
    have hy : y^2 = cubic (qa t) (qb t) (qc t) x := by simpa [hE,cubic] using he
    rw [hmodel, hh, equation_iff]
    simpa [cubic, coords] using image_equation (t := t) (x := x) hd hy
omit [CharZero K] in
theorem of_change (E : WeierstrassCurve K) [E.IsElliptic] (C : VariableChange K)
    (H : AddSubgroup (C • E).toAffine.Point) (J : AddSubgroup E.toAffine.Point) [Fintype H]
    [Fintype J] (hmem : ∀ P, P ∈ H ↔ variableChangePointEquiv C E P ∈ J)
    (g : Geometry (C • E) H) : Geometry E J := by
  let e := variableChangePointEquiv C E
  have hmodel := model_change C E H J hmem
  have tr (P : (C • E).toAffine.Point) (hp : P ∉ H) :
      traceCoords J (e P) = oldCoords C (traceCoords H P) := traceCoords_change C E H J hmem P hp
  constructor
  · have hd := isUnit_iff_ne_zero.mp ((isElliptic_iff _).mp g.smooth)
    rw [hmodel, variableChange_Δ] at hd
    exact (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hd))
  · intro T
    obtain ⟨P,rfl⟩ := e.surjective T
    intro hp
    have hP := (hmem P).not.mpr hp
    rw [tr P hP, oldCoords_equation, ← hmodel]
    exact g.equation P hP
  · intro T
    obtain ⟨P,rfl⟩ := e.surjective T
    intro hp
    have hP := (hmem P).not.mpr hp
    have hn : ∀ᶠ Q : (C • E).toAffine.Point in cofinite, Q ∉ H := by
      apply eventually_cofinite.mpr
      simpa using Set.toFinite (H : Set (C • E).toAffine.Point)
    have hg : ∀ᶠ Q in cofinite, let A := traceCoords J (e P); let B := traceCoords J (e Q)
        let l := (A.2-B.2)/(A.1-B.1)
        A.1 ≠ B.1 ∧ traceCoords J (e P+e Q) =
          (E.toAffine.addX A.1 B.1 l, E.toAffine.addY A.1 B.1 A.2 l) := by
      filter_upwards [g.secant P hP, hn, (add_right_injective P).tendsto_cofinite.eventually hn]
        with Q hsec hQ hPQ
      obtain ⟨hx,hy⟩ := hsec
      dsimp only
      rw [← map_add, tr P hP, tr Q hQ, tr _ hPQ, hy, oldCoords_secant C E _ _ hx]
      refine ⟨?_,rfl⟩
      simp [oldCoords, hx, C.u.ne_zero]
    filter_upwards [e.symm.injective.tendsto_cofinite.eventually hg] with Q hQ
    simpa only [Function.comp_apply, e.apply_symm_apply] using hQ
end Submission.Obl.Mazur__quotient_by_stable_seven
