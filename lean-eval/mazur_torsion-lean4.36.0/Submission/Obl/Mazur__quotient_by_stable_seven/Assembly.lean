import Mathlib
import Submission.Lib.Velu
namespace Submission.Obl.Mazur__quotient_by_stable_seven
open WeierstrassCurve WeierstrassCurve.Affine Filter
open Submission.Lib.Velu
variable {K : Type*} [Field K] [DecidableEq K] {E : WeierstrassCurve K}
private theorem trace_add_mem (H : AddSubgroup E.toAffine.Point) [Fintype H]
    (P Q : E.toAffine.Point) (hP : P ∈ H) :
    traceCoords H (P + Q) = traceCoords H Q := by
  let e := Equiv.addLeft (⟨P, hP⟩ : H)
  have ht : ∑ T : H, coords ((P + Q) + T.val) = ∑ T : H, coords (Q + T.val) := calc
    _ = ∑ T : H, coords (Q + (e T).val) := by
      apply Finset.sum_congr rfl
      intro T _
      change coords ((P + Q) + T.val) = coords (Q + (P + T.val))
      rw [add_assoc, add_left_comm P]
    _ = _ := Equiv.sum_comp e (fun T : H => coords (Q + T.val))
  simp only [traceCoords, Finset.sum_sub_distrib, ht]
omit [DecidableEq K] in
theorem infinite_points (E : WeierstrassCurve K) [E.IsElliptic] [CharZero K]
    [IsAlgClosed K] : Infinite E.toAffine.Point := by
  apply Infinite.of_surjective (fun P : E.toAffine.Point => P.xRep 0)
  intro x
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq
    ((E.a₁ * x + E.a₃) ^ 2 + 4 * (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆))
    (by decide : 0 < 2)
  let y := (v - (E.a₁ * x + E.a₃)) / 2
  have he : E.toAffine.Equation x y := by
    rw [equation_iff]
    dsimp only [y]
    linear_combination hv / 4
  exact ⟨.mk he, rfl⟩
/-- Complete the affine traces at the kernel and extend secant addition to all pairs. -/
theorem hom_of_trace_secants (H : AddSubgroup E.toAffine.Point) [Fintype H]
    [Infinite E.toAffine.Point] (hell : (model E H).IsElliptic)
    (he : ∀ P : E.toAffine.Point, P ∉ H →
      (model E H).toAffine.Equation (traceCoords H P).1 (traceCoords H P).2)
    (hs : ∀ P : E.toAffine.Point, P ∉ H → ∀ᶠ Q in cofinite,
      let A := traceCoords H P
      let B := traceCoords H Q
      let m := (A.2 - B.2) / (A.1 - B.1)
      A.1 ≠ B.1 ∧ traceCoords H (P + Q) =
        (E.toAffine.addX A.1 B.1 m, E.toAffine.addY A.1 B.1 A.2 m))
    {W : WeierstrassCurve K} (hW : W = model E H) :
    ∃ f : E.toAffine.Point →+ W.toAffine.Point, f.ker = H ∧
      ∀ P : E.toAffine.Point, P ∉ H → coords (f P) = traceCoords H P := by
  subst W
  classical
  let f (P : E.toAffine.Point) : (model E H).toAffine.Point :=
    if hP : P ∈ H then 0 else .mk (he P hP)
  have hz (P : E.toAffine.Point) (hP : P ∈ H) : f P = 0 := dite_eq_left hP
  have ha (P : E.toAffine.Point) (hP : P ∉ H) : f P = .mk (he P hP) := dite_eq_right hP
  have hn : ∀ᶠ Q : E.toAffine.Point in cofinite, Q ∉ H := by
    apply eventually_cofinite.mpr
    convert Set.toFinite (H : Set E.toAffine.Point) using 1
    ext Q
    simp
  have hgeneric (P : E.toAffine.Point) : ∀ᶠ Q in cofinite, f (P + Q) = f P + f Q := by
    by_cases hP : P ∈ H
    · apply Eventually.of_forall
      intro Q
      rw [hz _ hP, zero_add]
      by_cases hQ : Q ∈ H
      · rw [hz _ (H.add_mem hP hQ), hz _ hQ]
      · have hPQ : P + Q ∉ H := fun h => hQ ((H.add_mem_cancel_left hP).mp h)
        rw [ha _ hPQ, ha _ hQ, Point.mk, Point.mk, Point.some.injEq]
        have hc := trace_add_mem H P Q hP
        exact ⟨congrArg Prod.fst hc, congrArg Prod.snd hc⟩
    · filter_upwards [hn, (add_right_injective P).tendsto_cofinite.eventually hn, hs P hP]
        with Q hQ hPQ hsec
      rcases hsec with ⟨hx, hc⟩
      rw [ha _ hPQ, ha _ hP, ha _ hQ]
      simp only [Point.mk, Point.add_of_X_ne hx, Point.some.injEq, slope_of_X_ne hx]
      exact ⟨congrArg Prod.fst hc, congrArg Prod.snd hc⟩
  have hadd (P Q : E.toAffine.Point) : f (P + Q) = f P + f Q := by
    have hshift := (add_right_injective Q).tendsto_cofinite.eventually (hgeneric P)
    obtain ⟨S, h₁, h₂, h₃⟩ := ((hgeneric (P + Q)).and ((hgeneric Q).and hshift)).exists
    apply add_right_cancel (b := f S)
    rw [← h₁, add_assoc P, h₃, h₂, add_assoc]
  refine ⟨AddMonoidHom.mk' f hadd, ?_, ?_⟩
  · ext P
    change f P = 0 ↔ P ∈ H
    refine ⟨fun h => ?_, hz P⟩
    by_contra hP
    rw [ha _ hP] at h
    exact Point.some_ne_zero _ h
  · intro P hP
    change coords (f P) = _
    rw [ha _ hP]
    rfl
end Submission.Obl.Mazur__quotient_by_stable_seven
