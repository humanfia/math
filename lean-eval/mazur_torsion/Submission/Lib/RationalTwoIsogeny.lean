import Submission.Lib.RationalTwoIsogeny.Basic
import Submission.Lib.TateNormalForm.ChangePoints
namespace Submission.Lib.RationalTwoIsogeny
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open Submission.Lib.TateNormalForm (variableChangePointEquiv variableChangePointEquiv_some)
/-- Put a rational marked involution at the origin of the target model of a
two-isogeny. Completing the square removes a₁ and a₃, and translation removes a₆. -/
private theorem exists_quotient_model (E : WeierstrassCurve ℚ) [E.IsElliptic] (T : E.toAffine.Point)
    (hn : T ≠ 0) (ht : T+T = 0) :
    ∃ (a b : ℚ), b ≠ 0 ∧ ∃ hd : a^2-4*b ≠ 0,
      ∃ e : (twoModel (-2*a) (a^2-4*b)).toAffine.Point ≃+ E.toAffine.Point,
        e (markedTwoPoint (-2*a) (a^2-4*b) hd) = T := by
  rcases T with _ | ⟨x,y,h⟩
  · exact (hn rfl).elim
  have hy := (some.inj (eq_neg_of_add_eq_zero_left ht)).2
  change y = -y-E.a₁*x-E.a₃ at hy
  let C : VariableChange ℚ := ⟨1,x,-E.a₁/2,y⟩
  let W := C • E
  let a := -W.a₂/2
  let b := (a^2-W.a₄)/4
  have hW : W = twoModel (-2*a) (a^2-4*b) := by
    ext
    · simp [W,C,variableChange_a₁,twoModel]; ring
    · dsimp only [twoModel,a]; ring
    · simp only [W,C,variableChange_a₃,inv_one,Units.val_one,one_pow,one_mul,twoModel]
      linear_combination hy
    · dsimp only [twoModel,b]; ring
    · simp only [W,C,variableChange_a₆,inv_one,Units.val_one,one_pow,one_mul,twoModel]
      linear_combination -(E.toAffine.equation_iff x y).mp h.1
  have hdisc : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  rw [hW,twoModel_discriminant,show (-2*a)^2-4*(a^2-4*b) = 16*b by ring] at hdisc
  have hb : b ≠ 0 := fun h0 => hdisc (by rw [h0]; ring)
  have hd : a^2-4*b ≠ 0 := fun h0 => hdisc (by rw [h0]; ring)
  have hns : W.toAffine.Nonsingular 0 0 := hW ▸ (nonsingular_zero.mpr ⟨rfl, Or.inr hd⟩)
  have hmap : variableChangePointEquiv C E (.some 0 0 hns) = .some x y h := by
    rw [variableChangePointEquiv_some]; simp [C]
  have lift (V : WeierstrassCurve ℚ) (hv : W = V) (hs : V.toAffine.Nonsingular 0 0) :
      ∃ e : V.toAffine.Point ≃+ E.toAffine.Point, e (.some 0 0 hs) = .some x y h := by
    subst V
    exact ⟨variableChangePointEquiv C E, hmap⟩
  exact ⟨a,b,hb,hd,lift _ hW (nonsingular_zero.mpr ⟨rfl, Or.inr hd⟩)⟩
/-- Independent rational points of orders 2 and n, with n even, give a
Galois-stable cyclic subgroup of order 2n on a two-isogenous rational curve. -/
theorem cyclic_isogeny_from_independent_two (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [DecidableEq K] (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) (hn : 0 < n)
    (heven : 2 ∣ n) (f : ZMod 2 × ZMod n →+ E.toAffine.Point) (hf : Function.Injective f) :
    ∃ W : WeierstrassCurve ℚ, W.IsElliptic ∧ ∃ R : (W.baseChange K).toAffine.Point,
      addOrderOf R = 2*n ∧ ∀ σ : K ≃ₐ[ℚ] K, Point.map σ.toAlgHom R ∈ AddSubgroup.zmultiples R := by
  let T := f (1,0)
  have hT : T ≠ 0 := by
    intro hz
    have h := hf (hz.trans (f.map_zero.symm))
    exact one_ne_zero (congrArg Prod.fst h)
  have hTwice : T+T = 0 := by
    rw [show T = _ from rfl, ← map_add]
    have h : ((1,0) : ZMod 2 × ZMod n) + (1,0) = 0 := Prod.ext (by change (1 : ZMod 2) + 1 = 0; decide) (zero_add _)
    rw [h, f.map_zero]
  obtain ⟨a,b,hb,hd,e,he⟩ := exists_quotient_model E T hT hTwice
  let S := twoModel a b
  let V := twoModel (-2*a) (a^2-4*b)
  have hS : S.IsElliptic := twoModel_isElliptic hb hd
  obtain ⟨π,U,hsur,hU,hker,himage,hgal⟩ := rational_two_isogeny (K := K) a b hb hd
  let ι := Point.baseChange (W' := V) ℚ K
  let j := ι.comp (e.symm.toAddMonoidHom.comp f)
  have hj : Function.Injective j := (Point.map_injective _).comp (e.symm.injective.comp hf)
  have hjT : j (1,0) = ι (markedTwoPoint (-2*a) (a^2-4*b) hd) := by
    change ι (e.symm T) = _
    rw [← he, e.symm_apply_apply]
  have hjfixed (z) (σ : K ≃ₐ[ℚ] K) : Point.map σ.toAlgHom (j z) = j z :=
    Point.map_baseChange σ.toAlgHom _
  let g := ((0,1) : ZMod 2 × ZMod n)
  have hng : addOrderOf g = n := by simp [g, Prod.addOrderOf_mk, ZMod.addOrderOf_one]
  obtain ⟨R,hR⟩ := hsur (j g)
  have horder : addOrderOf (π R) = n := hR ▸ (addOrderOf_injective j hj g).trans hng
  have hkill : π (n • R) = 0 := by rw [map_nsmul, ← horder]; exact addOrderOf_nsmul_eq_zero _
  have hnR : n • R ≠ 0 := by
    intro hz
    obtain ⟨m,heq⟩ := heven
    have h2 : 2 • (m • R) = 0 := by rw [← mul_smul, ← heq]; exact hz
    have hp : π (m • R) = j (m • g) := by rw [map_nsmul, hR, map_nsmul]
    rcases himage _ h2 with hh | hh
    · have hg : m • g = 0 := hj (hp.symm.trans (hh.trans j.map_zero.symm))
      have hdvd : n ∣ m := hng ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr hg
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd
    · have hg : m • g = (1,0) := hj (hp.symm.trans (hh.trans hjT.symm))
      have he' := congrArg Prod.fst hg
      change m • (0 : ZMod 2) = 1 at he'
      simp at he'
  have hnU : n • R = U := ((hker _).mp hkill).resolve_left hnR
  have hordR : addOrderOf R = 2*n := by
    have hdvd : n ∣ addOrderOf R := horder ▸ addOrderOf_map_dvd π R
    obtain ⟨k,hk⟩ := hdvd
    have h2n : (2*n) • R = 0 := by rw [mul_smul, hnU]; exact hU
    have hdiv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2n
    rw [hk, Nat.mul_comm 2] at hdiv
    rcases (Nat.dvd_prime Nat.prime_two).mp (Nat.dvd_of_mul_dvd_mul_left hn hdiv) with h | h
    · have hh : addOrderOf R = n := by simpa [h] using hk
      exact (hnR (hh ▸ addOrderOf_nsmul_eq_zero R)).elim
    · simpa [h, Nat.mul_comm] using hk
  refine ⟨S,hS,R,hordR,fun σ => ?_⟩
  have hdiff : π (Point.map σ.toAlgHom R - R) = 0 := by
    rw [map_sub, hgal, hR, hjfixed, sub_self]
  rcases (hker _).mp hdiff with hzero | hU'
  · rw [sub_eq_zero.mp hzero]
    exact AddSubgroup.mem_zmultiples R
  · rw [← hnU] at hU'
    rw [sub_eq_iff_eq_add.mp hU']
    exact (AddSubgroup.zmultiples R).add_mem ((AddSubgroup.zmultiples R).nsmul_mem
      (AddSubgroup.mem_zmultiples R) n) (AddSubgroup.mem_zmultiples R)
end Submission.Lib.RationalTwoIsogeny
