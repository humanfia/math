import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler.ChartIndex
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler.Transition
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler
open LevelCrossings Polynomial LaurentPolynomial
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartComplex
open scoped LaurentPolynomial
universe u
noncomputable section
variable {k : Type u} [Field k]
private def evalUnit {D : Type*} [CommRing D] [Algebra k D] (a : Dˣ) : k[T;T⁻¹] →ₐ[k] D where
  __ := LaurentPolynomial.eval₂ (algebraMap k D) a
  commutes' r := LaurentPolynomial.eval₂_C _ _ r
def laurentDefect (p : ℕ) (Q : k[X]) (u : (AdjoinRoot Q)ˣ) :
    LaurentPair k →ₗ[k] AdjoinRoot Q :=
  (evalUnit u).toLinearMap.comp (LinearMap.snd k _ _) -
    (evalUnit (u^p)).toLinearMap.comp (LinearMap.fst k _ _)
theorem laurentDefect_apply (p : ℕ) (Q : k[X]) (u : (AdjoinRoot Q)ˣ) (w : LaurentPair k) :
    laurentDefect p Q u w = evalUnit (k := k) u w.2 - evalUnit (k := k) (u^p) w.1 := rfl
theorem defect_polynomial (p : ℕ) (Q : k[X]) (u : (AdjoinRoot Q)ˣ) (hu : u.val = AdjoinRoot.root Q)
    (z : PolyPair k) : laurentDefect p Q u (pairMap (direct k) z) = defect p Q z := by
  rw [defect_apply,map_sub,← AdjoinRoot.aeval_eq,← AdjoinRoot.aeval_eq,Polynomial.aeval_comp]
  change LaurentPolynomial.eval₂ _ u z.2.toLaurent - LaurentPolynomial.eval₂ _ (u^p) z.1.toLaurent = _
  rw [eval₂_toLaurent,eval₂_toLaurent]
  simp [Units.val_pow_eq_pow_val,hu,Polynomial.aeval_def]
def multiplier (k : Type u) [Field k] (p : ℕ) : LaurentPair k := (T 1,T 1^p)
theorem multiplier_unit (p : ℕ) : IsUnit (multiplier k p) :=
  Prod.isUnit_iff.mpr ⟨isUnit_T 1,(isUnit_T 1).pow p⟩
private theorem defect_multiply (p : ℕ) (Q : k[X]) (u : (AdjoinRoot Q)ˣ) (w : LaurentPair k) (n : ℕ) :
    laurentDefect p Q u (w * multiplier k p ^ n) = laurentDefect p Q u w * (u.val^p)^n := by
  rw [laurentDefect_apply,laurentDefect_apply]
  have h₁ : (multiplier k p ^ n).1 = (T 1 : k[T;T⁻¹])^n := rfl
  have h₂ : (multiplier k p ^ n).2 = ((T 1 : k[T;T⁻¹])^p)^n := rfl
  have hT (v : (AdjoinRoot Q)ˣ) : evalUnit (k := k) v (T 1) = v.val := by
    exact (LaurentPolynomial.eval₂_T_n _ v 1).trans (pow_one _)
  simp only [Prod.snd_mul,Prod.fst_mul,h₁,h₂,map_mul,map_pow,hT,Units.val_pow_eq_pow_val]
  exact (sub_mul ..).symm
private theorem clear_one (w : k[T;T⁻¹]) {n : ℕ} (hn : ∃ q : k[X], w * T n = q.toLaurent)
    {m : ℕ} (hm : n ≤ m) : ∃ q : k[X], w * T m = q.toLaurent := by
  obtain ⟨q,hq⟩ := hn
  refine ⟨q * X^(m-n),?_⟩
  rw [map_mul,Polynomial.toLaurent_X_pow,← hq,mul_assoc,← T_add]
  congr 2
  omega
theorem clear_pair (p : ℕ) (hp : p ≠ 0) (w : LaurentPair k) :
    ∃ (n : ℕ) (z : PolyPair k), w * multiplier k p ^ n = pairMap (direct k) z := by
  obtain ⟨a,u,hu⟩ := exists_T_pow w.1
  obtain ⟨b,v,hv⟩ := exists_T_pow w.2
  let n := a+b
  obtain ⟨f,hf⟩ := clear_one w.1 ⟨u,hu.symm⟩ (show a≤n by dsimp [n]; omega)
  have hb : b ≤ n*p := (Nat.le_add_left b a).trans (Nat.le_mul_of_pos_right n (by omega))
  obtain ⟨g,hg⟩ := clear_one w.2 ⟨v,hv.symm⟩ hb
  refine ⟨n,(f,g),Prod.ext ?_ ?_⟩
  · change w.1*(T 1)^n = f.toLaurent
    simpa only [T_pow,mul_one] using hf
  · change w.2*((T 1)^p)^n = g.toLaurent
    simpa only [← pow_mul,T_pow,mul_one,Nat.mul_comm p n,Nat.cast_mul] using hg
variable {A O : Type u} [CommRing A] [CommRing O] [Algebra k A] [Algebra k O] [Algebra A O]
  [IsScalarTower k A O] {p : ℕ} {Q : k[X]} (e : A ≃ₐ[k] polynomialGluing p Q) (t : A)
  (he : e t = mark p Q) [IsLocalization.Away t O]
def directChart := (pairMap (direct k)).comp ((polynomialGluing p Q).val.comp e.toAlgHom)
include he in
theorem directChart_mark : directChart e t = multiplier k p := by
  change pairMap (direct k) (e t).val = _
  rw [he]
  apply Prod.ext
  · exact Polynomial.toLaurent_X
  · exact (map_pow Polynomial.toLaurent _ _).trans (congrArg (·^p) Polynomial.toLaurent_X)
def overlapMap : O →ₐ[k] LaurentPair k :=
  IsLocalization.Away.liftAlgHom t (f := directChart e) ((directChart_mark e t he).symm ▸ multiplier_unit p)
theorem overlapMap_algebraMap (a : A) : overlapMap e t he (algebraMap A O a) = directChart e a :=
  IsLocalization.Away.lift_eq t ((directChart_mark e t he).symm ▸ multiplier_unit p) a
theorem overlapMap_injective : Function.Injective (overlapMap (O := O) e t he) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj t x
  have H := congrArg (overlapMap e t he) ha
  rw [map_mul,hx,zero_mul,overlapMap_algebraMap] at H
  have hz : (e a).val = 0 := Prod.ext
    (Polynomial.toLaurent_injective (congrArg Prod.fst H.symm))
    (Polynomial.toLaurent_injective (congrArg Prod.snd H.symm))
  have h₀ : a = 0 := e.injective (Subtype.ext hz |>.trans (map_zero e).symm)
  rw [h₀,map_zero] at ha
  exact ((IsLocalization.Away.algebraMap_isUnit (S := O) t).pow n).mul_left_eq_zero.mp ha
theorem overlap_index (hp : p ≠ 0) (hQ : Q ≠ 0) (u : (AdjoinRoot Q)ˣ)
    (hu : u.val = AdjoinRoot.root Q) :
    IndexData (overlapMap (O := O) e t he).toLinearMap (-(Q.natDegree : ℤ)) := by
  let i := overlapMap (O := O) e t he
  let δ := laurentDefect p Q u
  have agree (z : PolyPair k) : δ (pairMap (direct k) z) = defect p Q z := defect_polynomial p Q u hu z
  have hs : Function.Surjective δ := fun a ↦ by
    obtain ⟨z,hz⟩ := defect_surjective p Q a
    exact ⟨_,(agree z).trans hz⟩
  have ht : i (algebraMap A O t) = multiplier k p :=
    (overlapMap_algebraMap e t he t).trans (directChart_mark e t he)
  have hδ : i.toLinearMap.range = δ.ker := by
    ext w
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj t x
      have eq := congrArg i ha
      rw [map_mul,map_pow,ht] at eq
      have H := congrArg δ eq
      change δ (i x * multiplier k p ^ n) = δ (i (algebraMap A O a)) at H
      rw [defect_multiply,overlapMap_algebraMap] at H
      change δ (i x) * _ = δ (pairMap (direct k) (e a).val) at H
      rw [agree,
        (defect_zero p Q _).mpr (e a).prop] at H
      exact ((u.isUnit.pow p).pow n).mul_left_eq_zero.mp H
    · intro hw
      obtain ⟨n,z,hz⟩ := clear_pair p hp w
      have H := congrArg δ hz
      rw [defect_multiply,show δ w = 0 from hw,zero_mul,agree] at H
      let a := e.symm ⟨z,(defect_zero p Q z).mp H.symm⟩
      let v := (IsLocalization.Away.algebraMap_isUnit (S := O) t).unit
      refine ⟨algebraMap A O a * ((↑v⁻¹ : O))^n,?_⟩
      apply ((multiplier_unit (k := k) p).pow n).mul_right_cancel
      change i (algebraMap A O a * (↑v⁻¹ : O)^n) * multiplier k p^n = w * multiplier k p^n
      rw [← ht,← map_pow,← map_mul,mul_assoc,← mul_pow]
      change i (algebraMap A O a * ((↑v⁻¹ : O)*v.val)^n) = _
      rw [Units.inv_mul,one_pow,mul_one,overlapMap_algebraMap,map_pow,ht,hz]
      change pairMap (direct k) (e (e.symm _)).val = _
      rw [e.apply_symm_apply]
  have := (AdjoinRoot.powerBasis hQ).finite
  have H := index_of_defect i.toLinearMap δ (overlapMap_injective e t he) hs hδ
  rw [(AdjoinRoot.powerBasis hQ).finrank,AdjoinRoot.powerBasis_dim] at H
  exact H
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler
