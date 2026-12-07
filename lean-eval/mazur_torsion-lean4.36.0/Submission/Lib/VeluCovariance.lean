-- Adapted from: here:o017
import Submission.Lib.ModularPolynomialChart
import Submission.Lib.Velu
import Submission.Lib.TateNormalForm.ChangePoints
namespace Submission.Lib.VeluCovariance
open WeierstrassCurve Submission.Lib.Velu Submission.Lib.TateNormalForm
section Change
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]
variable (C : VariableChange F) (E : WeierstrassCurve F) [E.IsElliptic]
omit [CharZero F] in
private theorem coeffTerm_change (P : (C • E).toAffine.Point) :
    coeffTerm E (variableChangePointEquiv C E P) =
      ((C.u : F) ^ 4 * (coeffTerm (C • E) P).1,
        (C.u : F) ^ 6 * (coeffTerm (C • E) P).2 + C.r * (C.u : F) ^ 4 * (coeffTerm (C • E) P).1) := by
  cases P with
  | zero => change (0, 0) = (_ * 0, _ * 0 + _ * 0); simp
  | some x y h =>
    rw [variableChangePointEquiv_some]
    delta coeffTerm
    simp only [variableChange_b₂, variableChange_b₄, variableChange_b₆,
      Units.val_inv_eq_inv_val, Prod.mk.injEq]
    constructor <;> field_simp <;> ring
/-- Vélu's quotient model commutes with an arbitrary Weierstrass change of variables. -/
theorem model_variableChange (H : AddSubgroup (C • E).toAffine.Point) [Fintype H]
    [Fintype (H.map (variableChangePointEquiv C E).toAddMonoidHom)] :
    C • model E (H.map (variableChangePointEquiv C E).toAddMonoidHom) = model (C • E) H := by
  let k : H ≃ H.map (variableChangePointEquiv C E).toAddMonoidHom :=
    ((variableChangePointEquiv C E).addSubgroupMap H).toEquiv
  have hv : ∑ Q : H.map (variableChangePointEquiv C E).toAddMonoidHom, (coeffTerm E Q.val).1 =
      (C.u : F) ^ 4 * ∑ Q : H, (coeffTerm (C • E) Q.val).1 := by
    rw [← k.sum_comp, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun Q _ => congrArg Prod.fst (coeffTerm_change C E Q))
  have hw : ∑ Q : H.map (variableChangePointEquiv C E).toAddMonoidHom, (coeffTerm E Q.val).2 =
      (C.u : F) ^ 6 * (∑ Q : H, (coeffTerm (C • E) Q.val).2) +
      C.r * (C.u : F) ^ 4 * (∑ Q : H, (coeffTerm (C • E) Q.val).1) := by
    rw [← k.sum_comp, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun Q _ => congrArg Prod.snd (coeffTerm_change C E Q))
  delta model
  ext <;> simp only [ variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, variableChange_b₂, Units.val_inv_eq_inv_val,
    Prod.fst_sum, Prod.snd_sum, hv, hw] <;> field_simp <;> ring
end Change
section Descent
variable {k K L : Type*} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
  [DecidableEq K] [DecidableEq L] (E : WeierstrassCurve k) (f : K →ₐ[k] L)
private theorem coeffTerm_map (P : (E.baseChange K).toAffine.Point) :
    coeffTerm (E.baseChange L) (Affine.Point.map f P) =
      (f (coeffTerm (E.baseChange K) P).1, f (coeffTerm (E.baseChange K) P).2) := by
  have h₂ : f (E.baseChange K).b₂ = (E.baseChange L).b₂ := by
    rw [← E.map_baseChange f, map_b₂]; rfl
  have h₄ : f (E.baseChange K).b₄ = (E.baseChange L).b₄ := by
    rw [← E.map_baseChange f, map_b₄]; rfl
  have h₆ : f (E.baseChange K).b₆ = (E.baseChange L).b₆ := by
    rw [← E.map_baseChange f, map_b₆]; rfl
  cases P with
  | zero => change (0, 0) = (f 0, f 0); simp
  | some x y h =>
    rw [Affine.Point.map_some]
    delta coeffTerm
    simp only [map_add, map_mul, map_pow, map_ofNat, h₂, h₄, h₆]
/-- Vélu's quotient equation commutes with a field extension on which the
specified kernel is the image of the original finite group. -/
theorem model_map_of_equiv (H : AddSubgroup (E.baseChange K).toAffine.Point) [Fintype H]
    (H' : AddSubgroup (E.baseChange L).toAffine.Point) [Fintype H'] (e : H ≃ H')
    (he : ∀ Q, (e Q).val = Affine.Point.map f Q.val) :
    (model (E.baseChange K) H).map f.toRingHom = model (E.baseChange L) H' := by
  have hv : ∑ Q : H', (coeffTerm (E.baseChange L) Q.val).1 =
      f (∑ Q : H, (coeffTerm (E.baseChange K) Q.val).1) := by
    rw [← e.sum_comp, map_sum]
    exact Finset.sum_congr rfl fun Q _ => (he Q) ▸ congrArg Prod.fst (coeffTerm_map E f Q)
  have hw : ∑ Q : H', (coeffTerm (E.baseChange L) Q.val).2 =
      f (∑ Q : H, (coeffTerm (E.baseChange K) Q.val).2) := by
    rw [← e.sum_comp, map_sum]
    exact Finset.sum_congr rfl fun Q _ => (he Q) ▸ congrArg Prod.snd (coeffTerm_map E f Q)
  have hB : f (E.baseChange K).b₂ = (E.baseChange L).b₂ := by
    rw [← E.map_baseChange f, map_b₂]; rfl
  delta model
  ext <;> simp only [ map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, Prod.fst_sum, Prod.snd_sum,
    hv, hw, map_sub, map_mul, map_div₀, map_ofNat, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hB]
    <;> simp [baseChange, f.commutes]
/-- The entire Vélu equation descends when its geometric kernel is Galois stable. -/
theorem exists_model_of_stable [IsGalois k K]
    (H : AddSubgroup (E.baseChange K).toAffine.Point) [Fintype H]
    (hs : ∀ (σ : K ≃ₐ[k] K) (P : H), Affine.Point.map σ.toAlgHom P.val ∈ H) :
    ∃ W : WeierstrassCurve k, W.baseChange K = model (E.baseChange K) H := by
  let D := model (E.baseChange K) H
  have fixed (σ : K ≃ₐ[k] K) : D.map σ.toRingHom = D := by
    let g : H → H := fun P => ⟨Affine.Point.map σ.toAlgHom P.val, hs σ P⟩
    have hi : Function.Injective g := fun P Q h => Subtype.ext
      (Affine.Point.map_injective σ.toAlgHom (congrArg Subtype.val h))
    let e : H ≃ H := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hi)
    exact model_map_of_equiv E σ.toAlgHom H H e (fun _ => rfl)
  have lift (c : WeierstrassCurve K → K) (hc : ∀ σ : K ≃ₐ[k] K, σ (c D) = c (D.map σ.toRingHom)) :
      ∃ a : k, algebraMap k K a = c D := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    rw [hc, fixed]
  obtain ⟨a₄, h₄⟩ := lift WeierstrassCurve.a₄ (fun _ => rfl)
  obtain ⟨a₆, h₆⟩ := lift WeierstrassCurve.a₆ (fun _ => rfl)
  exact ⟨⟨E.a₁, E.a₂, E.a₃, a₄, a₆⟩, WeierstrassCurve.ext rfl rfl rfl h₄ h₆⟩
/-- Under any embedding of the algebraic field, Vélu's model of a stable
finite cyclic kernel is a base change from the original ground field. -/
theorem exists_model_of_stable_cyclic [IsGalois k K] (T : (E.baseChange K).toAffine.Point)
    (hord : addOrderOf T ≠ 0)
    (hs : ∀ σ : K ≃ₐ[k] K, Affine.Point.map σ.toAlgHom T ∈ AddSubgroup.zmultiples T)
    [Fintype (AddSubgroup.zmultiples (Affine.Point.map f T))] :
    ∃ W : WeierstrassCurve k, W.baseChange L = model (E.baseChange L)
      (AddSubgroup.zmultiples (Affine.Point.map f T)) := by
  let H := AddSubgroup.zmultiples T
  let g := Affine.Point.map (W' := E.toAffine) f
  let _ : Finite H := Nat.finite_of_card_ne_zero (by simpa only [H, Nat.card_zmultiples] using hord)
  let _ : Fintype H := Fintype.ofFinite H
  obtain ⟨W, hW⟩ := exists_model_of_stable E H fun σ P => by
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp P.property
    rw [← hm, map_zsmul]
    exact H.zsmul_mem (hs σ) m
  refine ⟨W, ?_⟩
  rw [← W.map_baseChange f, hW]
  let e := (H.equivMapOfInjective g (Affine.Point.map_injective f)).toEquiv.trans
    (Equiv.subtypeEquivRight fun x => show x ∈ H.map g ↔ x ∈ AddSubgroup.zmultiples (g T) by
      rw [g.map_zmultiples])
  exact model_map_of_equiv E f H _ e fun _ => rfl
/-- A modular relation for the quotient equation after a field embedding
provides a root in the ground field when the geometric kernel is stable. -/
theorem exists_root_of_stable_cyclic [IsGalois k K] [E.IsElliptic]
    (T : (E.baseChange K).toAffine.Point) (hord : addOrderOf T ≠ 0)
    (hs : ∀ σ : K ≃ₐ[k] K, Affine.Point.map σ.toAlgHom T ∈ AddSubgroup.zmultiples T)
    [Fintype (AddSubgroup.zmultiples (Affine.Point.map f T))] (P : Polynomial (Polynomial ℤ))
    (hP : let D := model (E.baseChange L) (AddSubgroup.zmultiples (Affine.Point.map f T))
          Submission.Lib.ModularPolynomialChart.bivarEval P (algebraMap k L E.j) (D.c₄ ^ 3 / D.Δ) = 0) :
    ∃ b : k, (P.map (Polynomial.eval₂RingHom (Int.castRingHom k) E.j)).IsRoot b := by
  obtain ⟨W, hW⟩ := exists_model_of_stable_cyclic E f T hord hs
  refine ⟨W.c₄ ^ 3 / W.Δ, ?_⟩
  rw [Polynomial.IsRoot.def, Polynomial.eval_map]
  change Submission.Lib.ModularPolynomialChart.bivarEval P E.j (W.c₄ ^ 3 / W.Δ) = 0
  apply (algebraMap k L).injective
  rw [Submission.Lib.ModularPolynomialChart.map_bivarEval, map_div₀, map_pow, map_zero,
    ← W.map_c₄ (algebraMap k L), ← W.map_Δ (algebraMap k L)]
  change Submission.Lib.ModularPolynomialChart.bivarEval P _ ((W.baseChange L).c₄ ^ 3 / (W.baseChange L).Δ) = 0
  rwa [hW]
end Descent
end Submission.Lib.VeluCovariance
