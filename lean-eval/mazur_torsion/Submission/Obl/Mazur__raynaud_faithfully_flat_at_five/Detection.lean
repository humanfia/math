import Submission.Obl.Mazur__raynaud_faithfully_flat_at_five.FiniteAlgebra
namespace Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
open Module WithConv TensorProduct Coalgebra HopfAlgebra Bialgebra
variable {k A B : Type*} [Field k] [CommRing A] [CommRing B]
private abbrev ConvDual (k B : Type*) [Field k] [AddCommGroup B] [Module k B] :=
  WithConv (Dual k B)
variable [HopfAlgebra k B] [FiniteDimensional k B]
private noncomputable def represented (d : ConvDual k B →ₗ[k] k) : B :=
  (evalEquiv k B).symm (d.comp (WithConv.linearEquiv k _).symm.toLinearMap)
private lemma eval_represented (d : ConvDual k B →ₗ[k] k) (f : ConvDual k B) :
    f (represented d) = d f :=
  apply_evalEquiv_symm_apply k B f.ofConv _
private lemma dual_ext {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {x y : V} (h : ∀ f : ConvDual k V, f x = f y) : x = y := by
  apply (evalEquiv k V).injective
  ext f
  exact h (toConv f)
private noncomputable abbrev tensorEval (u v : ConvDual k B) :=
  LinearMap.mul' k k ∘ₗ TensorProduct.map u.ofConv v.ofConv
private lemma tensorEval_ext {x y : B ⊗[k] B} (h : ∀ u v : ConvDual k B,
    tensorEval u v x = tensorEval u v y) : x = y := by
  let β := Module.Free.chooseBasis k B
  let γ := β.tensorProduct β
  apply γ.repr.injective
  ext ⟨i,j⟩
  have heq (z : B ⊗[k] B) : γ.repr z (i,j) = tensorEval (toConv (β.coord i)) (toConv (β.coord j)) z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [γ, tensorEval, Module.Basis.coord_apply, mul_comm]
    | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]
  exact (heq x).trans ((h _ _).trans (heq y).symm)
private lemma groupLike_represented (χ : ConvDual k B →ₐ[k] k) :
    IsGroupLikeElem k (represented χ.toLinearMap) where
  counit_eq_one := (eval_represented χ.toLinearMap 1).trans χ.map_one
  comul_eq_tmul_self := by
    apply tensorEval_ext
    intro u v
    change (u*v) (represented χ.toLinearMap) = _
    rw [eval_represented]
    change χ (u*v) = u (represented χ.toLinearMap) * v (represented χ.toLinearMap)
    rw [map_mul, eval_represented, eval_represented]
    rfl
private lemma comul_represented_of_leibniz (χ : ConvDual k B →ₐ[k] k)
    (d : ConvDual k B →ₗ[k] k) (hd : ∀ a b, d (a*b) = χ a * d b + χ b * d a) :
    comul (R := k) (represented d) = represented χ.toLinearMap ⊗ₜ[k] represented d +
      represented d ⊗ₜ[k] represented χ.toLinearMap := by
  apply tensorEval_ext
  intro u v
  rw [map_add]
  change (u*v) (represented d) = u (represented χ.toLinearMap) * v (represented d) +
    u (represented d) * v (represented χ.toLinearMap)
  simp only [eval_represented, hd, AlgHom.toLinearMap_apply]
  ring
set_option backward.isDefEq.respectTransparency false in
/-- Injectivity of a finite bicommutative Hopf algebra map over an algebraically
closed field is detected on primitive elements and group-like elements. -/
theorem injective_of_character_tests [IsAlgClosed k] [Coalgebra.IsCocomm k B] [HopfAlgebra k A] [Coalgebra.IsCocomm k A]
    [FiniteDimensional k A] (φ : B →ₐc[k] A)
    (prim : ∀ x, IsPrimitiveElem k x → φ x = 0 → x = 0)
    (grp : ∀ g, IsGroupLikeElem k g → φ g = 1 → g = 1) :
    Function.Injective φ := by
  let ψ : ConvDual k A →ₐ[k] ConvDual k B := φ.toCoalgHom.convPrecomp
  have : FiniteDimensional k (ConvDual k B) :=
    Module.Finite.equiv (WithConv.linearEquiv k (Dual k B)).symm
  suffices h : Function.Surjective ψ by
    apply (LinearMap.dualMap_surjective_iff (f := φ.toLinearMap)).mp
    intro formB
    obtain ⟨formA, he⟩ := h (toConv formB)
    exact ⟨formA.ofConv, congrArg WithConv.ofConv he⟩
  apply surjective_of_points_and_tangents
  · intro χ ξ hχξ
    let x : GroupLike k B := ⟨_, groupLike_represented χ⟩
    let y : GroupLike k B := ⟨_, groupLike_represented ξ⟩
    have he : φ x.val = φ y.val := by
      apply dual_ext (k := k)
      intro a
      change (ψ a) (represented χ.toLinearMap) = (ψ a) (represented ξ.toLinearMap)
      rw [eval_represented, eval_represented]
      exact DFunLike.congr_fun hχξ a
    have hxy : (x * y⁻¹).val = (1 : B) := by
      apply grp _ (x * y⁻¹).isGroupLikeElem_val
      change φ (x.val * (y⁻¹).val) = _
      rw [map_mul, he, ← map_mul]
      exact (map_one φ) ▸ congrArg φ (congrArg GroupLike.val (mul_inv_cancel y))
    have h : x = y := by
      apply mul_inv_eq_one.mp
      exact GroupLike.val_injective hxy
    ext a
    exact (eval_represented χ.toLinearMap a).symm.trans
      ((congrArg (fun z : GroupLike k B ↦ a z.val) h).trans (eval_represented ξ.toLinearMap a))
  · intro χ d hd hφ
    let g : GroupLike k B := ⟨_, groupLike_represented χ⟩
    let w := represented d
    have hzero : φ w = 0 := by
      apply dual_ext (k := k)
      intro a
      change (ψ a) (represented d) = a.ofConv 0
      rw [eval_represented, map_zero]
      exact hφ a
    have hw : comul (R := k) w = g.val ⊗ₜ[k] w + w ⊗ₜ[k] g.val :=
      comul_represented_of_leibniz χ d hd
    have hinv : g.val * (g⁻¹).val = 1 := by
      exact congrArg GroupLike.val (mul_inv_cancel g)
    have hp : IsPrimitiveElem k (w * (g⁻¹).val) := by
      rw [isPrimitiveElem_iff_comul_eq_tmul_add_tmul, comul_mul, hw,
        (g⁻¹).isGroupLikeElem_val.comul_eq_tmul_self, add_mul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hinv]
    have hz := prim _ hp (by rw [map_mul, hzero, zero_mul])
    have hw0 : w = 0 := by
      calc w = w * ((g⁻¹).val * g.val) := by rw [mul_comm (g⁻¹).val, hinv, mul_one]
           _ = 0 := by rw [← mul_assoc, hz, zero_mul]
    ext a
    exact (eval_represented d a).symm.trans (by change a.ofConv w = 0; rw [hw0, map_zero])
end Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
