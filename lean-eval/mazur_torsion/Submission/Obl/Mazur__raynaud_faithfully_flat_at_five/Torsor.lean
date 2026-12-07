import Mathlib
namespace Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
open WithConv TensorProduct Bialgebra
variable {k A B T S : Type*} [CommRing k] [CommRing A] [CommRing B]
  [CommRing T] [CommRing S] [HopfAlgebra k A] [HopfAlgebra k B] [Algebra k T] [Algebra k S]
private abbrev Point (k A T : Type*) [CommRing k] [CommRing A] [CommRing T]
    [Algebra k A] [Algebra k T] := WithConv (A →ₐ[k] T)
private def restrictPoint (φ : B →ₐc[k] A) : Point k A T →* Point k B T where
  toFun f := toConv (f.ofConv.comp φ.toAlgHom)
  map_mul' a b := congrArg toConv (AlgHom.convMul_comp_bialgHom_distrib a b φ)
  map_one' := by apply WithConv.ext; ext; simp [AlgHom.convOne_def, CoalgHomClass.counit_comp_apply]
private def mapPoint (h : T →ₐ[k] S) : Point k A T →* Point k A S where
  toFun f := toConv (h.comp f.ofConv)
  map_mul' a b := congrArg toConv (AlgHom.comp_convMul_distrib h a b)
  map_one' := by apply WithConv.ext; ext; simp [AlgHom.convOne_def]
@[instance_reducible] private noncomputable def pointGroup : Group (Point k A T) where
  __ := (inferInstance : Monoid (Point k A T))
  inv f := mapPoint f.ofConv (toConv (HopfAlgebra.antipodeAlgHom k A))
  inv_mul_cancel f := by
    let idP : Point k A A := toConv (AlgHom.id k A)
    have hid : mapPoint f.ofConv idP = f := by apply WithConv.ext; exact f.ofConv.comp_id
    have hh := congrArg (mapPoint f.ofConv (A := A)) (AlgHom.antipode_id_cancel (R := k) (A := A))
    rw [map_mul, map_one] at hh
    exact hid ▸ hh
attribute [local instance] pointGroup
set_option backward.isDefEq.respectTransparency false in
/-- The kernel pair of a homomorphism of affine group schemes is the product
of its source and its kernel, over the first copy of the source. -/
theorem kernel_pair_algebra [Algebra B A] [IsScalarTower k B A] (φ : B →ₐc[k] A)
    (hφ : ∀ b, φ b = algebraMap B A b) :
    let I := (RingHom.ker (counitAlgHom k B).toRingHom).map φ.toAlgHom.toRingHom
    Nonempty ((A ⊗[B] A) ≃ₐ[A] (A ⊗[k] (A ⧸ I))) := by
  let J := RingHom.ker (counitAlgHom k B).toRingHom
  let I := J.map φ.toAlgHom.toRingHom
  let C := A ⧸ I
  let D := A ⊗[B] A
  let T := A ⊗[k] C
  let q : A →ₐ[k] C := Ideal.Quotient.mkₐ k I
  let lD : Point k A D := toConv (IsScalarTower.toAlgHom k A D)
  let rD : Point k A D := toConv ((Algebra.TensorProduct.includeRight :
    A →ₐ[B] D).restrictScalars k)
  let lT : Point k A T := toConv (IsScalarTower.toAlgHom k A T)
  let rT : Point k A T := toConv ((Algebra.TensorProduct.includeRight : C →ₐ[k] T).comp q)
  have hD : restrictPoint φ lD = restrictPoint φ rD := by
    apply WithConv.ext
    ext b
    change (φ b) ⊗ₜ[B] (1:A) = (1:A) ⊗ₜ[B] (φ b)
    rw [hφ, Algebra.TensorProduct.tmul_one_eq_one_tmul]
  have hq (b : B) : q (φ b) = algebraMap k C (Coalgebra.counit (R := k) b) := by
    change Ideal.Quotient.mk I (φ b) = Ideal.Quotient.mk I (algebraMap k A _)
    apply Ideal.Quotient.eq.mpr
    change φ.toAlgHom b - algebraMap k A _ ∈ _
    rw [← φ.toAlgHom.commutes, ← map_sub]
    apply Ideal.mem_map_of_mem
    change (counitAlgHom k B) (b - algebraMap k B _) = 0
    simp
  have hT : restrictPoint φ rT = 1 := by
    apply WithConv.ext
    ext b
    change (Algebra.TensorProduct.includeRight : C →ₐ[k] T) (q (φ b)) = algebraMap k T _
    rw [hq, AlgHom.commutes]
    rfl
  let t := lT * rT
  let d := lD⁻¹ * rD
  have ht : restrictPoint φ t = restrictPoint φ lT := by simp [t, hT]
  have hd : restrictPoint φ d = 1 := by simp [d, hD]
  let t' : A →ₐ[B] T :=
    { t.ofConv.toRingHom with
      commutes' b := by
        have := DFunLike.congr_fun (congrArg WithConv.ofConv ht) b
        change t (φ b) = algebraMap A T (φ b) at this
        simpa only [hφ, ← IsScalarTower.algebraMap_apply] using! this }
  let f : D →ₐ[A] T := Algebra.TensorProduct.lift (Algebra.ofId A T) t' (fun _ _ ↦ .all ..)
  have hker : I ≤ RingHom.ker d.ofConv.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    have := DFunLike.congr_fun (congrArg WithConv.ofConv hd) b
    change d (φ b) = algebraMap k D (Coalgebra.counit b) at this
    change Coalgebra.counit (R := k) b = 0 at hb
    change d (φ b) = 0
    rw [this, hb, map_zero]
  let d' := Ideal.Quotient.liftₐ I d.ofConv hker
  let g : T →ₐ[A] D := Algebra.TensorProduct.lift (Algebra.ofId A D) d' (fun _ _ ↦ .all ..)
  have left (h : D →ₐ[A] T) : mapPoint (h.restrictScalars k) lD = lT := by
    apply WithConv.ext
    ext x
    exact h.commutes x
  have left' (h : T →ₐ[A] D) : mapPoint (h.restrictScalars k) lT = lD := by
    apply WithConv.ext
    ext x
    exact h.commutes x
  have hf : mapPoint (f.restrictScalars k) rD = t := by
    apply WithConv.ext
    ext a
    change f (1 ⊗ₜ[B] a) = t' a
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  have hg : mapPoint (g.restrictScalars k) rT = d := by
    apply WithConv.ext
    ext a
    change g (1 ⊗ₜ[k] q a) = d a
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_⟩
  · have he : mapPoint (f.restrictScalars k) (mapPoint (g.restrictScalars k) rT) = rT := by
      rw [hg, show d = lD⁻¹ * rD from rfl, map_mul, map_inv, left, hf]
      simp [t]
    ext a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) a
    exact DFunLike.congr_fun (congrArg WithConv.ofConv he) b
  · have he : mapPoint (g.restrictScalars k) (mapPoint (f.restrictScalars k) rD) = rD := by
      rw [hf, show t = lT * rT from rfl, map_mul, left', hg]
      simp [d]
    ext a
    exact DFunLike.congr_fun (congrArg WithConv.ofConv he) a
end Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
