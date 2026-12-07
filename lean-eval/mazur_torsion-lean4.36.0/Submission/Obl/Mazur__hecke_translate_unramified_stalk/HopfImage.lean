import Submission.Obl.Mazur__raynaud_faithfully_flat_at_five.Detection
import Mathlib.RingTheory.HopfAlgebra.Quotient
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk.HopfImage
open Bialgebra Coalgebra HopfAlgebra WithConv TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k A B : Type*} [Field k] [CommRing B] [CommRing A]
variable [HopfAlgebra k B] [HopfAlgebra k A] (φ : B →ₐc[k] A)
private theorem map_antipode (x : B) : φ (antipode k x) = antipode k (φ x) := by
  have l := congrArg (φ.toAlgHom.convPostcomp (C := B)) (LinearMap.antipode_mul_id (R := k) (C := B))
  have r := congrArg (φ.toCoalgHom.convPrecomp (A := A)) (LinearMap.id_mul_antipode (R := k) (C := A))
  rw [map_mul, map_one] at l r
  have h := left_inv_eq_right_inv (a := toConv φ.toLinearMap) l r
  exact DFunLike.congr_fun (congrArg ofConv h) x
/-- Over a field the kernel of a commutative Hopf algebra map is a Hopf ideal. -/
theorem kernel_isHopfIdeal : (RingHom.ker φ.toAlgHom).IsHopfIdeal k := by
  let I := RingHom.ker φ.toAlgHom
  let q := Ideal.Quotient.mkₐ k I
  let j := Ideal.kerLiftAlg φ.toAlgHom
  have fact (z : B ⊗[k] B) :
      map j.toLinearMap j.toLinearMap (map q.toLinearMap q.toLinearMap z) =
      map φ.toLinearMap φ.toLinearMap z := by
    exact (LinearMap.congr_fun (map_comp j.toLinearMap j.toLinearMap q.toLinearMap q.toLinearMap) z).symm
  have hI : (I.restrictScalars k).IsCoideal := {
    counit_eq_zero := by
      intro x hx
      rw [← CoalgHomClass.counit_comp_apply φ, show φ x = 0 from hx, map_zero]
    map_mkQ_comul_eq_zero := by
      intro x hx
      change map q.toLinearMap q.toLinearMap (comul x) = 0
      apply map_injective_of_flat_flat j.toLinearMap j.toLinearMap
        (Ideal.kerLiftAlg_injective φ.toAlgHom) (Ideal.kerLiftAlg_injective φ.toAlgHom)
      rw [fact, map_zero]
      exact (CoalgHomClass.map_comp_comul_apply φ x).trans (by rw [show φ x = 0 from hx, map_zero]) }
  exact {
    antipode_mem := by
      intro x hx
      change φ (antipode k x) = 0
      rw [map_antipode, show φ x = 0 from hx, map_zero] }
private def inclusion [hI : (RingHom.ker φ.toAlgHom).IsHopfIdeal k] :
    B ⧸ RingHom.ker φ.toAlgHom →ₐc[k] A := by
  let I := RingHom.ker φ.toAlgHom
  let q := Ideal.Quotient.mkₐ k I
  let j := Ideal.kerLiftAlg φ.toAlgHom
  refine BialgHom.ofAlgHom j (AlgHom.ext fun z ↦ ?_) (AlgHom.ext fun z ↦ ?_)
  · obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective (I := I) z
    exact CoalgHomClass.counit_comp_apply φ x
  · obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective (I := I) z
    change map j.toLinearMap j.toLinearMap (map q.toLinearMap q.toLinearMap (comul x)) = comul (φ x)
    exact (LinearMap.congr_fun (map_comp j.toLinearMap j.toLinearMap q.toLinearMap q.toLinearMap)
      (comul x)).symm.trans (CoalgHomClass.map_comp_comul_apply φ x)
/-- If all primitive and group-like functions lying in the image are trivial,
the homomorphism of group schemes is the constant identity homomorphism. -/
theorem eq_counit_of_character_tests [IsAlgClosed k] [FiniteDimensional k B] [IsCocomm k B]
    (prim : ∀ x : A, x ∈ Set.range φ → IsPrimitiveElem k x → x = 0)
    (grp : ∀ g : A, g ∈ Set.range φ → IsGroupLikeElem k g → g = 1) (b : B) :
    φ b = algebraMap k A (counit (R := k) b) := by
  let I := RingHom.ker φ.toAlgHom
  have : I.IsHopfIdeal k := kernel_isHopfIdeal φ
  let D := B ⧸ I
  let q := Bialgebra.Quotient.mkBialgHom (R := k) I
  let j := inclusion φ
  have hj : Function.Injective j := Ideal.kerLiftAlg_injective φ.toAlgHom
  have hr (x : D) : j x ∈ Set.range φ := by
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective (I := I) x
    exact ⟨b,rfl⟩
  have : IsCocomm k D := by
    constructor
    apply LinearMap.ext
    intro x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective (I := I) x
    change (TensorProduct.comm k D D) (map q.toLinearMap q.toLinearMap (comul b)) = _
    rw [← map_comm, comm_comul]
    rfl
  have hi := Submission.Obl.Mazur__raynaud_faithfully_flat_at_five.injective_of_character_tests
    (counitBialgHom k D) (fun x hx _ ↦ hj ((prim _ (hr x) (by
      simpa only [map_one] using hx.map j)).trans (map_zero j).symm))
    (fun x hx _ ↦ hj ((grp _ (hr x) (hx.map j)).trans (map_one j).symm))
  have he : q b = algebraMap k D (counit (R := k) b) := hi (by
    rw [counitBialgHom_apply, CoalgHomClass.counit_comp_apply q, AlgHomClass.commutes]
    rfl)
  exact (congrArg j he).trans (j.toAlgHom.commutes _)
end
end Submission.Obl.Mazur__hecke_translate_unramified_stalk.HopfImage
