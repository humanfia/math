import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.PrimaryChain
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
open AlgebraicGeometry CategoryTheory MonObj GrpObj
open Submission.Lib.PointedAlbanese Submission.Lib.GeometricDivisors
open Submission.Lib.PrimeEisensteinQuotient Submission.Lib.PrimaryHeckeDescent
open scoped CategoryTheory.Obj
attribute [local instance] AbelianScheme.commutative
set_option backward.isDefEq.respectTransparency false
noncomputable section
private abbrev Ω := AlgebraicClosure ℚ
private def domIso : Over.mk (geometricPoint ℚ) ≅ pointDomain ℚ Ω :=
  Over.isoMk (Iso.refl _) (by change 𝟙 _ ≫ geometricPoint ℚ ≫ 𝟙 _ = _; simp)
variable {A B : AbelianScheme baseQ} (s : A.group ⟶ B.group)
private def kerEquiv : (geometricMap s.hom.hom Ω).ker ≃* Multiplicative (onPoints s).ker where
  toFun x := Multiplicative.ofAdd ⟨Additive.ofMul (domIso.hom ≫ x.val), by
    change (domIso.hom ≫ x.val) ≫ s.hom.hom = 1
    rw [Category.assoc, show x.val ≫ s.hom.hom = 1 from x.property, comp_one]⟩
  invFun x := ⟨domIso.inv ≫ x.toAdd.val.toMul, by
    change (domIso.inv ≫ x.toAdd.val.toMul) ≫ s.hom.hom = 1
    rw [Category.assoc, show x.toAdd.val.toMul ≫ s.hom.hom = 1 from x.toAdd.property, comp_one]⟩
  left_inv x := Subtype.ext (domIso.inv_hom_id_assoc x.val)
  right_inv x := congrArg Multiplicative.ofAdd (Subtype.ext (congrArg Additive.ofMul
    (domIso.hom_inv_id_assoc x.toAdd.val.toMul)))
  map_mul' x y := congrArg Multiplicative.ofAdd (Subtype.ext (congrArg Additive.ofMul
    (comp_mul domIso.hom x.val y.val)))
private theorem kerEquiv_conj (σ : Galois) (z : (geometricMap s.hom.hom Ω).ker) :
    ((kerEquiv s (onKernel s.hom.hom σ z)).toAdd).val =
      galois A σ ((kerEquiv s z).toAdd).val := by
  apply Over.OverMorphism.ext
  change 𝟙 _ ≫ (Spec.map _ ≫ z.val.left) = Spec.map _ ≫ (𝟙 _ ≫ z.val.left)
  simp
private theorem injective_layer {G : Type*} [AddCommGroup G] (f : (onPoints s).ker →+ G)
    (hk : ∀ x : (onPoints s).ker, f x = 0 ↔ x.val ∈ (⊥ : AddSubgroup (geometricGroup A))) :
    Function.Injective f :=
  f.ker_eq_bot_iff.mp (eq_bot_iff.mpr fun x hx ↦ Subtype.ext ((hk x).mp hx))
private theorem character {ℓ : ℕ} [Fact ℓ.Prime] (layer : IsLayer ℓ ⊥ (onPoints s).ker) :
    ∃ χ : (geometricMap s.hom.hom Ω).ker ≃* rootsOfUnity ℓ Ω,
      (∀ (g : Gal(Ω/ℚ)) z, onKernel s.hom.hom g z = z) ∨ IsCyclotomic s.hom.hom χ := by
  rcases layer.2.2 with ⟨f,hf,hk,action⟩ | ⟨f,hf,hk,action⟩
  · let e := AddEquiv.ofBijective f ⟨injective_layer s f hk,hf⟩
    obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω ℓ
    let prim := hζ.isUnit_unit (NeZero.ne ℓ)
    let eζ := prim.zmodEquivZPowers.trans (MulEquiv.subgroupCongr prim.zpowers_eq).toAdditive
    refine ⟨(kerEquiv s).trans (e.trans eζ).toMultiplicativeLeft, Or.inl ?_⟩
    intro g z
    apply (kerEquiv s).injective
    apply congrArg Multiplicative.ofAdd
    exact injective_layer s f hk (action g _ _ (kerEquiv_conj s g z))
  · let e := AddEquiv.ofBijective f ⟨injective_layer s f hk,hf⟩
    refine ⟨(kerEquiv s).trans e.toMultiplicativeLeft, Or.inr ?_⟩
    intro g z
    exact Units.ext (action g _ _ (kerEquiv_conj s g z))
/-- The partial composites and the characters of their kernels give the
endpoint markings and layer identifications used in rational descent. -/
theorem prime_layer_chain_of_maps (h : A.group ⟶ B.group) (ℓ : ℕ) [Fact ℓ.Prime]
    (n : ℕ) (C : ℕ → AbelianScheme baseQ) (q : ∀ i, A.group ⟶ (C i).group)
    (s : ∀ i, (C i).group ⟶ (C (i+1)).group) (e : (C n).group ≅ B.group)
    (hi : IsIso (q 0)) (he : q n ≫ e.hom = h)
    (hfs : ∀ i, IsFinite (s i).hom.hom.left ∧ Surjective (s i).hom.hom.left)
    (step : ∀ i < n, q i ≫ s i = q (i+1) ∧ IsLayer ℓ ⊥ (onPoints (s i)).ker) :
    Nonempty (PrimeLayerChain h ℓ) := by
  have composite : ∀ k ≤ n, q 0 ≫ chainMap C s k = q k := by
    intro k
    induction k with
    | zero => exact fun _ ↦ Category.comp_id _
    | succ k ih =>
      intro hk
      rw [chainMap, ← Category.assoc, ih (by omega), (step k (by omega)).1]
  refine ⟨⟨C,s,fun i ↦ (hfs i).1,fun i ↦ (hfs i).2,n,(asIso (q 0)).symm,e,?_,
    fun i hi ↦ character _ (step i hi).2⟩⟩
  apply (cancel_epi (q 0)).mp
  rw [← Category.assoc,composite n le_rfl,he]
  simp
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
