import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood.QuotientFactor
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood.ChartGeometry
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood.OpenKernel
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open HilbertChart SemistablePicard
open scoped TensorProduct
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra AddCommGroup.toIntModule
attribute [local instance 2100] Algebra.toModule
set_option backward.isDefEq.respectTransparency false
variable (p : ℕ) [Fact p.Prime] {R k : Type} [CommRing R] [Field k] [Algebra R k]
abbrev fiberTestIso (p : ℕ) (R k : Type) [CommRing R] [CommRing k] [Algebra R k] :
    (fiber p k).left ≅ (fiber p R ⊗ affineTest R k).left :=
  (modular_change_cartesian p (algebraMap R k)).isoPullback
private theorem spec_comp_three {A B C D : CommRingCat} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D)
    {X : Scheme} (j : Spec A ⟶ X) :
    Spec.map c ≫ Spec.map b ≫ Spec.map a ≫ j = Spec.map (a ≫ b ≫ c) ≫ j := by
  simp only [Spec.map_comp,Category.assoc]
private theorem immersion_snd {R A T : Type} [CommRing R] [CommRing A] [CommRing T] [Algebra R A] [Algebra R T]
    {C : Over (Spec (.of R))} (W : AffineOpen C A) {n : ℕ} {b : Fin n → A} (h : Point R b T) :
    h.immersion (W.intoCurve T) ≫ pullback.snd C.hom (affineTest R T).hom =
      Spec.map (CommRingCat.ofHom (algebraMap T h.Quot)) := by
  change (Spec.map _ ≫ W.intoCurve T) ≫ _ = _
  rw [Category.assoc,W.intoCurve_snd]
  exact (Spec.map_comp _ _).symm
set_option maxHeartbeats 800000 in
theorem jet_factorization (s : finiteOrder p R) {n : ℕ} (h : Point R (powers (localizedParameter p R s) n) k)
    (v : finiteOrder p k →ₐ[k] h.Quot)
    (hv : v.toRingHom.comp (orderReduction p (algebraMap R k)).toRingHom = integralQuotientMap p s h) :
    (Spec.map (CommRingCat.ofHom v.toRingHom) ≫ (finiteMark p k).left) ≫ (fiberTestIso p R k).hom =
      h.immersion ((localizedOpen p R s).intoCurve k) := by
  let W := localizedOpen p R s
  let H := modular_change_cartesian p (algebraMap R k)
  let u := Spec.map (CommRingCat.ofHom v.toRingHom)
  let i := h.immersion (W.intoCurve k)
  let j := (finiteMark p k).left
  let G := Spec.map (CommRingCat.ofHom (integralQuotientMap p s h))
  have huR : u ≫ j ≫ ModularAdicPicard.change p (algebraMap R k) = G ≫ (finiteMark p R).left := by
    rw [show j ≫ ModularAdicPicard.change p (algebraMap R k) = _ from finiteMark_change p _,←Category.assoc]
    change (Spec.map _ ≫ Spec.map _) ≫ _ = _
    rw [←Spec.map_comp]
    exact congrArg (fun f ↦ Spec.map f ≫ (finiteMark p R).left) (CommRingCat.hom_ext hv)
  have hiR : i ≫ pullback.fst (fiber p R).hom (affineTest R k).hom = G ≫ (finiteMark p R).left := by
    change (Spec.map _ ≫ W.intoCurve k) ≫ _ = _
    rw [Category.assoc,W.intoCurve_fst]
    exact spec_comp_three
      (CommRingCat.ofHom (algebraMap (finiteOrder p R) (Localization.Away s)))
      (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := k) (B := Localization.Away s)).toRingHom)
      (CommRingCat.ofHom (Ideal.Quotient.mk h.ideal)) (finiteMark p R).left
  have huk : u ≫ j ≫ (fiber p k).hom = Spec.map (CommRingCat.ofHom (algebraMap k h.Quot)) := by
    rw [show j ≫ (fiber p k).hom = _ from (finiteMark p k).w]
    change Spec.map _ ≫ Spec.map _ = _
    rw [←Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext v.comp_algebraMap)
  have hik : i ≫ pullback.snd (fiber p R).hom (affineTest R k).hom = Spec.map (CommRingCat.ofHom (algebraMap k h.Quot)) :=
    immersion_snd W h
  have Efst : H.isoPullback.hom ≫ pullback.fst (fiber p R).hom (affineTest R k).hom =
      ModularAdicPicard.change p (algebraMap R k) := H.isoPullback_hom_fst
  have Esnd : H.isoPullback.hom ≫ pullback.snd (fiber p R).hom (affineTest R k).hom = (fiber p k).hom :=
    H.isoPullback_hom_snd
  apply pullback.hom_ext
  · change ((u ≫ j) ≫ H.isoPullback.hom) ≫ _ = i ≫ _
    exact (Category.assoc ..).trans ((congrArg ((u ≫ j) ≫ ·) Efst).trans
      ((Category.assoc ..).trans (huR.trans hiR.symm)))
  · change ((u ≫ j) ≫ H.isoPullback.hom) ≫ _ = i ≫ _
    exact (Category.assoc ..).trans ((congrArg ((u ≫ j) ≫ ·) Esnd).trans
      ((Category.assoc ..).trans (huk.trans hik.symm)))
set_option maxHeartbeats 600000 in
theorem fiber_ideal_power (hc : Function.Surjective (algebraMap R k)) (s : finiteOrder p R) {n : ℕ}
    (h : Point R (powers (localizedParameter p R s) n) k) (f : finiteOrder p k →+* k)
    [IsClosedImmersion (Spec.map (CommRingCat.ofHom f) ≫ (finiteMark p k).left)]
    (hJ : ∀ z, (1:k) ⊗ₜ[R] (algebraMap (finiteOrder p R) (Localization.Away s) z) ∈ h.ideal ↔
      orderReduction p (algebraMap R k) z ∈ (RingHom.ker f)^n) :
    ((localizedOpen p R s).ideal h).comap (fiberTestIso p R k).hom =
      (Spec.map (CommRingCat.ofHom f) ≫ (finiteMark p k).left).ker ^ n := by
  let W := localizedOpen p R s
  let E := fiberTestIso p R k
  let j := (finiteMark p k).left
  let i := h.immersion (W.intoCurve k)
  have := proper_fiber p R
  have := W.open_intoCurve (T := k)
  have : IsClosedImmersion i := h.isClosedImmersion (W.intoCurve k)
    (pullback.snd (fiber p R).hom (affineTest R k).hom) W.intoCurve_snd
  obtain ⟨v,hv,hker⟩ := special_quotient_factor p hc s h _ hJ
  let u := Spec.map (CommRingCat.ofHom v.toRingHom) ≫ j
  have hu : u ≫ E.hom = i := jet_factorization p s h v hv
  have e : u = i ≫ E.inv := by rw [←hu,Category.assoc,E.hom_inv_id,Category.comp_id]
  let sq : IsPullback u (𝟙 _) E.hom i := IsPullback.of_vert_isIso_mono ⟨by simpa only [Category.id_comp] using hu⟩
  have : IsClosedImmersion u := e ▸ inferInstanceAs (IsClosedImmersion (i ≫ E.inv))
  have := finiteMark_open p k
  change i.ker.comap E.hom = _
  rw [ker_comap_of_isPullback sq]
  exact ker_power_on_open j _ (CommRingCat.ofHom v.toRingHom) n hker
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood
