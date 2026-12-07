import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertDivisor
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
variable {R A T U : Type u} [CommRing R] [CommRing T] [CommRing U] [CommRing A]
variable [Algebra R A] [Algebra R T] [Algebra R U]
private theorem quotient_square {B D : Type u} [CommRing B] [CommRing D]
    (f : B →+* D) (I : Ideal B) (J : Ideal D) (hJ : J = I.map f) :
    ∃ v : Spec (.of (D ⧸ J)) ⟶ Spec (.of (B ⧸ I)),
      IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) v
        (Spec.map (CommRingCat.ofHom f)) (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) := by
  let g := Ideal.quotientMap J f (Ideal.map_le_iff_le_comap.mp hJ.ge)
  refine ⟨Spec.map (CommRingCat.ofHom g), isPullback_SpecMap_of_isPushout _ _ _ _ ?_⟩
  refine IsPushout.mk' ?_ ?_ ?_
  · rfl
  · intro E a b ha _
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    exact congrArg CommRingCat.Hom.hom ha
  · intro E a b hab
    have hm : J ≤ RingHom.ker a.hom := by
      rw [hJ,Ideal.map_le_iff_le_comap]
      intro x hx
      change a (f x) = 0
      have h := congr($(hab) x)
      change a (f x) = b (Ideal.Quotient.mk I x) at h
      rw [h, (Ideal.Quotient.eq_zero_iff_mem).mpr hx, map_zero]
    let l := CommRingCat.ofHom (Ideal.Quotient.lift J a.hom hm)
    refine ⟨l,rfl,?_⟩
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    exact congrArg CommRingCat.Hom.hom hab
abbrev affineTest (R T : Type u) [CommRing R] [CommRing T] [Algebra R T] :
    Over (Spec (.of R)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R T)))
def testMap (h : T →ₐ[R] U) : affineTest R U ⟶ affineTest R T :=
  Over.homMk (Spec.map (CommRingCat.ofHom h.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext h.comp_algebraMap))
abbrev affineToBase (R A T : Type u) [CommRing R] [CommRing A] [CommRing T]
    [Algebra R A] [Algebra R T] :=
  Spec.map (CommRingCat.ofHom (algebraMap T (T ⊗[R] A)))
abbrev affineToOpen (R A T : Type u) [CommRing R] [CommRing A] [CommRing T]
    [Algebra R A] [Algebra R T] :=
  Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := T) (B := A)).toRingHom)
private theorem affine_square : IsPullback (affineToBase R A T) (affineToOpen R A T)
    (affineTest R T).hom (affineTest R A).hom := by
  apply (IsPullback.of_hasPullback (affineTest R T).hom (affineTest R A).hom).of_iso
    (pullbackSpecIso R T A) (.refl _) (.refl _) (.refl _) <;>
    simp [affineToBase,affineToOpen,affineTest]
/-- A fixed affine open of the curve over R. -/
structure AffineOpen (C : Over (Spec (.of R))) (A : Type u) [CommRing A] [Algebra R A] where
  j : Spec (.of A) ⟶ C.left
  openImmersion : IsOpenImmersion j
  over_base : j ≫ C.hom = (affineTest R A).hom
namespace AffineOpen
variable {C : Over (Spec (.of R))} (W : AffineOpen C A)
def intoCurve (T : Type u) [CommRing T] [Algebra R T] :
    Spec (.of (T ⊗[R] A)) ⟶ (C ⊗ affineTest R T).left :=
  pullback.lift (affineToOpen R A T ≫ W.j) (affineToBase R A T) (by
    rw [Category.assoc,W.over_base]; exact affine_square.w.symm)
@[reassoc] theorem intoCurve_fst :
    W.intoCurve T ≫ pullback.fst C.hom (affineTest R T).hom = affineToOpen R A T ≫ W.j :=
  pullback.lift_fst ..
@[reassoc] theorem intoCurve_snd :
    W.intoCurve T ≫ pullback.snd C.hom (affineTest R T).hom = affineToBase R A T :=
  pullback.lift_snd ..
theorem curve_square :
    IsPullback (W.intoCurve T) (affineToOpen R A T) (pullback.fst C.hom (affineTest R T).hom) W.j := by
  apply IsPullback.of_right (h₁₂ := pullback.snd C.hom (affineTest R T).hom)
    (h₂₂ := C.hom) (v₁₃ := (affineTest R T).hom) _ W.intoCurve_fst (IsPullback.of_hasPullback _ _).flip
  rw [W.intoCurve_snd,W.over_base]
  exact affine_square
theorem open_intoCurve : IsOpenImmersion (W.intoCurve T) :=
  MorphismProperty.of_isPullback W.curve_square.flip W.openImmersion
private theorem scalar_open (h : T →ₐ[R] U) :
    Spec.map (CommRingCat.ofHom (scalarMap (A := A) h).toRingHom) ≫ affineToOpen R A T =
      affineToOpen R A U := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  change scalarMap h (1 ⊗ₜ[R] z) = (1 : U) ⊗ₜ[R] z
  simp [scalarMap]
private theorem scalar_base (h : T →ₐ[R] U) :
    Spec.map (CommRingCat.ofHom (scalarMap (A := A) h).toRingHom) ≫ affineToBase R A T =
      affineToBase R A U ≫ (testMap h).left := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro t
  change scalarMap h (t ⊗ₜ[R] (1 : A)) = h t ⊗ₜ[R] 1
  simp [scalarMap]
theorem baseChange_square (h : T →ₐ[R] U) :
    IsPullback (W.intoCurve U) (Spec.map (CommRingCat.ofHom (scalarMap h).toRingHom))
      (C ◁ testMap h).left (W.intoCurve T) := by
  let σ := Spec.map (CommRingCat.ofHom (scalarMap (A := A) h).toRingHom)
  have e : W.intoCurve U ≫ (C ◁ testMap h).left = σ ≫ W.intoCurve T := by
    apply pullback.hom_ext
    · rw [Category.assoc, Over.whiskerLeft_left_fst, W.intoCurve_fst, Category.assoc,
        W.intoCurve_fst, ← Category.assoc, scalar_open]
    · rw [Category.assoc, Over.whiskerLeft_left_snd, W.intoCurve_snd_assoc, Category.assoc,
        W.intoCurve_snd, scalar_base]
  apply IsPullback.of_bot _ e W.curve_square
  rw [scalar_open, Over.whiskerLeft_left_fst]
  exact W.curve_square
variable {n : ℕ} {b : Fin n → A} [IsSeparated C.hom]
def ideal (p : Point R b T) := (p.immersion (W.intoCurve T)).ker
theorem ideal_baseChange (p : Point R b T) (h : T →ₐ[R] U) :
    (W.ideal p).comap (C ◁ testMap h).left = W.ideal (p.map b h) := by
  have := W.open_intoCurve (T := T)
  have := p.isClosedImmersion (W.intoCurve T) (pullback.snd C.hom (affineTest R T).hom) W.intoCurve_snd
  obtain ⟨z,hz⟩ := quotient_square (scalarMap (A := A) h).toRingHom p.ideal (p.map b h).ideal (ideal_map p h)
  exact ker_comap_of_isPullback (hz.paste_horiz (W.baseChange_square h))
variable [IsNoetherianRing R] [Algebra.FiniteType R A] {a : A}
variable (hu : (Polynomial.aeval (R := R) a).toRingHom.FormallyUnramified)
    (hf : (Polynomial.aeval (R := R) a).toRingHom.Flat)
include hu hf in
theorem isCartier (p : Point R (powers a n) T) : CartierIdeal.IsCartier (W.ideal p) := by
  have := W.open_intoCurve (T := T)
  have := p.isClosedImmersion (W.intoCurve T) (pullback.snd C.hom (affineTest R T).hom) W.intoCurve_snd
  exact p.isCartier _ p.ideal_fg hu hf
def lineClass (p : Point R (powers a n) T) : Picard.Group (C ⊗ affineTest R T).left :=
  CartierIdeal.lineClass _ (W.isCartier hu hf p)
theorem pull_lineClass (p : Point R (powers a n) T) (h : T →ₐ[R] U) :
    Picard.pull (C ◁ testMap h).left (W.lineClass hu hf p) = W.lineClass hu hf (p.map _ h) := by
  have e := W.ideal_baseChange p h
  have hc := W.isCartier hu hf (p.map _ h)
  exact (CartierIdeal.pull_lineClass (W.ideal p) (W.isCartier hu hf p) _ (e.symm ▸ hc)).trans
    (by unfold lineClass; congr 1)
end AffineOpen
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
