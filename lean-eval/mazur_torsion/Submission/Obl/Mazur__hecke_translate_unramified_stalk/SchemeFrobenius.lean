import Submission.Lib.FiniteProjectiveLineFiber.AffineClosedFiber
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk
open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open Submission.Lib.FiniteProjectiveLineFiber
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable (p : ℕ) [Fact p.Prime] {k : Type u} [Field k] [CharP k p]
private def powerHom (R : Type*) [CommRing R] (h : (p : R) = 0) : R →+* R where
  toFun x := x ^ p
  map_one' := one_pow _
  map_mul' x y := mul_pow x y p
  map_zero' := zero_pow (Nat.Prime.ne_zero Fact.out)
  map_add' x y := by
    nontriviality R
    have : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr h
    exact add_pow_char x y p
omit [Fact p.Prime] in
private theorem zero_open (X : Over (Spec (.of k))) (U : X.left.Opens) : (p : Γ(X.left, U)) = 0 := by
  let := openScalars X.hom U
  exact ((map_natCast (algebraMap k Γ(X.left, U)) p).symm.trans
    ((congrArg _ (CharP.cast_eq_zero k p)).trans (map_zero _)))
private def presheafFrob (X : Over (Spec (.of k))) :
    X.left.toPresheafedSpace ⟶ X.left.toPresheafedSpace where
  base := 𝟙 _
  c := {
    app U := CommRingCat.ofHom (powerHom p _ (zero_open p X U.unop))
    naturality U V f := by
      ext s
      exact (map_pow (X.left.presheaf.map f).hom s p).symm }
private theorem presheafFrob_stalk (X : Over (Spec (.of k))) (x : X.left)
    (s : X.left.presheaf.stalk x) : ((presheafFrob p X).stalkMap x) s = s ^ p := by
  obtain ⟨U, hx, t, rfl⟩ := X.left.presheaf.exists_germ_eq s
  have h := PresheafedSpace.stalkMap_germ (presheafFrob p X) U x hx
  exact (congrArg (fun g : Γ(X.left, U) ⟶ X.left.presheaf.stalk x ↦ g t) h).trans
    (map_pow (X.left.presheaf.germ U x hx).hom t p)
/-- The absolute Frobenius, with the identity map on the underlying space. -/
def primeFrob (X : Over (Spec (.of k))) : X.left ⟶ X.left where
  toHom := presheafFrob p X
  prop x := ⟨fun s h ↦ (isUnit_pow_iff (Nat.Prime.ne_zero (Fact.out : p.Prime))).mp
    (show IsUnit (s ^ p) from (presheafFrob_stalk p X x s) ▸ h)⟩
theorem primeFrob_stalk (X : Over (Spec (.of k))) (x : X.left) (s : X.left.presheaf.stalk x) :
    (primeFrob p X).stalkMap x s = s ^ p := presheafFrob_stalk p X x s
theorem primeFrob_natural {X Y : Over (Spec (.of k))} (f : X ⟶ Y) :
    primeFrob p X ≫ f.left = f.left ≫ primeFrob p Y := by
  refine Scheme.Hom.ext (f := primeFrob p X ≫ f.left) (g := f.left ≫ primeFrob p Y) rfl ?_
  intro U
  change (f.left.app U ≫ _) ≫ X.left.presheaf.map (𝟙 (op (f.left ⁻¹ᵁ U))) =
    CommRingCat.ofHom (powerHom p _ (zero_open p Y U)) ≫ f.left.app U
  rw [X.left.presheaf.map_id, Category.comp_id]
  apply CommRingCat.hom_ext
  ext s
  change (f.left.app U s) ^ p = f.left.app U (s ^ p)
  exact (map_pow (f.left.app U).hom _ _).symm
variable (hk : ∀ t : k, t ^ p = t)
include hk
private theorem primeFrob_base : primeFrob p (Over.mk (𝟙 (Spec (.of k)))) = 𝟙 _ := by
  have : IsAffine (Over.mk (𝟙 (Spec (.of k)))).left := inferInstanceAs (IsAffine (Spec _))
  apply ext_of_isAffine
  ext s
  apply (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.injective
  change (Scheme.ΓSpecIso (.of k)).hom (s ^ p) = (Scheme.ΓSpecIso (.of k)).hom s
  rw [map_pow, hk]
/-- Over the prime field absolute Frobenius is a map over the base. -/
def frobeniusOver (X : Over (Spec (.of k))) : X ⟶ X := Over.homMk (primeFrob p X) (by
  let t : X ⟶ Over.mk (𝟙 (Spec (.of k))) := Over.homMk X.hom
  exact (primeFrob_natural p t).trans (by rw [primeFrob_base p hk]; exact Category.comp_id _))
theorem frobeniusOver_natural {X Y : Over (Spec (.of k))} (f : X ⟶ Y) :
    frobeniusOver p hk X ≫ f = f ≫ frobeniusOver p hk Y :=
  Over.OverMorphism.ext (primeFrob_natural p f)
theorem frobeniusOver_unit : frobeniusOver p hk (𝟙_ (Over (Spec (.of k)))) = 𝟙 _ :=
  Over.OverMorphism.ext (primeFrob_base p hk)
theorem frobeniusOver_tensor (X Y : Over (Spec (.of k))) :
    frobeniusOver p hk (X ⊗ Y) = frobeniusOver p hk X ⊗ₘ frobeniusOver p hk Y := by
  apply CartesianMonoidalCategory.hom_ext
  · simpa using frobeniusOver_natural p hk (fst X Y)
  · simpa using frobeniusOver_natural p hk (snd X Y)
/-- Frobenius of a group scheme over its prime field preserves the group law. -/
theorem isMonHom_frobeniusOver (X : Over (Spec (.of k))) [MonObj X] :
    IsMonHom (frobeniusOver p hk X) where
  one_hom := by
    rw [← frobeniusOver_natural p hk, frobeniusOver_unit, Category.id_comp]
  mul_hom := by rw [← frobeniusOver_natural p hk, frobeniusOver_tensor]
omit hk [CharP k p] in
private theorem powerHom_injective (R : Type*) [CommRing R] [_root_.IsReduced R]
    (h : (p : R) = 0) : Function.Injective (powerHom p R h) := by
  rcases subsingleton_or_nontrivial R with hS | hS
  · exact fun _ _ _ ↦ Subsingleton.elim _ _
  · have : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr h
    exact frobenius_inj R p
variable {X Y : Over (Spec (.of k))} (f : X ⟶ Y) [IsReduced X.left]
/-- The pullback of each regular function is a pth power on its inverse image. -/
def sectionsArePowers : Prop := ∀ (U : Y.left.Opens) (s : Γ(Y.left, U)),
  ∃ t : Γ(X.left, f.left ⁻¹ᵁ U), t ^ p = f.left.app U s
variable (hs : sectionsArePowers p f)
private def rootSection (U : Y.left.Opens) : Γ(Y.left, U) →+* Γ(X.left, f.left ⁻¹ᵁ U) := by
  let φ := powerHom p _ (zero_open p X (f.left ⁻¹ᵁ U))
  have hi := powerHom_injective p _ (zero_open p X (f.left ⁻¹ᵁ U))
  let t (s : Γ(Y.left, U)) := (hs U s).choose
  have ht (s : Γ(Y.left, U)) : φ (t s) = f.left.app U s := (hs U s).choose_spec
  exact {
    toFun := t
    map_one' := hi ((ht 1).trans ((f.left.app U).hom.map_one.trans φ.map_one.symm))
    map_zero' := hi ((ht 0).trans ((f.left.app U).hom.map_zero.trans φ.map_zero.symm))
    map_mul' a b := hi (by rw [ht, map_mul, map_mul φ, ht, ht])
    map_add' a b := hi (by rw [ht, map_add, map_add φ, ht, ht]) }
omit hk in
private theorem rootSection_pow (U : Y.left.Opens) (s : Γ(Y.left, U)) :
    rootSection p f hs U s ^ p = f.left.app U s := (hs U s).choose_spec
private def rootPresheaf : X.left.toPresheafedSpace ⟶ Y.left.toPresheafedSpace where
  base := f.left.base
  c := {
    app U := CommRingCat.ofHom (rootSection p f hs U.unop)
    naturality U V g := by
      ext s
      apply powerHom_injective p _ (zero_open p X (f.left ⁻¹ᵁ V.unop))
      change rootSection p f hs V.unop (Y.left.presheaf.map g s) ^ p =
        (X.left.presheaf.map _ (rootSection p f hs U.unop s)) ^ p
      rw [rootSection_pow, ← map_pow, rootSection_pow]
      exact congrArg (fun q : Γ(Y.left, U.unop) ⟶ Γ(X.left, f.left ⁻¹ᵁ V.unop) ↦ q s) (f.left.c.naturality g) }
omit hk in
private theorem rootPresheaf_stalk_pow (x : X.left) (s : Y.left.presheaf.stalk (f.left x)) :
    ((rootPresheaf p f hs).stalkMap x s) ^ p = f.left.stalkMap x s := by
  obtain ⟨U, hx, t, rfl⟩ := Y.left.presheaf.exists_germ_eq s
  let germAt := X.left.presheaf.germ (f.left ⁻¹ᵁ U) x hx
  have h₁ := congrArg (fun q : Γ(Y.left, U) ⟶ X.left.presheaf.stalk x ↦ q t)
    (PresheafedSpace.stalkMap_germ (rootPresheaf p f hs) U x hx)
  have h₂ := congrArg (fun q : Γ(Y.left, U) ⟶ X.left.presheaf.stalk x ↦ q t)
    (f.left.germ_stalkMap U x hx)
  change _ = germAt (rootSection p f hs U t) at h₁
  change _ = germAt (f.left.app U t) at h₂
  exact (congrArg (· ^ p) h₁).trans (((map_pow germAt.hom _ _).symm.trans
    (congrArg germAt (rootSection_pow p f hs U t))).trans h₂.symm)
private def rootSchemeMap : X.left ⟶ Y.left where
  toHom := rootPresheaf p f hs
  prop x := ⟨fun s hu ↦ (f.left.prop x).map_nonunit s
    ((rootPresheaf_stalk_pow p f hs x s) ▸ hu.pow p)⟩
omit hk in
private theorem rootSchemeMap_frob : rootSchemeMap p f hs ≫ primeFrob p Y = f.left := by
  refine Scheme.Hom.ext (f := rootSchemeMap p f hs ≫ primeFrob p Y) (g := f.left) rfl ?_
  intro U
  change (CommRingCat.ofHom (powerHom p _ (zero_open p Y U)) ≫ CommRingCat.ofHom (rootSection p f hs U)) ≫
    X.left.presheaf.map (𝟙 (op (f.left ⁻¹ᵁ U))) = f.left.app U
  rw [X.left.presheaf.map_id]
  ext s
  exact (map_pow (rootSection p f hs U) s p).trans (rootSection_pow p f hs U s)
include hs in
/-- A map pulling regular functions into pth powers factors through Frobenius
of the target; the roots glue uniquely because the source is reduced. -/
theorem factors_frobenius_of_powers : ∃ g : X ⟶ Y, g ≫ frobeniusOver p hk Y = f := by
  let g := rootSchemeMap p f hs
  have he := rootSchemeMap_frob p f hs
  have hw : g ≫ Y.hom = X.hom := by
    exact (congrArg (g ≫ ·) (frobeniusOver p hk Y).w.symm).trans
      ((Category.assoc g (primeFrob p Y) Y.hom).symm.trans ((congrArg (· ≫ Y.hom) he).trans f.w))
  exact ⟨Over.homMk g hw, Over.OverMorphism.ext he⟩
end
end Submission.Obl.Mazur__hecke_translate_unramified_stalk
