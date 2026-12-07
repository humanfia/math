import Submission.Probe

open CategoryTheory

namespace Submission.ExtRestriction

open CategoryTheory.Abelian

noncomputable section

universe w u₁ v₁ u₂ v₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasExt.{w} C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasExt.{w} D]
variable {Y : C} {Z : D} (I : InjectiveResolution Y) (J : InjectiveResolution Z)
variable (A : C) (B : D)
variable (e₀ : (A ⟶ Y) →+ (B ⟶ Z))
variable (e : ∀ n : ℕ, (A ⟶ I.cocomplex.X n) →+ (B ⟶ J.cocomplex.X n))
variable (e_naturality : ∀ {i j : ℕ} (f : A ⟶ I.cocomplex.X i),
  e i f ≫ J.cocomplex.d i j = e j (f ≫ I.cocomplex.d i j))

theorem addEquivZero_precomp {X Y Z : C} (f : X ⟶ Y) (x : Ext Y Z 0) :
    Ext.addEquiv₀ ((Ext.mk₀ f).comp x (zero_add 0)) = f ≫ Ext.addEquiv₀ x := by
  apply (Ext.mk₀_bijective _ _).1
  rw [Ext.mk₀_addEquiv₀_apply, ← Ext.mk₀_addEquiv₀_apply x,
    Ext.mk₀_comp_mk₀, Probe.ExtLift.addEquivZero_mkZero]

omit [HasExt C] [HasExt D] in
include e_naturality in
theorem mapped_cocycle (k : ℕ) (f : A ⟶ I.cocomplex.X (k + 1))
    (hf : f ≫ I.cocomplex.d (k + 1) (k + 2) = 0) :
    e (k + 1) f ≫ J.cocomplex.d (k + 1) (k + 2) = 0 := by
  rw [e_naturality, hf, map_zero]

noncomputable def mapZero : Ext A Y 0 →+ Ext B Z 0 :=
  Ext.addEquiv₀.symm.toAddMonoidHom.comp <|
    e₀.comp Ext.addEquiv₀.toAddMonoidHom

noncomputable def positiveMap (k : ℕ) (x : Ext A Y (k + 1)) : Ext B Z (k + 1) :=
  let p := Probe.ExtLift.positiveRepresentative A I k x
  J.extMk (e (k + 1) p.f) (k + 2) rfl
    (mapped_cocycle I J A B e e_naturality k p.f p.cocycle)

theorem positiveMap_extMk (k : ℕ) (f : A ⟶ I.cocomplex.X (k + 1))
    (hf : f ≫ I.cocomplex.d (k + 1) (k + 2) = 0) :
    positiveMap I J A B e e_naturality k (I.extMk f (k + 2) rfl hf) =
      J.extMk (e (k + 1) f) (k + 2) rfl (by
        exact mapped_cocycle I J A B e e_naturality k f hf) := by
  let p := Probe.ExtLift.positiveRepresentative A I k (I.extMk f (k + 2) rfl hf)
  let hp := mapped_cocycle I J A B e e_naturality k p.f p.cocycle
  let hf' := mapped_cocycle I J A B e e_naturality k f hf
  change J.extMk (e (k + 1) p.f) (k + 2) rfl hp =
    J.extMk (e (k + 1) f) (k + 2) rfl hf'
  rw [← sub_eq_zero, J.sub_extMk]
  apply (J.extMk_eq_zero_iff (e (k + 1) p.f - e (k + 1) f)
    (k + 2) rfl _ k rfl).mpr
  have hzero : I.extMk (p.f - f) (k + 2) rfl (by simp [p.cocycle, hf]) = 0 := by
    rw [← I.sub_extMk p.f f (k + 2) rfl p.cocycle hf, p.extMk_eq]
    simp
  obtain ⟨g, hg⟩ :=
    (I.extMk_eq_zero_iff (p.f - f) (k + 2) rfl _ k rfl).mp hzero
  refine ⟨e k g, ?_⟩
  rw [e_naturality, hg]
  simp

noncomputable def positiveMapAddHom (k : ℕ) : Ext A Y (k + 1) →+ Ext B Z (k + 1) where
  toFun := positiveMap I J A B e e_naturality k
  map_zero' := by
    rw [← I.extMk_zero (X := A) (k + 2) rfl, positiveMap_extMk]
    simpa only [map_zero] using J.extMk_zero (X := B) (k + 2) rfl
  map_add' x y := by
    let p := Probe.ExtLift.positiveRepresentative A I k x
    let q := Probe.ExtLift.positiveRepresentative A I k y
    rw [← p.extMk_eq, ← q.extMk_eq, I.add_extMk]
    rw [positiveMap_extMk, positiveMap_extMk, positiveMap_extMk]
    simp only [map_add]
    let hp := mapped_cocycle I J A B e e_naturality k p.f p.cocycle
    let hq := mapped_cocycle I J A B e e_naturality k q.f q.cocycle
    exact (J.add_extMk (e (k + 1) p.f) (e (k + 1) q.f)
      (k + 2) rfl hp hq).symm

noncomputable def map (n : ℕ) : Ext A Y n →+ Ext B Z n := by
  cases n with
  | zero => exact mapZero A B e₀
  | succ k => exact positiveMapAddHom I J A B e e_naturality k

theorem map_naturality
    {Y' : C} {Z' : D} (I' : InjectiveResolution Y') (J' : InjectiveResolution Z')
    (e₀' : (A ⟶ Y') →+ (B ⟶ Z'))
    (e' : ∀ n : ℕ, (A ⟶ I'.cocomplex.X n) →+ (B ⟶ J'.cocomplex.X n))
    (e'_naturality : ∀ {i j : ℕ} (f : A ⟶ I'.cocomplex.X i),
      e' i f ≫ J'.cocomplex.d i j = e' j (f ≫ I'.cocomplex.d i j))
    (g : Y ⟶ Y') (g' : Z ⟶ Z')
    (φ : InjectiveResolution.Hom I I' g) (φ' : InjectiveResolution.Hom J J' g')
    (hzero : ∀ a : A ⟶ Y, e₀' (a ≫ g) = e₀ a ≫ g')
    (hsucc : ∀ (k : ℕ) (a : A ⟶ I.cocomplex.X (k + 1)),
      e' (k + 1) (a ≫ φ.hom.f (k + 1)) = e (k + 1) a ≫ φ'.hom.f (k + 1))
    (n : ℕ) (x : Ext A Y n) :
    map I' J' A B e₀' e' e'_naturality n (x.comp (Ext.mk₀ g) (add_zero n)) =
      (map I J A B e₀ e e_naturality n x).comp (Ext.mk₀ g') (add_zero n) := by
  cases n with
  | zero =>
      change mapZero A B e₀' (x.comp (Ext.mk₀ g) (add_zero 0)) =
        (mapZero A B e₀ x).comp (Ext.mk₀ g') (add_zero 0)
      apply Ext.addEquiv₀.injective
      simp only [mapZero, AddMonoidHom.coe_comp, Function.comp_apply,
        AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
      have hx : Ext.addEquiv₀ (x.comp (Ext.mk₀ g) (add_zero 0)) =
          Ext.addEquiv₀ x ≫ g := by
        apply (Ext.mk₀_bijective _ _).1
        rw [Ext.mk₀_addEquiv₀_apply, ← Ext.mk₀_addEquiv₀_apply x,
          Ext.mk₀_comp_mk₀, Probe.ExtLift.addEquivZero_mkZero]
      have htarget : Ext.addEquiv₀
          ((Ext.addEquiv₀.symm (e₀ (Ext.addEquiv₀ x))).comp
            (Ext.mk₀ g') (add_zero 0)) = e₀ (Ext.addEquiv₀ x) ≫ g' := by
        apply (Ext.mk₀_bijective _ _).1
        rw [Ext.mk₀_addEquiv₀_apply,
          Probe.ExtLift.addEquivZero_symm_eq_mkZero, Ext.mk₀_comp_mk₀]
      rw [hx, htarget]
      exact hzero (Ext.addEquiv₀ x)
  | succ k =>
      let p := Probe.ExtLift.positiveRepresentative A I k x
      rw [← p.extMk_eq]
      rw [I.extMk_comp_mk₀ p.f (k + 2) rfl p.cocycle φ]
      change positiveMap I' J' A B e' e'_naturality k
          (I'.extMk (p.f ≫ φ.hom.f (k + 1)) (k + 2) rfl _) =
        (positiveMap I J A B e e_naturality k
          (I.extMk p.f (k + 2) rfl _)).comp (Ext.mk₀ g') (add_zero (k + 1))
      rw [positiveMap_extMk, positiveMap_extMk]
      rw [J.extMk_comp_mk₀ (e (k + 1) p.f) (k + 2) rfl _ φ']
      congr 1
      exact hsucc k p.f

end

end Submission.ExtRestriction
