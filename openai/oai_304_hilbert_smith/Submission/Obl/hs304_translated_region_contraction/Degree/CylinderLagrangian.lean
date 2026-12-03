-- Adapted from this LOT tree, o242 (hs304_translated_pole_localization_data), branch x1196
-- at e6f20f1f, file CylinderLagrangian.lean; only the namespace and module paths are changed.
-- Credits of that file, if any, follow.
-- Adapted from this LOT tree, o194 session x0978, commit 1a770f83.
-- Sources: Cylinder/WeakLagrangian.lean and Cylinder/AbstractCylinder.lean
-- under Submission/Obl/hs304_geometric_pole_rows/.
-- Those strengthen the o170/x0628 cylinder construction (142fd95), as
-- attributed by the accepted o196 modules imported below. Only the stronger
-- statements retaining the actual lagrangian object are adapted here;
-- the accepted transpose, representability, cylinder-data and form APIs
-- are imported rather than copied.
import Submission.Obl.hs304_compact_cylinder_neutral.AbstractCylinder

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_translated_region_contraction.CylinderTrack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_compact_cylinder_neutral
open scoped Submission.Lib.HS304WittBridge.Witt.SharedBridge

noncomputable section

universe v u v₁ v₂ u₁ u₂

section Weak

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

open WeakLagrangian

/-- Weak-lagrangian averaging keeps the specified lagrangian object. -/
theorem weak_lagrangian_on [Linear ℝ C] {D : Duality C} (hD : D.IsExact)
    (A : D.Form) {L : C} (ℓ : L ⟶ A.obj) (δ₀ : D.obj L ⟶ L⟦(1 : ℤ)⟧)
    (hT : A.lagrangianTriangle L ℓ δ₀ ∈ distTriang C)
    (hsq : ∀ m : L⟦(1 : ℤ)⟧ ⟶ D.obj L, m ≫ δ₀ = 0) :
    ∃ M : A.Lagrangian, M.obj = L := by
  letI := D.commShift
  have hT' : A.lagrangianTriangle L ℓ (transpose D A ℓ δ₀) ∈ distTriang C :=
    isomorphic_distinguished _ (hD.1 _ hT) _ (transposeIso D A ℓ δ₀)
  obtain ⟨c, hc₂, hc₃⟩ : ∃ c : D.obj L ⟶ D.obj L,
      (A.pairing.hom ≫ D.map ℓ) ≫ c = A.pairing.hom ≫ D.map ℓ ∧
        δ₀ = c ≫ transpose D A ℓ δ₀ := by
    obtain ⟨c, hc₂, hc₃⟩ := complete_distinguished_triangle_morphism
      (A.lagrangianTriangle L ℓ δ₀) (A.lagrangianTriangle L ℓ (transpose D A ℓ δ₀)) hT hT'
      (𝟙 L) (𝟙 A.obj) (by simp)
    refine ⟨c, ?_, ?_⟩
    · simpa using hc₂
    · simpa using hc₃
  have hcIso : IsIso c := by
    let φ : A.lagrangianTriangle L ℓ δ₀ ⟶ A.lagrangianTriangle L ℓ (transpose D A ℓ δ₀) :=
      { hom₁ := 𝟙 L
        hom₂ := 𝟙 A.obj
        hom₃ := c
        comm₁ := by simp
        comm₂ := by
          change (A.pairing.hom ≫ D.map ℓ) ≫ c = 𝟙 _ ≫ (A.pairing.hom ≫ D.map ℓ)
          rw [Category.id_comp, hc₂]
        comm₃ := by
          change δ₀ ≫ (shiftFunctor C (1 : ℤ)).map (𝟙 L) = c ≫ transpose D A ℓ δ₀
          rw [CategoryTheory.Functor.map_id, Category.comp_id]
          exact hc₃ }
    exact isIso₃_of_isIso₁₂ φ hT hT' (by dsimp [φ]; infer_instance)
      (by dsimp [φ]; infer_instance)
  -- the transpose is the completion `inv c ≫ δ₀`
  have htr : transpose D A ℓ δ₀ = inv c ≫ δ₀ := ((IsIso.inv_comp_eq c).mpr hc₃).symm
  let n : D.obj L ⟶ D.obj L := inv c - 𝟙 _
  have hvn : (A.lagrangianTriangle L ℓ δ₀).mor₂ ≫ n = 0 := by
    change (A.pairing.hom ≫ D.map ℓ) ≫ (inv c - 𝟙 _) = 0
    have h : (A.pairing.hom ≫ D.map ℓ) ≫ inv c = A.pairing.hom ≫ D.map ℓ :=
      (IsIso.comp_inv_eq c).mpr hc₂.symm
    rw [Preadditive.comp_sub, h, Category.comp_id, sub_self]
  obtain ⟨m, hm⟩ := Triangle.yoneda_exact₃ _ hT n hvn
  change n = δ₀ ≫ m at hm
  have hnn : n ≫ n = 0 := by
    rw [hm, Category.assoc, ← Category.assoc m, hsq m, zero_comp, comp_zero]
  let θ : D.obj L ⟶ D.obj L := 𝟙 _ + (1 / 2 : ℝ) • n
  let θ' : D.obj L ⟶ D.obj L := 𝟙 _ - (1 / 2 : ℝ) • n
  have hθθ' : θ ≫ θ' = 𝟙 _ := by
    simp only [θ, θ', Preadditive.add_comp, Preadditive.comp_sub, Category.id_comp,
      Category.comp_id, Linear.smul_comp, Linear.comp_smul, hnn, smul_zero]
    abel_nf
  have hθ'θ : θ' ≫ θ = 𝟙 _ := by
    simp only [θ, θ', Preadditive.sub_comp, Preadditive.comp_add, Category.id_comp,
      Category.comp_id, Linear.smul_comp, Linear.comp_smul, hnn, smul_zero]
    abel_nf
  let δs : D.obj L ⟶ L⟦(1 : ℤ)⟧ := θ ≫ δ₀
  have hδs : δs = (1 / 2 : ℝ) • (δ₀ + transpose D A ℓ δ₀) := by
    simp only [δs, θ, n, htr, Preadditive.add_comp, Linear.smul_comp, Preadditive.sub_comp,
      Category.id_comp, smul_add, smul_sub]
    module
  refine ⟨⟨L, ℓ, δs, ?_, ?_⟩, rfl⟩
  · refine isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
      ⟨θ, θ', hθθ', hθ'θ⟩ (by simp) ?_ ?_)
    · change (A.pairing.hom ≫ D.map ℓ) ≫ θ = 𝟙 _ ≫ (A.pairing.hom ≫ D.map ℓ)
      have h0 : (A.pairing.hom ≫ D.map ℓ) ≫ n = 0 := hvn
      simp only [θ, Preadditive.comp_add, Category.comp_id, Linear.comp_smul, h0, smul_zero,
        add_zero, Category.id_comp]
    · change δs ≫ (shiftFunctor C (1 : ℤ)).map (𝟙 L) = θ ≫ δ₀
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
  · change δs ≫ (shiftFunctor C (1 : ℤ)).map (D.eta L).hom = dualConnecting D A ℓ δs
    let Δ : (D.obj L ⟶ L⟦(1 : ℤ)⟧) →+ (D.obj L ⟶ (D.obj (D.obj L))⟦(1 : ℤ)⟧) :=
      AddMonoidHom.mk' (dualConnecting D A ℓ) (dualConnecting_add D A ℓ)
    have hΔ : ∀ δ, Δ δ = dualConnecting D A ℓ δ := fun _ => rfl
    have h2 : (2 : ℕ) • δs = δ₀ + transpose D A ℓ δ₀ := by
      rw [hδs, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      norm_num
    have key : (2 : ℕ) • Δ δs = (2 : ℕ) • (δs ≫ (shiftFunctor C (1 : ℤ)).map (D.eta L).hom) := by
      rw [← map_nsmul, h2, map_add, hΔ, hΔ, dualConnecting_transpose D A ℓ hD,
        dualConnecting_eq, ← Preadditive.add_comp, ← Preadditive.nsmul_comp, h2, add_comm]
    rw [← hΔ]
    have h2r : (2 : ℝ) ≠ 0 := two_ne_zero
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at key
    exact (smul_right_injective _ (by exact_mod_cast h2r)) key |>.symm

end Weak

section Cylinder

variable {𝒦 : Type u₁} [Category.{v₁} 𝒦] [Preadditive 𝒦] [HasShift 𝒦 ℤ]
  [HasZeroObject 𝒦] [∀ n : ℤ, (shiftFunctor 𝒦 n).Additive] [Pretriangulated 𝒦]
  {𝒴 : Type u₂} [Category.{v₂} 𝒴] [Preadditive 𝒴] [HasShift 𝒴 ℤ]
  [HasZeroObject 𝒴] [∀ n : ℤ, (shiftFunctor 𝒴 n).Additive] [Pretriangulated 𝒴]
  [HasBinaryBiproducts 𝒴] {D : Duality 𝒦} {E : Duality 𝒴}

open AbstractCylinder

/-- The cylinder lagrangian has the actual constant-cylinder object. -/
theorem cylinderForm_lagrangian [Linear ℝ 𝒴] (hE : E.IsExact)
    (F₀ F₁ : ExactDualityFunctor D E) (Fp : ExactDualityFunctor E D)
    (cd : CylinderData F₀.functor F₁.functor Fp.functor)
    (ψ₀ : (F₀.toDualityFunctor.comp Fp.toDualityFunctor).IdentityComparison)
    (ψ₁ : (F₁.toDualityFunctor.comp Fp.toDualityFunctor).IdentityComparison)
    (A : D.Form) :
    ∃ L : (cylinderForm F₀.toDualityFunctor F₁.toDualityFunctor A).Lagrangian,
      L.obj = cd.P.obj A.obj := by
  letI := E.additive
  letI := D.additive
  letI := Fp.additive
  letI := F₀.additive
  letI := F₁.additive
  letI := E.commShift
  letI := Fp.commShift
  -- correction automorphisms between the actual and the specified identifications
  let θ₀ : A.obj ≅ A.obj := (cd.κ₀.app A.obj).symm ≪≫ ψ₀.iso.app A.obj
  let θ₁ : A.obj ≅ A.obj := (cd.κ₁.app A.obj).symm ≪≫ ψ₁.iso.app A.obj
  let r₀' : cd.P.obj A.obj ⟶ F₀.functor.obj A.obj := cd.r₀ A.obj ≫ F₀.functor.map θ₀.inv
  let r₁' : cd.P.obj A.obj ⟶ F₁.functor.obj A.obj := cd.r₁ A.obj ≫ F₁.functor.map θ₁.inv
  let b₀' : F₀.functor.obj A.obj ⟶ cd.R.obj A.obj := F₀.functor.map θ₀.hom ≫ cd.b₀ A.obj
  let b₁' : F₁.functor.obj A.obj ⟶ cd.R.obj A.obj := F₁.functor.map θ₁.hom ≫ cd.b₁ A.obj
  have hr₀ : cd.adjP.homEquiv _ _ r₀' = ψ₀.iso.inv.app A.obj := by
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_unit, cd.unit_r₀]
    have hn : cd.κ₀.inv.app A.obj ≫ Fp.functor.map (F₀.functor.map θ₀.inv) =
        θ₀.inv ≫ cd.κ₀.inv.app A.obj := (cd.κ₀.inv.naturality θ₀.inv).symm
    rw [hn]
    have hθ : θ₀.inv = ψ₀.iso.inv.app A.obj ≫ cd.κ₀.hom.app A.obj := rfl
    rw [hθ]
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun z => ψ₀.iso.inv.app A.obj ≫ z) (Iso.hom_inv_id_app cd.κ₀ A.obj)).trans
        (Category.comp_id _))
  have hr₁ : cd.adjP.homEquiv _ _ r₁' = ψ₁.iso.inv.app A.obj := by
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_unit, cd.unit_r₁]
    have hn : cd.κ₁.inv.app A.obj ≫ Fp.functor.map (F₁.functor.map θ₁.inv) =
        θ₁.inv ≫ cd.κ₁.inv.app A.obj := (cd.κ₁.inv.naturality θ₁.inv).symm
    rw [hn]
    have hθ : θ₁.inv = ψ₁.iso.inv.app A.obj ≫ cd.κ₁.hom.app A.obj := rfl
    rw [hθ]
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun z => ψ₁.iso.inv.app A.obj ≫ z) (Iso.hom_inv_id_app cd.κ₁ A.obj)).trans
        (Category.comp_id _))
  have hb₀ : Fp.functor.map b₀' ≫ cd.adjR.counit.app A.obj = ψ₀.iso.hom.app A.obj := by
    rw [Fp.functor.map_comp, Category.assoc, cd.b₀_counit]
    have hn : Fp.functor.map (F₀.functor.map θ₀.hom) ≫ cd.κ₀.hom.app A.obj =
        cd.κ₀.hom.app A.obj ≫ θ₀.hom := cd.κ₀.hom.naturality θ₀.hom
    rw [hn]
    exact Iso.hom_inv_id_app_assoc cd.κ₀ A.obj (ψ₀.iso.hom.app A.obj)
  have hb₁ : Fp.functor.map b₁' ≫ cd.adjR.counit.app A.obj = -ψ₁.iso.hom.app A.obj := by
    rw [Fp.functor.map_comp, Category.assoc, cd.b₁_counit, Preadditive.comp_neg]
    have hn : Fp.functor.map (F₁.functor.map θ₁.hom) ≫ cd.κ₁.hom.app A.obj =
        cd.κ₁.hom.app A.obj ≫ θ₁.hom := cd.κ₁.hom.naturality θ₁.hom
    rw [hn]
    exact congrArg Neg.neg (Iso.hom_inv_id_app_assoc cd.κ₁ A.obj (ψ₁.iso.hom.app A.obj))
  -- the representability isomorphism `R A ≅ E (P A)`
  let Ψ : cd.R.obj A.obj ⟶ E.obj (cd.P.obj A.obj) :=
    rhoInv Fp.toDualityFunctor cd.adjP A.obj (cd.adjR.counit.app A.obj ≫ A.pairing.hom)
  let Ψ' : E.obj (cd.P.obj A.obj) ⟶ cd.R.obj A.obj :=
    cd.adjR.homEquiv _ _ (rho Fp.toDualityFunctor cd.adjP A.obj (𝟙 _) ≫ A.pairing.inv)
  have hΨ'c : Fp.functor.map Ψ' ≫ cd.adjR.counit.app A.obj =
      rho Fp.toDualityFunctor cd.adjP A.obj (𝟙 _) ≫ A.pairing.inv := by
    exact (cd.adjR.homEquiv_counit (g := Ψ')).symm.trans (Equiv.symm_apply_apply _ _)
  have hρΨ : rho Fp.toDualityFunctor cd.adjP A.obj Ψ = cd.adjR.counit.app A.obj ≫ A.pairing.hom :=
    rho_rhoInv _ _ _ _
  have hΨΨ' : Ψ ≫ Ψ' = 𝟙 _ := by
    apply (cd.adjR.homEquiv _ _).symm.injective
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Fp.functor.map_comp,
      Category.assoc, hΨ'c, ← Category.assoc, ← rho_naturality, Category.comp_id, hρΨ,
      Category.assoc, Iso.hom_inv_id, Category.comp_id, Fp.functor.map_id, Category.id_comp]
  have hΨ'Ψ : Ψ' ≫ Ψ = 𝟙 _ := by
    apply rho_injective Fp.toDualityFunctor cd.adjP A.obj
    rw [rho_naturality, hρΨ, ← Category.assoc, hΨ'c, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  let ℓ' : cd.P.obj A.obj ⟶ F₀.functor.obj A.obj ⊞ F₁.functor.obj A.obj := biprod.lift r₀' r₁'
  have hv : (cylinderForm F₀.toDualityFunctor F₁.toDualityFunctor A).pairing.hom ≫ E.map ℓ' =
      biprod.desc b₀' b₁' ≫ Ψ := by
    rw [cylinderForm_pairing]
    change ((biprod.fst ≫ pushedPairing F₀.toDualityFunctor A ≫ E.map biprod.fst) +
        (biprod.snd ≫ (-pushedPairing F₁.toDualityFunctor A) ≫ E.map biprod.snd) :
          F₀.functor.obj A.obj ⊞ F₁.functor.obj A.obj ⟶
            E.obj (F₀.functor.obj A.obj ⊞ F₁.functor.obj A.obj)) ≫ E.map ℓ' =
      biprod.desc b₀' b₁' ≫ Ψ
    apply biprod.hom_ext'
    · simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
        biprod.inl_fst_assoc, biprod.inl_snd_assoc, zero_comp, add_zero, biprod.inl_desc_assoc]
      rw [← Duality.map_comp, biprod.lift_fst]
      apply rho_injective Fp.toDualityFunctor cd.adjP A.obj
      rw [rho_endpoint Fp.toDualityFunctor cd.adjP F₀.toDualityFunctor ψ₀ A r₀' hr₀,
        rho_naturality, hρΨ, ← Category.assoc, hb₀]
    · simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
        biprod.inr_fst_assoc, biprod.inr_snd_assoc, zero_comp, zero_add, biprod.inr_desc_assoc]
      rw [← Duality.map_comp, biprod.lift_snd, Preadditive.neg_comp]
      apply rho_injective Fp.toDualityFunctor cd.adjP A.obj
      rw [rho_neg, rho_endpoint Fp.toDualityFunctor cd.adjP F₁.toDualityFunctor ψ₁ A r₁' hr₁,
        rho_naturality, hρΨ, ← Category.assoc, hb₁]
      exact (Preadditive.neg_comp _ _).symm
  let δ₀ : E.obj (cd.P.obj A.obj) ⟶ (cd.P.obj A.obj)⟦(1 : ℤ)⟧ := Ψ' ≫ cd.w A.obj
  have hdist : (cylinderForm F₀.toDualityFunctor F₁.toDualityFunctor A).lagrangianTriangle
      (cd.P.obj A.obj) ℓ' δ₀ ∈ distTriang 𝒴 := by
    let M : F₀.functor.obj A.obj ⊞ F₁.functor.obj A.obj ≅
        F₀.functor.obj A.obj ⊞ F₁.functor.obj A.obj :=
      biprod.mapIso (F₀.functor.mapIso θ₀) (F₁.functor.mapIso θ₁)
    let e₃ : E.obj (cd.P.obj A.obj) ≅ cd.R.obj A.obj := ⟨Ψ', Ψ, hΨ'Ψ, hΨΨ'⟩
    refine isomorphic_distinguished _ (cd.distinguished A.obj) _
      (Triangle.isoMk _ _ (Iso.refl _) M e₃ ?_ ?_ ?_)
    · change biprod.lift r₀' r₁' ≫
          biprod.map (F₀.functor.map θ₀.hom) (F₁.functor.map θ₁.hom) =
        𝟙 _ ≫ biprod.lift (cd.r₀ A.obj) (cd.r₁ A.obj)
      apply biprod.hom_ext
      · simp [r₀', ← Functor.map_comp]
      · simp [r₁', ← Functor.map_comp]
    · change ((cylinderForm F₀.toDualityFunctor F₁.toDualityFunctor A).pairing.hom ≫
          E.map ℓ') ≫ Ψ' =
        biprod.map (F₀.functor.map θ₀.hom) (F₁.functor.map θ₁.hom) ≫
          biprod.desc (cd.b₀ A.obj) (cd.b₁ A.obj)
      have hd : biprod.desc b₀' b₁' =
          biprod.map (F₀.functor.map θ₀.hom) (F₁.functor.map θ₁.hom) ≫
            biprod.desc (cd.b₀ A.obj) (cd.b₁ A.obj) := by
        apply biprod.hom_ext'
        · simp [b₀']
        · simp [b₁']
      exact (congrArg (fun z => z ≫ Ψ') hv).trans ((Category.assoc _ _ _).trans
        ((congrArg (fun z => biprod.desc b₀' b₁' ≫ z) hΨΨ').trans ((Category.comp_id _).trans hd)))
    · change δ₀ ≫ (shiftFunctor 𝒴 (1 : ℤ)).map (𝟙 _) = Ψ' ≫ cd.w A.obj
      simp [δ₀]
  have hsq : ∀ m : (cd.P.obj A.obj)⟦(1 : ℤ)⟧ ⟶ E.obj (cd.P.obj A.obj), m ≫ δ₀ = 0 := by
    -- the projection splits the end restriction, so it kills the connecting map
    have hr₀iso : IsIso (Fp.functor.map r₀') := by
      have hu := cd.unit_isIso A.obj
      have h1 : cd.adjP.unit.app A.obj ≫ Fp.functor.map r₀' = ψ₀.iso.inv.app A.obj :=
        (cd.adjP.homEquiv_unit (f := r₀')).symm.trans hr₀
      have h2 : Fp.functor.map r₀' =
          ((asIso (cd.adjP.unit.app A.obj)).symm ≪≫ (ψ₀.iso.app A.obj).symm).hom :=
        (IsIso.eq_inv_comp _).mpr h1
      rw [h2]
      exact Iso.isIso_hom _
    have hmono : Mono (Fp.functor.map ℓ') := by
      have hfac : Fp.functor.map ℓ' ≫ Fp.functor.map biprod.fst = Fp.functor.map r₀' := by
        rw [← Functor.map_comp, biprod.lift_fst]
      exact mono_of_mono_fac hfac
    have hT := Fp.distinguished _ hdist
    have h3 := Triangle.mor₃_eq_zero_of_mono₁ _ hT hmono
    have hFδ : Fp.functor.map δ₀ = 0 := by
      have h4 : Fp.functor.map δ₀ ≫
          (Fp.functor.commShiftIso (1 : ℤ)).hom.app (cd.P.obj A.obj) = 0 := h3
      rw [← cancel_mono ((Fp.functor.commShiftIso (1 : ℤ)).hom.app (cd.P.obj A.obj)),
        zero_comp]
      exact h4
    intro m
    obtain ⟨h', hh'⟩ : ∃ h' : cd.P.obj A.obj ⟶ cd.P.obj A.obj,
        (shiftFunctor 𝒴 (1 : ℤ)).map h' = m ≫ δ₀ :=
      ⟨(shiftFunctor 𝒴 (1 : ℤ)).preimage (m ≫ δ₀), Functor.map_preimage _ _⟩
    have hFh : Fp.functor.map ((shiftFunctor 𝒴 (1 : ℤ)).map h') = 0 := by
      rw [hh', Functor.map_comp, hFδ, comp_zero]
    have hFh' : Fp.functor.map h' = 0 := by
      have hn := Fp.functor.commShiftIso_hom_naturality h' (1 : ℤ)
      rw [hFh, zero_comp] at hn
      have h5 : (shiftFunctor 𝒦 (1 : ℤ)).map (Fp.functor.map h') = 0 := by
        rw [← cancel_epi ((Fp.functor.commShiftIso (1 : ℤ)).hom.app (cd.P.obj A.obj)),
          comp_zero]
        exact hn.symm
      apply (shiftFunctor 𝒦 (1 : ℤ)).map_injective
      rw [h5, Functor.map_zero]
    have hh'0 : h' = 0 := by
      apply (cd.adjP.homEquiv _ _).injective
      rw [Adjunction.homEquiv_unit, hFh', comp_zero, Adjunction.homEquiv_unit,
        Functor.map_zero, comp_zero]
    rw [← hh', hh'0, Functor.map_zero]
  exact weak_lagrangian_on hE _ ℓ' δ₀ hdist hsq

end Cylinder
end
end Submission.Obl.hs304_translated_region_contraction.CylinderTrack
