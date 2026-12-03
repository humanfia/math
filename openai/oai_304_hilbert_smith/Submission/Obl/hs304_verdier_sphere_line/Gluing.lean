import Submission.Obl.hs304_verdier_sphere_line.SheafLocal

/-!
# A sheaf locally isomorphic to the constant sheaf on two charts

If two open embeddings cover `X` with a preconnected nonempty overlap, and a
real module sheaf is isomorphic to the constant sheaf after each restriction,
then the two local unit sections agree on the overlap up to a nonzero scalar.
Rescaling and gluing gives a global section which generates the sheaf.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_verdier_sphere_line

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance realSheafLinearGlue (X : TopCat.{0}) : Linear ℝ (RealSheaf X) :=
  realSheafLinear X

/-- Restriction maps compose. -/
theorem res_res {X : TopCat.{0}} (G : RealSheaf X) {P Q R : Opens X} (hPQ : P ≤ Q)
    (hQR : Q ≤ R) (x : G.obj.obj (op R)) :
    (G.obj.map (homOfLE hPQ).op).hom ((G.obj.map (homOfLE hQR).op).hom x) =
      (G.obj.map (homOfLE (hPQ.trans hQR)).op).hom x := by
  rw [← ModuleCat.comp_apply, ← G.obj.map_comp]
  rfl

/-- Restriction to the same open is the identity. -/
theorem res_self {X : TopCat.{0}} (G : RealSheaf X) {P : Opens X} (h : P ≤ P)
    (x : G.obj.obj (op P)) : (G.obj.map (homOfLE h).op).hom x = x := by
  have : (homOfLE h).op = 𝟙 (op P) := rfl
  rw [this, G.obj.map_id]
  rfl

/-- Restriction of sections is injective from a smaller open containing the target. -/
theorem res_injective_of_le {X : TopCat.{0}} (G : RealSheaf X) {P Q : Opens X}
    (hPQ : P ≤ Q) (hQP : Q ≤ P) : Function.Injective (G.obj.map (homOfLE hPQ).op).hom := by
  intro a b h
  have h' := congrArg (G.obj.map (homOfLE hQP).op).hom h
  rwa [res_res, res_res, res_self, res_self] at h'

variable {X U₁ U₂ : TopCat.{0}} {ι₁ : U₁ ⟶ X} {ι₂ : U₂ ⟶ X}
  (h₁ : IsOpenEmbedding ι₁) (h₂ : IsOpenEmbedding ι₂)

/-- A trivialization sends the unit value of its inverse to the unit section. -/
theorem trivialization_unit {U : TopCat.{0}} {G : RealSheaf U} (β : G ≅ lcSheaf U) :
    (β.hom.hom.app (op ⊤)).hom (evalOne β.inv) = lcOne U := by
  change evalOne (β.inv ≫ β.hom) = _
  rw [Iso.inv_hom_id]
  rfl

/-- The unit value after restriction of a local trivialization. -/
theorem trivialization_res_unit {U : TopCat.{0}} {ι : U ⟶ X} (h : IsOpenEmbedding ι)
    (F : RealSheaf X) (β : (h.sheafPullback (ModuleCat.{0} ℝ)).obj F ≅ lcSheaf U)
    (W : Opens U) (hW : h.functor.obj W ≤ h.functor.obj ⊤) :
    (β.hom.hom.app (op W)).hom ((F.obj.map (homOfLE hW).op).hom (evalOne β.inv)) =
      (LocallyConstant.const W (1 : ℝ) : LocallyConstant W ℝ) := by
  have hnat := congrArg (fun f => f.hom (evalOne β.inv))
    (β.hom.hom.naturality (homOfLE (le_top : W ≤ ⊤)).op)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hnat
  have hinv : (β.hom.hom.app (op ⊤)).hom (evalOne β.inv) = lcOne U := by
    change evalOne (β.inv ≫ β.hom) = _
    rw [Iso.inv_hom_id]
    rfl
  rw [hinv] at hnat
  exact hnat

/-- The two charts as a family indexed by `Bool`. -/
abbrev twoSpaces (U₁ U₂ : TopCat.{0}) : Bool → TopCat.{0} := fun b => cond b U₁ U₂

/-- The two embeddings as a family indexed by `Bool`. -/
def twoMaps (ι₁ : U₁ ⟶ X) (ι₂ : U₂ ⟶ X) : (b : Bool) → twoSpaces U₁ U₂ b ⟶ X
  | true => ι₁
  | false => ι₂

include h₁ h₂ in
theorem twoMaps_isOpenEmbedding : ∀ b, IsOpenEmbedding (twoMaps ι₁ ι₂ b)
  | true => h₁
  | false => h₂

theorem twoMaps_cover (hcov : ∀ x : X, x ∈ Set.range ι₁ ∨ x ∈ Set.range ι₂) :
    ∀ x : X, ∃ b, x ∈ Set.range (twoMaps ι₁ ι₂ b) := by
  intro x
  rcases hcov x with h | h
  · exact ⟨true, h⟩
  · exact ⟨false, h⟩

/-- Inverses of nonzero scalar multiples of the identity. -/
theorem isIso_smul_id {C : Type*} [Category* C] [Preadditive C] [Linear ℝ C] (A : C) {c : ℝ}
    (hc : c ≠ 0) : IsIso (c • 𝟙 A) :=
  ⟨⟨c⁻¹ • 𝟙 A, by simp [smul_smul, hc], by simp [smul_smul, hc]⟩⟩

/-- A real module sheaf which is constant on two charts with preconnected
nonempty overlap is constant. -/
theorem nonempty_iso_of_two_charts
    (hcov : ∀ x : X, x ∈ Set.range ι₁ ∨ x ∈ Set.range ι₂)
    (hconn : IsPreconnected (Set.range ι₁ ∩ Set.range ι₂))
    (hne : (Set.range ι₁ ∩ Set.range ι₂).Nonempty)
    (F : RealSheaf X)
    (β₁ : (h₁.sheafPullback (ModuleCat.{0} ℝ)).obj F ≅ lcSheaf U₁)
    (β₂ : (h₂.sheafPullback (ModuleCat.{0} ℝ)).obj F ≅ lcSheaf U₂) :
    Nonempty (lcSheaf X ≅ F) := by
  classical
  let V₁ : Opens X := h₁.functor.obj ⊤
  let V₂ : Opens X := h₂.functor.obj ⊤
  let W₁ : Opens U₁ := (Opens.map ι₁).obj V₂
  let O₁ : Opens X := h₁.functor.obj W₁
  have hO₁V₁ : O₁ ≤ V₁ := Set.image_mono (Set.subset_univ _)
  have hO₁V₂ : O₁ ≤ V₂ := piece_le h₁ V₂
  have hV₁ : (V₁ : Set X) = Set.range ι₁ := Set.image_univ
  have hV₂ : (V₂ : Set X) = Set.range ι₂ := Set.image_univ
  have hinf : V₁ ⊓ V₂ ≤ O₁ := by
    rintro x ⟨⟨u, -, rfl⟩, hx⟩
    exact ⟨u, hx, rfl⟩
  have hW₁img : ι₁ '' (W₁ : Set U₁) = Set.range ι₁ ∩ Set.range ι₂ := by
    change ι₁ '' (ι₁ ⁻¹' (V₂ : Set X)) = _
    rw [Set.image_preimage_eq_inter_range, hV₂, Set.inter_comm]
  have hW₁conn : IsPreconnected (W₁ : Set U₁) := by
    rw [← h₁.isInducing.isPreconnected_image, hW₁img]
    exact hconn
  have hW₁ne : (W₁ : Set U₁).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    rw [← hW₁img] at hx
    obtain ⟨u, hu, -⟩ := hx
    exact ⟨u, hu⟩
  have : PreconnectedSpace W₁ := Subtype.preconnectedSpace hW₁conn
  let t₁ : F.obj.obj (op V₁) := evalOne β₁.inv
  let t₂ : F.obj.obj (op V₂) := evalOne β₂.inv
  let q : F.obj.obj (op O₁) := (F.obj.map (homOfLE hO₁V₂).op).hom t₂
  let r₁ : F.obj.obj (op O₁) := (F.obj.map (homOfLE hO₁V₁).op).hom t₁
  have hr₁ : (β₁.hom.hom.app (op W₁)).hom r₁ =
      (LocallyConstant.const W₁ (1 : ℝ) : LocallyConstant W₁ ℝ) :=
    trivialization_res_unit h₁ F β₁ W₁ hO₁V₁
  obtain ⟨w₀, hw₀⟩ := hW₁ne
  let φ : LocallyConstant W₁ ℝ := (β₁.hom.hom.app (op W₁)).hom q
  let c : ℝ := φ ⟨w₀, hw₀⟩
  have hβinj : Function.Injective (β₁.hom.hom.app (op W₁)).hom := by
    intro a b hab
    have := congrArg (β₁.inv.hom.app (op W₁)).hom hab
    rwa [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← NatTrans.comp_app,
      ← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id] at this
  have hq : q = c • r₁ := by
    apply hβinj
    rw [map_smul, hr₁]
    change φ = _
    ext w
    change φ w = c * 1
    rw [mul_one]
    exact φ.isLocallyConstant.apply_eq_of_preconnectedSpace w ⟨w₀, hw₀⟩
  -- the scalar is nonzero: otherwise the second unit section vanishes near the overlap
  have hc : c ≠ 0 := by
    intro hc0
    let W₂ : Opens U₂ := (Opens.map ι₂).obj O₁
    have hPO : h₂.functor.obj W₂ ≤ O₁ := piece_le h₂ O₁
    have hPV : h₂.functor.obj W₂ ≤ V₂ := Set.image_mono (Set.subset_univ _)
    have h2 := trivialization_res_unit h₂ F β₂ W₂ hPV
    have hzero : (F.obj.map (homOfLE hPV).op).hom t₂ = 0 := by
      rw [← res_res F hPO hO₁V₂]
      change (F.obj.map (homOfLE hPO).op).hom q = 0
      rw [hq, hc0, zero_smul, map_zero]
    rw [hzero, map_zero] at h2
    obtain ⟨x, hx₁, hx₂⟩ := hne
    obtain ⟨u, rfl⟩ := hx₂
    obtain ⟨u', hu'⟩ := hx₁
    have hu : u ∈ W₂ := by
      apply hinf
      exact ⟨⟨u', trivial, hu'⟩, ⟨u, trivial, rfl⟩⟩
    have := congrArg (fun f : LocallyConstant W₂ ℝ => f ⟨u, hu⟩) h2
    simp at this
  -- compatibility of the rescaled sections on everything below the overlap
  have key : ∀ (P : Opens X) (hP : P ≤ O₁),
      (F.obj.map (homOfLE (hP.trans hO₁V₁)).op).hom t₁ =
        (F.obj.map (homOfLE (hP.trans hO₁V₂)).op).hom (c⁻¹ • t₂) := by
    intro P hP
    rw [map_smul, ← res_res F hP hO₁V₂, ← res_res F hP hO₁V₁]
    change _ = c⁻¹ • (F.obj.map (homOfLE hP).op).hom q
    rw [hq, map_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
  let Us : Bool → Opens X := fun b => cond b V₁ V₂
  let sf : (b : Bool) → F.obj.obj (op (Us b))
    | true => t₁
    | false => c⁻¹ • t₂
  have hcompat : TopCat.Presheaf.IsCompatible F.obj Us sf := by
    intro i j
    cases i <;> cases j
    · rfl
    · exact (key (V₂ ⊓ V₁) (inf_comm V₂ V₁ ▸ hinf)).symm
    · exact key (V₁ ⊓ V₂) hinf
    · rfl
  have hcover : (⊤ : Opens X) ≤ iSup Us := by
    intro x _
    rcases hcov x with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact Opens.mem_iSup.mpr ⟨true, (⟨u, trivial, rfl⟩ : ι₁ u ∈ V₁)⟩
    · exact Opens.mem_iSup.mpr ⟨false, (⟨u, trivial, rfl⟩ : ι₂ u ∈ V₂)⟩
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' F Us ⊤
    (fun b => homOfLE le_top) hcover sf hcompat
  let σ : lcSheaf X ⟶ F := homOfSection F s
  have hs₁ : (F.obj.map (homOfLE (le_top : V₁ ≤ ⊤)).op).hom s = t₁ := hs true
  have hs₂ : (F.obj.map (homOfLE (le_top : V₂ ≤ ⊤)).op).hom s = c⁻¹ • t₂ := hs false
  have hσ : IsIso σ := by
    apply isIso_of_pullbacks (twoMaps_isOpenEmbedding h₁ h₂) (twoMaps_cover hcov) σ
    intro b
    cases b
    · change IsIso ((h₂.sheafPullback (ModuleCat.{0} ℝ)).map σ)
      have hf : (pullbackLC h₂).inv ≫ (h₂.sheafPullback (ModuleCat.{0} ℝ)).map σ ≫ β₂.hom =
          c⁻¹ • 𝟙 _ := by
        apply evalOne_injective
        rw [evalOne_smul, evalOne_id, ← Category.assoc, evalOne_comp, evalOne_pullback,
          evalOne_homOfSection, hs₂, map_smul, trivialization_unit]
      have hM : (h₂.sheafPullback (ModuleCat.{0} ℝ)).map σ =
          (pullbackLC h₂).hom ≫ (c⁻¹ • 𝟙 _) ≫ β₂.inv := by
        rw [← hf]
        simp
      rw [hM]
      have := isIso_smul_id (lcSheaf U₂) (inv_ne_zero hc)
      infer_instance
    · change IsIso ((h₁.sheafPullback (ModuleCat.{0} ℝ)).map σ)
      have hf : (pullbackLC h₁).inv ≫ (h₁.sheafPullback (ModuleCat.{0} ℝ)).map σ ≫ β₁.hom =
          𝟙 _ := by
        apply evalOne_injective
        rw [evalOne_id, ← Category.assoc, evalOne_comp, evalOne_pullback,
          evalOne_homOfSection, hs₁, trivialization_unit]
      have hM : (h₁.sheafPullback (ModuleCat.{0} ℝ)).map σ =
          (pullbackLC h₁).hom ≫ β₁.inv := by
        rw [← Category.id_comp β₁.inv, ← hf]
        simp
      rw [hM]
      infer_instance
  exact ⟨asIso σ⟩

end

end Submission.Obl.hs304_verdier_sphere_line
