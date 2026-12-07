import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Topology.Sheaves.SheafCondition.Sites
namespace Submission.Obl.Mazur__abelian_hom_connected_finite_factor
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite
universe u
variable {X Y Z T : Scheme.{u}}
/-- Taking the relative normalization of the first factor introduces no further integral cover. -/
theorem isIso_fromNormalization_toNormalization (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] :
    IsIso f.toNormalization.fromNormalization := by
  let q := f.toNormalization
  let m := f.fromNormalization
  let s := f.normalizationDesc q.toNormalization (q.fromNormalization ≫ m)
    (by simp [q, m])
  have hs : q ≫ s = q.toNormalization := f.toNormalization_normalizationDesc ..
  have hsm : s ≫ q.fromNormalization ≫ m = m := f.normalizationDesc_comp ..
  have hs' : s ≫ q.fromNormalization = 𝟙 _ := by
    apply Scheme.Hom.normalization.hom_ext f _ _ m
    · change q ≫ s ≫ q.fromNormalization = q ≫ 𝟙 _
      rw [← Category.assoc, hs, Scheme.Hom.toNormalization_fromNormalization, Category.comp_id]
    · simpa only [Category.assoc] using hsm
    · simp [m]
  change IsIso q.fromNormalization
  exact ⟨s, Scheme.Hom.normalization.hom_ext q _ _ q.fromNormalization
    (by simp [← Category.assoc, hs]) (by simp [hs']) (by simp), hs'⟩
/-- Over an affine open, a universally closed map induces an integral map on sections. -/
theorem integral_app_of_universallyClosed (f : X ⟶ Y) [UniversallyClosed f]
    {U : Y.Opens} (hU : IsAffineOpen U) : (f.app U).hom.IsIntegral := by
  have : IsAffine U := hU
  have H := isIntegral_appTop_of_universallyClosed (f ∣_ U)
  rw [morphismRestrict_appTop] at H
  have h := (RingHom.isIntegral_respectsIso.cancel_right_isIso _ _).mp H
  change (f.app (U.ι ''ᵁ ⊤)).hom.IsIntegral at h
  rwa [Scheme.Opens.ι_image_top] at h
/-- The structure sheaf of the target is the direct image of the structure sheaf. -/
def IsoOnSections (f : X ⟶ Y) : Prop := ∀ U, IsIso (f.app U)
theorem isoOnSections_of_basis (f : X ⟶ Y)
    (H : ∀ {U : Y.Opens} {x : Y}, x ∈ U → ∃ V ≤ U, x ∈ V ∧ IsIso (f.app V)) :
    IsoOnSections f := by
  let G : TopCat.Sheaf CommRingCat Y := ⟨_, TopCat.Sheaf.pushforward_sheaf_of_sheaf f.base X.IsSheaf⟩
  let φ : Y.sheaf ⟶ G := ⟨f.c⟩
  let B := {V : Y.Opens // IsIso (f.app V)}
  have hb : TopologicalSpace.Opens.IsBasis (Set.range (Subtype.val : B → Y.Opens)) := by
    rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
    intro U x hx
    obtain ⟨V, hVU, hxV, hi⟩ := H hx
    exact ⟨V, ⟨⟨V, hi⟩, rfl⟩, hxV, hVU⟩
  have : IsIso φ := TopCat.Sheaf.isIso_iff_isIso_basis hb fun V ↦ V.2
  have : IsIso f.c := (sheafToPresheaf _ _).map_isIso φ
  exact fun U ↦ NatIso.isIso_app_of_isIso f.c (op U)
private theorem isoOnSections_of_fromNormalization (f : X ⟶ Y) [UniversallyClosed f]
    [QuasiSeparated f] [IsIso f.fromNormalization] : IsoOnSections f := by
  apply isoOnSections_of_basis
  intro U x hx
  obtain ⟨V, hV, hxV, hVU⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens hx
  refine ⟨V, hVU, hxV, ?_⟩
  let := (f.app V).hom.toAlgebra
  have hval : IsIso (CommRingCat.ofHom (integralClosure Γ(Y,V) Γ(X,f ⁻¹ᵁ V)).val.toRingHom) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact ⟨Subtype.val_injective, fun a ↦ ⟨⟨a, integral_app_of_universallyClosed f hV a⟩, rfl⟩⟩
  have hi : IsIso (f.toNormalization.app (f.fromNormalization ⁻¹ᵁ V)) := by
    rw [f.toNormalization_app_preimage ⟨V, hV⟩]
    rw [isIso_comp_left_iff, isIso_comp_right_iff]
    exact hval
  have hi' : IsIso ((f.toNormalization ≫ f.fromNormalization).app V) := by
    rw [Scheme.Hom.comp_app]
    infer_instance
  rwa [f.toNormalization_fromNormalization] at hi'
theorem isoOnSections_toNormalization (f : X ⟶ Y) [UniversallyClosed f] [QuasiSeparated f] :
    IsoOnSections f.toNormalization := by
  have := isIso_fromNormalization_toNormalization f
  exact isoOnSections_of_fromNormalization _
theorem IsoOnSections.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsoOnSections f)
    (hg : IsoOnSections g) : IsoOnSections (f ≫ g) := by
  intro U
  rw [Scheme.Hom.comp_app]
  have := hg U
  have := hf (g ⁻¹ᵁ U)
  infer_instance
theorem IsoOnSections.of_isPullback {iX : X ⟶ Z} {iY : Y ⟶ T} {g : Y ⟶ X} {f : T ⟶ Z}
    (H : IsPullback g iY iX f) [Flat f] [QuasiCompact iX] [QuasiSeparated iX]
    (h : IsoOnSections iX) : IsoOnSections iY := by
  apply isoOnSections_of_basis
  intro W x hx
  obtain ⟨U, hU, hxU, -⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp Z.isBasis_affineOpens (show f x ∈ (⊤ : Z.Opens) from Set.mem_univ _)
  obtain ⟨V, hV, hxV, hVW⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens
    (show x ∈ W ⊓ f ⁻¹ᵁ U from ⟨hx, hxU⟩)
  have hVU := hVW.trans inf_le_right
  have he : iY ⁻¹ᵁ V = g ⁻¹ᵁ (iX ⁻¹ᵁ U) ⊓ iY ⁻¹ᵁ V := by
    rw [← Scheme.Hom.comp_preimage, H.w, Scheme.Hom.comp_preimage]
    exact (inf_eq_right.mpr (iY.preimage_mono hVU)).symm
  have hpo := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H hVU le_rfl he hU hV
    (iX.isCompact_preimage hU.isCompact) (iX.isQuasiSeparated_preimage hU.isQuasiSeparated)
  have hleft : IsIso (iX.appLE U (iX ⁻¹ᵁ U) le_rfl) := by rw [iX.appLE_eq_app]; exact h U
  have hsq := (isIso_pushoutSection_iff H hVU le_rfl he).mp hpo
  refine ⟨V, hVW.trans inf_le_left, hxV, ?_⟩
  rw [iY.app_eq_appLE]
  exact hsq.isIso_inr_of_isIso
theorem IsoOnSections.isIso_fromNormalization {f : X ⟶ Y} [QuasiCompact f] [QuasiSeparated f]
    (h : IsoOnSections f) : IsIso f.fromNormalization := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _)
  intro y
  obtain ⟨U, hU, hyU, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (show y ∈ (⊤ : Y.Opens) from Set.mem_univ _)
  refine ⟨U, hyU, (isIso_morphismRestrict_iff_isIso_app _ hU).mpr ?_⟩
  rw [f.fromNormalization_app hU, isIso_comp_right_iff]
  let := (f.app U).hom.toAlgebra
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have := h U
  obtain ⟨hi, hs⟩ := ConcreteCategory.bijective_of_isIso (f.app U)
  refine ⟨fun a b e ↦ hi (congrArg Subtype.val e), fun z ↦ ?_⟩
  obtain ⟨a, ha⟩ := hs z.1
  exact ⟨a, Subtype.ext ha⟩
theorem IsoOnSections.lift {q : X ⟶ Y} [QuasiCompact q] [QuasiSeparated q]
    (hq : IsoOnSections q) (a : X ⟶ T) (b : Y ⟶ Z) (m : T ⟶ Z) [IsIntegralHom m]
    (w : a ≫ m = q ≫ b) : ∃ s : Y ⟶ T, q ≫ s = a ∧ s ≫ m = b := by
  have := hq.isIso_fromNormalization
  let t := q.normalizationDesc (pullback.lift a q w) (pullback.snd m b) (by simp)
  have h₁ : q.toNormalization ≫ t = pullback.lift a q w := q.toNormalization_normalizationDesc ..
  have h₂ : t ≫ pullback.snd m b = q.fromNormalization := q.normalizationDesc_comp ..
  refine ⟨inv q.fromNormalization ≫ t ≫ pullback.fst m b, ?_, ?_⟩
  · nth_rw 1 [← q.toNormalization_fromNormalization]
    rw [Category.assoc, IsIso.hom_inv_id_assoc,
      ← Category.assoc, h₁, pullback.lift_fst]
  · simp [pullback.condition, reassoc_of% h₂]
theorem IsoOnSections.epi {q : X ⟶ Y} [Surjective q] (hq : IsoOnSections q) : Epi q := by
  constructor
  intro Z f g h
  have hb : f.base = g.base := by
    ext y
    obtain ⟨x, rfl⟩ := q.surjective y
    exact congr(($h) x)
  apply Scheme.Hom.ext hb
  intro U
  have := hq (g ⁻¹ᵁ U)
  apply (cancel_mono (q.app (g ⁻¹ᵁ U))).mp
  rw [Category.assoc, q.naturality, ← Category.assoc]
  have hh := Scheme.Hom.congr_app h U
  simp only [Scheme.Hom.comp_app] at hh
  rw [hh]
  simp only [Category.assoc, ← Functor.map_comp]
  congr 1
  conv_rhs => rw [← Category.comp_id (q.app _), ← X.presheaf.map_id]
  congr 2
end Submission.Obl.Mazur__abelian_hom_connected_finite_factor
