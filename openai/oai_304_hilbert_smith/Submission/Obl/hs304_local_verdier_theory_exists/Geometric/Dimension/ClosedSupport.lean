-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/ClosedSupport.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.Basic
import Submission.Lib.HS304SheafCharacters.LocallyConstantSheaf
import Mathlib.Topology.Sheaves.LocallySurjective

/-!
# Sheaves supported on closed subsets and the closed Mayer-Vietoris sequence

`L Z` is the constant real sheaf of a subset `Z`, pushed forward to the ambient space:
its sections over `U` are the locally constant functions on the points of `Z` in `U`.
For closed `A` and `B`, restrictions give a short exact sequence
`L (A ∪ B) ⟶ L A ⊞ L B ⟶ L (A ∩ B)`.
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

variable {X : TopCat.{0}}

/-- Sections over `U`. -/
abbrev sec (F : RealSheaf X) (U : Opens X) : ModuleCat.{0} ℝ := F.obj.obj (op U)

abbrev secMap {F G : RealSheaf X} (φ : F ⟶ G) (U : Opens X) : sec F U ⟶ sec G U :=
  φ.hom.app (op U)

/-- A short complex of real sheaves which is left exact on every section module and
whose second map is locally surjective is short exact. -/
theorem shortExact_of_sections {S : ShortComplex (RealSheaf X)}
    (hinj : ∀ U : Opens X, Function.Injective (secMap S.f U))
    (hex : ∀ (U : Opens X) (s : sec S.X₂ U), secMap S.g U s = 0 →
      ∃ t : sec S.X₁ U, secMap S.f U t = s)
    (hsurj : TopCat.Presheaf.IsLocallySurjective S.g.hom) : S.ShortExact := by
  have hepi : Epi S.g := (TopCat.Sheaf.isLocallySurjective_iff_epi S.g).1 hsurj
  have hmono : Mono S.f := by
    have : ∀ U, Mono (S.f.hom.app U) := fun U => by
      rw [ModuleCat.mono_iff_injective]
      exact hinj U.unop
    have : Mono S.f.hom := NatTrans.mono_of_mono_app _
    exact (sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).mono_of_mono_map this
  have hexact : S.Exact := by
    rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
    intro x
    rw [ShortComplex.moduleCat_exact_iff]
    intro y hy
    obtain ⟨U, hxU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq S.X₂.obj y
    change (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x).map S.g.hom
      (TopCat.Presheaf.germ S.X₂.obj U x hxU s) = 0 at hy
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at hy
    have h0 : TopCat.Presheaf.germ S.X₃.obj U x hxU (secMap S.g U s) = TopCat.Presheaf.germ S.X₃.obj U x hxU 0 := by
      rw [map_zero]; exact hy
    obtain ⟨W, hxW, iU, iU', hW⟩ := TopCat.Presheaf.germ_eq S.X₃.obj x hxU hxU _ _ h0
    have hW' : secMap S.g W (S.X₂.obj.map iU.op s) = 0 := by
      have := congrArg (fun φ => φ s) (S.g.hom.naturality iU.op)
      change secMap S.g W (S.X₂.obj.map iU.op s) = S.X₃.obj.map iU.op (secMap S.g U s) at this
      rw [this, hW, map_zero]
    obtain ⟨t, ht⟩ := hex W _ hW'
    refine ⟨TopCat.Presheaf.germ S.X₁.obj W x hxW t, ?_⟩
    change (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x).map S.f.hom
      (TopCat.Presheaf.germ S.X₁.obj W x hxW t) = TopCat.Presheaf.germ S.X₂.obj U x hxU s
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
    change TopCat.Presheaf.germ S.X₂.obj W x hxW (secMap S.f W t) = _
    rw [ht, TopCat.Presheaf.germ_res_apply]
  exact ⟨hexact⟩


open Submission.Lib.HS304SheafCharacters

variable {X : TopCat.{0}}

/-- Inclusion of a subset, as a map of topological spaces. -/
def incl (Z : Set X) : TopCat.of Z ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The constant real sheaf of `Z`, pushed forward to `X`: its sections over `U` are the
locally constant real functions on the part of `Z` lying in `U`. -/
def L (Z : Set X) : RealSheaf X :=
  (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (incl Z)).obj
    (locallyConstantModuleSheaf ℝ (TopCat.of Z))

/-- The points of `Z` lying in `U`. -/
abbrev Pre (Z : Set X) (U : Opens X) : Type := (Opens.map (incl Z)).obj U

example (Z : Set X) (U : Opens X) : sec (L Z) U = ModuleCat.of ℝ (LocallyConstant (Pre Z U) ℝ) := rfl

/-- The inclusion of the part of `Z'` in `U` into the part of `Z` in `U`. -/
def preMap {Z Z' : Set X} (h : Z' ⊆ Z) (U : Opens X) : C(Pre Z' U, Pre Z U) :=
  ⟨fun w => ⟨⟨w.1.1, h w.1.2⟩, w.2⟩, by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val⟩

/-- Restriction from `Z` to a smaller `Z'`. -/
def res {Z Z' : Set X} (h : Z' ⊆ Z) : L Z ⟶ L Z' :=
  ObjectProperty.homMk
    { app := fun U => ModuleCat.ofHom (LocallyConstant.comapₗ ℝ (preMap h U.unop))
      naturality := by intros; rfl }

/-- A section of `L Z`, read as a locally constant function. -/
def lc {Z : Set X} {U : Opens X} (f : sec (L Z) U) : LocallyConstant (Pre Z U) ℝ := f

/-- A locally constant function, read as a section of `L Z`. -/
def ofLC {Z : Set X} {U : Opens X} (f : LocallyConstant (Pre Z U) ℝ) : sec (L Z) U := f

@[simp] theorem lc_ofLC {Z : Set X} {U : Opens X} (f : LocallyConstant (Pre Z U) ℝ) :
    lc (ofLC f) = f := rfl

@[simp] theorem ofLC_lc {Z : Set X} {U : Opens X} (f : sec (L Z) U) : ofLC (lc f) = f := rfl

theorem lc_injective {Z : Set X} {U : Opens X} : Function.Injective (lc (Z := Z) (U := U)) :=
  fun _ _ h => h

@[simp] theorem lc_add {Z : Set X} {U : Opens X} (f g : sec (L Z) U) :
    lc (f + g) = lc f + lc g := rfl

@[simp] theorem lc_neg {Z : Set X} {U : Opens X} (f : sec (L Z) U) : lc (-f) = -lc f := rfl

@[simp] theorem lc_zero {Z : Set X} {U : Opens X} : lc (0 : sec (L Z) U) = 0 := rfl

@[simp] theorem res_apply {Z Z' : Set X} (h : Z' ⊆ Z) (U : Opens X) (f : sec (L Z) U)
    (w : Pre Z' U) : lc (secMap (res h) U f) w = lc f (preMap h U w) := rfl

theorem res_comp {Z Z' Z'' : Set X} (h : Z' ⊆ Z) (h' : Z'' ⊆ Z') :
    res h ≫ res h' = res (h'.trans h) := rfl

theorem res_id (Z : Set X) : res (subset_refl Z) = 𝟙 (L Z) := rfl


open Submission.Lib.HS304SheafCharacters Topology Filter

variable {X : TopCat.{0}}

theorem secMap_comp {F G K : RealSheaf X} (φ : F ⟶ G) (ψ : G ⟶ K) (U : Opens X) :
    secMap (φ ≫ ψ) U = secMap φ U ≫ secMap ψ U := rfl

theorem secMap_add {F G : RealSheaf X} (φ ψ : F ⟶ G) (U : Opens X) :
    secMap (φ + ψ) U = secMap φ U + secMap ψ U := rfl

theorem secMap_neg {F G : RealSheaf X} (φ : F ⟶ G) (U : Opens X) :
    secMap (-φ) U = -secMap φ U := rfl

theorem secMap_id (F : RealSheaf X) (U : Opens X) : secMap (𝟙 F) U = 𝟙 _ := rfl

theorem secMap_zero (F G : RealSheaf X) (U : Opens X) : secMap (0 : F ⟶ G) U = 0 := rfl


open Submission.Lib.HS304SheafCharacters Topology Filter

variable {X : TopCat.{0}}

/-- The ambient point of a point of `Pre Z U`. -/
abbrev pt' {Z : Set X} {U : Opens X} (w : Pre Z U) : X := w.1.1

theorem isInducing_pt' (Z : Set X) (U : Opens X) : IsInducing (pt' (Z := Z) (U := U)) :=
  (IsInducing.subtypeVal).comp IsInducing.subtypeVal

/-- Local constancy on `Pre Z U`, stated with ambient open sets. -/
theorem lc_ambient {Z : Set X} {U : Opens X} (f : LocallyConstant (Pre Z U) ℝ) (w₀ : Pre Z U) :
    ∃ O : Set X, IsOpen O ∧ pt' w₀ ∈ O ∧ ∀ w : Pre Z U, pt' w ∈ O → f w = f w₀ := by
  have h : IsOpen (f ⁻¹' {f w₀}) := f.isLocallyConstant.isOpen_fiber _
  obtain ⟨O, hO, hOe⟩ := (isInducing_pt' Z U).isOpen_iff.1 h
  refine ⟨O, hO, ?_, fun w hw => ?_⟩
  · have : w₀ ∈ pt' ⁻¹' O := by rw [hOe]; rfl
    exact this
  · have : w ∈ pt' ⁻¹' O := hw
    rw [hOe] at this
    exact this

theorem isLocallyConstant_of_ambient {Z : Set X} {U : Opens X} (g : Pre Z U → ℝ)
    (hg : ∀ w₀ : Pre Z U, ∃ O : Set X, IsOpen O ∧ pt' w₀ ∈ O ∧
      ∀ w : Pre Z U, pt' w ∈ O → g w = g w₀) : IsLocallyConstant g := by
  rw [IsLocallyConstant.iff_exists_open]
  intro w₀
  obtain ⟨O, hO, hw₀, hO'⟩ := hg w₀
  exact ⟨pt' ⁻¹' O, hO.preimage (isInducing_pt' Z U).continuous, hw₀, fun w hw => hO' w hw⟩


open Submission.Lib.HS304SheafCharacters Topology Filter

variable {X : TopCat.{0}}

section Biprod

variable {P Q : RealSheaf X} (U : Opens X)

theorem biprod_sec_eq (s : sec (P ⊞ Q) U) :
    s = secMap biprod.inl U (secMap biprod.fst U s) +
      secMap biprod.inr U (secMap biprod.snd U s) := by
  have h := congrArg (fun φ : P ⊞ Q ⟶ P ⊞ Q => secMap φ U s) (biprod.total (X := P) (Y := Q))
  simp only [secMap_add, secMap_comp, secMap_id] at h
  exact h.symm

@[simp] theorem fst_inl (a : sec P U) :
    secMap (biprod.fst : P ⊞ Q ⟶ P) U (secMap biprod.inl U a) = a := by
  rw [← ConcreteCategory.comp_apply, ← secMap_comp, biprod.inl_fst]; rfl

@[simp] theorem snd_inl (a : sec P U) :
    secMap (biprod.snd : P ⊞ Q ⟶ Q) U (secMap biprod.inl U a) = 0 := by
  rw [← ConcreteCategory.comp_apply, ← secMap_comp, biprod.inl_snd]; rfl

@[simp] theorem fst_inr (b : sec Q U) :
    secMap (biprod.fst : P ⊞ Q ⟶ P) U (secMap biprod.inr U b) = 0 := by
  rw [← ConcreteCategory.comp_apply, ← secMap_comp, biprod.inr_fst]; rfl

@[simp] theorem snd_inr (b : sec Q U) :
    secMap (biprod.snd : P ⊞ Q ⟶ Q) U (secMap biprod.inr U b) = b := by
  rw [← ConcreteCategory.comp_apply, ← secMap_comp, biprod.inr_snd]; rfl

theorem biprod_sec_ext {s t : sec (P ⊞ Q) U}
    (h₁ : secMap biprod.fst U s = secMap biprod.fst U t)
    (h₂ : secMap biprod.snd U s = secMap biprod.snd U t) : s = t := by
  rw [biprod_sec_eq U s, biprod_sec_eq U t, h₁, h₂]

end Biprod

section MayerVietoris

variable (A B : Set X)

/-- The two restrictions from a union. -/
def mvF : L (A ∪ B) ⟶ L A ⊞ L B :=
  biprod.lift (res Set.subset_union_left) (res Set.subset_union_right)

/-- The difference of the two restrictions to the intersection. -/
def mvG : L A ⊞ L B ⟶ L (A ∩ B) :=
  biprod.desc (res Set.inter_subset_left) (-res Set.inter_subset_right)

theorem mv_zero : mvF A B ≫ mvG A B = 0 := by
  simp only [mvF, mvG, biprod.lift_desc, Preadditive.comp_neg, res_comp, add_neg_cancel]

/-- The closed Mayer-Vietoris short complex. -/
def mvComplex : ShortComplex (RealSheaf X) := ShortComplex.mk (mvF A B) (mvG A B) (mv_zero A B)

end MayerVietoris


open Submission.Lib.HS304SheafCharacters Topology Filter

variable {X : TopCat.{0}}

section MayerVietoris

variable {A B : Set X}

theorem fst_mvF (U : Opens X) (s : sec (L (A ∪ B)) U) :
    secMap biprod.fst U (secMap (mvF A B) U s) = secMap (res Set.subset_union_left) U s := by
  rw [← ConcreteCategory.comp_apply, ← secMap_comp, mvF, biprod.lift_fst]

theorem snd_mvF (U : Opens X) (s : sec (L (A ∪ B)) U) :
    secMap biprod.snd U (secMap (mvF A B) U s) = secMap (res Set.subset_union_right) U s := by
  rw [← ConcreteCategory.comp_apply, ← secMap_comp, mvF, biprod.lift_snd]

theorem mvG_apply (U : Opens X) (s : sec (L A ⊞ L B) U) :
    secMap (mvG A B) U s = secMap (res Set.inter_subset_left) U (secMap biprod.fst U s) -
      secMap (res Set.inter_subset_right) U (secMap biprod.snd U s) := by
  rw [mvG, biprod.desc_eq, secMap_add, secMap_comp, secMap_comp, secMap_neg]
  simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_neg, LinearMap.neg_apply,
    ConcreteCategory.comp_apply]
  rfl

theorem mv_injective (U : Opens X) : Function.Injective (secMap (mvF A B) U) := by
  intro s t hst
  apply lc_injective
  ext w
  rcases w.1.2 with hw | hw
  · have h := congrArg (fun r => lc (secMap biprod.fst U r) ⟨⟨w.1.1, hw⟩, w.2⟩) hst
    simp only [fst_mvF, res_apply] at h
    exact h
  · have h := congrArg (fun r => lc (secMap biprod.snd U r) ⟨⟨w.1.1, hw⟩, w.2⟩) hst
    simp only [snd_mvF, res_apply] at h
    exact h

end MayerVietoris


open Submission.Lib.HS304SheafCharacters Topology Filter

variable {X : TopCat.{0}}

@[simp] theorem lc_sub {Z : Set X} {U : Opens X} (f g : sec (L Z) U) :
    lc (f - g) = lc f - lc g := rfl

section MayerVietoris

variable {A B : Set X}

theorem mv_exact_middle (hA : IsClosed A) (hB : IsClosed B) (U : Opens X)
    (s : sec (L A ⊞ L B) U) (hs : secMap (mvG A B) U s = 0) :
    ∃ t, secMap (mvF A B) U t = s := by
  classical
  set a := lc (secMap biprod.fst U s) with ha
  set b := lc (secMap biprod.snd U s) with hb
  have hab : ∀ w : Pre (A ∩ B) U,
      a ⟨⟨w.1.1, w.1.2.1⟩, w.2⟩ = b ⟨⟨w.1.1, w.1.2.2⟩, w.2⟩ := by
    intro w
    have := congrArg (fun r => lc r w) hs
    simp only [mvG_apply, lc_sub, res_apply, lc_zero, LocallyConstant.coe_sub,
      Pi.sub_apply, LocallyConstant.coe_zero, Pi.zero_apply] at this
    exact sub_eq_zero.1 this
  let c : Pre (A ∪ B) U → ℝ := fun w =>
    if h : pt' w ∈ A then a ⟨⟨w.1.1, h⟩, w.2⟩ else b ⟨⟨w.1.1, w.1.2.resolve_left h⟩, w.2⟩
  have hc : IsLocallyConstant c := by
    apply isLocallyConstant_of_ambient
    intro w₀
    by_cases hA0 : pt' w₀ ∈ A
    · obtain ⟨Oa, hOa, ha0, haO⟩ := lc_ambient a ⟨⟨w₀.1.1, hA0⟩, w₀.2⟩
      by_cases hB0 : pt' w₀ ∈ B
      · obtain ⟨Ob, hOb, hb0, hbO⟩ := lc_ambient b ⟨⟨w₀.1.1, hB0⟩, w₀.2⟩
        refine ⟨Oa ∩ Ob, hOa.inter hOb, ⟨ha0, hb0⟩, fun w hw => ?_⟩
        have hc0 : c w₀ = a ⟨⟨w₀.1.1, hA0⟩, w₀.2⟩ := by simp only [c, hA0, dite_true]
        rw [hc0]
        by_cases hwA : pt' w ∈ A
        · have : c w = a ⟨⟨w.1.1, hwA⟩, w.2⟩ := by simp only [c, hwA, dite_true]
          rw [this]
          exact haO ⟨⟨w.1.1, hwA⟩, w.2⟩ hw.1
        · have : c w = b ⟨⟨w.1.1, w.1.2.resolve_left hwA⟩, w.2⟩ := by simp only [c, hwA, dite_false]
          rw [this, hbO ⟨⟨w.1.1, w.1.2.resolve_left hwA⟩, w.2⟩ hw.2]
          exact (hab ⟨⟨w₀.1.1, hA0, hB0⟩, w₀.2⟩).symm
      · refine ⟨Oa ∩ Bᶜ, hOa.inter hB.isOpen_compl, ⟨ha0, hB0⟩, fun w hw => ?_⟩
        have hwA : pt' w ∈ A := w.1.2.resolve_right hw.2
        have : c w = a ⟨⟨w.1.1, hwA⟩, w.2⟩ := by simp only [c, hwA, dite_true]
        rw [this, show c w₀ = a ⟨⟨w₀.1.1, hA0⟩, w₀.2⟩ from by simp only [c, hA0, dite_true]]
        exact haO ⟨⟨w.1.1, hwA⟩, w.2⟩ hw.1
    · obtain ⟨Ob, hOb, hb0, hbO⟩ := lc_ambient b ⟨⟨w₀.1.1, w₀.1.2.resolve_left hA0⟩, w₀.2⟩
      refine ⟨Ob ∩ Aᶜ, hOb.inter hA.isOpen_compl, ⟨hb0, hA0⟩, fun w hw => ?_⟩
      have hwA : pt' w ∉ A := hw.2
      have : c w = b ⟨⟨w.1.1, w.1.2.resolve_left hwA⟩, w.2⟩ := by simp only [c, hwA, dite_false]
      rw [this, show c w₀ = b ⟨⟨w₀.1.1, w₀.1.2.resolve_left hA0⟩, w₀.2⟩ from by simp only [c, hA0, dite_false]]
      exact hbO _ hw.1
  refine ⟨ofLC ⟨c, hc⟩, biprod_sec_ext U ?_ ?_⟩
  · rw [fst_mvF]
    apply lc_injective
    ext w
    simp only [res_apply, lc_ofLC, LocallyConstant.coe_mk]
    simp only [c, show pt' (preMap Set.subset_union_left U w) ∈ A from w.1.2, dite_true]
    rfl
  · rw [snd_mvF]
    apply lc_injective
    ext w
    simp only [res_apply, lc_ofLC, LocallyConstant.coe_mk]
    by_cases hwA : pt' w ∈ A
    · have : c (preMap Set.subset_union_right U w) = a ⟨⟨w.1.1, hwA⟩, w.2⟩ := by
        simp only [c, show pt' (preMap Set.subset_union_right U w) ∈ A from hwA, dite_true]
        rfl
      rw [this]
      exact hab ⟨⟨w.1.1, hwA, w.1.2⟩, w.2⟩
    · simp only [c, show pt' (preMap Set.subset_union_right U w) ∉ A from hwA, dite_false]
      rfl

end MayerVietoris


open Submission.Lib.HS304SheafCharacters Topology Filter

variable {X : TopCat.{0}}

@[simp] theorem lc_restrict {Z : Set X} {U V : Opens X} (h : V ≤ U) (f : sec (L Z) U)
    (w : Pre Z V) : lc ((L Z).obj.map (homOfLE h).op f) w = lc f ⟨w.1, h w.2⟩ := rfl

section MayerVietoris

variable {A B : Set X}

theorem mv_locallySurjective (hA : IsClosed A) (hB : IsClosed B) :
    TopCat.Presheaf.IsLocallySurjective (mvG A B).hom := by
  rw [TopCat.Presheaf.isLocallySurjective_iff]
  intro U t x hxU
  by_cases hx : x ∈ A ∩ B
  · let w₀ : Pre (A ∩ B) U := ⟨⟨x, hx⟩, hxU⟩
    obtain ⟨O, hO, hxO, hOc⟩ := lc_ambient (lc (show sec (L (A ∩ B)) U from t)) w₀
    let V : Opens X := U ⊓ ⟨O, hO⟩
    have hVU : V ≤ U := inf_le_left
    refine ⟨V, hVU, ⟨secMap biprod.inl V
      (ofLC (LocallyConstant.const (Pre A V) (lc (show sec (L (A ∩ B)) U from t) w₀))), ?_⟩,
      ⟨hxU, hxO⟩⟩
    apply lc_injective
    ext w
    have hg : secMap (mvG A B) V (secMap biprod.inl V
        (ofLC (LocallyConstant.const (Pre A V) (lc (show sec (L (A ∩ B)) U from t) w₀)))) =
        secMap (res Set.inter_subset_left) V
          (ofLC (LocallyConstant.const (Pre A V) (lc (show sec (L (A ∩ B)) U from t) w₀))) := by
      rw [← ConcreteCategory.comp_apply, ← secMap_comp, mvG, biprod.inl_desc]
    erw [hg]
    rw [res_apply, lc_ofLC, LocallyConstant.coe_const, Function.const_apply]
    exact (hOc ⟨w.1, hVU w.2⟩ w.2.2).symm
  · let V : Opens X := U ⊓ ⟨(A ∩ B)ᶜ, (hA.inter hB).isOpen_compl⟩
    have hVU : V ≤ U := inf_le_left
    refine ⟨V, hVU, ⟨0, ?_⟩, ⟨hxU, hx⟩⟩
    apply lc_injective
    ext w
    exact absurd w.1.2 w.2.2

end MayerVietoris


variable {X : TopCat.{0}} {A B : Set X}

/-- The closed Mayer-Vietoris sequence is short exact. -/
theorem mv_shortExact (hA : IsClosed A) (hB : IsClosed B) : (mvComplex A B).ShortExact :=
  shortExact_of_sections (S := mvComplex A B) (fun U => mv_injective U)
    (fun U s hs => mv_exact_middle hA hB U s hs) (mv_locallySurjective hA hB)

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
