import Submission.Lib.HS304SheafWitt
import Mathlib.Topology.Sheaves.Abelian

/-!
# Constant frames of real sheaves

A real sheaf `F` on `X` is *constant on* an open set `W` when finitely many
sections over `W` have germs forming a basis of every stalk at the points of
`W`. This elementary notion is preserved by restriction to smaller opens and by
isomorphisms; maps between sheaves constant on a preconnected open are given
by one linear map. These facts are the sheaf-level input of the generic-ball
closure argument.
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_regular_thick_closure

open CategoryTheory TopologicalSpace Opposite TopCat
open Submission.Lib.HS304SheafWitt

noncomputable section

variable {X : TopCat.{0}}

/-- The germ of a real sheaf, as a linear map. -/
abbrev germL (F : RealSheaf X) (W : Opens X) (x : X) (hx : x ∈ W) :
    F.presheaf.obj (op W) →ₗ[ℝ] F.presheaf.stalk x :=
  (F.presheaf.germ W x hx).hom

/-- The linear map sending coefficients to the germ at `x` of the combination of a
frame of sections. -/
abbrev frameGerm (F : RealSheaf X) {W : Opens X} {ι : Type} [Fintype ι]
    (s : ι → F.presheaf.obj (op W)) (x : X) (hx : x ∈ W) :
    (ι → ℝ) →ₗ[ℝ] F.presheaf.stalk x :=
  germL F W x hx ∘ₗ Fintype.linearCombination ℝ s

/-- A frame of sections over `W` whose germs form a basis of every stalk in `W`. -/
def IsFrame (F : RealSheaf X) (W : Opens X) {ι : Type} [Fintype ι]
    (s : ι → F.presheaf.obj (op W)) : Prop :=
  ∀ (x : X) (hx : x ∈ W), Function.Bijective (frameGerm F s x hx)

/-- `F` is constant on `W` with finite-dimensional stalks. -/
def IsConstOn (F : RealSheaf X) (W : Opens X) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (s : ι → F.presheaf.obj (op W)), IsFrame F W s

/-- The stalk map of a morphism of real sheaves, as a linear map. -/
abbrev stalkL {F G : RealSheaf X} (φ : F ⟶ G) (x : X) :
    F.presheaf.stalk x →ₗ[ℝ] G.presheaf.stalk x :=
  ((TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) x).map φ.hom).hom

/-- The section map of a morphism of real sheaves, as a linear map. -/
abbrev appL {F G : RealSheaf X} (φ : F ⟶ G) (W : Opens X) :
    F.presheaf.obj (op W) →ₗ[ℝ] G.presheaf.obj (op W) :=
  (φ.hom.app (op W)).hom

theorem stalkL_germ {F G : RealSheaf X} (φ : F ⟶ G) (W : Opens X) (x : X) (hx : x ∈ W)
    (s : F.presheaf.obj (op W)) :
    stalkL φ x (germL F W x hx s) = germL G W x hx (appL φ W s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply W x hx φ.hom s

theorem stalkL_comp {F G H : RealSheaf X} (φ : F ⟶ G) (ψ : G ⟶ H) (x : X)
    (v : F.presheaf.stalk x) :
    stalkL (φ ≫ ψ) x v = stalkL ψ x (stalkL φ x v) := by
  change ((TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) x).map (φ.hom ≫ ψ.hom)).hom v = _
  rw [Functor.map_comp]
  rfl

theorem stalkL_id (F : RealSheaf X) (x : X) (v : F.presheaf.stalk x) :
    stalkL (𝟙 F) x v = v := by
  have h : (TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) x).map (𝟙 F : F ⟶ F).hom = 𝟙 _ :=
    (TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) x).map_id F.presheaf
  simp only [stalkL]
  rw [h]
  rfl

theorem appL_comp {F G H : RealSheaf X} (φ : F ⟶ G) (ψ : G ⟶ H) (W : Opens X)
    (v : F.presheaf.obj (op W)) :
    appL (φ ≫ ψ) W v = appL ψ W (appL φ W v) := rfl

/-- Restriction of a section to a smaller open set, as a linear map. -/
abbrev resL (F : RealSheaf X) {W W' : Opens X} (h : W' ≤ W) :
    F.presheaf.obj (op W) →ₗ[ℝ] F.presheaf.obj (op W') :=
  (F.presheaf.map (homOfLE h).op).hom

theorem germL_resL (F : RealSheaf X) {W W' : Opens X} (h : W' ≤ W) (x : X) (hx : x ∈ W')
    (s : F.presheaf.obj (op W)) :
    germL F W' x hx (resL F h s) = germL F W x (h hx) s :=
  TopCat.Presheaf.germ_res_apply F.presheaf (homOfLE h) x hx s

theorem appL_resL {F G : RealSheaf X} (φ : F ⟶ G) {W W' : Opens X} (h : W' ≤ W)
    (s : F.presheaf.obj (op W)) :
    appL φ W' (resL F h s) = resL G h (appL φ W s) := by
  change (F.presheaf.map (homOfLE h).op ≫ φ.hom.app (op W')).hom s =
    (φ.hom.app (op W) ≫ G.presheaf.map (homOfLE h).op).hom s
  rw [φ.hom.naturality]

/-- Two sections with the same germs at every point are equal. -/
theorem section_eq_of_germ (F : RealSheaf X) (W : Opens X) (s t : F.presheaf.obj (op W))
    (h : ∀ (x : X) (hx : x ∈ W), germL F W x hx s = germL F W x hx t) : s = t :=
  TopCat.Presheaf.section_ext F W s t h

/-- A section with zero germ at `x` vanishes on a neighbourhood of `x`. -/
theorem exists_res_eq_zero (F : RealSheaf X) {W : Opens X} (x : X) (hx : x ∈ W)
    (s : F.presheaf.obj (op W)) (h : germL F W x hx s = 0) :
    ∃ (N : Opens X) (hN : N ≤ W), x ∈ N ∧ resL F hN s = 0 := by
  have h' : F.presheaf.germ W x hx s = F.presheaf.germ W x hx 0 := by
    rw [map_zero]
    exact h
  obtain ⟨N, hxN, iU, iV, e⟩ := F.presheaf.germ_eq x hx hx s 0 h'
  refine ⟨N, iU.le, hxN, ?_⟩
  have e' : (F.presheaf.map iU.op).hom s = (F.presheaf.map iV.op).hom 0 := e
  rw [map_zero] at e'
  have hi : iU = homOfLE iU.le := rfl
  rw [hi] at e'
  exact e'

/-- Every germ at `x` is the germ of a section over a neighbourhood of `x` inside `W`. -/
theorem exists_germ_eq_le (F : RealSheaf X) {W : Opens X} (x : X) (hx : x ∈ W)
    (t : F.presheaf.stalk x) :
    ∃ (N : Opens X) (_ : N ≤ W) (hxN : x ∈ N) (s : F.presheaf.obj (op N)),
      germL F N x hxN s = t := by
  obtain ⟨N, hN, hxN, s, hs⟩ := F.presheaf.exists_le_germ_eq t hx
  exact ⟨N, hN, hxN, s, hs⟩

namespace IsFrame

variable {F : RealSheaf X} {W : Opens X} {ι : Type} [Fintype ι]
  {s : ι → F.presheaf.obj (op W)}

/-- The germ isomorphism of a frame at a point. -/
def equiv (hs : IsFrame F W s) (x : X) (hx : x ∈ W) :
    (ι → ℝ) ≃ₗ[ℝ] F.presheaf.stalk x :=
  LinearEquiv.ofBijective (frameGerm F s x hx) (hs x hx)

theorem equiv_apply (hs : IsFrame F W s) (x : X) (hx : x ∈ W) (c : ι → ℝ) :
    hs.equiv x hx c = germL F W x hx (Fintype.linearCombination ℝ s c) := rfl

/-- A frame restricts to a frame of every smaller open set. -/
theorem mono (hs : IsFrame F W s) {W' : Opens X} (h : W' ≤ W) :
    IsFrame F W' (fun i => resL F h (s i)) := by
  intro x hx
  have heq : frameGerm F (fun i => resL F h (s i)) x hx = frameGerm F s x (h hx) := by
    apply LinearMap.ext
    intro c
    simp only [frameGerm, LinearMap.coe_comp, Function.comp_apply,
      Fintype.linearCombination_apply]
    rw [← germL_resL F h x hx]
    congr 1
    simp only [map_sum, map_smul]
  rw [heq]
  exact hs x (h hx)

/-- A frame transported along an isomorphism of sheaves. -/
theorem ofIso (hs : IsFrame F W s) {G : RealSheaf X} (e : F ≅ G) :
    IsFrame G W (fun i => appL e.hom W (s i)) := by
  intro x hx
  have heq : frameGerm G (fun i => appL e.hom W (s i)) x hx =
      stalkL e.hom x ∘ₗ frameGerm F s x hx := by
    apply LinearMap.ext
    intro c
    simp only [frameGerm, LinearMap.coe_comp, Function.comp_apply,
      Fintype.linearCombination_apply]
    rw [stalkL_germ]
    congr 1
    simp only [map_sum, map_smul]
  rw [heq, LinearMap.coe_comp]
  refine Function.Bijective.comp ?_ (hs x hx)
  have hinv : Function.LeftInverse (stalkL e.inv x) (stalkL e.hom x) := by
    intro v
    rw [← stalkL_comp, e.hom_inv_id, stalkL_id]
  have hinv' : Function.RightInverse (stalkL e.inv x) (stalkL e.hom x) := by
    intro v
    rw [← stalkL_comp, e.inv_hom_id, stalkL_id]
  exact ⟨hinv.injective, hinv'.surjective⟩

end IsFrame

theorem IsConstOn.mono {F : RealSheaf X} {W W' : Opens X} (hF : IsConstOn F W) (h : W' ≤ W) :
    IsConstOn F W' := by
  obtain ⟨ι, _, s, hs⟩ := hF
  exact ⟨ι, inferInstance, _, hs.mono h⟩

theorem IsConstOn.ofIso {F G : RealSheaf X} {W : Opens X} (hF : IsConstOn F W) (e : F ≅ G) :
    IsConstOn G W := by
  obtain ⟨ι, _, s, hs⟩ := hF
  exact ⟨ι, inferInstance, _, hs.ofIso e⟩

/-- A sheaf with zero stalks on `W` is constant on `W`, with the empty frame. -/
theorem isConstOn_of_stalk_subsingleton {F : RealSheaf X} {W : Opens X}
    (h : ∀ (x : X), x ∈ W → Subsingleton (F.presheaf.stalk x)) : IsConstOn F W := by
  refine ⟨Empty, inferInstance, fun e => e.elim, ?_⟩
  intro x hx
  have := h x hx
  constructor
  · intro a b _
    funext e
    exact e.elim
  · intro v
    exact ⟨0, Subsingleton.elim _ _⟩

theorem stalk_subsingleton_of_isZero {F : RealSheaf X} (hF : Limits.IsZero F) (x : X) :
    Subsingleton (F.presheaf.stalk x) := by
  have h : Limits.IsZero ((TopCat.Sheaf.forget (ModuleCat ℝ) X ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) x).obj F) := Functor.map_isZero _ hF
  exact (ModuleCat.isZero_iff_subsingleton).mp h

theorem isConstOn_of_isZero {F : RealSheaf X} (hF : Limits.IsZero F) (W : Opens X) :
    IsConstOn F W :=
  isConstOn_of_stalk_subsingleton (fun x _ => stalk_subsingleton_of_isZero hF x)

end

end Submission.Obl.hs304_semialgebraic_regular_thick_closure

namespace Submission.Obl.hs304_semialgebraic_regular_thick_closure

open CategoryTheory TopologicalSpace Opposite TopCat
open Submission.Lib.HS304SheafWitt

noncomputable section

variable {X : TopCat.{0}}

namespace IsFrame

variable {F G : RealSheaf X} {W : Opens X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {s : ι → F.presheaf.obj (op W)} {t : κ → G.presheaf.obj (op W)}

/-- The stalk map of `φ` at `x`, in the coordinates of two frames. -/
def coord (hs : IsFrame F W s) (ht : IsFrame G W t) (φ : F ⟶ G) (x : X) (hx : x ∈ W) :
    (ι → ℝ) →ₗ[ℝ] (κ → ℝ) :=
  (ht.equiv x hx).symm.toLinearMap ∘ₗ stalkL φ x ∘ₗ (hs.equiv x hx).toLinearMap

theorem equiv_coord (hs : IsFrame F W s) (ht : IsFrame G W t) (φ : F ⟶ G) (x : X)
    (hx : x ∈ W) (c : ι → ℝ) :
    ht.equiv x hx (coord hs ht φ x hx c) =
      germL G W x hx (appL φ W (Fintype.linearCombination ℝ s c)) := by
  simp only [coord, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply]
  rw [equiv_apply, stalkL_germ]

/-- In a frame, the coordinates of the image of a basis vector are locally constant. -/
theorem coord_locallyConstant (hs : IsFrame F W s) (ht : IsFrame G W t) (φ : F ⟶ G)
    (c : ι → ℝ) :
    IsLocallyConstant (fun y : (W : Set X) => coord hs ht φ y.1 y.2 c) := by
  rw [IsLocallyConstant.iff_exists_open]
  rintro ⟨y, hy⟩
  set σ := appL φ W (Fintype.linearCombination ℝ s c) -
    Fintype.linearCombination ℝ t (coord hs ht φ y hy c) with hσ
  have hgerm : germL G W y hy σ = 0 := by
    rw [hσ, map_sub, ← equiv_coord hs ht φ y hy c, ← equiv_apply ht y hy, sub_self]
  obtain ⟨N, hNW, hyN, hN⟩ := exists_res_eq_zero G y hy σ hgerm
  refine ⟨Subtype.val ⁻¹' (N : Set X), N.isOpen.preimage continuous_subtype_val, hyN, ?_⟩
  rintro ⟨z, hzW⟩ hzN
  have hzN' : z ∈ N := hzN
  apply (ht.equiv z hzW).injective
  rw [equiv_coord, equiv_apply]
  have h0 : germL G W z hzW σ = 0 := by
    rw [← germL_resL G hNW z hzN', hN, map_zero]
  rw [hσ, map_sub, sub_eq_zero] at h0
  exact h0

/-- Maps between sheaves with frames over a preconnected open set are constant. -/
theorem exists_linearMap (hW : IsPreconnected (W : Set X)) (hs : IsFrame F W s)
    (ht : IsFrame G W t) (φ : F ⟶ G) :
    ∃ g : (ι → ℝ) →ₗ[ℝ] (κ → ℝ), ∀ c : ι → ℝ,
      appL φ W (Fintype.linearCombination ℝ s c) = Fintype.linearCombination ℝ t (g c) := by
  by_cases hne : (W : Set X).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hpre : PreconnectedSpace (W : Set X) := Subtype.preconnectedSpace hW
    refine ⟨coord hs ht φ x₀ hx₀, fun c => ?_⟩
    apply section_eq_of_germ
    intro y hy
    have hc : coord hs ht φ y hy c = coord hs ht φ x₀ hx₀ c :=
      (coord_locallyConstant hs ht φ c).apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨x₀, hx₀⟩
    have h1 := equiv_coord hs ht φ y hy c
    rw [hc, equiv_apply] at h1
    exact h1.symm
  · refine ⟨0, fun c => ?_⟩
    apply section_eq_of_germ
    intro y hy
    exact absurd ⟨y, hy⟩ hne

end IsFrame

end

end Submission.Obl.hs304_semialgebraic_regular_thick_closure
