-- Adapted from LOT tree oai_304_hilbert_smith, obligation o186, session x0833,
-- commit 2472c500ea975cb0266bc9337ad6bba51ccd2b4d, file Submission/Obl/hs304_contractible_open_witt_surjectivity/TestCollapse.lean.
-- Original same-tree source credits below are retained unchanged.
import Submission.Obl.hs304_test_witt_localization.Surjectivity.CompactCollapse

set_option autoImplicit false

namespace Submission.Obl.hs304_test_witt_localization.Surjectivity

open Set Topology
open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CompactSourceFunctors

noncomputable section

/-- Locally closed subspaces of test spaces have the required Euclidean model. -/
def subspaceTest (X : TestSpace) (V : Set X.top) (hV : IsLocallyClosed V) : TestSpace where
  top := TopCat.of V
  euclidean := by
    obtain ⟨n, s, hs, ⟨e⟩⟩ := X.euclidean
    let f : X.top → EuclideanSpace ℝ (Fin n) := Subtype.val ∘ e
    have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp e.isEmbedding
    have hr : range f = s := by
      rw [show f = Subtype.val ∘ e from rfl, range_comp, e.surjective.range_eq,
        image_univ, Subtype.range_val]
    have hfV : IsEmbedding (f ∘ (Subtype.val : V → X.top)) :=
      hf.comp IsEmbedding.subtypeVal
    refine ⟨n, range (f ∘ (Subtype.val : V → X.top)), ?_, ⟨hfV.toHomeomorph⟩⟩
    rw [range_comp, Subtype.range_val]
    exact hV.image hf.isInducing (hr ▸ hs)

/-- Restrict an ambient self-map to an open test subspace. -/
def liftOpenMap (X U : TestSpace) (i : C(U.top, X.top)) (hi : IsOpenEmbedding i)
    (g : C(X.top, X.top)) (hg : MapsTo g (range i) (range i)) : C(U.top, U.top) :=
  let e := hi.isEmbedding.toHomeomorph
  ⟨fun u => e.symm ⟨g (i u), hg (mem_range_self u)⟩,
    e.symm.continuous.comp ((g.continuous.comp i.continuous).subtype_mk _)⟩

theorem liftOpenMap_comp (X U : TestSpace) (i : C(U.top, X.top)) (hi : IsOpenEmbedding i)
    (g : C(X.top, X.top)) (hg : MapsTo g (range i) (range i)) :
    i.comp (liftOpenMap X U i hi g hg) = g.comp i := by
  ext u
  exact congrArg Subtype.val (hi.isEmbedding.toHomeomorph.apply_symm_apply
    ⟨g (i u), hg (mem_range_self u)⟩)

/-- A compact ambient modification restricts to a proper map on the open. -/
theorem proper_liftOpenMap (X U : TestSpace) (i : C(U.top, X.top)) (hi : IsOpenEmbedding i)
    (g : C(X.top, X.top)) (hg : MapsTo g (range i) (range i))
    {S : Set X.top} (hS : IsCompact S) (hSV : S ⊆ range i) (hgid : EqOn g id Sᶜ) :
    IsProperMap (liftOpenMap X U i hi g hg) := by
  let : T2Space U.top := testSpace_t2 U
  let : LocallyCompactSpace U.top := testSpace_locallyCompact U
  apply proper_of_eq_id_off_compact _ (hi.isInducing.isCompact_preimage' hS hSV)
  intro u hu
  apply hi.injective
  have hc := ContinuousMap.congr_fun (liftOpenMap_comp X U i hi g hg) u
  exact hc.trans (hgid hu)

/-- The collapse in the actual open-embedding presentation used by Geometry. -/
theorem exists_test_open_collapse (X U : TestSpace) (i : C(U.top, X.top))
    (hi : IsOpenEmbedding i) [ContractibleSpace U.top]
    {K : Set U.top} (hK : IsCompact K) :
    ∃ (b : U.top) (g : C(X.top, X.top)) (S : Set X.top),
      IsProperMap g ∧ (∀ u ∈ K, g (i u) = i b) ∧
      MapsTo g (range i) (range i) ∧ (ContinuousMap.id X.top).Homotopic g ∧
      IsCompact S ∧ S ⊆ range i ∧ EqOn g id Sᶜ ∧ MapsTo g S S := by
  let : T2Space X.top := testSpace_t2 X
  let : LocallyCompactSpace X.top := testSpace_locallyCompact X
  let e : U.top ≃ₜ range i := hi.isEmbedding.toHomeomorph
  let : ContractibleSpace (range i) := e.symm.contractibleSpace
  obtain ⟨b, g, S, hg, hgK, hgV, hH, hS, hSV, hgid, hgS⟩ :=
    exists_proper_compact_collapse (range i) hi.isOpen_range
      (hK.image i.continuous) (image_subset_range i K)
  refine ⟨e.symm b, g, S, hg, ?_, hgV, hH, hS, hSV, hgid, hgS⟩
  intro u hu
  have hb : i (e.symm b) = b.val := congrArg Subtype.val (e.apply_symm_apply b)
  rw [hb]
  exact hgK (mem_image_of_mem i hu)

/-- A fixed neighborhood with no extra inverse images gives a literal cartesian square. -/
theorem fixed_neighborhood_isPullback {X : TopCat.{0}} (g : C(X, X))
    (N : Set X) (hg : EqOn g id N) (hN : g ⁻¹' N = N) :
    IsPullback (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(N, X)))
      (𝟙 (TopCat.of N)) (TopCat.ofHom g)
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(N, X))) := by
  let k : TopCat.of N ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have w : k ≫ TopCat.ofHom g = 𝟙 (TopCat.of N) ≫ k := by
    ext x
    exact hg x.property
  let c : PullbackCone (TopCat.ofHom g) k := PullbackCone.mk k (𝟙 _) w
  have hmem (s : PullbackCone (TopCat.ofHom g) k) (x : s.pt) : s.fst x ∈ N := by
    apply (Set.ext_iff.mp hN (s.fst x)).mp
    have hs : g (s.fst x) = (s.snd x).val := CategoryTheory.congr_fun s.condition x
    change g (s.fst x) ∈ N
    rw [hs]
    exact (s.snd x).property
  apply IsPullback.of_isLimit (c := c)
  refine PullbackCone.IsLimit.mk _
    (fun s => TopCat.ofHom
      ⟨fun x => ⟨s.fst x, hmem s x⟩, s.fst.hom.continuous.subtype_mk _⟩) ?_ ?_ ?_
  · intro s
    rfl
  · intro s
    ext x
    exact (hg (hmem s x)).symm.trans (CategoryTheory.congr_fun s.condition x)
  · intro s m hm₁ hm₂
    ext x
    exact CategoryTheory.congr_fun hm₁ x

/-- The collapse has an actual test-space neighborhood on which proper/open base
change compares it with the identity. -/
theorem exists_test_collapse_neighborhood (X U : TestSpace) (i : C(U.top, X.top))
    (hi : IsOpenEmbedding i) [ContractibleSpace U.top]
    {K : Set U.top} (hK : IsCompact K) :
    ∃ (b : U.top) (g : C(X.top, X.top)) (N : TestSpace) (k : C(N.top, X.top))
      (_hk : IsOpenEmbedding k),
      IsProperMap g ∧ (∀ u ∈ K, g (i u) = i b) ∧
      MapsTo g (range i) (range i) ∧ (ContinuousMap.id X.top).Homotopic g ∧
      (range i)ᶜ ⊆ range k ∧ g.comp k = k ∧
      IsPullback (TopCat.ofHom k) (𝟙 N.top) (TopCat.ofHom g) (TopCat.ofHom k) := by
  let : T2Space X.top := testSpace_t2 X
  obtain ⟨b, g, S, hg, hgK, hgV, hH, hS, hSV, hgid, hgS⟩ :=
    exists_test_open_collapse X U i hi hK
  obtain ⟨hN, hNV, hNg, hpre⟩ := compact_collapse_neighborhood (range i) g hS hSV hgid hgS
  let N : TestSpace := subspaceTest X Sᶜ hN.isLocallyClosed
  let k : C(N.top, X.top) := ⟨Subtype.val, continuous_subtype_val⟩
  have hk : IsOpenEmbedding k := hN.isOpenEmbedding_subtypeVal
  refine ⟨b, g, N, k, hk, hg, hgK, hgV, hH, ?_, ?_, ?_⟩
  · change (range i)ᶜ ⊆ range (Subtype.val : ↥(Sᶜ) → X.top)
    rw [Subtype.range_val]
    exact hNV
  · ext x
    exact hNg x.property
  · exact fixed_neighborhood_isPullback g Sᶜ hNg hpre

end

end Submission.Obl.hs304_test_witt_localization.Surjectivity
