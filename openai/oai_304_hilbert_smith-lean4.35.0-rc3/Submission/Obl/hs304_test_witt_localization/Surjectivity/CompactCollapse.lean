-- Adapted from LOT tree oai_304_hilbert_smith, obligation o186, session x0833,
-- commit 2472c500ea975cb0266bc9337ad6bba51ccd2b4d, file Submission/Obl/hs304_contractible_open_witt_surjectivity/CompactCollapse.lean.
-- Original same-tree source credits below are retained unchanged.
import Mathlib
import Submission.Lib.HS304CompactSourceFunctors.TestTopology

set_option autoImplicit false

namespace Submission.Obl.hs304_test_witt_localization.Surjectivity

open Set Filter
open scoped unitInterval Topology

noncomputable section

variable {X : Type*} [TopologicalSpace X]

/-- A compact modification of the identity is proper. -/
theorem proper_of_eq_id_off_compact [T2Space X] [LocallyCompactSpace X]
    (g : C(X, X)) {S : Set X} (hS : IsCompact S)
    (hg : ∀ x, x ∉ S → g x = x) : IsProperMap g := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨g.continuous, ?_⟩
  intro K hK
  refine (hS.union hK).of_isClosed_subset (hK.isClosed.preimage g.continuous) ?_
  intro x hx
  by_cases h : x ∈ S
  · exact Or.inl h
  · exact Or.inr (by simpa only [mem_preimage, hg x h] using hx)

/-- Run a contraction only for the time selected by a cutoff. -/
def cutoffDeformation (V : Set X) (b : V)
    (H : (ContinuousMap.id V).Homotopy (ContinuousMap.const V b))
    (φ : C(X, I)) (tx : I × X) : X := by
  classical
  exact if hx : tx.2 ∈ V then (H (tx.1 * φ tx.2, ⟨tx.2, hx⟩)).val else tx.2

theorem cutoffDeformation_of_zero (V : Set X) (b : V)
    (H : (ContinuousMap.id V).Homotopy (ContinuousMap.const V b))
    (φ : C(X, I)) (t : I) (x : X) (hx : φ x = 0) :
    cutoffDeformation V b H φ (t, x) = x := by
  classical
  by_cases h : x ∈ V
  · simp [cutoffDeformation, h, hx]
  · simp [cutoffDeformation, h]

/-- The cutoff's closed support stays inside the open where the contraction is defined. -/
theorem continuous_cutoffDeformation (V : Set X) (hV : IsOpen V) (b : V)
    (H : (ContinuousMap.id V).Homotopy (ContinuousMap.const V b))
    (φ : C(X, I)) {S : Set X} (hS : IsClosed S) (hSV : S ⊆ V)
    (hφ : ∀ x, x ∉ S → φ x = 0) :
    Continuous (cutoffDeformation V b H φ) := by
  classical
  have hOn : ContinuousOn (cutoffDeformation V b H φ) (Prod.snd ⁻¹' V) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun tx : {tx : I × X // tx.2 ∈ V} =>
      cutoffDeformation V b H φ tx.val)
    let a : {tx : I × X // tx.2 ∈ V} → I × V :=
      fun tx => (tx.val.1 * φ tx.val.2, ⟨tx.val.2, tx.property⟩)
    have ha : Continuous a := by
      exact (continuous_fst.comp continuous_subtype_val |>.mul
        (φ.continuous.comp (continuous_snd.comp continuous_subtype_val))).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    apply (continuous_subtype_val.comp (H.continuous.comp ha)).congr
    intro tx
    simp [a, cutoffDeformation, tx.property]
  rw [continuous_iff_continuousAt]
  intro tx
  by_cases hx : tx.2 ∈ V
  · exact hOn.continuousAt ((hV.preimage continuous_snd).mem_nhds hx)
  · have hxs : tx.2 ∉ S := fun hs => hx (hSV hs)
    have heq : cutoffDeformation V b H φ =ᶠ[𝓝 tx] Prod.snd := by
      filter_upwards [(hS.isOpen_compl.preimage continuous_snd).mem_nhds hxs] with ty hty
      exact cutoffDeformation_of_zero V b H φ ty.1 ty.2 (hφ ty.2 hty)
    exact continuousAt_snd.congr_of_eventuallyEq heq

/-- Collapse a compact subset of a contractible open using a compactly supported
proper self-map. The larger compact set also contains all the tracks, so the map
has no additional inverse images of its complementary neighborhood. -/
theorem exists_proper_compact_collapse [T2Space X] [LocallyCompactSpace X]
    (V : Set X) (hV : IsOpen V) [ContractibleSpace V]
    {K : Set X} (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ (b : V) (g : C(X, X)) (S : Set X),
      IsProperMap g ∧ EqOn g (fun _ => b.val) K ∧
      MapsTo g V V ∧ (ContinuousMap.id X).Homotopic g ∧
      IsCompact S ∧ S ⊆ V ∧ EqOn g id Sᶜ ∧ MapsTo g S S := by
  classical
  obtain ⟨b, ⟨H⟩⟩ := id_nullhomotopic V
  obtain ⟨f, hfK, hfS, hfV, hfI⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK hV hKV
  let φ : C(X, I) := ⟨fun x => ⟨f x, hfI x⟩, f.continuous.subtype_mk _⟩
  have hφ : ∀ x, x ∉ tsupport f → φ x = 0 := by
    intro x hx
    apply Subtype.ext
    change f x = 0
    exact image_eq_zero_of_notMem_tsupport hx
  let D : C(I × X, X) :=
    ⟨cutoffDeformation V b H φ,
      continuous_cutoffDeformation V hV b H φ (isClosed_tsupport f) hfV hφ⟩
  have hD0 : ∀ x, D (0, x) = x := by
    intro x
    by_cases hx : x ∈ V <;> simp [D, cutoffDeformation, hx]
  have hDid : ∀ t x, x ∉ tsupport f → D (t, x) = x := by
    intro t x hx
    exact cutoffDeformation_of_zero V b H φ t x (hφ x hx)
  have hDV : ∀ t x, x ∈ V → D (t, x) ∈ V := by
    intro t x hx
    change cutoffDeformation V b H φ (t, x) ∈ V
    rw [cutoffDeformation, dite_eq_left hx]
    exact (H _).property
  let g : C(X, X) := ⟨fun x => D (1, x), D.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let S : Set X := D '' ((univ : Set I) ×ˢ tsupport f)
  have hS : IsCompact S := (isCompact_univ.prod hfS).image D.continuous
  have hSS : tsupport f ⊆ S := by
    intro x hx
    exact ⟨(0, x), ⟨mem_univ _, hx⟩, hD0 x⟩
  have hSV : S ⊆ V := by
    rintro _ ⟨⟨t, x⟩, hx, rfl⟩
    exact hDV t x (hfV hx.2)
  refine ⟨b, g, S, proper_of_eq_id_off_compact g hfS (hDid 1), ?_,
    hDV 1, ?_, hS, hSV, ?_, ?_⟩
  · intro x hx
    have hxV := hKV hx
    have hxφ : φ x = 1 := Subtype.ext (hfK hx)
    change cutoffDeformation V b H φ (1, x) = b.val
    simp [cutoffDeformation, hxV, hxφ]
  · exact ⟨{
      toContinuousMap := D
      map_zero_left := hD0
      map_one_left := fun _ => rfl }⟩
  · intro x hx
    exact hDid 1 x (fun hx' => hx (hSS hx'))
  · intro x hx
    by_cases hx' : x ∈ tsupport f
    · exact ⟨(1, x), ⟨mem_univ _, hx'⟩, rfl⟩
    · simpa only [g, ContinuousMap.coe_mk, hDid 1 x hx'] using hx

/-- The compact perturbation fixes an open neighborhood of the closed complement,
and that neighborhood is its own inverse image. -/
theorem compact_collapse_neighborhood [T2Space X]
    (V : Set X) (g : C(X, X)) {S : Set X} (hS : IsCompact S)
    (hSV : S ⊆ V) (hg : EqOn g id Sᶜ) (hgS : MapsTo g S S) :
    IsOpen Sᶜ ∧ Vᶜ ⊆ Sᶜ ∧ EqOn g id Sᶜ ∧ g ⁻¹' Sᶜ = Sᶜ := by
  refine ⟨hS.isClosed.isOpen_compl, compl_subset_compl.mpr hSV, hg, ?_⟩
  ext x
  constructor
  · intro hx hxS
    exact hx (hgS hxS)
  · intro hx
    simpa only [mem_preimage, hg hx, id_eq] using hx

end

end Submission.Obl.hs304_test_witt_localization.Surjectivity
