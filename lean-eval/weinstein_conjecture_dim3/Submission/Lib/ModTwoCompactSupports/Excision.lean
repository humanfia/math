import Submission.Lib.ModTwoCompactSupports.Gluing

-- Adapted from: here:o035

/-! # Excision along an open embedding, with explicit chains -/

namespace Submission.Lib.ModTwoCompactSupports

open Set Filter Topology Function
open Submission.Lib.ModTwoSingularChains Submission.Lib.RelativeModTwoChains

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem map_carried (f : C(X,Y)) {U : Set X} {V : Set Y} (hf : MapsTo f U V)
    {n : ℕ} {c : Chains X n} (hc : c ∈ carried U n) : inducedChain f n c ∈ carried V n := by
  classical
  intro σ hσ
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hσ)
  exact fun t => hf (hc hτ t)

theorem induced_carried_iff (f : C(X,Y)) (hf : Injective f) (U : Set Y) {n : ℕ} (c : Chains X n) :
    inducedChain f n c ∈ carried U n ↔ c ∈ carried (f ⁻¹' U) n := by
  classical
  refine ⟨?_, map_carried f (fun _ h => h)⟩
  intro h σ hσ
  apply h (a := f.comp σ)
  change f.comp σ ∈ (c.mapDomain (fun s => f.comp s)).support
  rw [Finsupp.mapDomain_support_of_injective]
  · exact Finset.mem_image_of_mem _ hσ
  · exact fun s t h => ContinuousMap.ext (fun u => hf (DFunLike.congr_fun h u))

private theorem carried_induced (f : C(X,Y)) {n : ℕ} (c : Chains X n) :
    inducedChain f n c ∈ carried (range f) n := by
  exact map_carried f (U := univ) (fun x _ => mem_range_self x) (fun _ _ _ => trivial)

/-- Every chain carried by an embedded copy of a space lifts to a chain in that space. -/
theorem exists_induced_of_carried (f : C(X,Y)) (hf : IsEmbedding f) {n : ℕ} {c : Chains Y n}
    (hc : c ∈ carried (range f) n) : ∃ b, inducedChain f n b = c := by
  rw [← range_induced_subtype] at hc
  obtain ⟨b, rfl⟩ := hc
  let g : C(range f, X) := ⟨hf.toHomeomorph.symm, hf.toHomeomorph.symm.continuous⟩
  have hfg : f.comp g = subtypeMap (range f) := by
    ext p
    exact congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply p)
  refine ⟨inducedChain g n b, ?_⟩
  change ((inducedChain f n).comp (inducedChain g n)) b = _
  rw [← inducedChain_comp, hfg]

private theorem excise_at_openEmbedding (f : C(X,Y)) (hf : IsOpenEmbedding f) {K : Set X}
    (hK : IsClosed (f '' K)) {n : ℕ} (c : Chains Y (n+1))
    (hc : bd Y n c ∈ carried (range f) n ⊔ carried (f '' K)ᶜ n) :
    ∃ (u : Chains X (n+1)) (v : Chains Y (n+1)) (b : Chains Y (n+2)),
      v ∈ carried (f '' K)ᶜ (n+1) ∧ c - bd Y (n+1) b = inducedChain f (n+1) u + v := by
  have hcov : range f ∪ (f '' K)ᶜ = univ := by
    apply eq_univ_of_forall
    intro y
    by_cases h : y ∈ f '' K
    · exact Or.inl (image_subset_range _ _ h)
    · exact Or.inr h
  have hcar : c ∈ carried (range f ∪ (f '' K)ᶜ) (n+1) := by
    rw [hcov]; exact fun _ _ _ => trivial
  obtain ⟨b, _, hb⟩ := excise_chain hf.isOpen_range hK.isOpen_compl c hcar hc
  obtain ⟨p, hp, v, hv, he⟩ := Submodule.mem_sup.mp hb
  obtain ⟨u, rfl⟩ := exists_induced_of_carried f hf.isEmbedding hp
  exact ⟨u, v, b, hv, he.symm⟩

theorem map_relBoundary (f : C(X,Y)) (hf : Injective f) {K : Set X} {n : ℕ} {c : Chains X n}
    (hc : c ∈ relBoundaries K n) : inducedChain f n c ∈ relBoundaries (f '' K) n := by
  obtain ⟨b, hb⟩ := mem_relBoundaries.mp hc
  refine mem_relBoundaries.mpr ⟨inducedChain f _ b, ?_⟩
  rw [← inducedChain_boundary, ← map_sub, induced_carried_iff f hf, preimage_compl, hf.preimage_image]
  exact hb

/-- Every positive-degree relative cycle over a closed set inside an open embedding is
relatively homologous to the image of a relative cycle in the smaller space. -/
theorem openEmbedding_excision_surj (f : C(X,Y)) (hf : IsOpenEmbedding f) {K : Set X}
    (hK : IsClosed (f '' K)) {n : ℕ} (c : Chains Y (n+1))
    (hc : bd Y n c ∈ carried (f '' K)ᶜ n) :
    ∃ u : Chains X (n+1), bd X n u ∈ carried Kᶜ n ∧
      c - inducedChain f (n+1) u ∈ relBoundaries (f '' K) (n+1) := by
  obtain ⟨u, v, b, hv, he⟩ := excise_at_openEmbedding f hf hK c ((le_sup_right : carried (f '' K)ᶜ n ≤ _) hc)
  have heq : c - inducedChain f (n+1) u - bd Y (n+1) b = v := by linear_combination (norm := abel) he
  have hb := mem_relBoundaries.mpr (show ∃ d, c - inducedChain f (n+1) u - bd Y (n+1) d
    ∈ carried (f '' K)ᶜ (n+1) from ⟨b, heq ▸ hv⟩)
  refine ⟨u, ?_, hb⟩
  have h := (carried (f '' K)ᶜ n).sub_mem hc (bd_of_relBoundary hb)
  rwa [map_sub, sub_sub_cancel, ← inducedChain_boundary, induced_carried_iff f hf.injective,
    preimage_compl, hf.injective.preimage_image] at h

/-- An open embedding reflects relative boundaries when its image contains the closed support. -/
theorem openEmbedding_excision_inj (f : C(X,Y)) (hf : IsOpenEmbedding f) {K : Set X}
    (hK : IsClosed (f '' K)) {n : ℕ} (c : Chains X n) :
    inducedChain f n c ∈ relBoundaries (f '' K) n ↔ c ∈ relBoundaries K n := by
  refine ⟨?_, map_relBoundary f hf.injective⟩
  intro h
  obtain ⟨p, hp⟩ := mem_relBoundaries.mp h
  have hsmall : bd Y n p ∈ carried (range f) n ⊔ carried (f '' K)ᶜ n := by
    have he := Submodule.add_mem_sup (carried_induced f c) ((carried _ _).neg_mem hp)
    rwa [← sub_eq_add_neg, sub_sub_cancel] at he
  obtain ⟨u, v, b, hv, he⟩ := excise_at_openEmbedding f hf hK p hsmall
  have hd := congrArg (bd Y n) he
  rw [map_sub, bd_bd, sub_zero, map_add, ← inducedChain_boundary] at hd
  rw [hd] at hp
  have h' := (carried (f '' K)ᶜ n).add_mem hp (bd_carried hv)
  rw [sub_add_eq_sub_sub, sub_add_cancel, ← map_sub, induced_carried_iff f hf.injective,
    preimage_compl, hf.injective.preimage_image] at h'
  exact mem_relBoundaries.mpr ⟨u, h'⟩

theorem relativeVanishes_openEmbedding_iff (f : C(X,Y)) (hf : IsOpenEmbedding f) {K : Set X}
    (hK : IsClosed (f '' K)) (n : ℕ) :
    RelativeVanishes (f '' K) n ↔ RelativeVanishes K n := by
  constructor
  · intro h c hc
    apply (openEmbedding_excision_inj f hf hK c).mp
    apply h
    rwa [← inducedChain_boundary, induced_carried_iff f hf.injective, preimage_compl, hf.injective.preimage_image]
  · intro h c hc
    obtain ⟨u, hu, hd⟩ := openEmbedding_excision_surj f hf hK c hc
    have h' := (relBoundaries (f '' K) _).add_mem hd (map_relBoundary f hf.injective (h u hu))
    rwa [sub_add_cancel] at h'

/-- The inverse chart, viewed as an open embedding of the entire chart target into X. -/
def inverseChartMap (e : OpenPartialHomeomorph X Y) : C(e.target, X) :=
  ⟨fun y => e.symm y, continuousOn_iff_continuous_domRestrict.mp e.symm.continuousOn⟩

theorem inverseChartMap_openEmbedding (e : OpenPartialHomeomorph X Y) :
    IsOpenEmbedding (inverseChartMap e) :=
  e.open_source.isOpenEmbedding_subtypeVal.comp e.toHomeomorphSourceTarget.symm.isOpenEmbedding

theorem inverseChartMap_image (e : OpenPartialHomeomorph X Y) {C : Set Y} (hC : C ⊆ e.target) :
    inverseChartMap e '' ((↑) ⁻¹' C : Set e.target) = e.symm '' C := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y,hC hy⟩, hy, rfl⟩

/-- Computing the relative homology with support in a chart is equivalent to computing
it in the model space, in arbitrary positive degrees. -/
theorem relativeVanishes_in_chart_iff [T2Space X] [T2Space Y] (e : OpenPartialHomeomorph X Y)
    {C : Set Y} (hC : IsCompact C) (hCt : C ⊆ e.target) (n : ℕ) :
    RelativeVanishes (e.symm '' C) n ↔ RelativeVanishes C n := by
  let K : Set e.target := (↑) ⁻¹' C
  have hi : subtypeMap e.target '' K = C := Subtype.image_preimage_val e.target C ▸ inter_eq_right.mpr hCt
  have hj := inverseChartMap_image e hCt
  have h₁ : IsClosed (inverseChartMap e '' K) := by
    rw [hj]
    exact (hC.image_of_continuousOn (e.symm.continuousOn.mono hCt)).isClosed
  have h₂ : IsClosed (subtypeMap e.target '' K) := hi ▸ hC.isClosed
  rw [← hj, relativeVanishes_openEmbedding_iff _ (inverseChartMap_openEmbedding e) h₁,
    ← relativeVanishes_openEmbedding_iff (subtypeMap e.target) e.open_target.isOpenEmbedding_subtypeVal h₂ n, hi]

end

end Submission.Lib.ModTwoCompactSupports
