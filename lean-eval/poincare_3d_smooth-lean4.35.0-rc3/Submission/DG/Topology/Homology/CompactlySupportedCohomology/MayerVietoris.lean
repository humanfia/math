-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/RelativeSupport.lean, DifferentialGeometry/Topology/Homology/RelativeCochainMayerVietoris.lean, DifferentialGeometry/Topology/Homology/CohomologyWithSupportMayerVietoris.lean, DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/MayerVietoris.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.External.CanonicalTopology.Topology.Homology.CompactlySupportedCohomology.OpenEmbedding
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Submission.DG.External.CanonicalTopology.Topology.Homology.CochainExcision

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/RelativeSupport.lean ======
section


noncomputable section

open Set TopologicalSpace

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

private def compactSupportIn (U : Set X) (K : Compacts X) (hKU : (K : Set X) ⊆ U) : Compacts U :=
  ⟨Subtype.val ⁻¹' (K : Set X),
    _root_.Topology.IsInducing.subtypeVal.isCompact_preimage' K.isCompact
      (by simpa only [Subtype.range_coe] using hKU)⟩

def integralRelativeToCompactlySupportedCohomologyOn (n : ℕ) (U : Set X)
    (K : Compacts X) (hKU : (K : Set X) ⊆ U) :
    integralRelativeCohomology n (K : Set X)ᶜ →ₗ[ℤ]
      integralCompactlySupportedCohomology n U :=
  (integralRelativeToCompactlySupportedCohomology n (compactSupportIn U K hKU)).comp
    (integralRelativeCohomologyMap n (singularSubspaceInclusion U)
      (show MapsTo (singularSubspaceInclusion U) (compactSupportIn U K hKU : Set U)ᶜ
        (K : Set X)ᶜ from fun _ hx => hx))

theorem integralRelativeToCompactlySupportedCohomologyOn_mono (n : ℕ) (U : Set X)
    (K L : Compacts X) (hKL : K ≤ L) (hKU : (K : Set X) ⊆ U) (hLU : (L : Set X) ⊆ U)
    (α : integralRelativeCohomology n (K : Set X)ᶜ) :
    integralRelativeToCompactlySupportedCohomologyOn n U L hLU
        (integralRelativeCohomologyMap n (ContinuousMap.id X)
          (show MapsTo (ContinuousMap.id X) (L : Set X)ᶜ (K : Set X)ᶜ from
            compl_subset_compl.mpr hKL) α) =
      integralRelativeToCompactlySupportedCohomologyOn n U K hKU α := by
  let hK : MapsTo (singularSubspaceInclusion U) (compactSupportIn U K hKU : Set U)ᶜ
      (K : Set X)ᶜ := fun _ hx => hx
  let hL : MapsTo (singularSubspaceInclusion U) (compactSupportIn U L hLU : Set U)ᶜ
      (L : Set X)ᶜ := fun _ hx => hx
  have hKL' : compactSupportIn U K hKU ≤ compactSupportIn U L hLU := fun _ hx => hKL hx
  let hLX : MapsTo (ContinuousMap.id X) (L : Set X)ᶜ (K : Set X)ᶜ := compl_subset_compl.mpr hKL
  let hLU' : MapsTo (ContinuousMap.id U) (compactSupportIn U L hLU : Set U)ᶜ
      (compactSupportIn U K hKU : Set U)ᶜ := compl_subset_compl.mpr hKL'
  have h₁ := integralRelativeCohomologyMap_comp n (singularSubspaceInclusion U) (ContinuousMap.id X)
    hL hLX
  have h₂ := integralRelativeCohomologyMap_comp n (ContinuousMap.id U) (singularSubspaceInclusion U)
    hLU' hK
  have h := LinearMap.congr_fun (h₁.symm.trans h₂) α
  change integralRelativeToCompactlySupportedCohomology n (compactSupportIn U L hLU)
    ((integralRelativeCohomologyMap n (singularSubspaceInclusion U) hL)
      (integralRelativeCohomologyMap n (ContinuousMap.id X) hLX α)) = _
  simp only [LinearMap.comp_apply] at h
  rw [h]
  exact integralRelativeToCompactlySupportedCohomology_map n
    (compactSupportIn U K hKU) (compactSupportIn U L hLU) hKL' _

theorem integralRelativeToCompactlySupportedCohomologyOn_pushforward
    [T2Space X] (n : ℕ) (U : Set X) (hU : IsOpen U)
    (K : Compacts X) (hKU : (K : Set X) ⊆ U)
    (α : integralRelativeCohomology n (K : Set X)ᶜ) :
    integralCompactlySupportedCohomologyPushforward n (singularSubspaceInclusion U)
        hU.isOpenEmbedding_subtypeVal (integralRelativeToCompactlySupportedCohomologyOn n U K hKU α) =
      integralRelativeToCompactlySupportedCohomology n K α := by
  have hmap : (compactSupportIn U K hKU).map (singularSubspaceInclusion U)
      (singularSubspaceInclusion U).continuous = K := by
    apply SetLike.coe_injective
    change Subtype.val '' (Subtype.val ⁻¹' (K : Set X)) = K
    rw [image_preimage_eq_of_subset]
    simpa only [Subtype.range_coe] using hKU
  have aux (L : Compacts X) (hL : (compactSupportIn U K hKU).map (singularSubspaceInclusion U)
      (singularSubspaceInclusion U).continuous = L)
      (hf : MapsTo (singularSubspaceInclusion U) (compactSupportIn U K hKU : Set U)ᶜ (L : Set X)ᶜ)
      (β : integralRelativeCohomology n (L : Set X)ᶜ) :
      integralCompactlySupportedCohomologyPushforward n (singularSubspaceInclusion U)
          hU.isOpenEmbedding_subtypeVal
          (integralRelativeToCompactlySupportedCohomology n (compactSupportIn U K hKU)
            (integralRelativeCohomologyMap n (singularSubspaceInclusion U) hf β)) =
        integralRelativeToCompactlySupportedCohomology n L β := by
    subst L
    exact integralCompactlySupportedCohomologyPushforward_relative n (singularSubspaceInclusion U)
      hU.isOpenEmbedding_subtypeVal (compactSupportIn U K hKU) β
  exact aux K hmap (fun _ hx => hx) α

end DifferentialGeometry.Topology

end

noncomputable section

open Set TopologicalSpace

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] [T2Space X]

theorem integralCompactlySupportedCohomologyOn_exists_representative
    (n : ℕ) (U : Set X) (hU : IsOpen U) (α : integralCompactlySupportedCohomology n U) :
    ∃ (K : Compacts X) (hKU : (K : Set X) ⊆ U)
      (β : integralRelativeCohomology n (K : Set X)ᶜ),
      integralRelativeToCompactlySupportedCohomologyOn n U K hKU β = α := by
  obtain ⟨L, γ, rfl⟩ := integralCompactlySupportedCohomology_exists_representative n α
  let f := singularSubspaceInclusion U
  let K := L.map f f.continuous
  have hKU : (K : Set X) ⊆ U := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hL : compactSupportIn U K hKU = L := by
    apply SetLike.coe_injective
    change Subtype.val ⁻¹' (Subtype.val '' (L : Set U)) = (L : Set U)
    exact preimage_image_eq _ Subtype.val_injective
  have hb := integralRelativeCohomologyMap_bijective_of_isOpenEmbedding n f hU.isOpenEmbedding_subtypeVal L
  obtain ⟨β, hβ⟩ := hb.surjective γ
  refine ⟨K, hKU, β, ?_⟩
  have aux (N : Compacts U) (hN : N = L)
      (hf : MapsTo f (N : Set U)ᶜ (K : Set X)ᶜ) :
      integralRelativeToCompactlySupportedCohomology n N (integralRelativeCohomologyMap n f hf β) =
        integralRelativeToCompactlySupportedCohomology n L γ := by
    subst N
    exact congrArg (integralRelativeToCompactlySupportedCohomology n L) hβ
  exact aux (compactSupportIn U K hKU) hL (fun _ hx => hx)

theorem integralRelativeToCompactlySupportedCohomologyOn_eq_zero_iff
    (n : ℕ) (U : Set X) (hU : IsOpen U) (K : Compacts X) (hKU : (K : Set X) ⊆ U)
    (α : integralRelativeCohomology n (K : Set X)ᶜ) :
    integralRelativeToCompactlySupportedCohomologyOn n U K hKU α = 0 ↔
      ∃ (L : Compacts X) (_ : (L : Set X) ⊆ U) (hKL : K ≤ L),
        integralRelativeCohomologyMap n (ContinuousMap.id X)
          (show MapsTo (ContinuousMap.id X) (L : Set X)ᶜ (K : Set X)ᶜ from
            compl_subset_compl.mpr hKL) α = 0 := by
  constructor
  · intro hα
    change integralRelativeToCompactlySupportedCohomology n (compactSupportIn U K hKU) _ = 0 at hα
    obtain ⟨N, hKN, hzero⟩ := (integralRelativeToCompactlySupportedCohomology_eq_zero_iff n
      (compactSupportIn U K hKU) _).1 hα
    let f := singularSubspaceInclusion U
    let L := N.map f f.continuous
    have hLU : (L : Set X) ⊆ U := by rintro _ ⟨x, _, rfl⟩; exact x.property
    have hKL : K ≤ L := by
      intro x hx
      exact ⟨⟨x, hKU hx⟩, hKN hx, rfl⟩
    refine ⟨L, hLU, hKL, ?_⟩
    let hf : MapsTo f (N : Set U)ᶜ (L : Set X)ᶜ :=
      mapsTo_iff_image_subset.mpr (image_compl_subset Subtype.val_injective)
    have hinj := (integralRelativeCohomologyMap_bijective_of_isOpenEmbedding n f
      hU.isOpenEmbedding_subtypeVal N).injective
    apply hinj
    erw [map_zero]
    have h₁ := integralRelativeCohomologyMap_comp n f (ContinuousMap.id X) hf
      (show MapsTo (ContinuousMap.id X) (L : Set X)ᶜ (K : Set X)ᶜ from compl_subset_compl.mpr hKL)
    have h₂ := integralRelativeCohomologyMap_comp n (ContinuousMap.id U) f
      (show MapsTo (ContinuousMap.id U) (N : Set U)ᶜ (compactSupportIn U K hKU : Set U)ᶜ from
        compl_subset_compl.mpr hKN)
      (show MapsTo f (compactSupportIn U K hKU : Set U)ᶜ (K : Set X)ᶜ from fun _ hx => hx)
    exact (LinearMap.congr_fun (h₁.symm.trans h₂) α).trans hzero
  · rintro ⟨L, hLU, hKL, hα⟩
    rw [← integralRelativeToCompactlySupportedCohomologyOn_mono n U K L hKL hKU hLU α,
      hα, map_zero]

end DifferentialGeometry.Topology

end

noncomputable section

open Set TopologicalSpace

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

theorem integralRelativeToCompactlySupportedCohomologyOn_inclusion
    (n : ℕ) (U V : Set X) [T2Space V] (hUV : U ⊆ V) (hU : IsOpen ((Subtype.val : V → X) ⁻¹' U))
    (K : Compacts X) (hKU : (K : Set X) ⊆ U)
    (α : integralRelativeCohomology n (K : Set X)ᶜ) :
    integralCompactlySupportedCohomologyPushforward n (ContinuousMap.inclusion hUV)
        (_root_.Topology.IsOpenEmbedding.inclusion hUV hU)
        (integralRelativeToCompactlySupportedCohomologyOn n U K hKU α) =
      integralRelativeToCompactlySupportedCohomologyOn n V K (hKU.trans hUV) α := by
  let f := ContinuousMap.inclusion hUV
  let hf := _root_.Topology.IsOpenEmbedding.inclusion hUV hU
  let KU := compactSupportIn U K hKU
  let KV := compactSupportIn V K (hKU.trans hUV)
  have hmap : KU.map f f.continuous = KV := by
    apply SetLike.coe_injective
    change Set.inclusion hUV '' (Subtype.val ⁻¹' (K : Set X)) = Subtype.val ⁻¹' (K : Set X)
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x.val, hKU hx⟩, hx, rfl⟩
  let hρU : MapsTo (singularSubspaceInclusion U) (KU : Set U)ᶜ (K : Set X)ᶜ :=
    fun _ hx => hx
  let hρf : MapsTo f (KU : Set U)ᶜ (KV : Set V)ᶜ := fun _ hx => hx
  let hρV : MapsTo (singularSubspaceInclusion V) (KV : Set V)ᶜ (K : Set X)ᶜ :=
    fun _ hx => hx
  let βU := integralRelativeCohomologyMap n (singularSubspaceInclusion U) hρU α
  let βV := integralRelativeCohomologyMap n (singularSubspaceInclusion V) hρV α
  have hcomp := integralRelativeCohomologyMap_comp n f (singularSubspaceInclusion V)
    hρf hρV
  have hmaprel : integralRelativeCohomologyMap n f hρf βV = βU := by
    exact (LinearMap.congr_fun hcomp α).symm
  change integralCompactlySupportedCohomologyPushforward n f hf
      (integralRelativeToCompactlySupportedCohomology n KU βU) =
    integralRelativeToCompactlySupportedCohomology n KV βV
  rw [← hmaprel]
  have aux (L : Compacts V) (hL : KU.map f f.continuous = L)
      (hρ : MapsTo f (KU : Set U)ᶜ (L : Set V)ᶜ)
      (β : integralRelativeCohomology n (L : Set V)ᶜ) :
      integralCompactlySupportedCohomologyPushforward n f hf
          (integralRelativeToCompactlySupportedCohomology n KU
            (integralRelativeCohomologyMap n f hρ β)) =
        integralRelativeToCompactlySupportedCohomology n L β := by
    subst L
    exact integralCompactlySupportedCohomologyPushforward_relative n f hf KU β
  exact aux KV hmap hρf βV

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/RelativeSupport.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/RelativeCochainMayerVietoris.lean ======
section



noncomputable section

open CategoryTheory CategoryTheory.Limits Set Module

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

private theorem cochain_pullback_eq_zero_iff (n : ℕ) (A : Set X)
    (φ : integralSingularCochain n X) :
    integralSingularCochainPullback n (singularSubspaceInclusion A) φ = 0 ↔
      ∀ σ : integralSingularSimplex n X,
        range (integralSingularSimplexEquiv n X σ) ⊆ A →
          φ (integralSimplexChain n σ) = 0 := by
  constructor
  · intro hφ σ hσ
    have h := LinearMap.congr_fun hφ
      (integralSimplexChain n (integralSingularSimplexRestriction n A σ hσ))
    change φ ((integralSingularChainMap (singularSubspaceInclusion A)).f n _) = 0 at h
    rwa [integralSimplexChain_map, integralSingularSimplexRestriction_inclusion] at h
  · intro hφ
    apply (integralSingularChainBasis n A).ext
    intro σ
    change φ ((integralSingularChainMap (singularSubspaceInclusion A)).f n
      (integralSingularChainBasis n A σ)) = 0
    rw [integralSingularChainBasis_apply, integralSimplexChain_map]
    apply hφ
    rintro _ ⟨t, rfl⟩
    rw [integralSingularSimplexMap_apply]
    exact (integralSingularSimplexEquiv n A σ t).property

private theorem exists_cochain_decomposition (n : ℕ) (A B : Set X)
    (φ : integralSingularCochain n X)
    (hφ : integralSingularCochainPullback n (singularSubspaceInclusion (A ∩ B)) φ = 0) :
    ∃ α β : integralSingularCochain n X,
      integralSingularCochainPullback n (singularSubspaceInclusion A) α = 0 ∧
      integralSingularCochainPullback n (singularSubspaceInclusion B) β = 0 ∧ α + β = φ := by
  classical
  let β : integralSingularCochain n X := (integralSingularChainBasis n X).constr ℕ
    (fun σ => if range (integralSingularSimplexEquiv n X σ) ⊆ A
      then φ (integralSimplexChain n σ) else 0)
  have hβ (σ : integralSingularSimplex n X) :
      β (integralSimplexChain n σ) =
        if range (integralSingularSimplexEquiv n X σ) ⊆ A
          then φ (integralSimplexChain n σ) else 0 := by
    change ((integralSingularChainBasis n X).constr ℕ _ : integralSingularCochain n X) _ = _
    rw [← integralSingularChainBasis_apply, Basis.constr_basis, integralSingularChainBasis_apply]
  refine ⟨φ - β, β, ?_, ?_, sub_add_cancel φ β⟩
  · apply (cochain_pullback_eq_zero_iff n A _).2
    intro σ hσ
    rw [LinearMap.sub_apply, hβ, ite_eq_left hσ, sub_self]
  · apply (cochain_pullback_eq_zero_iff n B _).2
    intro σ hσ
    rw [hβ]
    split_ifs with hA
    · exact (cochain_pullback_eq_zero_iff n (A ∩ B) φ).1 hφ σ
        (fun x hx => ⟨hA hx, hσ hx⟩)
    · rfl

private theorem relative_cochain_inclusion_injective (n : ℕ) (A : Set X) :
    Function.Injective ((integralRelativeCochainInclusion A).f n) := by
  have h := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1
    (integralRelativeCochainSequence_shortExact A) n
  exact (ModuleCat.mono_iff_injective _).1 h.mono_f

private theorem relative_cochain_inclusion_pullback (n : ℕ) (A : Set X)
    (φ : (integralRelativeCochains A).X n) :
    integralSingularCochainPullback n (singularSubspaceInclusion A)
      ((integralRelativeCochainInclusion A).f n φ) = 0 := by
  exact congrArg (fun f : integralRelativeCochains A ⟶ integralSingularCochains A => f.f n φ)
    (integralRelativeCochainInclusion_comp A)

theorem exists_relative_cochain_inter_decomposition (n : ℕ) (A B : Set X)
    (φ : (integralRelativeCochains (A ∩ B)).X n) :
    ∃ (α : (integralRelativeCochains A).X n) (β : (integralRelativeCochains B).X n),
      (integralRelativeCochainMap (ContinuousMap.id X)
        (show A ∩ B ⊆ A from inter_subset_left)).f n α +
      (integralRelativeCochainMap (ContinuousMap.id X)
        (show A ∩ B ⊆ B from inter_subset_right)).f n β = φ := by
  obtain ⟨α, β, hα, hβ, hφ⟩ := exists_cochain_decomposition n A B
    ((integralRelativeCochainInclusion (A ∩ B)).f n φ)
    (relative_cochain_inclusion_pullback n (A ∩ B) φ)
  have ha : α ∈ LinearMap.range ((integralRelativeCochainInclusion A).f n).hom := by
    rw [integralRelativeCochainInclusion_range]
    exact hα
  have hb : β ∈ LinearMap.range ((integralRelativeCochainInclusion B).f n).hom := by
    rw [integralRelativeCochainInclusion_range]
    exact hβ
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  refine ⟨a, b, relative_cochain_inclusion_injective n (A ∩ B) ?_⟩
  rw [map_add]
  have hA := integralRelativeCochainMap_inclusion (ContinuousMap.id X)
    (show A ∩ B ⊆ A from inter_subset_left)
  have hB := integralRelativeCochainMap_inclusion (ContinuousMap.id X)
    (show A ∩ B ⊆ B from inter_subset_right)
  rw [integralSingularCochainMap_id, Category.comp_id] at hA hB
  have ha := congrArg (fun f : integralRelativeCochains A ⟶ integralSingularCochains X => f.f n a) hA
  have hb := congrArg (fun f : integralRelativeCochains B ⟶ integralSingularCochains X => f.f n b) hB
  exact (congrArg₂ (· + ·) ha hb).trans hφ

def integralRelativeCochainInterSum (A B : Set X) :
    integralRelativeCochains A ⊞ integralRelativeCochains B ⟶
      integralRelativeCochains (A ∩ B) :=
  biprod.desc
    (integralRelativeCochainMap (ContinuousMap.id X)
      (show A ∩ B ⊆ A from inter_subset_left))
    (integralRelativeCochainMap (ContinuousMap.id X)
      (show A ∩ B ⊆ B from inter_subset_right))

theorem integralRelativeCochainInterSum_surjective (n : ℕ) (A B : Set X) :
    Function.Surjective ((integralRelativeCochainInterSum A B).f n) := by
  intro φ
  obtain ⟨α, β, h⟩ := exists_relative_cochain_inter_decomposition n A B φ
  let a : integralRelativeCochains A ⟶
      integralRelativeCochains A ⊞ integralRelativeCochains B := biprod.inl
  let b : integralRelativeCochains B ⟶
      integralRelativeCochains A ⊞ integralRelativeCochains B := biprod.inr
  refine ⟨a.f n α + b.f n β, ?_⟩
  rw [map_add]
  have hA : a ≫ integralRelativeCochainInterSum A B =
      integralRelativeCochainMap (ContinuousMap.id X)
        (show A ∩ B ⊆ A from inter_subset_left) := biprod.inl_desc _ _
  have hB : b ≫ integralRelativeCochainInterSum A B =
      integralRelativeCochainMap (ContinuousMap.id X)
        (show A ∩ B ⊆ B from inter_subset_right) := biprod.inr_desc _ _
  exact (congrArg₂ (· + ·)
    (congrArg (fun f : integralRelativeCochains A ⟶ integralRelativeCochains (A ∩ B) =>
      f.f n α) hA)
    (congrArg (fun f : integralRelativeCochains B ⟶ integralRelativeCochains (A ∩ B) =>
      f.f n β) hB)).trans h

theorem integralRelativeCochainInterSum_epi (A B : Set X) :
    Epi (integralRelativeCochainInterSum A B) := by
  have h (n : ℕ) : Epi ((integralRelativeCochainInterSum A B).f n) :=
    (ModuleCat.epi_iff_surjective _).2 (integralRelativeCochainInterSum_surjective n A B)
  exact HomologicalComplex.epi_of_epi_f (integralRelativeCochainInterSum A B) h

theorem integralRelativeCochainInterSum_natural
    {Y : Type u} [TopologicalSpace Y] (f : ContinuousMap X Y)
    {A B : Set X} {C D : Set Y} (hA : MapsTo f A C) (hB : MapsTo f B D) :
    biprod.map (integralRelativeCochainMap f hA) (integralRelativeCochainMap f hB) ≫
        integralRelativeCochainInterSum A B =
      integralRelativeCochainInterSum C D ≫
        integralRelativeCochainMap f
          (show MapsTo f (A ∩ B) (C ∩ D) from fun _ hx => ⟨hA hx.1, hB hx.2⟩) := by
  unfold integralRelativeCochainInterSum
  apply biprod.hom_ext'
  · simp only [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc]
    erw [← integralRelativeCochainMap_comp, ← integralRelativeCochainMap_comp]
    rfl
  · simp only [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc]
    erw [← integralRelativeCochainMap_comp, ← integralRelativeCochainMap_comp]
    rfl

theorem exists_relative_cochain_compl_union_decomposition (n : ℕ) (K L : Set X)
    (φ : (integralRelativeCochains (K ∪ L)ᶜ).X n) :
    ∃ (α : (integralRelativeCochains Kᶜ).X n) (β : (integralRelativeCochains Lᶜ).X n),
      (integralRelativeCochainMap (ContinuousMap.id X)
        (show (K ∪ L)ᶜ ⊆ Kᶜ from compl_subset_compl.mpr subset_union_left)).f n α +
      (integralRelativeCochainMap (ContinuousMap.id X)
        (show (K ∪ L)ᶜ ⊆ Lᶜ from compl_subset_compl.mpr subset_union_right)).f n β = φ := by
  have aux (C : Set X) (hC : C = Kᶜ ∩ Lᶜ)
      (hK : MapsTo (ContinuousMap.id X) C Kᶜ)
      (hL : MapsTo (ContinuousMap.id X) C Lᶜ)
      (ψ : (integralRelativeCochains C).X n) :
      ∃ (α : (integralRelativeCochains Kᶜ).X n) (β : (integralRelativeCochains Lᶜ).X n),
        (integralRelativeCochainMap (ContinuousMap.id X) hK).f n α +
        (integralRelativeCochainMap (ContinuousMap.id X) hL).f n β = ψ := by
    subst C
    exact exists_relative_cochain_inter_decomposition n Kᶜ Lᶜ ψ
  exact aux (K ∪ L)ᶜ (compl_union K L) _ _ φ

end DifferentialGeometry.Topology

end


noncomputable section

open CategoryTheory CategoryTheory.Limits Set Module

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

private theorem exists_cochain_relative_extension (n : ℕ) (A B : Set X)
    (φ : integralSingularCochain n B)
    (hφ : integralSingularCochainPullback n
      (singularSubspaceInclusion (subspaceIntersection A B)) φ = 0) :
    ∃ ψ : integralSingularCochain n X,
      integralSingularCochainPullback n (singularSubspaceInclusion A) ψ = 0 ∧
      integralSingularCochainPullback n (singularSubspaceInclusion B) ψ = φ := by
  classical
  let ψ : integralSingularCochain n X := (integralSingularChainBasis n X).constr ℕ
    (fun σ => if hσ : range (integralSingularSimplexEquiv n X σ) ⊆ B
      then φ (integralSimplexChain n (integralSingularSimplexRestriction n B σ hσ)) else 0)
  have hψ (σ : integralSingularSimplex n X) :
      ψ (integralSimplexChain n σ) =
        if hσ : range (integralSingularSimplexEquiv n X σ) ⊆ B
          then φ (integralSimplexChain n (integralSingularSimplexRestriction n B σ hσ)) else 0 := by
    change ((integralSingularChainBasis n X).constr ℕ _ : integralSingularCochain n X) _ = _
    rw [← integralSingularChainBasis_apply, Basis.constr_basis]
  refine ⟨ψ, ?_, ?_⟩
  · apply (cochain_pullback_eq_zero_iff n A ψ).2
    intro σ hA
    rw [hψ]
    split_ifs with hB
    · apply (cochain_pullback_eq_zero_iff n (subspaceIntersection A B) φ).1 hφ
      rintro _ ⟨t, rfl⟩
      change integralSingularSimplexEquiv n X σ t ∈ A
      exact hA ⟨t, rfl⟩
    · rfl
  · apply (integralSingularChainBasis n B).ext
    intro σ
    change ψ ((integralSingularChainMap (singularSubspaceInclusion B)).f n
      (integralSingularChainBasis n B σ)) = φ (integralSingularChainBasis n B σ)
    rw [integralSingularChainBasis_apply, integralSimplexChain_map, hψ]
    have hB : range (integralSingularSimplexEquiv n X
        (integralSingularSimplexMap n (singularSubspaceInclusion B) σ)) ⊆ B := by
      rintro _ ⟨t, rfl⟩
      rw [integralSingularSimplexMap_apply]
      exact (integralSingularSimplexEquiv n B σ t).property
    rw [dite_eq_left hB]
    congr 1

theorem integralRelativeCochainMap_subspace_surjective (n : ℕ) (A B : Set X) :
    Function.Surjective ((integralRelativeCochainMap (singularSubspaceInclusion B)
      (subspaceIntersection_mapsTo A B)).f n) := by
  intro φ
  have hφ : integralSingularCochainPullback n
      (singularSubspaceInclusion (subspaceIntersection A B))
      ((integralRelativeCochainInclusion (subspaceIntersection A B)).f n φ) = 0 := by
    exact congrArg (fun f : integralRelativeCochains (subspaceIntersection A B) ⟶
      integralSingularCochains (subspaceIntersection A B) => f.f n φ)
      (integralRelativeCochainInclusion_comp (subspaceIntersection A B))
  obtain ⟨ψ, hA, hB⟩ := exists_cochain_relative_extension n A B
    ((integralRelativeCochainInclusion (subspaceIntersection A B)).f n φ) hφ
  have hψ : ψ ∈ LinearMap.range ((integralRelativeCochainInclusion A).f n).hom := by
    rw [integralRelativeCochainInclusion_range]
    exact hA
  obtain ⟨α, rfl⟩ := hψ
  refine ⟨α, ?_⟩
  have hexact := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1
    (integralRelativeCochainSequence_shortExact (subspaceIntersection A B)) n
  apply (ModuleCat.mono_iff_injective _).1 hexact.mono_f
  have hmap := integralRelativeCochainMap_inclusion (singularSubspaceInclusion B)
    (subspaceIntersection_mapsTo A B)
  exact (congrArg (fun f : integralRelativeCochains A ⟶ integralSingularCochains B => f.f n α)
    hmap).trans hB

end DifferentialGeometry.Topology

end


noncomputable section

open CategoryTheory CategoryTheory.Limits Set

universe u

namespace DifferentialGeometry.Topology

theorem integralRelativeCochainMap_union_excision
    {X : Type u} [TopologicalSpace X] (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) :
    let i : C(B, ↥(A ∪ B)) :=
      ⟨fun x => ⟨x.val, Or.inr x.property⟩, continuous_subtype_val.subtype_mk _⟩
    let hf : MapsTo i (subspaceIntersection A B) (subspaceIntersection A (A ∪ B)) :=
      fun _ hx => hx
    QuasiIso (integralRelativeCochainMap i hf) := by
  intro i hf
  have hi : _root_.Topology.IsOpenEmbedding i :=
    .inclusion subset_union_right (hB.preimage continuous_subtype_val)
  have himage : i '' (subspaceIntersection A B)ᶜ =
      (subspaceIntersection A (A ∪ B))ᶜ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      have hxB : x.val ∈ B := x.property.resolve_left hx
      exact ⟨⟨x.val, hxB⟩, hx, Subtype.ext rfl⟩
  have hclosed : IsClosed (i '' (subspaceIntersection A B)ᶜ) := by
    rw [himage]
    exact (hA.preimage continuous_subtype_val).isClosed_compl
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have h := integralRelativeCohomologyMap_bijective_of_isOpenEmbedding_of_isClosed_image
    n i hi (subspaceIntersection A B)ᶜ hclosed
  have H : ∀ hf' : MapsTo i ((subspaceIntersection A B)ᶜ)ᶜ
      (i '' (subspaceIntersection A B)ᶜ)ᶜ,
      Function.Bijective (integralRelativeCohomologyMap n i hf') := fun _ => h
  rw [himage, compl_compl, compl_compl] at H
  exact H hf

end DifferentialGeometry.Topology

end


noncomputable section

open CategoryTheory CategoryTheory.Limits Set

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

def integralTwoSetRelativeCochains (A B : Set X) : CochainComplex (ModuleCat.{u} ℤ) ℕ :=
  pullback (integralRelativeCochainInclusion A) (integralRelativeCochainInclusion B)

def integralTwoSetRelativeCochainDifference (A B : Set X) :
    integralTwoSetRelativeCochains A B ⟶
      integralRelativeCochains A ⊞ integralRelativeCochains B :=
  biprod.lift (pullback.fst _ _) (-(pullback.snd _ _))

private theorem cochain_inter_map_inclusion_left (A B : Set X) :
    integralRelativeCochainMap (ContinuousMap.id X)
        (show A ∩ B ⊆ A from inter_subset_left) ≫ integralRelativeCochainInclusion (A ∩ B) =
      integralRelativeCochainInclusion A := by
  erw [integralRelativeCochainMap_inclusion, integralSingularCochainMap_id, Category.comp_id]

private theorem cochain_inter_map_inclusion_right (A B : Set X) :
    integralRelativeCochainMap (ContinuousMap.id X)
        (show A ∩ B ⊆ B from inter_subset_right) ≫ integralRelativeCochainInclusion (A ∩ B) =
      integralRelativeCochainInclusion B := by
  erw [integralRelativeCochainMap_inclusion, integralSingularCochainMap_id, Category.comp_id]

private theorem cochain_inter_sum_inclusion (A B : Set X) :
    integralRelativeCochainInterSum A B ≫ integralRelativeCochainInclusion (A ∩ B) =
      biprod.desc (integralRelativeCochainInclusion A) (integralRelativeCochainInclusion B) := by
  apply biprod.hom_ext' <;>
    simp only [integralRelativeCochainInterSum, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
      biprod.inl_desc, biprod.inr_desc]
  · exact cochain_inter_map_inclusion_left A B
  · exact cochain_inter_map_inclusion_right A B

theorem integralTwoSetRelativeCochainDifference_comp_sum (A B : Set X) :
    integralTwoSetRelativeCochainDifference A B ≫ integralRelativeCochainInterSum A B = 0 := by
  let : Mono (integralRelativeCochainInclusion (A ∩ B)) :=
    (integralRelativeCochainSequence_shortExact (A ∩ B)).mono_f
  apply (cancel_mono (integralRelativeCochainInclusion (A ∩ B))).mp
  rw [Category.assoc, cochain_inter_sum_inclusion]
  unfold integralTwoSetRelativeCochainDifference integralTwoSetRelativeCochains
  rw [
    biprod.lift_desc, Preadditive.neg_comp, pullback.condition, add_neg_cancel, zero_comp]

private def twoSetRelativeCochainKernelFork (A B : Set X) :
    KernelFork (integralRelativeCochainInterSum A B) :=
  KernelFork.ofι (integralTwoSetRelativeCochainDifference A B)
    (integralTwoSetRelativeCochainDifference_comp_sum A B)

private def twoSetRelativeCochainKernelIsLimit (A B : Set X) :
    IsLimit (twoSetRelativeCochainKernelFork A B) := by
  unfold twoSetRelativeCochainKernelFork integralTwoSetRelativeCochains
  refine Fork.IsLimit.mk _ (fun s => pullback.lift
    (s.ι ≫ biprod.fst) (-(s.ι ≫ biprod.snd)) ?_) ?_ ?_
  · rw [Preadditive.neg_comp]
    apply eq_neg_of_add_eq_zero_left
    have h := KernelFork.condition s =≫ integralRelativeCochainInclusion (A ∩ B)
    rw [Category.assoc, cochain_inter_sum_inclusion, zero_comp,
      biprod.desc_eq, Preadditive.comp_add, ← Category.assoc, ← Category.assoc] at h
    exact h
  · intro s
    change _ ≫ integralTwoSetRelativeCochainDifference A B = s.ι
    apply biprod.hom_ext
    · unfold integralTwoSetRelativeCochainDifference
      erw [Category.assoc, biprod.lift_fst, pullback.lift_fst]
    · unfold integralTwoSetRelativeCochainDifference
      erw [Category.assoc, biprod.lift_snd, Preadditive.comp_neg, pullback.lift_snd, neg_neg]
  · intro s m h
    change m ≫ integralTwoSetRelativeCochainDifference A B = s.ι at h
    apply pullback.hom_ext
    · have h' := h =≫ (biprod.fst : integralRelativeCochains A ⊞
          integralRelativeCochains B ⟶ integralRelativeCochains A)
      unfold integralTwoSetRelativeCochainDifference at h'
      erw [Category.assoc, biprod.lift_fst] at h'
      rw [pullback.lift_fst]
      exact h'
    · have h' := h =≫ (biprod.snd : integralRelativeCochains A ⊞
          integralRelativeCochains B ⟶ integralRelativeCochains B)
      unfold integralTwoSetRelativeCochainDifference at h'
      erw [Category.assoc, biprod.lift_snd, Preadditive.comp_neg] at h'
      rw [pullback.lift_snd]
      exact neg_eq_iff_eq_neg.mp h'

def integralTwoSetRelativeCochainSequence (A B : Set X) :
    ShortComplex (CochainComplex (ModuleCat.{u} ℤ) ℕ) :=
  ShortComplex.mk (integralTwoSetRelativeCochainDifference A B)
    (integralRelativeCochainInterSum A B)
    (integralTwoSetRelativeCochainDifference_comp_sum A B)

theorem integralTwoSetRelativeCochainSequence_shortExact (A B : Set X) :
    (integralTwoSetRelativeCochainSequence A B).ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := integralRelativeCochainInterSum_epi A B }
  · exact (integralTwoSetRelativeCochainSequence A B).exact_of_f_is_kernel
      (twoSetRelativeCochainKernelIsLimit A B)
  · exact Fork.IsLimit.mono (twoSetRelativeCochainKernelIsLimit A B)

def integralTwoSetRelativeCohomologyConnecting (n : ℕ) (A B : Set X) :
    integralRelativeCohomology n (A ∩ B) →ₗ[ℤ]
      (integralTwoSetRelativeCochains A B).homology (n + 1) :=
  ((integralTwoSetRelativeCochainSequence_shortExact A B).δ n (n + 1) (by simp)).hom

theorem integralTwoSetRelativeCohomology_exact_inter (n : ℕ) (A B : Set X) :
    Function.Exact
      (HomologicalComplex.homologyMap (integralRelativeCochainInterSum A B) n).hom
      (integralTwoSetRelativeCohomologyConnecting n A B) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((integralTwoSetRelativeCochainSequence_shortExact A B).homology_exact₃ n (n + 1) (by simp))

theorem integralTwoSetRelativeCohomology_exact_biprod (n : ℕ) (A B : Set X) :
    Function.Exact
      (HomologicalComplex.homologyMap (integralTwoSetRelativeCochainDifference A B) n).hom
      (HomologicalComplex.homologyMap (integralRelativeCochainInterSum A B) n).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((integralTwoSetRelativeCochainSequence_shortExact A B).homology_exact₂ n)

theorem integralTwoSetRelativeCohomology_exact_twoSet (n : ℕ) (A B : Set X) :
    Function.Exact (integralTwoSetRelativeCohomologyConnecting n A B)
      (HomologicalComplex.homologyMap (integralTwoSetRelativeCochainDifference A B) (n + 1)).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((integralTwoSetRelativeCochainSequence_shortExact A B).homology_exact₁ n (n + 1) (by simp))

end DifferentialGeometry.Topology

end


noncomputable section

open CategoryTheory CategoryTheory.Limits Set

universe u

namespace DifferentialGeometry.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def integralTwoSetRelativeCochainMap (f : ContinuousMap X Y)
    {A B : Set X} {C D : Set Y} (hA : MapsTo f A C) (hB : MapsTo f B D) :
    integralTwoSetRelativeCochains C D ⟶ integralTwoSetRelativeCochains A B :=
  pullback.lift
    (pullback.fst (integralRelativeCochainInclusion C) (integralRelativeCochainInclusion D) ≫
      integralRelativeCochainMap f hA)
    (pullback.snd (integralRelativeCochainInclusion C) (integralRelativeCochainInclusion D) ≫
      integralRelativeCochainMap f hB) (by
    erw [Category.assoc, integralRelativeCochainMap_inclusion, ← Category.assoc,
      pullback.condition, Category.assoc, Category.assoc, integralRelativeCochainMap_inclusion])

theorem integralTwoSetRelativeCochainDifference_natural (f : ContinuousMap X Y)
    {A B : Set X} {C D : Set Y} (hA : MapsTo f A C) (hB : MapsTo f B D) :
    integralTwoSetRelativeCochainMap f hA hB ≫ integralTwoSetRelativeCochainDifference A B =
      integralTwoSetRelativeCochainDifference C D ≫
        biprod.map (integralRelativeCochainMap f hA) (integralRelativeCochainMap f hB) := by
  unfold integralTwoSetRelativeCochainMap integralTwoSetRelativeCochainDifference integralTwoSetRelativeCochains
  apply biprod.hom_ext
  · erw [Category.assoc, biprod.lift_fst, pullback.lift_fst,
      Category.assoc, biprod.map_fst, biprod.lift_fst_assoc]
  · erw [Category.assoc, biprod.lift_snd, Preadditive.comp_neg, pullback.lift_snd,
      Category.assoc, biprod.map_snd, biprod.lift_snd_assoc,
      Preadditive.neg_comp]

def integralTwoSetRelativeCochainSequenceMap (f : ContinuousMap X Y)
    {A B : Set X} {C D : Set Y} (hA : MapsTo f A C) (hB : MapsTo f B D) :
    integralTwoSetRelativeCochainSequence C D ⟶ integralTwoSetRelativeCochainSequence A B where
  τ₁ := integralTwoSetRelativeCochainMap f hA hB
  τ₂ := biprod.map (integralRelativeCochainMap f hA) (integralRelativeCochainMap f hB)
  τ₃ := integralRelativeCochainMap f
    (show MapsTo f (A ∩ B) (C ∩ D) from fun _ hx => ⟨hA hx.1, hB hx.2⟩)
  comm₁₂ := integralTwoSetRelativeCochainDifference_natural f hA hB
  comm₂₃ := integralRelativeCochainInterSum_natural f hA hB

theorem integralTwoSetRelativeCohomologyConnecting_natural (n : ℕ) (f : ContinuousMap X Y)
    {A B : Set X} {C D : Set Y} (hA : MapsTo f A C) (hB : MapsTo f B D) :
    (HomologicalComplex.homologyMap (integralTwoSetRelativeCochainMap f hA hB) (n + 1)).hom.comp
        (integralTwoSetRelativeCohomologyConnecting n C D) =
      (integralTwoSetRelativeCohomologyConnecting n A B).comp
        (integralRelativeCohomologyMap n f
          (show MapsTo f (A ∩ B) (C ∩ D) from fun _ hx => ⟨hA hx.1, hB hx.2⟩)) := by
  exact congrArg ModuleCat.Hom.hom
    (HomologicalComplex.HomologySequence.δ_naturality (integralTwoSetRelativeCochainSequenceMap f hA hB)
      (integralTwoSetRelativeCochainSequence_shortExact C D)
      (integralTwoSetRelativeCochainSequence_shortExact A B) n (n + 1) (by simp))

def integralRelativeCochainUnionComparison (A B : Set X) :
    integralRelativeCochains (A ∪ B) ⟶ integralTwoSetRelativeCochains A B :=
  pullback.lift
    (integralRelativeCochainMap (ContinuousMap.id X)
      (show MapsTo (ContinuousMap.id X) A (A ∪ B) from fun _ hx => Or.inl hx))
    (integralRelativeCochainMap (ContinuousMap.id X)
      (show MapsTo (ContinuousMap.id X) B (A ∪ B) from fun _ hx => Or.inr hx)) (by
    rw [integralRelativeCochainMap_inclusion, integralRelativeCochainMap_inclusion])

theorem integralRelativeCochainUnionComparison_natural (f : ContinuousMap X Y)
    {A B : Set X} {C D : Set Y} (hA : MapsTo f A C) (hB : MapsTo f B D) :
    integralRelativeCochainUnionComparison C D ≫ integralTwoSetRelativeCochainMap f hA hB =
      integralRelativeCochainMap f
        (show MapsTo f (A ∪ B) (C ∪ D) from fun _ hx => hx.elim
          (fun h => Or.inl (hA h)) (fun h => Or.inr (hB h))) ≫
        integralRelativeCochainUnionComparison A B := by
  unfold integralRelativeCochainUnionComparison integralTwoSetRelativeCochainMap
    integralTwoSetRelativeCochains
  apply pullback.hom_ext
  · erw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    conv_rhs => rw [Category.assoc]
    erw [pullback.lift_fst,
      ← integralRelativeCochainMap_comp, ← integralRelativeCochainMap_comp]
    rfl
  · erw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    conv_rhs => rw [Category.assoc]
    erw [pullback.lift_snd,
      ← integralRelativeCochainMap_comp, ← integralRelativeCochainMap_comp]
    rfl

end DifferentialGeometry.Topology

end


noncomputable section

open CategoryTheory CategoryTheory.Limits Set

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

private def twoSetCochainProjection (A B : Set X) :
    integralTwoSetRelativeCochains A B ⟶ integralRelativeCochains A := pullback.fst _ _

private def relativeCochainRestriction (A B : Set X) :
    integralRelativeCochains A ⟶ integralRelativeCochains (subspaceIntersection A B) :=
  integralRelativeCochainMap (singularSubspaceInclusion B) (subspaceIntersection_mapsTo A B)

private theorem twoSet_projection_restriction_zero (A B : Set X) :
    twoSetCochainProjection A B ≫ relativeCochainRestriction A B = 0 := by
  let : Mono (integralRelativeCochainInclusion (subspaceIntersection A B)) :=
    (integralRelativeCochainSequence_shortExact (subspaceIntersection A B)).mono_f
  apply (cancel_mono (integralRelativeCochainInclusion (subspaceIntersection A B))).mp
  unfold twoSetCochainProjection relativeCochainRestriction integralTwoSetRelativeCochains
  rw [Category.assoc, integralRelativeCochainMap_inclusion, ← Category.assoc, pullback.condition,
    Category.assoc, integralRelativeCochainInclusion_comp, comp_zero, zero_comp]

private def twoSetProjectionKernelIsLimit (A B : Set X) :
    IsLimit (KernelFork.ofι (twoSetCochainProjection A B)
      (twoSet_projection_restriction_zero A B)) := by
  let r := relativeCochainRestriction A B
  let ιA := integralRelativeCochainInclusion A
  let ιB := integralRelativeCochainInclusion B
  have hker (s : KernelFork r) :
      (s.ι ≫ ιA) ≫ integralSingularCochainMap (singularSubspaceInclusion B) = 0 := by
    have h := KernelFork.condition s =≫ integralRelativeCochainInclusion (subspaceIntersection A B)
    change (s.ι ≫ relativeCochainRestriction A B) ≫ _ = _ at h
    unfold relativeCochainRestriction at h
    rw [Category.assoc, integralRelativeCochainMap_inclusion, ← Category.assoc, zero_comp] at h
    exact h
  let b (s : KernelFork r) : s.pt ⟶ integralRelativeCochains B :=
    kernel.lift _ (s.ι ≫ ιA) (hker s)
  have hb (s : KernelFork r) : b s ≫ ιB = s.ι ≫ ιA := kernel.lift_ι _ _ _
  refine Fork.IsLimit.mk _ (fun s => pullback.lift s.ι (b s) (hb s).symm) ?_ ?_
  · intro s
    change pullback.lift s.ι (b s) (hb s).symm ≫ pullback.fst ιA ιB = s.ι
    exact pullback.lift_fst _ _ _
  · intro s m hm
    change m ≫ pullback.fst ιA ιB = s.ι at hm
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      exact hm
    · rw [pullback.lift_snd]
      have : Mono ιB := (integralRelativeCochainSequence_shortExact B).mono_f
      apply (cancel_mono ιB).mp
      erw [hb, Category.assoc, ← pullback.condition, ← Category.assoc, hm]

private def relativeUnionCochainInclusion (A B : Set X) :
    integralRelativeCochains (A ∪ B) ⟶ integralRelativeCochains A :=
  integralRelativeCochainMap (ContinuousMap.id X)
    (show MapsTo (ContinuousMap.id X) A (A ∪ B) from fun _ hx => Or.inl hx)

private theorem relative_union_inclusion_absolute (A B : Set X) :
    relativeUnionCochainInclusion A B ≫ integralRelativeCochainInclusion A =
      integralRelativeCochainInclusion (A ∪ B) := by
  unfold relativeUnionCochainInclusion
  rw [integralRelativeCochainMap_inclusion, integralSingularCochainMap_id, Category.comp_id]

private theorem relative_union_inclusion_restriction_zero (A B : Set X) :
    relativeUnionCochainInclusion A B ≫ relativeCochainRestriction A (A ∪ B) = 0 := by
  let : Mono (integralRelativeCochainInclusion (subspaceIntersection A (A ∪ B))) :=
    (integralRelativeCochainSequence_shortExact (subspaceIntersection A (A ∪ B))).mono_f
  apply (cancel_mono (integralRelativeCochainInclusion (subspaceIntersection A (A ∪ B)))).mp
  unfold relativeCochainRestriction
  rw [Category.assoc, integralRelativeCochainMap_inclusion, ← Category.assoc,
    relative_union_inclusion_absolute, integralRelativeCochainInclusion_comp, zero_comp]

private def relativeUnionCochainKernelIsLimit (A B : Set X) :
    IsLimit (KernelFork.ofι (relativeUnionCochainInclusion A B)
      (relative_union_inclusion_restriction_zero A B)) := by
  let r := relativeCochainRestriction A (A ∪ B)
  let ιA := integralRelativeCochainInclusion A
  let ιU := integralRelativeCochainInclusion (A ∪ B)
  have hker (s : KernelFork r) :
      (s.ι ≫ ιA) ≫ integralSingularCochainMap (singularSubspaceInclusion (A ∪ B)) = 0 := by
    have h := KernelFork.condition s =≫
      integralRelativeCochainInclusion (subspaceIntersection A (A ∪ B))
    change (s.ι ≫ relativeCochainRestriction A (A ∪ B)) ≫ _ = _ at h
    unfold relativeCochainRestriction at h
    rw [Category.assoc, integralRelativeCochainMap_inclusion, ← Category.assoc, zero_comp] at h
    exact h
  let b (s : KernelFork r) : s.pt ⟶ integralRelativeCochains (A ∪ B) :=
    kernel.lift _ (s.ι ≫ ιA) (hker s)
  have hb (s : KernelFork r) : b s ≫ ιU = s.ι ≫ ιA := kernel.lift_ι _ _ _
  refine Fork.IsLimit.mk _ b ?_ ?_
  · intro s
    change b s ≫ relativeUnionCochainInclusion A B = s.ι
    have : Mono ιA := (integralRelativeCochainSequence_shortExact A).mono_f
    apply (cancel_mono ιA).mp
    change (b s ≫ relativeUnionCochainInclusion A B) ≫ integralRelativeCochainInclusion A = _
    rw [Category.assoc, relative_union_inclusion_absolute]
    exact hb s
  · intro s m hm
    change m ≫ relativeUnionCochainInclusion A B = s.ι at hm
    have : Mono ιU := (integralRelativeCochainSequence_shortExact (A ∪ B)).mono_f
    apply (cancel_mono ιU).mp
    rw [hb]
    change m ≫ integralRelativeCochainInclusion (A ∪ B) = s.ι ≫ integralRelativeCochainInclusion A
    rw [← relative_union_inclusion_absolute, ← Category.assoc, hm]

private def relativeUnionRestrictionSequence (A B : Set X) :
    ShortComplex (CochainComplex (ModuleCat.{u} ℤ) ℕ) :=
  ShortComplex.mk (relativeUnionCochainInclusion A B) (relativeCochainRestriction A (A ∪ B))
    (relative_union_inclusion_restriction_zero A B)

private def twoSetRelativeRestrictionSequence (A B : Set X) :
    ShortComplex (CochainComplex (ModuleCat.{u} ℤ) ℕ) :=
  ShortComplex.mk (twoSetCochainProjection A B) (relativeCochainRestriction A B)
    (twoSet_projection_restriction_zero A B)

private def subspaceUnionInclusion (A B : Set X) : C(B, ↥(A ∪ B)) :=
  ⟨fun x => ⟨x.val, Or.inr x.property⟩, continuous_subtype_val.subtype_mk _⟩

private def relativeUnionRestrictionComparison (A B : Set X) :
    relativeUnionRestrictionSequence A B ⟶ twoSetRelativeRestrictionSequence A B where
  τ₁ := integralRelativeCochainUnionComparison A B
  τ₂ := 𝟙 _
  τ₃ := integralRelativeCochainMap (subspaceUnionInclusion A B)
    (show MapsTo (subspaceUnionInclusion A B) (subspaceIntersection A B)
      (subspaceIntersection A (A ∪ B)) from fun _ hx => hx)
  comm₁₂ := by
    change integralRelativeCochainUnionComparison A B ≫ twoSetCochainProjection A B =
      relativeUnionCochainInclusion A B ≫ 𝟙 _
    unfold integralRelativeCochainUnionComparison twoSetCochainProjection
    erw [pullback.lift_fst, Category.comp_id]
    rfl
  comm₂₃ := by
    change 𝟙 _ ≫ relativeCochainRestriction A B = relativeCochainRestriction A (A ∪ B) ≫ _
    rw [Category.id_comp]
    unfold relativeCochainRestriction
    rw [← integralRelativeCochainMap_comp]
    rfl

private theorem relative_restriction_epi (A B : Set X) : Epi (relativeCochainRestriction A B) :=
  HomologicalComplex.epi_of_epi_f _ (fun n => (ModuleCat.epi_iff_surjective _).2
    (integralRelativeCochainMap_subspace_surjective n A B))

private theorem relativeUnionRestrictionSequence_shortExact (A B : Set X) :
    (relativeUnionRestrictionSequence A B).ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := relative_restriction_epi A (A ∪ B) }
  · exact (relativeUnionRestrictionSequence A B).exact_of_f_is_kernel
      (relativeUnionCochainKernelIsLimit A B)
  · exact Fork.IsLimit.mono (relativeUnionCochainKernelIsLimit A B)

private theorem twoSetRelativeRestrictionSequence_shortExact (A B : Set X) :
    (twoSetRelativeRestrictionSequence A B).ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := relative_restriction_epi A B }
  · exact (twoSetRelativeRestrictionSequence A B).exact_of_f_is_kernel
      (twoSetProjectionKernelIsLimit A B)
  · exact Fork.IsLimit.mono (twoSetProjectionKernelIsLimit A B)

theorem integralRelativeCochainUnionComparison_quasiIso (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) : QuasiIso (integralRelativeCochainUnionComparison A B) := by
  let φ := relativeUnionRestrictionComparison A B
  let F := HomologicalComplex.opFunctor (ModuleCat.{u} ℤ) (.up ℕ)
  have h₃ : QuasiIso φ.τ₃ := integralRelativeCochainMap_union_excision A B hA hB
  have h₂ : QuasiIso φ.τ₂ := inferInstanceAs (QuasiIso (𝟙 (integralRelativeCochains A)))
  have h := HomologicalComplex.HomologySequence.quasiIso_τ₃
    (F.mapShortComplex.map (ShortComplex.opMap φ))
    ((twoSetRelativeRestrictionSequence_shortExact A B).op.map_of_exact F)
    ((relativeUnionRestrictionSequence_shortExact A B).op.map_of_exact F)
    ((HomologicalComplex.quasiIso_opFunctor_map_iff φ.τ₃).mpr h₃)
    ((HomologicalComplex.quasiIso_opFunctor_map_iff φ.τ₂).mpr h₂)
  exact (HomologicalComplex.quasiIso_opFunctor_map_iff φ.τ₁).mp h

end DifferentialGeometry.Topology

end

noncomputable section

open CategoryTheory CategoryTheory.Limits Set

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

def integralRelativeMayerVietorisConnecting (n : ℕ) (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) :
    integralRelativeCohomology n (A ∩ B) →ₗ[ℤ] integralRelativeCohomology (n + 1) (A ∪ B) := by
  let := integralRelativeCochainUnionComparison_quasiIso A B hA hB
  exact (asIso (HomologicalComplex.homologyMap
    (integralRelativeCochainUnionComparison A B) (n + 1))).inv.hom.comp
      (integralTwoSetRelativeCohomologyConnecting n A B)

theorem integralRelativeMayerVietorisConnecting_comparison (n : ℕ) (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) :
    (HomologicalComplex.homologyMap (integralRelativeCochainUnionComparison A B) (n + 1)).hom.comp
        (integralRelativeMayerVietorisConnecting n A B hA hB) =
      integralTwoSetRelativeCohomologyConnecting n A B := by
  let := integralRelativeCochainUnionComparison_quasiIso A B hA hB
  let e := asIso (HomologicalComplex.homologyMap
    (integralRelativeCochainUnionComparison A B) (n + 1))
  change e.hom.hom.comp (e.inv.hom.comp _) = _
  rw [← LinearMap.comp_assoc]
  change (e.inv ≫ e.hom).hom.comp _ = _
  rw [Iso.inv_hom_id]
  rfl

theorem integralRelativeCohomology_mayerVietoris_exact_inter (n : ℕ) (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) :
    Function.Exact
      (HomologicalComplex.homologyMap (integralRelativeCochainInterSum A B) n).hom
      (integralRelativeMayerVietorisConnecting n A B hA hB) := by
  let := integralRelativeCochainUnionComparison_quasiIso A B hA hB
  have hinj : Function.Injective
      (HomologicalComplex.homologyMap (integralRelativeCochainUnionComparison A B) (n + 1)).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  intro α
  rw [← (integralTwoSetRelativeCohomology_exact_inter n A B) α]
  have h := LinearMap.congr_fun (integralRelativeMayerVietorisConnecting_comparison n A B hA hB) α
  constructor
  · intro hα
    erw [LinearMap.comp_apply, hα, map_zero] at h
    exact h.symm
  · intro hα
    apply hinj
    erw [map_zero, ← hα]
    exact h

def integralRelativeCochainUnionDifference (A B : Set X) :
    integralRelativeCochains (A ∪ B) ⟶ integralRelativeCochains A ⊞ integralRelativeCochains B :=
  biprod.lift
    (integralRelativeCochainMap (ContinuousMap.id X)
      (show MapsTo (ContinuousMap.id X) A (A ∪ B) from fun _ hx => Or.inl hx))
    (-(integralRelativeCochainMap (ContinuousMap.id X)
      (show MapsTo (ContinuousMap.id X) B (A ∪ B) from fun _ hx => Or.inr hx)))

theorem integralRelativeCochainUnionComparison_difference (A B : Set X) :
    integralRelativeCochainUnionComparison A B ≫ integralTwoSetRelativeCochainDifference A B =
      integralRelativeCochainUnionDifference A B := by
  unfold integralRelativeCochainUnionComparison integralTwoSetRelativeCochainDifference
    integralRelativeCochainUnionDifference integralTwoSetRelativeCochains
  apply biprod.hom_ext
  · rw [Category.assoc, biprod.lift_fst, pullback.lift_fst, biprod.lift_fst]
  · rw [Category.assoc, biprod.lift_snd, Preadditive.comp_neg, pullback.lift_snd, biprod.lift_snd]

theorem integralRelativeCohomology_mayerVietoris_exact_union (n : ℕ) (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) :
    Function.Exact (integralRelativeMayerVietorisConnecting n A B hA hB)
      (HomologicalComplex.homologyMap (integralRelativeCochainUnionDifference A B) (n + 1)).hom := by
  let := integralRelativeCochainUnionComparison_quasiIso A B hA hB
  let q := (HomologicalComplex.homologyMap
    (integralRelativeCochainUnionComparison A B) (n + 1)).hom
  have hinj : Function.Injective q := (ModuleCat.mono_iff_injective _).1 inferInstance
  have hcomp := HomologicalComplex.homologyMap_comp
    (integralRelativeCochainUnionComparison A B) (integralTwoSetRelativeCochainDifference A B) (n + 1)
  rw [integralRelativeCochainUnionComparison_difference] at hcomp
  intro α
  have heq : (HomologicalComplex.homologyMap
      (integralRelativeCochainUnionDifference A B) (n + 1)).hom α =
      (HomologicalComplex.homologyMap
        (integralTwoSetRelativeCochainDifference A B) (n + 1)).hom (q α) :=
    congrArg (fun f => ModuleCat.Hom.hom f α) hcomp
  rw [heq, (integralTwoSetRelativeCohomology_exact_twoSet n A B) (q α)]
  constructor
  · rintro ⟨β, hβ⟩
    refine ⟨β, hinj ?_⟩
    exact (LinearMap.congr_fun
      (integralRelativeMayerVietorisConnecting_comparison n A B hA hB) β).trans hβ
  · rintro ⟨β, rfl⟩
    exact ⟨β, (LinearMap.congr_fun
      (integralRelativeMayerVietorisConnecting_comparison n A B hA hB) β).symm⟩

end DifferentialGeometry.Topology

end

noncomputable section

open CategoryTheory CategoryTheory.Limits Set

universe u

namespace DifferentialGeometry.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

theorem integralRelativeMayerVietorisConnecting_natural (n : ℕ) (f : ContinuousMap X Y)
    {A B : Set X} {C D : Set Y} (hA : IsOpen A) (hB : IsOpen B)
    (hC : IsOpen C) (hD : IsOpen D) (hfA : MapsTo f A C) (hfB : MapsTo f B D) :
    (integralRelativeCohomologyMap (n + 1) f
      (show MapsTo f (A ∪ B) (C ∪ D) from fun _ hx => hx.elim
        (fun h => Or.inl (hfA h)) (fun h => Or.inr (hfB h)))).comp
        (integralRelativeMayerVietorisConnecting n C D hC hD) =
      (integralRelativeMayerVietorisConnecting n A B hA hB).comp
        (integralRelativeCohomologyMap n f
          (show MapsTo f (A ∩ B) (C ∩ D) from fun _ hx => ⟨hfA hx.1, hfB hx.2⟩)) := by
  let := integralRelativeCochainUnionComparison_quasiIso A B hA hB
  have hinj : Function.Injective
      (HomologicalComplex.homologyMap (integralRelativeCochainUnionComparison A B) (n + 1)).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hq := congrArg (fun g => HomologicalComplex.homologyMap g (n + 1))
    (integralRelativeCochainUnionComparison_natural f hfA hfB)
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hq
  have hd := integralTwoSetRelativeCohomologyConnecting_natural n f hfA hfB
  ext α
  apply hinj
  have hqα := congrArg (fun g => ModuleCat.Hom.hom g
    (integralRelativeMayerVietorisConnecting n C D hC hD α)) hq
  have hc := LinearMap.congr_fun (integralRelativeMayerVietorisConnecting_comparison n C D hC hD) α
  have ha := LinearMap.congr_fun (integralRelativeMayerVietorisConnecting_comparison n A B hA hB)
    (integralRelativeCohomologyMap n f
      (show MapsTo f (A ∩ B) (C ∩ D) from fun _ hx => ⟨hfA hx.1, hfB hx.2⟩) α)
  exact hqα.symm.trans ((congrArg
    (HomologicalComplex.homologyMap (integralTwoSetRelativeCochainMap f hfA hfB) (n + 1)).hom hc).trans
      ((LinearMap.congr_fun hd α).trans ha.symm))

theorem integralRelativeCohomology_mayerVietoris_exact_biprod (n : ℕ) (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) :
    Function.Exact
      (HomologicalComplex.homologyMap (integralRelativeCochainUnionDifference A B) n).hom
      (HomologicalComplex.homologyMap (integralRelativeCochainInterSum A B) n).hom := by
  let := integralRelativeCochainUnionComparison_quasiIso A B hA hB
  have hsurj : Function.Surjective
      (HomologicalComplex.homologyMap (integralRelativeCochainUnionComparison A B) n).hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have hcomp := HomologicalComplex.homologyMap_comp
    (integralRelativeCochainUnionComparison A B) (integralTwoSetRelativeCochainDifference A B) n
  rw [integralRelativeCochainUnionComparison_difference] at hcomp
  intro α
  rw [(integralTwoSetRelativeCohomology_exact_biprod n A B) α]
  constructor
  · rintro ⟨β, hβ⟩
    obtain ⟨γ, hγ⟩ := hsurj β
    refine ⟨γ, ?_⟩
    have h := congrArg (fun g => ModuleCat.Hom.hom g γ) hcomp
    change _ = (HomologicalComplex.homologyMap (integralTwoSetRelativeCochainDifference A B) n).hom
      ((HomologicalComplex.homologyMap (integralRelativeCochainUnionComparison A B) n).hom γ) at h
    rw [hγ] at h
    exact h.trans hβ
  · rintro ⟨β, hβ⟩
    refine ⟨(HomologicalComplex.homologyMap (integralRelativeCochainUnionComparison A B) n).hom β, ?_⟩
    exact (congrArg (fun g => ModuleCat.Hom.hom g β) hcomp).symm.trans hβ

end DifferentialGeometry.Topology

end

noncomputable section

open CategoryTheory Set

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

def integralCohomologyWithSupportMayerVietorisConnecting (n : ℕ) (K L : Set X)
    (hK : IsClosed K) (hL : IsClosed L) :
    integralRelativeCohomology n (K ∪ L)ᶜ →ₗ[ℤ]
      integralRelativeCohomology (n + 1) (K ∩ L)ᶜ :=
  (eqToHom (congrArg (fun A : Set X => integralRelativeCohomology (n + 1) A)
    (compl_inter K L).symm)).hom.comp
    ((integralRelativeMayerVietorisConnecting n Kᶜ Lᶜ hK.isOpen_compl hL.isOpen_compl).comp
      (eqToHom (congrArg (fun A : Set X => integralRelativeCohomology n A) (compl_union K L))).hom)

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/Topology/Homology/RelativeCochainMayerVietoris.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/CohomologyWithSupportMayerVietoris.lean ======
section


noncomputable section

open CategoryTheory CategoryTheory.Limits Set

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

private theorem homology_biprod_decomposition (n : ℕ)
    (A B : CochainComplex (ModuleCat.{u} ℤ) ℕ) (x : (A ⊞ B).homology n) :
    (HomologicalComplex.homologyMap (biprod.inl : A ⟶ A ⊞ B) n).hom
        ((HomologicalComplex.homologyMap (biprod.fst : A ⊞ B ⟶ A) n).hom x) +
      (HomologicalComplex.homologyMap (biprod.inr : B ⟶ A ⊞ B) n).hom
        ((HomologicalComplex.homologyMap (biprod.snd : A ⊞ B ⟶ B) n).hom x) = x := by
  have h := congrArg (fun f : A ⊞ B ⟶ A ⊞ B =>
    (HomologicalComplex.homologyMap f n).hom x) (biprod.total (X := A) (Y := B))
  simpa only [HomologicalComplex.homologyMap_add, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_id, ModuleCat.hom_add, ModuleCat.hom_comp,
    LinearMap.add_apply, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] using h

private theorem homology_interSum_inl (n : ℕ) (A B : Set X)
    (a : integralRelativeCohomology n A) :
    (HomologicalComplex.homologyMap (integralRelativeCochainInterSum A B) n).hom
      ((HomologicalComplex.homologyMap
        (biprod.inl : integralRelativeCochains A ⟶
          integralRelativeCochains A ⊞ integralRelativeCochains B) n).hom a) =
      integralRelativeCohomologyMap n (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) (A ∩ B) A from fun _ hx => hx.1) a := by
  have h := congrArg (fun f : integralRelativeCochains A ⟶ integralRelativeCochains (A ∩ B) =>
    (HomologicalComplex.homologyMap f n).hom a)
    (biprod.inl_desc
      (integralRelativeCochainMap (ContinuousMap.id X) (show A ∩ B ⊆ A from inter_subset_left))
      (integralRelativeCochainMap (ContinuousMap.id X) (show A ∩ B ⊆ B from inter_subset_right)))
  rw [HomologicalComplex.homologyMap_comp] at h
  exact h

private theorem homology_interSum_inr (n : ℕ) (A B : Set X)
    (b : integralRelativeCohomology n B) :
    (HomologicalComplex.homologyMap (integralRelativeCochainInterSum A B) n).hom
      ((HomologicalComplex.homologyMap
        (biprod.inr : integralRelativeCochains B ⟶
          integralRelativeCochains A ⊞ integralRelativeCochains B) n).hom b) =
      integralRelativeCohomologyMap n (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) (A ∩ B) B from fun _ hx => hx.2) b := by
  have h := congrArg (fun f : integralRelativeCochains B ⟶ integralRelativeCochains (A ∩ B) =>
    (HomologicalComplex.homologyMap f n).hom b)
    (biprod.inr_desc
      (integralRelativeCochainMap (ContinuousMap.id X) (show A ∩ B ⊆ A from inter_subset_left))
      (integralRelativeCochainMap (ContinuousMap.id X) (show A ∩ B ⊆ B from inter_subset_right)))
  rw [HomologicalComplex.homologyMap_comp] at h
  exact h

private theorem integralRelativeCochainInterSum_homology_image_iff (n : ℕ) (A B : Set X)
    (x : integralRelativeCohomology n (A ∩ B)) :
    (∃ y : (integralRelativeCochains A ⊞ integralRelativeCochains B).homology n,
      (HomologicalComplex.homologyMap (integralRelativeCochainInterSum A B) n).hom y = x) ↔
    ∃ a : integralRelativeCohomology n A, ∃ b : integralRelativeCohomology n B,
      integralRelativeCohomologyMap n (ContinuousMap.id X)
          (show MapsTo (ContinuousMap.id X) (A ∩ B) A from fun _ hx => hx.1) a +
        integralRelativeCohomologyMap n (ContinuousMap.id X)
          (show MapsTo (ContinuousMap.id X) (A ∩ B) B from fun _ hx => hx.2) b = x := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨(HomologicalComplex.homologyMap
      (biprod.fst : integralRelativeCochains A ⊞ integralRelativeCochains B ⟶ _) n).hom y,
      (HomologicalComplex.homologyMap
      (biprod.snd : integralRelativeCochains A ⊞ integralRelativeCochains B ⟶ _) n).hom y, ?_⟩
    erw [← homology_interSum_inl n A B, ← homology_interSum_inr n A B, ← map_add,
      homology_biprod_decomposition]
    rfl
  · rintro ⟨a, b, hab⟩
    refine ⟨(HomologicalComplex.homologyMap
      (biprod.inl : integralRelativeCochains A ⟶ integralRelativeCochains A ⊞
        integralRelativeCochains B) n).hom a +
      (HomologicalComplex.homologyMap
      (biprod.inr : integralRelativeCochains B ⟶ integralRelativeCochains A ⊞
        integralRelativeCochains B) n).hom b, ?_⟩
    rw [map_add, homology_interSum_inl, homology_interSum_inr]
    exact hab

private theorem homology_unionDifference_fst (n : ℕ) (A B : Set X)
    (x : integralRelativeCohomology n (A ∪ B)) :
    (HomologicalComplex.homologyMap
      (biprod.fst : integralRelativeCochains A ⊞ integralRelativeCochains B ⟶
        integralRelativeCochains A) n).hom
      ((HomologicalComplex.homologyMap (integralRelativeCochainUnionDifference A B) n).hom x) =
    integralRelativeCohomologyMap n (ContinuousMap.id X)
      (show MapsTo (ContinuousMap.id X) A (A ∪ B) from fun _ hx => Or.inl hx) x := by
  have h := congrArg (fun f : integralRelativeCochains (A ∪ B) ⟶ integralRelativeCochains A =>
    (HomologicalComplex.homologyMap f n).hom x)
    (biprod.lift_fst
      (integralRelativeCochainMap (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) A (A ∪ B) from fun _ hx => Or.inl hx))
      (-(integralRelativeCochainMap (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) B (A ∪ B) from fun _ hx => Or.inr hx))))
  rw [HomologicalComplex.homologyMap_comp] at h
  exact h

private theorem homology_unionDifference_snd (n : ℕ) (A B : Set X)
    (x : integralRelativeCohomology n (A ∪ B)) :
    (HomologicalComplex.homologyMap
      (biprod.snd : integralRelativeCochains A ⊞ integralRelativeCochains B ⟶
        integralRelativeCochains B) n).hom
      ((HomologicalComplex.homologyMap (integralRelativeCochainUnionDifference A B) n).hom x) =
    -integralRelativeCohomologyMap n (ContinuousMap.id X)
      (show MapsTo (ContinuousMap.id X) B (A ∪ B) from fun _ hx => Or.inr hx) x := by
  have h := congrArg (fun f : integralRelativeCochains (A ∪ B) ⟶ integralRelativeCochains B =>
    (HomologicalComplex.homologyMap f n).hom x)
    (biprod.lift_snd
      (integralRelativeCochainMap (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) A (A ∪ B) from fun _ hx => Or.inl hx))
      (-(integralRelativeCochainMap (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) B (A ∪ B) from fun _ hx => Or.inr hx))))
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_neg] at h
  exact h

private theorem integralRelativeCochainUnionDifference_homology_eq_zero_iff (n : ℕ) (A B : Set X)
    (x : integralRelativeCohomology n (A ∪ B)) :
    (HomologicalComplex.homologyMap (integralRelativeCochainUnionDifference A B) n).hom x = 0 ↔
      integralRelativeCohomologyMap n (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) A (A ∪ B) from fun _ hx => Or.inl hx) x = 0 ∧
      integralRelativeCohomologyMap n (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) B (A ∪ B) from fun _ hx => Or.inr hx) x = 0 := by
  constructor
  · intro hx
    have hA := homology_unionDifference_fst n A B x
    have hB := homology_unionDifference_snd n A B x
    rw [hx, map_zero] at hA hB
    exact ⟨hA.symm, neg_eq_zero.mp hB.symm⟩
  · rintro ⟨hA, hB⟩
    have h := homology_biprod_decomposition n (integralRelativeCochains A)
      (integralRelativeCochains B)
      ((HomologicalComplex.homologyMap (integralRelativeCochainUnionDifference A B) n).hom x)
    erw [homology_unionDifference_fst, homology_unionDifference_snd, hA, hB,
      neg_zero, map_zero, map_zero, add_zero] at h
    exact h.symm


private theorem homology_biprod_fst_add (n : ℕ)
    (A B : CochainComplex (ModuleCat.{u} ℤ) ℕ) (a : A.homology n) (b : B.homology n) :
    (HomologicalComplex.homologyMap (biprod.fst : A ⊞ B ⟶ A) n).hom
      ((HomologicalComplex.homologyMap (biprod.inl : A ⟶ A ⊞ B) n).hom a +
        (HomologicalComplex.homologyMap (biprod.inr : B ⟶ A ⊞ B) n).hom b) = a := by
  have ha := congrArg (fun f : A ⟶ A => (HomologicalComplex.homologyMap f n).hom a)
    (biprod.inl_fst (X := A) (Y := B))
  have hb := congrArg (fun f : B ⟶ A => (HomologicalComplex.homologyMap f n).hom b)
    (biprod.inr_fst (X := A) (Y := B))
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at ha
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_zero] at hb
  rw [map_add]
  exact (congrArg₂ (fun x y : A.homology n => x + y) ha hb).trans (add_zero a)

private theorem homology_biprod_snd_add (n : ℕ)
    (A B : CochainComplex (ModuleCat.{u} ℤ) ℕ) (a : A.homology n) (b : B.homology n) :
    (HomologicalComplex.homologyMap (biprod.snd : A ⊞ B ⟶ B) n).hom
      ((HomologicalComplex.homologyMap (biprod.inl : A ⟶ A ⊞ B) n).hom a +
        (HomologicalComplex.homologyMap (biprod.inr : B ⟶ A ⊞ B) n).hom b) = b := by
  have ha := congrArg (fun f : A ⟶ B => (HomologicalComplex.homologyMap f n).hom a)
    (biprod.inl_snd (X := A) (Y := B))
  have hb := congrArg (fun f : B ⟶ B => (HomologicalComplex.homologyMap f n).hom b)
    (biprod.inr_snd (X := A) (Y := B))
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_zero] at ha
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at hb
  rw [map_add]
  exact (congrArg₂ (fun x y : B.homology n => x + y) ha hb).trans (zero_add b)

private theorem integralRelativeMayerVietoris_middle_exact_elementwise (n : ℕ) (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B)
    (a : integralRelativeCohomology n A) (b : integralRelativeCohomology n B) :
    integralRelativeCohomologyMap n (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) (A ∩ B) A from fun _ hx => hx.1) a +
      integralRelativeCohomologyMap n (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) (A ∩ B) B from fun _ hx => hx.2) b = 0 ↔
    ∃ γ : integralRelativeCohomology n (A ∪ B),
      integralRelativeCohomologyMap n (ContinuousMap.id X)
          (show MapsTo (ContinuousMap.id X) A (A ∪ B) from fun _ hx => Or.inl hx) γ = a ∧
      -integralRelativeCohomologyMap n (ContinuousMap.id X)
          (show MapsTo (ContinuousMap.id X) B (A ∪ B) from fun _ hx => Or.inr hx) γ = b := by
  let y := (HomologicalComplex.homologyMap
    (biprod.inl : integralRelativeCochains A ⟶ integralRelativeCochains A ⊞
      integralRelativeCochains B) n).hom a +
    (HomologicalComplex.homologyMap
    (biprod.inr : integralRelativeCochains B ⟶ integralRelativeCochains A ⊞
      integralRelativeCochains B) n).hom b
  have hy : (HomologicalComplex.homologyMap (integralRelativeCochainInterSum A B) n).hom y =
      integralRelativeCohomologyMap n (ContinuousMap.id X)
          (show MapsTo (ContinuousMap.id X) (A ∩ B) A from fun _ hx => hx.1) a +
        integralRelativeCohomologyMap n (ContinuousMap.id X)
          (show MapsTo (ContinuousMap.id X) (A ∩ B) B from fun _ hx => hx.2) b := by
    dsimp only [y]
    rw [map_add, homology_interSum_inl, homology_interSum_inr]
    rfl
  have hF := homology_biprod_fst_add n (integralRelativeCochains A)
    (integralRelativeCochains B) a b
  have hS := homology_biprod_snd_add n (integralRelativeCochains A)
    (integralRelativeCochains B) a b
  erw [← hy, (integralRelativeCohomology_mayerVietoris_exact_biprod n A B hA hB) y]
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨γ, ?_, ?_⟩
    · have h := homology_unionDifference_fst n A B γ
      rw [hγ] at h
      exact h.symm.trans hF
    · have h := homology_unionDifference_snd n A B γ
      rw [hγ] at h
      exact h.symm.trans hS
  · rintro ⟨γ, hγA, hγB⟩
    refine ⟨γ, ?_⟩
    have h := homology_biprod_decomposition n (integralRelativeCochains A)
      (integralRelativeCochains B)
      ((HomologicalComplex.homologyMap (integralRelativeCochainUnionDifference A B) n).hom γ)
    erw [homology_unionDifference_fst, homology_unionDifference_snd, hγA, hγB] at h
    exact h.symm

end DifferentialGeometry.Topology

end

noncomputable section

open CategoryTheory CategoryTheory.Limits Set

universe u

namespace DifferentialGeometry.Topology

private theorem exact_transport_middle_right
    {M N N' P P' : ModuleCat.{u} ℤ} (eN : N' = N) (eP : P = P')
    (f : M →ₗ[ℤ] N) (g : N →ₗ[ℤ] P) (h : Function.Exact f g) :
    Function.Exact ((eqToHom eN.symm).hom.comp f)
      ((eqToHom eP).hom.comp (g.comp (eqToHom eN).hom)) := by
  subst N'
  subst P'
  exact h

private theorem exact_transport_left_middle
    {M M' N N' P : ModuleCat.{u} ℤ} (eM : M' = M) (eN : N = N')
    (f : M →ₗ[ℤ] N) (g : N →ₗ[ℤ] P) (h : Function.Exact f g) :
    Function.Exact ((eqToHom eN).hom.comp (f.comp (eqToHom eM).hom))
      (g.comp (eqToHom eN.symm).hom) := by
  subst M'
  subst N'
  exact h

variable {X : Type u} [TopologicalSpace X]

private def supportSum (n : ℕ) (K L : Set X) :
    (integralRelativeCochains Kᶜ ⊞ integralRelativeCochains Lᶜ).homology n →ₗ[ℤ]
      integralRelativeCohomology n (K ∪ L)ᶜ :=
  (eqToHom (congrArg (integralRelativeCohomology n) (compl_union K L).symm)).hom.comp
    (HomologicalComplex.homologyMap (integralRelativeCochainInterSum Kᶜ Lᶜ) n).hom

private def supportDifference (n : ℕ) (K L : Set X) :
    integralRelativeCohomology n (K ∩ L)ᶜ →ₗ[ℤ]
      (integralRelativeCochains Kᶜ ⊞ integralRelativeCochains Lᶜ).homology n :=
  (HomologicalComplex.homologyMap (integralRelativeCochainUnionDifference Kᶜ Lᶜ) n).hom.comp
    (eqToHom (congrArg (integralRelativeCohomology n) (compl_inter K L))).hom

private theorem support_exact_union (n : ℕ) (K L : Set X)
    (hK : IsClosed K) (hL : IsClosed L) :
    Function.Exact (supportSum n K L)
      (integralCohomologyWithSupportMayerVietorisConnecting n K L hK hL) :=
  exact_transport_middle_right
    (congrArg (integralRelativeCohomology n) (compl_union K L))
    (congrArg (integralRelativeCohomology (n + 1)) (compl_inter K L).symm)
    _ _ (integralRelativeCohomology_mayerVietoris_exact_inter n Kᶜ Lᶜ
      hK.isOpen_compl hL.isOpen_compl)

private theorem support_exact_inter (n : ℕ) (K L : Set X)
    (hK : IsClosed K) (hL : IsClosed L) :
    Function.Exact (integralCohomologyWithSupportMayerVietorisConnecting n K L hK hL)
      (supportDifference (n + 1) K L) :=
  exact_transport_left_middle
    (congrArg (integralRelativeCohomology n) (compl_union K L))
    (congrArg (integralRelativeCohomology (n + 1)) (compl_inter K L).symm)
    _ _ (integralRelativeCohomology_mayerVietoris_exact_union n Kᶜ Lᶜ
      hK.isOpen_compl hL.isOpen_compl)

end DifferentialGeometry.Topology

end

noncomputable section

open CategoryTheory CategoryTheory.Limits Set

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

private theorem relative_sum_image_cast (n : ℕ) (A B C : Set X)
    (e : C = A ∩ B) (hA : MapsTo (ContinuousMap.id X) C A)
    (hB : MapsTo (ContinuousMap.id X) C B) (x : integralRelativeCohomology n C) :
    (∃ y : (integralRelativeCochains A ⊞ integralRelativeCochains B).homology n,
      (eqToHom (congrArg (integralRelativeCohomology n) e.symm)).hom
        ((HomologicalComplex.homologyMap (integralRelativeCochainInterSum A B) n).hom y) = x) ↔
    ∃ a : integralRelativeCohomology n A, ∃ b : integralRelativeCohomology n B,
      integralRelativeCohomologyMap n (ContinuousMap.id X) hA a +
        integralRelativeCohomologyMap n (ContinuousMap.id X) hB b = x := by
  subst C
  exact integralRelativeCochainInterSum_homology_image_iff n A B x

theorem integralCohomologyWithSupport_mayerVietoris_exact_union
    (n : ℕ) (K L : Set X) (hK : IsClosed K) (hL : IsClosed L)
    (x : integralRelativeCohomology n (K ∪ L)ᶜ) :
    integralCohomologyWithSupportMayerVietorisConnecting n K L hK hL x = 0 ↔
      ∃ a : integralRelativeCohomology n Kᶜ, ∃ b : integralRelativeCohomology n Lᶜ,
        integralRelativeCohomologyMap n (ContinuousMap.id X)
            (show MapsTo (ContinuousMap.id X) (K ∪ L)ᶜ Kᶜ from
              compl_subset_compl.mpr subset_union_left) a +
          integralRelativeCohomologyMap n (ContinuousMap.id X)
            (show MapsTo (ContinuousMap.id X) (K ∪ L)ᶜ Lᶜ from
              compl_subset_compl.mpr subset_union_right) b = x := by
  rw [support_exact_union n K L hK hL x]
  exact relative_sum_image_cast n Kᶜ Lᶜ (K ∪ L)ᶜ (compl_union K L) _ _ x

end DifferentialGeometry.Topology

end

noncomputable section

open CategoryTheory CategoryTheory.Limits Set

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

private theorem relative_difference_kernel_cast (n : ℕ) (A B C : Set X)
    (e : C = A ∪ B) (hA : MapsTo (ContinuousMap.id X) A C)
    (hB : MapsTo (ContinuousMap.id X) B C) (x : integralRelativeCohomology n C) :
    (HomologicalComplex.homologyMap (integralRelativeCochainUnionDifference A B) n).hom
      ((eqToHom (congrArg (integralRelativeCohomology n) e)).hom x) = 0 ↔
      integralRelativeCohomologyMap n (ContinuousMap.id X) hA x = 0 ∧
        integralRelativeCohomologyMap n (ContinuousMap.id X) hB x = 0 := by
  subst C
  exact integralRelativeCochainUnionDifference_homology_eq_zero_iff n A B x

theorem integralCohomologyWithSupport_mayerVietoris_exact_inter
    (n : ℕ) (K L : Set X) (hK : IsClosed K) (hL : IsClosed L)
    (x : integralRelativeCohomology (n + 1) (K ∩ L)ᶜ) :
    (integralRelativeCohomologyMap (n + 1) (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) Kᶜ (K ∩ L)ᶜ from
          compl_subset_compl.mpr inter_subset_left) x = 0 ∧
      integralRelativeCohomologyMap (n + 1) (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) Lᶜ (K ∩ L)ᶜ from
          compl_subset_compl.mpr inter_subset_right) x = 0) ↔
      ∃ y : integralRelativeCohomology n (K ∪ L)ᶜ,
        integralCohomologyWithSupportMayerVietorisConnecting n K L hK hL y = x := by
  rw [← relative_difference_kernel_cast (n + 1) Kᶜ Lᶜ (K ∩ L)ᶜ (compl_inter K L)]
  exact support_exact_inter n K L hK hL x

end DifferentialGeometry.Topology

end

noncomputable section
open CategoryTheory CategoryTheory.Limits Set
universe u
namespace DifferentialGeometry.Topology
variable {X : Type u} [TopologicalSpace X]

theorem integralCohomologyWithSupport_mayerVietoris_middle_exact
    (n : ℕ) (K L : Set X) (hK : IsClosed K) (hL : IsClosed L)
    (a : integralRelativeCohomology n Kᶜ) (b : integralRelativeCohomology n Lᶜ) :
    integralRelativeCohomologyMap n (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) (K ∪ L)ᶜ Kᶜ from
          compl_subset_compl.mpr subset_union_left) a +
      integralRelativeCohomologyMap n (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) (K ∪ L)ᶜ Lᶜ from
          compl_subset_compl.mpr subset_union_right) b = 0 ↔
    ∃ γ : integralRelativeCohomology n (K ∩ L)ᶜ,
      integralRelativeCohomologyMap n (ContinuousMap.id X)
          (show MapsTo (ContinuousMap.id X) Kᶜ (K ∩ L)ᶜ from
            compl_subset_compl.mpr inter_subset_left) γ = a ∧
      -integralRelativeCohomologyMap n (ContinuousMap.id X)
          (show MapsTo (ContinuousMap.id X) Lᶜ (K ∩ L)ᶜ from
            compl_subset_compl.mpr inter_subset_right) γ = b := by
  have aux (C D : Set X) (eC : C = Kᶜ ∩ Lᶜ) (eD : D = Kᶜ ∪ Lᶜ)
      (hCK : MapsTo (ContinuousMap.id X) C Kᶜ)
      (hCL : MapsTo (ContinuousMap.id X) C Lᶜ)
      (hKD : MapsTo (ContinuousMap.id X) Kᶜ D)
      (hLD : MapsTo (ContinuousMap.id X) Lᶜ D) :
      integralRelativeCohomologyMap n (ContinuousMap.id X) hCK a +
        integralRelativeCohomologyMap n (ContinuousMap.id X) hCL b = 0 ↔
      ∃ γ : integralRelativeCohomology n D,
        integralRelativeCohomologyMap n (ContinuousMap.id X) hKD γ = a ∧
          -integralRelativeCohomologyMap n (ContinuousMap.id X) hLD γ = b := by
    subst C
    subst D
    exact integralRelativeMayerVietoris_middle_exact_elementwise n Kᶜ Lᶜ
      hK.isOpen_compl hL.isOpen_compl a b
  exact aux (K ∪ L)ᶜ (K ∩ L)ᶜ (compl_union K L) (compl_inter K L) _ _ _ _

end DifferentialGeometry.Topology
end

noncomputable section

open CategoryTheory Set

universe u

namespace DifferentialGeometry.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

private theorem relative_cohomology_map_eqToHom
    {Y : Type u} [TopologicalSpace Y] (n : ℕ) (f : ContinuousMap X Y)
    {A A' : Set X} {B B' : Set Y} (eA : A = A') (eB : B = B')
    (hf : MapsTo f A B) (hf' : MapsTo f A' B') :
    (eqToHom (congrArg (integralRelativeCohomology n) eA)).hom.comp
        (integralRelativeCohomologyMap n f hf) =
      (integralRelativeCohomologyMap n f hf').comp
        (eqToHom (congrArg (integralRelativeCohomology n) eB)).hom := by
  subst A'
  subst B'
  ext α
  rfl

theorem integralCohomologyWithSupportMayerVietorisConnecting_map (n : ℕ)
    (f : ContinuousMap X Y) (K L : Set X) (P Q : Set Y)
    (hK : IsClosed K) (hL : IsClosed L) (hP : IsClosed P) (hQ : IsClosed Q)
    (hfK : MapsTo f Kᶜ Pᶜ) (hfL : MapsTo f Lᶜ Qᶜ) :
    (integralRelativeCohomologyMap (n + 1) f
      (show MapsTo f (K ∩ L)ᶜ (P ∩ Q)ᶜ from by
        simpa only [compl_inter] using hfK.union_union hfL)).comp
      (integralCohomologyWithSupportMayerVietorisConnecting n P Q hP hQ) =
      (integralCohomologyWithSupportMayerVietorisConnecting n K L hK hL).comp
        (integralRelativeCohomologyMap n f
          (show MapsTo f (K ∪ L)ᶜ (P ∪ Q)ᶜ from by
            simpa only [compl_union] using hfK.inter_inter hfL)) := by
  have h := integralRelativeMayerVietorisConnecting_natural n f
    hK.isOpen_compl hL.isOpen_compl hP.isOpen_compl hQ.isOpen_compl hfK hfL
  have hOut := relative_cohomology_map_eqToHom (n + 1) f
    (compl_inter K L).symm (compl_inter P Q).symm
    (hfK.union_union hfL)
    (show MapsTo f (K ∩ L)ᶜ (P ∩ Q)ᶜ from by
      simpa only [compl_inter] using hfK.union_union hfL)
  have hIn := relative_cohomology_map_eqToHom n f
    (compl_union K L) (compl_union P Q)
    (show MapsTo f (K ∪ L)ᶜ (P ∪ Q)ᶜ from by
      simpa only [compl_union] using hfK.inter_inter hfL)
    (hfK.inter_inter hfL)
  unfold integralCohomologyWithSupportMayerVietorisConnecting
  ext α
  simp only [LinearMap.comp_apply]
  exact (LinearMap.congr_fun hOut _).symm.trans
    ((congrArg _ (LinearMap.congr_fun h _)).trans
      (congrArg _ (congrArg
        (integralRelativeMayerVietorisConnecting n Kᶜ Lᶜ hK.isOpen_compl hL.isOpen_compl)
        (LinearMap.congr_fun hIn α).symm)))

end DifferentialGeometry.Topology

end

noncomputable section
open CategoryTheory Set
universe u
namespace DifferentialGeometry.Topology
variable {X : Type u} [TopologicalSpace X]

theorem integralCohomologyWithSupportMayerVietorisConnecting_natural
    (n : ℕ) (K L K' L' : Set X)
    (hK : IsClosed K) (hL : IsClosed L) (hK' : IsClosed K') (hL' : IsClosed L')
    (hKK' : K ⊆ K') (hLL' : L ⊆ L') :
    (integralRelativeCohomologyMap (n + 1) (ContinuousMap.id X)
      (show MapsTo (ContinuousMap.id X) (K' ∩ L')ᶜ (K ∩ L)ᶜ from
        fun _ hx => compl_subset_compl.mpr (inter_subset_inter hKK' hLL') hx)).comp
      (integralCohomologyWithSupportMayerVietorisConnecting n K L hK hL) =
      (integralCohomologyWithSupportMayerVietorisConnecting n K' L' hK' hL').comp
      (integralRelativeCohomologyMap n (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) (K' ∪ L')ᶜ (K ∪ L)ᶜ from
          fun _ hx => compl_subset_compl.mpr (union_subset_union hKK' hLL') hx)) := by
  exact integralCohomologyWithSupportMayerVietorisConnecting_map n (ContinuousMap.id X)
    K' L' K L hK' hL' hK hL
    (show MapsTo (ContinuousMap.id X) K'ᶜ Kᶜ from fun _ hx => compl_subset_compl.mpr hKK' hx)
    (show MapsTo (ContinuousMap.id X) L'ᶜ Lᶜ from fun _ hx => compl_subset_compl.mpr hLL' hx)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/CohomologyWithSupportMayerVietoris.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/MayerVietoris.lean ======
section


noncomputable section

open Set TopologicalSpace

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] [T2Space X]

private def supportPairConnecting (n : ℕ) (U V : Set X) (K L : Compacts X)
    (hKU : (K : Set X) ⊆ U) (hLV : (L : Set X) ⊆ V) :
    integralRelativeCohomology n ((K ⊔ L : Compacts X) : Set X)ᶜ →ₗ[ℤ]
      integralCompactlySupportedCohomology (n + 1) ↥(U ∩ V) :=
  (integralRelativeToCompactlySupportedCohomologyOn (n + 1) (U ∩ V) (K ⊓ L)
      (fun _ hx => ⟨hKU hx.1, hLV hx.2⟩)).comp
    (integralCohomologyWithSupportMayerVietorisConnecting n (K : Set X) (L : Set X)
      K.isCompact.isClosed L.isCompact.isClosed)

private theorem exists_compact_support_pair (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) (K : Compacts X) :
    ∃ (A B : Compacts X), (A : Set X) ⊆ U ∧ (B : Set X) ⊆ V ∧ K ≤ A ⊔ B := by
  obtain ⟨A, B, hA, hB, hAU, hBV, hK⟩ := K.isCompact.binary_compact_cover hU hV
    (show (K : Set X) ⊆ U ∪ V from hUV ▸ subset_univ _)
  exact ⟨⟨A, hA⟩, ⟨B, hB⟩, hAU, hBV, by change (K : Set X) ⊆ A ∪ B; rw [hK]⟩

private def relativeSupportMap (n : ℕ) (K L : Compacts X) (h : K ≤ L) :
    integralRelativeCohomology n (K : Set X)ᶜ →ₗ[ℤ] integralRelativeCohomology n (L : Set X)ᶜ :=
  integralRelativeCohomologyMap n (ContinuousMap.id X)
    (show MapsTo (ContinuousMap.id X) (L : Set X)ᶜ (K : Set X)ᶜ from compl_subset_compl.mpr h)

omit [T2Space X] in
private theorem relativeSupportMap_comp (n : ℕ) (K L N : Compacts X)
    (hKL : K ≤ L) (hLN : L ≤ N) :
    (relativeSupportMap n L N hLN).comp (relativeSupportMap n K L hKL) =
      relativeSupportMap n K N (hKL.trans hLN) :=
  (integralRelativeCohomologyMap_comp n (ContinuousMap.id X) (ContinuousMap.id X)
    (show MapsTo (ContinuousMap.id X) (N : Set X)ᶜ (L : Set X)ᶜ from compl_subset_compl.mpr hLN)
    (show MapsTo (ContinuousMap.id X) (L : Set X)ᶜ (K : Set X)ᶜ from compl_subset_compl.mpr hKL)).symm

omit [T2Space X] in
private theorem relativeSupportMap_id (n : ℕ) (K : Compacts X) :
    relativeSupportMap n K K le_rfl = LinearMap.id := integralRelativeCohomologyMap_id n (K : Set X)ᶜ

private def supportPairConnectingFrom (n : ℕ) (U V : Set X) (K A B : Compacts X)
    (hK : K ≤ A ⊔ B) (hA : (A : Set X) ⊆ U) (hB : (B : Set X) ⊆ V) :
    integralRelativeCohomology n (K : Set X)ᶜ →ₗ[ℤ]
      integralCompactlySupportedCohomology (n + 1) ↥(U ∩ V) :=
  (supportPairConnecting n U V A B hA hB).comp (relativeSupportMap n K (A ⊔ B) hK)

private theorem supportPairConnecting_mono (n : ℕ) (U V : Set X)
    (A B C D : Compacts X) (hAC : A ≤ C) (hBD : B ≤ D)
    (hAU : (A : Set X) ⊆ U) (hBV : (B : Set X) ⊆ V)
    (hCU : (C : Set X) ⊆ U) (hDV : (D : Set X) ⊆ V)
    (α : integralRelativeCohomology n ((A ⊔ B : Compacts X) : Set X)ᶜ) :
    supportPairConnecting n U V C D hCU hDV
        (relativeSupportMap n (A ⊔ B) (C ⊔ D) (sup_le_sup hAC hBD) α) =
      supportPairConnecting n U V A B hAU hBV α := by
  have h := integralCohomologyWithSupportMayerVietorisConnecting_natural n
    (A : Set X) (B : Set X) (C : Set X) (D : Set X)
    A.isCompact.isClosed B.isCompact.isClosed C.isCompact.isClosed D.isCompact.isClosed
    hAC hBD
  simp only [supportPairConnecting, relativeSupportMap, LinearMap.comp_apply]
  have hh := LinearMap.congr_fun h α
  simp only [LinearMap.comp_apply] at hh
  rw [← hh]
  exact integralRelativeToCompactlySupportedCohomologyOn_mono (n + 1) (U ∩ V)
    (A ⊓ B) (C ⊓ D) (inf_le_inf hAC hBD) _ _ _

private theorem supportPairConnectingFrom_mono (n : ℕ) (U V : Set X)
    (K A B C D : Compacts X) (hK : K ≤ A ⊔ B) (hAC : A ≤ C) (hBD : B ≤ D)
    (hAU : (A : Set X) ⊆ U) (hBV : (B : Set X) ⊆ V)
    (hCU : (C : Set X) ⊆ U) (hDV : (D : Set X) ⊆ V) :
    supportPairConnectingFrom n U V K C D (hK.trans (sup_le_sup hAC hBD)) hCU hDV =
      supportPairConnectingFrom n U V K A B hK hAU hBV := by
  ext α
  have h := LinearMap.congr_fun (relativeSupportMap_comp n K (A ⊔ B) (C ⊔ D)
    hK (sup_le_sup hAC hBD)) α
  change supportPairConnecting n U V C D hCU hDV
    (relativeSupportMap n K (C ⊔ D) _ α) = _
  rw [← h]
  exact supportPairConnecting_mono n U V A B C D hAC hBD hAU hBV hCU hDV _

private theorem supportPairConnectingFrom_independent (n : ℕ) (U V : Set X)
    (K A B C D : Compacts X) (hK : K ≤ A ⊔ B) (hK' : K ≤ C ⊔ D)
    (hAU : (A : Set X) ⊆ U) (hBV : (B : Set X) ⊆ V)
    (hCU : (C : Set X) ⊆ U) (hDV : (D : Set X) ⊆ V) :
    supportPairConnectingFrom n U V K A B hK hAU hBV =
      supportPairConnectingFrom n U V K C D hK' hCU hDV := by
  exact (supportPairConnectingFrom_mono n U V K A B (A ⊔ C) (B ⊔ D) hK
    le_sup_left le_sup_left hAU hBV (union_subset hAU hCU) (union_subset hBV hDV)).symm.trans
      (supportPairConnectingFrom_mono n U V K C D (A ⊔ C) (B ⊔ D) hK'
        le_sup_right le_sup_right hCU hDV (union_subset hAU hCU) (union_subset hBV hDV))

private def supportCoverPair (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) (K : Compacts X) :
    { p : Compacts X × Compacts X // (p.1 : Set X) ⊆ U ∧ (p.2 : Set X) ⊆ V ∧ K ≤ p.1 ⊔ p.2 } :=
  Classical.choice (by
    obtain ⟨A, B, hA, hB, hK⟩ := exists_compact_support_pair U V hU hV hUV K
    exact ⟨⟨(A, B), hA, hB, hK⟩⟩)

private def supportCoverConnectingAt (n : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) (K : Compacts X) :
    integralRelativeCohomology n (K : Set X)ᶜ →ₗ[ℤ]
      integralCompactlySupportedCohomology (n + 1) ↥(U ∩ V) :=
  let p := supportCoverPair U V hU hV hUV K
  supportPairConnectingFrom n U V K p.val.1 p.val.2 p.property.2.2 p.property.1 p.property.2.1

private theorem supportCoverConnectingAt_eq (n : ℕ) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (K A B : Compacts X) (hK : K ≤ A ⊔ B)
    (hA : (A : Set X) ⊆ U) (hB : (B : Set X) ⊆ V) :
    supportCoverConnectingAt n U V hU hV hUV K =
      supportPairConnectingFrom n U V K A B hK hA hB := by
  exact supportPairConnectingFrom_independent n U V K _ _ A B _ hK _ _ hA hB

private theorem supportCoverConnectingAt_mono (n : ℕ) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (K L : Compacts X) (hKL : K ≤ L)
    (α : integralRelativeCohomology n (K : Set X)ᶜ) :
    supportCoverConnectingAt n U V hU hV hUV L (relativeSupportMap n K L hKL α) =
      supportCoverConnectingAt n U V hU hV hUV K α := by
  obtain ⟨A, B, hA, hB, hL⟩ := exists_compact_support_pair U V hU hV hUV L
  rw [supportCoverConnectingAt_eq n U V hU hV hUV L A B hL hA hB,
    supportCoverConnectingAt_eq n U V hU hV hUV K A B (hKL.trans hL) hA hB]
  exact congrArg (supportPairConnecting n U V A B hA hB)
    (LinearMap.congr_fun (relativeSupportMap_comp n K L (A ⊔ B) hKL hL) α)

private def compactSupportCoverConnecting (n : ℕ)
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) :
    integralCompactlySupportedCohomology n X →ₗ[ℤ]
      integralCompactlySupportedCohomology (n + 1) ↥(U ∩ V) :=
  integralCompactlySupportedCohomologyDesc n (supportCoverConnectingAt n U V hU hV hUV)
    (supportCoverConnectingAt_mono n U V hU hV hUV)

private theorem compactSupportCoverConnecting_representative (n : ℕ)
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (A B : Compacts X) (hA : (A : Set X) ⊆ U) (hB : (B : Set X) ⊆ V)
    (α : integralRelativeCohomology n ((A ⊔ B : Compacts X) : Set X)ᶜ) :
    compactSupportCoverConnecting n U V hU hV hUV
        (integralRelativeToCompactlySupportedCohomology n (A ⊔ B) α) =
      integralRelativeToCompactlySupportedCohomologyOn (n + 1) (U ∩ V) (A ⊓ B)
        (fun _ hx => ⟨hA hx.1, hB hx.2⟩)
        (integralCohomologyWithSupportMayerVietorisConnecting n (A : Set X) (B : Set X)
          A.isCompact.isClosed B.isCompact.isClosed α) := by
  have h := integralCompactlySupportedCohomologyDesc_representative n
    (supportCoverConnectingAt n U V hU hV hUV)
    (supportCoverConnectingAt_mono n U V hU hV hUV) (A ⊔ B) α
  refine h.trans ?_
  rw [supportCoverConnectingAt_eq n U V hU hV hUV (A ⊔ B) A B le_rfl hA hB]
  simp only [supportPairConnectingFrom, relativeSupportMap_id, LinearMap.comp_id,
    supportPairConnecting, LinearMap.comp_apply]

private theorem supportPairConnecting_eq_zero_iff (n : ℕ) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V)
    (A B : Compacts X) (hA : (A : Set X) ⊆ U) (hB : (B : Set X) ⊆ V)
    (α : integralRelativeCohomology n ((A ⊔ B : Compacts X) : Set X)ᶜ) :
    supportPairConnecting n U V A B hA hB α = 0 ↔
      ∃ (C D : Compacts X) (hAC : A ≤ C) (hBD : B ≤ D),
        (C : Set X) ⊆ U ∧ (D : Set X) ⊆ V ∧
        integralCohomologyWithSupportMayerVietorisConnecting n (C : Set X) (D : Set X)
          C.isCompact.isClosed D.isCompact.isClosed
          (relativeSupportMap n (A ⊔ B) (C ⊔ D) (sup_le_sup hAC hBD) α) = 0 := by
  constructor
  · intro hα
    obtain ⟨L, hL, hABL, hzero⟩ :=
      (integralRelativeToCompactlySupportedCohomologyOn_eq_zero_iff (n + 1) (U ∩ V)
        (hU.inter hV) (A ⊓ B) (fun _ hx => ⟨hA hx.1, hB hx.2⟩) _).1 hα
    refine ⟨A ⊔ L, B ⊔ L, le_sup_left, le_sup_left,
      union_subset hA (fun _ hx => (hL hx).1),
      union_subset hB (fun _ hx => (hL hx).2), ?_⟩
    have hLC : L ≤ (A ⊔ L) ⊓ (B ⊔ L) := le_inf le_sup_right le_sup_right
    have hcomp := LinearMap.congr_fun
      (relativeSupportMap_comp (n + 1) (A ⊓ B) L ((A ⊔ L) ⊓ (B ⊔ L)) hABL hLC)
      (integralCohomologyWithSupportMayerVietorisConnecting n (A : Set X) (B : Set X)
        A.isCompact.isClosed B.isCompact.isClosed α)
    have hnat := LinearMap.congr_fun
      (integralCohomologyWithSupportMayerVietorisConnecting_natural n
        (A : Set X) (B : Set X) ((A ⊔ L : Compacts X) : Set X)
        ((B ⊔ L : Compacts X) : Set X) A.isCompact.isClosed B.isCompact.isClosed
        (A ⊔ L).isCompact.isClosed (B ⊔ L).isCompact.isClosed le_sup_left le_sup_left) α
    simp only [LinearMap.comp_apply] at hnat hcomp
    change relativeSupportMap (n + 1) (A ⊓ B) L hABL _ = 0 at hzero
    exact hnat.symm.trans (hcomp.symm.trans (by rw [hzero, map_zero]))
  · rintro ⟨C, D, hAC, hBD, hC, hD, hzero⟩
    rw [← supportPairConnecting_mono n U V A B C D hAC hBD hA hB hC hD α]
    simp only [supportPairConnecting, LinearMap.comp_apply, hzero, map_zero]

omit [T2Space X] in
private theorem support_pair_sum_representative_on (n : ℕ) (W : Set X) (A B : Compacts X)
    (hA : (A : Set X) ⊆ W) (hB : (B : Set X) ⊆ W)
    (a : integralRelativeCohomology n (A : Set X)ᶜ)
    (b : integralRelativeCohomology n (B : Set X)ᶜ) :
    integralRelativeToCompactlySupportedCohomologyOn n W A hA a +
        integralRelativeToCompactlySupportedCohomologyOn n W B hB b =
      integralRelativeToCompactlySupportedCohomologyOn n W (A ⊔ B) (union_subset hA hB)
        (relativeSupportMap n A (A ⊔ B) le_sup_left a +
          relativeSupportMap n B (A ⊔ B) le_sup_right b) := by
  rw [map_add]
  exact congrArg₂ (· + ·)
    (integralRelativeToCompactlySupportedCohomologyOn_mono n W A (A ⊔ B) le_sup_left
      hA (union_subset hA hB) a).symm
    (integralRelativeToCompactlySupportedCohomologyOn_mono n W B (A ⊔ B) le_sup_right
      hB (union_subset hA hB) b).symm

private theorem exists_compact_support_pair_in_union (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (K : Compacts X) (hKU : (K : Set X) ⊆ U ∪ V) :
    ∃ (A B : Compacts X), (A : Set X) ⊆ U ∧ (B : Set X) ⊆ V ∧ K ≤ A ⊔ B := by
  obtain ⟨A, B, hA, hB, hAU, hBV, hK⟩ := K.isCompact.binary_compact_cover hU hV hKU
  exact ⟨⟨A, hA⟩, ⟨B, hB⟩, hAU, hBV, by change (K : Set X) ⊆ A ∪ B; rw [hK]⟩

private theorem compact_support_inclusion_sum_zero_on_union (n : ℕ) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V)
    (γ : integralCompactlySupportedCohomology n ↥(U ∩ V)) :
    integralCompactlySupportedCohomologyPushforward n (ContinuousMap.inclusion (subset_union_left : U ⊆ U ∪ V))
        (_root_.Topology.IsOpenEmbedding.inclusion subset_union_left
          (hU.preimage continuous_subtype_val))
        (integralCompactlySupportedCohomologyPushforward n
          (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U))
          (_root_.Topology.IsOpenEmbedding.inclusion inter_subset_left
            ((hU.inter hV).preimage continuous_subtype_val)) γ) +
      integralCompactlySupportedCohomologyPushforward n (ContinuousMap.inclusion (subset_union_right : V ⊆ U ∪ V))
        (_root_.Topology.IsOpenEmbedding.inclusion subset_union_right
          (hV.preimage continuous_subtype_val))
        (-integralCompactlySupportedCohomologyPushforward n
          (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V))
          (_root_.Topology.IsOpenEmbedding.inclusion inter_subset_right
            ((hU.inter hV).preimage continuous_subtype_val)) γ) = 0 := by
  obtain ⟨K, hK, α, rfl⟩ := integralCompactlySupportedCohomologyOn_exists_representative n
    (U ∩ V) (hU.inter hV) γ
  have hleft := integralRelativeToCompactlySupportedCohomologyOn_inclusion n (U ∩ V) U
    inter_subset_left ((hU.inter hV).preimage continuous_subtype_val) K hK α
  have hright := integralRelativeToCompactlySupportedCohomologyOn_inclusion n (U ∩ V) V
    inter_subset_right ((hU.inter hV).preimage continuous_subtype_val) K hK α
  rw [hleft, hright, map_neg,
    integralRelativeToCompactlySupportedCohomologyOn_inclusion n U (U ∪ V) subset_union_left
      (hU.preimage continuous_subtype_val) K
      (hK.trans inter_subset_left) α,
    integralRelativeToCompactlySupportedCohomologyOn_inclusion n V (U ∪ V) subset_union_right
      (hV.preimage continuous_subtype_val) K
      (hK.trans inter_subset_right) α, add_neg_cancel]


end DifferentialGeometry.Topology

end

noncomputable section

open Set TopologicalSpace

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] [T2Space X]

private def unionIntersectionHomeomorph (U V : Set X) :
    ↥((Subtype.val : ↥(U ∪ V) → X) ⁻¹' U ∩
      (Subtype.val : ↥(U ∪ V) → X) ⁻¹' V) ≃ₜ ↥(U ∩ V) :=
  _root_.Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
    (show U ∩ V ⊆ Set.range (Subtype.val : ↥(U ∪ V) → X) from by
      rw [Subtype.range_coe]
      exact inter_subset_left.trans subset_union_left)

def integralCompactlySupportedMayerVietorisConnecting
    (n : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) :
    integralCompactlySupportedCohomology n ↥(U ∪ V) →ₗ[ℤ]
      integralCompactlySupportedCohomology (n + 1) ↥(U ∩ V) :=
  (integralCompactlySupportedCohomologyPushforward (n + 1)
      (↑(unionIntersectionHomeomorph U V) : C(_, _))
      (unionIntersectionHomeomorph U V).isOpenEmbedding).comp
    (compactSupportCoverConnecting n
      ((Subtype.val : ↥(U ∪ V) → X) ⁻¹' U)
      ((Subtype.val : ↥(U ∪ V) → X) ⁻¹' V)
      (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
      (by ext x; exact iff_of_true x.property (mem_univ x)))

private def compactPreimage (W : Set X) (K : Compacts X) (hKW : (K : Set X) ⊆ W) : Compacts W :=
  ⟨Subtype.val ⁻¹' (K : Set X),
    _root_.Topology.IsInducing.subtypeVal.isCompact_preimage' K.isCompact
      (by simpa only [Subtype.range_coe] using hKW)⟩

private theorem compact_support_preimage_pushforward
    (n : ℕ) (W S : Set X) (hSW : S ⊆ W) (K : Compacts X) (hKS : (K : Set X) ⊆ S)
    (α : integralRelativeCohomology n (K : Set X)ᶜ) :
    let KW := compactPreimage W K (hKS.trans hSW)
    let S' := (Subtype.val : W → X) ⁻¹' S
    let e : S' ≃ₜ S := _root_.Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
      (by simpa only [Subtype.range_coe] using hSW)
    integralCompactlySupportedCohomologyPushforward n (↑e : C(_, _)) e.isOpenEmbedding
      (integralRelativeToCompactlySupportedCohomologyOn n S' KW
        (fun _ hx => hKS hx)
        (integralRelativeCohomologyMap n (singularSubspaceInclusion W)
          (show MapsTo (singularSubspaceInclusion W) (KW : Set W)ᶜ (K : Set X)ᶜ from
            fun _ hx => hx) α)) =
    integralRelativeToCompactlySupportedCohomologyOn n S K hKS α := by
  dsimp only
  let KW := compactPreimage W K (hKS.trans hSW)
  let S' := (Subtype.val : W → X) ⁻¹' S
  let e : S' ≃ₜ S := _root_.Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
    (by simpa only [Subtype.range_coe] using hSW)
  let KN : Compacts S' := compactPreimage S' KW (fun _ hx => hKS hx)
  let KT : Compacts S := compactPreimage S K hKS
  let i := singularSubspaceInclusion W
  let j := singularSubspaceInclusion S'
  let k := singularSubspaceInclusion S
  let hi : MapsTo i (KW : Set W)ᶜ (K : Set X)ᶜ := fun _ hx => hx
  let hj : MapsTo j (KN : Set S')ᶜ (KW : Set W)ᶜ := fun _ hx => hx
  let hk : MapsTo k (KT : Set S)ᶜ (K : Set X)ᶜ := fun _ hx => hx
  let he : MapsTo (↑e : C(S', S)) (KN : Set S')ᶜ (KT : Set S)ᶜ := fun _ hx => hx
  have hcomp₁ := integralRelativeCohomologyMap_comp n j i hj hi
  have hcomp₂ := integralRelativeCohomologyMap_comp n (↑e : C(S', S)) k he hk
  have hcomp : integralRelativeCohomologyMap n j hj
      (integralRelativeCohomologyMap n i hi α) =
    integralRelativeCohomologyMap n (↑e : C(S', S)) he
      (integralRelativeCohomologyMap n k hk α) := by
    exact LinearMap.congr_fun (hcomp₁.symm.trans hcomp₂) α
  change integralCompactlySupportedCohomologyPushforward n (↑e : C(S', S)) e.isOpenEmbedding
    (integralRelativeToCompactlySupportedCohomology n KN
      (integralRelativeCohomologyMap n j hj (integralRelativeCohomologyMap n i hi α))) =
    integralRelativeToCompactlySupportedCohomology n KT (integralRelativeCohomologyMap n k hk α)
  rw [hcomp]
  have hmap : KN.map (↑e : C(S', S)) (↑e : C(S', S)).continuous = KT := by
    apply SetLike.coe_injective
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      change (e.symm x).val.val ∈ (K : Set X)
      have hv : (e.symm x).val.val = x.val := congrArg Subtype.val (e.apply_symm_apply x)
      rw [hv]
      exact hx
  have aux (L : Compacts S) (hL : KN.map (↑e : C(S', S)) (↑e : C(S', S)).continuous = L)
      (hρ : MapsTo (↑e : C(S', S)) (KN : Set S')ᶜ (L : Set S)ᶜ)
      (γ : integralRelativeCohomology n (L : Set S)ᶜ) :
      integralCompactlySupportedCohomologyPushforward n (↑e : C(S', S)) e.isOpenEmbedding
          (integralRelativeToCompactlySupportedCohomology n KN
            (integralRelativeCohomologyMap n (↑e : C(S', S)) hρ γ)) =
        integralRelativeToCompactlySupportedCohomology n L γ := by
    subst L
    exact integralCompactlySupportedCohomologyPushforward_relative n
      (↑e : C(S', S)) e.isOpenEmbedding KN γ
  exact aux KT hmap he _

private theorem compact_preimage_connecting_map
    (n : ℕ) (W : Set X) (A B : Compacts X)
    (hA : (A : Set X) ⊆ W) (hB : (B : Set X) ⊆ W)
    (α : integralRelativeCohomology n ((A ⊔ B : Compacts X) : Set X)ᶜ) :
    let AW := compactPreimage W A hA
    let BW := compactPreimage W B hB
    integralCohomologyWithSupportMayerVietorisConnecting n (AW : Set W) (BW : Set W)
        AW.isCompact.isClosed BW.isCompact.isClosed
        (integralRelativeCohomologyMap n (singularSubspaceInclusion W)
          (show MapsTo (singularSubspaceInclusion W)
              ((AW ⊔ BW : Compacts W) : Set W)ᶜ ((A ⊔ B : Compacts X) : Set X)ᶜ from
            fun _ hx => hx) α) =
      integralRelativeCohomologyMap (n + 1) (singularSubspaceInclusion W)
        (show MapsTo (singularSubspaceInclusion W)
            ((AW ⊓ BW : Compacts W) : Set W)ᶜ ((A ⊓ B : Compacts X) : Set X)ᶜ from
          fun _ hx => hx)
        (integralCohomologyWithSupportMayerVietorisConnecting n (A : Set X) (B : Set X)
          A.isCompact.isClosed B.isCompact.isClosed α) := by
  dsimp only
  exact (LinearMap.congr_fun
    (integralCohomologyWithSupportMayerVietorisConnecting_map n (singularSubspaceInclusion W)
      (compactPreimage W A hA : Set W) (compactPreimage W B hB : Set W)
      (A : Set X) (B : Set X)
      (compactPreimage W A hA).isCompact.isClosed (compactPreimage W B hB).isCompact.isClosed
      A.isCompact.isClosed B.isCompact.isClosed (fun _ hx => hx) (fun _ hx => hx)) α).symm

theorem integralCompactlySupportedMayerVietorisConnecting_representative
    (n : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (A B : Compacts X) (hA : (A : Set X) ⊆ U) (hB : (B : Set X) ⊆ V)
    (α : integralRelativeCohomology n ((A ⊔ B : Compacts X) : Set X)ᶜ) :
    integralCompactlySupportedMayerVietorisConnecting n U V hU hV
        (integralRelativeToCompactlySupportedCohomologyOn n (U ∪ V) (A ⊔ B)
          (union_subset_union hA hB) α) =
      integralRelativeToCompactlySupportedCohomologyOn (n + 1) (U ∩ V) (A ⊓ B)
        (fun _ hx => ⟨hA hx.1, hB hx.2⟩)
        (integralCohomologyWithSupportMayerVietorisConnecting n (A : Set X) (B : Set X)
          A.isCompact.isClosed B.isCompact.isClosed α) := by
  let W := ↥(U ∪ V)
  let i := singularSubspaceInclusion (U ∪ V)
  let UW : Set W := i ⁻¹' U
  let VW : Set W := i ⁻¹' V
  let AW := compactPreimage (U ∪ V) A (hA.trans subset_union_left)
  let BW := compactPreimage (U ∪ V) B (hB.trans subset_union_right)
  let hAW : (AW : Set W) ⊆ UW := fun _ hx => hA hx
  let hBW : (BW : Set W) ⊆ VW := fun _ hx => hB hx
  let hα : MapsTo i ((AW ⊔ BW : Compacts W) : Set W)ᶜ ((A ⊔ B : Compacts X) : Set X)ᶜ :=
    fun _ hx => hx
  let αW := integralRelativeCohomologyMap n i hα α
  let hUW : IsOpen UW := hU.preimage i.continuous
  let hVW : IsOpen VW := hV.preimage i.continuous
  let hW : UW ∪ VW = univ := by ext x; exact iff_of_true x.property (mem_univ x)
  let e := unionIntersectionHomeomorph U V
  have hrep : integralRelativeToCompactlySupportedCohomologyOn n (U ∪ V) (A ⊔ B)
        (union_subset_union hA hB) α =
      integralRelativeToCompactlySupportedCohomology n (AW ⊔ BW) αW := rfl
  rw [hrep]
  unfold integralCompactlySupportedMayerVietorisConnecting
  simp only [LinearMap.comp_apply]
  have hcover := compactSupportCoverConnecting_representative
    n UW VW hUW hVW hW AW BW hAW hBW αW
  erw [hcover]
  let β := integralCohomologyWithSupportMayerVietorisConnecting n (A : Set X) (B : Set X)
    A.isCompact.isClosed B.isCompact.isClosed α
  have hnat := compact_preimage_connecting_map n (U ∪ V) A B
    (hA.trans subset_union_left) (hB.trans subset_union_right) α
  erw [hnat]
  exact compact_support_preimage_pushforward (n + 1) (U ∪ V) (U ∩ V)
    (inter_subset_left.trans subset_union_left) (A ⊓ B)
    (fun _ hx => ⟨hA hx.1, hB hx.2⟩) β

end DifferentialGeometry.Topology

end

noncomputable section
open Set TopologicalSpace
universe u
namespace DifferentialGeometry.Topology
variable {X : Type u} [TopologicalSpace X] [T2Space X]

theorem integralCompactlySupportedCohomology_mayerVietoris_exact_middle
    (n : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (a : integralCompactlySupportedCohomology n U)
    (b : integralCompactlySupportedCohomology n V) :
    integralCompactlySupportedCohomologyPushforward n (ContinuousMap.inclusion (subset_union_left : U ⊆ U ∪ V))
        (_root_.Topology.IsOpenEmbedding.inclusion subset_union_left
          (hU.preimage continuous_subtype_val)) a +
      integralCompactlySupportedCohomologyPushforward n (ContinuousMap.inclusion (subset_union_right : V ⊆ U ∪ V))
        (_root_.Topology.IsOpenEmbedding.inclusion subset_union_right
          (hV.preimage continuous_subtype_val)) b = 0 ↔
    ∃ γ : integralCompactlySupportedCohomology n ↥(U ∩ V),
      integralCompactlySupportedCohomologyPushforward n
          (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U))
          (_root_.Topology.IsOpenEmbedding.inclusion inter_subset_left
            ((hU.inter hV).preimage continuous_subtype_val)) γ = a ∧
      -integralCompactlySupportedCohomologyPushforward n
          (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V))
          (_root_.Topology.IsOpenEmbedding.inclusion inter_subset_right
            ((hU.inter hV).preimage continuous_subtype_val)) γ = b := by
  constructor
  · intro hab
    obtain ⟨A, hA, α, rfl⟩ := integralCompactlySupportedCohomologyOn_exists_representative n U hU a
    obtain ⟨B, hB, β, rfl⟩ := integralCompactlySupportedCohomologyOn_exists_representative n V hV b
    rw [integralRelativeToCompactlySupportedCohomologyOn_inclusion n U (U ∪ V) subset_union_left
      (hU.preimage continuous_subtype_val) A hA α,
      integralRelativeToCompactlySupportedCohomologyOn_inclusion n V (U ∪ V) subset_union_right
      (hV.preimage continuous_subtype_val) B hB β,
      support_pair_sum_representative_on] at hab
    obtain ⟨L, hLUV, hABL, hzero⟩ :=
      (integralRelativeToCompactlySupportedCohomologyOn_eq_zero_iff n (U ∪ V)
        (hU.union hV) (A ⊔ B) _ _).1 hab
    obtain ⟨E, F, hE, hF, hL⟩ := exists_compact_support_pair_in_union U V hU hV L hLUV
    let C := A ⊔ E
    let D := B ⊔ F
    have hAC : A ≤ C := le_sup_left
    have hBD : B ≤ D := le_sup_left
    have hC : (C : Set X) ⊆ U := union_subset hA hE
    have hD : (D : Set X) ⊆ V := union_subset hB hF
    have hLCD : L ≤ C ⊔ D := hL.trans (sup_le_sup le_sup_right le_sup_right)
    have hmap_comp (P Q R : Compacts X) (hPQ : P ≤ Q) (hQR : Q ≤ R)
        (ξ : integralRelativeCohomology n (P : Set X)ᶜ) :
        relativeSupportMap n Q R hQR (relativeSupportMap n P Q hPQ ξ) =
          relativeSupportMap n P R (hPQ.trans hQR) ξ :=
      LinearMap.congr_fun (relativeSupportMap_comp n P Q R hPQ hQR) ξ
    have hs : relativeSupportMap n C (C ⊔ D) le_sup_left (relativeSupportMap n A C hAC α) +
        relativeSupportMap n D (C ⊔ D) le_sup_right (relativeSupportMap n B D hBD β) = 0 := by
      have hz := congrArg (relativeSupportMap n L (C ⊔ D) hLCD) hzero
      change relativeSupportMap n L (C ⊔ D) hLCD
        (relativeSupportMap n (A ⊔ B) L hABL _) = _ at hz
      simpa only [map_add, hmap_comp, map_zero] using hz
    obtain ⟨γ, hγC, hγD⟩ :=
      (integralCohomologyWithSupport_mayerVietoris_middle_exact n (C : Set X) (D : Set X)
        C.isCompact.isClosed D.isCompact.isClosed
        (relativeSupportMap n A C hAC α) (relativeSupportMap n B D hBD β)).1 hs
    refine ⟨integralRelativeToCompactlySupportedCohomologyOn n (U ∩ V) (C ⊓ D)
      (fun _ hx => ⟨hC hx.1, hD hx.2⟩) γ, ?_, ?_⟩
    · erw [integralRelativeToCompactlySupportedCohomologyOn_inclusion n (U ∩ V) U
        inter_subset_left ((hU.inter hV).preimage continuous_subtype_val)]
      rw [← integralRelativeToCompactlySupportedCohomologyOn_mono n U (C ⊓ D) C
        inf_le_left _ hC, hγC]
      exact integralRelativeToCompactlySupportedCohomologyOn_mono n U A C hAC hA hC α
    · erw [integralRelativeToCompactlySupportedCohomologyOn_inclusion n (U ∩ V) V
        inter_subset_right ((hU.inter hV).preimage continuous_subtype_val)]
      rw [← integralRelativeToCompactlySupportedCohomologyOn_mono n V (C ⊓ D) D
        inf_le_right _ hD, ← map_neg, hγD]
      exact integralRelativeToCompactlySupportedCohomologyOn_mono n V B D hBD hB hD β
  · rintro ⟨γ, hγU, hγV⟩
    rw [← hγU, ← hγV]
    exact compact_support_inclusion_sum_zero_on_union n U V hU hV γ

theorem integralCompactlySupportedCohomology_mayerVietoris_exact_union
    (n : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (x : integralCompactlySupportedCohomology n ↥(U ∪ V)) :
    integralCompactlySupportedMayerVietorisConnecting n U V hU hV x = 0 ↔
      ∃ a : integralCompactlySupportedCohomology n U,
        ∃ b : integralCompactlySupportedCohomology n V,
          integralCompactlySupportedCohomologyPushforward n (ContinuousMap.inclusion (subset_union_left : U ⊆ U ∪ V))
              (_root_.Topology.IsOpenEmbedding.inclusion subset_union_left
                (hU.preimage continuous_subtype_val)) a +
            integralCompactlySupportedCohomologyPushforward n (ContinuousMap.inclusion (subset_union_right : V ⊆ U ∪ V))
              (_root_.Topology.IsOpenEmbedding.inclusion subset_union_right
                (hV.preimage continuous_subtype_val)) b = x := by
  constructor
  · intro hx
    obtain ⟨K, hKUV, α, rfl⟩ := integralCompactlySupportedCohomologyOn_exists_representative n
      (U ∪ V) (hU.union hV) x
    obtain ⟨A, B, hA, hB, hK⟩ := exists_compact_support_pair_in_union U V hU hV K hKUV
    let α' := relativeSupportMap n K (A ⊔ B) hK α
    have hre : integralRelativeToCompactlySupportedCohomologyOn n (U ∪ V) (A ⊔ B)
        (union_subset_union hA hB) α' =
        integralRelativeToCompactlySupportedCohomologyOn n (U ∪ V) K hKUV α :=
      integralRelativeToCompactlySupportedCohomologyOn_mono n (U ∪ V) K (A ⊔ B) hK
        hKUV (union_subset_union hA hB) α
    rw [← hre, integralCompactlySupportedMayerVietorisConnecting_representative
      n U V hU hV A B hA hB α'] at hx
    obtain ⟨C, D, hAC, hBD, hC, hD, hzero⟩ :=
      (supportPairConnecting_eq_zero_iff n U V hU hV A B hA hB α').1 hx
    obtain ⟨a, b, hab⟩ :=
      (integralCohomologyWithSupport_mayerVietoris_exact_union n (C : Set X) (D : Set X)
        C.isCompact.isClosed D.isCompact.isClosed _).1 hzero
    refine ⟨integralRelativeToCompactlySupportedCohomologyOn n U C hC a,
      integralRelativeToCompactlySupportedCohomologyOn n V D hD b, ?_⟩
    rw [integralRelativeToCompactlySupportedCohomologyOn_inclusion n U (U ∪ V) subset_union_left
      (hU.preimage continuous_subtype_val) C hC a,
      integralRelativeToCompactlySupportedCohomologyOn_inclusion n V (U ∪ V) subset_union_right
      (hV.preimage continuous_subtype_val) D hD b,
      support_pair_sum_representative_on]
    exact (congrArg (integralRelativeToCompactlySupportedCohomologyOn n (U ∪ V) (C ⊔ D)
      (union_subset_union hC hD)) hab).trans
      ((integralRelativeToCompactlySupportedCohomologyOn_mono n (U ∪ V) (A ⊔ B) (C ⊔ D)
        (sup_le_sup hAC hBD) (union_subset_union hA hB) (union_subset_union hC hD) α').trans hre)
  · rintro ⟨a, b, rfl⟩
    obtain ⟨A, hA, α, rfl⟩ := integralCompactlySupportedCohomologyOn_exists_representative n U hU a
    obtain ⟨B, hB, β, rfl⟩ := integralCompactlySupportedCohomologyOn_exists_representative n V hV b
    rw [integralRelativeToCompactlySupportedCohomologyOn_inclusion n U (U ∪ V) subset_union_left
      (hU.preimage continuous_subtype_val) A hA α,
      integralRelativeToCompactlySupportedCohomologyOn_inclusion n V (U ∪ V) subset_union_right
      (hV.preimage continuous_subtype_val) B hB β,
      support_pair_sum_representative_on,
      integralCompactlySupportedMayerVietorisConnecting_representative n U V hU hV A B hA hB]
    have hzero := (integralCohomologyWithSupport_mayerVietoris_exact_union n (A : Set X) (B : Set X)
      A.isCompact.isClosed B.isCompact.isClosed _).2 ⟨α, β, rfl⟩
    simp only [relativeSupportMap]
    rw [hzero, map_zero]

theorem integralCompactlySupportedCohomology_mayerVietoris_exact_inter
    (n : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (x : integralCompactlySupportedCohomology (n + 1) ↥(U ∩ V)) :
    (integralCompactlySupportedCohomologyPushforward (n + 1)
        (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U))
        (_root_.Topology.IsOpenEmbedding.inclusion inter_subset_left
          ((hU.inter hV).preimage continuous_subtype_val)) x = 0 ∧
      integralCompactlySupportedCohomologyPushforward (n + 1)
        (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V))
        (_root_.Topology.IsOpenEmbedding.inclusion inter_subset_right
          ((hU.inter hV).preimage continuous_subtype_val)) x = 0) ↔
      ∃ y : integralCompactlySupportedCohomology n ↥(U ∪ V),
        integralCompactlySupportedMayerVietorisConnecting n U V hU hV y = x := by
  constructor
  · rintro ⟨hxU, hxV⟩
    obtain ⟨K, hK, α, rfl⟩ := integralCompactlySupportedCohomologyOn_exists_representative
      (n + 1) (U ∩ V) (hU.inter hV) x
    rw [integralRelativeToCompactlySupportedCohomologyOn_inclusion (n + 1) (U ∩ V) U
      inter_subset_left ((hU.inter hV).preimage continuous_subtype_val)] at hxU
    rw [integralRelativeToCompactlySupportedCohomologyOn_inclusion (n + 1) (U ∩ V) V
      inter_subset_right ((hU.inter hV).preimage continuous_subtype_val)] at hxV
    obtain ⟨A, hA, hKA, hαA⟩ :=
      (integralRelativeToCompactlySupportedCohomologyOn_eq_zero_iff (n + 1) U hU K
        (hK.trans inter_subset_left) α).1 hxU
    obtain ⟨B, hB, hKB, hαB⟩ :=
      (integralRelativeToCompactlySupportedCohomologyOn_eq_zero_iff (n + 1) V hV K
        (hK.trans inter_subset_right) α).1 hxV
    let β := relativeSupportMap (n + 1) K (A ⊓ B) (le_inf hKA hKB) α
    have hβA : relativeSupportMap (n + 1) (A ⊓ B) A inf_le_left β = 0 :=
      (LinearMap.congr_fun (relativeSupportMap_comp (n + 1) K (A ⊓ B) A
        (le_inf hKA hKB) inf_le_left) α).trans hαA
    have hβB : relativeSupportMap (n + 1) (A ⊓ B) B inf_le_right β = 0 :=
      (LinearMap.congr_fun (relativeSupportMap_comp (n + 1) K (A ⊓ B) B
        (le_inf hKA hKB) inf_le_right) α).trans hαB
    obtain ⟨γ, hγ⟩ :=
      (integralCohomologyWithSupport_mayerVietoris_exact_inter n (A : Set X) (B : Set X)
        A.isCompact.isClosed B.isCompact.isClosed β).1 ⟨hβA, hβB⟩
    refine ⟨integralRelativeToCompactlySupportedCohomologyOn n (U ∪ V) (A ⊔ B)
      (union_subset_union hA hB) γ, ?_⟩
    rw [integralCompactlySupportedMayerVietorisConnecting_representative
      n U V hU hV A B hA hB, hγ]
    exact integralRelativeToCompactlySupportedCohomologyOn_mono (n + 1) (U ∩ V)
      K (A ⊓ B) (le_inf hKA hKB) hK _ α
  · rintro ⟨y, rfl⟩
    obtain ⟨K, hKUV, α, rfl⟩ := integralCompactlySupportedCohomologyOn_exists_representative n
      (U ∪ V) (hU.union hV) y
    obtain ⟨A, B, hA, hB, hK⟩ := exists_compact_support_pair_in_union U V hU hV K hKUV
    rw [← integralRelativeToCompactlySupportedCohomologyOn_mono n (U ∪ V) K (A ⊔ B) hK
        hKUV (union_subset_union hA hB) α,
      integralCompactlySupportedMayerVietorisConnecting_representative
        n U V hU hV A B hA hB]
    have hzero := (integralCohomologyWithSupport_mayerVietoris_exact_inter n
      (A : Set X) (B : Set X) A.isCompact.isClosed B.isCompact.isClosed _).2
      ⟨relativeSupportMap n K (A ⊔ B) hK α, rfl⟩
    constructor
    · erw [integralRelativeToCompactlySupportedCohomologyOn_inclusion (n + 1) (U ∩ V) U
        inter_subset_left ((hU.inter hV).preimage continuous_subtype_val)]
      erw [← integralRelativeToCompactlySupportedCohomologyOn_mono (n + 1) U
        (A ⊓ B) A inf_le_left _ hA, hzero.1, map_zero]
    · erw [integralRelativeToCompactlySupportedCohomologyOn_inclusion (n + 1) (U ∩ V) V
        inter_subset_right ((hU.inter hV).preimage continuous_subtype_val)]
      erw [← integralRelativeToCompactlySupportedCohomologyOn_mono (n + 1) V
        (A ⊓ B) B inf_le_right _ hB, hzero.2, map_zero]

private abbrev intersectionPushforward (n : ℕ) (U V U' V' : Set X)
    (hUU' : U ⊆ U') (hVV' : V ⊆ V') (hU : IsOpen U) (hV : IsOpen V) :=
  integralCompactlySupportedCohomologyPushforward (n + 1)
    (ContinuousMap.inclusion (inter_subset_inter hUU' hVV'))
    (_root_.Topology.IsOpenEmbedding.inclusion (inter_subset_inter hUU' hVV')
      ((hU.inter hV).preimage continuous_subtype_val))

private abbrev unionPushforward (n : ℕ) (U V U' V' : Set X)
    (hUU' : U ⊆ U') (hVV' : V ⊆ V') (hU : IsOpen U) (hV : IsOpen V) :=
  integralCompactlySupportedCohomologyPushforward n
    (ContinuousMap.inclusion (union_subset_union hUU' hVV'))
    (_root_.Topology.IsOpenEmbedding.inclusion (union_subset_union hUU' hVV')
      ((hU.union hV).preimage continuous_subtype_val))

private theorem connecting_natural_representative
    (n : ℕ) (U V U' V' : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hU' : IsOpen U') (hV' : IsOpen V') (hUU' : U ⊆ U') (hVV' : V ⊆ V')
    (C D : Compacts X) (hC : (C : Set X) ⊆ U) (hD : (D : Set X) ⊆ V)
    (β : integralRelativeCohomology n ((C ⊔ D : Compacts X) : Set X)ᶜ) :
    intersectionPushforward n U V U' V' hUU' hVV' hU hV
      (integralCompactlySupportedMayerVietorisConnecting n U V hU hV
        (integralRelativeToCompactlySupportedCohomologyOn n (U ∪ V) (C ⊔ D)
          (union_subset_union hC hD) β)) =
      integralCompactlySupportedMayerVietorisConnecting n U' V' hU' hV'
        (unionPushforward n U V U' V' hUU' hVV' hU hV
          (integralRelativeToCompactlySupportedCohomologyOn n (U ∪ V) (C ⊔ D)
            (union_subset_union hC hD) β)) := by
  rw [integralCompactlySupportedMayerVietorisConnecting_representative n U V hU hV C D hC hD]
  have htarget := integralRelativeToCompactlySupportedCohomologyOn_inclusion (n + 1)
    (U ∩ V) (U' ∩ V') (inter_subset_inter hUU' hVV')
    ((hU.inter hV).preimage continuous_subtype_val) (C ⊓ D)
    (fun _ hx => ⟨hC hx.1, hD hx.2⟩)
    (integralCohomologyWithSupportMayerVietorisConnecting n (C : Set X) (D : Set X)
      C.isCompact.isClosed D.isCompact.isClosed β)
  erw [htarget]
  have hsource := integralRelativeToCompactlySupportedCohomologyOn_inclusion n
    (U ∪ V) (U' ∪ V') (union_subset_union hUU' hVV')
    ((hU.union hV).preimage continuous_subtype_val) (C ⊔ D) (union_subset_union hC hD) β
  erw [hsource]
  exact (integralCompactlySupportedMayerVietorisConnecting_representative n U' V' hU' hV'
    C D (hC.trans hUU') (hD.trans hVV') β).symm

theorem integralCompactlySupportedMayerVietorisConnecting_natural
    (n : ℕ) (U V U' V' : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hU' : IsOpen U') (hV' : IsOpen V') (hUU' : U ⊆ U') (hVV' : V ⊆ V') :
    (integralCompactlySupportedCohomologyPushforward (n + 1)
      (ContinuousMap.inclusion (inter_subset_inter hUU' hVV'))
      (_root_.Topology.IsOpenEmbedding.inclusion (inter_subset_inter hUU' hVV')
        ((hU.inter hV).preimage continuous_subtype_val))).comp
      (integralCompactlySupportedMayerVietorisConnecting n U V hU hV) =
      (integralCompactlySupportedMayerVietorisConnecting n U' V' hU' hV').comp
        (integralCompactlySupportedCohomologyPushforward n
          (ContinuousMap.inclusion (union_subset_union hUU' hVV'))
          (_root_.Topology.IsOpenEmbedding.inclusion (union_subset_union hUU' hVV')
            ((hU.union hV).preimage continuous_subtype_val))) := by
  ext x
  obtain ⟨K, hK, α, rfl⟩ := integralCompactlySupportedCohomologyOn_exists_representative n
    (U ∪ V) (hU.union hV) x
  obtain ⟨A, B, hAc, hBc, hA, hB, hAB⟩ := K.isCompact.binary_compact_cover hU hV hK
  let C : Compacts X := ⟨A, hAc⟩
  let D : Compacts X := ⟨B, hBc⟩
  have hKCD : K ≤ C ⊔ D := by change (K : Set X) ⊆ A ∪ B; rw [hAB]
  let β := integralRelativeCohomologyMap n (ContinuousMap.id X)
    (show MapsTo (ContinuousMap.id X) ((C ⊔ D : Compacts X) : Set X)ᶜ (K : Set X)ᶜ from
      compl_subset_compl.mpr hKCD) α
  have hre : integralRelativeToCompactlySupportedCohomologyOn n (U ∪ V) (C ⊔ D)
      (union_subset_union hA hB) β =
      integralRelativeToCompactlySupportedCohomologyOn n (U ∪ V) K hK α :=
    integralRelativeToCompactlySupportedCohomologyOn_mono n (U ∪ V) K (C ⊔ D)
      hKCD hK (union_subset_union hA hB) α
  rw [← hre]
  exact connecting_natural_representative n U V U' V' hU hV hU' hV' hUU' hVV' C D hA hB β


end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/MayerVietoris.lean ======
