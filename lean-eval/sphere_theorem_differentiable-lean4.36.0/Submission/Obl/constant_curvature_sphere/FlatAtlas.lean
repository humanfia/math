import Mathlib

open Bundle Set Filter Function TopologicalSpace Topology
open scoped Topology

namespace Submission.Obl.constant_curvature_sphere

/-- An atlas of fiber coordinates whose changes are locally constant in the base point.
No topology on the fibers is needed in this data. -/
structure FlatAtlas {B : Type*} [TopologicalSpace B] (V : Type*) (F : B → Type*) where
  baseSet : B → Set B
  open_baseSet : ∀ i, IsOpen (baseSet i)
  mem_baseSet : ∀ i, i ∈ baseSet i
  coord : ∀ (_i : B) (x : B), F x ≃ V
  change_constant : ∀ i j x, x ∈ baseSet i → x ∈ baseSet j → ∀ v : V,
    ∀ᶠ y in 𝓝 x, coord i y ((coord j y).symm v) = coord i x ((coord j x).symm v)

namespace FlatAtlas

variable {B V : Type*} [TopologicalSpace B] {F : B → Type*}
  (A : FlatAtlas V F)

section Discrete

variable [TopologicalSpace V] [DiscreteTopology V]
  [∀ b, TopologicalSpace (F b)] [∀ b, DiscreteTopology (F b)]

/-- The coordinate equivalences as pretrivializations. -/
def pretrivialization (i : B) : Pretrivialization V (π V F) where
  toFun p := (p.proj, A.coord i p.proj p.snd)
  invFun p := ⟨p.1, (A.coord i p.1).symm p.2⟩
  source := (π V F) ⁻¹' A.baseSet i
  target := A.baseSet i ×ˢ univ
  map_source' := fun p hp ↦ ⟨hp, trivial⟩
  map_target' := fun p hp ↦ hp.1
  left_inv' := by intro p hp; simp
  right_inv' := by intro p hp; simp
  open_target := (A.open_baseSet i).prod isOpen_univ
  baseSet := A.baseSet i
  open_baseSet := A.open_baseSet i
  source_eq := rfl
  target_eq := rfl
  proj_toFun := fun _ _ ↦ rfl

/-- The flat atlas defines a fiber bundle with discrete fibers, hence a covering space. -/
def prebundle : FiberPrebundle V F where
  pretrivializationAtlas := range A.pretrivialization
  pretrivializationAt := A.pretrivialization
  mem_base_pretrivializationAt := A.mem_baseSet
  pretrivialization_mem_atlas := fun x ↦ mem_range_self x
  continuous_trivChange := by
    rintro e ⟨i, rfl⟩ e' ⟨j, rfl⟩ q ⟨hqj, hqi⟩
    change q.1 ∈ A.baseSet i at hqi
    have hbase := A.change_constant i j q.1 hqi hqj.1 q.2
    have h₁ : ∀ᶠ r : B × V in 𝓝 q,
        A.coord i r.1 ((A.coord j r.1).symm q.2) = A.coord i q.1 ((A.coord j q.1).symm q.2) :=
      continuous_fst.continuousAt.tendsto.eventually hbase
    have h₂ : ∀ᶠ r : B × V in 𝓝 q, r.2 = q.2 :=
      continuous_snd.continuousAt.preimage_mem_nhds ((isOpen_discrete {q.2}).mem_nhds rfl)
    have he : (fun r : B × V ↦ A.coord i r.1 ((A.coord j r.1).symm r.2)) =ᶠ[𝓝 q]
        fun _ ↦ A.coord i q.1 ((A.coord j q.1).symm q.2) := by
      filter_upwards [h₁, h₂] with r hr₁ hr₂
      rwa [hr₂]
    exact (continuousAt_fst.prodMk he.continuousAt).continuousWithinAt
  totalSpaceMk_isInducing := by
    intro b
    have h : IsInducing (fun v : F b ↦ A.coord b b v) :=
      (A.coord b b).toHomeomorphOfDiscrete.isInducing
    exact h.of_comp (f := A.pretrivialization b ∘ TotalSpace.mk b)
      continuous_of_discreteTopology continuous_snd

end Discrete

/-- A flat atlas over a simply connected base has a global section through each prescribed
fiber value. In each chart the resulting section has locally constant coordinates. -/
theorem exists_section [SimplyConnectedSpace B] [LocallyPathConnectedSpace B]
    (x₀ : B) (v₀ : F x₀) :
    ∃ s : ∀ x, F x, s x₀ = v₀ ∧
      ∀ x, ∃ v : V, ∀ᶠ y in 𝓝 x, s y = (A.coord x y).symm v := by
  let : TopologicalSpace V := ⊥
  let : ∀ x, TopologicalSpace (F x) := fun _ ↦ ⊥
  have : DiscreteTopology V := ⟨rfl⟩
  have : ∀ x, DiscreteTopology (F x) := fun _ ↦ ⟨rfl⟩
  let P := A.prebundle
  let : TopologicalSpace (TotalSpace V F) := P.totalSpaceTopology
  let : FiberBundle V F := P.toFiberBundle
  have hcover : IsCoveringMap (π V F) := FiberBundle.isCoveringMap
  obtain ⟨σ, ⟨hσ₀, hσ⟩, -⟩ :=
    hcover.existsUnique_continuousMap_lifts (ContinuousMap.id B) x₀ ⟨x₀, v₀⟩ rfl
  have hb (x : B) : (σ x).proj = x := congr_fun hσ x
  let s : ∀ x, F x := fun x ↦ hb x ▸ (σ x).snd
  have hrepack (z : TotalSpace V F) (y : B) (h : z.proj = y) :
      (⟨y, h ▸ z.snd⟩ : TotalSpace V F) = z := by
    cases h
    rfl
  have hs (x : B) : (⟨x, s x⟩ : TotalSpace V F) = σ x := hrepack (σ x) x (hb x)
  refine ⟨s, ?_, ?_⟩
  · exact eq_of_heq (TotalSpace.ext_iff.mp ((hs x₀).trans hσ₀)).2
  · intro x
    let t := P.trivializationOfMemPretrivializationAtlas (show A.pretrivialization x ∈
      P.pretrivializationAtlas from mem_range_self x)
    have hxt : σ x ∈ t.source := by
      change (σ x).proj ∈ A.baseSet x
      rw [hb]
      exact A.mem_baseSet x
    have hc : ContinuousAt (fun y ↦ (t (σ y)).2) x :=
      continuous_snd.continuousAt.comp
        ((t.toOpenPartialHomeomorph.continuousAt hxt).comp σ.continuous.continuousAt)
    have he : ∀ᶠ y in 𝓝 x, (t (σ y)).2 = (t (σ x)).2 :=
      hc.preimage_mem_nhds ((isOpen_discrete {(t (σ x)).2}).mem_nhds rfl)
    refine ⟨(t (σ x)).2, ?_⟩
    filter_upwards [he] with y hy
    apply (A.coord x y).injective
    rw [Equiv.apply_symm_apply]
    change (t ⟨y, s y⟩).2 = (t (σ x)).2
    rwa [hs]

end FlatAtlas

end Submission.Obl.constant_curvature_sphere
