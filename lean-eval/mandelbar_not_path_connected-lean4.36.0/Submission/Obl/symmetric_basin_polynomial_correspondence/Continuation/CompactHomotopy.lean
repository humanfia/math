import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.SurfaceExhaustion

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Function Topology Metric
open scoped ContDiff Manifold

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

noncomputable section

/-- Regard a path as taking values in a set containing its range. -/
def pathInSet {X : Type*} [TopologicalSpace X] {U : Set X}
    {a b : X} (ha : a ∈ U) (hb : b ∈ U) (p : Path a b)
    (hp : ∀ t, p t ∈ U) : Path (⟨a, ha⟩ : U) ⟨b, hb⟩ where
  toFun t := ⟨p t, hp t⟩
  continuous_toFun := p.continuous.subtype_mk hp
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

theorem pathInSet_val {X : Type*} [TopologicalSpace X] {U : Set X}
    {a b : X} (ha : a ∈ U) (hb : b ∈ U) (p : Path a b) (hp : ∀ t, p t ∈ U)
    (t : unitInterval) : (pathInSet ha hb p hp t).val = p t := rfl

/-- A homotopy whose image lies in a set is already a homotopy in that set. -/
def homotopyInSet {X : Type*} [TopologicalSpace X] {U : Set X}
    {a b : X} (ha : a ∈ U) (hb : b ∈ U) {p q : Path a b}
    (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U) (H : p.Homotopy q)
    (hH : ∀ t, H t ∈ U) :
    (pathInSet ha hb p hp).Homotopy (pathInSet ha hb q hq) where
  toFun t := ⟨H t, hH t⟩
  continuous_toFun := H.continuous.subtype_mk hH
  map_zero_left t := Subtype.ext (H.map_zero_left t)
  map_one_left t := Subtype.ext (H.map_one_left t)
  prop' t x hx := Subtype.ext (H.prop' t x hx)

/-- A particular homotopy has compact support in the target. -/
theorem exists_compact_homotopy_range {X : Type*} [TopologicalSpace X]
    {a b : X} {p q : Path a b} (h : p.Homotopic q) :
    ∃ K : Set X, IsCompact K ∧ range p ⊆ K ∧ range q ⊆ K ∧
      ∀ U : Set X, K ⊆ U → ∀ (ha : a ∈ U) (hb : b ∈ U)
        (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U),
        (pathInSet ha hb p hp).Homotopic (pathInSet ha hb q hq) := by
  obtain ⟨H⟩ := h
  refine ⟨range H, isCompact_range H.continuous, ?_, ?_, ?_⟩
  · rintro x ⟨t, rfl⟩
    exact ⟨(0, t), H.map_zero_left t⟩
  · rintro x ⟨t, rfl⟩
    exact ⟨(1, t), H.map_one_left t⟩
  · intro U hU ha hb hp hq
    exact ⟨homotopyInSet ha hb hp hq H (fun t => hU (mem_range_self t))⟩

/-- Homotopic paths become homotopic in some sufficiently large stage of a
compact exhaustion. The stage controls the entire homotopy, not just the paths. -/
theorem SurfaceDomainExhaustion.eventually_homotopic {X : Type*} [TopologicalSpace X]
    {a x y : X} (D : SurfaceDomainExhaustion X a) {p q : Path x y}
    (h : p.Homotopic q) : ∃ n, ∀ m, n ≤ m →
      ∃ (hx : x ∈ D.domain m) (hy : y ∈ D.domain m)
        (hp : ∀ t, p t ∈ D.domain m) (hq : ∀ t, q t ∈ D.domain m),
        (pathInSet hx hy p hp).Homotopic (pathInSet hx hy q hq) := by
  obtain ⟨K, hK, hpK, hqK, hH⟩ := exists_compact_homotopy_range h
  obtain ⟨n, hn⟩ := D.exists_stage hK
  refine ⟨n, fun m hnm => ?_⟩
  have hKm : K ⊆ D.domain m := hn.trans (D.monotone hnm)
  have hp : ∀ t, p t ∈ D.domain m := fun t => hKm (hpK (mem_range_self t))
  have hq : ∀ t, q t ∈ D.domain m := fun t => hKm (hqK (mem_range_self t))
  have hx : x ∈ D.domain m := p.source ▸ hp 0
  have hy : y ∈ D.domain m := p.target ▸ hp 1
  exact ⟨hx, hy, hp, hq, hH _ hKm hx hy hp hq⟩

/-- On a simply connected surface, each pair of paths agrees in all large
enough stages. Finite gluing later makes this uniform over compact overlaps. -/
theorem SurfaceDomainExhaustion.eventually_paths_agree {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] {a x y : X} (D : SurfaceDomainExhaustion X a)
    (p q : Path x y) : ∃ n, ∀ m, n ≤ m →
      ∃ (hx : x ∈ D.domain m) (hy : y ∈ D.domain m)
        (hp : ∀ t, p t ∈ D.domain m) (hq : ∀ t, q t ∈ D.domain m),
        (pathInSet hx hy p hp).Homotopic (pathInSet hx hy q hq) :=
  D.eventually_homotopic (SimplyConnectedSpace.paths_homotopic p q)

end

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
