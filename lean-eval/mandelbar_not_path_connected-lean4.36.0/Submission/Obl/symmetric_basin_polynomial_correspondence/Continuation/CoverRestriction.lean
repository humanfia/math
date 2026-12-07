import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.CompactChartCover

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Function Topology Metric
open scoped ContDiff Manifold

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

noncomputable section

/-- Removing a redundant intermediate subtype preserves the topology. -/
def nestedSubsetHomeomorph {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hVU : V ⊆ U) : (Subtype.val ⁻¹' V : Set U) ≃ₜ V where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, hVU x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The same simply connected chart domain, viewed inside a larger open set. -/
def PathCoverDomain.inside {X : Type*} [TopologicalSpace X]
    (D : PathCoverDomain X) (U : TopologicalSpace.Opens X) (hDU : D.carrier ⊆ U) :
    PathCoverDomain U where
  carrier := Subtype.val ⁻¹' D.carrier
  isOpen := D.isOpen.preimage continuous_subtype_val
  simplyConnected := (nestedSubsetHomeomorph hDU).toHomotopyEquiv.simplyConnectedSpace

/-- Chosen paths used to compare different local sheets. -/
def PathCoverDomain.chosenPath {X : Type*} [TopologicalSpace X]
    (D : PathCoverDomain X) (x y : D.carrier) : Path (x : X) (y : X) :=
  (PathConnectedSpace.somePath x y).map continuous_subtype_val

theorem PathCoverDomain.chosenPath_mem {X : Type*} [TopologicalSpace X]
    (D : PathCoverDomain X) (x y : D.carrier) (t : unitInterval) :
    D.chosenPath x y t ∈ D.carrier := (PathConnectedSpace.somePath x y t).property

theorem pathInSet_trans {X : Type*} [TopologicalSpace X] {U : Set X}
    {a b c : X} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (p : Path a b) (q : Path b c) (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U)
    (hpq : ∀ t, (p.trans q) t ∈ U) :
    pathInSet ha hc (p.trans q) hpq = (pathInSet ha hb p hp).trans (pathInSet hb hc q hq) := by
  ext t
  change (p.trans q) t = (((pathInSet ha hb p hp).trans (pathInSet hb hc q hq)) t).val
  rw [Path.trans_apply, Path.trans_apply]
  split <;> rfl

/-- A based path and a buffered chart specify a sheet in any larger domain
containing both the path and the chart. -/
def BufferedCoverDomain.restrictedChart {X : Type*} [TopologicalSpace X]
    (D : BufferedCoverDomain X) {a : X} (p : Path a D.center)
    (U : TopologicalSpace.Opens X) (ha : a ∈ U) (hDU : D.outer.carrier ⊆ U)
    (hpU : ∀ t, p t ∈ U) : PathCoverChart (⟨a, ha⟩ : U) where
  domain := D.outer.inside U hDU
  center := ⟨⟨D.center, hDU (D.inner_subset D.center_mem)⟩, D.inner_subset D.center_mem⟩
  path := Path.Homotopic.Quotient.mk
    (pathInSet ha (hDU (D.inner_subset D.center_mem)) p hpU)

/-- The path from the marked base point to a point in the chart. -/
def BufferedCoverDomain.basedPath {X : Type*} [TopologicalSpace X]
    (D : BufferedCoverDomain X) {a : X} (p : Path a D.center)
    (x : D.outer.carrier) : Path a (x : X) :=
  p.trans (D.outer.chosenPath ⟨D.center, D.inner_subset D.center_mem⟩ x)

theorem BufferedCoverDomain.basedPath_mem {X : Type*} [TopologicalSpace X]
    (D : BufferedCoverDomain X) {a : X} (p : Path a D.center)
    (x : D.outer.carrier) {U : Set X} (hDU : D.outer.carrier ⊆ U)
    (hpU : ∀ t, p t ∈ U) (t : unitInterval) : D.basedPath p x t ∈ U := by
  simp only [basedPath, Path.trans_apply]
  split
  · exact hpU _
  · exact hDU (D.outer.chosenPath_mem _ _ _)

/-- A restricted sheet is represented by the corresponding based path. -/
theorem BufferedCoverDomain.restrictedChart_insert_class
    {X : Type*} [TopologicalSpace X] (D : BufferedCoverDomain X)
    {a : X} (p : Path a D.center) (U : TopologicalSpace.Opens X)
    (ha : a ∈ U) (hDU : D.outer.carrier ⊆ U) (hpU : ∀ t, p t ∈ U)
    (x : D.outer.carrier) :
    ((D.restrictedChart p U ha hDU hpU).insert ⟨⟨x.val, hDU x.property⟩, x.property⟩).2 =
      Path.Homotopic.Quotient.mk (pathInSet ha (hDU x.property) (D.basedPath p x)
        (D.basedPath_mem p x hDU hpU)) := by
  let q := D.outer.chosenPath ⟨D.center, D.inner_subset D.center_mem⟩ x
  let hq : ∀ t, q t ∈ U := fun t => hDU (D.outer.chosenPath_mem _ _ t)
  let qi := pathInSet (hDU (D.inner_subset D.center_mem)) (hDU x.property) q hq
  have hqi : ∀ t, qi t ∈ (D.outer.inside U hDU).carrier :=
    fun t => D.outer.chosenPath_mem _ _ t
  change (Path.Homotopic.Quotient.mk
    (pathInSet ha (hDU (D.inner_subset D.center_mem)) p hpU)).trans
    ((D.outer.inside U hDU).path
      ⟨⟨D.center, hDU (D.inner_subset D.center_mem)⟩, D.inner_subset D.center_mem⟩
      ⟨⟨x.val, hDU x.property⟩, x.property⟩) = _
  rw [(D.outer.inside U hDU).path_eq_of_range qi hqi,
    ← Path.Homotopic.Quotient.mk_trans]
  congr 1
  exact (pathInSet_trans ha (hDU (D.inner_subset D.center_mem)) (hDU x.property)
    p q hpU hq _).symm

end

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
