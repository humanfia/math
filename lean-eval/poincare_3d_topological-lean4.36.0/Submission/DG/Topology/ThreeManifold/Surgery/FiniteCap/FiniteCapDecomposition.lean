-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/ClopenDecomposition.lean, DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/FiniteCapDecomposition.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.Diffeomorph
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapSelectedManifolds

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/ClopenDecomposition.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable [TopologicalSpace M] [ChartedSpace H M]

def clopenSumDiffeomorph (U : Opens M) (hU : IsClosed (U : Set M)) :
    Diffeomorph I I (U ⊕ (⟨(U : Set M)ᶜ, hU.isOpen_compl⟩ : Opens M)) M ∞ := by
  classical
  let V : Opens M := ⟨(U : Set M)ᶜ, hU.isOpen_compl⟩
  let e : U ⊕ V ≃ M := Equiv.Set.sumCompl (U : Set M)
  refine { toEquiv := e, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · exact (contMDiff_subtype_val (U := U)).sumElim (contMDiff_subtype_val (U := V))
  · intro x
    by_cases hx : x ∈ U
    · have he : (fun y : U => e.symm y.val) = (Sum.inl : U → U ⊕ V) := by
        funext y
        exact Equiv.Set.sumCompl_symm_apply y
      have h : ContMDiffAt I I ∞ (fun y : U => e.symm y.val) ⟨x, hx⟩ := by
        rw [he]
        exact ContMDiff.inl.contMDiffAt
      exact (contMDiffAt_subtype_iff (I := I) (I' := I) (U := U) (f := e.symm) (x := ⟨x, hx⟩)).mp h
    · have he : (fun y : V => e.symm y.val) = (Sum.inr : V → U ⊕ V) := by
        funext y
        exact Equiv.Set.sumCompl_symm_apply_compl y
      have h : ContMDiffAt I I ∞ (fun y : V => e.symm y.val) ⟨x, hx⟩ := by
        rw [he]
        exact ContMDiff.inr.contMDiffAt
      exact (contMDiffAt_subtype_iff (I := I) (I' := I) (U := V) (f := e.symm) (x := ⟨x, hx⟩)).mp h

theorem clopenSumDiffeomorph_inl (U : Opens M) (hU : IsClosed (U : Set M)) (p : U) :
    clopenSumDiffeomorph I U hU (Sum.inl p) = p.val := rfl

theorem clopenSumDiffeomorph_inr (U : Opens M) (hU : IsClosed (U : Set M))
    (p : (⟨(U : Set M)ᶜ, hU.isOpen_compl⟩ : Opens M)) :
    clopenSumDiffeomorph I U hU (Sum.inr p) = p.val := rfl
end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/ClopenDecomposition.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/FiniteCapDecomposition.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
private abbrev DecompositionE3 := EuclideanSpace ℝ (Fin 3)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ} {L : ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
local notation "DecompQ" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj

def finiteCapSelectedDiffeomorph (R : Set (ConnectedComponents (cutCore f))) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    let : ChartedSpace DecompositionE3 DecompQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    Diffeomorph (𝓡 3) (𝓡 3)
      (finiteCapRetained hL hδ f hf hdisj R ⊕ finiteCapDiscarded hL hδ f hf hdisj R) DecompQ ∞ := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let : ChartedSpace DecompositionE3 DecompQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  exact DifferentialGeometry.Topology.Manifold.clopenSumDiffeomorph (𝓡 3)
    (finiteCapRetained hL hδ f hf hdisj R)
    (isClopen_finiteCapRetained_discarded hL hδ f hf hdisj R).1.isClosed

theorem finiteCapSelectedDiffeomorph_inl (R : Set (ConnectedComponents (cutCore f))) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    ∀ p : finiteCapRetained hL hδ f hf hdisj R,
      finiteCapSelectedDiffeomorph I hdim hL hδ f hf hdisj R (Sum.inl p) = p.val := by
  dsimp only
  intro p
  rfl

theorem finiteCapSelectedDiffeomorph_inr (R : Set (ConnectedComponents (cutCore f))) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    ∀ p : finiteCapDiscarded hL hδ f hf hdisj R,
      finiteCapSelectedDiffeomorph I hdim hL hδ f hf hdisj R (Sum.inr p) = p.val := by
  dsimp only
  intro p
  rfl

theorem finiteCapSelectedDiffeomorph_symm_retained (R : Set (ConnectedComponents (cutCore f)))
    : let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
      let : ChartedSpace DecompositionE3 DecompQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
      ∀ (q : DecompQ) (hq : finiteCapComponentLabel hL hδ f hf hdisj q ∈ R),
    (finiteCapSelectedDiffeomorph I hdim hL hδ f hf hdisj R).symm q = Sum.inl ⟨q, hq⟩ := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let : ChartedSpace DecompositionE3 DecompQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  dsimp only
  intro q hq
  apply (finiteCapSelectedDiffeomorph I hdim hL hδ f hf hdisj R).injective
  exact (finiteCapSelectedDiffeomorph I hdim hL hδ f hf hdisj R).apply_symm_apply q

theorem finiteCapSelectedDiffeomorph_symm_discarded (R : Set (ConnectedComponents (cutCore f)))
    : let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
      let : ChartedSpace DecompositionE3 DecompQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
      ∀ (q : DecompQ) (hq : finiteCapComponentLabel hL hδ f hf hdisj q ∉ R),
    (finiteCapSelectedDiffeomorph I hdim hL hδ f hf hdisj R).symm q = Sum.inr ⟨q, hq⟩ := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let : ChartedSpace DecompositionE3 DecompQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  dsimp only
  intro q hq
  apply (finiteCapSelectedDiffeomorph I hdim hL hδ f hf hdisj R).injective
  exact (finiteCapSelectedDiffeomorph I hdim hL hδ f hf hdisj R).apply_symm_apply q
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/FiniteCapDecomposition.lean ======
