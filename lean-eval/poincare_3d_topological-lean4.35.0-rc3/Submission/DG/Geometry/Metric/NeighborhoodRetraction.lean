-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Retraction/FiniteCover.lean, DifferentialGeometry/Geometry/Metric/NeighborhoodRetraction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Compactness.Compact
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Submission.DG.Geometry.Metric.LocalCollapse

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Retraction/FiniteCover.lean ======
section










noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_smooth_neighborhood_retraction_of_local {S : Set F} (hS : IsCompact S)
    {ι : Type*} (Φ : ι → F → F) (V : ι → Set F)
    (hΦ : ∀ i, ContDiff ℝ ∞ (Φ i)) (hfix : ∀ i q, q ∈ S → Φ i q = q)
    (hV : ∀ i, IsOpen (V i)) (hmap : ∀ i, MapsTo (Φ i) (V i) S)
    (hcover : S ⊆ ⋃ i, V i) :
    ∃ (R : F → F) (U : Set F), ContDiff ℝ ∞ R ∧ IsOpen U ∧ S ⊆ U ∧
      MapsTo R U S ∧ ∀ q ∈ S, R q = q := by
  classical
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover V hV hcover
  let C (l : List ι) : F → F := l.foldr (fun i f => Φ i ∘ f) id
  have hC (l : List ι) : ContDiff ℝ ∞ (C l) ∧ (∀ q ∈ S, C l q = q) ∧
      ∀ q ∈ S, (∃ i ∈ l, q ∈ V i) → ∀ᶠ z in 𝓝 q, C l z ∈ S := by
    induction l with
    | nil =>
      refine ⟨contDiff_id, fun _ _ => rfl, ?_⟩
      rintro q hq ⟨i, hi, _⟩
      simp at hi
    | cons a l ih =>
      refine ⟨(hΦ a).comp ih.1, ?_, ?_⟩
      · intro q hq
        change Φ a (C l q) = q
        rw [ih.2.1 q hq, hfix a q hq]
      · rintro q hq ⟨i, hi, hqi⟩
        rcases List.mem_cons.mp hi with hia | hi
        · subst i
          have hcollapse : ∀ᶠ z in 𝓝 q, Φ a z ∈ S := by
            filter_upwards [(hV a).mem_nhds hqi] with z hz
            exact hmap a hz
          have hc : Tendsto (C l) (𝓝 q) (𝓝 q) := by
            have hct := ih.1.continuous.continuousAt (x := q)
            change Tendsto (C l) (𝓝 q) (𝓝 (C l q)) at hct
            rwa [ih.2.1 q hq] at hct
          exact hc.eventually hcollapse
        · filter_upwards [ih.2.2 q hq ⟨i, hi, hqi⟩] with z hz
          change Φ a (C l z) ∈ S
          rw [hfix a (C l z) hz]
          exact hz
  let R := C t.toList
  let U := interior (R ⁻¹' S)
  refine ⟨R, U, (hC _).1, isOpen_interior, ?_, fun _ hy => (interior_subset (s := R ⁻¹' S)) hy,
    (hC _).2.1⟩
  intro q hq
  obtain ⟨i, hit, hqi⟩ := mem_iUnion₂.mp (ht hq)
  exact mem_interior_iff_mem_nhds.mpr ((hC _).2.2 q hq
    ⟨i, Finset.mem_toList.mpr hit, hqi⟩)

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Retraction/FiniteCover.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/NeighborhoodRetraction.lean ======
section











noncomputable section

open Set Filter Function Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry

section Boundaryless

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [Nonempty M]



theorem exists_smooth_neighborhood_retraction {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) ∞ e) (hemb : _root_.Topology.IsEmbedding e)
    (hi : ∀ p, Injective (mfderiv I 𝓘(ℝ, F) e p)) :
    ∃ (r : F → M) (U : Set F), IsOpen U ∧ range e ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, F) I ∞ r U ∧ ∀ p, r (e p) = p := by
  classical
  choose Φ V hΦ hfix hV hpV hmap using
    (fun p => exists_smooth_local_collapse he hemb p (hi p))
  have hcover : range e ⊆ ⋃ p, V p := by
    rintro _ ⟨p, rfl⟩
    exact mem_iUnion.mpr ⟨p, hpV p⟩
  have hS : IsCompact (range e) := isCompact_range he.continuous
  obtain ⟨R, U, hR, hU, hSU, hRU, hRfix⟩ :=
    DifferentialGeometry.Analysis.exists_smooth_neighborhood_retraction_of_local hS Φ V hΦ
      (fun i q ⟨p, hp⟩ => hp ▸ hfix i p) hV hmap hcover
  let r : F → M := fun z => if h : R z ∈ range e then Classical.choose h else Classical.arbitrary M
  have her (z : F) (hz : z ∈ U) : e (r z) = R z := by
    dsimp only [r]
    rw [dite_eq_left (hRU hz)]
    exact Classical.choose_spec (hRU hz)
  have hleft (p : M) : r (e p) = p := hemb.injective
    ((her (e p) (hSU (mem_range_self p))).trans (hRfix (e p) (mem_range_self p)))
  refine ⟨r, U, hU, hSU, ?_, hleft⟩
  intro z hz
  obtain ⟨r₀, W, hW, hpW, hr₀, hleft₀⟩ :=
    exists_local_retraction_of_embedding he hemb (r z) (hi (r z))
  have hRz : R z ∈ W := by rwa [her z hz] at hpW
  have hloc : r =ᶠ[𝓝 z] (r₀ ∘ R) := by
    filter_upwards [hU.mem_nhds hz, hR.continuous.continuousAt (hW.mem_nhds hRz)] with y hy hRy
    dsimp only [Function.comp_apply]
    rw [← her y hy]
    exact (hleft₀ (r y) (by rwa [her y hy])).symm
  have hsm : ContMDiffAt 𝓘(ℝ, F) I ∞ (r₀ ∘ R) z :=
    ((hr₀ (R z) hRz).contMDiffAt (hW.mem_nhds hRz)).comp z hR.contMDiff.contMDiffAt
  exact (hsm.congr_of_eventuallyEq hloc).contMDiffWithinAt

end Boundaryless

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [Nonempty M]

omit [Nonempty M] in
theorem exists_compact_smooth_embedding [T2Space M] :
    ∃ (n : ℕ) (e : M → EuclideanSpace ℝ (Fin n)),
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e ∧
      _root_.Topology.IsClosedEmbedding e ∧
      ∀ p, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e p) :=
  exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E)) (M := M)



theorem exists_compact_embedding_and_retraction [T2Space M] :
    ∃ (n : ℕ) (e : M → EuclideanSpace ℝ (Fin n))
      (r : EuclideanSpace ℝ (Fin n) → M) (U : Set (EuclideanSpace ℝ (Fin n))),
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e ∧
      _root_.Topology.IsClosedEmbedding e ∧
      (∀ p, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e p)) ∧
      IsOpen U ∧ range e ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ r U ∧
      ∀ p, r (e p) = p := by
  obtain ⟨n, e, he, hemb, hi⟩ := exists_compact_smooth_embedding (E := E) (M := M)
  obtain ⟨r, U, hU, heU, hr, hleft⟩ := exists_smooth_neighborhood_retraction he hemb.isEmbedding hi
  exact ⟨n, e, r, U, he, hemb, hi, hU, heU, hr, hleft⟩

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/NeighborhoodRetraction.lean ======
