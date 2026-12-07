import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.CoverRestriction

open Set Filter Function Topology Metric
open scoped ContDiff Manifold

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

noncomputable section

/-- A homotopy contained in the ambient open set identifies two restricted
sheets at its endpoint. -/
theorem restrictedCharts_eq_of_homotopy {X : Type*} [TopologicalSpace X]
    (D E : BufferedCoverDomain X) {a : X} (p : Path a D.center) (q : Path a E.center)
    (U : TopologicalSpace.Opens X) (ha : a ∈ U)
    (hDU : D.outer.carrier ⊆ U) (hEU : E.outer.carrier ⊆ U)
    (hpU : ∀ t, p t ∈ U) (hqU : ∀ t, q t ∈ U)
    {x : X} (hxD : x ∈ D.outer.carrier) (hxE : x ∈ E.outer.carrier)
    (H : (D.basedPath p ⟨x, hxD⟩).Homotopy (E.basedPath q ⟨x, hxE⟩))
    (hH : ∀ t, H t ∈ U) :
    (D.restrictedChart p U ha hDU hpU).insert ⟨⟨x, hDU hxD⟩, hxD⟩ =
      (E.restrictedChart q U ha hEU hqU).insert ⟨⟨x, hEU hxE⟩, hxE⟩ := by
  apply @Sigma.ext U (fun t => PathClass (⟨a, ha⟩ : U) t)
    ((D.restrictedChart p U ha hDU hpU).insert ⟨⟨x, hDU hxD⟩, hxD⟩)
    ((E.restrictedChart q U ha hEU hqU).insert ⟨⟨x, hEU hxE⟩, hxE⟩) rfl
  apply heq_of_eq
  rw [D.restrictedChart_insert_class p U ha hDU hpU ⟨x, hxD⟩,
    E.restrictedChart_insert_class q U ha hEU hqU ⟨x, hxE⟩]
  apply Path.Homotopic.Quotient.eq.mpr
  exact ⟨homotopyInSet ha (hDU hxD) _ _ H hH⟩

/-- Once two restricted sheets agree at one point of a connected overlap,
covering uniqueness makes them agree throughout that overlap. -/
theorem restrictedCharts_eq_on_domain {X : Type*} [TopologicalSpace X]
    (D E : BufferedCoverDomain X) {a : X} (p : Path a D.center) (q : Path a E.center)
    (U : TopologicalSpace.Opens X) (ha : a ∈ U)
    (hDU : D.outer.carrier ⊆ U) (hEU : E.outer.carrier ⊆ U)
    (hpU : ∀ t, p t ∈ U) (hqU : ∀ t, q t ∈ U)
    (W : PathCoverDomain X) (hWD : W.carrier ⊆ D.outer.carrier)
    (hWE : W.carrier ⊆ E.outer.carrier) (x : W.carrier)
    (he : (D.restrictedChart p U ha hDU hpU).insert
      ⟨⟨x.val, hDU (hWD x.property)⟩, hWD x.property⟩ =
      (E.restrictedChart q U ha hEU hqU).insert
      ⟨⟨x.val, hEU (hWE x.property)⟩, hWE x.property⟩) :
    ∀ y : W.carrier, (D.restrictedChart p U ha hDU hpU).insert
      ⟨⟨y.val, hDU (hWD y.property)⟩, hWD y.property⟩ =
      (E.restrictedChart q U ha hEU hqU).insert
      ⟨⟨y.val, hEU (hWE y.property)⟩, hWE y.property⟩ := by
  let Wi := W.inside U (hWD.trans hDU)
  have hc : IsPathConnected Wi.carrier := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have hWD' : Wi.carrier ⊆ (D.outer.inside U hDU).carrier := fun _ hz => hWD hz
  have hWE' : Wi.carrier ⊆ (E.outer.inside U hEU).carrier := fun _ hz => hWE hz
  have hh := (D.restrictedChart p U ha hDU hpU).eq_on_overlap
    (E.restrictedChart q U ha hEU hqU) hc hWD' hWE'
    (x := ⟨x.val, hDU (hWD x.property)⟩) x.property he
  intro y
  exact hh ⟨y.val, hDU (hWD y.property)⟩ y.property

/-- On a simply connected surface, agreement on the whole compact overlap
of two buffered charts is witnessed by finitely many compact homotopies. -/
theorem exists_compact_sheet_agreement {X : Type*} [TopologicalSpace X]
    [T2Space X] [ChartedSpace ℂ X] [SimplyConnectedSpace X]
    (D E : BufferedCoverDomain X) {a : X} (p : Path a D.center) (q : Path a E.center) :
    ∃ L : Set X, IsCompact L ∧
      ∀ (U : TopologicalSpace.Opens X) (ha : a ∈ U)
        (hDU : D.outer.carrier ⊆ U) (hEU : E.outer.carrier ⊆ U)
        (hpU : ∀ t, p t ∈ U) (hqU : ∀ t, q t ∈ U), L ⊆ U →
        ∀ (x : X) (hxD : x ∈ D.inner) (hxE : x ∈ E.inner),
        (D.restrictedChart p U ha hDU hpU).insert
          ⟨⟨x, hDU (D.inner_subset hxD)⟩, D.inner_subset hxD⟩ =
        (E.restrictedChart q U ha hEU hqU).insert
          ⟨⟨x, hEU (E.inner_subset hxE)⟩, E.inner_subset hxE⟩ := by
  classical
  obtain ⟨ι, hι, W, x, hcover, hW⟩ := exists_finite_overlap_neighborhoods D E
  letI : Fintype ι := hι
  let xd (i : ι) : D.outer.carrier := ⟨(x i).val, (hW i (x i).property).1⟩
  let xe (i : ι) : E.outer.carrier := ⟨(x i).val, (hW i (x i).property).2⟩
  let H (i : ι) := (SimplyConnectedSpace.paths_homotopic
    (D.basedPath p (xd i)) (E.basedPath q (xe i))).some
  let L : Set X := ⋃ i, range (H i)
  have hLc : IsCompact L := isCompact_iUnion fun i => isCompact_range (H i).continuous
  refine ⟨L, hLc, ?_⟩
  intro U ha hDU hEU hpU hqU hLU y hyD hyE
  obtain ⟨i, hyi⟩ := mem_iUnion.mp (hcover ⟨subset_closure hyD, subset_closure hyE⟩)
  have hHi (t : unitInterval × unitInterval) : H i t ∈ U :=
    hLU (mem_iUnion.mpr ⟨i, mem_range_self t⟩)
  have he := restrictedCharts_eq_of_homotopy D E p q U ha hDU hEU hpU hqU
    (xd i).property (xe i).property (H i) hHi
  exact restrictedCharts_eq_on_domain D E p q U ha hDU hEU hpU hqU
    (W i) (fun z hz => (hW i hz).1) (fun z hz => (hW i hz).2) (x i) he ⟨y, hyi⟩

end

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
