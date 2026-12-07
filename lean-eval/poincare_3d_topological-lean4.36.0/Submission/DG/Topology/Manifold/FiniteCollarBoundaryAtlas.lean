-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/OpenPartialHomeomorph/FiniteCollarFrontier.lean, DifferentialGeometry/Topology/Connected/ComponentFilling.lean, DifferentialGeometry/Topology/Manifold/FiniteCollarBoundaryAtlas.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.CylinderBoundarySide
import Submission.DG.Topology.Compactness.ProductChartThickening
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Topology.Connected.LocallyConnected
import Submission.DG.Topology.Connected.CoverBySides
import Submission.DG.Topology.Connected.ClosedAttachments
import Submission.DG.Topology.Connected.ComponentIn
import Submission.DG.Topology.Manifold.EuclideanBoundaryCoordinates
import Submission.DG.Topology.Manifold.SmoothBoundaryAtlas

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/OpenPartialHomeomorph/FiniteCollarFrontier.lean ======
section


set_option autoImplicit false

open Set

namespace DifferentialGeometry.Topology

private theorem collar_slice_subset_frontier_of_inter_nonempty
    {N M : Type*} [TopologicalSpace N] [PreconnectedSpace N]
    [TopologicalSpace M] (e : OpenPartialHomeomorph (N × ℝ) M)
    {r : ℝ} (hr : 0 < r) (hsource : univ ×ˢ Ioo (-r) r ⊆ e.source)
    {K : Set M} (hregular : closure (interior K) = K)
    (hfront : frontier K ∩ e '' (univ ×ˢ Ioo (-r) r) ⊆
      range (fun q : N => e (q, 0)))
    (hmeet : (range (fun q : N => e (q, 0)) ∩ frontier K).Nonempty) :
    range (fun q : N => e (q, 0)) ⊆ frontier K := by
  let P := e '' (univ ×ˢ Ioo (0 : ℝ) r)
  let Q := e '' (univ ×ˢ Ioo (-r) (0 : ℝ))
  let O := e '' (univ ×ˢ Ioo (-r) r)
  have hK : IsClosed K := hregular ▸ isClosed_closure
  have hPsrc : univ ×ˢ Ioo (0 : ℝ) r ⊆ e.source :=
    fun q hq => hsource ⟨hq.1, (neg_lt_zero.mpr hr).trans hq.2.1, hq.2.2⟩
  have hQsrc : univ ×ˢ Ioo (-r) (0 : ℝ) ⊆ e.source :=
    fun q hq => hsource ⟨hq.1, hq.2.1, hq.2.2.trans hr⟩
  have hPc : IsPreconnected P :=
    (isPreconnected_univ.prod isPreconnected_Ioo).image e (e.continuousOn.mono hPsrc)
  have hQc : IsPreconnected Q :=
    (isPreconnected_univ.prod isPreconnected_Ioo).image e (e.continuousOn.mono hQsrc)
  have havoid (q : N) (t : ℝ) (ht : t ∈ Ioo (-r) r) (hne : t ≠ 0) :
      e (q, t) ∉ frontier K := by
    intro hf
    obtain ⟨w, hw⟩ := hfront ⟨hf, (q, t), ⟨mem_univ _, ht⟩, rfl⟩
    have he := e.injOn (hsource ⟨mem_univ _, neg_lt_zero.mpr hr, hr⟩)
      (hsource ⟨mem_univ _, ht⟩) hw
    exact hne (congrArg Prod.snd he).symm
  have hPS : P ⊆ (frontier K)ᶜ := by
    rintro y ⟨⟨q, t⟩, ht, rfl⟩
    exact havoid q t ⟨(neg_lt_zero.mpr hr).trans ht.2.1, ht.2.2⟩ ht.2.1.ne'
  have hQS : Q ⊆ (frontier K)ᶜ := by
    rintro y ⟨⟨q, t⟩, ht, rfl⟩
    exact havoid q t ⟨ht.2.1, ht.2.2.trans hr⟩ ht.2.2.ne
  have hsplit : (frontier K)ᶜ = interior K ∪ Kᶜ := by
    rw [compl_frontier_eq_union_interior, hK.isOpen_compl.interior_eq]
  have hPeither : P ⊆ interior K ∨ P ⊆ Kᶜ :=
    hPc.subset_or_subset isOpen_interior hK.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) (hPS.trans hsplit.subset)
  have hQeither : Q ⊆ interior K ∨ Q ⊆ Kᶜ :=
    hQc.subset_or_subset isOpen_interior hK.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) (hQS.trans hsplit.subset)
  have hOo : IsOpen O := e.isOpen_image_of_subset_source
    (isOpen_univ.prod isOpen_Ioo) hsource
  have hzero (q : N) : e (q, 0) ∈ closure P ∩ closure Q := by
    have hp : (q, (0 : ℝ)) ∈ closure (univ ×ˢ Ioo (0 : ℝ) r : Set (N × ℝ)) := by
      rw [closure_prod_eq, closure_univ, closure_Ioo hr.ne]
      exact ⟨mem_univ _, le_rfl, hr.le⟩
    have hq : (q, (0 : ℝ)) ∈ closure (univ ×ˢ Ioo (-r) (0 : ℝ) : Set (N × ℝ)) := by
      rw [closure_prod_eq, closure_univ, closure_Ioo (neg_lt_zero.mpr hr).ne]
      exact ⟨mem_univ _, neg_nonpos.mpr hr.le, le_rfl⟩
    have hc := e.continuousOn (q, 0) (hsource ⟨mem_univ _, neg_lt_zero.mpr hr, hr⟩)
    exact ⟨(hc.mono hPsrc).mem_closure_image hp, (hc.mono hQsrc).mem_closure_image hq⟩
  have hparts : O ⊆ Q ∪ range (fun q : N => e (q, 0)) ∪ P := by
    rintro y ⟨⟨q, t⟩, ht, rfl⟩
    rcases lt_trichotomy t 0 with hn | he | hp
    · exact Or.inl (Or.inl ⟨(q, t), ⟨mem_univ _, ht.2.1, hn⟩, rfl⟩)
    · subst t
      exact Or.inl (Or.inr (mem_range_self q))
    · exact Or.inr ⟨(q, t), ⟨mem_univ _, hp, ht.2.2⟩, rfl⟩
  obtain ⟨x, ⟨q, rfl⟩, hx⟩ := hmeet
  have hxO : e (q, 0) ∈ O := ⟨(q, 0), ⟨mem_univ _, neg_lt_zero.mpr hr, hr⟩, rfl⟩
  have hnotIn : ¬ (P ⊆ interior K ∧ Q ⊆ interior K) := by
    rintro ⟨hP, hQ⟩
    have hzeroK : range (fun q : N => e (q, 0)) ⊆ K := by
      rintro y ⟨w, rfl⟩
      exact hK.closure_eq ▸ closure_mono (hP.trans interior_subset) (hzero w).1
    apply hx.2
    exact interior_maximal (fun y hy => by
      rcases hparts hy with (hyQ | hyZ) | hyP
      · exact interior_subset (hQ hyQ)
      · exact hzeroK hyZ
      · exact interior_subset (hP hyP)) hOo hxO
  have hnotOut : ¬ (P ⊆ Kᶜ ∧ Q ⊆ Kᶜ) := by
    rintro ⟨hP, hQ⟩
    have hzeroOut : range (fun q : N => e (q, 0)) ⊆ (interior K)ᶜ := by
      rintro y ⟨w, rfl⟩
      have hh : e (w, 0) ∈ closure Kᶜ := closure_mono hP (hzero w).1
      rwa [closure_compl] at hh
    have hxcl : e (q, 0) ∈ closure (interior K) := hregular.symm ▸ hK.frontier_subset hx
    obtain ⟨y, hyO, hyI⟩ := mem_closure_iff.mp hxcl O hOo hxO
    rcases hparts hyO with (hyQ | hyZ) | hyP
    · exact hQ hyQ (interior_subset hyI)
    · exact hzeroOut hyZ hyI
    · exact hP hyP (interior_subset hyI)
  rintro y ⟨w, rfl⟩
  rw [frontier_eq_closure_inter_closure]
  rcases hPeither with hP | hP <;> rcases hQeither with hQ | hQ
  · exact False.elim (hnotIn ⟨hP, hQ⟩)
  · exact ⟨closure_mono (hP.trans interior_subset) (hzero w).1,
      closure_mono hQ (hzero w).2⟩
  · exact ⟨closure_mono (hQ.trans interior_subset) (hzero w).2,
      closure_mono hP (hzero w).1⟩
  · exact False.elim (hnotOut ⟨hP, hQ⟩)

theorem frontier_eq_iUnion_of_finite_disjoint_collars
    {N M ι : Type*} [TopologicalSpace N] [CompactSpace N] [PreconnectedSpace N]
    [TopologicalSpace M] [T2Space M] [Finite ι]
    (e : ι → OpenPartialHomeomorph (N × ℝ) M)
    (hzero : ∀ i q, (q, (0 : ℝ)) ∈ (e i).source)
    (hdisjoint : Pairwise (fun i j => Disjoint
      (range (fun q : N => e i (q, 0))) (range (fun q : N => e j (q, 0)))))
    {K : Set M} (hregular : closure (interior K) = K)
    (hfrontier : frontier K ⊆ ⋃ i, range (fun q : N => e i (q, 0))) :
    frontier K = ⋃ i ∈ {i | (range (fun q : N => e i (q, 0)) ∩ frontier K).Nonempty},
        range (fun q : N => e i (q, 0)) ∧
      ∀ i, (range (fun q : N => e i (q, 0)) ∩ frontier K).Nonempty →
        ∃ r σ : ℝ, 0 < r ∧ (σ = 1 ∨ σ = -1) ∧
          univ ×ˢ Ioo (-r) r ⊆ (e i).source ∧
          (∀ q : N, ∀ t ∈ Ioo (-r) r, e i (q, t) ∈ K ↔ σ * t ≤ 0) ∧
          ∀ q : N, ∀ t ∈ Ioo (-r) r, e i (q, t) ∈ interior K ↔ σ * t < 0 := by
  have hzeroset (i : ι) : e i '' (univ ×ˢ Icc (0 : ℝ) 0) =
      range (fun q : N => e i (q, 0)) := by
    ext x
    constructor
    · rintro ⟨⟨q, t⟩, ht, rfl⟩
      have ht0 : t = 0 := le_antisymm ht.2.2 ht.2.1
      subst t
      exact mem_range_self q
    · rintro ⟨q, rfl⟩
      exact ⟨(q, 0), ⟨mem_univ _, le_rfl, le_rfl⟩, rfl⟩
  have hsource₀ (i : ι) : univ ×ˢ Icc (0 : ℝ) 0 ⊆ (e i).source := by
    rintro ⟨q, t⟩ ht
    have ht0 : t = 0 := le_antisymm ht.2.2 ht.2.1
    subst t
    exact hzero i q
  obtain ⟨l, r, hlr, hsource, hsep⟩ :=
    Compactness.exists_larger_product_chart_bands_preserving_disjointness
      e (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) hsource₀
      (fun i j => i ≠ j) (fun i j hij => by
        simpa only [hzeroset] using hdisjoint hij)
  let rad (i : ι) := min (-l i) (r i)
  have hrad (i : ι) : 0 < rad i := lt_min (neg_pos.mpr (hlr i).1) (hlr i).2
  have hsmall (i : ι) : (univ : Set N) ×ˢ Ioo (-rad i) (rad i) ⊆ univ ×ˢ Ioo (l i) (r i) := by
    intro x hx
    have hlo : rad i ≤ -l i := min_le_left _ _
    have hhi : rad i ≤ r i := min_le_right _ _
    exact ⟨hx.1, by linarith [hx.2.1], hx.2.2.trans_le hhi⟩
  have hsmallsource (i : ι) : univ ×ˢ Ioo (-rad i) (rad i) ⊆ (e i).source :=
    (hsmall i).trans (hsource i)
  have hslice (i : ι) : frontier K ∩ e i '' (univ ×ˢ Ioo (-rad i) (rad i)) ⊆
      range (fun q : N => e i (q, 0)) := by
    rintro x ⟨hxF, hxO⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hfrontier hxF)
    by_cases hji : j = i
    · exact hji ▸ hj
    · obtain ⟨q, rfl⟩ := hj
      have hzi : e j (q, 0) ∈ e j '' (univ ×ˢ Ioo (l j) (r j)) :=
        ⟨(q, 0), ⟨mem_univ _, (hlr j).1, (hlr j).2⟩, rfl⟩
      exact False.elim (disjoint_left.mp (hsep j i hji) hzi ((image_mono (hsmall i)) hxO))
  have hwhole (i : ι) (hi : (range (fun q : N => e i (q, 0)) ∩ frontier K).Nonempty) :
      range (fun q : N => e i (q, 0)) ⊆ frontier K :=
    collar_slice_subset_frontier_of_inter_nonempty (e i) (hrad i)
      (hsmallsource i) hregular (hslice i) hi
  constructor
  · apply Subset.antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hfrontier hx)
      exact mem_iUnion₂.mpr ⟨i, ⟨x, hi, hx⟩, hi⟩
    · intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
      exact hwhole i hi hxi
  intro i hi
  have hfront : frontier K ∩ e i '' (univ ×ˢ Ioo (-rad i) (rad i)) =
      range (fun q : N => e i (q, 0)) := by
    apply (hslice i).antisymm
    rintro x ⟨q, rfl⟩
    exact ⟨hwhole i hi (mem_range_self q), (q, 0),
      ⟨mem_univ _, neg_lt_zero.mpr (hrad i), hrad i⟩, rfl⟩
  have hN : Nonempty N := by
    obtain ⟨_, ⟨q, _⟩, _⟩ := hi
    exact ⟨q⟩
  let := hN
  have hclosed : IsClosed K := hregular ▸ isClosed_closure
  obtain hor | hor := exists_cylinder_orientation_of_frontier_inter_image_eq
    (e i) (hrad i) (hsmallsource i) hregular hfront
  · refine ⟨rad i, 1, hrad i, Or.inl rfl, hsmallsource i, ?_, ?_⟩
    · intro q t ht
      simp only [one_mul]
      rcases lt_trichotomy t 0 with hn | rfl | hp
      · have hh := (hor q (-t) ⟨by linarith, by linarith [ht.1]⟩).2
        rw [neg_neg] at hh
        exact iff_of_true (interior_subset hh) hn.le
      · exact iff_of_true (hclosed.frontier_subset (hwhole i hi (mem_range_self q))) le_rfl
      · exact iff_of_false (hor q t ⟨hp, ht.2⟩).1 (not_le.mpr hp)
    · intro q t ht
      simp only [one_mul]
      rcases lt_trichotomy t 0 with hn | rfl | hp
      · have hh := (hor q (-t) ⟨by linarith, by linarith [ht.1]⟩).2
        rw [neg_neg] at hh
        exact iff_of_true hh hn
      · exact iff_of_false (hwhole i hi (mem_range_self q)).2 (lt_irrefl _)
      · exact iff_of_false (fun hh => (hor q t ⟨hp, ht.2⟩).1 (interior_subset hh))
          (not_lt.mpr hp.le)
  · refine ⟨rad i, -1, hrad i, Or.inr rfl, hsmallsource i, ?_, ?_⟩
    · intro q t ht
      simp only [neg_one_mul]
      rcases lt_trichotomy t 0 with hn | rfl | hp
      · have hh := (hor q (-t) ⟨by linarith, by linarith [ht.1]⟩).1
        rw [neg_neg] at hh
        exact iff_of_false hh (by linarith)
      · exact iff_of_true (hclosed.frontier_subset (hwhole i hi (mem_range_self q))) (by simp)
      · exact iff_of_true (interior_subset (hor q t ⟨hp, ht.2⟩).2) (by linarith)
    · intro q t ht
      simp only [neg_one_mul]
      rcases lt_trichotomy t 0 with hn | rfl | hp
      · have hh := (hor q (-t) ⟨by linarith, by linarith [ht.1]⟩).1
        rw [neg_neg] at hh
        exact iff_of_false (fun hh' => hh (interior_subset hh')) (by linarith)
      · exact iff_of_false (hwhole i hi (mem_range_self q)).2 (by simp)
      · exact iff_of_true (hor q t ⟨hp, ht.2⟩).2 (by linarith)

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/OpenPartialHomeomorph/FiniteCollarFrontier.lean ======

-- ====== begin DifferentialGeometry/Topology/Connected/ComponentFilling.lean ======
section


open Set

namespace DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X] {W : Set X}

theorem connectedComponentIn_closed_exterior_subset_interior_union
    [LocallyConnectedSpace ↥((interior W)ᶜ)] (x : X) :
    connectedComponentIn (interior W)ᶜ x ⊆
      interior (W ∪ connectedComponentIn (interior W)ᶜ x) := by
  by_cases hx : x ∈ (interior W)ᶜ
  · obtain ⟨U, hU, hUC⟩ :=
      (isOpen_connectedComponent (x := (⟨x, hx⟩ : ↥((interior W)ᶜ)))).image_val
    rw [connectedComponentIn_eq_image hx]
    have hsub : U ⊆ W ∪ (Subtype.val '' connectedComponent (⟨x, hx⟩ : ↥((interior W)ᶜ))) := by
      intro y hy
      by_cases hyW : y ∈ interior W
      · exact Or.inl (interior_subset hyW)
      · exact Or.inr (hUC.symm ▸ ⟨hy, hyW⟩)
    exact (hUC.subset.trans inter_subset_left).trans (interior_maximal hsub hU)
  · rw [connectedComponentIn_eq_empty hx]
    exact empty_subset _

theorem isClosed_iUnion_connectedComponentIn
    {S : Set X} {ι : Type*} [DiscreteTopology (ConnectedComponents S)]
    (hS : IsClosed S) (point : ι → X) :
    IsClosed (⋃ i, connectedComponentIn S (point i)) := by
  let J : Set (ConnectedComponents S) :=
    {c | ∃ i, ∃ h : point i ∈ S, ConnectedComponents.mk ⟨point i, h⟩ = c}
  have hJ : IsClosed J := isClosed_discrete _
  have hpre : IsClosed (ConnectedComponents.mk ⁻¹' J) :=
    hJ.preimage ConnectedComponents.continuous_coe
  have heq : Subtype.val '' (ConnectedComponents.mk ⁻¹' J) =
      ⋃ i, connectedComponentIn S (point i) := by
    ext y
    constructor
    · rintro ⟨z, ⟨i, hi, hiz⟩, rfl⟩
      apply mem_iUnion.mpr
      refine ⟨i, ?_⟩
      rw [connectedComponentIn_eq_image hi]
      exact ⟨z, ConnectedComponents.coe_eq_coe'.mp hiz.symm, rfl⟩
    · intro hy
      obtain ⟨i, hyi⟩ := mem_iUnion.mp hy
      have hi : point i ∈ S := connectedComponentIn_nonempty_iff.mp ⟨y, hyi⟩
      rw [connectedComponentIn_eq_image hi] at hyi
      obtain ⟨z, hz, rfl⟩ := hyi
      refine ⟨z, ?_, rfl⟩
      exact ⟨i, hi, (ConnectedComponents.coe_eq_coe'.mpr hz).symm⟩
  rw [← heq]
  exact hS.isClosedMap_subtype_val _ hpre


theorem frontier_union_iUnion_closed_exterior_components
    {ι : Type*} [LocallyConnectedSpace ↥((interior W)ᶜ)] (point : ι → X) :
    frontier (W ∪ ⋃ i, connectedComponentIn (interior W)ᶜ (point i)) =
      frontier W \ ⋃ i, connectedComponentIn (interior W)ᶜ (point i) := by
  let C := ⋃ i, connectedComponentIn (interior W)ᶜ (point i)
  have hC : IsClosed C := isClosed_iUnion_connectedComponentIn isOpen_interior.isClosed_compl point
  have hfill : C ⊆ interior (W ∪ C) := by
    intro y hy
    obtain ⟨i, hyi⟩ := mem_iUnion.mp hy
    have hsub : W ∪ connectedComponentIn (interior W)ᶜ (point i) ⊆ W ∪ C :=
      union_subset_union_right _ (subset_iUnion_of_subset i subset_rfl)
    exact interior_mono hsub
      (connectedComponentIn_closed_exterior_subset_interior_union (point i) hyi)
  apply subset_antisymm
  · intro y hy
    have hyC : y ∉ C := fun h => hy.2 (hfill h)
    refine ⟨?_, hyC⟩
    rcases frontier_union_subset W C hy with h | h
    · exact h.1
    · exact (hyC (hC.frontier_subset h.2)).elim
  · rintro y ⟨hyW, hyC⟩
    refine ⟨closure_mono subset_union_left hyW.1, ?_⟩
    intro hyint
    have hsub : interior (W ∪ C) ∩ Cᶜ ⊆ W := by
      intro z hz
      exact (interior_subset hz.1).resolve_right hz.2
    exact hyW.2 (interior_maximal hsub (isOpen_interior.inter hC.isOpen_compl) ⟨hyint, hyC⟩)


theorem closure_interior_union_iUnion_closed_exterior_components
    {ι : Type*} [LocallyConnectedSpace ↥((interior W)ᶜ)] (hW : closure (interior W) = W)
    (point : ι → X) :
    closure (interior (W ∪ ⋃ i, connectedComponentIn (interior W)ᶜ (point i))) =
      W ∪ ⋃ i, connectedComponentIn (interior W)ᶜ (point i) := by
  let C := ⋃ i, connectedComponentIn (interior W)ᶜ (point i)
  have hC : IsClosed C := isClosed_iUnion_connectedComponentIn isOpen_interior.isClosed_compl point
  have hWclosed : IsClosed W := hW ▸ isClosed_closure
  apply subset_antisymm (closure_minimal interior_subset (hWclosed.union hC))
  rintro y (hyW | hyC)
  · exact closure_mono (interior_mono subset_union_left) (hW.symm ▸ hyW)
  · obtain ⟨i, hyi⟩ := mem_iUnion.mp hyC
    have hsub : W ∪ connectedComponentIn (interior W)ᶜ (point i) ⊆ W ∪ C :=
      union_subset_union_right _ (subset_iUnion_of_subset i subset_rfl)
    exact subset_closure (interior_mono hsub
      (connectedComponentIn_closed_exterior_subset_interior_union (point i) hyi))

theorem frontier_union_iUnion_closed_exterior_components_eq_iUnion
    {ι : Type*} [LocallyConnectedSpace ↥((interior W)ᶜ)] {κ : Type*} (F : κ → Set X)
    (hF : ∀ i, IsPreconnected (F i)) (hfront : frontier W = ⋃ i, F i)
    (point : ι → X) :
    frontier (W ∪ ⋃ i, connectedComponentIn (interior W)ᶜ (point i)) =
      ⋃ j ∈ {j | Disjoint (F j) (⋃ i, connectedComponentIn (interior W)ᶜ (point i))},
        F j := by
  rw [frontier_union_iUnion_closed_exterior_components]
  have hsub (j : κ) : F j ⊆ (interior W)ᶜ := by
    intro y hy
    exact (hfront.symm ▸ mem_iUnion.mpr ⟨j, hy⟩ : y ∈ frontier W).2
  have hwhole (j : κ) (i : ι) : (F j ∩ connectedComponentIn (interior W)ᶜ (point i)).Nonempty →
      F j ⊆ connectedComponentIn (interior W)ᶜ (point i) := by
    rintro ⟨y, hyF, hyC⟩
    rw [connectedComponentIn_eq hyC]
    exact (hF j).subset_connectedComponentIn hyF (hsub j)
  ext y
  constructor
  · rintro ⟨hy, hyC⟩
    obtain ⟨j, hyF⟩ := mem_iUnion.mp (hfront ▸ hy)
    refine mem_iUnion₂.mpr ⟨j, disjoint_left.mpr ?_, hyF⟩
    intro z hzF hzC
    obtain ⟨i, hzi⟩ := mem_iUnion.mp hzC
    exact hyC (mem_iUnion.mpr ⟨i, hwhole j i ⟨z, hzF, hzi⟩ hyF⟩)
  · intro hy
    obtain ⟨j, hj, hyF⟩ := mem_iUnion₂.mp hy
    exact ⟨hfront.symm ▸ mem_iUnion.mpr ⟨j, hyF⟩,
      fun hyC => disjoint_left.mp hj hyF hyC⟩


theorem frontier_union_connectedComponentIn_closed_exterior
    [LocallyConnectedSpace ↥((interior W)ᶜ)] (x : X) :
    frontier (W ∪ connectedComponentIn (interior W)ᶜ x) =
      frontier W \ connectedComponentIn (interior W)ᶜ x := by
  simpa only [iUnion_const] using
    frontier_union_iUnion_closed_exterior_components (fun _ : Unit => x)

theorem closure_interior_union_connectedComponentIn_closed_exterior
    [LocallyConnectedSpace ↥((interior W)ᶜ)] (hW : closure (interior W) = W) (x : X) :
    closure (interior (W ∪ connectedComponentIn (interior W)ᶜ x)) =
      W ∪ connectedComponentIn (interior W)ᶜ x := by
  simpa only [iUnion_const] using
    closure_interior_union_iUnion_closed_exterior_components hW (fun _ : Unit => x)

theorem frontier_union_connectedComponentIn_closed_exterior_eq_iUnion
    [LocallyConnectedSpace ↥((interior W)ᶜ)] {ι : Type*} (F : ι → Set X)
    (hF : ∀ i, IsPreconnected (F i)) (hfront : frontier W = ⋃ i, F i) (x : X) :
    frontier (W ∪ connectedComponentIn (interior W)ᶜ x) =
      ⋃ i ∈ {i | Disjoint (F i) (connectedComponentIn (interior W)ᶜ x)}, F i := by
  simpa only [iUnion_const] using
    frontier_union_iUnion_closed_exterior_components_eq_iUnion F hF hfront (fun _ : Unit => x)

theorem connectedComponentIn_union_eq_of_connected_component_inter_nonempty
    {C : Set X} (hC : IsPreconnected C) {p q : X}
    (hCp : (C ∩ connectedComponentIn W p).Nonempty)
    (hCq : (C ∩ connectedComponentIn W q).Nonempty) :
    connectedComponentIn (W ∪ C) p = connectedComponentIn (W ∪ C) q := by
  obtain ⟨a, haC, hap⟩ := hCp
  obtain ⟨b, hbC, hbq⟩ := hCq
  have hCa : C ⊆ connectedComponentIn (W ∪ C) a :=
    hC.subset_connectedComponentIn haC subset_union_right
  have hpa : a ∈ connectedComponentIn (W ∪ C) p :=
    connectedComponentIn_mono p subset_union_left hap
  have hqa : b ∈ connectedComponentIn (W ∪ C) q :=
    connectedComponentIn_mono q subset_union_left hbq
  have habp : b ∈ connectedComponentIn (W ∪ C) p := by
    rw [connectedComponentIn_eq hpa]
    exact hCa hbC
  exact (connectedComponentIn_eq habp).trans (connectedComponentIn_eq hqa).symm


theorem exists_collar_agreement_union_of_isClosed
    {N : Type*} [TopologicalSpace N] [CompactSpace N]
    (e : OpenPartialHomeomorph (N × ℝ) X)
    (hzero : ∀ q, (q, (0 : ℝ)) ∈ e.source)
    {C : Set X} (hC : IsClosed C)
    (hdisjoint : Disjoint (range (fun q : N => e (q, 0)))
      C) :
    ∃ r : ℝ, 0 < r ∧ univ ×ˢ Ioo (-r) r ⊆ e.source ∧
      ∀ q t, t ∈ Ioo (-r) r →
        (e (q, t) ∈ W ∪ C ↔ e (q, t) ∈ W) ∧
        (e (q, t) ∈ interior (W ∪ C) ↔
          e (q, t) ∈ interior W) := by
  obtain ⟨a, b, ha, hb, hsource, hband⟩ :=
    Compactness.exists_larger_product_chart_band e
      (a := 0) (b := 0) le_rfl
      (by
        rintro ⟨q, t⟩ ⟨_, ht⟩
        have ht0 : t = 0 := le_antisymm ht.2 ht.1
        subst t
        exact hzero q)
      hC.isOpen_compl (by
        rintro y ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
        have ht0 : t = 0 := le_antisymm ht.2 ht.1
        subst t
        exact fun hyC => disjoint_left.mp hdisjoint (mem_range_self q) hyC)
  let r := min (-a) b
  have hr : 0 < r := lt_min (neg_pos.mpr ha) hb
  have hsub : Ioo (-r) r ⊆ Ioo a b := by
    intro t ht
    constructor <;> dsimp [r] at ht ⊢ <;>
      linarith [ht.1, ht.2, min_le_left (-a) b, min_le_right (-a) b]
  refine ⟨r, hr, (prod_mono Subset.rfl hsub).trans hsource, ?_⟩
  intro q t ht
  have hout : e (q, t) ∉ C := hband ⟨(q, t), ⟨mem_univ _, hsub ht⟩, rfl⟩
  constructor
  · exact or_iff_left hout
  · constructor
    · intro hmem
      have hloc : interior (W ∪ C) ∩ Cᶜ ⊆ W := by
        intro y hy
        exact (interior_subset hy.1).resolve_right hy.2
      exact interior_maximal hloc (isOpen_interior.inter hC.isOpen_compl) ⟨hmem, hout⟩
    · intro hmem
      exact interior_mono subset_union_left hmem

theorem exists_collar_agreement_union_connectedComponentIn_closed_exterior
    {N : Type*} [TopologicalSpace N] [CompactSpace N]
    (e : OpenPartialHomeomorph (N × ℝ) X)
    (hzero : ∀ q, (q, (0 : ℝ)) ∈ e.source)
    (x : X)
    (hdisjoint : Disjoint (range (fun q : N => e (q, 0)))
      (connectedComponentIn (interior W)ᶜ x)) :
    ∃ r : ℝ, 0 < r ∧ univ ×ˢ Ioo (-r) r ⊆ e.source ∧
      ∀ q t, t ∈ Ioo (-r) r →
        (e (q, t) ∈ W ∪ connectedComponentIn (interior W)ᶜ x ↔ e (q, t) ∈ W) ∧
        (e (q, t) ∈ interior (W ∪ connectedComponentIn (interior W)ᶜ x) ↔
          e (q, t) ∈ interior W) := by
  exact exists_collar_agreement_union_of_isClosed e hzero
    (isOpen_interior.isClosed_compl.connectedComponentIn x) hdisjoint

theorem frontier_connectedComponentIn_closed_exterior_eq_inter
    [LocallyConnectedSpace ↥((interior W)ᶜ)] (hW : closure (interior W) = W) (x : X) :
    frontier (connectedComponentIn (interior W)ᶜ x) =
      W ∩ connectedComponentIn (interior W)ᶜ x := by
  let C := connectedComponentIn (interior W)ᶜ x
  have hWclosed : IsClosed W := hW ▸ isClosed_closure
  have hCclosed : IsClosed C := isOpen_interior.isClosed_compl.connectedComponentIn x
  have hdisjoint : Disjoint (interior C) (interior W) := by
    apply disjoint_left.mpr
    intro y hyC hyW
    exact connectedComponentIn_subset (interior W)ᶜ x (interior_subset hyC) hyW
  have hdisjointW : Disjoint (interior C) W := by
    rw [← hW]
    exact hdisjoint.closure_right isOpen_interior
  have hfill : C ⊆ interior (W ∪ C) :=
    connectedComponentIn_closed_exterior_subset_interior_union x
  ext y
  constructor
  · intro hy
    have hyC : y ∈ C := hCclosed.frontier_subset hy
    refine ⟨?_, hyC⟩
    by_contra hyW
    have hsub : interior (W ∪ C) ∩ Wᶜ ⊆ C := by
      intro z hz
      exact (interior_subset hz.1).resolve_left hz.2
    exact hy.2 (interior_maximal hsub (isOpen_interior.inter hWclosed.isOpen_compl)
      ⟨hfill hyC, hyW⟩)
  · rintro ⟨hyW, hyC⟩
    exact ⟨subset_closure hyC, fun hyint => disjoint_left.mp hdisjointW hyint hyW⟩

theorem connectedComponentIn_eq_of_inter_exterior_of_preconnected_frontier
    [LocallyConnectedSpace ↥((interior W)ᶜ)] (hW : closure (interior W) = W) (x : X)
    (hfront : IsPreconnected (frontier (connectedComponentIn (interior W)ᶜ x)))
    {p q : X}
    (hp : (connectedComponentIn (interior W)ᶜ x ∩ connectedComponentIn W p).Nonempty)
    (hq : (connectedComponentIn (interior W)ᶜ x ∩ connectedComponentIn W q).Nonempty) :
    connectedComponentIn W p = connectedComponentIn W q := by
  obtain ⟨a, haC, hap⟩ := hp
  obtain ⟨b, hbC, hbq⟩ := hq
  have hfa : a ∈ frontier (connectedComponentIn (interior W)ᶜ x) := by
    rw [frontier_connectedComponentIn_closed_exterior_eq_inter hW]
    exact ⟨connectedComponentIn_subset W p hap, haC⟩
  have hfb : b ∈ frontier (connectedComponentIn (interior W)ᶜ x) := by
    rw [frontier_connectedComponentIn_closed_exterior_eq_inter hW]
    exact ⟨connectedComponentIn_subset W q hbq, hbC⟩
  have hsub : frontier (connectedComponentIn (interior W)ᶜ x) ⊆ W := by
    rw [frontier_connectedComponentIn_closed_exterior_eq_inter hW]
    exact inter_subset_left
  have hba : b ∈ connectedComponentIn W a :=
    hfront.subset_connectedComponentIn hfa hsub hfb
  have hbp : b ∈ connectedComponentIn W p := by
    rw [connectedComponentIn_eq hap]
    exact hba
  exact (connectedComponentIn_eq hbp).trans (connectedComponentIn_eq hbq).symm

theorem exists_ne_incident_boundary_of_distinct_components
    {ι : Type*} (hW : IsClosed W) (x : X)
    (F : ι → Set X) (hF : ∀ i, IsPreconnected (F i))
    (hfront : frontier W = ⋃ i, F i) {p q : X}
    (hp : (connectedComponentIn (interior W)ᶜ x ∩ connectedComponentIn W p).Nonempty)
    (hq : (connectedComponentIn (interior W)ᶜ x ∩ connectedComponentIn W q).Nonempty)
    (hne : connectedComponentIn W p ≠ connectedComponentIn W q) :
    ∃ i j, i ≠ j ∧
      F i ⊆ connectedComponentIn (interior W)ᶜ x ∩ connectedComponentIn W p ∧
      F j ⊆ connectedComponentIn (interior W)ᶜ x ∩ connectedComponentIn W q ∧
      (F i).Nonempty ∧ (F j).Nonempty := by
  let C := connectedComponentIn (interior W)ᶜ x
  obtain ⟨a, haC, hap⟩ := hp
  obtain ⟨b, hbC, hbq⟩ := hq
  have haf : a ∈ frontier W :=
    ⟨subset_closure (connectedComponentIn_subset W p hap),
      connectedComponentIn_subset (interior W)ᶜ x haC⟩
  have hbf : b ∈ frontier W :=
    ⟨subset_closure (connectedComponentIn_subset W q hbq),
      connectedComponentIn_subset (interior W)ᶜ x hbC⟩
  obtain ⟨i, hai⟩ := mem_iUnion.mp (hfront ▸ haf)
  obtain ⟨j, hbj⟩ := mem_iUnion.mp (hfront ▸ hbf)
  have hfW (k : ι) : F k ⊆ W := by
    intro z hz
    exact hW.frontier_subset (hfront.symm ▸ mem_iUnion.mpr ⟨k, hz⟩)
  have hfE (k : ι) : F k ⊆ (interior W)ᶜ := by
    intro z hz
    exact (hfront.symm ▸ mem_iUnion.mpr ⟨k, hz⟩ : z ∈ frontier W).2
  have hip : F i ⊆ connectedComponentIn W p := by
    rw [connectedComponentIn_eq hap]
    exact (hF i).subset_connectedComponentIn hai (hfW i)
  have hjq : F j ⊆ connectedComponentIn W q := by
    rw [connectedComponentIn_eq hbq]
    exact (hF j).subset_connectedComponentIn hbj (hfW j)
  have hiC : F i ⊆ C := by
    rw [show C = connectedComponentIn (interior W)ᶜ a from connectedComponentIn_eq haC]
    exact (hF i).subset_connectedComponentIn hai (hfE i)
  have hjC : F j ⊆ C := by
    rw [show C = connectedComponentIn (interior W)ᶜ b from connectedComponentIn_eq hbC]
    exact (hF j).subset_connectedComponentIn hbj (hfE j)
  refine ⟨i, j, ?_, subset_inter hiC hip, subset_inter hjC hjq, ⟨a, hai⟩, ⟨b, hbj⟩⟩
  intro hij
  subst j
  exact hne ((connectedComponentIn_eq (hip hbj)).trans (connectedComponentIn_eq hbq).symm)

theorem isConnected_union_of_inter_connectedComponentIn
    {C : Set X} (hC : IsConnected C)
    (hmeet : ∀ y ∈ W, (C ∩ connectedComponentIn W y).Nonempty) :
    IsConnected (W ∪ C) := by
  obtain ⟨c, hc⟩ := hC.nonempty
  refine ⟨⟨c, Or.inr hc⟩, isPreconnected_of_forall c ?_⟩
  intro y hy
  rcases hy with hyW | hyC
  · obtain ⟨z, hzC, hzW⟩ := hmeet y hyW
    refine ⟨C ∪ connectedComponentIn W y, ?_, Or.inl hc,
      Or.inr (mem_connectedComponentIn hyW), ?_⟩
    · exact union_subset subset_union_right
        ((connectedComponentIn_subset W y).trans subset_union_left)
    · exact hC.isPreconnected.union z hzC hzW isPreconnected_connectedComponentIn
  · exact ⟨C, subset_union_right, hc, hyC, hC.isPreconnected⟩

theorem exists_signed_collar_union_of_isClosed
    {N : Type*} [TopologicalSpace N] [CompactSpace N]
    (e : OpenPartialHomeomorph (N × ℝ) X) {C : Set X}
    {l r σ : ℝ} (hr : 0 < r) (hσ : σ = 1 ∨ σ = -1)
    (hsource : ∀ q t, t ∈ Ioo (-r) r → (q, l + σ * t) ∈ e.source)
    (hside : ∀ q t, t ∈ Ioo (-r) r → (e (q, l + σ * t) ∈ W ↔ t ≤ 0))
    (hC : IsClosed C) (hdisjoint : Disjoint (range (fun q : N => e (q, l))) C) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r ∧
      (∀ q t, t ∈ Ioo (-s) s → (q, l + σ * t) ∈ e.source) ∧
      (∀ q t, t ∈ Ioo (-s) s → (e (q, l + σ * t) ∈ W ∪ C ↔ t ≤ 0)) ∧
      (∀ q t, t ∈ Ioo (-s) s →
        (e (q, l + σ * t) ∈ interior (W ∪ C) ↔ t < 0)) := by
  let H : N × ℝ ≃ₜ N × ℝ :=
    { toFun := fun z => (z.1, l + σ * z.2)
      invFun := fun z => (z.1, σ * (z.2 - l))
      left_inv := by
        intro z
        apply Prod.ext
        · rfl
        rcases hσ with rfl | rfl <;> dsimp <;> ring
      right_inv := by
        intro z
        apply Prod.ext
        · rfl
        rcases hσ with rfl | rfl <;> dsimp <;> ring
      continuous_toFun := continuous_fst.prodMk
        (continuous_const.add (continuous_const.mul continuous_snd))
      continuous_invFun := continuous_fst.prodMk
        (continuous_const.mul (continuous_snd.sub continuous_const)) }
  let T := H.transOpenPartialHomeomorph e
  have hzero (q : N) : (q, (0 : ℝ)) ∈ T.source := by
    change (q, l + σ * 0) ∈ e.source
    exact hsource q 0 ⟨neg_lt_zero.mpr hr, hr⟩
  have hmap (q : N) (t : ℝ) : T (q, t) = e (q, l + σ * t) := rfl
  have hinside (q : N) (t : ℝ) (ht : t ∈ Ioo (-r) r) :
      e (q, l + σ * t) ∈ interior W ↔ t < 0 := by
    let R := T.restrOpen (univ ×ˢ Ioo (-r) r) (isOpen_univ.prod isOpen_Ioo)
    have hRmap (z : N × ℝ) : R z = e (z.1, l + σ * z.2) := rfl
    have hR : R.IsImage (univ ×ˢ Iic (0 : ℝ)) W := by
      intro z hz
      change z ∈ T.source ∩ (univ ×ˢ Ioo (-r) r) at hz
      simpa only [hRmap, mem_prod, mem_univ, true_and, mem_Iic] using hside z.1 z.2 hz.2.2
    have hmem : (q, t) ∈ R.source := ⟨hsource q t ht, mem_univ _, ht⟩
    simpa only [hRmap, interior_prod_eq, interior_univ, interior_Iic, mem_prod, mem_univ,
      true_and, mem_Iio] using hR.interior.apply_mem_iff hmem
  obtain ⟨a, ha, _, hagree⟩ := exists_collar_agreement_union_of_isClosed
    (W := W) T hzero hC (by simpa only [hmap, mul_zero, add_zero] using hdisjoint)
  let s := min r a
  have hs : 0 < s := lt_min hr ha
  have hsr : s ≤ r := min_le_left _ _
  have hsa : s ≤ a := min_le_right _ _
  have hsmall {t : ℝ} (ht : t ∈ Ioo (-s) s) : t ∈ Ioo (-r) r := by
    constructor <;> linarith [ht.1, ht.2]
  have hagree' (q : N) (t : ℝ) (ht : t ∈ Ioo (-s) s) :=
    hagree q t (by constructor <;> linarith [ht.1, ht.2])
  refine ⟨s, hs, hsr, ?_, ?_, ?_⟩
  · intro q t ht
    exact hsource q t (hsmall ht)
  · intro q t ht
    exact (hagree' q t ht).1.trans (hside q t (hsmall ht))
  · intro q t ht
    exact (hagree' q t ht).2.trans (hinside q t (hsmall ht))

theorem connectedComponentIn_closed_exterior_eq_of_subset_interior_union
    {B : Set X} (hB : IsClosed B) (hconnected : IsPreconnected B)
    (hBW : B ⊆ (interior W)ᶜ) (hfill : B ⊆ interior (W ∪ B))
    {x : X} (hx : x ∈ B) :
    connectedComponentIn (interior W)ᶜ x = B := by
  have heq : (Subtype.val : ↥((interior W)ᶜ) → X) ⁻¹' B =
      Subtype.val ⁻¹' interior (W ∪ B) := by
    ext y
    constructor
    · exact fun hy => hfill hy
    · intro hy
      by_contra hyB
      have hsub : interior (W ∪ B) ∩ Bᶜ ⊆ W := by
        intro z hz
        exact (interior_subset hz.1).resolve_right hz.2
      exact y.property (interior_maximal hsub
        (isOpen_interior.inter hB.isOpen_compl) ⟨hy, hyB⟩)
  have hclopen : IsClopen ((Subtype.val : ↥((interior W)ᶜ) → X) ⁻¹' B) := by
    refine ⟨hB.preimage continuous_subtype_val, ?_⟩
    rw [heq]
    exact isOpen_interior.preimage continuous_subtype_val
  apply subset_antisymm
  · rw [connectedComponentIn_eq_image (hBW hx)]
    rintro y ⟨z, hz, rfl⟩
    exact hclopen.connectedComponent_subset hx hz
  · exact hconnected.subset_connectedComponentIn hx hBW

theorem connectedComponentIn_closed_exterior_eq_of_disjoint_frontier_union
    {B : Set X} (hB : IsClosed B) (hconnected : IsPreconnected B)
    (hBW : B ⊆ (interior W)ᶜ) (hfront : Disjoint B (frontier (W ∪ B)))
    {x : X} (hx : x ∈ B) :
    connectedComponentIn (interior W)ᶜ x = B := by
  apply connectedComponentIn_closed_exterior_eq_of_subset_interior_union
    hB hconnected hBW ?_ hx
  intro y hy
  by_contra hyint
  exact disjoint_left.mp hfront hy ⟨subset_closure (Or.inr hy), hyint⟩



section

variable {S : Set X}

theorem nonempty_frontier_inter_connectedComponentIn_of_isClosed
    [PreconnectedSpace X] [DiscreteTopology (ConnectedComponents S)]
    (hS : IsClosed S) (hne : S ≠ univ) {x : X} (hx : x ∈ S) :
    (frontier S ∩ connectedComponentIn S x).Nonempty := by
  let C := connectedComponentIn S x
  have hC : IsClosed C := hS.connectedComponentIn x
  have hopen : IsOpen (connectedComponent (⟨x, hx⟩ : S)) := by
    simpa only [connectedComponents_preimage_singleton] using
      (isOpen_discrete ({ConnectedComponents.mk (⟨x, hx⟩ : S)} :
        Set (ConnectedComponents S))).preimage ConnectedComponents.continuous_coe
  obtain ⟨U, hU, hUC⟩ := hopen.image_val
  have hUCS : U ∩ S = C := hUC.symm.trans (connectedComponentIn_eq_image hx).symm
  by_contra hmeet
  have hsub : C ⊆ interior S := by
    intro y hy
    by_contra hyint
    exact hmeet ⟨y, ⟨subset_closure (connectedComponentIn_subset S x hy), hyint⟩, hy⟩
  have heq : C = U ∩ interior S := by
    apply subset_antisymm
    · exact subset_inter (hUCS.symm.subset.trans inter_subset_left) hsub
    · exact (inter_subset_inter_right U interior_subset).trans hUCS.subset
  have hCopen : IsOpen C := heq ▸ hU.inter isOpen_interior
  have huniv : C = univ := (show IsClopen C from ⟨hC, hCopen⟩).eq_univ
    ⟨x, mem_connectedComponentIn hx⟩
  exact hne (eq_univ_iff_forall.mpr (fun y =>
    connectedComponentIn_subset S x (show y ∈ C from huniv.symm ▸ mem_univ y)))

theorem finite_connectedComponents_of_isClosed_of_isCompact_frontier
    [PreconnectedSpace X] [DiscreteTopology (ConnectedComponents S)]
    (hS : IsClosed S) (hfront : IsCompact (frontier S)) :
    Finite (ConnectedComponents S) := by
  by_cases heq : S = univ
  · subst S
    let _ : PreconnectedSpace (univ : Set X) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_univ
    infer_instance
  let K : Set S := Subtype.val ⁻¹' frontier S
  have hK : IsCompact K :=
    _root_.Topology.IsInducing.subtypeVal.isCompact_preimage' hfront
      (fun x hx => ⟨⟨x, hS.frontier_subset hx⟩, rfl⟩)
  have hfinite : (ConnectedComponents.mk '' K).Finite :=
    (hK.image ConnectedComponents.continuous_coe).finite_of_discrete
  have hcover : ConnectedComponents.mk '' K = univ := by
    apply eq_univ_of_forall
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨y, hyfront, hyC⟩ :=
      nonempty_frontier_inter_connectedComponentIn_of_isClosed hS heq x.property
    have hyS : y ∈ S := hS.frontier_subset hyfront
    refine ⟨⟨y, hyS⟩, hyfront, ConnectedComponents.coe_eq_coe'.mpr ?_⟩
    rw [connectedComponentIn_eq_image x.property] at hyC
    obtain ⟨z, hz, hzy⟩ := hyC
    have hzy' : z = (⟨y, hyS⟩ : S) := Subtype.ext hzy
    exact hzy' ▸ hz
  exact Set.finite_univ_iff.mp (hcover ▸ hfinite)

theorem finite_connectedComponents_closed_exterior_of_isCompact_frontier
    [PreconnectedSpace X] [DiscreteTopology (ConnectedComponents ↥((interior W)ᶜ))]
    (hfront : IsCompact (frontier W)) :
    Finite (ConnectedComponents ↥((interior W)ᶜ)) := by
  apply finite_connectedComponents_of_isClosed_of_isCompact_frontier
    isOpen_interior.isClosed_compl
  rw [frontier_compl]
  exact hfront.of_isClosed_subset isClosed_frontier frontier_interior_subset

end

section

variable {ι : Type*} [PreconnectedSpace X] [Finite ι]

theorem exists_compact_connected_union_of_finite_closed_cover
    [Nonempty X] (hW : IsCompact W) (hWclosed : IsClosed W)
    (C : ι → Set X) (hCclosed : ∀ i, IsClosed (C i))
    (hoverlap : ∀ i j, i ≠ j → C i ∩ C j ⊆ W)
    (hcover : W ∪ ⋃ i, C i = univ)
    (hcompact : ∀ i, ¬ IsCompact (C i) →
      ∃ y ∈ W, W ∩ C i ⊆ connectedComponentIn W y) :
    ∃ s : Finset ι,
      (∀ i, i ∈ s ↔ IsCompact (C i)) ∧
      IsCompact (W ∪ ⋃ i ∈ s, C i) ∧ IsConnected (W ∪ ⋃ i ∈ s, C i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let s : Finset ι := Finset.univ.filter fun i => IsCompact (C i)
  let K := W ∪ ⋃ i ∈ s, C i
  have hs (i : ι) : i ∈ s ↔ IsCompact (C i) := by simp [s]
  have hK : IsCompact K := hW.union (s.finite_toSet.isCompact_biUnion
    (fun i hi => (hs i).mp hi))
  have hKclosed : IsClosed K := hWclosed.union (s.finite_toSet.isClosed_biUnion
    (fun i _ => hCclosed i))
  have hcontact (i : {i // i ∉ s}) : K ∩ C i.val = W ∩ C i.val := by
    ext y
    constructor
    · rintro ⟨hyK, hyC⟩
      rcases hyK with hyW | hyS
      · exact ⟨hyW, hyC⟩
      · obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp hyS
        have hji : j ≠ i.val := fun he => i.property (he ▸ hj)
        exact ⟨hoverlap j i.val hji ⟨hyj, hyC⟩, hyC⟩
    · rintro ⟨hyW, hyC⟩
      exact ⟨Or.inl hyW, hyC⟩
  have htotal : K ∪ ⋃ i : {i // i ∉ s}, C i.val = univ := by
    apply eq_univ_of_forall
    intro y
    have hy : y ∈ W ∪ ⋃ i, C i := hcover.symm ▸ mem_univ y
    rcases hy with hyW | hyC
    · exact Or.inl (Or.inl hyW)
    · obtain ⟨i, hyi⟩ := mem_iUnion.mp hyC
      by_cases hi : i ∈ s
      · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i, hi, hyi⟩))
      · exact Or.inr (mem_iUnion.mpr ⟨⟨i, hi⟩, hyi⟩)
  have hpre : IsPreconnected K := by
    apply isPreconnected_of_finite_closed_attachments_with_preconnected_hulls
      (fun i : {i // i ∉ s} => C i.val) hKclosed (fun i => hCclosed i.val)
    · intro i j hij
      have hij' : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      exact (hoverlap i.val j.val hij').trans subset_union_left
    · intro i
      obtain ⟨y, _, hsub⟩ := hcompact i.val (fun h => i.property ((hs i.val).mpr h))
      refine ⟨connectedComponentIn W y, isPreconnected_connectedComponentIn, ?_,
        (connectedComponentIn_subset W y).trans subset_union_left⟩
      rw [hcontact]
      exact hsub
    · rw [htotal]
      exact isPreconnected_univ
  have hKne : K.Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have hx : x ∈ W ∪ ⋃ i, C i := hcover.symm ▸ mem_univ x
    rcases hx with hxW | hxC
    · exact ⟨x, Or.inl hxW⟩
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp hxC
      by_cases hi : IsCompact (C i)
      · exact ⟨x, Or.inr (mem_iUnion₂.mpr ⟨i, (hs i).mpr hi, hxi⟩)⟩
      · obtain ⟨y, hyW, _⟩ := hcompact i hi
        exact ⟨y, Or.inl hyW⟩
  exact ⟨s, hs, hK, ⟨hKne, hpre⟩⟩


theorem exists_compact_connected_union_closed_exterior_components
    [LocallyConnectedSpace ↥((interior W)ᶜ)] (hW : IsCompact W) (hne : W.Nonempty)
    (hregular : closure (interior W) = W)
    (hcompact : ∀ x : X, x ∈ (interior W)ᶜ → ∀ p q : X,
      (connectedComponentIn (interior W)ᶜ x ∩ connectedComponentIn W p).Nonempty →
      (connectedComponentIn (interior W)ᶜ x ∩ connectedComponentIn W q).Nonempty →
      connectedComponentIn W p ≠ connectedComponentIn W q →
        IsCompact (connectedComponentIn (interior W)ᶜ x)) :
    ∃ (point : ConnectedComponents ↥((interior W)ᶜ) → ↥((interior W)ᶜ))
      (s : Finset (ConnectedComponents ↥((interior W)ᶜ))),
      (∀ i, ConnectedComponents.mk (point i) = i) ∧
      (∀ i, i ∈ s ↔ IsCompact (connectedComponentIn (interior W)ᶜ (point i))) ∧
      IsCompact (W ∪ ⋃ i ∈ s, connectedComponentIn (interior W)ᶜ (point i)) ∧
      IsConnected (W ∪ ⋃ i ∈ s, connectedComponentIn (interior W)ᶜ (point i)) ∧
      closure (interior (W ∪ ⋃ i ∈ s, connectedComponentIn (interior W)ᶜ (point i))) =
        W ∪ ⋃ i ∈ s, connectedComponentIn (interior W)ᶜ (point i) ∧
      frontier (W ∪ ⋃ i ∈ s, connectedComponentIn (interior W)ᶜ (point i)) =
        frontier W \ ⋃ i ∈ s, connectedComponentIn (interior W)ᶜ (point i) := by
  classical
  let E := (interior W)ᶜ
  have hWclosed : IsClosed W := hregular ▸ isClosed_closure
  let _ : Finite (ConnectedComponents E) :=
    finite_connectedComponents_closed_exterior_of_isCompact_frontier
      (hW.of_isClosed_subset isClosed_frontier hWclosed.frontier_subset)
  choose rep hrep using (ConnectedComponents.surjective_coe :
    Function.Surjective (ConnectedComponents.mk : E → ConnectedComponents E))
  let C : ConnectedComponents E → Set X := fun i => connectedComponentIn E (rep i).val
  have hCclosed (i : ConnectedComponents E) : IsClosed (C i) :=
    isOpen_interior.isClosed_compl.connectedComponentIn _
  have hdisjoint : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro y hyi hyj
    have heq : C i = C j := (connectedComponentIn_eq hyi).trans (connectedComponentIn_eq hyj).symm
    have hrj : (rep i).val ∈ C j := heq ▸ mem_connectedComponentIn (rep i).property
    change (rep i).val ∈ connectedComponentIn E (rep j).val at hrj
    rw [connectedComponentIn_eq_image (rep j).property] at hrj
    obtain ⟨z, hz, hzr⟩ := hrj
    have hzr' : z = rep i := Subtype.ext hzr
    have hm : ConnectedComponents.mk (rep i) = ConnectedComponents.mk (rep j) :=
      ConnectedComponents.coe_eq_coe'.mpr (hzr' ▸ hz)
    exact hij ((hrep i).symm.trans (hm.trans (hrep j)))
  have hcover : W ∪ ⋃ i, C i = univ := by
    apply eq_univ_of_forall
    intro y
    by_cases hyW : y ∈ W
    · exact Or.inl hyW
    · have hyE : y ∈ E := fun hy => hyW (interior_subset hy)
      let z : E := ⟨y, hyE⟩
      let i := ConnectedComponents.mk z
      have hz : z ∈ connectedComponent (rep i) :=
        ConnectedComponents.coe_eq_coe'.mp (hrep i).symm
      exact Or.inr (mem_iUnion.mpr ⟨i, by
        change y ∈ connectedComponentIn E (rep i).val
        rw [connectedComponentIn_eq_image (rep i).property]
        exact ⟨z, hz, rfl⟩⟩)
  have hsingle (i : ConnectedComponents E) (hi : ¬ IsCompact (C i)) :
      ∃ y ∈ W, W ∩ C i ⊆ connectedComponentIn W y := by
    by_cases hcontact : (W ∩ C i).Nonempty
    · obtain ⟨y, hyW, hyC⟩ := hcontact
      refine ⟨y, hyW, ?_⟩
      rintro z ⟨hzW, hzC⟩
      by_cases heq : connectedComponentIn W z = connectedComponentIn W y
      · exact heq ▸ mem_connectedComponentIn hzW
      · exact (hi (hcompact (rep i).val (rep i).property z y
          ⟨z, hzC, mem_connectedComponentIn hzW⟩
          ⟨y, hyC, mem_connectedComponentIn hyW⟩ heq)).elim
    · obtain ⟨y, hyW⟩ := hne
      exact ⟨y, hyW, fun z hz => (hcontact ⟨z, hz⟩).elim⟩
  let _ : Nonempty X := ⟨hne.choose⟩
  obtain ⟨s, hs, hKcompact, hKconn⟩ :=
    exists_compact_connected_union_of_finite_closed_cover hW hWclosed C hCclosed
      (fun i j hij => by rw [(hdisjoint hij).inter_eq]; exact empty_subset _) hcover hsingle
  refine ⟨rep, s, hrep, hs, hKcompact, hKconn, ?_, ?_⟩
  · simpa only [iUnion_subtype] using
      closure_interior_union_iUnion_closed_exterior_components hregular
        (fun i : {i // i ∈ s} => (rep i.val).val)
  · simpa only [iUnion_subtype] using
      frontier_union_iUnion_closed_exterior_components
        (fun i : {i // i ∈ s} => (rep i.val).val)

end

theorem isCompact_closed_exterior_component_of_connected_intersections
    {ι : Type*} (K : Set X) (hK : IsCompact K) (E : ι → Set X)
    (hcover : (interior W)ᶜ ⊆ K ∪ ⋃ i, E i)
    (hcomponent : ∀ i y, y ∈ E i → connectedComponentIn (interior W)ᶜ y = E i)
    (hconnected : ∀ i, IsPreconnected (E i ∩ W))
    {x p q : X}
    (hp : (connectedComponentIn (interior W)ᶜ x ∩ connectedComponentIn W p).Nonempty)
    (hq : (connectedComponentIn (interior W)ᶜ x ∩ connectedComponentIn W q).Nonempty)
    (hne : connectedComponentIn W p ≠ connectedComponentIn W q) :
    IsCompact (connectedComponentIn (interior W)ᶜ x) := by
  apply hK.of_isClosed_subset (isOpen_interior.isClosed_compl.connectedComponentIn x)
  intro y hy
  have hycover : y ∈ K ∪ ⋃ i, E i := hcover (connectedComponentIn_subset _ _ hy)
  rcases hycover with hyK | hyE
  · exact hyK
  · obtain ⟨i, hyi⟩ := mem_iUnion.mp hyE
    have hC : connectedComponentIn (interior W)ᶜ x = E i :=
      (connectedComponentIn_eq hy).trans (hcomponent i y hyi)
    obtain ⟨a, ha, hap⟩ := hp
    obtain ⟨b, hb, hbq⟩ := hq
    have haE : a ∈ E i ∩ W := ⟨hC ▸ ha, connectedComponentIn_subset W p hap⟩
    have hbE : b ∈ E i ∩ W := ⟨hC ▸ hb, connectedComponentIn_subset W q hbq⟩
    have hba : b ∈ connectedComponentIn W a :=
      (hconnected i).subset_connectedComponentIn haE inter_subset_right hbE
    have hbp : b ∈ connectedComponentIn W p := by
      rw [connectedComponentIn_eq hap]
      exact hba
    exact (hne ((connectedComponentIn_eq hbp).trans (connectedComponentIn_eq hbq).symm)).elim


theorem subset_compl_interior_of_frontier_subset_of_components_meet_compl
    {B : Set X} (hW : W ⊆ closure (interior W)) (hfront : frontier B ⊆ frontier W)
    (hmeet : ∀ x ∈ interior W,
      (connectedComponentIn (interior W) x ∩ Bᶜ).Nonempty) :
    W ⊆ (interior B)ᶜ := by
  have hsub : interior W ⊆ Bᶜ := by
    intro x hx
    have hdisj : Disjoint (connectedComponentIn (interior W) x) (frontier Bᶜ) := by
      rw [frontier_compl]
      refine disjoint_left.mpr ?_
      intro y hyC hyB
      exact (hfront hyB).2 (connectedComponentIn_subset (interior W) x hyC)
    have hc := isPreconnected_subset_interior_of_meets_of_disjoint_frontier
      (isPreconnected_connectedComponentIn (F := interior W) (x := x)) (hmeet x hx) hdisj
    exact interior_subset (hc (mem_connectedComponentIn hx))
  apply hW.trans
  rw [← closure_compl]
  exact closure_mono hsub


end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Connected/ComponentFilling.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/FiniteCollarBoundaryAtlas.lean ======
section


noncomputable section

open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

private def productBoundaryChart {n : ℕ} {N M : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
    (e : PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) (N × ℝ) M ∞)
    (q : N) (positive : Bool) :
    PartialDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) M (EuclideanSpace ℝ (Fin (n + 1))) ∞ :=
  (e.symm.trans (PartialDiffeomorph.prod
    (PartialDiffeomorph.extendedChart (I := 𝓡 n) q)
    (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).toPartialDiffeomorph)).trans
      (signedNormalFirstDiffeomorph n positive).toPartialDiffeomorph

private theorem productBoundaryChart_mem_source {n : ℕ} {N M : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
    (e : PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) (N × ℝ) M ∞)
    (q : N) (positive : Bool) (hq : (q, (0 : ℝ)) ∈ e.source) :
    e (q, 0) ∈ (productBoundaryChart e q positive).source := by
  change ((e (q, 0) ∈ e.target ∧
    (e.symm (e (q, 0))).1 ∈ (extChartAt (𝓡 n) q).source ∧ True) ∧ True)
  refine ⟨⟨e.map_source hq, ?_, trivial⟩, trivial⟩
  exact (congrArg Prod.fst (e.left_inv hq)).symm ▸ mem_extChartAt_source q

private theorem productBoundaryChart_zero {n : ℕ} {N M : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
    (e : PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) (N × ℝ) M ∞)
    (q : N) (positive : Bool) (y : M) :
    productBoundaryChart e q positive y 0 =
      if positive then (e.symm y).2 else -(e.symm y).2 := by
  change signedNormalFirstEquiv n positive (_, (e.symm y).2) 0 = _
  exact signedNormalFirstEquiv_zero n positive _

private theorem exists_boundaryChart_of_cylinder_side {n : ℕ} {N M : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
    (e : PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) (N × ℝ) M ∞)
    {r : ℝ} (hr : 0 < r) (hsource : univ ×ˢ Ioo (-r) r ⊆ e.source)
    {K : Set M} (positive : Bool)
    (hside : ∀ q t, t ∈ Ioo (-r) r →
      (e (q, t) ∈ K ↔ 0 ≤ if positive then t else -t))
    (q : N) :
    ∃ φ : PartialDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1))
        M (EuclideanSpace ℝ (Fin (n + 1))) ∞,
      e (q, 0) ∈ φ.source ∧ (∀ y ∈ φ.source, y ∈ K ↔ 0 ≤ φ y 0) ∧
      φ (e (q, 0)) 0 = 0 := by
  let V := e '' (univ ×ˢ Ioo (-r) r)
  have hVo : IsOpen V := e.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (isOpen_univ.prod isOpen_Ioo) hsource
  let φ := PartialDiffeomorph.restrict (productBoundaryChart e q positive) V hVo
  have hqsource : (q, (0 : ℝ)) ∈ e.source :=
    hsource ⟨mem_univ _, neg_lt_zero.mpr hr, hr⟩
  refine ⟨φ, ⟨productBoundaryChart_mem_source e q positive hqsource,
    (q, 0), ⟨mem_univ _, neg_lt_zero.mpr hr, hr⟩, rfl⟩, ?_, ?_⟩
  · intro y hy
    obtain ⟨⟨z, t⟩, ⟨_, ht⟩, hzt⟩ := hy.2
    have hinv : e.symm y = (z, t) := hzt ▸ e.left_inv (hsource ⟨mem_univ _, ht⟩)
    have hcoord : φ y 0 = if positive then t else -t := by
      change productBoundaryChart e q positive y 0 = _
      rw [productBoundaryChart_zero]
      exact congrArg (fun p : N × ℝ => if positive then p.2 else -p.2) hinv
    rw [hcoord, ← hzt]
    exact hside z t ht
  · change productBoundaryChart e q positive (e (q, 0)) 0 = _
    rw [productBoundaryChart_zero]
    have heq := congrArg (fun p : N × ℝ => if positive then p.2 else -p.2)
      (e.left_inv hqsource)
    exact heq.trans (by cases positive <;> simp)

theorem exists_smoothBoundaryAtlas_of_finite_disjoint_collars
    {n : ℕ} {N M ι : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [CompactSpace N] [PreconnectedSpace N]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
    [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M] [Finite ι]
    (e : ι → PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) (N × ℝ) M ∞)
    (hzero : ∀ i q, (q, (0 : ℝ)) ∈ (e i).source)
    (hdisjoint : Pairwise (fun i j => Disjoint
      (range (fun q : N => e i (q, 0))) (range (fun q : N => e j (q, 0)))))
    {K : Set M} (hregular : closure (interior K) = K)
    (hfrontier : frontier K ⊆ ⋃ i, range (fun q : N => e i (q, 0))) :
    ∃ C : SmoothBoundaryAtlas (𝓡 (n + 1)) (n + 1) K,
      ∀ x : K, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ frontier K := by
  classical
  have hcharts : ∀ x : K,
      ∃ φ : PartialDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1))
          M (EuclideanSpace ℝ (Fin (n + 1))) ∞,
        x.val ∈ φ.source ∧ (∀ y ∈ φ.source, y ∈ K ↔ 0 ≤ φ y 0) ∧
        (φ x.val 0 = 0 ↔ x.val ∈ frontier K) := by
    intro x
    by_cases hx : x.val ∈ interior K
    · obtain ⟨φ, hxφ, hφK, hpos⟩ := exists_positiveChart_of_mem_open (n := n + 1) isOpen_interior hx
      refine ⟨φ, hxφ, ?_, ?_⟩
      · exact fun y hy => iff_of_true (interior_subset (hφK hy)) (hpos y hy).le
      · exact iff_of_false (ne_of_gt (hpos x.val hxφ)) (fun hxf => hxf.2 hx)
    · have hxf : x.val ∈ frontier K := ⟨subset_closure x.property, hx⟩
      obtain ⟨i, q, hq⟩ := mem_iUnion.mp (hfrontier hxf)
      obtain ⟨r, σ, hr, hσ, hsource, hside, _⟩ :=
        (frontier_eq_iUnion_of_finite_disjoint_collars
          (fun i => (e i).toOpenPartialHomeomorph) hzero hdisjoint hregular hfrontier).2
          i ⟨x.val, ⟨q, hq⟩, hxf⟩
      have hex : ∃ φ : PartialDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1))
          M (EuclideanSpace ℝ (Fin (n + 1))) ∞,
          e i (q, 0) ∈ φ.source ∧ (∀ y ∈ φ.source, y ∈ K ↔ 0 ≤ φ y 0) ∧
          φ (e i (q, 0)) 0 = 0 := by
        rcases hσ with rfl | rfl
        · refine exists_boundaryChart_of_cylinder_side (e i) hr hsource false ?_ q
          intro z t ht
          have h := hside z t ht
          change e i (z, t) ∈ K ↔ 1 * t ≤ 0 at h
          simpa only [one_mul, Bool.false_eq_true, ↓reduceIte, neg_nonneg] using h
        · refine exists_boundaryChart_of_cylinder_side (e i) hr hsource true ?_ q
          intro z t ht
          have h := hside z t ht
          change e i (z, t) ∈ K ↔ -1 * t ≤ 0 at h
          simpa only [neg_one_mul, ↓reduceIte, neg_nonpos] using h
      obtain ⟨φ, hxφ, hφ, hzφ⟩ := hex
      exact ⟨φ, hq ▸ hxφ, hφ, iff_of_true (hq ▸ hzφ) hxf⟩
  choose φ hmem hiff hz using hcharts
  exact ⟨⟨φ, hmem, hiff⟩, hz⟩

variable {n : ℕ} {N M ι : Type*}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [CompactSpace N] [PreconnectedSpace N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M] [Finite ι]

theorem exists_smoothBoundaryAtlas_union_connectedComponentIn_closed_exterior
    (e : ι → PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) (N × ℝ) M ∞)
    (hzero : ∀ i q, (q, (0 : ℝ)) ∈ (e i).source)
    (hdisjoint : Pairwise (fun i j => Disjoint
      (range (fun q : N => e i (q, 0))) (range (fun q : N => e j (q, 0)))))
    {W : Set M} (hregular : closure (interior W) = W)
    (hfrontier : frontier W = ⋃ i, range (fun q : N => e i (q, 0))) (x : M) :
    let C := connectedComponentIn (interior W)ᶜ x
    C ⊆ interior (W ∪ C) ∧ closure (interior (W ∪ C)) = W ∪ C ∧
      frontier (W ∪ C) =
        ⋃ i ∈ {i | Disjoint (range (fun q : N => e i (q, 0))) C},
          range (fun q : N => e i (q, 0)) ∧
      ∃ atlas : SmoothBoundaryAtlas (𝓡 (n + 1)) (n + 1) (W ∪ C),
        ∀ y : ↥(W ∪ C), atlas.ambientChart y y.val 0 = 0 ↔ y.val ∈ frontier (W ∪ C) := by
  have hWclosed : IsClosed W := hregular ▸ isClosed_closure
  have hEregular : closure (interior ((interior W)ᶜ)) = (interior W)ᶜ := by
    rw [interior_compl, hregular, closure_compl]
  have hEfrontier : frontier ((interior W)ᶜ) = frontier W := by
    rw [frontier_compl]
    simp only [frontier, interior_interior, hregular, hWclosed.closure_eq]
  obtain ⟨atlasE, _⟩ := exists_smoothBoundaryAtlas_of_finite_disjoint_collars e hzero
    hdisjoint hEregular (hEfrontier.symm ▸ hfrontier.subset)
  let _ := atlasE.toChartedSpace
  let _ := atlasE.isManifold
  let _ : LocallyConnectedSpace ↥((interior W)ᶜ) :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (n + 1)) ↥((interior W)ᶜ)
  have hfill := connectedComponentIn_closed_exterior_subset_interior_union (W := W) x
  have hreg := closure_interior_union_connectedComponentIn_closed_exterior hregular x
  have hconn (i : ι) : IsPreconnected (range (fun q : N => e i (q, 0))) := by
    apply isPreconnected_range
    exact (e i).contMDiffOn_toFun.continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const) (hzero i)
  have hfront := frontier_union_connectedComponentIn_closed_exterior_eq_iUnion
    (fun i => range (fun q : N => e i (q, 0))) hconn hfrontier x
  refine ⟨hfill, hreg, hfront, ?_⟩
  exact exists_smoothBoundaryAtlas_of_finite_disjoint_collars e hzero hdisjoint hreg
    (fun y hy => hfrontier.subset
      ((frontier_union_connectedComponentIn_closed_exterior x).subset hy).1)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/FiniteCollarBoundaryAtlas.lean ======
