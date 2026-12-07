-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/BallIntersectionDensity.lean, DifferentialGeometry/Topology/PiecewiseLinear/CellAttachment.lean, DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodCellAttachment.lean, DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodEdge.lean, DifferentialGeometry/Topology/SimplicialComplex/FaceFiltration.lean, DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodFiltration.lean, DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodMaximalCell.lean, DifferentialGeometry/Topology/PiecewiseLinear/PrismSide.lean, DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodTriangle.lean, DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodHandleAttachment.lean, DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodHandleFiltration.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.SubcomplexBallGluing
import Submission.DG.Topology.PiecewiseLinear.ManifoldInteriorDensity
import Submission.DG.Topology.PiecewiseLinear.ManifoldWithBoundary
import Submission.DG.Topology.Attachment.Basic
import Submission.DG.Topology.PiecewiseLinear.DerivedNeighborhoodCellFrontier
import Submission.DG.Topology.Attachment.Union
import Submission.DG.Topology.PiecewiseLinear.BoundaryDerivedNeighborhood
import Submission.DG.Topology.PiecewiseLinear.CylindricalDiagram
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Data.List.NodupEquivFin
import Submission.DG.Topology.PiecewiseLinear.PrismBoundary
import Submission.DG.Topology.PiecewiseLinear.PLHomeomorphTopology
import Submission.DG.Topology.PiecewiseLinear.CylinderEndMap

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BallIntersectionDensity.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.subset_closure_sdiff_iUnion_of_isPLBall_inter
    {n : ℕ} {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    {A : Set E} (hA : IsPLBall (n + 1) A) (hAK : A ⊆ K.space)
    {ι : Type*} (D : ι → Set E) (hD : ∀ i, IsPLBall (n + 1) (D i))
    (hDK : ∀ i, D i ⊆ K.space) (hI : ∀ i, IsPLBall n (A ∩ D i)) :
    A ⊆ closure (K.space \ ⋃ i, D i) := by
  classical
  obtain ⟨L, hfin, hspace⟩ := hA.isPolyhedron.exists_simplicialComplex
  let _ : Finite L.faces := hfin.to_subtype
  have hL : IsPLBall (n + 1) L.space := hspace.symm ▸ hA
  have hLman := hL.isCombinatorialManifoldWithBoundary
  have hdense := hLman.space_subset_closure_sdiff_boundaryComplex_space
  rw [hspace] at hdense
  apply hdense.trans (closure_mono ?_)
  rintro x ⟨hxA, hxB⟩
  refine ⟨hAK hxA, ?_⟩
  intro hxD
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hxD
  apply hxB
  exact hK.inter_subset_boundaryComplex_of_isPLBall L hL
    (hspace.symm ▸ hAK) (hD i) (hDK i) (hspace.symm ▸ hI i) ⟨hspace.symm ▸ hxA, hxi⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BallIntersectionDensity.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CellAttachment.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Classical in
def IsPLCellAttachment (n : ℕ) (P B : Set F) (L : Geometry.SimplicialComplex ℝ E)
    (C N : Set E) : Prop :=
  IsPLBall n P ∧ B ⊆ P ∧
    ∃ g : F → E, IsPLHomeomorphOn g P C ∧ IsPLHomeomorphOn g B (C ∩ L.space) ∧
      let A : Set P := {z | z.val ∈ B}
      ∃ φ : A → L.space, IsClosedEmbedding φ ∧
        (∀ z, (φ z : E) = g z.val.val) ∧
        (∀ z, (φ z : E) ∈ (boundaryComplex n L).space) ∧
        ∃ e : AdjunctionSpace (Subtype.val : A → P) φ ≃ₜ N,
          (∀ x, (e (adjunctionLower φ x) : E) = x) ∧
          ∀ z, (e (adjunctionCell Subtype.val φ z) : E) = g z.val

theorem IsPLCellAttachment.nonempty {n : ℕ} {P B : Set F}
    {L : Geometry.SimplicialComplex ℝ E} {C N : Set E}
    (h : IsPLCellAttachment n P B L C N) : C.Nonempty := by
  obtain ⟨hP, _, g, hg, _⟩ := h
  obtain ⟨x, hx⟩ := hP.nonempty
  exact ⟨g x, hg.bijOn.mapsTo hx⟩

theorem IsPLCellAttachment.cell_subset {n : ℕ} {P B : Set F}
    {L : Geometry.SimplicialComplex ℝ E} {C N : Set E}
    (h : IsPLCellAttachment n P B L C N) : C ⊆ N := by
  obtain ⟨_, _, g, hg, _, φ, _, _, _, e, _, he⟩ := h
  intro x hx
  obtain ⟨z, hz, rfl⟩ := hg.bijOn.surjOn hx
  exact he ⟨z, hz⟩ ▸ (e (adjunctionCell Subtype.val φ ⟨z, hz⟩)).property

theorem IsPLCellAttachment.lower_subset {n : ℕ} {P B : Set F}
    {L : Geometry.SimplicialComplex ℝ E} {C N : Set E}
    (h : IsPLCellAttachment n P B L C N) : L.space ⊆ N := by
  obtain ⟨_, _, _, _, _, φ, _, _, _, e, he, _⟩ := h
  intro x hx
  have hxe : (e (adjunctionLower φ ⟨x, hx⟩) : E) = x := he ⟨x, hx⟩
  exact hxe ▸ (e (adjunctionLower φ ⟨x, hx⟩)).property

open Classical in
def IsPLThreeHandleAttachment (k : Fin 4) (L : Geometry.SimplicialComplex ℝ E)
    (C N : Set E) : Prop :=
  match k.val with
  | 0 => IsPLCellAttachment 3 (Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) ∅ L C N
  | 1 => IsPLCellAttachment 3 (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1)
      (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)) L C N
  | 2 => IsPLCellAttachment 3 (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1)
      (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) L C N
  | _ => IsPLCellAttachment 3 (Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) (stdSimplexBoundary 3) L C N

open Classical in
def IsPLCellAttachmentWith (n : ℕ) (P B : Set F) (L : Geometry.SimplicialComplex ℝ E)
    (C N : Set E) (g : F → E) : Prop :=
  IsPLBall n P ∧ B ⊆ P ∧ IsPLHomeomorphOn g P C ∧ IsPLHomeomorphOn g B (C ∩ L.space) ∧
    let A : Set P := {z | z.val ∈ B}
    ∃ φ : A → L.space, IsClosedEmbedding φ ∧
      (∀ z, (φ z : E) = g z.val.val) ∧
      (∀ z, (φ z : E) ∈ (boundaryComplex n L).space) ∧
      ∃ e : AdjunctionSpace (Subtype.val : A → P) φ ≃ₜ N,
        (∀ x, (e (adjunctionLower φ x) : E) = x) ∧
        ∀ z, (e (adjunctionCell Subtype.val φ z) : E) = g z.val

theorem IsPLCellAttachment.exists_isPLCellAttachmentWith {n : ℕ} {P B : Set F}
    {L : Geometry.SimplicialComplex ℝ E} {C N : Set E}
    (h : IsPLCellAttachment n P B L C N) : ∃ g : F → E, IsPLCellAttachmentWith n P B L C N g := by
  obtain ⟨hP, hBP, g, hg, hgB, hrest⟩ := h
  exact ⟨g, hP, hBP, hg, hgB, hrest⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CellAttachment.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodCellAttachment.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
theorem exists_derivedNeighborhoodCell_attachment
    {n : ℕ} (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 2) K) (hLK : L.faces ⊆ K.faces)
    {s : Finset E} (hs : s ∈ K.faces) (hsL : s ∉ L.faces)
    (hproper : ∀ t : Finset E, t.Nonempty → t ⊂ s → t ∈ L.faces)
    {P : Set F} (A : Set P) {g : F → E}
    (hg : IsPLHomeomorphOn g P (derivedNeighborhoodCell K s).space)
    (htrace : (fun z : P => g z.val) '' A =
      (derivedNeighborhoodCell K s).space ∩ (derivedNeighborhood K L).space) :
    ∃ φ : A → (derivedNeighborhood K L).space, IsClosedEmbedding φ ∧
      (∀ z, (φ z : E) = g z.val.val) ∧
      (∀ z, (φ z : E) ∈ (boundaryComplex (n + 2) (derivedNeighborhood K L)).space) ∧
      ∃ e : AdjunctionSpace (Subtype.val : A → P) φ ≃ₜ
          (derivedNeighborhood K (subcomplexGeneratedBy K (insert s L.faces))).space,
        (∀ x, (e (adjunctionLower φ x) : E) = x) ∧
        ∀ z, (e (adjunctionCell Subtype.val φ z) : E) = g z.val := by
  classical
  let C := derivedNeighborhoodCell K s
  let N := derivedNeighborhood K L
  let _ : Finite N.faces := (derivedNeighborhood_faces_finite K L).to_subtype
  have hP : IsPLBall (n + 2) P :=
    (hK.isPLBall_derivedNeighborhoodCell hs).of_isPLHomeomorphOn hg.symm
  let _ : CompactSpace P := isCompact_iff_compactSpace.mp hP.isPolyhedron.isCompact
  let c : P → E := fun z => g z.val
  have hc : Continuous c :=
    continuousOn_iff_continuous_domRestrict.mp hg.isPiecewiseAffineOn.continuousOn
  have hci : Function.Injective c := fun x y h =>
    Subtype.ext (hg.bijOn.injOn x.property y.property h)
  have hpre (z : P) : c z ∈ N.space ↔ z ∈ A := by
    constructor
    · intro hz
      have hx : c z ∈ c '' A :=
        htrace.symm ▸ ⟨hg.bijOn.mapsTo z.property, hz⟩
      obtain ⟨w, hw, hwz⟩ := hx
      exact hci hwz ▸ hw
    · intro hz
      exact (htrace ▸ (mem_image_of_mem c hz)).2
  have hclosed : IsClosed N.space := (isPolyhedron_space N).isClosed
  have hA : IsClosed A := by
    have heq : A = c ⁻¹' N.space := Set.ext fun z => (hpre z).symm
    rw [heq]
    exact hclosed.preimage hc
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp hA.isCompact
  let φ : A → N.space := fun z => ⟨c z.val, (hpre z.val).mpr z.property⟩
  have hφcont : Continuous φ := (hc.comp continuous_subtype_val).subtype_mk _
  have hφinj : Function.Injective φ := fun x y h =>
    Subtype.ext (hci (congrArg Subtype.val h))
  have hboundary (z : P) (hz : c z ∈ N.space) : z ∈ range (Subtype.val : A → P) :=
    ⟨⟨z, (hpre z).mp hz⟩, rfl⟩
  let e := adjunctionHomeomorphUnionImage (Subtype.val : A → P) φ c
    (fun _ => rfl) hci hc hboundary hclosed
  have hrange : range c = C.space := by
    apply Subset.antisymm
    · rintro _ ⟨z, rfl⟩
      exact hg.bijOn.mapsTo z.property
    · intro x hx
      obtain ⟨z, hz, hzx⟩ := hg.bijOn.surjOn hx
      exact ⟨⟨z, hz⟩, hzx⟩
  have hnext := derivedNeighborhood_space_of_insert_face K L hLK hs hproper
  have htarget : N.space ∪ range c =
      (derivedNeighborhood K (subcomplexGeneratedBy K (insert s L.faces))).space := by
    rw [hrange, hnext]
    exact union_comm _ _
  refine ⟨φ, hφcont.isClosedEmbedding hφinj, fun _ => rfl, ?_,
    e.trans (Homeomorph.setCongr htarget), ?_, ?_⟩
  · intro z
    apply derivedNeighborhoodCell_inter_subset_boundary_derivedNeighborhood K L hK hLK hs hsL
    exact ⟨hg.bijOn.mapsTo z.val.property, (φ z).property⟩
  · intro x
    exact congrArg Subtype.val
      (adjunctionHomeomorphUnionImage_lower _ φ c (fun _ => rfl) hci hc hboundary hclosed x)
  · intro z
    rfl

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodCellAttachment.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodEdge.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem disjoint_derivedNeighborhoodCell_of_card_eq
    (K : Geometry.SimplicialComplex ℝ E) {s t : Finset E}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hcard : s.card = t.card) (hne : s ≠ t) :
    Disjoint (derivedNeighborhoodCell K s).space (derivedNeighborhoodCell K t).space :=
  disjoint_derivedNeighborhoodCell_space K hs ht
    (fun h => hne (Finset.eq_of_subset_of_card_le h hcard.ge))
    (fun h => hne (Finset.eq_of_subset_of_card_le h hcard.le).symm)

open Classical in
theorem derivedNeighborhoodCell_edge_inter_iUnion
    (K : Geometry.SimplicialComplex ℝ E) {a b : E} (hab : a ≠ b)
    (he : {a, b} ∈ K.faces) (d : Finset (Finset E))
    (hd : ∀ s ∈ d, s ∈ K.faces ∧ s.card ≤ 2) (hed : {a, b} ∉ d)
    (ha : {a} ∈ d) (hb : {b} ∈ d) :
    (derivedNeighborhoodCell K {a, b}).space ∩
        (⋃ s ∈ d, (derivedNeighborhoodCell K s).space) =
      (derivedNeighborhoodCell K {a, b}).space ∩ (derivedNeighborhoodCell K {a}).space ∪
        (derivedNeighborhoodCell K {a, b}).space ∩ (derivedNeighborhoodCell K {b}).space := by
  classical
  apply Subset.antisymm
  · rintro x ⟨hxe, hx⟩
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
    have hne : s ≠ {a, b} := fun h => hed (h ▸ hs)
    have hsub : s ⊆ {a, b} := by
      rcases subset_or_subset_of_nonempty_derivedNeighborhoodCell_inter K
        (hd s hs).1 he ⟨x, hxs, hxe⟩ with h | h
      · exact h
      · exact (hne (Finset.eq_of_subset_of_card_le h
          (by simpa [hab] using (hd s hs).2)).symm).elim
    have hvertices : s = {a} ∨ s = {b} := by
      obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces (hd s hs).1
      have hv' : v = a ∨ v = b := by simpa using hsub hv
      rcases hv' with hva | hvb
      · have has : a ∈ s := hva ▸ hv
        left
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨has, fun w hw => ?_⟩
        have hw' : w = a ∨ w = b := by simpa using hsub hw
        rcases hw' with hwa | hwb
        · exact hwa
        · have hbs : b ∈ s := hwb ▸ hw
          exact (hne (Finset.Subset.antisymm hsub
            (Finset.insert_subset_iff.mpr ⟨has, Finset.singleton_subset_iff.mpr hbs⟩))).elim
      · have hbs : b ∈ s := hvb ▸ hv
        right
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨hbs, fun w hw => ?_⟩
        have hw' : w = a ∨ w = b := by simpa using hsub hw
        rcases hw' with hwa | hwb
        · have has : a ∈ s := hwa ▸ hw
          exact (hne (Finset.Subset.antisymm hsub
            (Finset.insert_subset_iff.mpr ⟨has, Finset.singleton_subset_iff.mpr hbs⟩))).elim
        · exact hwb
    rcases hvertices with rfl | rfl
    · exact Or.inl ⟨hxe, hxs⟩
    · exact Or.inr ⟨hxe, hxs⟩
  · rintro x (⟨hxe, hxa⟩ | ⟨hxe, hxb⟩)
    · exact ⟨hxe, mem_iUnion₂.mpr ⟨{a}, ha, hxa⟩⟩
    · exact ⟨hxe, mem_iUnion₂.mpr ⟨{b}, hb, hxb⟩⟩

open Classical in
theorem exists_isPLHomeomorphOn_derivedNeighborhoodCell_edge
    [FiniteDimensional ℝ E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {a b : E} (hab : a ≠ b)
    (he : {a, b} ∈ K.faces) :
    ∃ g : (Fin 3 → ℝ) × ℝ → E,
      IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc 0 1)
        (derivedNeighborhoodCell K {a, b}).space ∧
      g '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ {0}) =
        (derivedNeighborhoodCell K {a, b}).space ∩ (derivedNeighborhoodCell K {a}).space ∧
      g '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ {1}) =
        (derivedNeighborhoodCell K {a, b}).space ∩ (derivedNeighborhoodCell K {b}).space := by
  classical
  have ha : {a} ∈ K.faces := K.down_closed he (by simp) (Finset.singleton_nonempty a)
  have hb : {b} ∈ K.faces := K.down_closed he (by simp) (Finset.singleton_nonempty b)
  have hea : ({a, b} : Finset E) ≠ {a} := by simpa [Finset.ext_iff] using hab.symm
  have heb : ({a, b} : Finset E) ≠ {b} := by simpa [Finset.ext_iff] using hab
  have hDa := hK.isPLBall_derivedNeighborhoodCell_inter he ha hea (Or.inr (by simp))
  have hDb := hK.isPLBall_derivedNeighborhoodCell_inter he hb heb (Or.inr (by simp))
  have hdis := disjoint_derivedNeighborhoodCell_of_card_eq K ha hb
    (by simp) (by simpa using hab)
  obtain ⟨f, hf⟩ := hDa
  let _ : Finite (derivedNeighborhoodCell K {a, b}).faces :=
    (derivedNeighborhoodCell_faces_finite K _).to_subtype
  obtain ⟨g, hg, hg0, hg1⟩ := exists_isPLHomeomorphOn_prism_map_ends
    (isPLBall_stdSimplex 2) (by norm_num : (0 : ℝ) < 1)
    (derivedNeighborhoodCell K {a, b}) (hK.isPLBall_derivedNeighborhoodCell he)
    (hK.derivedNeighborhoodCell_inter_subset_boundaryComplex he ha hea) hDb
    (hK.derivedNeighborhoodCell_inter_subset_boundaryComplex he hb heb)
    (hdis.mono inter_subset_right inter_subset_right) hf
  refine ⟨g, hg, ?_, hg1⟩
  have h0 : EqOn (g ∘ fun x => (x, (0 : ℝ))) f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) := hg0
  rw [← (isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_prod_const (0 : ℝ) |>.image_eq,
    image_image]
  exact h0.image_eq.trans hf.image_eq

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodEdge.lean ======

-- ====== begin DifferentialGeometry/Topology/SimplicialComplex/FaceFiltration.lean ======
section


open Set

namespace DifferentialGeometry.Topology.SimplicialComplex

variable {ι : Type*}

theorem exists_face_enumeration_monotone_card (K : PreAbstractSimplicialComplex ι)
    [Finite K.faces] :
    ∃ n : ℕ, ∃ e : Fin n ≃ K.faces, Monotone fun i => (e i).val.card := by
  classical
  let _ : Fintype K.faces := Fintype.ofFinite _
  let r : K.faces → K.faces → Prop := fun a b => a.val.card ≤ b.val.card
  let _ : Std.Total r := ⟨fun a b => le_total _ _⟩
  let _ : IsTrans K.faces r := ⟨fun _ _ _ h h' => h.trans h'⟩
  let _ : Std.Refl r := ⟨fun _ => le_rfl⟩
  let l := (Finset.univ : Finset K.faces).toList.mergeSort (r · ·)
  have hnd : l.Nodup := (Finset.nodup_toList _).mergeSort
  have hall (s : K.faces) : s ∈ l :=
    (List.mergeSort_perm _ _).mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ s))
  let e := List.Nodup.getEquivOfForallMemList l hnd hall
  have hpair : l.Pairwise r := List.pairwise_mergeSort' r _
  exact ⟨l.length, e, fun _ _ h => hpair.rel_get_of_le h⟩

variable (K : PreAbstractSimplicialComplex ι) {n : ℕ} (e : Fin n ≃ K.faces)
  (he : Monotone fun i => (e i).val.card)

include he in
theorem index_lt_of_face_ssubset {s t : K.faces} (hst : s.val ⊂ t.val) :
    e.symm s < e.symm t := by
  by_contra h
  have hle := he (le_of_not_gt h)
  dsimp only at hle
  rw [e.apply_symm_apply, e.apply_symm_apply] at hle
  exact (Finset.card_lt_card hst).not_ge hle

def facePrefix (m : ℕ) : PreAbstractSimplicialComplex ι where
  faces := {s | ∃ i : Fin n, i.val < m ∧ (e i).val = s}
  isRelLowerSet_faces := by
    rintro s ⟨i, hi, rfl⟩
    refine ⟨(K.isRelLowerSet_faces (e i).property).1, ?_⟩
    intro t hts ht
    have htK : t ∈ K.faces := (K.isRelLowerSet_faces (e i).property).2 hts ht
    by_cases hti : t = (e i).val
    · exact ⟨i, hi, hti.symm⟩
    · have hlt := index_lt_of_face_ssubset K e he
        (s := ⟨t, htK⟩) (t := e i) (Finset.ssubset_iff_subset_ne.mpr ⟨hts, hti⟩)
      rw [e.symm_apply_apply] at hlt
      exact ⟨e.symm ⟨t, htK⟩, Nat.lt_trans hlt hi, congrArg Subtype.val (e.apply_symm_apply _)⟩

@[simp]
theorem mem_facePrefix_iff {m : ℕ} {s : Finset ι} :
    s ∈ (facePrefix K e he m).faces ↔ ∃ i : Fin n, i.val < m ∧ (e i).val = s := Iff.rfl

theorem facePrefix_le (m : ℕ) : facePrefix K e he m ≤ K := by
  rintro s ⟨i, _, rfl⟩
  exact (e i).property

@[simp]
theorem facePrefix_zero : facePrefix K e he 0 = ⊥ := by
  ext s
  simp only [mem_facePrefix_iff, not_lt_zero, false_and, exists_false]
  rfl

@[simp]
theorem facePrefix_last : facePrefix K e he n = K := by
  ext s
  constructor
  · intro hs
    exact facePrefix_le K e he n hs
  · intro hs
    exact ⟨e.symm ⟨s, hs⟩, (e.symm ⟨s, hs⟩).isLt, congrArg Subtype.val (e.apply_symm_apply _)⟩

theorem facePrefix_monotone : Monotone (facePrefix K e he) := by
  rintro i j hij s ⟨k, hk, rfl⟩
  exact ⟨k, hk.trans_le hij, rfl⟩

theorem notMem_facePrefix_self (i : Fin n) : (e i).val ∉ (facePrefix K e he i.val).faces := by
  rintro ⟨j, hj, hji⟩
  have hij := congrArg Fin.val (e.injective (Subtype.ext hji))
  omega

theorem mem_facePrefix_of_ssubset (i : Fin n) {s : Finset ι}
    (hs : s.Nonempty) (hsi : s ⊂ (e i).val) : s ∈ (facePrefix K e he i.val).faces := by
  have hsK := (K.isRelLowerSet_faces (e i).property).2 hsi.le hs
  have hlt := index_lt_of_face_ssubset K e he (s := ⟨s, hsK⟩) (t := e i) hsi
  rw [e.symm_apply_apply] at hlt
  exact ⟨e.symm ⟨s, hsK⟩, hlt, congrArg Subtype.val (e.apply_symm_apply _)⟩

theorem card_le_of_mem_facePrefix (i : Fin n) {s : Finset ι}
    (hs : s ∈ (facePrefix K e he i.val).faces) : s.card ≤ (e i).val.card := by
  obtain ⟨j, hj, rfl⟩ := hs
  exact he hj.le

theorem facePrefix_succ_faces (i : Fin n) :
    (facePrefix K e he (i.val + 1)).faces = insert (e i).val (facePrefix K e he i.val).faces := by
  ext s
  constructor
  · rintro ⟨j, hj, hjs⟩
    by_cases hji : j = i
    · exact Or.inl (hjs.symm.trans (congrArg (fun k => (e k).val) hji))
    · have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
      exact Or.inr ⟨j, by omega, hjs⟩
  · rintro (rfl | ⟨j, hj, hjs⟩)
    · exact ⟨i, Nat.lt_succ_self _, rfl⟩
    · exact ⟨j, Nat.lt_succ_of_lt hj, hjs⟩

section Geometry

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  (K : Geometry.SimplicialComplex 𝕜 E) {n : ℕ} (e : Fin n ≃ K.faces)
  (he : Monotone fun i => (e i).val.card)

def geometricFacePrefix (m : ℕ) : Geometry.SimplicialComplex 𝕜 E where
  toPreAbstractSimplicialComplex := facePrefix K.toPreAbstractSimplicialComplex e he m
  indep hs := K.indep (facePrefix_le K.toPreAbstractSimplicialComplex e he m hs)
  inter_subset_convexHull hs ht := K.inter_subset_convexHull
    (facePrefix_le K.toPreAbstractSimplicialComplex e he m hs)
    (facePrefix_le K.toPreAbstractSimplicialComplex e he m ht)

theorem geometricFacePrefix_faces (m : ℕ) :
    (geometricFacePrefix K e he m).faces =
      (facePrefix K.toPreAbstractSimplicialComplex e he m).faces :=
  rfl

theorem geometricFacePrefix_le (m : ℕ) : geometricFacePrefix K e he m ≤ K :=
  facePrefix_le K.toPreAbstractSimplicialComplex e he m

@[simp]
theorem geometricFacePrefix_last : geometricFacePrefix K e he n = K := by
  ext s
  change s ∈ (facePrefix K.toPreAbstractSimplicialComplex e he n).faces ↔ s ∈ K.faces
  rw [facePrefix_last]

end Geometry

end DifferentialGeometry.Topology.SimplicialComplex
end
-- ====== end DifferentialGeometry/Topology/SimplicialComplex/FaceFiltration.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodFiltration.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Topology.SimplicialComplex
  (exists_face_enumeration_monotone_card geometricFacePrefix geometricFacePrefix_faces
    geometricFacePrefix_le geometricFacePrefix_last facePrefix facePrefix_zero facePrefix_le
    facePrefix_monotone facePrefix_succ_faces notMem_facePrefix_self mem_facePrefix_of_ssubset
    card_le_of_mem_facePrefix)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : Geometry.SimplicialComplex ℝ E) {m : ℕ} (e : Fin m ≃ K.faces)
  (he : Monotone fun i => (e i).val.card)

theorem geometricFacePrefix_succ (i : Fin m) :
    geometricFacePrefix K e he (i.val + 1) =
      subcomplexGeneratedBy K (insert (e i).val (geometricFacePrefix K e he i.val).faces) := by
  ext s
  rw [geometricFacePrefix_faces, facePrefix_succ_faces]
  constructor
  · rintro (rfl | hs)
    · exact ⟨(e i).val, ⟨(e i).property, Or.inl rfl⟩,
        Finset.Subset.refl _, K.nonempty_of_mem_faces (e i).property⟩
    · exact ⟨s, ⟨geometricFacePrefix_le K e he i.val hs, Or.inr hs⟩,
        Finset.Subset.refl _, (geometricFacePrefix K e he i.val).nonempty_of_mem_faces hs⟩
  · rintro ⟨t, ⟨_, ht⟩, hst, hs⟩
    rcases ht with rfl | ht
    · by_cases hsi : s = (e i).val
      · exact Or.inl hsi
      · exact Or.inr (mem_facePrefix_of_ssubset K.toPreAbstractSimplicialComplex e he i hs
          (Finset.ssubset_iff_subset_ne.mpr ⟨hst, hsi⟩))
    · exact Or.inr ((geometricFacePrefix K e he i.val).down_closed ht hst hs)

open Classical in
theorem derivedNeighborhood_geometricFacePrefix_zero :
    (derivedNeighborhood K (geometricFacePrefix K e he 0)).space = ∅ := by
  classical
  rw [← iUnion_derivedNeighborhoodCell_space K _ (geometricFacePrefix_le K e he 0),
    geometricFacePrefix_faces, facePrefix_zero]
  change (⋃ s ∈ (∅ : Set (Finset E)), (derivedNeighborhoodCell K s).space) = ∅
  simp

open Classical in
theorem derivedNeighborhood_geometricFacePrefix_last :
    (derivedNeighborhood K (geometricFacePrefix K e he m)).space = K.space := by
  classical
  rw [geometricFacePrefix_last]
  refine Subset.antisymm (derivedNeighborhood_space_subset K K) ?_
  rw [← iUnion_derivedNeighborhoodCell_space K K Subset.rfl]
  exact space_subset_iUnion_derivedNeighborhoodCell_space K K Subset.rfl

open Classical in
theorem derivedNeighborhood_geometricFacePrefix_succ (i : Fin m) :
    (derivedNeighborhood K (geometricFacePrefix K e he (i.val + 1))).space =
      (derivedNeighborhood K (geometricFacePrefix K e he i.val)).space ∪
        (derivedNeighborhoodCell K (e i).val).space := by
  classical
  rw [geometricFacePrefix_succ, derivedNeighborhood_space_of_insert_face K _
    (geometricFacePrefix_le K e he i.val) (e i).property
    (fun _ ht hti => mem_facePrefix_of_ssubset K.toPreAbstractSimplicialComplex e he i ht hti)]
  exact union_comm _ _

open Classical in
theorem derivedNeighborhood_geometricFacePrefix_monotone :
    Monotone fun i => (derivedNeighborhood K (geometricFacePrefix K e he i)).space := by
  classical
  intro i j hij
  dsimp only
  rw [← iUnion_derivedNeighborhoodCell_space K _ (geometricFacePrefix_le K e he i),
    ← iUnion_derivedNeighborhoodCell_space K _ (geometricFacePrefix_le K e he j)]
  intro x hx
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨s, facePrefix_monotone K.toPreAbstractSimplicialComplex e he hij hs, hxs⟩

open Classical in
theorem exists_derivedNeighborhood_filtration [FiniteDimensional ℝ E] [Finite K.faces]
    {n : ℕ} (hK : IsCombinatorialManifoldWithBoundary (n + 2) K) :
    ∃ m : ℕ, ∃ e : Fin m ≃ K.faces, ∃ he : Monotone (fun i => (e i).val.card),
      let L := geometricFacePrefix K e he
      let N := fun i => derivedNeighborhood K (L i)
      (N 0).space = ∅ ∧ (N m).space = K.space ∧ Monotone (fun i => (N i).space) ∧
        (∀ i, IsCombinatorialManifoldWithBoundary (n + 2) (N i)) ∧
        ∀ i : Fin m, (e i).val ∉ (L i.val).faces ∧
          (∀ t : Finset E, t.Nonempty → t ⊂ (e i).val → t ∈ (L i.val).faces) ∧
          (∀ t ∈ (L i.val).faces, t.card ≤ (e i).val.card) ∧
          L (i.val + 1) = subcomplexGeneratedBy K (insert (e i).val (L i.val).faces) ∧
          (N (i.val + 1)).space = (N i.val).space ∪ (derivedNeighborhoodCell K (e i).val).space ∧
          (derivedNeighborhoodCell K (e i).val).space ∩ (N i.val).space ⊆
            (boundaryComplex (n + 2) (N i.val)).space := by
  classical
  obtain ⟨m, e, he⟩ := exists_face_enumeration_monotone_card K.toPreAbstractSimplicialComplex
  refine ⟨m, e, he, derivedNeighborhood_geometricFacePrefix_zero K e he,
    derivedNeighborhood_geometricFacePrefix_last K e he,
    derivedNeighborhood_geometricFacePrefix_monotone K e he,
    fun i => hK.derivedNeighborhood _, ?_⟩
  intro i
  have hnot := notMem_facePrefix_self K.toPreAbstractSimplicialComplex e he i
  exact ⟨hnot,
    fun _ ht hti => mem_facePrefix_of_ssubset K.toPreAbstractSimplicialComplex e he i ht hti,
    fun _ ht => card_le_of_mem_facePrefix K.toPreAbstractSimplicialComplex e he i ht,
    geometricFacePrefix_succ K e he i, derivedNeighborhood_geometricFacePrefix_succ K e he i,
    derivedNeighborhoodCell_inter_subset_boundary_derivedNeighborhood K _ hK
      (geometricFacePrefix_le K e he i.val) (e i).property hnot⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodFiltration.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodMaximalCell.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem derivedNeighborhoodCell_inter_derivedNeighborhood_eq_boundaryComplex_of_maximal
    {n : ℕ} (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold (n + 2) K) (hLK : L.faces ⊆ K.faces)
    {s : Finset E} (hs : s ∈ K.faces) (hmax : ∀ t ∈ K.faces, s ⊆ t → s = t)
    (hsL : s ∉ L.faces)
    (hproper : ∀ t : Finset E, t.Nonempty → t ⊂ s → t ∈ L.faces) :
    (derivedNeighborhoodCell K s).space ∩ (derivedNeighborhood K L).space =
      (boundaryComplex (n + 2) (derivedNeighborhoodCell K s)).space := by
  classical
  rw [boundaryComplex_derivedNeighborhoodCell_space K hK hs,
    ← iUnion_derivedNeighborhoodCell_space K L hLK]
  apply Subset.antisymm
  · rintro x ⟨hxs, hxL⟩
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hxL
    exact ⟨hxs, mem_iUnion₂.mpr ⟨t, ⟨hLK ht, fun h => hsL (h ▸ ht)⟩, hxt⟩⟩
  · rintro x ⟨hxs, hxR⟩
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hxR
    have hts : t ⊆ s := by
      rcases subset_or_subset_of_nonempty_derivedNeighborhoodCell_inter K
        hs ht.1 ⟨x, hxs, hxt⟩ with h | h
      · exact (ht.2 (hmax t ht.1 h).symm).elim
      · exact h
    exact ⟨hxs, mem_iUnion₂.mpr ⟨t,
      hproper t (K.nonempty_of_mem_faces ht.1)
        (Finset.ssubset_iff_subset_ne.mpr ⟨hts, ht.2⟩), hxt⟩⟩

open Classical in
theorem exists_isPLHomeomorphOn_derivedNeighborhoodCell_maximal
    {n : ℕ} (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold (n + 2) K) (hLK : L.faces ⊆ K.faces)
    {s : Finset E} (hs : s ∈ K.faces) (hmax : ∀ t ∈ K.faces, s ⊆ t → s = t)
    (hsL : s ∉ L.faces)
    (hproper : ∀ t : Finset E, t.Nonempty → t ⊂ s → t ∈ L.faces) :
    ∃ g : (Fin (n + 3) → ℝ) → E,
      IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 3)))
        (derivedNeighborhoodCell K s).space ∧
      IsPLHomeomorphOn g (stdSimplexBoundary (n + 2))
        ((derivedNeighborhoodCell K s).space ∩ (derivedNeighborhood K L).space) := by
  classical
  let C := derivedNeighborhoodCell K s
  let _ : Finite C.faces := (derivedNeighborhoodCell_faces_finite K s).to_subtype
  obtain ⟨g, hg⟩ := hK.isCombinatorialManifoldWithBoundary.isPLBall_derivedNeighborhoodCell hs
  have hB := boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex C hg
  rw [simplexBoundary_stdVertices_space] at hB
  refine ⟨g, hg, ?_⟩
  rw [derivedNeighborhoodCell_inter_derivedNeighborhood_eq_boundaryComplex_of_maximal
    K L hK hLK hs hmax hsL hproper]
  change IsPLHomeomorphOn g (stdSimplexBoundary (n + 2)) (boundaryComplex (n + 2) C).space
  rw [hB]
  have hpoly : IsPolyhedron (stdSimplexBoundary (n + 2)) := by
    rw [← simplexBoundary_stdVertices_space (n + 1)]
    exact (isPLSphere_simplexBoundary_std (n + 1)).isPolyhedron
  exact hg.restrict hpoly (fun _ hx => hx.1)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodMaximalCell.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PrismSide.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
theorem IsPLHomeomorphOn.image_prism_side
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces] (hL : IsPLBall 2 L.space)
    (K : Geometry.SimplicialComplex ℝ F) [Finite K.faces] {a b : ℝ} (hab : a < b)
    {g : E × ℝ → F} (hg : IsPLHomeomorphOn g (L.space ×ˢ Icc a b) K.space) :
    g '' ((boundaryComplex 2 L).space ×ˢ Icc a b) =
      closure ((boundaryComplex 3 K).space \
        (g '' (L.space ×ˢ {a}) ∪ g '' (L.space ×ˢ {b}))) := by
  classical
  let _ : DecidableEq (E × ℝ) := Classical.decEq _
  have hprod : IsPLBall 3 (L.space ×ˢ Icc a b) :=
    isPLBall_three_prod hL (isPLBall_Icc hab)
  obtain ⟨R, hfin, hspace⟩ := hprod.isPolyhedron.exists_simplicialComplex
  let _ : Finite R.faces := hfin.to_subtype
  let _ : Finite (boundaryComplex 2 L).faces := (boundaryComplex_faces_finite 2 L).to_subtype
  have hR : IsPLBall 3 R.space := hspace.symm ▸ hprod
  have hmap : IsPLHomeomorphOn g R.space K.space := hspace.symm ▸ hg
  have hboundary := boundaryComplex_space_prism L hL hab R hspace
  have htarget : (boundaryComplex 3 R).space \ (L.space ×ˢ {a} ∪ L.space ×ˢ {b}) =
      (boundaryComplex 2 L).space ×ˢ Ioo a b := by
    rw [hboundary]
    ext z
    rcases z with ⟨x, t⟩
    constructor
    · rintro ⟨hz, hzend⟩
      rcases hz with ⟨hxL, ht⟩ | ⟨hxJ, ht⟩
      · rcases ht with rfl | rfl
        · exact (hzend (Or.inl ⟨hxL, rfl⟩)).elim
        · exact (hzend (Or.inr ⟨hxL, rfl⟩)).elim
      · have hxL : x ∈ L.space := boundaryComplex_space_subset 2 L hxJ
        have hta : t ≠ a := fun h => hzend (Or.inl ⟨hxL, h⟩)
        have htb : t ≠ b := fun h => hzend (Or.inr ⟨hxL, h⟩)
        exact ⟨hxJ, lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩
    · rintro ⟨hxJ, ht⟩
      refine ⟨Or.inr ⟨hxJ, ht.1.le, ht.2.le⟩, ?_⟩
      rintro (⟨_, hta⟩ | ⟨_, htb⟩)
      · exact ht.1.ne hta.symm
      · exact ht.2.ne htb
  have hends : L.space ×ˢ {a} ∪ L.space ×ˢ {b} ⊆ (boundaryComplex 3 R).space := by
    rw [hboundary]
    rintro z (⟨hzL, hza⟩ | ⟨hzL, hzb⟩)
    · exact Or.inl ⟨hzL, Or.inl hza⟩
    · exact Or.inl ⟨hzL, Or.inr hzb⟩
  have hBsub := boundaryComplex_space_subset 3 R
  have hBmap : g '' (boundaryComplex 3 R).space = (boundaryComplex 3 K).space :=
    (boundaryComplex_space_of_isPLHomeomorphOn R K
      hR.isCombinatorialManifoldWithBoundary hmap).symm
  calc
    _ = g '' closure ((boundaryComplex 3 R).space \
        (L.space ×ˢ {a} ∪ L.space ×ˢ {b})) := by
      rw [htarget, closure_prod_eq,
        (isPolyhedron_space (boundaryComplex 2 L)).isClosed.closure_eq, closure_Ioo hab.ne]
    _ = closure (g '' ((boundaryComplex 3 R).space \
        (L.space ×ˢ {a} ∪ L.space ×ˢ {b}))) :=
      hmap.image_closure hR.isPolyhedron.isCompact (sdiff_subset.trans hBsub)
    _ = _ := by
      rw [(hmap.bijOn.injOn.mono hBsub).image_sdiff_subset hends, hBmap, image_union]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PrismSide.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodTriangle.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
private theorem exists_two_cofaces
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 3 K) {s : Finset E} (hs : s ∈ K.faces)
    (hcard : s.card = 3) :
    ∃ q r : Finset E, q ∈ K.faces ∧ r ∈ K.faces ∧ q.card = 4 ∧ r.card = 4 ∧
      q ≠ r ∧ s ⊂ q ∧ s ⊂ r ∧ ∀ t ∈ K.faces, s ⊂ t → t = q ∨ t = r := by
  classical
  obtain ⟨a, b, hab, hpair⟩ := hK.codimension_one_cofaces K hs hcard
  have ha : a ∉ s ∧ insert a s ∈ K.faces := by
    change a ∈ {w | w ∉ s ∧ insert w s ∈ K.faces}
    rw [hpair]
    exact mem_insert _ _
  have hb : b ∉ s ∧ insert b s ∈ K.faces := by
    change b ∈ {w | w ∉ s ∧ insert w s ∈ K.faces}
    rw [hpair]
    exact mem_insert_of_mem _ (mem_singleton _)
  have hne : insert a s ≠ insert b s := by
    intro h
    have hamem : a ∈ insert b s := h ▸ Finset.mem_insert_self a s
    exact hab ((Finset.mem_insert.mp hamem).resolve_right ha.1)
  refine ⟨insert a s, insert b s, ha.2, hb.2, ?_, ?_, hne, ?_, ?_, ?_⟩
  · simp [Finset.card_insert_of_notMem ha.1, hcard]
  · simp [Finset.card_insert_of_notMem hb.1, hcard]
  · exact Finset.ssubset_insert ha.1
  · exact Finset.ssubset_insert hb.1
  · intro t ht hst
    have htc : t.card = s.card + 1 := by
      have hle := hK.card_le K ht
      have hlt := Finset.card_lt_card hst
      omega
    obtain ⟨w, hws, htw⟩ := Finset.exists_eq_insert_iff.mpr ⟨hst.le, htc.symm⟩
    have hw : w ∈ {w | w ∉ s ∧ insert w s ∈ K.faces} := ⟨hws, htw.symm ▸ ht⟩
    rw [hpair] at hw
    rcases hw with hwa | hwb
    · exact Or.inl (htw.symm.trans (congrArg (fun v => insert v s) hwa))
    · exact Or.inr (htw.symm.trans (congrArg (fun v => insert v s) hwb))

open Classical in
theorem exists_isPLHomeomorphOn_derivedNeighborhoodCell_triangle
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 3 K) (hLK : L.faces ⊆ K.faces)
    (hL : ∀ t ∈ L.faces, t.card ≤ 3) {s : Finset E} (hs : s ∈ K.faces)
    (hcard : s.card = 3) (hsL : s ∉ L.faces)
    (hproper : ∀ t : Finset E, t.Nonempty → t ⊂ s → t ∈ L.faces) :
    ∃ g : (Fin 3 → ℝ) × ℝ → E,
      IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc 0 1)
        (derivedNeighborhoodCell K s).space ∧
      IsPLHomeomorphOn g (stdSimplexBoundary 2 ×ˢ Icc 0 1)
        ((derivedNeighborhoodCell K s).space ∩ (derivedNeighborhood K L).space) := by
  classical
  let _ : DecidableEq (Fin 3 → ℝ) := Classical.decEq _
  let C := derivedNeighborhoodCell K s
  let N := derivedNeighborhood K L
  let B := boundaryComplex 3 C
  let A := C.space ∩ N.space
  let _ : Finite C.faces := (derivedNeighborhoodCell_faces_finite K s).to_subtype
  let _ : Finite N.faces := (derivedNeighborhood_faces_finite K L).to_subtype
  let _ : Finite B.faces := (boundaryComplex_faces_finite 3 C).to_subtype
  have hKw := hK.isCombinatorialManifoldWithBoundary
  have hC : IsPLBall 3 C.space := hKw.isPLBall_derivedNeighborhoodCell hs
  obtain ⟨q, r, hq, hr, hqc, hrc, hqr, hsq, hsr, hco⟩ := exists_two_cofaces K hK hs hcard
  let D₀ := C.space ∩ (derivedNeighborhoodCell K q).space
  let D₁ := C.space ∩ (derivedNeighborhoodCell K r).space
  have hD₀ : IsPLBall 2 D₀ :=
    hKw.isPLBall_derivedNeighborhoodCell_inter hs hq hsq.ne (Or.inl hsq.le)
  have hD₁ : IsPLBall 2 D₁ :=
    hKw.isPLBall_derivedNeighborhoodCell_inter hs hr hsr.ne (Or.inl hsr.le)
  have hD₀B : D₀ ⊆ B.space :=
    hKw.derivedNeighborhoodCell_inter_subset_boundaryComplex hs hq hsq.ne
  have hD₁B : D₁ ⊆ B.space :=
    hKw.derivedNeighborhoodCell_inter_subset_boundaryComplex hs hr hsr.ne
  have hdis : Disjoint D₀ D₁ :=
    (disjoint_derivedNeighborhoodCell_of_card_eq K hq hr (hqc.trans hrc.symm) hqr).mono
      inter_subset_right inter_subset_right
  have hAeq : A = ⋃ t ∈ (simplexBoundary s (K.indep hs)).faces,
      C.space ∩ (derivedNeighborhoodCell K t).space :=
    derivedNeighborhoodCell_inter_derivedNeighborhood_eq_iUnion K L hLK hs hsL
      (fun t ht => hcard.symm ▸ hL t ht) hproper
  have hAB : A ⊆ B.space := by
    intro x hx
    rw [hAeq] at hx
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
    exact hKw.derivedNeighborhoodCell_inter_subset_boundaryComplex hs
      (K.down_closed hs ht.1 ht.2.1) ht.2.2.symm hxt
  have hcover : B.space = A ∪ D₀ ∪ D₁ := by
    apply Subset.antisymm
    · intro x hx
      have hx' : x ∈ C.space ∩ ⋃ t ∈ K.faces \ {s}, (derivedNeighborhoodCell K t).space :=
        boundaryComplex_derivedNeighborhoodCell_space K hK hs ▸ hx
      obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx'.2
      rcases subset_or_subset_of_nonempty_derivedNeighborhoodCell_inter K
        hs ht.1 ⟨x, hx'.1, hxt⟩ with hst | hts
      · rcases hco t ht.1 (Finset.ssubset_iff_subset_ne.mpr ⟨hst, fun h => ht.2 h.symm⟩) with h | h
        · exact Or.inl (Or.inr ⟨hx'.1, h ▸ hxt⟩)
        · exact Or.inr ⟨hx'.1, h ▸ hxt⟩
      · left
        left
        rw [hAeq]
        exact mem_iUnion₂.mpr ⟨t, ⟨hts, K.nonempty_of_mem_faces ht.1, ht.2⟩, hx'.1, hxt⟩
    · exact union_subset (union_subset hAB hD₀B) hD₁B
  have hBs : IsPLSphere 2 B.space := isPLSphere_boundaryComplex_space_of_isPLBall C hC
  have hBm : IsCombinatorialManifoldWithBoundary 2 B :=
    hBs.isCombinatorialManifold.isCombinatorialManifoldWithBoundary
  have hdense : A ⊆ closure (B.space \ (D₀ ∪ D₁)) := by
    intro x hx
    rw [hAeq] at hx
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
    have htK := K.down_closed hs ht.1 ht.2.1
    have hts : t ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨ht.1, ht.2.2⟩
    let T := C.space ∩ (derivedNeighborhoodCell K t).space
    have hT : IsPLBall 2 T :=
      hKw.isPLBall_derivedNeighborhoodCell_inter hs htK hts.ne.symm (Or.inr hts.le)
    have hTB : T ⊆ B.space :=
      hKw.derivedNeighborhoodCell_inter_subset_boundaryComplex hs htK hts.ne.symm
    have hI (u : Finset E) (hu : u ∈ K.faces) (hsu : s ⊂ u) :
        IsPLBall 1 (T ∩ (C.space ∩ (derivedNeighborhoodCell K u).space)) := by
      have h := hKw.isPLBall_derivedNeighborhoodCell_inter_inter hs htK hu
        hts.ne.symm hsu.ne (hts.trans hsu).ne
        (Or.inr hts.le) (Or.inl hsu.le) (Or.inl (hts.le.trans hsu.le))
      convert h using 1
      ext y
      simp only [T, C, mem_inter_iff]
      tauto
    have hden := hBm.subset_closure_sdiff_iUnion_of_isPLBall_inter hT hTB
      (fun i : Bool => if i then D₁ else D₀)
      (fun i => by cases i <;> assumption)
      (fun i => by cases i <;> assumption)
      (fun i => by
        cases i with
        | false => exact hI q hq hsq
        | true => exact hI r hr hsr)
    have hu : (⋃ i : Bool, if i then D₁ else D₀) = D₀ ∪ D₁ := by
      ext y
      simp
    rw [hu] at hden
    exact hden hxt
  have hAcl : A = closure (B.space \ (D₀ ∪ D₁)) := by
    refine Subset.antisymm hdense (closure_minimal ?_
      ((isPolyhedron_space C).isClosed.inter (isPolyhedron_space N).isClosed))
    rintro x ⟨hxB, hxD⟩
    rw [hcover] at hxB
    rcases hxB with (hxA | hx₀) | hx₁
    · exact hxA
    · exact (hxD (Or.inl hx₀)).elim
    · exact (hxD (Or.inr hx₁)).elim
  let P : Set (Fin 3 → ℝ) := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)
  have hP : IsPLBall 2 P := isPLBall_stdSimplex 2
  obtain ⟨f, hf⟩ := hD₀
  obtain ⟨g, hg, hg0, hg1⟩ := exists_isPLHomeomorphOn_prism_map_ends hP zero_lt_one C hC
    hD₀B hD₁ hD₁B hdis hf
  have hg0image : g '' (P ×ˢ {0}) = D₀ := by
    have h0 : EqOn (g ∘ fun x => (x, (0 : ℝ))) f P := hg0
    rw [← hP.isPolyhedron.isPLHomeomorphOn_prod_const (0 : ℝ) |>.image_eq, image_image]
    exact h0.image_eq.trans hf.image_eq
  obtain ⟨R, hRfin, hRspace⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite R.faces := hRfin.to_subtype
  let _ : Finite (boundaryComplex 2 R).faces := (boundaryComplex_faces_finite 2 R).to_subtype
  have hR : IsPLBall 2 R.space := hRspace.symm ▸ hP
  have hid : IsPLHomeomorphOn (id : (Fin 3 → ℝ) → _) P R.space :=
    hRspace.symm ▸ hP.isPolyhedron.isPLHomeomorphOn_id
  have hRB : (boundaryComplex 2 R).space = stdSimplexBoundary 2 := by
    have h := boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex R hid
    rw [simplexBoundary_stdVertices_space, image_id] at h
    exact h
  have hgR : IsPLHomeomorphOn g (R.space ×ˢ Icc 0 1) C.space := by
    rwa [hRspace]
  have hside := hgR.image_prism_side R hR C zero_lt_one
  rw [hRB, hRspace, hg0image, hg1, ← hAcl] at hside
  have hpoly : IsPolyhedron (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) :=
    (hRB ▸ isPolyhedron_space (boundaryComplex 2 R)).prod
      (isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).isPolyhedron
  refine ⟨g, hg, ?_⟩
  change IsPLHomeomorphOn g (stdSimplexBoundary 2 ×ˢ Icc 0 1) A
  rw [← hside]
  exact hg.restrict hpoly (prod_mono (fun _ hx => hx.1) Subset.rfl)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodTriangle.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodHandleAttachment.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem isPLCellAttachment_derivedNeighborhoodCell
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {n : ℕ} (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 2) K) (hLK : L.faces ⊆ K.faces)
    {s : Finset E} (hs : s ∈ K.faces) (hsL : s ∉ L.faces)
    (hproper : ∀ t : Finset E, t.Nonempty → t ⊂ s → t ∈ L.faces)
    {P B : Set F} (hBP : B ⊆ P) {g : F → E}
    (hg : IsPLHomeomorphOn g P (derivedNeighborhoodCell K s).space)
    (hgB : IsPLHomeomorphOn g B
      ((derivedNeighborhoodCell K s).space ∩ (derivedNeighborhood K L).space)) :
    IsPLCellAttachment (n + 2) P B (derivedNeighborhood K L) (derivedNeighborhoodCell K s).space
      (derivedNeighborhood K (subcomplexGeneratedBy K (insert s L.faces))).space := by
  classical
  let A : Set P := {z | z.val ∈ B}
  have hset : (fun z : P => g z.val) '' A = g '' B := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨z.val, hz, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨z, hBP hz⟩, hz, rfl⟩
  refine ⟨(hK.isPLBall_derivedNeighborhoodCell hs).of_isPLHomeomorphOn hg.symm,
    hBP, g, hg, hgB, ?_⟩
  exact exists_derivedNeighborhoodCell_attachment K L hK hLK hs hsL hproper A hg
    (hset.trans hgB.image_eq)

open Classical in
theorem exists_isPLHomeomorphOn_derivedNeighborhoodCell_vertex
    {n : ℕ} (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 2) K) (hLK : L.faces ⊆ K.faces)
    (hL : ∀ t ∈ L.faces, t.card ≤ 1) {s : Finset E} (hs : s ∈ K.faces)
    (hcard : s.card = 1) (hsL : s ∉ L.faces) :
    ∃ g : (Fin (n + 3) → ℝ) → E,
      IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 3))) (derivedNeighborhoodCell K s).space ∧
      IsPLHomeomorphOn g ∅
        ((derivedNeighborhoodCell K s).space ∩ (derivedNeighborhood K L).space) := by
  classical
  have hmeet : (derivedNeighborhoodCell K s).space ∩ (derivedNeighborhood K L).space = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro x ⟨hxs, hxL⟩
    rw [← iUnion_derivedNeighborhoodCell_space K L hLK] at hxL
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hxL
    have htc : t.card = 1 := by
      have hpos := Finset.card_pos.mpr (L.nonempty_of_mem_faces ht)
      have hle := hL t ht
      omega
    have hne : s ≠ t := fun h => hsL (h.symm ▸ ht)
    exact disjoint_left.mp (disjoint_derivedNeighborhoodCell_of_card_eq K hs (hLK ht)
      (hcard.trans htc.symm) hne) hxs hxt
  obtain ⟨g, hg⟩ := hK.isPLBall_derivedNeighborhoodCell hs
  refine ⟨g, hg, ?_⟩
  rw [hmeet]
  simpa using hg.restrict IsPolyhedron.empty (empty_subset _)

open Classical in
theorem exists_isPLHomeomorphOn_derivedNeighborhoodCell_edge_pair
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hLK : L.faces ⊆ K.faces)
    (hL : ∀ t ∈ L.faces, t.card ≤ 2) {s : Finset E} (hs : s ∈ K.faces)
    (hcard : s.card = 2) (hsL : s ∉ L.faces)
    (hproper : ∀ t : Finset E, t.Nonempty → t ⊂ s → t ∈ L.faces) :
    ∃ g : (Fin 3 → ℝ) × ℝ → E,
      IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc 0 1) (derivedNeighborhoodCell K s).space ∧
      IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ))
        ((derivedNeighborhoodCell K s).space ∩ (derivedNeighborhood K L).space) := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  have hea : ({a, b} : Finset E) ≠ {a} := by simpa [Finset.ext_iff] using hab.symm
  have heb : ({a, b} : Finset E) ≠ {b} := by simpa [Finset.ext_iff] using hab
  have ha := hproper {a} (Finset.singleton_nonempty a)
    (Finset.ssubset_iff_subset_ne.mpr ⟨by simp, hea.symm⟩)
  have hb := hproper {b} (Finset.singleton_nonempty b)
    (Finset.ssubset_iff_subset_ne.mpr ⟨by simp, heb.symm⟩)
  have hfin : L.faces.Finite := (Set.toFinite K.faces).subset hLK
  let d := hfin.toFinset
  have hmeet := derivedNeighborhoodCell_edge_inter_iUnion K hab hs d
    (fun t ht => ⟨hLK (hfin.mem_toFinset.mp ht), hL t (hfin.mem_toFinset.mp ht)⟩)
    (fun ht => hsL (hfin.mem_toFinset.mp ht)) (hfin.mem_toFinset.mpr ha) (hfin.mem_toFinset.mpr hb)
  have hU : (⋃ t ∈ d, (derivedNeighborhoodCell K t).space) = (derivedNeighborhood K L).space := by
    change (⋃ t ∈ (hfin.toFinset : Set (Finset E)), (derivedNeighborhoodCell K t).space) = _
    rw [hfin.coe_toFinset]
    exact iUnion_derivedNeighborhoodCell_space K L hLK
  rw [hU] at hmeet
  obtain ⟨g, hg, hg0, hg1⟩ := exists_isPLHomeomorphOn_derivedNeighborhoodCell_edge K hK hab hs
  let P := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)
  have hends : P ×ˢ ({0, 1} : Set ℝ) = P ×ˢ {0} ∪ P ×ˢ {1} := by
    ext z
    simp only [mem_prod, mem_insert_iff, mem_singleton_iff, mem_union]
    tauto
  have himage : g '' (P ×ˢ ({0, 1} : Set ℝ)) =
      (derivedNeighborhoodCell K {a, b}).space ∩ (derivedNeighborhood K L).space := by
    rw [hends, image_union, hg0, hg1, hmeet]
  have hpoly : IsPolyhedron (P ×ˢ ({0, 1} : Set ℝ)) := by
    rw [hends]
    exact (isPolyhedron_prod_singleton (isPLBall_stdSimplex 2).isPolyhedron 0).union
      (isPolyhedron_prod_singleton (isPLBall_stdSimplex 2).isPolyhedron 1)
  have hsub : P ×ˢ ({0, 1} : Set ℝ) ⊆ P ×ˢ Icc 0 1 := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    rcases ht with rfl | rfl <;> exact ⟨hx, by norm_num⟩
  refine ⟨g, hg, ?_⟩
  rw [← himage]
  exact hg.restrict hpoly hsub

open Classical in
theorem isPLThreeHandleAttachment_derivedNeighborhoodCell
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 3 K) (hLK : L.faces ⊆ K.faces)
    {s : Finset E} (hs : s ∈ K.faces) (hsL : s ∉ L.faces)
    (hL : ∀ t ∈ L.faces, t.card ≤ s.card)
    (hproper : ∀ t : Finset E, t.Nonempty → t ⊂ s → t ∈ L.faces)
    (k : Fin 4) (hcard : s.card = k.val + 1) :
    IsPLThreeHandleAttachment k (derivedNeighborhood K L) (derivedNeighborhoodCell K s).space
      (derivedNeighborhood K (subcomplexGeneratedBy K (insert s L.faces))).space := by
  classical
  have hKw := hK.isCombinatorialManifoldWithBoundary
  fin_cases k
  · obtain ⟨g, hg, hgB⟩ := exists_isPLHomeomorphOn_derivedNeighborhoodCell_vertex K L hKw hLK
      (fun t ht => by simpa [hcard] using hL t ht) hs hcard hsL
    exact isPLCellAttachment_derivedNeighborhoodCell K L hKw hLK hs hsL hproper
      (empty_subset _) hg hgB
  · obtain ⟨g, hg, hgB⟩ := exists_isPLHomeomorphOn_derivedNeighborhoodCell_edge_pair K L hKw hLK
      (fun t ht => by simpa [hcard] using hL t ht) hs hcard hsL hproper
    apply isPLCellAttachment_derivedNeighborhoodCell K L hKw hLK hs hsL hproper ?_ hg hgB
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    rcases ht with rfl | rfl <;> exact ⟨hx, by norm_num⟩
  · obtain ⟨g, hg, hgB⟩ := exists_isPLHomeomorphOn_derivedNeighborhoodCell_triangle K L hK hLK
      (fun t ht => by simpa [hcard] using hL t ht) hs hcard hsL hproper
    exact isPLCellAttachment_derivedNeighborhoodCell K L hKw hLK hs hsL hproper
      (prod_mono (fun _ hx => hx.1) Subset.rfl) hg hgB
  · have hmax (t : Finset E) (ht : t ∈ K.faces) (hst : s ⊆ t) : s = t := by
      apply Finset.eq_of_subset_of_card_le hst
      have htcard := hK.card_le K ht
      simpa [hcard] using htcard
    obtain ⟨g, hg, hgB⟩ := exists_isPLHomeomorphOn_derivedNeighborhoodCell_maximal
      K L hK hLK hs hmax hsL hproper
    exact isPLCellAttachment_derivedNeighborhoodCell K L hKw hLK hs hsL hproper
      (fun _ hx => hx.1) hg hgB

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodHandleAttachment.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodHandleFiltration.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Topology.SimplicialComplex (geometricFacePrefix geometricFacePrefix_le)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_pl_three_handle_filtration
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 3 K) :
    ∃ m : ℕ, ∃ e : Fin m ≃ K.faces, ∃ he : Monotone (fun i => (e i).val.card),
      ∃ k : Fin m → Fin 4, (∀ i, (k i).val + 1 = (e i).val.card) ∧ Monotone k ∧
      let L := geometricFacePrefix K e he
      let N := fun i => derivedNeighborhood K (L i)
      (N 0).space = ∅ ∧ (N m).space = K.space ∧ Monotone (fun i => (N i).space) ∧
        (∀ i, IsCombinatorialManifoldWithBoundary 3 (N i)) ∧
        ∀ i : Fin m, IsPLThreeHandleAttachment (k i) (N i.val)
          (derivedNeighborhoodCell K (e i).val).space (N (i.val + 1)).space := by
  classical
  obtain ⟨m, e, he, hzero, hlast, hmono, hman, hstep⟩ :=
    exists_derivedNeighborhood_filtration K hK.isCombinatorialManifoldWithBoundary
  have hbound (i : Fin m) : (e i).val.card - 1 < 4 := by
    have hcard := hK.card_le K (e i).property
    omega
  let k : Fin m → Fin 4 := fun i => ⟨(e i).val.card - 1, hbound i⟩
  have hk (i : Fin m) : (k i).val + 1 = (e i).val.card := by
    have hpos := Finset.card_pos.mpr (K.nonempty_of_mem_faces (e i).property)
    dsimp only [k]
    omega
  refine ⟨m, e, he, k, hk, ?_, hzero, hlast, hmono, hman, ?_⟩
  · intro i j hij
    change (e i).val.card - 1 ≤ (e j).val.card - 1
    exact Nat.sub_le_sub_right (he hij) 1
  · intro i
    have hi := hstep i
    dsimp only at hi ⊢
    rw [hi.2.2.2.1]
    exact isPLThreeHandleAttachment_derivedNeighborhoodCell K _ hK
      (geometricFacePrefix_le K e he i.val) (e i).property hi.1 hi.2.2.1 hi.2.1 (k i)
      (hk i).symm

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodHandleFiltration.lean ======
