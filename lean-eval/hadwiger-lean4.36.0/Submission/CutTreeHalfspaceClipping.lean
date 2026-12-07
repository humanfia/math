import Submission.SimplexHalfspaceClipping

open LeanEval.ConvexGeometry
open scoped Classical RealInnerProductSpace

namespace Submission

noncomputable def convexBodyHalfspaceSet {n : ℕ}
    (body : ConvexBody (E n)) (normal : E n) (level : ℝ) :
    Set (E n) :=
  (body : Set (E n)) ∩
    {point : E n | ⟪normal, point⟫ ≤ level}

noncomputable def convexBodyHalfspaceBody {n : ℕ}
    (body : ConvexBody (E n)) (normal : E n) (level : ℝ)
    (point : E n) (hpointBody : point ∈ body)
    (hpointLe : ⟪normal, point⟫ ≤ level) :
    ConvexBody (E n) where
  carrier := convexBodyHalfspaceSet body normal level
  convex' :=
    body.convex.inter
      ((convex_Iic level).linear_preimage
        (innerSL ℝ normal).toLinearMap)
  isCompact' :=
    body.isCompact.inter_right
      (isClosed_Iic.preimage
        (innerSL ℝ normal).continuous)
  nonempty' := ⟨point, hpointBody, hpointLe⟩

@[simp]
theorem coe_convexBodyHalfspaceBody {n : ℕ}
    (body : ConvexBody (E n)) (normal : E n) (level : ℝ)
    (point : E n) (hpointBody : point ∈ body)
    (hpointLe : ⟪normal, point⟫ ≤ level) :
    (convexBodyHalfspaceBody
      body normal level point hpointBody hpointLe : Set (E n)) =
      convexBodyHalfspaceSet body normal level :=
  rfl

structure ConvexBodyHalfspaceCutResult {n : ℕ}
    (root : ConvexBody (E n)) (normal : E n) (level : ℝ) where
  body : ConvexBody (E n)
  carrier_eq :
    (body : Set (E n)) = convexBodyHalfspaceSet root normal level
  decomposition : SimplexOrProperCutDecomposition body

theorem convexBodyHalfspace_children_inter_nonempty {n : ℕ}
    (root interface left right : ConvexBody (E n))
    (normal : E n) (level : ℝ)
    (union_eq :
      (root : Set (E n)) = (left : Set (E n)) ∪ (right : Set (E n)))
    (_inter_eq :
      (interface : Set (E n)) =
        (left : Set (E n)) ∩ (right : Set (E n)))
    (hleft :
      (convexBodyHalfspaceSet left normal level).Nonempty)
    (hright :
      (convexBodyHalfspaceSet right normal level).Nonempty) :
    (convexBodyHalfspaceSet left normal level ∩
      convexBodyHalfspaceSet right normal level).Nonempty := by
  have hrootConvex :
      Convex ℝ (convexBodyHalfspaceSet root normal level) :=
    root.convex.inter
      ((convex_Iic level).linear_preimage
        (innerSL ℝ normal).toLinearMap)
  have hrootPreconnected :
      IsPreconnected (convexBodyHalfspaceSet root normal level) :=
    hrootConvex.isPreconnected
  have hrootSubset :
      convexBodyHalfspaceSet root normal level ⊆
        (left : Set (E n)) ∪ (right : Set (E n)) := by
    intro point hpoint
    rw [← union_eq]
    exact hpoint.1
  have hrootMeetsLeft :
      (convexBodyHalfspaceSet root normal level ∩
        (left : Set (E n))).Nonempty := by
    obtain ⟨point, hpointLeft, hpointLe⟩ := hleft
    refine ⟨point, ⟨?_, hpointLe⟩, hpointLeft⟩
    rw [union_eq]
    exact Or.inl hpointLeft
  have hrootMeetsRight :
      (convexBodyHalfspaceSet root normal level ∩
        (right : Set (E n))).Nonempty := by
    obtain ⟨point, hpointRight, hpointLe⟩ := hright
    refine ⟨point, ⟨?_, hpointLe⟩, hpointRight⟩
    rw [union_eq]
    exact Or.inr hpointRight
  obtain ⟨point, hpointRoot, hpointLeft, hpointRight⟩ :=
    (isPreconnected_closed_iff.mp hrootPreconnected)
      (left : Set (E n)) (right : Set (E n))
      left.isCompact.isClosed right.isCompact.isClosed
      hrootSubset hrootMeetsLeft hrootMeetsRight
  exact ⟨point,
    ⟨hpointLeft, hpointRoot.2⟩,
    ⟨hpointRight, hpointRoot.2⟩⟩

noncomputable def convexBodyHalfspaceProperDecomposition {n : ℕ}
    (root : ConvexBody (E n)) (normal : E n) (level : ℝ)
    (hproper : affineSpan ℝ (root : Set (E n)) ≠ ⊤)
    (point : E n) (hpointRoot : point ∈ root)
    (hpointLe : ⟪normal, point⟫ ≤ level) :
    SimplexOrProperCutDecomposition
      (convexBodyHalfspaceBody
        root normal level point hpointRoot hpointLe) where
  tree :=
    .leaf (convexBodyHalfspaceBody
      root normal level point hpointRoot hpointLe)
  leaf_simplex_or_proper := by
    intro leaf hleaf
    simp only [ConvexCutTree.leaves_leaf, List.mem_singleton] at hleaf
    subst leaf
    right
    have hle :
        affineSpan ℝ
            (convexBodyHalfspaceBody
              root normal level point hpointRoot hpointLe : Set (E n)) ≤
          affineSpan ℝ (root : Set (E n)) := by
      apply affineSpan_mono ℝ
      exact Set.inter_subset_left
    intro htop
    apply hproper
    apply top_unique
    rw [← htop]
    exact hle

theorem convexBodyHalfspaceSet_union {n : ℕ}
    (root left right : ConvexBody (E n))
    (normal : E n) (level : ℝ)
    (union_eq :
      (root : Set (E n)) = (left : Set (E n)) ∪ (right : Set (E n))) :
    convexBodyHalfspaceSet root normal level =
      convexBodyHalfspaceSet left normal level ∪
        convexBodyHalfspaceSet right normal level := by
  ext point
  change
    (point ∈ root ∧ ⟪normal, point⟫ ≤ level) ↔
      (point ∈ left ∧ ⟪normal, point⟫ ≤ level) ∨
        (point ∈ right ∧ ⟪normal, point⟫ ≤ level)
  constructor
  · rintro ⟨hpointRoot, hpointLe⟩
    rcases (Set.ext_iff.mp union_eq point).1 hpointRoot with
      hpointLeft | hpointRight
    · exact Or.inl ⟨hpointLeft, hpointLe⟩
    · exact Or.inr ⟨hpointRight, hpointLe⟩
  · rintro (⟨hpointLeft, hpointLe⟩ | ⟨hpointRight, hpointLe⟩)
    · exact ⟨(Set.ext_iff.mp union_eq point).2 (Or.inl hpointLeft), hpointLe⟩
    · exact ⟨(Set.ext_iff.mp union_eq point).2 (Or.inr hpointRight), hpointLe⟩

noncomputable def convexBodyIntersectionBody {n : ℕ}
    (left right : ConvexBody (E n))
    (point : E n) (hpointLeft : point ∈ left)
    (hpointRight : point ∈ right) :
    ConvexBody (E n) where
  carrier := (left : Set (E n)) ∩ (right : Set (E n))
  convex' := left.convex.inter right.convex
  isCompact' := left.isCompact.inter right.isCompact
  nonempty' := ⟨point, hpointLeft, hpointRight⟩

@[simp]
theorem coe_convexBodyIntersectionBody {n : ℕ}
    (left right : ConvexBody (E n))
    (point : E n) (hpointLeft : point ∈ left)
    (hpointRight : point ∈ right) :
    (convexBodyIntersectionBody
      left right point hpointLeft hpointRight : Set (E n)) =
      (left : Set (E n)) ∩ (right : Set (E n)) :=
  rfl

noncomputable def combineConvexBodyHalfspaceCutResults {n : ℕ}
    (root interface left right : ConvexBody (E n))
    (normal : E n) (level : ℝ)
    (union_eq :
      (root : Set (E n)) = (left : Set (E n)) ∪ (right : Set (E n)))
    (inter_eq :
      (interface : Set (E n)) =
        (left : Set (E n)) ∩ (right : Set (E n)))
    (interface_proper : affineSpan ℝ (interface : Set (E n)) ≠ ⊤)
    (leftResult : ConvexBodyHalfspaceCutResult left normal level)
    (rightResult : ConvexBodyHalfspaceCutResult right normal level) :
    ConvexBodyHalfspaceCutResult root normal level := by
  have hleftNonempty :
      (convexBodyHalfspaceSet left normal level).Nonempty := by
    rw [← leftResult.carrier_eq]
    exact leftResult.body.nonempty
  have hrightNonempty :
      (convexBodyHalfspaceSet right normal level).Nonempty := by
    rw [← rightResult.carrier_eq]
    exact rightResult.body.nonempty
  let rootPoint := hleftNonempty.choose
  have hrootPoint := hleftNonempty.choose_spec
  have hrootPointRoot : rootPoint ∈ root := by
    exact (Set.ext_iff.mp union_eq rootPoint).2 (Or.inl hrootPoint.1)
  let clippedRoot :=
    convexBodyHalfspaceBody root normal level rootPoint
      hrootPointRoot hrootPoint.2
  have hintersectionNonempty :
      ((leftResult.body : Set (E n)) ∩
        (rightResult.body : Set (E n))).Nonempty := by
    rw [leftResult.carrier_eq, rightResult.carrier_eq]
    exact convexBodyHalfspace_children_inter_nonempty
      root interface left right normal level union_eq inter_eq
      hleftNonempty hrightNonempty
  let interfacePoint := hintersectionNonempty.choose
  have hinterfacePoint := hintersectionNonempty.choose_spec
  let clippedInterface :=
    convexBodyIntersectionBody leftResult.body rightResult.body
      interfacePoint hinterfacePoint.1 hinterfacePoint.2
  have hclippedUnion :
      (clippedRoot : Set (E n)) =
        (leftResult.body : Set (E n)) ∪
          (rightResult.body : Set (E n)) := by
    calc
      (clippedRoot : Set (E n)) =
          convexBodyHalfspaceSet root normal level := rfl
      _ = convexBodyHalfspaceSet left normal level ∪
          convexBodyHalfspaceSet right normal level :=
        convexBodyHalfspaceSet_union
          root left right normal level union_eq
      _ = (leftResult.body : Set (E n)) ∪
          (rightResult.body : Set (E n)) := by
        rw [leftResult.carrier_eq, rightResult.carrier_eq]
  have hclippedInter :
      (clippedInterface : Set (E n)) =
        (leftResult.body : Set (E n)) ∩
          (rightResult.body : Set (E n)) :=
    rfl
  have hclippedInterfaceProper :
      affineSpan ℝ (clippedInterface : Set (E n)) ≠ ⊤ := by
    have hsubset :
        (clippedInterface : Set (E n)) ⊆
          (interface : Set (E n)) := by
      intro point hpoint
      rw [inter_eq]
      have hpointLeft :
          point ∈ convexBodyHalfspaceSet left normal level := by
        rw [← leftResult.carrier_eq]
        exact hpoint.1
      have hpointRight :
          point ∈ convexBodyHalfspaceSet right normal level := by
        rw [← rightResult.carrier_eq]
        exact hpoint.2
      exact ⟨hpointLeft.1, hpointRight.1⟩
    have hle :
        affineSpan ℝ (clippedInterface : Set (E n)) ≤
          affineSpan ℝ (interface : Set (E n)) :=
      affineSpan_mono ℝ hsubset
    intro htop
    apply interface_proper
    apply top_unique
    rw [← htop]
    exact hle
  let clippedTree : ConvexCutTree clippedRoot :=
    .split clippedRoot clippedInterface leftResult.body rightResult.body
      hclippedUnion hclippedInter hclippedInterfaceProper
      leftResult.decomposition.tree rightResult.decomposition.tree
  have hleaves :
      ∀ leaf ∈ clippedTree.leaves,
        (∃ simplex : Affine.Simplex ℝ (E n) n,
          leaf = simplexBody simplex) ∨
        affineSpan ℝ (leaf : Set (E n)) ≠ ⊤ := by
    intro leaf hleaf
    change leaf ∈
      leftResult.decomposition.tree.leaves ++
        rightResult.decomposition.tree.leaves at hleaf
    rw [List.mem_append] at hleaf
    rcases hleaf with hleaf | hleaf
    · exact leftResult.decomposition.leaf_simplex_or_proper leaf hleaf
    · exact rightResult.decomposition.leaf_simplex_or_proper leaf hleaf
  exact {
    body := clippedRoot
    carrier_eq := rfl
    decomposition := {
      tree := clippedTree
      leaf_simplex_or_proper := hleaves
    }
  }

theorem simplexOrProperLeaf_halfspace_empty_or_result {n : ℕ}
    (root : ConvexBody (E n)) (normal : E n) (level : ℝ)
    (hleaf :
      (∃ simplex : Affine.Simplex ℝ (E n) n,
        root = simplexBody simplex) ∨
      affineSpan ℝ (root : Set (E n)) ≠ ⊤) :
    convexBodyHalfspaceSet root normal level = ∅ ∨
      Nonempty (ConvexBodyHalfspaceCutResult root normal level) := by
  rcases hleaf with ⟨simplex, rfl⟩ | hproper
  · rcases simplexHalfspaceSet_empty_or_nonempty_result
      simplex normal level with hempty | hresult
    · left
      simpa [convexBodyHalfspaceSet, simplexHalfspaceSet] using hempty
    · right
      obtain ⟨result⟩ := hresult
      exact ⟨{
        body := result.body
        carrier_eq := by
          simpa [convexBodyHalfspaceSet, simplexHalfspaceSet] using
            result.carrier_eq
        decomposition := result.decomposition
      }⟩
  · by_cases hempty : convexBodyHalfspaceSet root normal level = ∅
    · exact Or.inl hempty
    · right
      have hnonempty :
          (convexBodyHalfspaceSet root normal level).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr hempty
      let point := hnonempty.choose
      have hpoint := hnonempty.choose_spec
      exact ⟨{
        body :=
          convexBodyHalfspaceBody
            root normal level point hpoint.1 hpoint.2
        carrier_eq := rfl
        decomposition :=
          convexBodyHalfspaceProperDecomposition
            root normal level hproper point hpoint.1 hpoint.2
      }⟩

theorem convexCutTree_halfspace_empty_or_result {n : ℕ}
    {root : ConvexBody (E n)}
    (tree : ConvexCutTree root)
    (hleaves :
      ∀ leaf ∈ tree.leaves,
        (∃ simplex : Affine.Simplex ℝ (E n) n,
          leaf = simplexBody simplex) ∨
        affineSpan ℝ (leaf : Set (E n)) ≠ ⊤)
    (normal : E n) (level : ℝ) :
    convexBodyHalfspaceSet root normal level = ∅ ∨
      Nonempty (ConvexBodyHalfspaceCutResult root normal level) := by
  induction tree with
  | leaf root =>
      apply simplexOrProperLeaf_halfspace_empty_or_result
      exact hleaves root (by simp)
  | split root interface left right union_eq inter_eq interface_proper
      leftTree rightTree leftInduction rightInduction =>
      have hleftLeaves :
          ∀ leaf ∈ leftTree.leaves,
            (∃ simplex : Affine.Simplex ℝ (E n) n,
              leaf = simplexBody simplex) ∨
            affineSpan ℝ (leaf : Set (E n)) ≠ ⊤ := by
        intro leaf hleaf
        exact hleaves leaf (by simp [hleaf])
      have hrightLeaves :
          ∀ leaf ∈ rightTree.leaves,
            (∃ simplex : Affine.Simplex ℝ (E n) n,
              leaf = simplexBody simplex) ∨
            affineSpan ℝ (leaf : Set (E n)) ≠ ⊤ := by
        intro leaf hleaf
        exact hleaves leaf (by simp [hleaf])
      rcases leftInduction hleftLeaves with
        hleftEmpty | hleftResult
      · rcases rightInduction hrightLeaves with
          hrightEmpty | hrightResult
        · left
          rw [convexBodyHalfspaceSet_union
            root left right normal level union_eq,
            hleftEmpty, hrightEmpty, Set.union_self]
        · right
          obtain ⟨rightResult⟩ := hrightResult
          exact ⟨{
            body := rightResult.body
            carrier_eq := by
              calc
                (rightResult.body : Set (E n)) =
                    convexBodyHalfspaceSet right normal level :=
                  rightResult.carrier_eq
                _ = ∅ ∪ convexBodyHalfspaceSet right normal level := by
                  rw [Set.empty_union]
                _ = convexBodyHalfspaceSet left normal level ∪
                    convexBodyHalfspaceSet right normal level := by
                  rw [hleftEmpty]
                _ = convexBodyHalfspaceSet root normal level :=
                  (convexBodyHalfspaceSet_union
                    root left right normal level union_eq).symm
            decomposition := rightResult.decomposition
          }⟩
      · obtain ⟨leftResult⟩ := hleftResult
        rcases rightInduction hrightLeaves with
          hrightEmpty | hrightResult
        · right
          exact ⟨{
            body := leftResult.body
            carrier_eq := by
              calc
                (leftResult.body : Set (E n)) =
                    convexBodyHalfspaceSet left normal level :=
                  leftResult.carrier_eq
                _ = convexBodyHalfspaceSet left normal level ∪ ∅ := by
                  rw [Set.union_empty]
                _ = convexBodyHalfspaceSet left normal level ∪
                    convexBodyHalfspaceSet right normal level := by
                  rw [hrightEmpty]
                _ = convexBodyHalfspaceSet root normal level :=
                  (convexBodyHalfspaceSet_union
                    root left right normal level union_eq).symm
            decomposition := leftResult.decomposition
          }⟩
        · right
          obtain ⟨rightResult⟩ := hrightResult
          exact ⟨combineConvexBodyHalfspaceCutResults
            root interface left right normal level
            union_eq inter_eq interface_proper
            leftResult rightResult⟩

theorem SimplexOrProperCutDecomposition.halfspace_empty_or_result
    {n : ℕ} {root : ConvexBody (E n)}
    (decomposition : SimplexOrProperCutDecomposition root)
    (normal : E n) (level : ℝ) :
    convexBodyHalfspaceSet root normal level = ∅ ∨
      Nonempty (ConvexBodyHalfspaceCutResult root normal level) :=
  convexCutTree_halfspace_empty_or_result
    decomposition.tree decomposition.leaf_simplex_or_proper normal level

noncomputable def convexBodyHalfspacesSet {n : ℕ}
    (root : ConvexBody (E n)) (cuts : List (E n × ℝ)) :
    Set (E n) :=
  {point : E n |
    point ∈ root ∧
      ∀ cut ∈ cuts, ⟪cut.1, point⟫ ≤ cut.2}

structure ConvexBodyHalfspacesCutResult {n : ℕ}
    (root : ConvexBody (E n)) (cuts : List (E n × ℝ)) where
  body : ConvexBody (E n)
  carrier_eq :
    (body : Set (E n)) = convexBodyHalfspacesSet root cuts
  decomposition : SimplexOrProperCutDecomposition body

theorem convexBodyHalfspacesSet_cons_subset_tail {n : ℕ}
    (root : ConvexBody (E n)) (cut : E n × ℝ)
    (cuts : List (E n × ℝ)) :
    convexBodyHalfspacesSet root (cut :: cuts) ⊆
      convexBodyHalfspacesSet root cuts := by
  intro point hpoint
  exact ⟨hpoint.1, fun other hother =>
    hpoint.2 other (List.mem_cons_of_mem cut hother)⟩

theorem convexBodyHalfspaceSet_eq_halfspacesSet_cons {n : ℕ}
    (root body : ConvexBody (E n))
    (cut : E n × ℝ) (cuts : List (E n × ℝ))
    (hbody :
      (body : Set (E n)) = convexBodyHalfspacesSet root cuts) :
    convexBodyHalfspaceSet body cut.1 cut.2 =
      convexBodyHalfspacesSet root (cut :: cuts) := by
  ext point
  change
    (point ∈ body ∧ ⟪cut.1, point⟫ ≤ cut.2) ↔
      point ∈ root ∧
        ∀ other ∈ cut :: cuts, ⟪other.1, point⟫ ≤ other.2
  constructor
  · rintro ⟨hpointBody, hcut⟩
    have hpointTail :
        point ∈ convexBodyHalfspacesSet root cuts :=
      (Set.ext_iff.mp hbody point).1 hpointBody
    rcases hpointTail with ⟨hpointRoot, hcuts⟩
    refine ⟨hpointRoot, ?_⟩
    intro other hother
    rw [List.mem_cons] at hother
    rcases hother with rfl | hother
    · exact hcut
    · exact hcuts other hother
  · rintro ⟨hpointRoot, hall⟩
    exact ⟨
      (Set.ext_iff.mp hbody point).2
        ⟨hpointRoot, fun other hother =>
          hall other (List.mem_cons_of_mem cut hother)⟩,
      hall cut (List.mem_cons_self)⟩

theorem SimplexOrProperCutDecomposition.halfspaces_empty_or_result
    {n : ℕ} {root : ConvexBody (E n)}
    (decomposition : SimplexOrProperCutDecomposition root)
    (cuts : List (E n × ℝ)) :
    convexBodyHalfspacesSet root cuts = ∅ ∨
      Nonempty (ConvexBodyHalfspacesCutResult root cuts) := by
  induction cuts with
  | nil =>
      right
      exact ⟨{
        body := root
        carrier_eq := by
          ext point
          simp [convexBodyHalfspacesSet]
        decomposition := decomposition
      }⟩
  | cons cut cuts inductionHypothesis =>
      rcases inductionHypothesis with htailEmpty | htailResult
      · left
        apply Set.Subset.antisymm
        · intro point hpoint
          have hpointTail :=
            convexBodyHalfspacesSet_cons_subset_tail
              root cut cuts hpoint
          rw [htailEmpty] at hpointTail
          exact hpointTail
        · exact Set.empty_subset _
      · obtain ⟨tailResult⟩ := htailResult
        rcases tailResult.decomposition.halfspace_empty_or_result
          cut.1 cut.2 with hclipEmpty | hclipResult
        · left
          calc
            convexBodyHalfspacesSet root (cut :: cuts) =
                convexBodyHalfspaceSet tailResult.body cut.1 cut.2 :=
              (convexBodyHalfspaceSet_eq_halfspacesSet_cons
                root tailResult.body cut cuts tailResult.carrier_eq).symm
            _ = ∅ := hclipEmpty
        · right
          obtain ⟨clipResult⟩ := hclipResult
          exact ⟨{
            body := clipResult.body
            carrier_eq := by
              calc
                (clipResult.body : Set (E n)) =
                    convexBodyHalfspaceSet tailResult.body cut.1 cut.2 :=
                  clipResult.carrier_eq
                _ = convexBodyHalfspacesSet root (cut :: cuts) :=
                  convexBodyHalfspaceSet_eq_halfspacesSet_cons
                    root tailResult.body cut cuts tailResult.carrier_eq
            decomposition := clipResult.decomposition
          }⟩

noncomputable def simplexBodyCutDecomposition {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n) :
    SimplexOrProperCutDecomposition (simplexBody simplex) where
  tree := .leaf (simplexBody simplex)
  leaf_simplex_or_proper := by
    intro leaf hleaf
    simp only [ConvexCutTree.leaves_leaf, List.mem_singleton] at hleaf
    subst leaf
    exact Or.inl ⟨simplex, rfl⟩

theorem simplex_halfspaces_empty_or_result {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (cuts : List (E n × ℝ)) :
    convexBodyHalfspacesSet (simplexBody simplex) cuts = ∅ ∨
      Nonempty
        (ConvexBodyHalfspacesCutResult (simplexBody simplex) cuts) :=
  (simplexBodyCutDecomposition simplex).halfspaces_empty_or_result cuts

end Submission
