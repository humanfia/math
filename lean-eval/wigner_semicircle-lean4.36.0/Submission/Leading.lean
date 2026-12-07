import Submission.Walks

open scoped BigOperators Topology

namespace Submission.Leading

def contourVertices (root next : ℕ) : BinaryTree Unit → List ℕ
  | .nil => [root]
  | .node _ left right =>
      root :: (contourVertices next (next + 1) left ++
        contourVertices root (next + left.numNodes + 1) right)

theorem length_contourVertices (root next : ℕ) (tree : BinaryTree Unit) :
    (contourVertices root next tree).length = 2 * tree.numNodes + 1 := by
  induction tree generalizing root next with
  | nil => simp [contourVertices]
  | node value left right leftInduction rightInduction =>
    simp [contourVertices, leftInduction, rightInduction]
    omega

theorem contourVertices_ne_nil (root next : ℕ) (tree : BinaryTree Unit) :
    contourVertices root next tree ≠ [] := by
  cases tree <;> simp [contourVertices]

@[simp]
theorem head_contourVertices (root next : ℕ) (tree : BinaryTree Unit) :
    (contourVertices root next tree).head
      (contourVertices_ne_nil root next tree) = root := by
  cases tree <;> rfl

@[simp]
theorem getLast?_contourVertices (root next : ℕ) (tree : BinaryTree Unit) :
    (contourVertices root next tree).getLast? = some root := by
  induction tree generalizing root next with
  | nil => simp [contourVertices]
  | node value left right leftInduction rightInduction =>
      rw [contourVertices, show root ::
          (contourVertices next (next + 1) left ++
            contourVertices root (next + left.numNodes + 1) right) =
          (root :: contourVertices next (next + 1) left) ++
            contourVertices root (next + left.numNodes + 1) right by simp,
        List.getLast?_append, rightInduction]
      simp

theorem mem_contourVertices_iff (root next value : ℕ) (tree : BinaryTree Unit) :
    value ∈ contourVertices root next tree ↔
      value = root ∨ next ≤ value ∧ value < next + tree.numNodes := by
  induction tree generalizing root next with
  | nil => simp [contourVertices]
  | node _ left right leftInduction rightInduction =>
      simp only [contourVertices, List.mem_cons, List.mem_append,
        leftInduction, rightInduction, BinaryTree.numNodes]
      omega

theorem mapped_root_not_mem_leftContour {α : Type*} [BEq α] [LawfulBEq α]
    (mapVertex : ℕ → α) {root next bound : ℕ} (tree : BinaryTree Unit)
    (rootLtNext : root < next) (rootLtBound : root < bound)
    (treeLtBound : next + tree.numNodes < bound)
    (mapInjective : ∀ ⦃left right : ℕ⦄, left < bound → right < bound →
      mapVertex left = mapVertex right → left = right) :
    mapVertex root ∉
      (contourVertices next (next + 1) tree).map mapVertex := by
  intro rootMem
  obtain ⟨value, valueMem, valueEq⟩ := List.mem_map.mp rootMem
  have valueRange := (mem_contourVertices_iff next (next + 1) value tree).mp valueMem
  have valueLower : next ≤ value := by omega
  have valueLtBound : value < bound := by omega
  have valueRoot := mapInjective valueLtBound rootLtBound valueEq
  omega

theorem idxOf_mapped_root_contour_tail {α : Type*} [BEq α] [LawfulBEq α]
    (mapVertex : ℕ → α) {root next bound : ℕ}
    (left right : BinaryTree Unit)
    (rootLtNext : root < next) (rootLtBound : root < bound)
    (treeLtBound : next + (BinaryTree.node () left right).numNodes ≤ bound)
    (mapInjective : ∀ ⦃first second : ℕ⦄, first < bound → second < bound →
      mapVertex first = mapVertex second → first = second) :
    List.idxOf (mapVertex root)
        ((contourVertices next (next + 1) left).map mapVertex ++
          (contourVertices root (next + left.numNodes + 1) right).map mapVertex) =
      (contourVertices next (next + 1) left).length := by
  have rootNotMem := mapped_root_not_mem_leftContour mapVertex left rootLtNext
    rootLtBound (by
      simp only [BinaryTree.numNodes] at treeLtBound
      omega) mapInjective
  rw [List.idxOf_append, if_neg rootNotMem]
  cases right <;> simp [contourVertices]

theorem contourVertices_map_eq_imp_tree_eq {α : Type*} [BEq α] [LawfulBEq α]
    {root next bound : ℕ} (rootLtNext : root < next)
    (mapLeft mapRight : ℕ → α)
    (mapLeftInjective : ∀ ⦃first second : ℕ⦄,
      first < bound → second < bound →
      mapLeft first = mapLeft second → first = second)
    (mapRightInjective : ∀ ⦃first second : ℕ⦄,
      first < bound → second < bound →
      mapRight first = mapRight second → first = second) :
    ∀ {leftTree rightTree : BinaryTree Unit},
      root < bound → next + leftTree.numNodes ≤ bound →
      next + rightTree.numNodes ≤ bound →
      (contourVertices root next leftTree).map mapLeft =
        (contourVertices root next rightTree).map mapRight →
      leftTree = rightTree := by
  intro leftTree rightTree
  induction leftTree generalizing root next rightTree with
  | nil =>
      intro rootLtBound leftBound rightBound verticesEq
      cases rightTree with
      | nil => rfl
      | node value left right =>
          have lengthEq := congrArg List.length verticesEq
          simp [contourVertices, length_contourVertices] at lengthEq
  | node value left right leftInduction rightInduction =>
      intro rootLtBound leftBound rightBound verticesEq
      cases rightTree with
      | nil =>
          have lengthEq := congrArg List.length verticesEq
          simp [contourVertices, length_contourVertices] at lengthEq
      | node otherValue otherLeft otherRight =>
          simp only [contourVertices, List.map_cons, List.map_append] at verticesEq
          have rootEq : mapLeft root = mapRight root := by
            simpa using congrArg List.head? verticesEq
          simp only [BinaryTree.numNodes] at leftBound rightBound
          have tailsEq :
              (contourVertices next (next + 1) left).map mapLeft ++
                  (contourVertices root (next + left.numNodes + 1) right).map mapLeft =
                (contourVertices next (next + 1) otherLeft).map mapRight ++
                  (contourVertices root
                    (next + otherLeft.numNodes + 1) otherRight).map mapRight :=
            List.cons.inj verticesEq |>.2
          have leftIndex := idxOf_mapped_root_contour_tail mapLeft left right
            rootLtNext rootLtBound leftBound mapLeftInjective
          have rightIndex := idxOf_mapped_root_contour_tail mapRight otherLeft otherRight
            rootLtNext rootLtBound rightBound mapRightInjective
          have indexEq := congrArg (List.idxOf (mapLeft root)) tailsEq
          have leftLengthEq :
              (contourVertices next (next + 1) left).length =
                (contourVertices next (next + 1) otherLeft).length := by
            rw [leftIndex] at indexEq
            rw [rootEq, rightIndex] at indexEq
            exact indexEq
          have leftNodesEq : left.numNodes = otherLeft.numNodes := by
            rw [length_contourVertices, length_contourVertices] at leftLengthEq
            omega
          have leftListsEq :
              (contourVertices next (next + 1) left).map mapLeft =
                (contourVertices next (next + 1) otherLeft).map mapRight := by
            calc
              (contourVertices next (next + 1) left).map mapLeft =
                  List.take ((contourVertices next (next + 1) left).map mapLeft).length
                    ((contourVertices next (next + 1) left).map mapLeft ++
                      (contourVertices root
                        (next + left.numNodes + 1) right).map mapLeft) :=
                List.take_left.symm
              _ = List.take
                    ((contourVertices next (next + 1) left).map mapLeft).length
                    ((contourVertices next (next + 1) otherLeft).map mapRight ++
                      (contourVertices root
                        (next + otherLeft.numNodes + 1) otherRight).map mapRight) := by
                rw [tailsEq]
              _ = (contourVertices next (next + 1) otherLeft).map mapRight := by
                have mappedLengthEq :
                    ((contourVertices next (next + 1) left).map mapLeft).length =
                      ((contourVertices next (next + 1) otherLeft).map mapRight).length := by
                  simpa using leftLengthEq
                rw [mappedLengthEq, List.take_left]
          have leftTreeEq : left = otherLeft := by
            apply leftInduction (root := next) (next := next + 1)
              (rightTree := otherLeft) (by omega)
              (by omega) (by omega) (by omega)
            exact leftListsEq
          subst otherLeft
          have rightListsEq :
              (contourVertices root (next + left.numNodes + 1) right).map mapLeft =
                (contourVertices root (next + left.numNodes + 1) otherRight).map mapRight := by
            exact (List.append_right_inj
              ((contourVertices next (next + 1) left).map mapLeft)).mp
                (leftListsEq.symm ▸ tailsEq)
          have rightTreeEq : right = otherRight := by
            apply rightInduction (root := root)
              (next := next + left.numNodes + 1) (rightTree := otherRight)
              (by omega) rootLtBound (by omega) (by omega)
            exact rightListsEq
          subst otherRight
          rfl

theorem contourVertices_zero_one_mem_iff (tree : BinaryTree Unit) (value : ℕ) :
    value ∈ contourVertices 0 1 tree ↔ value < tree.numNodes + 1 := by
  rw [mem_contourVertices_iff]
  omega

def canonicalFin (tree : BinaryTree Unit) (value : ℕ) : Fin (tree.numNodes + 1) :=
  Fin.ofNat (tree.numNodes + 1) value

theorem canonicalFin_val_of_lt (tree : BinaryTree Unit) {value : ℕ}
    (valueLt : value < tree.numNodes + 1) :
    (canonicalFin tree value).val = value := by
  simp [canonicalFin, Nat.mod_eq_of_lt valueLt]

def contourFinVertices (tree : BinaryTree Unit) : List (Fin (tree.numNodes + 1)) :=
  (contourVertices 0 1 tree).map (canonicalFin tree)

@[simp]
theorem length_contourFinVertices (tree : BinaryTree Unit) :
    (contourFinVertices tree).length = 2 * tree.numNodes + 1 := by
  simp [contourFinVertices, length_contourVertices]

theorem contourFinVertices_ne_nil (tree : BinaryTree Unit) :
    contourFinVertices tree ≠ [] := by
  intro empty
  have lengthZero : (contourFinVertices tree).length = 0 := by simp [empty]
  rw [length_contourFinVertices] at lengthZero
  omega

@[simp]
theorem head_contourFinVertices (tree : BinaryTree Unit) :
    (contourFinVertices tree).head (contourFinVertices_ne_nil tree) = 0 := by
  cases tree <;> simp [contourFinVertices, contourVertices, canonicalFin]
  all_goals rfl

@[simp]
theorem getLast_contourFinVertices (tree : BinaryTree Unit) :
    (contourFinVertices tree).getLast (contourFinVertices_ne_nil tree) = 0 := by
  apply Option.some_injective
  rw [← List.getLast?_eq_some_getLast (contourFinVertices_ne_nil tree)]
  rw [contourFinVertices, List.getLast?_map, getLast?_contourVertices]
  simp [canonicalFin]

theorem mem_contourFinVertices_iff (tree : BinaryTree Unit)
    (value : Fin (tree.numNodes + 1)) :
    value ∈ contourFinVertices tree ↔ True := by
  constructor
  · intro _
    trivial
  · intro _
    rw [contourFinVertices, List.mem_map]
    refine ⟨value.val,
      (contourVertices_zero_one_mem_iff tree value.val).mpr value.isLt, ?_⟩
    apply Fin.ext
    exact canonicalFin_val_of_lt tree value.isLt

def contourEdges (root next : ℕ) : BinaryTree Unit → List (Sym2 ℕ)
  | .nil => []
  | .node _ left right =>
      s(root, next) :: (contourEdges next (next + 1) left ++
        s(root, next) :: contourEdges root (next + left.numNodes + 1) right)

theorem length_contourEdges (root next : ℕ) (tree : BinaryTree Unit) :
    (contourEdges root next tree).length = 2 * tree.numNodes := by
  induction tree generalizing root next with
  | nil => simp [contourEdges]
  | node _ left right leftInduction rightInduction =>
      simp [contourEdges, leftInduction, rightInduction]
      omega

def PairedEdgeList {α : Type*} [BEq α] [LawfulBEq α] (edges : List α) : Prop :=
  ∀ edge ∈ edges, 2 ≤ edges.count edge

theorem PairedEdgeList.map {α β : Type*} [BEq α] [LawfulBEq α]
    [BEq β] [LawfulBEq β] {edges : List α} (paired : PairedEdgeList edges)
    (mapEdge : α → β) : PairedEdgeList (edges.map mapEdge) := by
  intro mappedEdge mappedMem
  obtain ⟨edge, edgeMem, rfl⟩ := List.mem_map.mp mappedMem
  exact (paired edge edgeMem).trans List.count_le_count_map

theorem pairedEdgeList_contourEdges (root next : ℕ) (tree : BinaryTree Unit) :
    PairedEdgeList (contourEdges root next tree) := by
  induction tree generalizing root next with
  | nil => simp [PairedEdgeList, contourEdges]
  | node _ left right leftInduction rightInduction =>
      intro edge edgeMem
      let newEdge : Sym2 ℕ := s(root, next)
      let leftEdges := contourEdges next (next + 1) left
      let rightEdges := contourEdges root (next + left.numNodes + 1) right
      change edge ∈ newEdge :: (leftEdges ++ newEdge :: rightEdges) at edgeMem
      change 2 ≤ (newEdge :: (leftEdges ++ newEdge :: rightEdges)).count edge
      by_cases edgeNew : edge = newEdge
      · subst edge
        rw [List.count_cons_self, List.count_append, List.count_cons_self]
        omega
      · have oldEdge : edge ∈ leftEdges ∨ edge ∈ rightEdges := by
          simpa [edgeNew] using edgeMem
        rcases oldEdge with leftMem | rightMem
        · have leftCount := leftInduction next (next + 1) edge leftMem
          change 2 ≤ leftEdges.count edge at leftCount
          rw [List.count_cons_of_ne (Ne.symm edgeNew), List.count_append,
            List.count_cons_of_ne (Ne.symm edgeNew)]
          omega
        · have rightCount :=
            rightInduction root (next + left.numNodes + 1) edge rightMem
          change 2 ≤ rightEdges.count edge at rightCount
          rw [List.count_cons_of_ne (Ne.symm edgeNew), List.count_append,
            List.count_cons_of_ne (Ne.symm edgeNew)]
          omega

def edgeChain {α : Type*} (previous : α) : List α → List (Sym2 α)
  | [] => []
  | vertex :: vertices => s(previous, vertex) :: edgeChain vertex vertices

theorem edgeChain_append {α : Type*} (previous : α) (left right : List α) :
    edgeChain previous (left ++ right) =
      edgeChain previous left ++ edgeChain (left.getLastD previous) right := by
  induction left generalizing previous with
  | nil => simp [edgeChain]
  | cons vertex vertices inductionHypothesis =>
      simp only [List.cons_append, edgeChain, List.cons_append]
      rw [inductionHypothesis, List.getLastD_cons]

@[simp]
theorem getLastD_contourVertices (root next fallback : ℕ) (tree : BinaryTree Unit) :
    (contourVertices root next tree).getLastD fallback = root := by
  rw [List.getLastD_eq_getLast?, getLast?_contourVertices]
  simp

theorem edgeChain_contourVertices (previous root next : ℕ)
    (tree : BinaryTree Unit) :
    edgeChain previous (contourVertices root next tree) =
      s(previous, root) :: contourEdges root next tree := by
  induction tree generalizing previous root next with
  | nil => simp [edgeChain, contourVertices, contourEdges]
  | node _ left right leftInduction rightInduction =>
      rw [contourVertices, edgeChain]
      rw [edgeChain_append]
      rw [leftInduction, getLastD_contourVertices, rightInduction]
      simp [contourEdges]

def consecutiveEdges {α : Type*} : List α → List (Sym2 α)
  | [] => []
  | vertex :: vertices => edgeChain vertex vertices

theorem edgeChain_map {α β : Type*} (mapVertex : α → β)
    (previous : α) (vertices : List α) :
    edgeChain (mapVertex previous) (vertices.map mapVertex) =
      (edgeChain previous vertices).map (Sym2.map mapVertex) := by
  induction vertices generalizing previous with
  | nil => rfl
  | cons vertex vertices inductionHypothesis =>
      simp [edgeChain, inductionHypothesis]

theorem consecutiveEdges_map {α β : Type*} (mapVertex : α → β)
    (vertices : List α) :
    consecutiveEdges (vertices.map mapVertex) =
      (consecutiveEdges vertices).map (Sym2.map mapVertex) := by
  cases vertices with
  | nil => rfl
  | cons vertex vertices =>
      exact edgeChain_map mapVertex vertex vertices

theorem consecutiveEdges_append_singleton {α : Type*}
    (start finish : α) (vertices : List α) :
    consecutiveEdges ((start :: vertices) ++ [finish]) =
      consecutiveEdges (start :: vertices) ++
        [s((start :: vertices).getLastD start, finish)] := by
  change edgeChain start (vertices ++ [finish]) =
    edgeChain start vertices ++ [s((start :: vertices).getLastD start, finish)]
  rw [edgeChain_append]
  rw [List.getLastD_cons]
  rfl

theorem pathFinEdges_eq_consecutiveEdges {n internalCount : ℕ}
    (start finish : Fin n) (internalVertices : Fin internalCount → Fin n) :
    Walks.pathFinEdges internalCount start finish internalVertices =
      consecutiveEdges (start :: List.ofFn internalVertices ++ [finish]) := by
  induction internalCount generalizing finish with
  | zero =>
      simp [Walks.pathFinEdges.eq_def, consecutiveEdges.eq_def, edgeChain.eq_def]
  | succ internalCount inductionHypothesis =>
      let lastVertex := internalVertices (Fin.last internalCount)
      have ofFnInternal : List.ofFn internalVertices =
          List.ofFn (Fin.init internalVertices) ++ [lastVertex] :=
        by
          have initFunctions : (fun i => internalVertices i.castSucc) =
              Fin.init internalVertices := rfl
          have split := List.ofFn_succ' internalVertices
          rw [initFunctions] at split
          simpa only [List.concat_eq_append, lastVertex] using split
      change Walks.pathFinEdges internalCount.succ start finish internalVertices = _
      change (Walks.pathFinEdges internalCount start
        (internalVertices (Fin.last internalCount)) (Fin.init internalVertices) ++
          [s(internalVertices (Fin.last internalCount), finish)]) = _
      rw [inductionHypothesis lastVertex (Fin.init internalVertices)]
      rw [ofFnInternal]
      have endpoint :
          (start :: (List.ofFn (Fin.init internalVertices) ++ [lastVertex])).getLastD
            start = lastVertex := by
        rw [show start :: (List.ofFn (Fin.init internalVertices) ++ [lastVertex]) =
          (start :: List.ofFn (Fin.init internalVertices)) ++ [lastVertex] by simp,
          List.getLastD_concat]
      have appended := consecutiveEdges_append_singleton start finish
        (List.ofFn (Fin.init internalVertices) ++ [lastVertex])
      rw [endpoint] at appended
      simpa [lastVertex] using appended.symm

def cyclicVertices {n internalCount : ℕ}
    (walk : Walks.PositiveClosedWalk n internalCount) : List (Fin n) :=
  walk.1 :: List.ofFn walk.2 ++ [walk.1]

theorem closedWalkEdges_eq_consecutiveEdges {n internalCount : ℕ}
    (walk : Walks.PositiveClosedWalk n internalCount) :
    Walks.pathFinEdges internalCount walk.1 walk.1 walk.2 =
      consecutiveEdges (cyclicVertices walk) :=
  pathFinEdges_eq_consecutiveEdges walk.1 walk.1 walk.2

theorem closedWalkFinEdgeSupport_eq_consecutiveEdges_toFinset
    {n internalCount : ℕ} (walk : Walks.PositiveClosedWalk n internalCount) :
    Walks.closedWalkFinEdgeSupport walk =
      (consecutiveEdges (cyclicVertices walk)).toFinset := by
  rw [Walks.closedWalkFinEdgeSupport, closedWalkEdges_eq_consecutiveEdges]

theorem consecutiveEdges_contourVertices (root next : ℕ) (tree : BinaryTree Unit) :
    consecutiveEdges (contourVertices root next tree) = contourEdges root next tree := by
  induction tree generalizing root next with
  | nil => simp [consecutiveEdges, contourVertices, contourEdges, edgeChain]
  | node _ left right leftInduction rightInduction =>
      rw [contourVertices, consecutiveEdges, edgeChain_append]
      rw [edgeChain_contourVertices, getLastD_contourVertices,
        edgeChain_contourVertices]
      simp [contourEdges]

theorem consecutiveEdges_contourFinVertices (tree : BinaryTree Unit) :
    consecutiveEdges (contourFinVertices tree) =
      (contourEdges 0 1 tree).map (Sym2.map (canonicalFin tree)) := by
  rw [contourFinVertices, consecutiveEdges_map,
    consecutiveEdges_contourVertices]

theorem pairedEdgeList_contourFinVertices (tree : BinaryTree Unit) :
    PairedEdgeList (consecutiveEdges (contourFinVertices tree)) := by
  rw [consecutiveEdges_contourFinVertices]
  exact (pairedEdgeList_contourEdges 0 1 tree).map _

def contourWalk (tree : BinaryTree Unit) :
    Walks.PositiveClosedWalk (tree.numNodes + 1) (2 * tree.numNodes - 1) :=
  ⟨0, fun position =>
    (contourFinVertices tree).get ⟨position.val + 1, by
      rw [length_contourFinVertices]
      omega⟩⟩

theorem contourWalk_start (tree : BinaryTree Unit) : (contourWalk tree).1 = 0 := rfl

theorem contourWalk_internal (tree : BinaryTree Unit)
    (position : Fin (2 * tree.numNodes - 1)) :
    (contourWalk tree).2 position =
      (contourFinVertices tree).get ⟨position.val + 1, by
        rw [length_contourFinVertices]
        omega⟩ := rfl

theorem contourWalk_all_vertices_mem (tree : BinaryTree Unit)
    (nodesPos : 0 < tree.numNodes) (vertex : Fin (tree.numNodes + 1)) :
    vertex ∈ Walks.closedWalkVertices (contourWalk tree) := by
  rw [Walks.closedWalkVertices, Walks.mem_pathVertices_iff]
  by_cases vertexRoot : vertex = 0
  · exact Or.inl vertexRoot
  · right
    right
    have vertexMem : vertex ∈ contourFinVertices tree :=
      (mem_contourFinVertices_iff tree vertex).mpr trivial
    obtain ⟨position, positionValue⟩ := List.get_of_mem vertexMem
    have positionPos : 0 < position.val := by
      by_contra notPos
      have positionValZero : position.val = 0 := Nat.eq_zero_of_not_pos notPos
      have positionZero : position = ⟨0, by
          rw [length_contourFinVertices]
          omega⟩ := by
        apply Fin.ext
        exact positionValZero
      have firstValue : (contourFinVertices tree).get ⟨0, by
          rw [length_contourFinVertices]
          omega⟩ = 0 := by
        rw [List.get_eq_getElem, ← List.head_eq_getElem
          (contourFinVertices_ne_nil tree), head_contourFinVertices]
      have firstValueAtPosition : (contourFinVertices tree).get position = 0 := by
        rw [positionZero]
        exact firstValue
      exact vertexRoot (positionValue.symm.trans firstValueAtPosition)
    have positionBeforeLast : position.val < 2 * tree.numNodes := by
      have positionBound : position.val < 2 * tree.numNodes + 1 :=
        position.isLt.trans_eq (length_contourFinVertices tree)
      by_contra notBefore
      have positionValLast : position.val = 2 * tree.numNodes := by omega
      have positionLast : position = ⟨2 * tree.numNodes, by
          rw [length_contourFinVertices]
          omega⟩ := by
        apply Fin.ext
        exact positionValLast
      have lastValue : (contourFinVertices tree).get ⟨2 * tree.numNodes, by
          rw [length_contourFinVertices]
          omega⟩ = 0 := by
        calc
          (contourFinVertices tree).get ⟨2 * tree.numNodes, by
              rw [length_contourFinVertices]
              omega⟩ =
              (contourFinVertices tree).getLast (contourFinVertices_ne_nil tree) := by
            rw [List.get_eq_getElem, List.getLast_eq_getElem]
            congr
            have lengthEq := length_contourFinVertices tree
            omega
          _ = 0 := getLast_contourFinVertices tree
      have lastValueAtPosition : (contourFinVertices tree).get position = 0 := by
        rw [positionLast]
        exact lastValue
      exact vertexRoot (positionValue.symm.trans lastValueAtPosition)
    let internalPosition : Fin (2 * tree.numNodes - 1) :=
      ⟨position.val - 1, by omega⟩
    refine ⟨internalPosition, ?_⟩
    rw [contourWalk_internal]
    have indexEq : (⟨internalPosition.val + 1, by
        rw [length_contourFinVertices]
        omega⟩ : Fin (contourFinVertices tree).length) = position := by
      apply Fin.ext
      change position.val - 1 + 1 = position.val
      omega
    rw [indexEq]
    exact positionValue

theorem card_closedWalkVertices_contourWalk (tree : BinaryTree Unit)
    (nodesPos : 0 < tree.numNodes) :
    (Walks.closedWalkVertices (contourWalk tree)).card = tree.numNodes + 1 := by
  have allVertices : Walks.closedWalkVertices (contourWalk tree) = Finset.univ :=
    Finset.eq_univ_of_forall (contourWalk_all_vertices_mem tree nodesPos)
  rw [allVertices, Finset.card_univ, Fintype.card_fin]

theorem cyclicVertices_contourWalk (tree : BinaryTree Unit)
    (nodesPos : 0 < tree.numNodes) :
    cyclicVertices (contourWalk tree) = contourFinVertices tree := by
  apply List.ext_get
  · simp [cyclicVertices, length_contourFinVertices]
    omega
  · intro position cyclicBound contourBound
    by_cases positionZero : position = 0
    · subst position
      rw [List.get_eq_getElem, List.get_eq_getElem]
      change (contourWalk tree).1 = (contourFinVertices tree)[0]
      rw [contourWalk_start]
      calc
        (0 : Fin (tree.numNodes + 1)) =
            (contourFinVertices tree).head (contourFinVertices_ne_nil tree) :=
          (head_contourFinVertices tree).symm
        _ = (contourFinVertices tree)[0] :=
          List.head_eq_getElem (contourFinVertices_ne_nil tree)
    · by_cases positionLast : position = 2 * tree.numNodes
      · subst position
        have cyclicValue : (cyclicVertices (contourWalk tree)).get
            ⟨2 * tree.numNodes, cyclicBound⟩ = 0 := by
          let explicitVertices :=
            ((contourWalk tree).1 :: List.ofFn (contourWalk tree).2) ++
              [(contourWalk tree).1]
          have explicitBound : 2 * tree.numNodes < explicitVertices.length := by
            simpa only [explicitVertices, cyclicVertices] using cyclicBound
          have explicitValue : explicitVertices.get
              ⟨2 * tree.numNodes, explicitBound⟩ = 0 := by
            rw [List.get_eq_getElem]
            change (((contourWalk tree).1 :: List.ofFn (contourWalk tree).2) ++
              [(contourWalk tree).1])[2 * tree.numNodes] = 0
            rw [List.getElem_append_right (by simp; omega)]
            simp [contourWalk_start]
          simpa only [explicitVertices, cyclicVertices] using explicitValue
        have contourValue : (contourFinVertices tree).get
            ⟨2 * tree.numNodes, contourBound⟩ = 0 := by
          let lastIndex : Fin (contourFinVertices tree).length :=
            ⟨(contourFinVertices tree).length - 1, by
              have lengthPositive : 0 < (contourFinVertices tree).length := by
                rw [length_contourFinVertices]
                omega
              omega⟩
          have indexEq : (⟨2 * tree.numNodes, contourBound⟩ :
              Fin (contourFinVertices tree).length) = lastIndex := by
            apply Fin.ext
            simp [lastIndex, length_contourFinVertices]
          rw [indexEq, List.get_eq_getElem]
          change (contourFinVertices tree)[(contourFinVertices tree).length - 1] = 0
          rw [← List.getLast_eq_getElem (contourFinVertices_ne_nil tree),
            getLast_contourFinVertices]
        exact cyclicValue.trans contourValue.symm
      · have positionPos : 0 < position := Nat.pos_of_ne_zero positionZero
        have positionBeforeLast : position < 2 * tree.numNodes := by
          have contourLength := length_contourFinVertices tree
          omega
        let internalPosition : Fin (2 * tree.numNodes - 1) :=
          ⟨position - 1, by omega⟩
        have internalValue := contourWalk_internal tree internalPosition
        have contourIndex : internalPosition.val + 1 = position := by
          simp [internalPosition]
          omega
        rw [List.get_eq_getElem, List.get_eq_getElem]
        calc
          (cyclicVertices (contourWalk tree))[position] =
              (contourWalk tree).2 internalPosition := by
            let explicitVertices :=
              ((contourWalk tree).1 :: List.ofFn (contourWalk tree).2) ++
                [(contourWalk tree).1]
            have explicitBound : position < explicitVertices.length := by
              simpa only [explicitVertices, cyclicVertices] using cyclicBound
            have explicitValue : explicitVertices[position] =
                (contourWalk tree).2 internalPosition := by
              change (((contourWalk tree).1 :: List.ofFn (contourWalk tree).2) ++
                [(contourWalk tree).1])[position] =
                  (contourWalk tree).2 internalPosition
              rw [List.getElem_append_left (by simp; omega)]
              rw [List.getElem_cons]
              simp only [positionZero, ↓reduceDIte]
              rw [List.getElem_ofFn]
            simpa only [explicitVertices, cyclicVertices] using explicitValue
          _ = (contourFinVertices tree).get ⟨internalPosition.val + 1, by
                rw [length_contourFinVertices]
                omega⟩ := internalValue
          _ = (contourFinVertices tree)[position] := by
            rw [List.get_eq_getElem]
            congr

theorem pairedEdgeList_closedWalk_contourWalk (tree : BinaryTree Unit)
    (nodesPos : 0 < tree.numNodes) :
    PairedEdgeList
      (Walks.pathFinEdges (2 * tree.numNodes - 1) (contourWalk tree).1
        (contourWalk tree).1 (contourWalk tree).2) := by
  rw [closedWalkEdges_eq_consecutiveEdges, cyclicVertices_contourWalk tree nodesPos]
  exact pairedEdgeList_contourFinVertices tree

theorem singletonFree_of_pairedFinEdges {n internalCount : ℕ}
    {walk : Walks.PositiveClosedWalk n internalCount}
    (paired : PairedEdgeList
      (Walks.pathFinEdges internalCount walk.1 walk.1 walk.2)) :
    Walks.SingletonFree walk := by
  intro edge edgeMem
  have edgeListMem := (Walks.mem_edgeSupport_iff walk edge).mp edgeMem
  rw [Walks.closedWalkEdges, ← Walks.map_pathFinEdges_finEdgeToUpperIndex] at edgeListMem
  obtain ⟨finEdge, finEdgeMem, edgeEq⟩ := List.mem_map.mp edgeListMem
  subst edge
  have countEq := @List.count_map_of_injective
    (Sym2 (Fin n)) Helpers.UpperIndex
    (inferInstance : BEq (Sym2 (Fin n))) inferInstance
    instBEqOfDecidableEq inferInstance
    (Walks.pathFinEdges internalCount walk.1 walk.1 walk.2)
    Walks.finEdgeToUpperIndex Walks.finEdgeToUpperIndex.injective finEdge
  rw [Walks.edgeMultiplicity, Walks.closedWalkEdges,
    ← Walks.map_pathFinEdges_finEdgeToUpperIndex, countEq]
  exact paired finEdge finEdgeMem

theorem singletonFree_contourWalk (tree : BinaryTree Unit)
    (nodesPos : 0 < tree.numNodes) :
    Walks.SingletonFree (contourWalk tree) :=
  singletonFree_of_pairedFinEdges
    (pairedEdgeList_closedWalk_contourWalk tree nodesPos)

theorem edgeSupport_card_contourWalk (tree : BinaryTree Unit)
    (nodesPos : 0 < tree.numNodes) :
    (Walks.edgeSupport (contourWalk tree)).card = tree.numNodes := by
  have singletonFree := singletonFree_contourWalk tree nodesPos
  have twiceEdges :=
    Walks.two_mul_card_edgeSupport_le_length_of_singletonFree singletonFree
  have graphBound := Walks.card_closedWalkVertices_le_edgeSupport_add_one
    (contourWalk tree)
  rw [card_closedWalkVertices_contourWalk tree nodesPos] at graphBound
  change 2 * (Walks.edgeSupport (contourWalk tree)).card ≤
    2 * tree.numNodes - 1 + 1 at twiceEdges
  omega

theorem contourWalk_mem_leadingProfile (tree : BinaryTree Unit)
    (nodesPos : 0 < tree.numNodes) :
    contourWalk tree ∈ Walks.walksWithProfile (tree.numNodes + 1)
      (2 * tree.numNodes - 1) (tree.numNodes + 1) tree.numNodes := by
  rw [Walks.mem_walksWithProfile_iff]
  exact ⟨singletonFree_contourWalk tree nodesPos,
    card_closedWalkVertices_contourWalk tree nodesPos,
    edgeSupport_card_contourWalk tree nodesPos⟩

def mapWalk {source target internalCount : ℕ}
    (label : Fin source ↪ Fin target)
    (walk : Walks.PositiveClosedWalk source internalCount) :
    Walks.PositiveClosedWalk target internalCount :=
  ⟨label walk.1, fun position => label (walk.2 position)⟩

theorem pathFinEdges_mapWalk {source target internalCount : ℕ}
    (label : Fin source ↪ Fin target)
    (start finish : Fin source) (internalVertices : Fin internalCount → Fin source) :
    Walks.pathFinEdges internalCount (label start) (label finish)
        (fun position => label (internalVertices position)) =
      (Walks.pathFinEdges internalCount start finish internalVertices).map
        (Sym2.map label) := by
  induction internalCount generalizing start finish with
  | zero => simp [Walks.pathFinEdges]
  | succ internalCount inductionHypothesis =>
      simp only [Walks.pathFinEdges, List.map_append, List.map_singleton,
        Sym2.map_mk]
      rw [show Fin.init (fun position => label (internalVertices position)) =
        fun position => label (Fin.init internalVertices position) by rfl]
      rw [inductionHypothesis]

theorem closedWalkFinEdges_mapWalk {source target internalCount : ℕ}
    (label : Fin source ↪ Fin target)
    (walk : Walks.PositiveClosedWalk source internalCount) :
    Walks.pathFinEdges internalCount (mapWalk label walk).1
        (mapWalk label walk).1 (mapWalk label walk).2 =
      (Walks.pathFinEdges internalCount walk.1 walk.1 walk.2).map
        (Sym2.map label) :=
  pathFinEdges_mapWalk label walk.1 walk.1 walk.2

theorem pathVertices_mapWalk {source target internalCount : ℕ}
    (label : Fin source ↪ Fin target)
    (start finish : Fin source) (internalVertices : Fin internalCount → Fin source) :
    Walks.pathVertices internalCount (label start) (label finish)
        (fun position => label (internalVertices position)) =
      (Walks.pathVertices internalCount start finish internalVertices).map label := by
  induction internalCount generalizing start finish with
  | zero =>
      ext vertex
      simp [Walks.pathVertices]
  | succ internalCount inductionHypothesis =>
      simp only [Walks.pathVertices]
      rw [show Fin.init (fun position => label (internalVertices position)) =
        fun position => label (Fin.init internalVertices position) by rfl]
      rw [inductionHypothesis]
      ext vertex
      simp

theorem closedWalkVertices_mapWalk {source target internalCount : ℕ}
    (label : Fin source ↪ Fin target)
    (walk : Walks.PositiveClosedWalk source internalCount) :
    Walks.closedWalkVertices (mapWalk label walk) =
      (Walks.closedWalkVertices walk).map label :=
  pathVertices_mapWalk label walk.1 walk.1 walk.2

theorem singletonFree_mapWalk_of_paired {source target internalCount : ℕ}
    (label : Fin source ↪ Fin target)
    (walk : Walks.PositiveClosedWalk source internalCount)
    (paired : PairedEdgeList
      (Walks.pathFinEdges internalCount walk.1 walk.1 walk.2)) :
    Walks.SingletonFree (mapWalk label walk) := by
  apply singletonFree_of_pairedFinEdges
  rw [closedWalkFinEdges_mapWalk]
  exact paired.map (Sym2.map label)

theorem card_closedWalkVertices_mapWalk {source target internalCount : ℕ}
    (label : Fin source ↪ Fin target)
    (walk : Walks.PositiveClosedWalk source internalCount) :
    (Walks.closedWalkVertices (mapWalk label walk)).card =
      (Walks.closedWalkVertices walk).card := by
  rw [closedWalkVertices_mapWalk, Finset.card_map]

theorem map_contourWalk_mem_leadingProfile {target : ℕ}
    (tree : BinaryTree Unit) (nodesPos : 0 < tree.numNodes)
    (label : Fin (tree.numNodes + 1) ↪ Fin target) :
    mapWalk label (contourWalk tree) ∈
      Walks.walksWithProfile target (2 * tree.numNodes - 1)
        (tree.numNodes + 1) tree.numNodes := by
  rw [Walks.mem_walksWithProfile_iff]
  have singletonFree := singletonFree_mapWalk_of_paired label (contourWalk tree)
    (pairedEdgeList_closedWalk_contourWalk tree nodesPos)
  have vertexCard := card_closedWalkVertices_mapWalk label (contourWalk tree)
  rw [card_closedWalkVertices_contourWalk tree nodesPos] at vertexCard
  have twiceEdges :=
    Walks.two_mul_card_edgeSupport_le_length_of_singletonFree singletonFree
  have graphBound := Walks.card_closedWalkVertices_le_edgeSupport_add_one
    (mapWalk label (contourWalk tree))
  rw [vertexCard] at graphBound
  change 2 * (Walks.edgeSupport (mapWalk label (contourWalk tree))).card ≤
    2 * tree.numNodes - 1 + 1 at twiceEdges
  refine ⟨singletonFree, vertexCard, ?_⟩
  omega

abbrev FixedTree (nodeCount : ℕ) := ↥(BinaryTree.treesOfNumNodesEq nodeCount)

abbrev LeadingCode (target nodeCount : ℕ) :=
  FixedTree nodeCount × (Fin (nodeCount + 1) ↪ Fin target)

theorem fixedTree_numNodes {nodeCount : ℕ} (tree : FixedTree nodeCount) :
    tree.val.numNodes = nodeCount :=
  BinaryTree.mem_treesOfNumNodesEq.mp tree.property

def sizedContourWalk {nodeCount : ℕ} (tree : FixedTree nodeCount) :
    Walks.PositiveClosedWalk (nodeCount + 1) (2 * nodeCount - 1) := by
  rw [← fixedTree_numNodes tree]
  exact contourWalk tree.val

theorem cyclicVertices_mapWalk {source target internalCount : ℕ}
    (label : Fin source ↪ Fin target)
    (walk : Walks.PositiveClosedWalk source internalCount) :
    cyclicVertices (mapWalk label walk) = (cyclicVertices walk).map label := by
  simp [cyclicVertices, mapWalk, List.map_ofFn, Function.comp_def]

theorem cyclicVertices_sizedContourWalk {nodeCount : ℕ}
    (tree : FixedTree nodeCount) (nodesPos : 0 < nodeCount) :
    cyclicVertices (sizedContourWalk tree) =
      (contourVertices 0 1 tree.val).map
        (fun value => Fin.ofNat (nodeCount + 1) value) := by
  obtain ⟨tree, treeMem⟩ := tree
  have nodeCountEq := BinaryTree.mem_treesOfNumNodesEq.mp treeMem
  subst nodeCount
  rw [show sizedContourWalk ⟨tree, treeMem⟩ = contourWalk tree by rfl,
    cyclicVertices_contourWalk tree nodesPos]
  rfl

def leadingCodeWalk {target nodeCount : ℕ}
    (code : LeadingCode target nodeCount) :
    Walks.PositiveClosedWalk target (2 * nodeCount - 1) :=
  mapWalk code.2 (sizedContourWalk code.1)

theorem leadingCodeWalk_mem_profile {target nodeCount : ℕ}
    (nodesPos : 0 < nodeCount) (code : LeadingCode target nodeCount) :
    leadingCodeWalk code ∈
      Walks.walksWithProfile target (2 * nodeCount - 1)
        (nodeCount + 1) nodeCount := by
  obtain ⟨⟨tree, treeMem⟩, label⟩ := code
  have nodeCountEq := BinaryTree.mem_treesOfNumNodesEq.mp treeMem
  subst nodeCount
  simpa [leadingCodeWalk, sizedContourWalk] using
    map_contourWalk_mem_leadingProfile tree nodesPos label

theorem mapWalk_injective_of_all_vertices {source target internalCount : ℕ}
    (walk : Walks.PositiveClosedWalk source internalCount)
    (allVertices : Walks.closedWalkVertices walk = Finset.univ) :
    Function.Injective (fun label : Fin source ↪ Fin target => mapWalk label walk) := by
  intro leftLabel rightLabel walksEq
  apply DFunLike.ext _ _
  intro vertex
  have vertexMem : vertex ∈ Walks.closedWalkVertices walk := by
    rw [allVertices]
    simp
  rw [Walks.closedWalkVertices, Walks.mem_pathVertices_iff] at vertexMem
  rcases vertexMem with vertexStart | vertexFinish | ⟨position, vertexInternal⟩
  · subst vertex
    exact congrArg Prod.fst walksEq
  · subst vertex
    exact congrArg Prod.fst walksEq
  · subst vertex
    have internalEq := congrArg Prod.snd walksEq
    exact congrFun internalEq position

theorem sizedContourWalk_all_vertices {nodeCount : ℕ}
    (tree : FixedTree nodeCount) (nodesPos : 0 < nodeCount) :
    Walks.closedWalkVertices (sizedContourWalk tree) = Finset.univ := by
  obtain ⟨tree, treeMem⟩ := tree
  have nodeCountEq := BinaryTree.mem_treesOfNumNodesEq.mp treeMem
  subst nodeCount
  rw [show sizedContourWalk ⟨tree, treeMem⟩ = contourWalk tree by rfl]
  exact Finset.eq_univ_of_forall (contourWalk_all_vertices_mem tree nodesPos)

theorem leadingCodeWalk_injective {target nodeCount : ℕ}
    (nodesPos : 0 < nodeCount) :
    Function.Injective
      (leadingCodeWalk : LeadingCode target nodeCount →
        Walks.PositiveClosedWalk target (2 * nodeCount - 1)) := by
  rintro ⟨leftTree, leftLabel⟩ ⟨rightTree, rightLabel⟩ walksEq
  have cyclicEq := congrArg cyclicVertices walksEq
  simp only [leadingCodeWalk] at cyclicEq
  rw [cyclicVertices_mapWalk, cyclicVertices_mapWalk,
    cyclicVertices_sizedContourWalk leftTree nodesPos,
    cyclicVertices_sizedContourWalk rightTree nodesPos] at cyclicEq
  have mapLeftInjective : ∀ ⦃first second : ℕ⦄,
      first < nodeCount + 1 → second < nodeCount + 1 →
      leftLabel (Fin.ofNat (nodeCount + 1) first) =
        leftLabel (Fin.ofNat (nodeCount + 1) second) → first = second := by
    intro first second firstLt secondLt valuesEq
    have finEq := leftLabel.injective valuesEq
    simpa [Fin.ofNat, Nat.mod_eq_of_lt firstLt, Nat.mod_eq_of_lt secondLt] using
      congrArg Fin.val finEq
  have mapRightInjective : ∀ ⦃first second : ℕ⦄,
      first < nodeCount + 1 → second < nodeCount + 1 →
      rightLabel (Fin.ofNat (nodeCount + 1) first) =
        rightLabel (Fin.ofNat (nodeCount + 1) second) → first = second := by
    intro first second firstLt secondLt valuesEq
    have finEq := rightLabel.injective valuesEq
    simpa [Fin.ofNat, Nat.mod_eq_of_lt firstLt, Nat.mod_eq_of_lt secondLt] using
      congrArg Fin.val finEq
  have treeValueEq : leftTree.val = rightTree.val := by
    apply contourVertices_map_eq_imp_tree_eq (root := 0) (next := 1)
      (bound := nodeCount + 1) (by omega)
      (fun value => leftLabel (Fin.ofNat (nodeCount + 1) value))
      (fun value => rightLabel (Fin.ofNat (nodeCount + 1) value))
      mapLeftInjective mapRightInjective (by omega)
    · rw [fixedTree_numNodes leftTree]
      omega
    · rw [fixedTree_numNodes rightTree]
      omega
    · simpa [List.map_map, Function.comp_def] using cyclicEq
  have treeEq : leftTree = rightTree := Subtype.ext treeValueEq
  subst rightTree
  have labelEq : leftLabel = rightLabel := by
    apply mapWalk_injective_of_all_vertices (sizedContourWalk leftTree)
      (sizedContourWalk_all_vertices leftTree nodesPos)
    exact walksEq
  subst rightLabel
  rfl

theorem card_leadingCode (target nodeCount : ℕ) :
    Fintype.card (LeadingCode target nodeCount) =
      catalan nodeCount * target.descFactorial (nodeCount + 1) := by
  rw [Fintype.card_prod, Fintype.card_coe,
    BinaryTree.treesOfNumNodesEq_card_eq_catalan,
    Fintype.card_embedding_eq]
  simp

theorem path_card_equality_step {n internalCount : ℕ}
    (start finish : Fin n) (internalVertices : Fin (internalCount + 1) → Fin n)
    (cardEq :
      (Walks.pathVertices (internalCount + 1) start finish internalVertices).card =
        (Walks.pathFinEdges (internalCount + 1) start finish
          internalVertices).toFinset.card + 1) :
    let lastVertex := internalVertices (Fin.last internalCount)
    let oldVertices := Walks.pathVertices internalCount start lastVertex
      (Fin.init internalVertices)
    let oldEdges := (Walks.pathFinEdges internalCount start lastVertex
      (Fin.init internalVertices)).toFinset
    let newEdge : Sym2 (Fin n) := s(lastVertex, finish)
    oldVertices.card = oldEdges.card + 1 ∧
      (finish ∈ oldVertices ↔ newEdge ∈ oldEdges) := by
  dsimp only
  let lastVertex := internalVertices (Fin.last internalCount)
  let oldVertices := Walks.pathVertices internalCount start lastVertex
    (Fin.init internalVertices)
  let oldEdgeList := Walks.pathFinEdges internalCount start lastVertex
    (Fin.init internalVertices)
  let oldEdges := oldEdgeList.toFinset
  let newEdge : Sym2 (Fin n) := s(lastVertex, finish)
  have oldBound : oldVertices.card ≤ oldEdges.card + 1 :=
    Walks.card_pathVertices_le_card_pathFinEdges_add_one internalCount start
      lastVertex (Fin.init internalVertices)
  have freshVertexFreshEdge : finish ∉ oldVertices → newEdge ∉ oldEdges := by
    intro finishFresh newEdgeOld
    have finishInNew : finish ∈ newEdge := by simp [newEdge, Sym2.mem_iff]
    exact finishFresh (Walks.mem_pathVertices_of_mem_pathFinEdges internalCount
      start lastVertex (Fin.init internalVertices) newEdgeOld finishInNew)
  have expandedCardEq : (insert finish oldVertices).card =
      (insert newEdge oldEdges).card + 1 := by
    simpa [Walks.pathVertices, Walks.pathFinEdges, lastVertex, oldVertices,
      oldEdgeList, oldEdges, newEdge] using cardEq
  by_cases finishOld : finish ∈ oldVertices
  · have edgeOld : newEdge ∈ oldEdges := by
      by_contra edgeFresh
      rw [Finset.insert_eq_self.mpr finishOld,
        Finset.card_insert_of_notMem edgeFresh] at expandedCardEq
      omega
    rw [Finset.insert_eq_self.mpr finishOld,
      Finset.insert_eq_self.mpr edgeOld] at expandedCardEq
    exact ⟨expandedCardEq, ⟨fun _ => edgeOld, fun _ => finishOld⟩⟩
  · have edgeFresh := freshVertexFreshEdge finishOld
    rw [Finset.card_insert_of_notMem finishOld,
      Finset.card_insert_of_notMem edgeFresh] at expandedCardEq
    have oldEq : oldVertices.card = oldEdges.card + 1 := by omega
    exact ⟨oldEq, ⟨fun old => (finishOld old).elim,
      fun old => (edgeFresh old).elim⟩⟩

def pathStack {n : ℕ} :
    (internalCount : ℕ) → Fin n → Fin n →
      (Fin internalCount → Fin n) → List (Fin n)
  | 0, start, finish, _ => [finish, start]
  | internalCount + 1, start, finish, internalVertices =>
      let lastVertex := internalVertices (Fin.last internalCount)
      let oldVertices := Walks.pathVertices internalCount start lastVertex
        (Fin.init internalVertices)
      if finish ∈ oldVertices then
        (pathStack internalCount start lastVertex (Fin.init internalVertices)).tail
      else
        finish :: pathStack internalCount start lastVertex (Fin.init internalVertices)

theorem mem_edgeChain_imp_endpoint_mem {α : Type*}
    {previous : α} {vertices : List α} {edge : Sym2 α}
    (edgeMem : edge ∈ edgeChain previous vertices) {vertex : α}
    (vertexMem : vertex ∈ edge) : vertex = previous ∨ vertex ∈ vertices := by
  induction vertices generalizing previous with
  | nil => simp [edgeChain] at edgeMem
  | cons next rest inductionHypothesis =>
      simp only [edgeChain, List.mem_cons] at edgeMem
      rcases edgeMem with rfl | edgeLater
      · rcases Sym2.mem_iff.mp vertexMem with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_self ..)
      · have endpoint := inductionHypothesis edgeLater
        rcases endpoint with rfl | endpointRest
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ endpointRest)

theorem pair_head_mem_consecutiveEdges_imp {α : Type*}
    {head next vertex : α} {rest : List α}
    (nodup : (head :: next :: rest).Nodup)
    (edgeMem : s(head, vertex) ∈ consecutiveEdges (head :: next :: rest)) :
    vertex = next := by
  simp only [consecutiveEdges, edgeChain, List.mem_cons] at edgeMem
  rcases edgeMem with firstEdge | laterEdge
  · rw [Sym2.eq_iff] at firstEdge
    rcases firstEdge with ⟨headEq, vertexEq⟩ | ⟨headEq, vertexEq⟩
    · exact vertexEq
    · subst next
      simp at nodup
  · have headMem : head ∈ s(head, vertex) := by simp [Sym2.mem_iff]
    have endpoint := mem_edgeChain_imp_endpoint_mem laterEdge headMem
    have headNotMem : head ∉ next :: rest := (List.nodup_cons.mp nodup).1
    have headInTail : head ∈ next :: rest := by
      rcases endpoint with headEq | headRest
      · exact List.mem_cons.mpr (Or.inl headEq)
      · exact List.mem_cons_of_mem next headRest
    exact (headNotMem headInTail).elim

def PathStackInvariant {n internalCount : ℕ}
    (start finish : Fin n) (internalVertices : Fin internalCount → Fin n) : Prop :=
  let stack := pathStack internalCount start finish internalVertices
  let vertices := Walks.pathVertices internalCount start finish internalVertices
  let edges := Walks.pathFinEdges internalCount start finish internalVertices
  stack.Nodup ∧ stack.head? = some finish ∧
    (∀ vertex ∈ stack, vertex ∈ vertices) ∧
    ∀ edge, edges.count edge = 1 ↔ edge ∈ consecutiveEdges stack

theorem pathStack_invariant {n internalCount : ℕ}
    (start finish : Fin n) (internalVertices : Fin internalCount → Fin n)
    (cardEq :
      (Walks.pathVertices internalCount start finish internalVertices).card =
        (Walks.pathFinEdges internalCount start finish
          internalVertices).toFinset.card + 1)
    (countLeTwo : ∀ edge,
      (Walks.pathFinEdges internalCount start finish internalVertices).count edge ≤ 2) :
    PathStackInvariant start finish internalVertices := by
  induction internalCount generalizing finish with
  | zero =>
      have startNeFinish : start ≠ finish := by
        intro startEq
        subst finish
        simp [Walks.pathVertices, Walks.pathFinEdges] at cardEq
      have finishNeStart : finish ≠ start := Ne.symm startNeFinish
      change [finish, start].Nodup ∧ [finish, start].head? = some finish ∧
        (∀ vertex ∈ [finish, start], vertex ∈ ({start, finish} : Finset (Fin n))) ∧
        ∀ edge, [s(start, finish)].count edge = 1 ↔
          edge ∈ consecutiveEdges [finish, start]
      refine ⟨by simp [finishNeStart], rfl, ?_, ?_⟩
      · intro vertex vertexMem
        simpa [or_comm] using vertexMem
      · intro edge
        rw [List.count_singleton]
        simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not, beq_iff_eq]
        simp [consecutiveEdges, edgeChain, Sym2.eq_swap]
        exact eq_comm
  | succ internalCount inductionHypothesis =>
      let lastVertex := internalVertices (Fin.last internalCount)
      let oldInternal := Fin.init internalVertices
      let oldVertices := Walks.pathVertices internalCount start lastVertex oldInternal
      let oldEdges := Walks.pathFinEdges internalCount start lastVertex oldInternal
      let newEdge : Sym2 (Fin n) := s(lastVertex, finish)
      have step := path_card_equality_step start finish internalVertices cardEq
      change oldVertices.card = oldEdges.toFinset.card + 1 ∧
        (finish ∈ oldVertices ↔ newEdge ∈ oldEdges.toFinset) at step
      have oldCountLeTwo : ∀ edge, oldEdges.count edge ≤ 2 := by
        intro edge
        have totalBound := countLeTwo edge
        simp only [Walks.pathFinEdges, List.count_append, List.count_singleton] at totalBound
        exact (Nat.le_add_right (oldEdges.count edge)
          (if newEdge == edge then 1 else 0)).trans totalBound
      have oldInvariant := inductionHypothesis lastVertex oldInternal step.1 oldCountLeTwo
      change
        let stack := pathStack (internalCount + 1) start finish internalVertices
        let vertices := Walks.pathVertices (internalCount + 1) start finish internalVertices
        let edges := Walks.pathFinEdges (internalCount + 1) start finish internalVertices
        stack.Nodup ∧ stack.head? = some finish ∧
          (∀ vertex ∈ stack, vertex ∈ vertices) ∧
          ∀ edge, edges.count edge = 1 ↔ edge ∈ consecutiveEdges stack
      dsimp only
      change
        (if finish ∈ oldVertices then
            (pathStack internalCount start lastVertex oldInternal).tail
          else finish :: pathStack internalCount start lastVertex oldInternal).Nodup ∧
        (if finish ∈ oldVertices then
            (pathStack internalCount start lastVertex oldInternal).tail
          else finish :: pathStack internalCount start lastVertex oldInternal).head? =
            some finish ∧
        (∀ vertex ∈ (if finish ∈ oldVertices then
            (pathStack internalCount start lastVertex oldInternal).tail
          else finish :: pathStack internalCount start lastVertex oldInternal),
            vertex ∈ insert finish oldVertices) ∧
        ∀ edge, (oldEdges ++ [newEdge]).count edge = 1 ↔
          edge ∈ consecutiveEdges (if finish ∈ oldVertices then
            (pathStack internalCount start lastVertex oldInternal).tail
          else finish :: pathStack internalCount start lastVertex oldInternal)
      change
        (pathStack internalCount start lastVertex oldInternal).Nodup ∧
          (pathStack internalCount start lastVertex oldInternal).head? = some lastVertex ∧
          (∀ vertex ∈ pathStack internalCount start lastVertex oldInternal,
            vertex ∈ oldVertices) ∧
          (∀ edge, oldEdges.count edge = 1 ↔
            edge ∈ consecutiveEdges
              (pathStack internalCount start lastVertex oldInternal)) at oldInvariant
      by_cases finishOld : finish ∈ oldVertices
      · have newEdgeOld := step.2.mp finishOld
        have newEdgeCountPos : 0 < oldEdges.count newEdge :=
          List.count_pos_iff.mpr (by simpa using newEdgeOld)
        have newEdgeOldCount : oldEdges.count newEdge = 1 := by
          have totalNewBound := countLeTwo newEdge
          change (oldEdges ++ [newEdge]).count newEdge ≤ 2 at totalNewBound
          simp only [List.count_append, List.count_singleton, beq_self_eq_true,
            ↓reduceIte] at totalNewBound
          omega
        have newEdgeStack : newEdge ∈ consecutiveEdges
            (pathStack internalCount start lastVertex oldInternal) :=
          (oldInvariant.2.2.2 newEdge).mp newEdgeOldCount
        obtain ⟨stackNext, stackRest, stackEq⟩ :
            ∃ stackNext stackRest,
              pathStack internalCount start lastVertex oldInternal =
                lastVertex :: stackNext :: stackRest := by
          cases stack : pathStack internalCount start lastVertex oldInternal with
          | nil => simp [stack] at oldInvariant
          | cons stackHead stackTail =>
              have stackHeadEq : stackHead = lastVertex := by
                simpa [stack] using oldInvariant.2.1
              subst stackHead
              cases stackTail with
              | nil => simp [stack, consecutiveEdges, edgeChain] at newEdgeStack
              | cons stackNext stackRest => exact ⟨stackNext, stackRest, rfl⟩
        have finishEq : finish = stackNext := by
          apply pair_head_mem_consecutiveEdges_imp
            (stackEq ▸ oldInvariant.1)
          simpa [newEdge, stackEq] using newEdgeStack
        subst finish
        have stackNodup : (lastVertex :: stackNext :: stackRest).Nodup := by
          rw [← stackEq]
          exact oldInvariant.1
        rw [if_pos finishOld, stackEq]
        simp only [List.tail_cons]
        refine ⟨stackNodup.tail, rfl, ?_, ?_⟩
        · intro vertex vertexMem
          exact Finset.mem_insert_of_mem (oldInvariant.2.2.1 vertex
            (by rw [stackEq]; exact List.mem_cons_of_mem _ vertexMem))
        · intro edge
          by_cases edgeNew : edge = newEdge
          · subst edge
            have newNotTail : newEdge ∉ consecutiveEdges (stackNext :: stackRest) := by
              intro newTail
              have lastMem : lastVertex ∈ newEdge := by simp [newEdge, Sym2.mem_iff]
              have endpoint := mem_edgeChain_imp_endpoint_mem
                (by simpa [consecutiveEdges] using newTail) lastMem
              have lastNotTail : lastVertex ∉ stackNext :: stackRest :=
                (List.nodup_cons.mp stackNodup).1
              have lastInTail : lastVertex ∈ stackNext :: stackRest := by
                rcases endpoint with lastEq | lastRest
                · exact List.mem_cons.mpr (Or.inl lastEq)
                · exact List.mem_cons_of_mem stackNext lastRest
              exact lastNotTail lastInTail
            constructor
            · intro countOne
              simp [List.count_append, newEdgeOldCount] at countOne
            · intro newTail
              exact (newNotTail (by simpa [consecutiveEdges] using newTail)).elim
          · have countOld := oldInvariant.2.2.2 edge
            rw [List.count_append]
            have singletonCount : [newEdge].count edge = 0 := by
              simp [Ne.symm edgeNew]
            rw [singletonCount, Nat.add_zero, countOld]
            simp [stackEq, consecutiveEdges, edgeChain, newEdge, edgeNew]
      · have newEdgeFresh : newEdge ∉ oldEdges.toFinset := by
          exact fun edgeOld => finishOld (step.2.mpr edgeOld)
        have finishNotStack : finish ∉
            pathStack internalCount start lastVertex oldInternal := by
          intro finishStack
          exact finishOld (oldInvariant.2.2.1 finish finishStack)
        rw [if_neg finishOld]
        refine ⟨List.nodup_cons.mpr ⟨finishNotStack, oldInvariant.1⟩, rfl, ?_, ?_⟩
        · intro vertex vertexMem
          simp only [List.mem_cons] at vertexMem
          rcases vertexMem with rfl | vertexOld
          · simp
          · exact Finset.mem_insert_of_mem (oldInvariant.2.2.1 vertex vertexOld)
        · intro edge
          have newEdgeCountZero : oldEdges.count newEdge = 0 := by
            rw [List.count_eq_zero]
            simpa using newEdgeFresh
          by_cases edgeNew : edge = newEdge
          · subst edge
            obtain ⟨oldTail, oldStackEq⟩ :
                ∃ oldTail, pathStack internalCount start lastVertex oldInternal =
                  lastVertex :: oldTail := by
              cases stack : pathStack internalCount start lastVertex oldInternal with
              | nil => simp [stack] at oldInvariant
              | cons stackHead stackTail =>
                  have stackHeadEq : stackHead = lastVertex := by
                    simpa [stack] using oldInvariant.2.1
                  subst stackHead
                  exact ⟨stackTail, rfl⟩
            rw [List.count_append, newEdgeCountZero]
            simp [oldStackEq, consecutiveEdges, edgeChain, newEdge, Sym2.eq_swap]
          · have countOld := oldInvariant.2.2.2 edge
            obtain ⟨oldTail, oldStackEq⟩ :
                ∃ oldTail, pathStack internalCount start lastVertex oldInternal =
                  lastVertex :: oldTail := by
              cases stack : pathStack internalCount start lastVertex oldInternal with
              | nil => simp [stack] at oldInvariant
              | cons stackHead stackTail =>
                  have stackHeadEq : stackHead = lastVertex := by
                    simpa [stack] using oldInvariant.2.1
                  subst stackHead
                  exact ⟨stackTail, rfl⟩
            rw [List.count_append]
            have singletonCount : [newEdge].count edge = 0 := by
              simp [Ne.symm edgeNew]
            rw [singletonCount, Nat.add_zero, countOld]
            simp only [oldStackEq, consecutiveEdges, edgeChain, List.mem_cons]
            constructor
            · intro oldMem
              exact Or.inr oldMem
            · intro newOrOld
              rcases newOrOld with firstEdge | oldMem
              · exfalso
                apply edgeNew
                rw [firstEdge, Sym2.eq_swap]
              · exact oldMem

def pathSteps {n : ℕ} :
    (internalCount : ℕ) → Fin n → Fin n →
      (Fin internalCount → Fin n) → List DyckStep
  | 0, _, _, _ => [DyckStep.U]
  | internalCount + 1, start, finish, internalVertices =>
      let lastVertex := internalVertices (Fin.last internalCount)
      let oldVertices := Walks.pathVertices internalCount start lastVertex
        (Fin.init internalVertices)
      pathSteps internalCount start lastVertex (Fin.init internalVertices) ++
        [if finish ∈ oldVertices then DyckStep.D else DyckStep.U]

def pathDiscoveries {n : ℕ} :
    (internalCount : ℕ) → Fin n → Fin n →
      (Fin internalCount → Fin n) → List (Fin n)
  | 0, start, finish, _ => [start, finish]
  | internalCount + 1, start, finish, internalVertices =>
      let lastVertex := internalVertices (Fin.last internalCount)
      let oldVertices := Walks.pathVertices internalCount start lastVertex
        (Fin.init internalVertices)
      if finish ∈ oldVertices then
        pathDiscoveries internalCount start lastVertex (Fin.init internalVertices)
      else
        pathDiscoveries internalCount start lastVertex (Fin.init internalVertices) ++ [finish]

@[simp]
theorem length_pathSteps {n internalCount : ℕ}
    (start finish : Fin n) (internalVertices : Fin internalCount → Fin n) :
    (pathSteps internalCount start finish internalVertices).length = internalCount + 1 := by
  induction internalCount generalizing finish with
  | zero => simp [pathSteps]
  | succ internalCount inductionHypothesis =>
      simp [pathSteps, inductionHypothesis]

theorem length_pathFinEdges {n internalCount : ℕ}
    (start finish : Fin n) (internalVertices : Fin internalCount → Fin n) :
    (Walks.pathFinEdges internalCount start finish internalVertices).length =
      internalCount + 1 := by
  induction internalCount generalizing finish with
  | zero => simp [Walks.pathFinEdges]
  | succ internalCount inductionHypothesis =>
      simp [Walks.pathFinEdges, inductionHypothesis]

theorem pathDiscoveries_nodup_toFinset {n internalCount : ℕ}
    (start finish : Fin n) (internalVertices : Fin internalCount → Fin n)
    (cardEq :
      (Walks.pathVertices internalCount start finish internalVertices).card =
        (Walks.pathFinEdges internalCount start finish
          internalVertices).toFinset.card + 1) :
    (pathDiscoveries internalCount start finish internalVertices).Nodup ∧
      (pathDiscoveries internalCount start finish internalVertices).toFinset =
        Walks.pathVertices internalCount start finish internalVertices := by
  induction internalCount generalizing finish with
  | zero =>
      have startNeFinish : start ≠ finish := by
        intro startEq
        subst finish
        simp [Walks.pathVertices, Walks.pathFinEdges] at cardEq
      refine ⟨by simp [pathDiscoveries, startNeFinish], ?_⟩
      ext vertex
      simp [pathDiscoveries, Walks.pathVertices]
  | succ internalCount inductionHypothesis =>
      let lastVertex := internalVertices (Fin.last internalCount)
      let oldInternal := Fin.init internalVertices
      let oldVertices := Walks.pathVertices internalCount start lastVertex oldInternal
      have step := path_card_equality_step start finish internalVertices cardEq
      change oldVertices.card =
          (Walks.pathFinEdges internalCount start lastVertex oldInternal).toFinset.card + 1 ∧
        (finish ∈ oldVertices ↔
          s(lastVertex, finish) ∈
            (Walks.pathFinEdges internalCount start lastVertex oldInternal).toFinset) at step
      have oldDiscovery := inductionHypothesis lastVertex oldInternal step.1
      change
        (if finish ∈ oldVertices then
            pathDiscoveries internalCount start lastVertex oldInternal
          else pathDiscoveries internalCount start lastVertex oldInternal ++ [finish]).Nodup ∧
        (if finish ∈ oldVertices then
            pathDiscoveries internalCount start lastVertex oldInternal
          else pathDiscoveries internalCount start lastVertex oldInternal ++ [finish]).toFinset =
          insert finish oldVertices
      by_cases finishOld : finish ∈ oldVertices
      · rw [if_pos finishOld]
        refine ⟨oldDiscovery.1, ?_⟩
        rw [oldDiscovery.2]
        exact (Finset.insert_eq_self.mpr finishOld).symm
      · rw [if_neg finishOld]
        have finishFreshDiscovery : finish ∉
            pathDiscoveries internalCount start lastVertex oldInternal := by
          intro finishMem
          apply finishOld
          simpa [oldVertices, ← oldDiscovery.2] using finishMem
        refine ⟨List.Nodup.append oldDiscovery.1 (by simp) ?_, ?_⟩
        · simp [finishFreshDiscovery]
        · rw [List.toFinset_append, oldDiscovery.2]
          simp [oldVertices]

theorem length_pathDiscoveries_eq_vertices_card {n internalCount : ℕ}
    (start finish : Fin n) (internalVertices : Fin internalCount → Fin n)
    (cardEq :
      (Walks.pathVertices internalCount start finish internalVertices).card =
        (Walks.pathFinEdges internalCount start finish
          internalVertices).toFinset.card + 1) :
    (pathDiscoveries internalCount start finish internalVertices).length =
      (Walks.pathVertices internalCount start finish internalVertices).card := by
  have discovery := pathDiscoveries_nodup_toFinset start finish internalVertices cardEq
  rw [← discovery.2, List.toFinset_card_of_nodup discovery.1]

theorem count_pathSteps {n internalCount : ℕ}
    (start finish : Fin n) (internalVertices : Fin internalCount → Fin n)
    (cardEq :
      (Walks.pathVertices internalCount start finish internalVertices).card =
        (Walks.pathFinEdges internalCount start finish
          internalVertices).toFinset.card + 1) :
    (pathSteps internalCount start finish internalVertices).count DyckStep.U =
        (Walks.pathFinEdges internalCount start finish
          internalVertices).toFinset.card ∧
      (pathSteps internalCount start finish internalVertices).count DyckStep.D =
        internalCount + 1 -
          (Walks.pathFinEdges internalCount start finish
            internalVertices).toFinset.card := by
  induction internalCount generalizing finish with
  | zero =>
      have startNeFinish : start ≠ finish := by
        intro startEq
        subst finish
        simp [Walks.pathVertices, Walks.pathFinEdges] at cardEq
      simp [pathSteps, Walks.pathFinEdges]
  | succ internalCount inductionHypothesis =>
      let lastVertex := internalVertices (Fin.last internalCount)
      let oldInternal := Fin.init internalVertices
      let oldVertices := Walks.pathVertices internalCount start lastVertex oldInternal
      let oldEdges := (Walks.pathFinEdges internalCount start lastVertex oldInternal).toFinset
      let newEdge : Sym2 (Fin n) := s(lastVertex, finish)
      have step := path_card_equality_step start finish internalVertices cardEq
      change oldVertices.card = oldEdges.card + 1 ∧
        (finish ∈ oldVertices ↔ newEdge ∈ oldEdges) at step
      have oldCounts := inductionHypothesis lastVertex oldInternal step.1
      change
        (pathSteps internalCount start lastVertex oldInternal).count DyckStep.U =
            oldEdges.card ∧
          (pathSteps internalCount start lastVertex oldInternal).count DyckStep.D =
            internalCount + 1 - oldEdges.card at oldCounts
      have finalEdges :
          (Walks.pathFinEdges (internalCount + 1) start finish
            internalVertices).toFinset = insert newEdge oldEdges := by
        simp [Walks.pathFinEdges, newEdge, oldEdges, lastVertex, oldInternal]
      rw [finalEdges]
      have oldEdgesLe : oldEdges.card ≤ internalCount + 1 := by
        exact (List.toFinset_card_le _).trans_eq
          (length_pathFinEdges start lastVertex oldInternal)
      by_cases finishOld : finish ∈ oldVertices
      · have edgeOld := step.2.mp finishOld
        rw [Finset.insert_eq_self.mpr edgeOld]
        have finishOldRaw : finish ∈ Walks.pathVertices internalCount start
            (internalVertices (Fin.last internalCount)) (Fin.init internalVertices) := by
          simpa [oldVertices, lastVertex, oldInternal] using finishOld
        simp only [pathSteps, if_pos finishOldRaw, List.count_append]
        rw [show [DyckStep.D].count DyckStep.U = 0 by decide,
          show [DyckStep.D].count DyckStep.D = 1 by decide,
          oldCounts.1, oldCounts.2]
        constructor <;> omega
      · have edgeFresh : newEdge ∉ oldEdges := fun edgeOld =>
          finishOld (step.2.mpr edgeOld)
        rw [Finset.card_insert_of_notMem edgeFresh]
        have finishFreshRaw : finish ∉ Walks.pathVertices internalCount start
            (internalVertices (Fin.last internalCount)) (Fin.init internalVertices) := by
          simpa [oldVertices, lastVertex, oldInternal] using finishOld
        simp only [pathSteps, if_neg finishFreshRaw, List.count_append]
        rw [show [DyckStep.U].count DyckStep.U = 1 by decide,
          show [DyckStep.U].count DyckStep.D = 0 by decide,
          oldCounts.1, oldCounts.2]
        constructor <;> omega

theorem list_length_le_two_mul_toFinset_card {α : Type*}
    [DecidableEq α] (values : List α)
    (countLeTwo : ∀ value, values.count value ≤ 2) :
    values.length ≤ 2 * values.toFinset.card := by
  rw [← List.sum_toFinset_count_eq_length values]
  calc
    (∑ value ∈ values.toFinset, values.count value) ≤
        ∑ _value ∈ values.toFinset, 2 := by
      exact Finset.sum_le_sum fun value _ => countLeTwo value
    _ = 2 * values.toFinset.card := by simp [Nat.mul_comm]

theorem pathSteps_count_D_le_count_U {n internalCount : ℕ}
    (start finish : Fin n) (internalVertices : Fin internalCount → Fin n)
    (cardEq :
      (Walks.pathVertices internalCount start finish internalVertices).card =
        (Walks.pathFinEdges internalCount start finish
          internalVertices).toFinset.card + 1)
    (countLeTwo : ∀ edge,
      (Walks.pathFinEdges internalCount start finish internalVertices).count edge ≤ 2) :
    (pathSteps internalCount start finish internalVertices).count DyckStep.D ≤
      (pathSteps internalCount start finish internalVertices).count DyckStep.U := by
  have counts := count_pathSteps start finish internalVertices cardEq
  have edgeLength := list_length_le_two_mul_toFinset_card
    (Walks.pathFinEdges internalCount start finish internalVertices) countLeTwo
  rw [length_pathFinEdges] at edgeLength
  omega

theorem pathSteps_prefix {n internalCount : ℕ}
    (start finish : Fin n) (internalVertices : Fin internalCount → Fin n)
    (cardEq :
      (Walks.pathVertices internalCount start finish internalVertices).card =
        (Walks.pathFinEdges internalCount start finish
          internalVertices).toFinset.card + 1)
    (countLeTwo : ∀ edge,
      (Walks.pathFinEdges internalCount start finish internalVertices).count edge ≤ 2) :
    ∀ amount,
      ((pathSteps internalCount start finish internalVertices).take amount).count
          DyckStep.D ≤
        ((pathSteps internalCount start finish internalVertices).take amount).count
          DyckStep.U := by
  induction internalCount generalizing finish with
  | zero =>
      intro amount
      cases amount <;> simp [pathSteps]
  | succ internalCount inductionHypothesis =>
      let lastVertex := internalVertices (Fin.last internalCount)
      let oldInternal := Fin.init internalVertices
      let oldVertices := Walks.pathVertices internalCount start lastVertex oldInternal
      let oldEdges := Walks.pathFinEdges internalCount start lastVertex oldInternal
      have step := path_card_equality_step start finish internalVertices cardEq
      change oldVertices.card = oldEdges.toFinset.card + 1 ∧
        (finish ∈ oldVertices ↔ s(lastVertex, finish) ∈ oldEdges.toFinset) at step
      have oldCountLeTwo : ∀ edge, oldEdges.count edge ≤ 2 := by
        intro edge
        have totalBound := countLeTwo edge
        simp only [Walks.pathFinEdges, List.count_append] at totalBound
        exact (Nat.le_add_right (oldEdges.count edge) _).trans totalBound
      have oldPrefix := inductionHypothesis lastVertex oldInternal step.1 oldCountLeTwo
      intro amount
      by_cases prefixOld : amount ≤
          (pathSteps internalCount start lastVertex oldInternal).length
      · rw [pathSteps, List.take_append_of_le_length prefixOld]
        exact oldPrefix amount
      · have takeAll : (pathSteps (internalCount + 1) start finish internalVertices).take
            amount = pathSteps (internalCount + 1) start finish internalVertices := by
          apply List.take_of_length_le
          have oldLength := length_pathSteps start lastVertex oldInternal
          have newLength := length_pathSteps start finish internalVertices
          omega
        rw [takeAll]
        exact pathSteps_count_D_le_count_U start finish internalVertices cardEq countLeTwo

theorem path_eq_of_steps_discoveries_eq {n internalCount : ℕ}
    {leftStart leftFinish rightStart rightFinish : Fin n}
    {leftInternal rightInternal : Fin internalCount → Fin n}
    (leftCardEq :
      (Walks.pathVertices internalCount leftStart leftFinish leftInternal).card =
        (Walks.pathFinEdges internalCount leftStart leftFinish
          leftInternal).toFinset.card + 1)
    (rightCardEq :
      (Walks.pathVertices internalCount rightStart rightFinish rightInternal).card =
        (Walks.pathFinEdges internalCount rightStart rightFinish
          rightInternal).toFinset.card + 1)
    (leftCountLeTwo : ∀ edge,
      (Walks.pathFinEdges internalCount leftStart leftFinish leftInternal).count edge ≤ 2)
    (rightCountLeTwo : ∀ edge,
      (Walks.pathFinEdges internalCount rightStart rightFinish rightInternal).count edge ≤ 2)
    (stepsEq : pathSteps internalCount leftStart leftFinish leftInternal =
      pathSteps internalCount rightStart rightFinish rightInternal)
    (discoveriesEq : pathDiscoveries internalCount leftStart leftFinish leftInternal =
      pathDiscoveries internalCount rightStart rightFinish rightInternal) :
    leftStart = rightStart ∧ leftFinish = rightFinish ∧ leftInternal = rightInternal := by
  induction internalCount generalizing leftFinish rightFinish with
  | zero =>
      simp only [pathDiscoveries] at discoveriesEq
      have startsEq : leftStart = rightStart := by
        exact congrArg List.head? discoveriesEq |> Option.some.inj
      have finishesEq : leftFinish = rightFinish := by
        have tailsEq := congrArg List.tail discoveriesEq
        exact congrArg List.head? tailsEq |> Option.some.inj
      exact ⟨startsEq, finishesEq, Subsingleton.elim _ _⟩
  | succ internalCount inductionHypothesis =>
      let leftLast := leftInternal (Fin.last internalCount)
      let rightLast := rightInternal (Fin.last internalCount)
      let leftInit := Fin.init leftInternal
      let rightInit := Fin.init rightInternal
      let leftOldVertices :=
        Walks.pathVertices internalCount leftStart leftLast leftInit
      let rightOldVertices :=
        Walks.pathVertices internalCount rightStart rightLast rightInit
      have leftStep := path_card_equality_step leftStart leftFinish leftInternal leftCardEq
      have rightStep := path_card_equality_step rightStart rightFinish rightInternal rightCardEq
      change leftOldVertices.card =
          (Walks.pathFinEdges internalCount leftStart leftLast leftInit).toFinset.card + 1 ∧
        (leftFinish ∈ leftOldVertices ↔ s(leftLast, leftFinish) ∈
          (Walks.pathFinEdges internalCount leftStart leftLast leftInit).toFinset) at leftStep
      change rightOldVertices.card =
          (Walks.pathFinEdges internalCount rightStart rightLast rightInit).toFinset.card + 1 ∧
        (rightFinish ∈ rightOldVertices ↔ s(rightLast, rightFinish) ∈
          (Walks.pathFinEdges internalCount rightStart rightLast rightInit).toFinset) at rightStep
      have leftOldCount : ∀ edge,
          (Walks.pathFinEdges internalCount leftStart leftLast leftInit).count edge ≤ 2 := by
        intro edge
        have total := leftCountLeTwo edge
        simp only [Walks.pathFinEdges, List.count_append] at total
        exact (Nat.le_add_right _ _).trans total
      have rightOldCount : ∀ edge,
          (Walks.pathFinEdges internalCount rightStart rightLast rightInit).count edge ≤ 2 := by
        intro edge
        have total := rightCountLeTwo edge
        simp only [Walks.pathFinEdges, List.count_append] at total
        exact (Nat.le_add_right _ _).trans total
      have oldStepsEq := congrArg List.dropLast stepsEq
      have lastStepEq := congrArg List.getLast? stepsEq
      have oldStepsEq' :
          pathSteps internalCount leftStart leftLast leftInit =
            pathSteps internalCount rightStart rightLast rightInit := by
        simpa [pathSteps] using oldStepsEq
      have lastStepEq' :
          (if leftFinish ∈ leftOldVertices then DyckStep.D else DyckStep.U) =
            if rightFinish ∈ rightOldVertices then DyckStep.D else DyckStep.U := by
        simpa [pathSteps, leftOldVertices, rightOldVertices, leftLast, rightLast,
          leftInit, rightInit] using lastStepEq
      by_cases leftOld : leftFinish ∈ leftOldVertices
      · have rightOld : rightFinish ∈ rightOldVertices := by
          by_contra rightFresh
          simp [leftOld, rightFresh] at lastStepEq'
        have oldDiscoveriesEq :
            pathDiscoveries internalCount leftStart leftLast leftInit =
              pathDiscoveries internalCount rightStart rightLast rightInit := by
          simpa [pathDiscoveries, leftOld, rightOld, leftOldVertices,
            rightOldVertices, leftLast, rightLast, leftInit, rightInit] using discoveriesEq
        obtain ⟨startsEq, lastsEq, initsEq⟩ := inductionHypothesis
          leftStep.1 rightStep.1 leftOldCount rightOldCount oldStepsEq' oldDiscoveriesEq
        have leftStackHead :=
          (pathStack_invariant leftStart leftFinish leftInternal
            leftCardEq leftCountLeTwo).2.1
        have rightStackHead :=
          (pathStack_invariant rightStart rightFinish rightInternal
            rightCardEq rightCountLeTwo).2.1
        have finishesEq : leftFinish = rightFinish := by
          have leftHead :
              (pathStack internalCount leftStart leftLast leftInit).tail.head? =
                some leftFinish := by
            simpa [pathStack, leftOld, leftOldVertices, leftLast, leftInit] using leftStackHead
          have rightHead :
              (pathStack internalCount rightStart rightLast rightInit).tail.head? =
                some rightFinish := by
            simpa [pathStack, rightOld, rightOldVertices, rightLast, rightInit] using rightStackHead
          rw [startsEq, lastsEq, initsEq, rightHead] at leftHead
          exact (Option.some.inj leftHead).symm
        have internalsEq : leftInternal = rightInternal := by
          funext position
          refine Fin.lastCases lastsEq (fun oldPosition => ?_) position
          exact congrFun initsEq oldPosition
        exact ⟨startsEq, finishesEq, internalsEq⟩
      · have rightFresh : rightFinish ∉ rightOldVertices := by
          intro rightOld
          simp [leftOld, rightOld] at lastStepEq'
        have oldDiscoveriesEq :
            pathDiscoveries internalCount leftStart leftLast leftInit =
              pathDiscoveries internalCount rightStart rightLast rightInit := by
          have dropped := congrArg List.dropLast discoveriesEq
          simpa [pathDiscoveries, leftOld, rightFresh, leftOldVertices,
            rightOldVertices, leftLast, rightLast, leftInit, rightInit] using dropped
        have finishesEq : leftFinish = rightFinish := by
          have lasts := congrArg List.getLast? discoveriesEq
          simpa [pathDiscoveries, leftOld, rightFresh, leftOldVertices,
            rightOldVertices, leftLast, rightLast, leftInit, rightInit] using lasts
        obtain ⟨startsEq, lastsEq, initsEq⟩ := inductionHypothesis
          leftStep.1 rightStep.1 leftOldCount rightOldCount oldStepsEq' oldDiscoveriesEq
        have internalsEq : leftInternal = rightInternal := by
          funext position
          refine Fin.lastCases lastsEq (fun oldPosition => ?_) position
          exact congrFun initsEq oldPosition
        exact ⟨startsEq, finishesEq, internalsEq⟩

theorem leadingProfile_cardEq {n nodeCount : ℕ}
    {walk : Walks.PositiveClosedWalk n (2 * nodeCount - 1)}
    (walkMem : walk ∈ Walks.walksWithProfile n (2 * nodeCount - 1)
      (nodeCount + 1) nodeCount) :
    (Walks.closedWalkVertices walk).card =
      (Walks.closedWalkFinEdgeSupport walk).card + 1 := by
  have profile := Walks.mem_walksWithProfile_iff.mp walkMem
  rw [profile.2.1, ← Walks.card_edgeSupport_eq_card_closedWalkFinEdgeSupport,
    profile.2.2]

theorem count_eq_count_decidableEq {α : Type*} [decEq : DecidableEq α]
    [beq : BEq α] [lawful : LawfulBEq α]
    (value : α) (values : List α) :
    List.count value values =
      @List.count α instBEqOfDecidableEq value values := by
  unfold List.count
  congr 1
  funext item
  exact (@beq_eq_decide α beq lawful decEq item value).trans
    (@beq_eq_decide α instBEqOfDecidableEq (by infer_instance) decEq item value).symm

theorem leadingProfile_pathFinEdges_count_le_two {n nodeCount : ℕ}
    {walk : Walks.PositiveClosedWalk n (2 * nodeCount - 1)}
    (nodesPos : 0 < nodeCount)
    (walkMem : walk ∈ Walks.walksWithProfile n (2 * nodeCount - 1)
      (nodeCount + 1) nodeCount) :
    ∀ edge, (Walks.pathFinEdges (2 * nodeCount - 1) walk.1 walk.1 walk.2).count edge ≤ 2 := by
  intro edge
  have profile := Walks.mem_walksWithProfile_iff.mp walkMem
  by_cases edgeMem : edge ∈ Walks.closedWalkFinEdgeSupport walk
  · have mappedMem : Walks.finEdgeToUpperIndex edge ∈ Walks.edgeSupport walk := by
      rw [Walks.edgeSupport_eq_map_closedWalkFinEdgeSupport]
      exact Finset.mem_map.mpr ⟨edge, edgeMem, rfl⟩
    have twiceCard : 2 * (Walks.edgeSupport walk).card = 2 * nodeCount - 1 + 1 := by
      rw [profile.2.2]
      omega
    have multiplicityTwo :=
      Walks.edgeMultiplicity_eq_two_of_singletonFree_of_twice_card_eq_length
        profile.1 twiceCard mappedMem
    rw [Walks.edgeMultiplicity, Walks.closedWalkEdges] at multiplicityTwo
    rw [← Walks.map_pathFinEdges_finEdgeToUpperIndex] at multiplicityTwo
    have countEq :
        (Walks.pathFinEdges (2 * nodeCount - 1) walk.1 walk.1 walk.2).count edge =
          ((Walks.pathFinEdges (2 * nodeCount - 1) walk.1 walk.1 walk.2).map
            (fun item => Walks.finEdgeToUpperIndex item)).count
              (Walks.finEdgeToUpperIndex edge) := by
      exact (List.count_map_of_injective _ _
        Walks.finEdgeToUpperIndex.injective edge).symm
    rw [countEq]
    rw [count_eq_count_decidableEq]
    exact multiplicityTwo.le
  · have edgeNotMem : edge ∉
        (Walks.pathFinEdges (2 * nodeCount - 1) walk.1 walk.1 walk.2).toFinset := by
      simpa [Walks.closedWalkFinEdgeSupport] using edgeMem
    rw [List.count_eq_zero.mpr (by simpa using edgeNotMem)]
    omega

abbrev AbstractLeadingCode (target nodeCount : ℕ) :=
  {word : DyckWord // word.semilength = nodeCount} ×
    (Fin (nodeCount + 1) ↪ Fin target)

theorem card_abstractLeadingCode (target nodeCount : ℕ) :
    Fintype.card (AbstractLeadingCode target nodeCount) =
      catalan nodeCount * target.descFactorial (nodeCount + 1) := by
  rw [Fintype.card_prod, DyckWord.card_dyckWord_semilength_eq_catalan,
    Fintype.card_embedding_eq]
  simp

noncomputable def leadingProfileDyckWord {n nodeCount : ℕ}
    (nodesPos : 0 < nodeCount)
    (walk : ↥(Walks.walksWithProfile n (2 * nodeCount - 1)
      (nodeCount + 1) nodeCount)) :
    {word : DyckWord // word.semilength = nodeCount} := by
  let steps := pathSteps (2 * nodeCount - 1) walk.val.1 walk.val.1 walk.val.2
  have cardEq := leadingProfile_cardEq walk.property
  have countLeTwo := leadingProfile_pathFinEdges_count_le_two nodesPos walk.property
  have counts := count_pathSteps walk.val.1 walk.val.1 walk.val.2 cardEq
  have profile := Walks.mem_walksWithProfile_iff.mp walk.property
  have edgeCard :
      (Walks.closedWalkFinEdgeSupport walk.val).card = nodeCount := by
    rw [← Walks.card_edgeSupport_eq_card_closedWalkFinEdgeSupport, profile.2.2]
  have upCount : steps.count DyckStep.U = nodeCount := by
    simpa [steps, Walks.closedWalkFinEdgeSupport] using counts.1.trans edgeCard
  have downCount : steps.count DyckStep.D = nodeCount := by
    rw [counts.2]
    rw [show
      (Walks.pathFinEdges (2 * nodeCount - 1) walk.val.1 walk.val.1 walk.val.2).toFinset.card =
        nodeCount by simpa [Walks.closedWalkFinEdgeSupport] using edgeCard]
    omega
  let word : DyckWord :=
    ⟨steps, upCount.trans downCount.symm,
      pathSteps_prefix walk.val.1 walk.val.1 walk.val.2 cardEq countLeTwo⟩
  exact ⟨word, upCount⟩

noncomputable def leadingProfileEmbedding {n nodeCount : ℕ}
    (walk : ↥(Walks.walksWithProfile n (2 * nodeCount - 1)
      (nodeCount + 1) nodeCount)) :
    Fin (nodeCount + 1) ↪ Fin n := by
  let discoveries :=
    pathDiscoveries (2 * nodeCount - 1) walk.val.1 walk.val.1 walk.val.2
  have cardEq := leadingProfile_cardEq walk.property
  have discovery := pathDiscoveries_nodup_toFinset
    walk.val.1 walk.val.1 walk.val.2 cardEq
  have profile := Walks.mem_walksWithProfile_iff.mp walk.property
  have lengthEq : discoveries.length = nodeCount + 1 := by
    rw [length_pathDiscoveries_eq_vertices_card walk.val.1 walk.val.1 walk.val.2 cardEq]
    simpa [Walks.closedWalkVertices] using profile.2.1
  exact
    ⟨fun index => discoveries.get (Fin.cast lengthEq.symm index), by
      intro left right valuesEq
      have indicesEq := discovery.1.get_inj_iff.mp valuesEq
      exact Fin.cast_injective lengthEq.symm indicesEq⟩

noncomputable def leadingProfileCode {n nodeCount : ℕ}
    (nodesPos : 0 < nodeCount)
    (walk : ↥(Walks.walksWithProfile n (2 * nodeCount - 1)
      (nodeCount + 1) nodeCount)) :
    AbstractLeadingCode n nodeCount :=
  ⟨leadingProfileDyckWord nodesPos walk, leadingProfileEmbedding walk⟩

theorem leadingProfileCode_injective {n nodeCount : ℕ}
    (nodesPos : 0 < nodeCount) :
    Function.Injective (leadingProfileCode (n := n) nodesPos) := by
  intro left right codeEq
  have stepsEq :
      pathSteps (2 * nodeCount - 1) left.val.1 left.val.1 left.val.2 =
        pathSteps (2 * nodeCount - 1) right.val.1 right.val.1 right.val.2 := by
    exact congrArg (fun code => code.1.val.toList) codeEq
  have embeddingEq : leadingProfileEmbedding left = leadingProfileEmbedding right :=
    congrArg Prod.snd codeEq
  let leftDiscoveries :=
    pathDiscoveries (2 * nodeCount - 1) left.val.1 left.val.1 left.val.2
  let rightDiscoveries :=
    pathDiscoveries (2 * nodeCount - 1) right.val.1 right.val.1 right.val.2
  have leftCardEq := leadingProfile_cardEq left.property
  have rightCardEq := leadingProfile_cardEq right.property
  have leftProfile := Walks.mem_walksWithProfile_iff.mp left.property
  have rightProfile := Walks.mem_walksWithProfile_iff.mp right.property
  have leftLength : leftDiscoveries.length = nodeCount + 1 := by
    rw [length_pathDiscoveries_eq_vertices_card left.val.1 left.val.1 left.val.2 leftCardEq]
    simpa [Walks.closedWalkVertices] using leftProfile.2.1
  have rightLength : rightDiscoveries.length = nodeCount + 1 := by
    rw [length_pathDiscoveries_eq_vertices_card right.val.1 right.val.1 right.val.2 rightCardEq]
    simpa [Walks.closedWalkVertices] using rightProfile.2.1
  have discoveriesEq : leftDiscoveries = rightDiscoveries := by
    apply List.ext_get (leftLength.trans rightLength.symm)
    intro position leftBound rightBound
    let index : Fin (nodeCount + 1) := ⟨position, by omega⟩
    have valueEq := DFunLike.congr_fun embeddingEq index
    change
      (pathDiscoveries (2 * nodeCount - 1) left.val.1 left.val.1 left.val.2).get _ =
        (pathDiscoveries (2 * nodeCount - 1) right.val.1 right.val.1 right.val.2).get _
      at valueEq
    change leftDiscoveries.get ⟨position, leftBound⟩ =
      rightDiscoveries.get ⟨position, rightBound⟩
    convert valueEq using 1 <;> apply Fin.ext <;> rfl
  have leftCountLeTwo :=
    leadingProfile_pathFinEdges_count_le_two nodesPos left.property
  have rightCountLeTwo :=
    leadingProfile_pathFinEdges_count_le_two nodesPos right.property
  obtain ⟨startEq, _finishEq, internalEq⟩ := path_eq_of_steps_discoveries_eq
    leftCardEq rightCardEq leftCountLeTwo rightCountLeTwo stepsEq discoveriesEq
  apply Subtype.ext
  exact Prod.ext startEq internalEq

def leadingCodeProfile {n nodeCount : ℕ} (nodesPos : 0 < nodeCount)
    (code : LeadingCode n nodeCount) :
    ↥(Walks.walksWithProfile n (2 * nodeCount - 1)
      (nodeCount + 1) nodeCount) :=
  ⟨leadingCodeWalk code, leadingCodeWalk_mem_profile nodesPos code⟩

theorem leadingCodeProfile_injective {n nodeCount : ℕ}
    (nodesPos : 0 < nodeCount) :
    Function.Injective (leadingCodeProfile (n := n) nodesPos) := by
  intro left right codesEq
  apply leadingCodeWalk_injective nodesPos
  exact congrArg Subtype.val codesEq

theorem card_walksWithProfile_leading {n nodeCount : ℕ}
    (nodesPos : 0 < nodeCount) :
    (Walks.walksWithProfile n (2 * nodeCount - 1)
      (nodeCount + 1) nodeCount).card =
      catalan nodeCount * n.descFactorial (nodeCount + 1) := by
  have upper := Fintype.card_le_of_injective
    (leadingProfileCode (n := n) nodesPos)
    (leadingProfileCode_injective (n := n) nodesPos)
  have lower := Fintype.card_le_of_injective
    (leadingCodeProfile (n := n) nodesPos)
    (leadingCodeProfile_injective (n := n) nodesPos)
  rw [Fintype.card_coe, card_abstractLeadingCode] at upper
  rw [card_leadingCode, Fintype.card_coe] at lower
  omega

end Submission.Leading
