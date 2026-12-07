import Submission.EmbeddedArc

open LeanEval.Combinatorics.HoneycombConnectiveConstant

namespace Submission.MixedContour

open Submission.MidEdge Submission.WalkOperations Submission.Observable Submission.Geometry
  Submission.LocalPartition Submission.Strip Submission.StripTopology Submission.BoundaryWinding
  Submission.EmbeddedArc


theorem scaledEdgeMidpoint_ne_intPoint (edge : HoneycombEdge) (x y : ℤ) :
    scaledEdgeMidpoint edge ≠ ((x : ℝ), (y : ℝ)) := by
  intro pointsEqual
  rcases edge with ⟨edgeX, edgeY, direction⟩
  fin_cases direction
  · have xEqual := congrArg Prod.fst pointsEqual
    norm_num [scaledEdgeMidpoint, scaledVertexEmbedding, HoneycombEdge.falseEndpoint,
      HoneycombEdge.trueEndpoint, boolInt, step] at xEqual
    have castEqualReal : ((6 * edgeX + 1 : ℤ) : ℝ) = (2 * x : ℤ) := by
      push_cast
      linarith [xEqual]
    have castEqual : (6 * edgeX + 1 : ℤ) = 2 * x := by exact_mod_cast castEqualReal
    omega
  · have yEqual := congrArg Prod.snd pointsEqual
    norm_num [scaledEdgeMidpoint, scaledVertexEmbedding, HoneycombEdge.falseEndpoint,
      HoneycombEdge.trueEndpoint, boolInt, step] at yEqual
    have castEqualReal : ((6 * edgeY + 1 : ℤ) : ℝ) = (2 * y : ℤ) := by
      push_cast
      linarith [yEqual]
    have castEqual : (6 * edgeY + 1 : ℤ) = 2 * y := by exact_mod_cast castEqualReal
    omega
  · have xEqual := congrArg Prod.fst pointsEqual
    norm_num [scaledEdgeMidpoint, scaledVertexEmbedding, HoneycombEdge.falseEndpoint,
      HoneycombEdge.trueEndpoint, boolInt, step] at xEqual
    have castEqualReal : ((6 * edgeX + 1 : ℤ) : ℝ) = (2 * x : ℤ) := by
      push_cast
      linarith [xEqual]
    have castEqual : (6 * edgeX + 1 : ℤ) = 2 * x := by exact_mod_cast castEqualReal
    omega


noncomputable def leftCapPoint (endEdge : HoneycombEdge) : Fin 2 → ℝ × ℝ :=
  ![scaledEdgeMidpoint endEdge, scaledEdgeMidpoint distinguishedStartEdge]


noncomputable def rightCapPoint (width height : ℕ) (endEdge : HoneycombEdge) :
    Fin 4 → ℝ × ℝ :=
  ![scaledEdgeMidpoint endEdge, upperLeftCarrierCorner width height,
    lowerLeftCarrierCorner height, scaledEdgeMidpoint distinguishedStartEdge]


noncomputable def topCapPoint (height : ℕ) (endEdge : HoneycombEdge) : Fin 3 → ℝ × ℝ :=
  ![scaledEdgeMidpoint endEdge, lowerLeftCarrierCorner height,
    scaledEdgeMidpoint distinguishedStartEdge]


noncomputable def bottomCapPoint (height : ℕ) (endEdge : HoneycombEdge) : Fin 3 → ℝ × ℝ :=
  ![scaledEdgeMidpoint endEdge, lowerRightCarrierCorner height,
    scaledEdgeMidpoint distinguishedStartEdge]


theorem leftCapPoint_injective {endEdge : HoneycombEdge}
    (endEdge_ne : endEdge ≠ distinguishedStartEdge) :
    Function.Injective (leftCapPoint endEdge) := by
  intro left right pointsEqual
  fin_cases left <;> fin_cases right <;> simp_all [leftCapPoint]
  · exact endEdge_ne (scaledEdgeMidpoint_injective pointsEqual)
  · exact endEdge_ne (scaledEdgeMidpoint_injective pointsEqual.symm)


theorem rightCapPoint_injective (width height : ℕ) {endEdge : HoneycombEdge}
    (endEdge_ne : endEdge ≠ distinguishedStartEdge) :
    Function.Injective (rightCapPoint width height endEdge) := by
  have end_ne_upper : scaledEdgeMidpoint endEdge ≠ upperLeftCarrierCorner width height := by
    convert scaledEdgeMidpoint_ne_intPoint endEdge
      (-(3 * (height : ℤ)) - 1) (3 * (width : ℤ) + 3 * (height : ℤ) + 5) using 1;
      simp [upperLeftCarrierCorner]
  have end_ne_lower : scaledEdgeMidpoint endEdge ≠ lowerLeftCarrierCorner height := by
    convert scaledEdgeMidpoint_ne_intPoint endEdge
      (-(3 * (height : ℤ)) - 1) (3 * (height : ℤ) + 2) using 1;
      simp [lowerLeftCarrierCorner]
  have upper_ne_lower : upperLeftCarrierCorner width height ≠ lowerLeftCarrierCorner height := by
    intro pointsEqual
    have yEqual := congrArg Prod.snd pointsEqual
    simp only [upperLeftCarrierCorner, lowerLeftCarrierCorner] at yEqual
    have width_nonneg : (0 : ℝ) ≤ width := by positivity
    linarith
  have upper_ne_start : upperLeftCarrierCorner width height ≠
      scaledEdgeMidpoint distinguishedStartEdge := by
    symm
    convert scaledEdgeMidpoint_ne_intPoint distinguishedStartEdge
      (-(3 * (height : ℤ)) - 1) (3 * (width : ℤ) + 3 * (height : ℤ) + 5) using 1;
      simp [upperLeftCarrierCorner]
  have lower_ne_start : lowerLeftCarrierCorner height ≠
      scaledEdgeMidpoint distinguishedStartEdge := by
    symm
    convert scaledEdgeMidpoint_ne_intPoint distinguishedStartEdge
      (-(3 * (height : ℤ)) - 1) (3 * (height : ℤ) + 2) using 1;
      simp [lowerLeftCarrierCorner]
  have end_ne_start : scaledEdgeMidpoint endEdge ≠
      scaledEdgeMidpoint distinguishedStartEdge := fun pointsEqual ↦
    endEdge_ne (scaledEdgeMidpoint_injective pointsEqual)
  intro left right pointsEqual
  fin_cases left <;> fin_cases right <;>
    simp_all [rightCapPoint]


theorem topCapPoint_injective (height : ℕ) {endEdge : HoneycombEdge}
    (endEdge_ne : endEdge ≠ distinguishedStartEdge) :
    Function.Injective (topCapPoint height endEdge) := by
  have end_ne_corner : scaledEdgeMidpoint endEdge ≠ lowerLeftCarrierCorner height := by
    convert scaledEdgeMidpoint_ne_intPoint endEdge
      (-(3 * (height : ℤ)) - 1) (3 * (height : ℤ) + 2) using 1;
      simp [lowerLeftCarrierCorner]
  have corner_ne_start : lowerLeftCarrierCorner height ≠
      scaledEdgeMidpoint distinguishedStartEdge := by
    symm
    convert scaledEdgeMidpoint_ne_intPoint distinguishedStartEdge
      (-(3 * (height : ℤ)) - 1) (3 * (height : ℤ) + 2) using 1;
      simp [lowerLeftCarrierCorner]
  have end_ne_start : scaledEdgeMidpoint endEdge ≠
      scaledEdgeMidpoint distinguishedStartEdge := fun pointsEqual ↦
    endEdge_ne (scaledEdgeMidpoint_injective pointsEqual)
  intro left right pointsEqual
  fin_cases left <;> fin_cases right <;>
    simp_all [topCapPoint]


theorem bottomCapPoint_injective (height : ℕ) {endEdge : HoneycombEdge}
    (endEdge_ne : endEdge ≠ distinguishedStartEdge) :
    Function.Injective (bottomCapPoint height endEdge) := by
  have end_ne_corner : scaledEdgeMidpoint endEdge ≠ lowerRightCarrierCorner height := by
    convert scaledEdgeMidpoint_ne_intPoint endEdge
      (3 * (height : ℤ) + 2) (-(3 * (height : ℤ)) - 1) using 1;
      simp [lowerRightCarrierCorner]
  have corner_ne_start : lowerRightCarrierCorner height ≠
      scaledEdgeMidpoint distinguishedStartEdge := by
    symm
    convert scaledEdgeMidpoint_ne_intPoint distinguishedStartEdge
      (3 * (height : ℤ) + 2) (-(3 * (height : ℤ)) - 1) using 1;
      simp [lowerRightCarrierCorner]
  have end_ne_start : scaledEdgeMidpoint endEdge ≠
      scaledEdgeMidpoint distinguishedStartEdge := fun pointsEqual ↦
    endEdge_ne (scaledEdgeMidpoint_injective pointsEqual)
  intro left right pointsEqual
  fin_cases left <;> fin_cases right <;>
    simp_all [bottomCapPoint]


noncomputable def orderedSegment {count : ℕ} (points : Fin (count + 1) → ℝ × ℝ)
    (index : Fin count) : Set (ℝ × ℝ) :=
  segment ℝ (points index.castSucc) (points index.succ)


noncomputable def orderedSegmentSet {count : ℕ} (points : Fin (count + 1) → ℝ × ℝ) :
    Set (ℝ × ℝ) :=
  ⋃ index, orderedSegment points index


theorem orderedSegment_endpoints_ne {count : ℕ} {points : Fin (count + 1) → ℝ × ℝ}
    (pointsInjective : Function.Injective points) (index : Fin count) :
    points index.castSucc ≠ points index.succ := by
  exact pointsInjective.ne (ne_of_lt Fin.castSucc_lt_succ)


theorem left_orderedSegmentSet_eq (endEdge : HoneycombEdge) :
    orderedSegmentSet (leftCapPoint endEdge) = leftExteriorCap endEdge := by
  ext point
  simp [orderedSegmentSet, orderedSegment, leftCapPoint, leftExteriorCap]


theorem right_orderedSegmentSet_eq (width height : ℕ) (endEdge : HoneycombEdge) :
    orderedSegmentSet (rightCapPoint width height endEdge) =
      rightExteriorCap width height endEdge := by
  ext point
  simp only [orderedSegmentSet, Set.mem_iUnion, rightExteriorCap, Set.mem_union]
  constructor
  · rintro ⟨index, pointMem⟩
    fin_cases index
    · exact Or.inl (by simpa [orderedSegment, rightCapPoint] using pointMem)
    · exact Or.inr (Or.inl (by simpa [orderedSegment, rightCapPoint] using pointMem))
    · exact Or.inr (Or.inr (by simpa [orderedSegment, rightCapPoint] using pointMem))
  · intro pointMem
    rcases pointMem with pointFirst | pointSecond | pointThird
    · exact ⟨0, by simpa [orderedSegment, rightCapPoint] using pointFirst⟩
    · exact ⟨1, by simpa [orderedSegment, rightCapPoint] using pointSecond⟩
    · exact ⟨2, by simpa [orderedSegment, rightCapPoint] using pointThird⟩


theorem top_orderedSegmentSet_eq (height : ℕ) (endEdge : HoneycombEdge) :
    orderedSegmentSet (topCapPoint height endEdge) = topExteriorCap height endEdge := by
  ext point
  simp [orderedSegmentSet, orderedSegment, topCapPoint, topExteriorCap]


theorem bottom_orderedSegmentSet_eq (height : ℕ) (endEdge : HoneycombEdge) :
    orderedSegmentSet (bottomCapPoint height endEdge) = bottomExteriorCap height endEdge := by
  ext point
  simp [orderedSegmentSet, orderedSegment, bottomCapPoint, bottomExteriorCap]


private theorem upper_left_facet_intersection {width height : ℕ}
    {upperPoint leftPoint : ℝ × ℝ}
    (upperPointFacet : upperPoint.1 + upperPoint.2 = 3 * (width : ℝ) + 4)
    (leftPointFacet : leftPoint.1 = -(3 * (height : ℝ)) - 1) :
    segment ℝ upperPoint (upperLeftCarrierCorner width height) ∩
        segment ℝ (upperLeftCarrierCorner width height) leftPoint =
      {upperLeftCarrierCorner width height} := by
  apply Set.Subset.antisymm
  · rintro point ⟨pointUpper, pointLeft⟩
    have pointSum := sum_eq_of_mem_segment_of_endpoint_sums pointUpper upperPointFacet
      (upperLeftCarrierCorner_upperFacet width height)
    have pointFst := fst_eq_of_mem_segment_of_endpoint_fst pointLeft
      (upperLeftCarrierCorner_leftFacet width height) leftPointFacet
    have point_eq : point = upperLeftCarrierCorner width height := by
      apply Prod.ext
      · simpa [upperLeftCarrierCorner] using pointFst
      · have pointSnd : point.2 = 3 * (width : ℝ) + 3 * height + 5 := by
          nlinarith [pointSum, pointFst]
        simpa [upperLeftCarrierCorner] using pointSnd
    simp [point_eq]
  · intro point pointMem
    have point_eq : point = upperLeftCarrierCorner width height := by simpa using pointMem
    subst point
    exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩


private theorem left_lower_facet_intersection {height : ℕ}
    {leftPoint lowerPoint : ℝ × ℝ}
    (leftPointFacet : leftPoint.1 = -(3 * (height : ℝ)) - 1)
    (lowerPointFacet : lowerPoint.1 + lowerPoint.2 = 1) :
    segment ℝ leftPoint (lowerLeftCarrierCorner height) ∩
        segment ℝ (lowerLeftCarrierCorner height) lowerPoint =
      {lowerLeftCarrierCorner height} := by
  apply Set.Subset.antisymm
  · rintro point ⟨pointLeft, pointLower⟩
    have pointFst := fst_eq_of_mem_segment_of_endpoint_fst pointLeft leftPointFacet
      (lowerLeftCarrierCorner_leftFacet height)
    have pointSum := sum_eq_of_mem_segment_of_endpoint_sums pointLower
      (lowerLeftCarrierCorner_lowerFacet height) lowerPointFacet
    have point_eq : point = lowerLeftCarrierCorner height := by
      apply Prod.ext
      · simpa [lowerLeftCarrierCorner] using pointFst
      · have pointSnd : point.2 = 3 * (height : ℝ) + 2 := by
          nlinarith [pointSum, pointFst]
        simpa [lowerLeftCarrierCorner] using pointSnd
    simp [point_eq]
  · intro point pointMem
    have point_eq : point = lowerLeftCarrierCorner height := by simpa using pointMem
    subst point
    exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩


private theorem bottom_lower_facet_intersection {height : ℕ}
    {bottomPoint lowerPoint : ℝ × ℝ}
    (bottomPointFacet : bottomPoint.2 = -(3 * (height : ℝ)) - 1)
    (lowerPointFacet : lowerPoint.1 + lowerPoint.2 = 1) :
    segment ℝ bottomPoint (lowerRightCarrierCorner height) ∩
        segment ℝ (lowerRightCarrierCorner height) lowerPoint =
      {lowerRightCarrierCorner height} := by
  apply Set.Subset.antisymm
  · rintro point ⟨pointBottom, pointLower⟩
    have pointSnd := snd_eq_of_mem_segment_of_endpoint_snd pointBottom bottomPointFacet
      (lowerRightCarrierCorner_bottomFacet height)
    have pointSum := sum_eq_of_mem_segment_of_endpoint_sums pointLower
      (lowerRightCarrierCorner_lowerFacet height) lowerPointFacet
    have point_eq : point = lowerRightCarrierCorner height := by
      apply Prod.ext
      · have pointFst : point.1 = 3 * (height : ℝ) + 2 := by
          nlinarith [pointSum, pointSnd]
        simpa [lowerRightCarrierCorner] using pointFst
      · simpa [lowerRightCarrierCorner] using pointSnd
    simp [point_eq]
  · intro point pointMem
    have point_eq : point = lowerRightCarrierCorner height := by simpa using pointMem
    subst point
    exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩


theorem rightCap_adjacent_zero_one_intersection {width height : ℕ} {endEdge : HoneycombEdge}
    (endEdgeRight : IsRightBoundaryEdge width height endEdge) :
    orderedSegment (rightCapPoint width height endEdge) (0 : Fin 3) ∩
        orderedSegment (rightCapPoint width height endEdge) (1 : Fin 3) =
      {rightCapPoint width height endEdge 1} := by
  change segment ℝ (scaledEdgeMidpoint endEdge) (upperLeftCarrierCorner width height) ∩
      segment ℝ (upperLeftCarrierCorner width height) (lowerLeftCarrierCorner height) =
    {upperLeftCarrierCorner width height}
  exact upper_left_facet_intersection
    (rightBoundaryMidpoint_on_upperFacet endEdgeRight)
    (upperLeftCarrierCorner_leftFacet width height)


theorem rightCap_adjacent_one_two_intersection {width height : ℕ} {endEdge : HoneycombEdge} :
    orderedSegment (rightCapPoint width height endEdge) (1 : Fin 3) ∩
        orderedSegment (rightCapPoint width height endEdge) (2 : Fin 3) =
      {rightCapPoint width height endEdge 2} := by
  change segment ℝ (upperLeftCarrierCorner width height) (lowerLeftCarrierCorner height) ∩
      segment ℝ (lowerLeftCarrierCorner height)
        (scaledEdgeMidpoint distinguishedStartEdge) = {lowerLeftCarrierCorner height}
  exact left_lower_facet_intersection
    (lowerLeftCarrierCorner_leftFacet height)
    distinguishedStartMidpoint_on_lowerFacet


theorem rightCap_nonadjacent_disjoint {width height : ℕ} {endEdge : HoneycombEdge}
    (endEdgeRight : IsRightBoundaryEdge width height endEdge) :
    Disjoint
      (orderedSegment (rightCapPoint width height endEdge) (0 : Fin 3))
      (orderedSegment (rightCapPoint width height endEdge) (2 : Fin 3)) := by
  rw [Set.disjoint_left]
  intro point pointUpper pointLower
  change point ∈ segment ℝ (scaledEdgeMidpoint endEdge)
      (upperLeftCarrierCorner width height) at pointUpper
  change point ∈ segment ℝ (lowerLeftCarrierCorner height)
      (scaledEdgeMidpoint distinguishedStartEdge) at pointLower
  have upperSum := sum_eq_of_mem_segment_of_endpoint_sums pointUpper
    (rightBoundaryMidpoint_on_upperFacet endEdgeRight)
    (upperLeftCarrierCorner_upperFacet width height)
  have lowerSum := sum_eq_of_mem_segment_of_endpoint_sums pointLower
    (lowerLeftCarrierCorner_lowerFacet height) distinguishedStartMidpoint_on_lowerFacet
  have width_nonneg : (0 : ℝ) ≤ width := by positivity
  linarith


theorem topCap_adjacent_intersection {width height : ℕ} {endEdge : HoneycombEdge}
    (endEdgeTop : IsTopBoundaryEdge width height endEdge) :
    orderedSegment (topCapPoint height endEdge) (0 : Fin 2) ∩
        orderedSegment (topCapPoint height endEdge) (1 : Fin 2) =
      {topCapPoint height endEdge 1} := by
  change segment ℝ (scaledEdgeMidpoint endEdge) (lowerLeftCarrierCorner height) ∩
      segment ℝ (lowerLeftCarrierCorner height)
        (scaledEdgeMidpoint distinguishedStartEdge) = {lowerLeftCarrierCorner height}
  exact left_lower_facet_intersection
    (topBoundaryMidpoint_on_leftFacet endEdgeTop)
    distinguishedStartMidpoint_on_lowerFacet


theorem bottomCap_adjacent_intersection {width height : ℕ} {endEdge : HoneycombEdge}
    (endEdgeBottom : IsBottomBoundaryEdge width height endEdge) :
    orderedSegment (bottomCapPoint height endEdge) (0 : Fin 2) ∩
        orderedSegment (bottomCapPoint height endEdge) (1 : Fin 2) =
      {bottomCapPoint height endEdge 1} := by
  change segment ℝ (scaledEdgeMidpoint endEdge) (lowerRightCarrierCorner height) ∩
      segment ℝ (lowerRightCarrierCorner height)
        (scaledEdgeMidpoint distinguishedStartEdge) = {lowerRightCarrierCorner height}
  exact bottom_lower_facet_intersection
    (bottomBoundaryMidpoint_on_bottomFacet endEdgeBottom)
    distinguishedStartMidpoint_on_lowerFacet


def headingVector (code : Fin 12) : ℝ × ℝ :=
  match code.1 with
  | 0 => (1, 1)
  | 1 => (0, 1)
  | 2 => (-1, 2)
  | 3 => (-1, 1)
  | 4 => (-2, 1)
  | 5 => (-1, 0)
  | 6 => (-1, -1)
  | 7 => (0, -1)
  | 8 => (1, -2)
  | 9 => (1, -1)
  | 10 => (2, -1)
  | _ => (1, 0)


def headingTurn (incoming outgoing : Fin 12) : ℤ :=
  let difference := ((outgoing.1 : ℤ) - incoming.1) % 12
  if difference ≤ 6 then difference else difference - 12


def honeycombHeadingCode (side : Bool) (direction : Fin 3) : Fin 12 :=
  if side then
    match direction.1 with
    | 0 => 6
    | 1 => 10
    | _ => 2
  else
    match direction.1 with
    | 0 => 0
    | 1 => 4
    | _ => 8


theorem headingTurn_honeycombHeadingCode (side : Bool) {incoming outgoing : Fin 3}
    (directions_ne : incoming ≠ outgoing) :
    headingTurn (honeycombHeadingCode side incoming)
        (honeycombHeadingCode (!side) outgoing) =
      2 * turnSign incoming outgoing := by
  fin_cases incoming <;> fin_cases outgoing <;> cases side <;>
    simp_all [headingTurn, honeycombHeadingCode, turnSign]


def alternatingHeadingCodes : Bool → List (Fin 3) → List (Fin 12)
  | _, [] => []
  | side, direction :: rest =>
      honeycombHeadingCode side direction :: alternatingHeadingCodes (!side) rest


def headingTurnCount : List (Fin 12) → ℤ
  | [] => 0
  | [_] => 0
  | incoming :: outgoing :: rest =>
      headingTurn incoming outgoing + headingTurnCount (outgoing :: rest)


theorem headingTurnCount_alternatingHeadingCodes (side : Bool) (directions : List (Fin 3))
    (noBacktracking : List.IsChain (· ≠ ·) directions) :
    headingTurnCount (alternatingHeadingCodes side directions) =
      2 * directionTurnCount directions := by
  induction directions generalizing side with
  | nil => simp [alternatingHeadingCodes, headingTurnCount, directionTurnCount]
  | cons incoming rest ih =>
      cases rest with
      | nil => simp [alternatingHeadingCodes, headingTurnCount, directionTurnCount]
      | cons outgoing rest =>
          have chainParts : incoming ≠ outgoing ∧
              List.IsChain (· ≠ ·) (outgoing :: rest) := by
            simpa only [List.isChain_cons_cons] using noBacktracking
          rw [show alternatingHeadingCodes side (incoming :: outgoing :: rest) =
              honeycombHeadingCode side incoming ::
                alternatingHeadingCodes (!side) (outgoing :: rest) by rfl]
          rw [show directionTurnCount (incoming :: outgoing :: rest) =
              turnSign incoming outgoing + directionTurnCount (outgoing :: rest) by rfl]
          rw [show headingTurnCount
              (honeycombHeadingCode side incoming ::
                alternatingHeadingCodes (!side) (outgoing :: rest)) =
              headingTurn (honeycombHeadingCode side incoming)
                  (honeycombHeadingCode (!side) outgoing) +
                headingTurnCount (alternatingHeadingCodes (!side) (outgoing :: rest)) by rfl]
          rw [headingTurn_honeycombHeadingCode side chainParts.1,
            ih (!side) chainParts.2]
          ring


def midEdgeHeadingTurnCount {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) : ℤ :=
  headingTurnCount (alternatingHeadingCodes (!(walk.startVertex startEdge).side)
    (startEdge.direction :: List.ofFn walk.directions ++ [walk.endDirection]))


theorem midEdgeHeadingTurnCount_eq_twice {n : ℕ} {startEdge : HoneycombEdge}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk startEdge walk) :
    midEdgeHeadingTurnCount startEdge walk = 2 * midEdgeTurnCount startEdge walk := by
  apply headingTurnCount_alternatingHeadingCodes
  exact fullDirectionList_noBacktracking walkValid


theorem headingVector_honeycombHeadingCode (side : Bool) (direction : Fin 3) :
    headingVector (honeycombHeadingCode side direction) =
      if side then -scaledEdgeVector direction else scaledEdgeVector direction := by
  fin_cases direction <;> cases side <;>
    simp [headingVector, honeycombHeadingCode, scaledEdgeVector]


theorem scaledEdgeMidpoint_sub_endpoint (edge : HoneycombEdge) (side : Bool) :
    scaledEdgeMidpoint edge - scaledVertexEmbedding (edge.endpoint side) =
      (2 : ℝ)⁻¹ • headingVector (honeycombHeadingCode side edge.direction) := by
  cases side
  · rw [scaledEdgeMidpoint_eq_falseEndpoint_add]
    simp [HoneycombEdge.endpoint, headingVector_honeycombHeadingCode]
  · rw [scaledEdgeMidpoint_eq_trueEndpoint_sub]
    simp [HoneycombEdge.endpoint, headingVector_honeycombHeadingCode]


theorem endpoint_sub_scaledEdgeMidpoint (edge : HoneycombEdge) (side : Bool) :
    scaledVertexEmbedding (edge.endpoint side) - scaledEdgeMidpoint edge =
      (2 : ℝ)⁻¹ • headingVector (honeycombHeadingCode (!side) edge.direction) := by
  cases side
  · rw [scaledEdgeMidpoint_eq_falseEndpoint_add]
    simp [HoneycombEdge.endpoint, headingVector_honeycombHeadingCode]
  · rw [scaledEdgeMidpoint_eq_trueEndpoint_sub]
    simp [HoneycombEdge.endpoint, headingVector_honeycombHeadingCode]


theorem scaledEndpoint_sub_scaledEndpoint (edge : HoneycombEdge) (side : Bool) :
    scaledVertexEmbedding (edge.endpoint (!side)) - scaledVertexEmbedding (edge.endpoint side) =
      headingVector (honeycombHeadingCode side edge.direction) := by
  cases side
  · rw [show edge.endpoint (!false) = edge.trueEndpoint by rfl,
      show edge.endpoint false = edge.falseEndpoint by rfl,
      scaledVertexEmbedding_trueEndpoint]
    simp [headingVector_honeycombHeadingCode]
  · rw [show edge.endpoint (!true) = edge.falseEndpoint by rfl,
      show edge.endpoint true = edge.trueEndpoint by rfl,
      scaledVertexEmbedding_trueEndpoint]
    simp [headingVector_honeycombHeadingCode]


theorem rightCap_heading_contribution :
    headingTurn 0 3 + headingTurn 3 7 + headingTurn 7 9 + headingTurn 9 0 = 12 := by
  norm_num [headingTurn]


theorem topCap_heading_contribution :
    headingTurn 4 7 + headingTurn 7 9 + headingTurn 9 0 = 8 := by
  norm_num [headingTurn]


theorem bottomCap_heading_contribution :
    headingTurn 8 5 + headingTurn 5 3 + headingTurn 3 0 = -8 := by
  norm_num [headingTurn]


def walkArcSegmentHeadingCode {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (index : Fin (n + 2)) : Fin 12 :=
  if index_zero : index.1 = 0 then
    honeycombHeadingCode (!(walk.startVertex startEdge).side) startEdge.direction
  else if index_last : index.1 = n + 1 then
    honeycombHeadingCode (walk.endVertex startEdge).side walk.endDirection
  else
    let internalIndex : Fin n := ⟨index.1 - 1, by omega⟩
    honeycombHeadingCode
      (vertexAtFrom (walk.startVertex startEdge) walk.directions internalIndex.castSucc).side
      (walk.directions internalIndex)


theorem walkArcSegment_heading_realized {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (index : Fin (n + 2)) :
    ∃ scale : ℝ, 0 < scale ∧
      walkArcPoint startEdge walk index.succ - walkArcPoint startEdge walk index.castSucc =
        scale • headingVector (walkArcSegmentHeadingCode startEdge walk index) := by
  by_cases index_zero : index.1 = 0
  · have index_eq : index = 0 := Fin.ext index_zero
    subst index
    refine ⟨(2 : ℝ)⁻¹, by norm_num, ?_⟩
    have rightPoint : walkArcPoint startEdge walk (0 : Fin (n + 2)).succ =
        scaledVertexEmbedding (walk.startVertex startEdge) := by
      let firstVertex : Fin (n + 1) := ⟨0, by omega⟩
      simpa [firstVertex, vertexAtFrom] using
        walkArcPoint_visitedVertex startEdge walk firstVertex
    have leftIndex_eq : (0 : Fin (n + 2)).castSucc = (0 : Fin (n + 3)) := Fin.ext rfl
    rw [rightPoint, leftIndex_eq, walkArcPoint_zero]
    have startEndpoint : startEdge.endpoint (walk.startVertex startEdge).side =
        walk.startVertex startEdge := by
      rw [MidEdgeWalkData.startVertex]
      exact edge_endpoint_at_endpoint_side startEdge walk.startAtTrueEndpoint
    rw [← startEndpoint, endpoint_sub_scaledEdgeMidpoint]
    rfl
  · by_cases index_last : index.1 = n + 1
    · have index_eq : index = Fin.last (n + 1) := Fin.ext (by simpa using index_last)
      subst index
      refine ⟨(2 : ℝ)⁻¹, by norm_num, ?_⟩
      have leftPoint : walkArcPoint startEdge walk (Fin.last (n + 1)).castSucc =
          scaledVertexEmbedding (walk.endVertex startEdge) := by
        rw [endVertex_eq_vertexAtFrom_last]
        have arcIndex_eq : (Fin.last (n + 1)).castSucc =
            (Fin.last n).castSucc.succ := Fin.ext rfl
        rw [arcIndex_eq, walkArcPoint_visitedVertex]
      have rightIndex_eq : (Fin.last (n + 1)).succ = Fin.last (n + 2) := Fin.ext rfl
      rw [leftPoint, rightIndex_eq, walkArcPoint_last]
      rw [walk_endVertex_eq_endEdge_endpoint]
      rw [scaledEdgeMidpoint_sub_endpoint]
      simp [walkArcSegmentHeadingCode, MidEdgeWalkData.endEdge]
    · let internalIndex : Fin n := ⟨index.1 - 1, by omega⟩
      refine ⟨1, by norm_num, ?_⟩
      have leftPoint : walkArcPoint startEdge walk index.castSucc =
          scaledVertexEmbedding
            (vertexAtFrom (walk.startVertex startEdge) walk.directions
              internalIndex.castSucc) := by
        have arcIndex_eq : index.castSucc =
            internalIndex.castSucc.castSucc.succ := by
          apply Fin.ext
          simp only [Fin.val_castSucc, Fin.val_succ]
          dsimp [internalIndex]
          omega
        rw [arcIndex_eq, walkArcPoint_visitedVertex]
      have rightPoint : walkArcPoint startEdge walk index.succ =
          scaledVertexEmbedding
            (vertexAtFrom (walk.startVertex startEdge) walk.directions
              internalIndex.succ) := by
        have arcIndex_eq : index.succ = internalIndex.succ.castSucc.succ := by
          apply Fin.ext
          simp only [Fin.val_succ, Fin.val_castSucc]
          dsimp [internalIndex]
          omega
        rw [arcIndex_eq, walkArcPoint_visitedVertex]
      rw [leftPoint, rightPoint,
        ← walkInternalEdge_start_endpoint startEdge walk internalIndex,
        ← walkInternalEdge_end_endpoint startEdge walk internalIndex,
        scaledEndpoint_sub_scaledEndpoint]
      have index_ne_zero : index ≠ 0 := by
        intro index_eq
        apply index_zero
        simp [index_eq]
      simp [walkArcSegmentHeadingCode, index_ne_zero, index_last, internalIndex]


theorem upperLeftCarrierCorner_ne_scaledEdgeMidpoint (width height : ℕ)
    (edge : HoneycombEdge) :
    upperLeftCarrierCorner width height ≠ scaledEdgeMidpoint edge := by
  symm
  convert scaledEdgeMidpoint_ne_intPoint edge
    (-(3 * (height : ℤ)) - 1) (3 * (width : ℤ) + 3 * (height : ℤ) + 5) using 1;
    simp [upperLeftCarrierCorner]


theorem lowerLeftCarrierCorner_ne_scaledEdgeMidpoint (height : ℕ) (edge : HoneycombEdge) :
    lowerLeftCarrierCorner height ≠ scaledEdgeMidpoint edge := by
  symm
  convert scaledEdgeMidpoint_ne_intPoint edge
    (-(3 * (height : ℤ)) - 1) (3 * (height : ℤ) + 2) using 1;
    simp [lowerLeftCarrierCorner]


theorem lowerRightCarrierCorner_ne_scaledEdgeMidpoint (height : ℕ) (edge : HoneycombEdge) :
    lowerRightCarrierCorner height ≠ scaledEdgeMidpoint edge := by
  symm
  convert scaledEdgeMidpoint_ne_intPoint edge
    (3 * (height : ℤ) + 2) (-(3 * (height : ℤ)) - 1) using 1;
    simp [lowerRightCarrierCorner]


def SegmentHasHeading (startPoint endPoint : ℝ × ℝ) (code : Fin 12) : Prop :=
  ∃ scale : ℝ, 0 < scale ∧ endPoint - startPoint = scale • headingVector code


def cyclicSucc {size : ℕ} (index : Fin (size + 1)) : Fin (size + 1) :=
  if next_lt : index.1 + 1 < size + 1 then ⟨index.1 + 1, next_lt⟩ else 0


theorem cyclicSucc_ne_self {size : ℕ} (size_pos : 0 < size) (index : Fin (size + 1)) :
    cyclicSucc index ≠ index := by
  unfold cyclicSucc
  split
  · intro indices_eq
    have values_eq := congrArg Fin.val indices_eq
    simp at values_eq
  · rename_i next_not_lt
    intro indices_eq
    have index_zero : index.1 = 0 := by
      simpa using congrArg Fin.val indices_eq.symm
    omega


noncomputable def cyclicSegment {size : ℕ} (points : Fin (size + 1) → ℝ × ℝ)
    (index : Fin (size + 1)) : Set (ℝ × ℝ) :=
  segment ℝ (points index) (points (cyclicSucc index))


theorem cyclicSegment_endpoints_ne {size : ℕ} {points : Fin (size + 1) → ℝ × ℝ}
    (size_pos : 0 < size) (pointsInjective : Function.Injective points)
    (index : Fin (size + 1)) :
    points index ≠ points (cyclicSucc index) := by
  exact pointsInjective.ne (Ne.symm (cyclicSucc_ne_self size_pos index))


theorem walkArcSegments_intersection_classification {n : ℕ} {startEdge : HoneycombEdge}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk startEdge walk)
    (left right : Fin (n + 2)) (indices_ne : left ≠ right) :
    (left.1 + 1 = right.1 ∧
        walkArcSegment startEdge walk left ∩ walkArcSegment startEdge walk right =
          {walkArcPoint startEdge walk right.castSucc}) ∨
      (right.1 + 1 = left.1 ∧
        walkArcSegment startEdge walk left ∩ walkArcSegment startEdge walk right =
          {walkArcPoint startEdge walk left.castSucc}) ∨
      Disjoint (walkArcSegment startEdge walk left) (walkArcSegment startEdge walk right) := by
  by_cases left_next : left.1 + 1 = right.1
  · left
    refine ⟨left_next, ?_⟩
    let index : Fin (n + 1) := ⟨left.1, by omega⟩
    have left_eq : left = index.castSucc := Fin.ext rfl
    have right_eq : right = index.succ := by
      apply Fin.ext
      dsimp [index]
      omega
    rw [left_eq, right_eq]
    exact walkArcAdjacentSegments_intersection walkValid index
  by_cases right_next : right.1 + 1 = left.1
  · right
    left
    refine ⟨right_next, ?_⟩
    let index : Fin (n + 1) := ⟨right.1, by omega⟩
    have right_eq : right = index.castSucc := Fin.ext rfl
    have left_eq : left = index.succ := by
      apply Fin.ext
      dsimp [index]
      omega
    rw [left_eq, right_eq, Set.inter_comm]
    exact walkArcAdjacentSegments_intersection walkValid index
  · right
    right
    apply walkArcSegments_disjoint_of_separated walkValid
    have values_ne : left.1 ≠ right.1 := by
      intro values_eq
      exact indices_ne (Fin.ext values_eq)
    omega


def CyclicSegmentSimple {size : ℕ} (points : Fin (size + 1) → ℝ × ℝ) : Prop :=
  Function.Injective points ∧
    ∀ left right, left ≠ right →
      if cyclicSucc left = right then
        cyclicSegment points left ∩ cyclicSegment points right = {points right}
      else if cyclicSucc right = left then
        cyclicSegment points left ∩ cyclicSegment points right = {points left}
      else
        Disjoint (cyclicSegment points left) (cyclicSegment points right)


theorem cyclicSucc_eq_next {size : ℕ} {index : Fin (size + 1)}
    (index_lt : index.1 < size) :
    cyclicSucc index = ⟨index.1 + 1, by omega⟩ := by
  simp [cyclicSucc, index_lt]


theorem cyclicSucc_last {size : ℕ} :
    cyclicSucc (Fin.last size) = (0 : Fin (size + 1)) := by
  simp [cyclicSucc]


theorem startMidpoint_mem_walkArcSegment_iff {n : ℕ} {startEdge : HoneycombEdge}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk startEdge walk)
    (index : Fin (n + 2)) :
    scaledEdgeMidpoint startEdge ∈ walkArcSegment startEdge walk index ↔ index.1 = 0 := by
  constructor
  · intro pointMem
    by_contra index_ne_zero
    have indices_ne : (0 : Fin (n + 2)) ≠ index := by
      intro index_eq
      apply index_ne_zero
      simp [← index_eq]
    have pointMemZero : scaledEdgeMidpoint startEdge ∈
        walkArcSegment startEdge walk (0 : Fin (n + 2)) := by
      rw [walkArcSegment]
      have leftIndex_eq : (0 : Fin (n + 2)).castSucc = (0 : Fin (n + 3)) := Fin.ext rfl
      rw [leftIndex_eq, walkArcPoint_zero]
      exact left_mem_segment ℝ _ _
    obtain ⟨_, indexEndpoint⟩ := walkArcSegment_intersection_endpoints
      walkValid indices_ne pointMemZero pointMem
    have arcInjective := walkArcPoint_injective walkValid
    rcases indexEndpoint with pointStart | pointFinish
    · have indices_eq : (0 : Fin (n + 3)) = index.castSucc := by
        apply arcInjective
        rw [walkArcPoint_zero]
        exact pointStart
      have values_eq := congrArg Fin.val indices_eq
      simp only [Fin.val_zero, Fin.val_castSucc] at values_eq
      exact index_ne_zero values_eq.symm
    · have indices_eq : (0 : Fin (n + 3)) = index.succ := by
        apply arcInjective
        rw [walkArcPoint_zero]
        exact pointFinish
      have values_eq := congrArg Fin.val indices_eq
      simp at values_eq
  · intro index_zero
    have index_eq : index = 0 := Fin.ext index_zero
    subst index
    rw [walkArcSegment]
    have leftIndex_eq : (0 : Fin (n + 2)).castSucc = (0 : Fin (n + 3)) := Fin.ext rfl
    rw [leftIndex_eq, walkArcPoint_zero]
    exact left_mem_segment ℝ _ _


theorem endMidpoint_mem_walkArcSegment_iff {n : ℕ} {startEdge : HoneycombEdge}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk startEdge walk)
    (index : Fin (n + 2)) :
    scaledEdgeMidpoint (walk.endEdge startEdge) ∈ walkArcSegment startEdge walk index ↔
      index.1 = n + 1 := by
  constructor
  · intro pointMem
    by_contra index_ne_last
    let lastIndex : Fin (n + 2) := Fin.last (n + 1)
    have indices_ne : lastIndex ≠ index := by
      intro index_eq
      apply index_ne_last
      have values_eq := congrArg Fin.val index_eq
      simpa [lastIndex] using values_eq.symm
    have pointMemLast : scaledEdgeMidpoint (walk.endEdge startEdge) ∈
        walkArcSegment startEdge walk lastIndex := by
      rw [walkArcSegment]
      have rightIndex_eq : lastIndex.succ = Fin.last (n + 2) := Fin.ext rfl
      rw [rightIndex_eq, walkArcPoint_last]
      exact right_mem_segment ℝ _ _
    obtain ⟨_, indexEndpoint⟩ := walkArcSegment_intersection_endpoints
      walkValid indices_ne pointMemLast pointMem
    have arcInjective := walkArcPoint_injective walkValid
    rcases indexEndpoint with pointStart | pointFinish
    · have indices_eq : (Fin.last (n + 2)) = index.castSucc := by
        apply arcInjective
        rw [walkArcPoint_last]
        exact pointStart
      have values_eq := congrArg Fin.val indices_eq
      simp only [Fin.val_last, Fin.val_castSucc] at values_eq
      omega
    · have indices_eq : (Fin.last (n + 2)) = index.succ := by
        apply arcInjective
        rw [walkArcPoint_last]
        exact pointFinish
      have values_eq := congrArg Fin.val indices_eq
      simp only [Fin.val_last, Fin.val_succ] at values_eq
      apply index_ne_last
      omega
  · intro index_last
    have index_eq : index = Fin.last (n + 1) := Fin.ext (by simpa using index_last)
    subst index
    rw [walkArcSegment]
    have rightIndex_eq : (Fin.last (n + 1)).succ = Fin.last (n + 2) := Fin.ext rfl
    rw [rightIndex_eq, walkArcPoint_last]
    exact right_mem_segment ℝ _ _


theorem rightCap_first_heading {width height : ℕ} {endEdge : HoneycombEdge}
    (endEdgeRight : IsRightBoundaryEdge width height endEdge) :
    SegmentHasHeading (scaledEdgeMidpoint endEdge) (upperLeftCarrierCorner width height) 3 := by
  let scale := (scaledEdgeMidpoint endEdge).1 - (upperLeftCarrierCorner width height).1
  have endMem := rightBoundaryMidpoint_mem_midEdgeStripCarrier endEdgeRight
  have endSum := rightBoundaryMidpoint_on_upperFacet endEdgeRight
  have cornerSum := upperLeftCarrierCorner_upperFacet width height
  have xLower : (upperLeftCarrierCorner width height).1 ≤ (scaledEdgeMidpoint endEdge).1 := by
    simpa [midEdgeStripCarrier, upperLeftCarrierCorner] using endMem.1
  have x_ne : (upperLeftCarrierCorner width height).1 ≠ (scaledEdgeMidpoint endEdge).1 := by
    intro x_eq
    apply upperLeftCarrierCorner_ne_scaledEdgeMidpoint width height endEdge
    apply Prod.ext
    · exact x_eq
    · nlinarith
  refine ⟨scale, sub_pos.mpr (lt_of_le_of_ne xLower x_ne), ?_⟩
  apply Prod.ext
  · change (upperLeftCarrierCorner width height).1 - (scaledEdgeMidpoint endEdge).1 =
        scale * (-1)
    dsimp [scale]
    ring
  · simp [headingVector]
    dsimp [scale]
    nlinarith [endSum, cornerSum]


theorem rightCap_second_heading (width height : ℕ) :
    SegmentHasHeading (upperLeftCarrierCorner width height)
      (lowerLeftCarrierCorner height) 7 := by
  refine ⟨3 * (width : ℝ) + 3, by positivity, ?_⟩
  apply Prod.ext
  · simp [headingVector, upperLeftCarrierCorner, lowerLeftCarrierCorner]
  · simp [headingVector, upperLeftCarrierCorner, lowerLeftCarrierCorner]
    ring


theorem lowerLeft_to_start_heading (height : ℕ) :
    SegmentHasHeading (lowerLeftCarrierCorner height)
      (scaledEdgeMidpoint distinguishedStartEdge) 9 := by
  refine ⟨3 * (height : ℝ) + 3 / 2, by positivity, ?_⟩
  have start_eq : scaledEdgeMidpoint distinguishedStartEdge = ((2 : ℝ)⁻¹, (2 : ℝ)⁻¹) := by
    ext <;> norm_num [scaledEdgeMidpoint, distinguishedStartEdge, originEdge,
      HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, origin, step,
      scaledVertexEmbedding, boolInt]
  rw [start_eq]
  ext <;> simp [headingVector, lowerLeftCarrierCorner] <;> ring


theorem topCap_first_heading {width height : ℕ} {endEdge : HoneycombEdge}
    (endEdgeTop : IsTopBoundaryEdge width height endEdge) :
    SegmentHasHeading (scaledEdgeMidpoint endEdge) (lowerLeftCarrierCorner height) 7 := by
  let scale := (scaledEdgeMidpoint endEdge).2 - (lowerLeftCarrierCorner height).2
  have endMem := topBoundaryMidpoint_mem_midEdgeStripCarrier endEdgeTop
  have endFst := topBoundaryMidpoint_on_leftFacet endEdgeTop
  have cornerFst := lowerLeftCarrierCorner_leftFacet height
  have endSumLower : 1 ≤ (scaledEdgeMidpoint endEdge).1 + (scaledEdgeMidpoint endEdge).2 :=
    endMem.2.2.1
  have yLower : (lowerLeftCarrierCorner height).2 ≤ (scaledEdgeMidpoint endEdge).2 := by
    simp [lowerLeftCarrierCorner]
    nlinarith
  have y_ne : (lowerLeftCarrierCorner height).2 ≠ (scaledEdgeMidpoint endEdge).2 := by
    intro y_eq
    apply lowerLeftCarrierCorner_ne_scaledEdgeMidpoint height endEdge
    apply Prod.ext
    · exact cornerFst.trans endFst.symm
    · exact y_eq
  refine ⟨scale, sub_pos.mpr (lt_of_le_of_ne yLower y_ne), ?_⟩
  apply Prod.ext
  · change (lowerLeftCarrierCorner height).1 - (scaledEdgeMidpoint endEdge).1 = scale * 0
    simp [endFst, lowerLeftCarrierCorner]
  · change (lowerLeftCarrierCorner height).2 - (scaledEdgeMidpoint endEdge).2 = scale * (-1)
    dsimp [scale]
    ring


theorem bottomCap_first_heading {width height : ℕ} {endEdge : HoneycombEdge}
    (endEdgeBottom : IsBottomBoundaryEdge width height endEdge) :
    SegmentHasHeading (scaledEdgeMidpoint endEdge) (lowerRightCarrierCorner height) 5 := by
  let scale := (scaledEdgeMidpoint endEdge).1 - (lowerRightCarrierCorner height).1
  have endMem := bottomBoundaryMidpoint_mem_midEdgeStripCarrier endEdgeBottom
  have endSnd := bottomBoundaryMidpoint_on_bottomFacet endEdgeBottom
  have cornerSnd := lowerRightCarrierCorner_bottomFacet height
  have endSumLower : 1 ≤ (scaledEdgeMidpoint endEdge).1 + (scaledEdgeMidpoint endEdge).2 :=
    endMem.2.2.1
  have xLower : (lowerRightCarrierCorner height).1 ≤ (scaledEdgeMidpoint endEdge).1 := by
    simp [lowerRightCarrierCorner]
    nlinarith
  have x_ne : (lowerRightCarrierCorner height).1 ≠ (scaledEdgeMidpoint endEdge).1 := by
    intro x_eq
    apply lowerRightCarrierCorner_ne_scaledEdgeMidpoint height endEdge
    apply Prod.ext
    · exact x_eq
    · exact cornerSnd.trans endSnd.symm
  refine ⟨scale, sub_pos.mpr (lt_of_le_of_ne xLower x_ne), ?_⟩
  apply Prod.ext
  · change (lowerRightCarrierCorner height).1 - (scaledEdgeMidpoint endEdge).1 = scale * (-1)
    dsimp [scale]
    ring
  · change (lowerRightCarrierCorner height).2 - (scaledEdgeMidpoint endEdge).2 = scale * 0
    simp [endSnd, lowerRightCarrierCorner]


theorem lowerRight_to_start_heading (height : ℕ) :
    SegmentHasHeading (lowerRightCarrierCorner height)
      (scaledEdgeMidpoint distinguishedStartEdge) 3 := by
  refine ⟨3 * (height : ℝ) + 3 / 2, by positivity, ?_⟩
  have start_eq : scaledEdgeMidpoint distinguishedStartEdge = ((2 : ℝ)⁻¹, (2 : ℝ)⁻¹) := by
    ext <;> norm_num [scaledEdgeMidpoint, distinguishedStartEdge, originEdge,
      HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, origin, step,
      scaledVertexEmbedding, boolInt]
  rw [start_eq]
  ext <;> simp [headingVector, lowerRightCarrierCorner] <;> ring


theorem leftCap_heading {width height : ℕ} {endEdge : HoneycombEdge}
    (endEdgeLeft : IsLeftBoundaryEdge width height endEdge)
    (endEdge_ne : endEdge ≠ distinguishedStartEdge) :
    SegmentHasHeading (scaledEdgeMidpoint endEdge)
        (scaledEdgeMidpoint distinguishedStartEdge) 9 ∨
      SegmentHasHeading (scaledEdgeMidpoint endEdge)
        (scaledEdgeMidpoint distinguishedStartEdge) 3 := by
  have endSum := leftBoundaryMidpoint_on_lowerFacet endEdgeLeft
  have startSum := distinguishedStartMidpoint_on_lowerFacet
  have startSum' :
      (scaledEdgeMidpoint (⟨0, 0, 0⟩ : HoneycombEdge)).1 +
        (scaledEdgeMidpoint (⟨0, 0, 0⟩ : HoneycombEdge)).2 = 1 := by
    simpa [distinguishedStartEdge, originEdge, origin] using startSum
  have points_ne : scaledEdgeMidpoint endEdge ≠
      scaledEdgeMidpoint distinguishedStartEdge := fun points_eq ↦
    endEdge_ne (scaledEdgeMidpoint_injective points_eq)
  have x_ne : (scaledEdgeMidpoint endEdge).1 ≠
      (scaledEdgeMidpoint distinguishedStartEdge).1 := by
    intro x_eq
    apply points_ne
    apply Prod.ext
    · exact x_eq
    · nlinarith
  rcases lt_or_gt_of_ne x_ne with end_lt_start | start_lt_end
  · left
    let scale := (scaledEdgeMidpoint distinguishedStartEdge).1 -
      (scaledEdgeMidpoint endEdge).1
    refine ⟨scale, sub_pos.mpr end_lt_start, ?_⟩
    apply Prod.ext
    · simp [scale, headingVector]
    · simp [headingVector]
      dsimp [scale]
      linarith [endSum, startSum']
  · right
    let scale := (scaledEdgeMidpoint endEdge).1 -
      (scaledEdgeMidpoint distinguishedStartEdge).1
    refine ⟨scale, sub_pos.mpr start_lt_end, ?_⟩
    apply Prod.ext
    · simp [scale, headingVector]
    · simp [headingVector]
      dsimp [scale]
      linarith [endSum, startSum']


theorem leftCap_heading_contribution_above :
    headingTurn 6 9 + headingTurn 9 0 = 6 := by
  norm_num [headingTurn]


theorem leftCap_heading_contribution_below :
    headingTurn 6 3 + headingTurn 3 0 = -6 := by
  norm_num [headingTurn]


theorem walkArcPoint_mem_walkArcSet {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (index : Fin (n + 3)) :
    walkArcPoint startEdge walk index ∈ walkArcSet startEdge walk := by
  simp only [walkArcSet, Set.mem_iUnion]
  by_cases indexBeforeLast : index.1 < n + 2
  · let segmentIndex : Fin (n + 2) := ⟨index.1, indexBeforeLast⟩
    refine ⟨segmentIndex, ?_⟩
    have index_eq : index = segmentIndex.castSucc := Fin.ext rfl
    rw [index_eq, walkArcSegment]
    exact left_mem_segment ℝ _ _
  · have index_eq : index = Fin.last (n + 2) := by
      apply Fin.ext
      simp
      omega
    refine ⟨Fin.last (n + 1), ?_⟩
    rw [walkArcSegment, index_eq]
    have endpoint_eq : (Fin.last (n + 1)).succ = Fin.last (n + 2) := Fin.ext rfl
    rw [endpoint_eq]
    exact right_mem_segment ℝ _ _


noncomputable def rightInternalCapPoint (width height : ℕ) : Fin 2 → ℝ × ℝ :=
  ![upperLeftCarrierCorner width height, lowerLeftCarrierCorner height]


noncomputable def topInternalCapPoint (height : ℕ) : Fin 1 → ℝ × ℝ :=
  ![lowerLeftCarrierCorner height]


noncomputable def bottomInternalCapPoint (height : ℕ) : Fin 1 → ℝ × ℝ :=
  ![lowerRightCarrierCorner height]


noncomputable def leftContourPoint {n : ℕ} (walk : MidEdgeWalkData n) :
    Fin (n + 3) → ℝ × ℝ :=
  walkArcPoint distinguishedStartEdge walk


noncomputable def rightContourPoint {n : ℕ} (width height : ℕ)
    (walk : MidEdgeWalkData n) : Fin ((n + 3) + 2) → ℝ × ℝ :=
  Fin.append (walkArcPoint distinguishedStartEdge walk) (rightInternalCapPoint width height)


noncomputable def topContourPoint {n : ℕ} (height : ℕ)
    (walk : MidEdgeWalkData n) : Fin ((n + 3) + 1) → ℝ × ℝ :=
  Fin.append (walkArcPoint distinguishedStartEdge walk) (topInternalCapPoint height)


noncomputable def bottomContourPoint {n : ℕ} (height : ℕ)
    (walk : MidEdgeWalkData n) : Fin ((n + 3) + 1) → ℝ × ℝ :=
  Fin.append (walkArcPoint distinguishedStartEdge walk) (bottomInternalCapPoint height)


theorem leftCyclicSegment_eq_walkArcSegment {n : ℕ} (walk : MidEdgeWalkData n)
    (index : Fin (n + 3)) (index_lt : index.1 < n + 2) :
    cyclicSegment (leftContourPoint walk) index =
      walkArcSegment distinguishedStartEdge walk ⟨index.1, index_lt⟩ := by
  have succ_eq : cyclicSucc index =
      (⟨index.1 + 1, by omega⟩ : Fin (n + 3)) := cyclicSucc_eq_next index_lt
  rw [cyclicSegment, succ_eq]
  rfl


theorem leftCyclicSegment_last_eq_cap {n : ℕ} (walk : MidEdgeWalkData n) :
    cyclicSegment (leftContourPoint walk) (Fin.last (n + 2)) =
      leftExteriorCap (walk.endEdge distinguishedStartEdge) := by
  rw [cyclicSegment, cyclicSucc_last]
  simp [leftContourPoint, leftExteriorCap, walkArcPoint_zero, walkArcPoint_last]


private theorem point_mem_left_arc_cap_endpoints {n width height : ℕ}
    {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeLeft : IsLeftBoundaryEdge width height (walk.endEdge distinguishedStartEdge))
    {point : ℝ × ℝ}
    (pointArc : point ∈ walkArcSet distinguishedStartEdge walk)
    (pointCap : point ∈ leftExteriorCap (walk.endEdge distinguishedStartEdge)) :
    point = scaledEdgeMidpoint distinguishedStartEdge ∨
      point = scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) := by
  have pointIntersection : point ∈ walkArcSet distinguishedStartEdge walk ∩
      leftExteriorCap (walk.endEdge distinguishedStartEdge) := ⟨pointArc, pointCap⟩
  rw [leftBoundaryWalkArcSet_inter_exteriorCap_eq_endpoints
    walkContained endEdgeLeft] at pointIntersection
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using pointIntersection


theorem firstWalkArcSegment_inter_leftCap {n width height : ℕ}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeLeft : IsLeftBoundaryEdge width height (walk.endEdge distinguishedStartEdge)) :
    walkArcSegment distinguishedStartEdge walk (0 : Fin (n + 2)) ∩
        leftExteriorCap (walk.endEdge distinguishedStartEdge) =
      {scaledEdgeMidpoint distinguishedStartEdge} := by
  apply Set.Subset.antisymm
  · rintro point ⟨pointSegment, pointCap⟩
    have pointArc : point ∈ walkArcSet distinguishedStartEdge walk := by
      simp only [walkArcSet, Set.mem_iUnion]
      exact ⟨0, pointSegment⟩
    rcases point_mem_left_arc_cap_endpoints walkContained endEdgeLeft pointArc pointCap with
      pointStart | pointEnd
    · simp [pointStart]
    · exfalso
      have endMem : scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) ∈
          walkArcSegment distinguishedStartEdge walk (0 : Fin (n + 2)) := by
        rwa [← pointEnd]
      have endIndex := (endMidpoint_mem_walkArcSegment_iff walkValid 0).mp endMem
      simp at endIndex
  · intro point pointMem
    have point_eq : point = scaledEdgeMidpoint distinguishedStartEdge := by simpa using pointMem
    subst point
    constructor
    · exact (startMidpoint_mem_walkArcSegment_iff walkValid 0).mpr rfl
    · exact right_mem_segment ℝ _ _


theorem lastWalkArcSegment_inter_leftCap {n width height : ℕ}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeLeft : IsLeftBoundaryEdge width height (walk.endEdge distinguishedStartEdge)) :
    walkArcSegment distinguishedStartEdge walk (Fin.last (n + 1)) ∩
        leftExteriorCap (walk.endEdge distinguishedStartEdge) =
      {scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge)} := by
  apply Set.Subset.antisymm
  · rintro point ⟨pointSegment, pointCap⟩
    have pointArc : point ∈ walkArcSet distinguishedStartEdge walk := by
      simp only [walkArcSet, Set.mem_iUnion]
      exact ⟨Fin.last (n + 1), pointSegment⟩
    rcases point_mem_left_arc_cap_endpoints walkContained endEdgeLeft pointArc pointCap with
      pointStart | pointEnd
    · exfalso
      have startMem : scaledEdgeMidpoint distinguishedStartEdge ∈
          walkArcSegment distinguishedStartEdge walk (Fin.last (n + 1)) := by
        rwa [← pointStart]
      have startIndex := (startMidpoint_mem_walkArcSegment_iff walkValid _).mp startMem
      simp at startIndex
    · simp [pointEnd]
  · intro point pointMem
    have point_eq : point = scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) := by
      simpa using pointMem
    subst point
    constructor
    · exact (endMidpoint_mem_walkArcSegment_iff walkValid _).mpr (by simp)
    · exact left_mem_segment ℝ _ _


theorem internalWalkArcSegment_disjoint_leftCap {n width height : ℕ}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeLeft : IsLeftBoundaryEdge width height (walk.endEdge distinguishedStartEdge))
    (index : Fin (n + 2)) (index_ne_zero : index.1 ≠ 0)
    (index_ne_last : index.1 ≠ n + 1) :
    Disjoint (walkArcSegment distinguishedStartEdge walk index)
      (leftExteriorCap (walk.endEdge distinguishedStartEdge)) := by
  rw [Set.disjoint_left]
  intro point pointSegment pointCap
  have pointArc : point ∈ walkArcSet distinguishedStartEdge walk := by
    simp only [walkArcSet, Set.mem_iUnion]
    exact ⟨index, pointSegment⟩
  rcases point_mem_left_arc_cap_endpoints walkContained endEdgeLeft pointArc pointCap with
    pointStart | pointEnd
  · have startMem : scaledEdgeMidpoint distinguishedStartEdge ∈
        walkArcSegment distinguishedStartEdge walk index := by rwa [← pointStart]
    exact index_ne_zero ((startMidpoint_mem_walkArcSegment_iff walkValid index).mp startMem)
  · have endMem : scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) ∈
        walkArcSegment distinguishedStartEdge walk index := by rwa [← pointEnd]
    exact index_ne_last ((endMidpoint_mem_walkArcSegment_iff walkValid index).mp endMem)


theorem rightInternalCapPoint_injective (width height : ℕ) :
    Function.Injective (rightInternalCapPoint width height) := by
  have corners_ne : upperLeftCarrierCorner width height ≠ lowerLeftCarrierCorner height := by
    intro pointsEqual
    have yEqual := congrArg Prod.snd pointsEqual
    simp only [upperLeftCarrierCorner, lowerLeftCarrierCorner] at yEqual
    have width_nonneg : (0 : ℝ) ≤ width := by positivity
    linarith
  intro left right pointsEqual
  fin_cases left <;> fin_cases right <;> simp_all [rightInternalCapPoint]


theorem topInternalCapPoint_injective (height : ℕ) :
    Function.Injective (topInternalCapPoint height) := by
  intro left right pointsEqual
  fin_cases left
  fin_cases right
  rfl


theorem bottomInternalCapPoint_injective (height : ℕ) :
    Function.Injective (bottomInternalCapPoint height) := by
  intro left right pointsEqual
  fin_cases left
  fin_cases right
  rfl


theorem rightWalkArcPoint_ne_internalCapPoint {n width height : ℕ}
    {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height)
      distinguishedStartEdge walk)
    (endEdgeRight : IsRightBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge))
    (arcIndex : Fin (n + 3)) (capIndex : Fin 2) :
    walkArcPoint distinguishedStartEdge walk arcIndex ≠
      rightInternalCapPoint width height capIndex := by
  intro pointsEqual
  have capArc : rightInternalCapPoint width height capIndex ∈
      walkArcSet distinguishedStartEdge walk := by
    rw [← pointsEqual]
    exact walkArcPoint_mem_walkArcSet distinguishedStartEdge walk arcIndex
  have capCap : rightInternalCapPoint width height capIndex ∈
      rightExteriorCap width height (walk.endEdge distinguishedStartEdge) := by
    fin_cases capIndex
    · exact Or.inl (right_mem_segment ℝ _ _)
    · exact Or.inr (Or.inl (right_mem_segment ℝ _ _))
  have capIntersection : rightInternalCapPoint width height capIndex ∈
      walkArcSet distinguishedStartEdge walk ∩
        rightExteriorCap width height (walk.endEdge distinguishedStartEdge) :=
    ⟨capArc, capCap⟩
  rw [rightBoundaryWalkArcSet_inter_exteriorCap_eq_endpoints
    walkContained endEdgeRight] at capIntersection
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at capIntersection
  fin_cases capIndex <;> simp only [rightInternalCapPoint] at capIntersection
  · rcases capIntersection with capStart | capEnd
    · exact upperLeftCarrierCorner_ne_scaledEdgeMidpoint width height
        distinguishedStartEdge capStart
    · exact upperLeftCarrierCorner_ne_scaledEdgeMidpoint width height
        (walk.endEdge distinguishedStartEdge) capEnd
  · rcases capIntersection with capStart | capEnd
    · exact lowerLeftCarrierCorner_ne_scaledEdgeMidpoint height distinguishedStartEdge capStart
    · exact lowerLeftCarrierCorner_ne_scaledEdgeMidpoint height
        (walk.endEdge distinguishedStartEdge) capEnd


theorem topWalkArcPoint_ne_internalCapPoint {n width height : ℕ}
    {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height)
      distinguishedStartEdge walk)
    (endEdgeTop : IsTopBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge))
    (arcIndex : Fin (n + 3)) (capIndex : Fin 1) :
    walkArcPoint distinguishedStartEdge walk arcIndex ≠
      topInternalCapPoint height capIndex := by
  intro pointsEqual
  have capArc : topInternalCapPoint height capIndex ∈
      walkArcSet distinguishedStartEdge walk := by
    rw [← pointsEqual]
    exact walkArcPoint_mem_walkArcSet distinguishedStartEdge walk arcIndex
  have capCap : topInternalCapPoint height capIndex ∈
      topExteriorCap height (walk.endEdge distinguishedStartEdge) := by
    fin_cases capIndex
    exact Or.inl (right_mem_segment ℝ _ _)
  have capIntersection : topInternalCapPoint height capIndex ∈
      walkArcSet distinguishedStartEdge walk ∩
        topExteriorCap height (walk.endEdge distinguishedStartEdge) :=
    ⟨capArc, capCap⟩
  rw [topBoundaryWalkArcSet_inter_exteriorCap_eq_endpoints
    walkContained endEdgeTop] at capIntersection
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at capIntersection
  fin_cases capIndex
  simp only [topInternalCapPoint] at capIntersection
  rcases capIntersection with capStart | capEnd
  · exact lowerLeftCarrierCorner_ne_scaledEdgeMidpoint height distinguishedStartEdge capStart
  · exact lowerLeftCarrierCorner_ne_scaledEdgeMidpoint height
      (walk.endEdge distinguishedStartEdge) capEnd


theorem bottomWalkArcPoint_ne_internalCapPoint {n width height : ℕ}
    {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height)
      distinguishedStartEdge walk)
    (endEdgeBottom : IsBottomBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge))
    (arcIndex : Fin (n + 3)) (capIndex : Fin 1) :
    walkArcPoint distinguishedStartEdge walk arcIndex ≠
      bottomInternalCapPoint height capIndex := by
  intro pointsEqual
  have capArc : bottomInternalCapPoint height capIndex ∈
      walkArcSet distinguishedStartEdge walk := by
    rw [← pointsEqual]
    exact walkArcPoint_mem_walkArcSet distinguishedStartEdge walk arcIndex
  have capCap : bottomInternalCapPoint height capIndex ∈
      bottomExteriorCap height (walk.endEdge distinguishedStartEdge) := by
    fin_cases capIndex
    exact Or.inl (right_mem_segment ℝ _ _)
  have capIntersection : bottomInternalCapPoint height capIndex ∈
      walkArcSet distinguishedStartEdge walk ∩
        bottomExteriorCap height (walk.endEdge distinguishedStartEdge) :=
    ⟨capArc, capCap⟩
  rw [bottomBoundaryWalkArcSet_inter_exteriorCap_eq_endpoints
    walkContained endEdgeBottom] at capIntersection
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at capIntersection
  fin_cases capIndex
  simp only [bottomInternalCapPoint] at capIntersection
  rcases capIntersection with capStart | capEnd
  · exact lowerRightCarrierCorner_ne_scaledEdgeMidpoint height distinguishedStartEdge capStart
  · exact lowerRightCarrierCorner_ne_scaledEdgeMidpoint height
      (walk.endEdge distinguishedStartEdge) capEnd


theorem leftContourPoint_injective {n : ℕ} {walk : MidEdgeWalkData n}
    (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk) :
    Function.Injective (leftContourPoint walk) := by
  exact walkArcPoint_injective walkValid


theorem rightContourPoint_injective {n width height : ℕ} {walk : MidEdgeWalkData n}
    (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (walkContained : WalkContainedIn (finiteStrip width height)
      distinguishedStartEdge walk)
    (endEdgeRight : IsRightBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge)) :
    Function.Injective (rightContourPoint width height walk) := by
  rw [rightContourPoint, Fin.append_injective_iff]
  exact ⟨walkArcPoint_injective walkValid, rightInternalCapPoint_injective width height,
    rightWalkArcPoint_ne_internalCapPoint walkContained endEdgeRight⟩


theorem topContourPoint_injective {n width height : ℕ} {walk : MidEdgeWalkData n}
    (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (walkContained : WalkContainedIn (finiteStrip width height)
      distinguishedStartEdge walk)
    (endEdgeTop : IsTopBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge)) :
    Function.Injective (topContourPoint height walk) := by
  rw [topContourPoint, Fin.append_injective_iff]
  exact ⟨walkArcPoint_injective walkValid, topInternalCapPoint_injective height,
    topWalkArcPoint_ne_internalCapPoint walkContained endEdgeTop⟩


theorem bottomContourPoint_injective {n width height : ℕ} {walk : MidEdgeWalkData n}
    (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (walkContained : WalkContainedIn (finiteStrip width height)
      distinguishedStartEdge walk)
    (endEdgeBottom : IsBottomBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge)) :
    Function.Injective (bottomContourPoint height walk) := by
  rw [bottomContourPoint, Fin.append_injective_iff]
  exact ⟨walkArcPoint_injective walkValid, bottomInternalCapPoint_injective height,
    bottomWalkArcPoint_ne_internalCapPoint walkContained endEdgeBottom⟩

theorem leftContour_cyclicSegmentSimple {n width height : ℕ}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeLeft : IsLeftBoundaryEdge width height (walk.endEdge distinguishedStartEdge)) :
    @CyclicSegmentSimple (n + 2) (leftContourPoint walk) := by
  constructor
  · exact leftContourPoint_injective walkValid
  intro left right indices_ne
  by_cases left_last : left.1 = n + 2
  · have left_eq : left = Fin.last (n + 2) := Fin.ext (by simpa using left_last)
    rw [left_eq, cyclicSucc_last]
    have right_ne_last : right.1 ≠ n + 2 := by
      intro right_last
      apply indices_ne
      apply Fin.ext
      omega
    have right_lt : right.1 < n + 2 := by omega
    split <;> rename_i wraps
    · have right_zero : right = 0 := by simpa using wraps.symm
      subst right
      rw [leftCyclicSegment_last_eq_cap,
        leftCyclicSegment_eq_walkArcSegment _ _ (by omega), Set.inter_comm]
      simpa [leftContourPoint, walkArcPoint_zero] using
        firstWalkArcSegment_inter_leftCap walkValid walkContained endEdgeLeft
    · rw [cyclicSucc_eq_next right_lt]
      split <;> rename_i right_before_last
      · have right_value : right.1 = n + 1 := by
          have values_eq := congrArg Fin.val right_before_last
          change right.1 + 1 = n + 2 at values_eq
          omega
        rw [leftCyclicSegment_last_eq_cap,
          leftCyclicSegment_eq_walkArcSegment _ _ right_lt, Set.inter_comm]
        have right_index_eq : (⟨right.1, right_lt⟩ : Fin (n + 2)) = Fin.last (n + 1) :=
          Fin.ext (by simp [right_value])
        rw [right_index_eq]
        simpa [leftContourPoint, walkArcPoint_last] using
          lastWalkArcSegment_inter_leftCap walkValid walkContained endEdgeLeft
      · rw [leftCyclicSegment_last_eq_cap,
          leftCyclicSegment_eq_walkArcSegment _ _ right_lt]
        rw [disjoint_comm]
        apply internalWalkArcSegment_disjoint_leftCap walkValid walkContained endEdgeLeft
        · intro right_zero
          apply wraps
          apply Fin.ext
          exact right_zero.symm
        · intro right_last
          apply right_before_last
          apply Fin.ext
          simp
          omega
  · have left_lt : left.1 < n + 2 := by omega
    by_cases right_last : right.1 = n + 2
    · have right_eq : right = Fin.last (n + 2) := Fin.ext (by simpa using right_last)
      rw [cyclicSucc_eq_next left_lt]
      split <;> rename_i left_before_last
      · have left_value : left.1 = n + 1 := by
          have values_eq := congrArg Fin.val left_before_last
          change left.1 + 1 = right.1 at values_eq
          omega
        rw [right_eq, leftCyclicSegment_eq_walkArcSegment _ _ left_lt,
          leftCyclicSegment_last_eq_cap]
        have left_index_eq : (⟨left.1, left_lt⟩ : Fin (n + 2)) = Fin.last (n + 1) :=
          Fin.ext (by simp [left_value])
        rw [left_index_eq]
        simpa [leftContourPoint, walkArcPoint_last] using
          lastWalkArcSegment_inter_leftCap walkValid walkContained endEdgeLeft
      · rw [right_eq, cyclicSucc_last]
        split <;> rename_i wraps
        · have left_zero : left = 0 := by simpa using wraps.symm
          subst left
          rw [leftCyclicSegment_eq_walkArcSegment _ _ (by omega),
            leftCyclicSegment_last_eq_cap]
          simpa [leftContourPoint, walkArcPoint_zero] using
            firstWalkArcSegment_inter_leftCap walkValid walkContained endEdgeLeft
        · rw [leftCyclicSegment_eq_walkArcSegment _ _ left_lt,
            leftCyclicSegment_last_eq_cap]
          apply internalWalkArcSegment_disjoint_leftCap walkValid walkContained endEdgeLeft
          · intro left_zero
            apply wraps
            apply Fin.ext
            exact left_zero.symm
          · intro left_last_value
            apply left_before_last
            apply Fin.ext
            have left_value : left.1 = n + 1 := by simpa using left_last_value
            change left.1 + 1 = right.1
            omega
    · have right_lt : right.1 < n + 2 := by omega
      rw [cyclicSucc_eq_next left_lt, cyclicSucc_eq_next right_lt]
      split <;> rename_i left_next
      · rw [leftCyclicSegment_eq_walkArcSegment _ _ left_lt,
          leftCyclicSegment_eq_walkArcSegment _ _ right_lt]
        have adjacent_values : left.1 + 1 = right.1 := by
          have values_eq := congrArg Fin.val left_next
          simpa using values_eq
        let shared : Fin (n + 1) := ⟨left.1, by omega⟩
        have left_index_eq : (⟨left.1, left_lt⟩ : Fin (n + 2)) = shared.castSucc :=
          Fin.ext rfl
        have right_index_eq : (⟨right.1, right_lt⟩ : Fin (n + 2)) = shared.succ := by
          apply Fin.ext
          dsimp [shared]
          omega
        have right_point_eq : right = shared.castSucc.succ := by
          apply Fin.ext
          dsimp [shared]
          omega
        rw [left_index_eq, right_index_eq, right_point_eq]
        exact walkArcAdjacentSegments_intersection walkValid shared
      · split <;> rename_i right_next
        · rw [leftCyclicSegment_eq_walkArcSegment _ _ left_lt,
            leftCyclicSegment_eq_walkArcSegment _ _ right_lt, Set.inter_comm]
          have adjacent_values : right.1 + 1 = left.1 := by
            have values_eq := congrArg Fin.val right_next
            simpa using values_eq
          let shared : Fin (n + 1) := ⟨right.1, by omega⟩
          have right_index_eq : (⟨right.1, right_lt⟩ : Fin (n + 2)) = shared.castSucc :=
            Fin.ext rfl
          have left_index_eq : (⟨left.1, left_lt⟩ : Fin (n + 2)) = shared.succ := by
            apply Fin.ext
            dsimp [shared]
            omega
          have left_point_eq : left = shared.castSucc.succ := by
            apply Fin.ext
            dsimp [shared]
            omega
          rw [left_index_eq, right_index_eq, left_point_eq]
          exact walkArcAdjacentSegments_intersection walkValid shared
        · rw [leftCyclicSegment_eq_walkArcSegment _ _ left_lt,
            leftCyclicSegment_eq_walkArcSegment _ _ right_lt]
          apply walkArcSegments_disjoint_of_separated walkValid
          have values_ne : left.1 ≠ right.1 := by
            intro values_eq
            exact indices_ne (Fin.ext values_eq)
          have not_left_adjacent : left.1 + 1 ≠ right.1 := by
            intro values_eq
            apply left_next
            apply Fin.ext
            simp
            omega
          have not_right_adjacent : right.1 + 1 ≠ left.1 := by
            intro values_eq
            apply right_next
            apply Fin.ext
            simp
            omega
          change left.1 + 1 < right.1 ∨ right.1 + 1 < left.1
          omega


def leftContourHeadingCode {n : ℕ} (walk : MidEdgeWalkData n) (capCode : Fin 12)
    (index : Fin (n + 3)) : Fin 12 :=
  if index_lt : index.1 < n + 2 then
    walkArcSegmentHeadingCode distinguishedStartEdge walk ⟨index.1, index_lt⟩
  else capCode


theorem leftContour_heading_realized {n : ℕ} (walk : MidEdgeWalkData n)
    (capCode : Fin 12)
    (capHeading : SegmentHasHeading
      (scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge))
      (scaledEdgeMidpoint distinguishedStartEdge) capCode)
    (index : Fin (n + 3)) :
    SegmentHasHeading (leftContourPoint walk index)
      (leftContourPoint walk (cyclicSucc index))
      (leftContourHeadingCode walk capCode index) := by
  by_cases index_lt : index.1 < n + 2
  · have succ_eq : cyclicSucc index =
        (⟨index.1 + 1, by omega⟩ : Fin (n + 3)) := cyclicSucc_eq_next index_lt
    rw [succ_eq]
    change ∃ scale : ℝ, 0 < scale ∧
      walkArcPoint distinguishedStartEdge walk ⟨index.1 + 1, by omega⟩ -
          walkArcPoint distinguishedStartEdge walk index =
        scale • headingVector (leftContourHeadingCode walk capCode index)
    have realized := walkArcSegment_heading_realized distinguishedStartEdge walk
      (⟨index.1, index_lt⟩ : Fin (n + 2))
    simpa [leftContourHeadingCode, index_lt] using realized
  · have index_last : index.1 = n + 2 := by omega
    have index_eq : index = Fin.last (n + 2) := Fin.ext (by simpa using index_last)
    subst index
    rw [cyclicSucc_last]
    simpa [leftContourPoint, leftContourHeadingCode, walkArcPoint_zero,
      walkArcPoint_last] using capHeading

def cross (left right : ℝ × ℝ) : ℝ := left.1 * right.2 - left.2 * right.1


def StrictlySupported {size : ℕ} (points : Fin (size + 1) → ℝ × ℝ)
    (support : Fin (size + 1)) (orientation : ℝ) : Prop :=
  ∀ index, index ≠ support → index ≠ cyclicSucc support →
    0 < orientation * cross
      (points (cyclicSucc support) - points support)
      (points index - points support)


theorem leftContour_strictlySupported_above {n width height : ℕ}
    {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeLeft : IsLeftBoundaryEdge width height (walk.endEdge distinguishedStartEdge))
    (capHeading : SegmentHasHeading
      (scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge))
      (scaledEdgeMidpoint distinguishedStartEdge) 9) :
    @StrictlySupported (n + 2) (leftContourPoint walk) (Fin.last (n + 2)) 1 := by
  intro index index_ne_support index_ne_start
  have index_ne_zero : index.1 ≠ 0 := by
    intro index_zero
    apply index_ne_start
    rw [cyclicSucc_last]
    exact Fin.ext index_zero
  have index_ne_last : index.1 ≠ n + 2 := by
    intro index_last
    apply index_ne_support
    exact Fin.ext (by simpa using index_last)
  have interior := distinguishedWalkArcPoint_mem_midEdgeStripInterior_of_internal
    walkContained index_ne_zero index_ne_last
  have endSum := leftBoundaryMidpoint_on_lowerFacet endEdgeLeft
  obtain ⟨scale, scale_pos, capDisplacement⟩ := capHeading
  simp only [leftContourPoint, cyclicSucc_last, walkArcPoint_zero, walkArcPoint_last]
  rw [capDisplacement]
  norm_num [cross, headingVector]
  have pointSum : 1 < (walkArcPoint distinguishedStartEdge walk index).1 +
      (walkArcPoint distinguishedStartEdge walk index).2 := interior.2.2.1
  have endSum' :
      (scaledEdgeMidpoint (walk.endEdge (⟨0, 0, 0⟩ : HoneycombEdge))).1 +
        (scaledEdgeMidpoint (walk.endEdge (⟨0, 0, 0⟩ : HoneycombEdge))).2 = 1 := by
    simpa [distinguishedStartEdge, originEdge, origin] using endSum
  have pointSum' : 1 <
      (walkArcPoint (⟨0, 0, 0⟩ : HoneycombEdge) walk index).1 +
        (walkArcPoint (⟨0, 0, 0⟩ : HoneycombEdge) walk index).2 := by
    simpa [distinguishedStartEdge, originEdge, origin] using pointSum
  nlinarith


theorem leftContour_strictlySupported_below {n width height : ℕ}
    {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeLeft : IsLeftBoundaryEdge width height (walk.endEdge distinguishedStartEdge))
    (capHeading : SegmentHasHeading
      (scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge))
      (scaledEdgeMidpoint distinguishedStartEdge) 3) :
    @StrictlySupported (n + 2) (leftContourPoint walk) (Fin.last (n + 2)) (-1) := by
  intro index index_ne_support index_ne_start
  have index_ne_zero : index.1 ≠ 0 := by
    intro index_zero
    apply index_ne_start
    rw [cyclicSucc_last]
    exact Fin.ext index_zero
  have index_ne_last : index.1 ≠ n + 2 := by
    intro index_last
    apply index_ne_support
    exact Fin.ext (by simpa using index_last)
  have interior := distinguishedWalkArcPoint_mem_midEdgeStripInterior_of_internal
    walkContained index_ne_zero index_ne_last
  have endSum := leftBoundaryMidpoint_on_lowerFacet endEdgeLeft
  obtain ⟨scale, scale_pos, capDisplacement⟩ := capHeading
  simp only [leftContourPoint, cyclicSucc_last, walkArcPoint_zero, walkArcPoint_last]
  rw [capDisplacement]
  norm_num [cross, headingVector]
  have pointSum : 1 < (walkArcPoint distinguishedStartEdge walk index).1 +
      (walkArcPoint distinguishedStartEdge walk index).2 := interior.2.2.1
  have endSum' :
      (scaledEdgeMidpoint (walk.endEdge (⟨0, 0, 0⟩ : HoneycombEdge))).1 +
        (scaledEdgeMidpoint (walk.endEdge (⟨0, 0, 0⟩ : HoneycombEdge))).2 = 1 := by
    simpa [distinguishedStartEdge, originEdge, origin] using endSum
  have pointSum' : 1 <
      (walkArcPoint (⟨0, 0, 0⟩ : HoneycombEdge) walk index).1 +
        (walkArcPoint (⟨0, 0, 0⟩ : HoneycombEdge) walk index).2 := by
    simpa [distinguishedStartEdge, originEdge, origin] using pointSum
  nlinarith


def headingVectorInt (code : Fin 12) : ℤ × ℤ :=
  match code.1 with
  | 0 => (1, 1)
  | 1 => (0, 1)
  | 2 => (-1, 2)
  | 3 => (-1, 1)
  | 4 => (-2, 1)
  | 5 => (-1, 0)
  | 6 => (-1, -1)
  | 7 => (0, -1)
  | 8 => (1, -2)
  | 9 => (1, -1)
  | 10 => (2, -1)
  | _ => (1, 0)


def headingCross (left right : Fin 12) : ℤ :=
  (headingVectorInt left).1 * (headingVectorInt right).2 -
    (headingVectorInt left).2 * (headingVectorInt right).1


theorem headingVector_eq_intCast (code : Fin 12) :
    headingVector code = (((headingVectorInt code).1 : ℝ), ((headingVectorInt code).2 : ℝ)) := by
  fin_cases code <;> norm_num [headingVector, headingVectorInt]


theorem cross_headingVector (left right : Fin 12) :
    cross (headingVector left) (headingVector right) = (headingCross left right : ℝ) := by
  rw [headingVector_eq_intCast, headingVector_eq_intCast]
  simp [cross, headingCross]


theorem headingTurn_sum_of_positive_crosses :
    ∀ first second third : Fin 12,
      0 < headingCross first second →
      0 < headingCross second third →
      0 < headingCross third first →
      headingTurn first second + headingTurn second third + headingTurn third first = 12 := by
  decide


theorem headingTurn_sum_of_negative_crosses :
    ∀ first second third : Fin 12,
      headingCross first second < 0 →
      headingCross second third < 0 →
      headingCross third first < 0 →
      headingTurn first second + headingTurn second third + headingTurn third first = -12 := by
  decide


theorem supported_triangle_headingTurn
    (first second third : Fin 12) (firstScale secondScale thirdScale : ℝ)
    (first_pos : 0 < firstScale) (second_pos : 0 < secondScale)
    (third_pos : 0 < thirdScale) (orientation : ℤ)
    (orientation_cases : orientation = 1 ∨ orientation = -1)
    (closure : firstScale • headingVector first + secondScale • headingVector second +
      thirdScale • headingVector third = 0)
    (support : 0 < (orientation : ℝ) *
      cross (firstScale • headingVector first) (-thirdScale • headingVector third)) :
    headingTurn first second + headingTurn second third + headingTurn third first =
      12 * orientation := by
  have firstThird_pos : 0 < firstScale * thirdScale := mul_pos first_pos third_pos
  have firstSecond_pos : 0 < firstScale * secondScale := mul_pos first_pos second_pos
  have secondThird_pos : 0 < secondScale * thirdScale := mul_pos second_pos third_pos
  have firstCross : secondScale * cross (headingVector first) (headingVector second) =
      thirdScale * cross (headingVector third) (headingVector first) := by
    have crossClosure := congrArg (cross (headingVector first)) closure
    simp [cross] at crossClosure
    simp only [cross] at ⊢
    ring_nf at crossClosure ⊢
    linarith
  have secondCross : thirdScale * cross (headingVector second) (headingVector third) =
      firstScale * cross (headingVector first) (headingVector second) := by
    have crossClosure := congrArg (cross (headingVector second)) closure
    simp [cross] at crossClosure
    simp only [cross] at ⊢
    ring_nf at crossClosure ⊢
    linarith
  rcases orientation_cases with rfl | rfl
  · have support_pos : 0 < (firstScale * thirdScale) *
        cross (headingVector third) (headingVector first) := by
      simp [cross] at support ⊢
      ring_nf at support ⊢
      nlinarith [support]
    have thirdFirst_pos : 0 < cross (headingVector third) (headingVector first) :=
      pos_of_mul_pos_right support_pos firstThird_pos.le
    have firstSecondProduct_pos : 0 < secondScale *
        cross (headingVector first) (headingVector second) := by
      rw [firstCross]
      exact mul_pos third_pos thirdFirst_pos
    have firstSecondCross_pos : 0 < cross (headingVector first) (headingVector second) :=
      pos_of_mul_pos_right firstSecondProduct_pos second_pos.le
    have secondThirdProduct_pos : 0 < thirdScale *
        cross (headingVector second) (headingVector third) := by
      rw [secondCross]
      exact mul_pos first_pos firstSecondCross_pos
    have secondThirdCross_pos : 0 < cross (headingVector second) (headingVector third) :=
      pos_of_mul_pos_right secondThirdProduct_pos third_pos.le
    apply headingTurn_sum_of_positive_crosses
    · exact_mod_cast (cross_headingVector first second ▸ firstSecondCross_pos)
    · exact_mod_cast (cross_headingVector second third ▸ secondThirdCross_pos)
    · exact_mod_cast (cross_headingVector third first ▸ thirdFirst_pos)
  · have support_pos : 0 < (firstScale * thirdScale) *
        (-cross (headingVector third) (headingVector first)) := by
      simp [cross] at support ⊢
      ring_nf at support ⊢
      nlinarith [support]
    have thirdFirst_neg : cross (headingVector third) (headingVector first) < 0 := by
      have neg_pos : 0 < -cross (headingVector third) (headingVector first) :=
        pos_of_mul_pos_right support_pos firstThird_pos.le
      linarith
    have firstSecondProduct_neg : secondScale *
        cross (headingVector first) (headingVector second) < 0 := by
      rw [firstCross]
      exact mul_neg_of_pos_of_neg third_pos thirdFirst_neg
    have firstSecondCross_neg : cross (headingVector first) (headingVector second) < 0 :=
      (mul_neg_iff.mp firstSecondProduct_neg).resolve_right
        (not_and_of_not_left _ (not_lt_of_ge second_pos.le)) |>.2
    have secondThirdProduct_neg : thirdScale *
        cross (headingVector second) (headingVector third) < 0 := by
      rw [secondCross]
      exact mul_neg_of_pos_of_neg first_pos firstSecondCross_neg
    have secondThirdCross_neg : cross (headingVector second) (headingVector third) < 0 :=
      (mul_neg_iff.mp secondThirdProduct_neg).resolve_right
        (not_and_of_not_left _ (not_lt_of_ge third_pos.le)) |>.2
    apply headingTurn_sum_of_negative_crosses
    · exact_mod_cast (cross_headingVector first second ▸ firstSecondCross_neg)
    · exact_mod_cast (cross_headingVector second third ▸ secondThirdCross_neg)
    · exact_mod_cast (cross_headingVector third first ▸ thirdFirst_neg)


private theorem point_mem_arc_cap_endpoints {n : ℕ} {walk : MidEdgeWalkData n}
    {cap : Set (ℝ × ℝ)}
    (endpointSubset : walkArcSet distinguishedStartEdge walk ∩ cap ⊆
      {scaledEdgeMidpoint distinguishedStartEdge,
        scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge)})
    {point : ℝ × ℝ} (pointArc : point ∈ walkArcSet distinguishedStartEdge walk)
    (pointCap : point ∈ cap) :
    point = scaledEdgeMidpoint distinguishedStartEdge ∨
      point = scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) := by
  have pointIntersection : point ∈ walkArcSet distinguishedStartEdge walk ∩ cap :=
    ⟨pointArc, pointCap⟩
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
    endpointSubset pointIntersection


theorem firstWalkArcSegment_inter_cap {n : ℕ} {walk : MidEdgeWalkData n}
    (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    {cap : Set (ℝ × ℝ)}
    (endpointSubset : walkArcSet distinguishedStartEdge walk ∩ cap ⊆
      {scaledEdgeMidpoint distinguishedStartEdge,
        scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge)})
    (startMem : scaledEdgeMidpoint distinguishedStartEdge ∈ cap) :
    walkArcSegment distinguishedStartEdge walk (0 : Fin (n + 2)) ∩ cap =
      {scaledEdgeMidpoint distinguishedStartEdge} := by
  apply Set.Subset.antisymm
  · rintro point ⟨pointSegment, pointCap⟩
    have pointArc : point ∈ walkArcSet distinguishedStartEdge walk := by
      simp only [walkArcSet, Set.mem_iUnion]
      exact ⟨0, pointSegment⟩
    rcases point_mem_arc_cap_endpoints endpointSubset pointArc pointCap with
      pointStart | pointEnd
    · simp [pointStart]
    · exfalso
      have endMem : scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) ∈
          walkArcSegment distinguishedStartEdge walk (0 : Fin (n + 2)) := by
        rwa [← pointEnd]
      have endIndex := (endMidpoint_mem_walkArcSegment_iff walkValid 0).mp endMem
      simp at endIndex
  · intro point pointMem
    have point_eq : point = scaledEdgeMidpoint distinguishedStartEdge := by simpa using pointMem
    subst point
    exact ⟨(startMidpoint_mem_walkArcSegment_iff walkValid 0).mpr rfl, startMem⟩


theorem lastWalkArcSegment_inter_cap {n : ℕ} {walk : MidEdgeWalkData n}
    (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    {cap : Set (ℝ × ℝ)}
    (endpointSubset : walkArcSet distinguishedStartEdge walk ∩ cap ⊆
      {scaledEdgeMidpoint distinguishedStartEdge,
        scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge)})
    (endMem : scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) ∈ cap) :
    walkArcSegment distinguishedStartEdge walk (Fin.last (n + 1)) ∩ cap =
      {scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge)} := by
  apply Set.Subset.antisymm
  · rintro point ⟨pointSegment, pointCap⟩
    have pointArc : point ∈ walkArcSet distinguishedStartEdge walk := by
      simp only [walkArcSet, Set.mem_iUnion]
      exact ⟨Fin.last (n + 1), pointSegment⟩
    rcases point_mem_arc_cap_endpoints endpointSubset pointArc pointCap with
      pointStart | pointEnd
    · exfalso
      have startMem : scaledEdgeMidpoint distinguishedStartEdge ∈
          walkArcSegment distinguishedStartEdge walk (Fin.last (n + 1)) := by
        rwa [← pointStart]
      have startIndex := (startMidpoint_mem_walkArcSegment_iff walkValid _).mp startMem
      simp at startIndex
    · simp [pointEnd]
  · intro point pointMem
    have point_eq : point = scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) := by
      simpa using pointMem
    subst point
    exact ⟨(endMidpoint_mem_walkArcSegment_iff walkValid _).mpr (by simp), endMem⟩


theorem internalWalkArcSegment_disjoint_cap {n : ℕ} {walk : MidEdgeWalkData n}
    (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    {cap : Set (ℝ × ℝ)}
    (endpointSubset : walkArcSet distinguishedStartEdge walk ∩ cap ⊆
      {scaledEdgeMidpoint distinguishedStartEdge,
        scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge)})
    (index : Fin (n + 2)) (index_ne_zero : index.1 ≠ 0)
    (index_ne_last : index.1 ≠ n + 1) :
    Disjoint (walkArcSegment distinguishedStartEdge walk index) cap := by
  rw [Set.disjoint_left]
  intro point pointSegment pointCap
  have pointArc : point ∈ walkArcSet distinguishedStartEdge walk := by
    simp only [walkArcSet, Set.mem_iUnion]
    exact ⟨index, pointSegment⟩
  rcases point_mem_arc_cap_endpoints endpointSubset pointArc pointCap with
    pointStart | pointEnd
  · have startMem : scaledEdgeMidpoint distinguishedStartEdge ∈
        walkArcSegment distinguishedStartEdge walk index := by rwa [← pointStart]
    exact index_ne_zero ((startMidpoint_mem_walkArcSegment_iff walkValid index).mp startMem)
  · have endMem : scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) ∈
        walkArcSegment distinguishedStartEdge walk index := by rwa [← pointEnd]
    exact index_ne_last ((endMidpoint_mem_walkArcSegment_iff walkValid index).mp endMem)


theorem cyclicSegmentSimple_of_two_cap {n : ℕ} {walk : MidEdgeWalkData n}
    {points : Fin (n + 4) → ℝ × ℝ}
    (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (pointsInjective : Function.Injective points)
    (walkPoint : ∀ (index : Fin (n + 4)) (index_lt : index.1 < n + 3),
      points index = walkArcPoint distinguishedStartEdge walk ⟨index.1, index_lt⟩)
    (walkSegment : ∀ (index : Fin (n + 4)) (index_lt : index.1 < n + 2),
      cyclicSegment points index =
        walkArcSegment distinguishedStartEdge walk ⟨index.1, index_lt⟩)
    (capAdjacent :
      cyclicSegment points (⟨n + 2, by omega⟩ : Fin (n + 4)) ∩
          cyclicSegment points (Fin.last (n + 3)) = {points (Fin.last (n + 3))})
    (endSeam :
      cyclicSegment points (⟨n + 1, by omega⟩ : Fin (n + 4)) ∩
          cyclicSegment points ⟨n + 2, by omega⟩ = {points ⟨n + 2, by omega⟩})
    (startSeam :
      cyclicSegment points (Fin.last (n + 3)) ∩ cyclicSegment points 0 = {points 0})
    (internalCapFirst : ∀ index : Fin (n + 4), index.1 < n + 2 →
      index.1 ≠ n + 1 →
      Disjoint (cyclicSegment points index)
        (cyclicSegment points (⟨n + 2, by omega⟩ : Fin (n + 4))))
    (internalCapLast : ∀ index : Fin (n + 4), index.1 < n + 2 →
      index.1 ≠ 0 →
      Disjoint (cyclicSegment points index) (cyclicSegment points (Fin.last (n + 3)))) :
    CyclicSegmentSimple points := by
  constructor
  · exact pointsInjective
  intro left right indices_ne
  by_cases leftWalk : left.1 < n + 2
  · by_cases rightWalk : right.1 < n + 2
    · rw [cyclicSucc_eq_next (by omega), cyclicSucc_eq_next (by omega)]
      split <;> rename_i left_next
      · rw [walkSegment left leftWalk, walkSegment right rightWalk]
        have adjacent_values : left.1 + 1 = right.1 := by
          have values_eq := congrArg Fin.val left_next
          simpa using values_eq
        let shared : Fin (n + 1) := ⟨left.1, by omega⟩
        have left_index_eq : (⟨left.1, leftWalk⟩ : Fin (n + 2)) = shared.castSucc :=
          Fin.ext rfl
        have right_index_eq : (⟨right.1, rightWalk⟩ : Fin (n + 2)) = shared.succ := by
          apply Fin.ext
          dsimp [shared]
          omega
        have right_point_eq : points right =
            walkArcPoint distinguishedStartEdge walk shared.castSucc.succ := by
          rw [walkPoint right (by omega)]
          congr 1
          apply Fin.ext
          exact adjacent_values.symm
        rw [left_index_eq, right_index_eq, right_point_eq]
        exact walkArcAdjacentSegments_intersection walkValid shared
      · split <;> rename_i right_next
        · rw [walkSegment left leftWalk, walkSegment right rightWalk, Set.inter_comm]
          have adjacent_values : right.1 + 1 = left.1 := by
            have values_eq := congrArg Fin.val right_next
            simpa using values_eq
          let shared : Fin (n + 1) := ⟨right.1, by omega⟩
          have right_index_eq : (⟨right.1, rightWalk⟩ : Fin (n + 2)) = shared.castSucc :=
            Fin.ext rfl
          have left_index_eq : (⟨left.1, leftWalk⟩ : Fin (n + 2)) = shared.succ := by
            apply Fin.ext
            dsimp [shared]
            omega
          have left_point_eq : points left =
              walkArcPoint distinguishedStartEdge walk shared.castSucc.succ := by
            rw [walkPoint left (by omega)]
            congr 1
            apply Fin.ext
            exact adjacent_values.symm
          rw [left_index_eq, right_index_eq, left_point_eq]
          exact walkArcAdjacentSegments_intersection walkValid shared
        · rw [walkSegment left leftWalk, walkSegment right rightWalk]
          apply walkArcSegments_disjoint_of_separated walkValid
          have values_ne : left.1 ≠ right.1 := by
            intro values_eq
            exact indices_ne (Fin.ext values_eq)
          have not_left_adjacent : left.1 + 1 ≠ right.1 := by
            intro values_eq
            apply left_next
            apply Fin.ext
            simp
            omega
          have not_right_adjacent : right.1 + 1 ≠ left.1 := by
            intro values_eq
            apply right_next
            apply Fin.ext
            simp
            omega
          change left.1 + 1 < right.1 ∨ right.1 + 1 < left.1
          omega
    · have right_cases : right.1 = n + 2 ∨ right.1 = n + 3 := by omega
      rcases right_cases with right_first | right_last
      · have right_eq : right = (⟨n + 2, by omega⟩ : Fin (n + 4)) := Fin.ext right_first
        simp only [right_eq]
        rw [cyclicSucc_eq_next (by omega)]
        split <;> rename_i left_next
        · have left_value : left.1 = n + 1 := by
            have values_eq := congrArg Fin.val left_next
            simp at values_eq
            omega
          have left_eq : left = (⟨n + 1, by omega⟩ : Fin (n + 4)) := Fin.ext left_value
          simp only [left_eq]
          exact endSeam
        · rw [cyclicSucc_eq_next (show n + 2 < n + 3 by omega)]
          split <;> rename_i impossible
          · exfalso
            apply left_next
            apply Fin.ext
            have values_eq := congrArg Fin.val impossible
            simp at values_eq
            omega
          · apply internalCapFirst left leftWalk
            intro left_last
            apply left_next
            apply Fin.ext
            simp
            omega
      · have right_eq : right = Fin.last (n + 3) := Fin.ext (by simpa using right_last)
        cases right_eq
        rw [cyclicSucc_eq_next (by omega)]
        split <;> rename_i impossible
        · exfalso
          have values_eq := congrArg Fin.val impossible
          simp at values_eq
          omega
        · rw [cyclicSucc_last]
          split <;> rename_i wraps
          · have left_zero : left = 0 := by simpa using wraps.symm
            subst left
            simpa [Set.inter_comm] using startSeam
          · apply internalCapLast left leftWalk
            intro left_zero
            apply wraps
            apply Fin.ext
            exact left_zero.symm
  · have left_cases : left.1 = n + 2 ∨ left.1 = n + 3 := by omega
    rcases left_cases with left_first | left_last
    · have left_eq : left = (⟨n + 2, by omega⟩ : Fin (n + 4)) := Fin.ext left_first
      simp only [left_eq]
      by_cases rightWalk : right.1 < n + 2
      · rw [cyclicSucc_eq_next (show n + 2 < n + 3 by omega)]
        split <;> rename_i impossible
        · exfalso
          have values_eq := congrArg Fin.val impossible
          simp at values_eq
          omega
        · rw [cyclicSucc_eq_next (by omega)]
          split <;> rename_i right_next
          · have right_value : right.1 = n + 1 := by
              have values_eq := congrArg Fin.val right_next
              simp at values_eq
              omega
            have right_eq : right = (⟨n + 1, by omega⟩ : Fin (n + 4)) := Fin.ext right_value
            simp only [right_eq]
            rw [Set.inter_comm]
            exact endSeam
          · rw [disjoint_comm]
            apply internalCapFirst right rightWalk
            intro right_last
            apply right_next
            apply Fin.ext
            simp
            omega
      · have right_value : right.1 = n + 3 := by omega
        have right_eq : right = Fin.last (n + 3) := Fin.ext (by simpa using right_value)
        cases right_eq
        rw [cyclicSucc_eq_next (show n + 2 < n + 3 by omega)]
        split
        · exact capAdjacent
        · rename_i false_next
          exfalso
          apply false_next
          apply Fin.ext
          simp
    · have left_eq : left = Fin.last (n + 3) := Fin.ext (by simpa using left_last)
      cases left_eq
      by_cases rightWalk : right.1 < n + 2
      · rw [cyclicSucc_last]
        split <;> rename_i wraps
        · have right_zero : right = 0 := by simpa using wraps.symm
          subst right
          exact startSeam
        · rw [cyclicSucc_eq_next (by omega)]
          split <;> rename_i impossible
          · exfalso
            have values_eq := congrArg Fin.val impossible
            simp at values_eq
            omega
          · rw [disjoint_comm]
            apply internalCapLast right rightWalk
            intro right_zero
            apply wraps
            apply Fin.ext
            exact right_zero.symm
      · have right_value : right.1 = n + 2 := by omega
        have right_eq : right = (⟨n + 2, by omega⟩ : Fin (n + 4)) := Fin.ext right_value
        simp only [right_eq]
        rw [cyclicSucc_last]
        split <;> rename_i impossible
        · exfalso
          have values_eq := congrArg Fin.val impossible
          simp at values_eq
        · rw [cyclicSucc_eq_next (show n + 2 < n + 3 by omega)]
          split
          · simpa [Set.inter_comm] using capAdjacent
          · rename_i false_next
            exfalso
            apply false_next
            apply Fin.ext
            simp



theorem cyclicSegmentSimple_of_three_cap {n : ℕ} {walk : MidEdgeWalkData n}
    {points : Fin (n + 5) → ℝ × ℝ}
    (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (pointsInjective : Function.Injective points)
    (walkPoint : ∀ (index : Fin (n + 5)) (index_lt : index.1 < n + 3),
      points index = walkArcPoint distinguishedStartEdge walk ⟨index.1, index_lt⟩)
    (walkSegment : ∀ (index : Fin (n + 5)) (index_lt : index.1 < n + 2),
      cyclicSegment points index =
        walkArcSegment distinguishedStartEdge walk ⟨index.1, index_lt⟩)
    (capFirstMiddle :
      cyclicSegment points (⟨n + 2, by omega⟩ : Fin (n + 5)) ∩
          cyclicSegment points ⟨n + 3, by omega⟩ = {points ⟨n + 3, by omega⟩})
    (capMiddleLast :
      cyclicSegment points (⟨n + 3, by omega⟩ : Fin (n + 5)) ∩
          cyclicSegment points (Fin.last (n + 4)) = {points (Fin.last (n + 4))})
    (capFirstLast : Disjoint
      (cyclicSegment points (⟨n + 2, by omega⟩ : Fin (n + 5)))
      (cyclicSegment points (Fin.last (n + 4))))
    (endSeam :
      cyclicSegment points (⟨n + 1, by omega⟩ : Fin (n + 5)) ∩
          cyclicSegment points ⟨n + 2, by omega⟩ = {points ⟨n + 2, by omega⟩})
    (startSeam :
      cyclicSegment points (Fin.last (n + 4)) ∩ cyclicSegment points 0 = {points 0})
    (internalCapFirst : ∀ index : Fin (n + 5), index.1 < n + 2 →
      index.1 ≠ n + 1 →
      Disjoint (cyclicSegment points index)
        (cyclicSegment points (⟨n + 2, by omega⟩ : Fin (n + 5))))
    (internalCapMiddle : ∀ index : Fin (n + 5), index.1 < n + 2 →
      Disjoint (cyclicSegment points index)
        (cyclicSegment points (⟨n + 3, by omega⟩ : Fin (n + 5))))
    (internalCapLast : ∀ index : Fin (n + 5), index.1 < n + 2 →
      index.1 ≠ 0 →
      Disjoint (cyclicSegment points index) (cyclicSegment points (Fin.last (n + 4)))) :
    CyclicSegmentSimple points := by
  have succFirst : cyclicSucc (⟨n + 2, by omega⟩ : Fin (n + 5)) =
      (⟨n + 3, by omega⟩ : Fin (n + 5)) := by
    rw [cyclicSucc_eq_next (show n + 2 < n + 4 by omega)]
  have succMiddle : cyclicSucc (⟨n + 3, by omega⟩ : Fin (n + 5)) =
      Fin.last (n + 4) := by
    rw [cyclicSucc_eq_next (show n + 3 < n + 4 by omega)]
    apply Fin.ext
    simp
  constructor
  · exact pointsInjective
  intro left right indices_ne
  by_cases leftWalk : left.1 < n + 2
  · by_cases rightWalk : right.1 < n + 2
    · rw [cyclicSucc_eq_next (by omega), cyclicSucc_eq_next (by omega)]
      split <;> rename_i left_next
      · rw [walkSegment left leftWalk, walkSegment right rightWalk]
        have adjacent_values : left.1 + 1 = right.1 := by
          have values_eq := congrArg Fin.val left_next
          simpa using values_eq
        let shared : Fin (n + 1) := ⟨left.1, by omega⟩
        have left_index_eq : (⟨left.1, leftWalk⟩ : Fin (n + 2)) = shared.castSucc :=
          Fin.ext rfl
        have right_index_eq : (⟨right.1, rightWalk⟩ : Fin (n + 2)) = shared.succ := by
          apply Fin.ext
          dsimp [shared]
          omega
        have right_point_eq : points right =
            walkArcPoint distinguishedStartEdge walk shared.castSucc.succ := by
          rw [walkPoint right (by omega)]
          congr 1
          apply Fin.ext
          exact adjacent_values.symm
        rw [left_index_eq, right_index_eq, right_point_eq]
        exact walkArcAdjacentSegments_intersection walkValid shared
      · split <;> rename_i right_next
        · rw [walkSegment left leftWalk, walkSegment right rightWalk, Set.inter_comm]
          have adjacent_values : right.1 + 1 = left.1 := by
            have values_eq := congrArg Fin.val right_next
            simpa using values_eq
          let shared : Fin (n + 1) := ⟨right.1, by omega⟩
          have right_index_eq : (⟨right.1, rightWalk⟩ : Fin (n + 2)) = shared.castSucc :=
            Fin.ext rfl
          have left_index_eq : (⟨left.1, leftWalk⟩ : Fin (n + 2)) = shared.succ := by
            apply Fin.ext
            dsimp [shared]
            omega
          have left_point_eq : points left =
              walkArcPoint distinguishedStartEdge walk shared.castSucc.succ := by
            rw [walkPoint left (by omega)]
            congr 1
            apply Fin.ext
            exact adjacent_values.symm
          rw [left_index_eq, right_index_eq, left_point_eq]
          exact walkArcAdjacentSegments_intersection walkValid shared
        · rw [walkSegment left leftWalk, walkSegment right rightWalk]
          apply walkArcSegments_disjoint_of_separated walkValid
          have values_ne : left.1 ≠ right.1 := fun values_eq ↦ indices_ne (Fin.ext values_eq)
          have not_left_adjacent : left.1 + 1 ≠ right.1 := by
            intro values_eq
            apply left_next
            apply Fin.ext
            simp
            omega
          have not_right_adjacent : right.1 + 1 ≠ left.1 := by
            intro values_eq
            apply right_next
            apply Fin.ext
            simp
            omega
          change left.1 + 1 < right.1 ∨ right.1 + 1 < left.1
          omega
    · have right_cases : right.1 = n + 2 ∨ right.1 = n + 3 ∨ right.1 = n + 4 := by
        omega
      rcases right_cases with right_first | right_middle | right_last
      · have right_eq : right = (⟨n + 2, by omega⟩ : Fin (n + 5)) := Fin.ext right_first
        simp only [right_eq]
        rw [cyclicSucc_eq_next (by omega)]
        split <;> rename_i left_next
        · have left_value : left.1 = n + 1 := by
            have values_eq := congrArg Fin.val left_next
            simp at values_eq
            omega
          have left_eq : left = (⟨n + 1, by omega⟩ : Fin (n + 5)) := Fin.ext left_value
          simp only [left_eq]
          exact endSeam
        · rw [succFirst]
          split <;> rename_i impossible
          · exfalso
            have values_eq := congrArg Fin.val impossible
            simp at values_eq
            omega
          · apply internalCapFirst left leftWalk
            intro left_last
            apply left_next
            apply Fin.ext
            simp
            omega
      · have right_eq : right = (⟨n + 3, by omega⟩ : Fin (n + 5)) := Fin.ext right_middle
        simp only [right_eq]
        rw [cyclicSucc_eq_next (by omega)]
        split <;> rename_i impossible
        · exfalso
          have values_eq := congrArg Fin.val impossible
          simp at values_eq
          omega
        · rw [succMiddle]
          split <;> rename_i impossible
          · exfalso
            have values_eq := congrArg Fin.val impossible
            simp at values_eq
            omega
          · exact internalCapMiddle left leftWalk
      · have right_eq : right = Fin.last (n + 4) := Fin.ext (by simpa using right_last)
        cases right_eq
        rw [cyclicSucc_eq_next (by omega)]
        split <;> rename_i impossible
        · exfalso
          have values_eq := congrArg Fin.val impossible
          simp at values_eq
          omega
        · rw [cyclicSucc_last]
          split <;> rename_i wraps
          · have left_zero : left = 0 := by simpa using wraps.symm
            subst left
            simpa [Set.inter_comm] using startSeam
          · apply internalCapLast left leftWalk
            intro left_zero
            apply wraps
            apply Fin.ext
            exact left_zero.symm
  · have left_cases : left.1 = n + 2 ∨ left.1 = n + 3 ∨ left.1 = n + 4 := by omega
    rcases left_cases with left_first | left_middle | left_last
    · have left_eq : left = (⟨n + 2, by omega⟩ : Fin (n + 5)) := Fin.ext left_first
      simp only [left_eq]
      by_cases rightWalk : right.1 < n + 2
      · rw [succFirst]
        split <;> rename_i impossible
        · exfalso
          have values_eq := congrArg Fin.val impossible
          simp at values_eq
          omega
        · rw [cyclicSucc_eq_next (by omega)]
          split <;> rename_i right_next
          · have right_value : right.1 = n + 1 := by
              have values_eq := congrArg Fin.val right_next
              simp at values_eq
              omega
            have right_eq : right = (⟨n + 1, by omega⟩ : Fin (n + 5)) := Fin.ext right_value
            simp only [right_eq]
            rw [Set.inter_comm]
            exact endSeam
          · rw [disjoint_comm]
            apply internalCapFirst right rightWalk
            intro right_last
            apply right_next
            apply Fin.ext
            simp
            omega
      · have right_cases : right.1 = n + 3 ∨ right.1 = n + 4 := by omega
        rcases right_cases with right_middle | right_last
        · have right_eq : right = (⟨n + 3, by omega⟩ : Fin (n + 5)) := Fin.ext right_middle
          simp only [right_eq, succFirst]
          exact capFirstMiddle
        · have right_eq : right = Fin.last (n + 4) := Fin.ext (by simpa using right_last)
          cases right_eq
          rw [succFirst]
          split <;> rename_i impossible
          · exfalso
            have values_eq := congrArg Fin.val impossible
            simp at values_eq
          · rw [cyclicSucc_last]
            split <;> rename_i impossible
            · exfalso
              have values_eq := congrArg Fin.val impossible
              simp at values_eq
            · exact capFirstLast
    · have left_eq : left = (⟨n + 3, by omega⟩ : Fin (n + 5)) := Fin.ext left_middle
      simp only [left_eq]
      by_cases rightWalk : right.1 < n + 2
      · rw [succMiddle]
        split <;> rename_i impossible
        · exfalso
          have values_eq := congrArg Fin.val impossible
          simp at values_eq
          omega
        · rw [cyclicSucc_eq_next (by omega)]
          split <;> rename_i impossible
          · exfalso
            have values_eq := congrArg Fin.val impossible
            simp at values_eq
            omega
          · rw [disjoint_comm]
            exact internalCapMiddle right rightWalk
      · have right_cases : right.1 = n + 2 ∨ right.1 = n + 4 := by omega
        rcases right_cases with right_first | right_last
        · have right_eq : right = (⟨n + 2, by omega⟩ : Fin (n + 5)) := Fin.ext right_first
          simp only [right_eq]
          rw [succMiddle]
          split <;> rename_i impossible
          · exfalso
            have values_eq := congrArg Fin.val impossible
            simp at values_eq
          · rw [Set.inter_comm]
            exact capFirstMiddle
        · have right_eq : right = Fin.last (n + 4) := Fin.ext (by simpa using right_last)
          cases right_eq
          simp only [succMiddle]
          exact capMiddleLast
    · have left_eq : left = Fin.last (n + 4) := Fin.ext (by simpa using left_last)
      cases left_eq
      by_cases rightWalk : right.1 < n + 2
      · rw [cyclicSucc_last]
        split <;> rename_i wraps
        · have right_zero : right = 0 := by simpa using wraps.symm
          subst right
          exact startSeam
        · rw [cyclicSucc_eq_next (by omega)]
          split <;> rename_i impossible
          · exfalso
            have values_eq := congrArg Fin.val impossible
            simp at values_eq
            omega
          · rw [disjoint_comm]
            apply internalCapLast right rightWalk
            intro right_zero
            apply wraps
            apply Fin.ext
            exact right_zero.symm
      · have right_cases : right.1 = n + 2 ∨ right.1 = n + 3 := by omega
        rcases right_cases with right_first | right_middle
        · have right_eq : right = (⟨n + 2, by omega⟩ : Fin (n + 5)) := Fin.ext right_first
          simp only [right_eq]
          rw [cyclicSucc_last]
          split <;> rename_i impossible
          · exfalso
            have values_eq := congrArg Fin.val impossible
            simp at values_eq
          · rw [succFirst]
            split <;> rename_i impossible
            · exfalso
              have values_eq := congrArg Fin.val impossible
              simp at values_eq
            · rw [disjoint_comm]
              exact capFirstLast
        · have right_eq : right = (⟨n + 3, by omega⟩ : Fin (n + 5)) := Fin.ext right_middle
          simp only [right_eq]
          rw [cyclicSucc_last]
          split <;> rename_i impossible
          · exfalso
            have values_eq := congrArg Fin.val impossible
            simp at values_eq
          · rw [Set.inter_comm]
            exact capMiddleLast


theorem walkArcSegment_disjoint_cap_of_endpoint_conditions {n : ℕ}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    {cap : Set (ℝ × ℝ)}
    (endpointSubset : walkArcSet distinguishedStartEdge walk ∩ cap ⊆
      {scaledEdgeMidpoint distinguishedStartEdge,
        scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge)})
    (index : Fin (n + 2))
    (startSafe : scaledEdgeMidpoint distinguishedStartEdge ∉ cap ∨ index.1 ≠ 0)
    (endSafe : scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) ∉ cap ∨
      index.1 ≠ n + 1) :
    Disjoint (walkArcSegment distinguishedStartEdge walk index) cap := by
  rw [Set.disjoint_left]
  intro point pointSegment pointCap
  have pointArc : point ∈ walkArcSet distinguishedStartEdge walk := by
    simp only [walkArcSet, Set.mem_iUnion]
    exact ⟨index, pointSegment⟩
  have pointEndpoint := endpointSubset (Set.mem_inter pointArc pointCap)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at pointEndpoint
  rcases pointEndpoint with pointStart | pointEnd
  · rcases startSafe with startNotCap | index_ne_zero
    · exact startNotCap (pointStart ▸ pointCap)
    · have startMem : scaledEdgeMidpoint distinguishedStartEdge ∈
          walkArcSegment distinguishedStartEdge walk index := by rwa [← pointStart]
      exact index_ne_zero ((startMidpoint_mem_walkArcSegment_iff walkValid index).mp startMem)
  · rcases endSafe with endNotCap | index_ne_last
    · exact endNotCap (pointEnd ▸ pointCap)
    · have endMem : scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) ∈
          walkArcSegment distinguishedStartEdge walk index := by rwa [← pointEnd]
      exact index_ne_last ((endMidpoint_mem_walkArcSegment_iff walkValid index).mp endMem)


theorem topContourPoint_eq_walkArcPoint {n height : ℕ} (walk : MidEdgeWalkData n)
    (index : Fin (n + 4)) (index_lt : index.1 < n + 3) :
    topContourPoint height walk index =
      walkArcPoint distinguishedStartEdge walk ⟨index.1, index_lt⟩ := by
  let arcIndex : Fin (n + 3) := ⟨index.1, index_lt⟩
  have index_eq : index = Fin.castAdd 1 arcIndex := Fin.ext rfl
  change Fin.append (walkArcPoint distinguishedStartEdge walk)
    (topInternalCapPoint height) index = walkArcPoint distinguishedStartEdge walk arcIndex
  convert Fin.append_left (walkArcPoint distinguishedStartEdge walk)
    (topInternalCapPoint height) arcIndex using 1
  exact congrArg (Fin.append (walkArcPoint distinguishedStartEdge walk)
    (topInternalCapPoint height)) index_eq


theorem topCyclicSegment_eq_walkArcSegment {n height : ℕ} (walk : MidEdgeWalkData n)
    (index : Fin (n + 4)) (index_lt : index.1 < n + 2) :
    cyclicSegment (topContourPoint height walk) index =
      walkArcSegment distinguishedStartEdge walk ⟨index.1, index_lt⟩ := by
  have succ_eq : cyclicSucc index = (⟨index.1 + 1, by omega⟩ : Fin (n + 4)) :=
    cyclicSucc_eq_next (by omega)
  rw [cyclicSegment, succ_eq,
    topContourPoint_eq_walkArcPoint walk index (by omega),
    topContourPoint_eq_walkArcPoint walk (⟨index.1 + 1, by omega⟩ : Fin (n + 4))
      (by simp; omega)]
  rfl


theorem topContourPoint_walkEnd {n height : ℕ} (walk : MidEdgeWalkData n) :
    topContourPoint height walk (⟨n + 2, by omega⟩ : Fin (n + 4)) =
      scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) := by
  rw [topContourPoint_eq_walkArcPoint walk _ (by simp)]
  exact walkArcPoint_last _ _


theorem topContourPoint_corner {n height : ℕ} (walk : MidEdgeWalkData n) :
    topContourPoint height walk (Fin.last (n + 3)) = lowerLeftCarrierCorner height := by
  change Fin.append (walkArcPoint distinguishedStartEdge walk)
    (topInternalCapPoint height) (Fin.last (n + 3)) = lowerLeftCarrierCorner height
  convert Fin.append_right (walkArcPoint distinguishedStartEdge walk)
    (topInternalCapPoint height) (0 : Fin 1) using 1
  · apply congrArg (Fin.append (walkArcPoint distinguishedStartEdge walk)
      (topInternalCapPoint height))
    apply Fin.ext
    simp
  · simp [topInternalCapPoint]


theorem topContourPoint_walkStart {n height : ℕ} (walk : MidEdgeWalkData n) :
    topContourPoint height walk 0 = scaledEdgeMidpoint distinguishedStartEdge := by
  rw [topContourPoint_eq_walkArcPoint walk 0 (by simp)]
  exact walkArcPoint_zero _ _


theorem topCyclicSegment_firstCap {n height : ℕ} (walk : MidEdgeWalkData n) :
    cyclicSegment (topContourPoint height walk) (⟨n + 2, by omega⟩ : Fin (n + 4)) =
      orderedSegment (topCapPoint height (walk.endEdge distinguishedStartEdge)) 0 := by
  rw [cyclicSegment]
  have succ_eq : cyclicSucc (⟨n + 2, by omega⟩ : Fin (n + 4)) =
      Fin.last (n + 3) := by
    rw [cyclicSucc_eq_next (show n + 2 < n + 3 by omega)]
    apply Fin.ext
    simp
  rw [succ_eq, topContourPoint_walkEnd, topContourPoint_corner]
  rfl


theorem topCyclicSegment_lastCap {n height : ℕ} (walk : MidEdgeWalkData n) :
    cyclicSegment (topContourPoint height walk) (Fin.last (n + 3)) =
      orderedSegment (topCapPoint height (walk.endEdge distinguishedStartEdge)) 1 := by
  rw [cyclicSegment, cyclicSucc_last]
  rw [topContourPoint_corner, topContourPoint_walkStart]
  rfl


theorem topContour_cyclicSegmentSimple {n width height : ℕ}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeTop : IsTopBoundaryEdge width height (walk.endEdge distinguishedStartEdge)) :
    CyclicSegmentSimple (topContourPoint height walk) := by
  have startNotFirstCap : scaledEdgeMidpoint distinguishedStartEdge ∉
      orderedSegment (topCapPoint height (walk.endEdge distinguishedStartEdge)) 0 := by
    intro startMemFirst
    have startMemSecond : scaledEdgeMidpoint distinguishedStartEdge ∈
        orderedSegment (topCapPoint height (walk.endEdge distinguishedStartEdge)) 1 := by
      exact right_mem_segment ℝ _ _
    have startIntersection := Set.mem_inter startMemFirst startMemSecond
    rw [topCap_adjacent_intersection endEdgeTop] at startIntersection
    have start_eq : scaledEdgeMidpoint distinguishedStartEdge =
        lowerLeftCarrierCorner height := by simpa [topCapPoint] using startIntersection
    exact lowerLeftCarrierCorner_ne_scaledEdgeMidpoint height distinguishedStartEdge start_eq.symm
  have endNotLastCap : scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) ∉
      orderedSegment (topCapPoint height (walk.endEdge distinguishedStartEdge)) 1 := by
    intro endMemSecond
    have endMemFirst : scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) ∈
        orderedSegment (topCapPoint height (walk.endEdge distinguishedStartEdge)) 0 := by
      exact left_mem_segment ℝ _ _
    have endIntersection := Set.mem_inter endMemFirst endMemSecond
    rw [topCap_adjacent_intersection endEdgeTop] at endIntersection
    have end_eq : scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) =
        lowerLeftCarrierCorner height := by simpa [topCapPoint] using endIntersection
    exact lowerLeftCarrierCorner_ne_scaledEdgeMidpoint height
      (walk.endEdge distinguishedStartEdge) end_eq.symm
  apply cyclicSegmentSimple_of_two_cap walkValid
    (topContourPoint_injective walkValid walkContained endEdgeTop)
    (topContourPoint_eq_walkArcPoint walk)
    (topCyclicSegment_eq_walkArcSegment walk)
  · rw [topCyclicSegment_firstCap, topCyclicSegment_lastCap]
    rw [topContourPoint_corner]
    exact topCap_adjacent_intersection endEdgeTop
  · rw [topCyclicSegment_eq_walkArcSegment walk _ (by simp),
      topCyclicSegment_firstCap, topContourPoint_walkEnd]
    exact
      lastWalkArcSegment_inter_cap walkValid
        (cap := orderedSegment (topCapPoint height (walk.endEdge distinguishedStartEdge)) 0)
        (by
          rintro point ⟨pointArc, pointCap⟩
          apply topBoundaryWalkArcSet_inter_exteriorCap_subset_endpoints walkContained endEdgeTop
          exact ⟨pointArc, Or.inl pointCap⟩)
        (left_mem_segment ℝ _ _)
  · rw [topCyclicSegment_lastCap,
      topCyclicSegment_eq_walkArcSegment walk _ (by simp), topContourPoint_walkStart]
    rw [Set.inter_comm]
    exact firstWalkArcSegment_inter_cap walkValid
        (cap := orderedSegment (topCapPoint height (walk.endEdge distinguishedStartEdge)) 1)
        (by
          rintro point ⟨pointArc, pointCap⟩
          apply topBoundaryWalkArcSet_inter_exteriorCap_subset_endpoints walkContained endEdgeTop
          exact ⟨pointArc, Or.inr pointCap⟩)
        (right_mem_segment ℝ _ _)
  · intro index index_lt index_ne_last
    rw [topCyclicSegment_eq_walkArcSegment walk index index_lt,
      topCyclicSegment_firstCap]
    refine walkArcSegment_disjoint_cap_of_endpoint_conditions walkValid
      (index := ⟨index.1, index_lt⟩) ?_ (Or.inl startNotFirstCap)
        (Or.inr (by simpa using index_ne_last))
    rintro point ⟨pointArc, pointCap⟩
    apply topBoundaryWalkArcSet_inter_exteriorCap_subset_endpoints walkContained endEdgeTop
    exact ⟨pointArc, Or.inl pointCap⟩
  · intro index index_lt index_ne_zero
    rw [topCyclicSegment_eq_walkArcSegment walk index index_lt,
      topCyclicSegment_lastCap]
    refine walkArcSegment_disjoint_cap_of_endpoint_conditions walkValid
      (index := ⟨index.1, index_lt⟩) ?_ (Or.inr (by simpa using index_ne_zero))
        (Or.inl endNotLastCap)
    rintro point ⟨pointArc, pointCap⟩
    apply topBoundaryWalkArcSet_inter_exteriorCap_subset_endpoints walkContained endEdgeTop
    exact ⟨pointArc, Or.inr pointCap⟩

theorem bottomContourPoint_eq_walkArcPoint {n height : ℕ} (walk : MidEdgeWalkData n)
    (index : Fin (n + 4)) (index_lt : index.1 < n + 3) :
    bottomContourPoint height walk index =
      walkArcPoint distinguishedStartEdge walk ⟨index.1, index_lt⟩ := by
  let arcIndex : Fin (n + 3) := ⟨index.1, index_lt⟩
  have index_eq : index = Fin.castAdd 1 arcIndex := Fin.ext rfl
  change Fin.append (walkArcPoint distinguishedStartEdge walk)
    (bottomInternalCapPoint height) index = walkArcPoint distinguishedStartEdge walk arcIndex
  convert Fin.append_left (walkArcPoint distinguishedStartEdge walk)
    (bottomInternalCapPoint height) arcIndex using 1
  exact congrArg (Fin.append (walkArcPoint distinguishedStartEdge walk)
    (bottomInternalCapPoint height)) index_eq


theorem bottomCyclicSegment_eq_walkArcSegment {n height : ℕ} (walk : MidEdgeWalkData n)
    (index : Fin (n + 4)) (index_lt : index.1 < n + 2) :
    cyclicSegment (bottomContourPoint height walk) index =
      walkArcSegment distinguishedStartEdge walk ⟨index.1, index_lt⟩ := by
  have succ_eq : cyclicSucc index = (⟨index.1 + 1, by omega⟩ : Fin (n + 4)) :=
    cyclicSucc_eq_next (by omega)
  rw [cyclicSegment, succ_eq,
    bottomContourPoint_eq_walkArcPoint walk index (by omega),
    bottomContourPoint_eq_walkArcPoint walk (⟨index.1 + 1, by omega⟩ : Fin (n + 4))
      (by simp; omega)]
  rfl


theorem bottomContourPoint_walkEnd {n height : ℕ} (walk : MidEdgeWalkData n) :
    bottomContourPoint height walk (⟨n + 2, by omega⟩ : Fin (n + 4)) =
      scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) := by
  rw [bottomContourPoint_eq_walkArcPoint walk _ (by simp)]
  exact walkArcPoint_last _ _


theorem bottomContourPoint_corner {n height : ℕ} (walk : MidEdgeWalkData n) :
    bottomContourPoint height walk (Fin.last (n + 3)) = lowerRightCarrierCorner height := by
  change Fin.append (walkArcPoint distinguishedStartEdge walk)
    (bottomInternalCapPoint height) (Fin.last (n + 3)) = lowerRightCarrierCorner height
  convert Fin.append_right (walkArcPoint distinguishedStartEdge walk)
    (bottomInternalCapPoint height) (0 : Fin 1) using 1
  · apply congrArg (Fin.append (walkArcPoint distinguishedStartEdge walk)
      (bottomInternalCapPoint height))
    apply Fin.ext
    simp
  · simp [bottomInternalCapPoint]


theorem bottomContourPoint_walkStart {n height : ℕ} (walk : MidEdgeWalkData n) :
    bottomContourPoint height walk 0 = scaledEdgeMidpoint distinguishedStartEdge := by
  rw [bottomContourPoint_eq_walkArcPoint walk 0 (by simp)]
  exact walkArcPoint_zero _ _


theorem bottomCyclicSegment_firstCap {n height : ℕ} (walk : MidEdgeWalkData n) :
    cyclicSegment (bottomContourPoint height walk) (⟨n + 2, by omega⟩ : Fin (n + 4)) =
      orderedSegment (bottomCapPoint height (walk.endEdge distinguishedStartEdge)) 0 := by
  rw [cyclicSegment]
  have succ_eq : cyclicSucc (⟨n + 2, by omega⟩ : Fin (n + 4)) =
      Fin.last (n + 3) := by
    rw [cyclicSucc_eq_next (show n + 2 < n + 3 by omega)]
    apply Fin.ext
    simp
  rw [succ_eq, bottomContourPoint_walkEnd, bottomContourPoint_corner]
  rfl


theorem bottomCyclicSegment_lastCap {n height : ℕ} (walk : MidEdgeWalkData n) :
    cyclicSegment (bottomContourPoint height walk) (Fin.last (n + 3)) =
      orderedSegment (bottomCapPoint height (walk.endEdge distinguishedStartEdge)) 1 := by
  rw [cyclicSegment, cyclicSucc_last]
  rw [bottomContourPoint_corner, bottomContourPoint_walkStart]
  rfl


theorem bottomContour_cyclicSegmentSimple {n width height : ℕ}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeBottom : IsBottomBoundaryEdge width height (walk.endEdge distinguishedStartEdge)) :
    CyclicSegmentSimple (bottomContourPoint height walk) := by
  have startNotFirstCap : scaledEdgeMidpoint distinguishedStartEdge ∉
      orderedSegment (bottomCapPoint height (walk.endEdge distinguishedStartEdge)) 0 := by
    intro startMemFirst
    have startMemSecond : scaledEdgeMidpoint distinguishedStartEdge ∈
        orderedSegment (bottomCapPoint height (walk.endEdge distinguishedStartEdge)) 1 := by
      exact right_mem_segment ℝ _ _
    have startIntersection := Set.mem_inter startMemFirst startMemSecond
    rw [bottomCap_adjacent_intersection endEdgeBottom] at startIntersection
    have start_eq : scaledEdgeMidpoint distinguishedStartEdge =
        lowerRightCarrierCorner height := by simpa [bottomCapPoint] using startIntersection
    exact lowerRightCarrierCorner_ne_scaledEdgeMidpoint height distinguishedStartEdge start_eq.symm
  have endNotLastCap : scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) ∉
      orderedSegment (bottomCapPoint height (walk.endEdge distinguishedStartEdge)) 1 := by
    intro endMemSecond
    have endMemFirst : scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) ∈
        orderedSegment (bottomCapPoint height (walk.endEdge distinguishedStartEdge)) 0 := by
      exact left_mem_segment ℝ _ _
    have endIntersection := Set.mem_inter endMemFirst endMemSecond
    rw [bottomCap_adjacent_intersection endEdgeBottom] at endIntersection
    have end_eq : scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) =
        lowerRightCarrierCorner height := by simpa [bottomCapPoint] using endIntersection
    exact lowerRightCarrierCorner_ne_scaledEdgeMidpoint height
      (walk.endEdge distinguishedStartEdge) end_eq.symm
  apply cyclicSegmentSimple_of_two_cap walkValid
    (bottomContourPoint_injective walkValid walkContained endEdgeBottom)
    (bottomContourPoint_eq_walkArcPoint walk)
    (bottomCyclicSegment_eq_walkArcSegment walk)
  · rw [bottomCyclicSegment_firstCap, bottomCyclicSegment_lastCap]
    rw [bottomContourPoint_corner]
    exact bottomCap_adjacent_intersection endEdgeBottom
  · rw [bottomCyclicSegment_eq_walkArcSegment walk _ (by simp),
      bottomCyclicSegment_firstCap, bottomContourPoint_walkEnd]
    exact
      lastWalkArcSegment_inter_cap walkValid
        (cap := orderedSegment (bottomCapPoint height (walk.endEdge distinguishedStartEdge)) 0)
        (by
          rintro point ⟨pointArc, pointCap⟩
          apply bottomBoundaryWalkArcSet_inter_exteriorCap_subset_endpoints walkContained endEdgeBottom
          exact ⟨pointArc, Or.inl pointCap⟩)
        (left_mem_segment ℝ _ _)
  · rw [bottomCyclicSegment_lastCap,
      bottomCyclicSegment_eq_walkArcSegment walk _ (by simp), bottomContourPoint_walkStart]
    rw [Set.inter_comm]
    exact firstWalkArcSegment_inter_cap walkValid
        (cap := orderedSegment (bottomCapPoint height (walk.endEdge distinguishedStartEdge)) 1)
        (by
          rintro point ⟨pointArc, pointCap⟩
          apply bottomBoundaryWalkArcSet_inter_exteriorCap_subset_endpoints walkContained endEdgeBottom
          exact ⟨pointArc, Or.inr pointCap⟩)
        (right_mem_segment ℝ _ _)
  · intro index index_lt index_ne_last
    rw [bottomCyclicSegment_eq_walkArcSegment walk index index_lt,
      bottomCyclicSegment_firstCap]
    refine walkArcSegment_disjoint_cap_of_endpoint_conditions walkValid
      (index := ⟨index.1, index_lt⟩) ?_ (Or.inl startNotFirstCap)
        (Or.inr (by simpa using index_ne_last))
    rintro point ⟨pointArc, pointCap⟩
    apply bottomBoundaryWalkArcSet_inter_exteriorCap_subset_endpoints walkContained endEdgeBottom
    exact ⟨pointArc, Or.inl pointCap⟩
  · intro index index_lt index_ne_zero
    rw [bottomCyclicSegment_eq_walkArcSegment walk index index_lt,
      bottomCyclicSegment_lastCap]
    refine walkArcSegment_disjoint_cap_of_endpoint_conditions walkValid
      (index := ⟨index.1, index_lt⟩) ?_ (Or.inr (by simpa using index_ne_zero))
        (Or.inl endNotLastCap)
    rintro point ⟨pointArc, pointCap⟩
    apply bottomBoundaryWalkArcSet_inter_exteriorCap_subset_endpoints walkContained endEdgeBottom
    exact ⟨pointArc, Or.inr pointCap⟩

theorem rightContourPoint_eq_walkArcPoint {n width height : ℕ} (walk : MidEdgeWalkData n)
    (index : Fin (n + 5)) (index_lt : index.1 < n + 3) :
    rightContourPoint width height walk index =
      walkArcPoint distinguishedStartEdge walk ⟨index.1, index_lt⟩ := by
  let arcIndex : Fin (n + 3) := ⟨index.1, index_lt⟩
  have index_eq : index = Fin.castAdd 2 arcIndex := Fin.ext rfl
  change Fin.append (walkArcPoint distinguishedStartEdge walk)
    (rightInternalCapPoint width height) index = walkArcPoint distinguishedStartEdge walk arcIndex
  convert Fin.append_left (walkArcPoint distinguishedStartEdge walk)
    (rightInternalCapPoint width height) arcIndex using 1
  exact congrArg (Fin.append (walkArcPoint distinguishedStartEdge walk)
    (rightInternalCapPoint width height)) index_eq


theorem rightCyclicSegment_eq_walkArcSegment {n width height : ℕ} (walk : MidEdgeWalkData n)
    (index : Fin (n + 5)) (index_lt : index.1 < n + 2) :
    cyclicSegment (rightContourPoint width height walk) index =
      walkArcSegment distinguishedStartEdge walk ⟨index.1, index_lt⟩ := by
  have succ_eq : cyclicSucc index = (⟨index.1 + 1, by omega⟩ : Fin (n + 5)) :=
    cyclicSucc_eq_next (by omega)
  rw [cyclicSegment, succ_eq,
    rightContourPoint_eq_walkArcPoint walk index (by omega),
    rightContourPoint_eq_walkArcPoint walk (⟨index.1 + 1, by omega⟩ : Fin (n + 5))
      (by simp; omega)]
  rfl


theorem rightContourPoint_walkEnd {n width height : ℕ} (walk : MidEdgeWalkData n) :
    rightContourPoint width height walk (⟨n + 2, by omega⟩ : Fin (n + 5)) =
      scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) := by
  rw [rightContourPoint_eq_walkArcPoint walk _ (by simp)]
  exact walkArcPoint_last _ _


theorem rightContourPoint_upper {n width height : ℕ} (walk : MidEdgeWalkData n) :
    rightContourPoint width height walk (⟨n + 3, by omega⟩ : Fin (n + 5)) =
      upperLeftCarrierCorner width height := by
  change Fin.append (walkArcPoint distinguishedStartEdge walk)
    (rightInternalCapPoint width height) (⟨n + 3, by omega⟩ : Fin (n + 5)) =
      upperLeftCarrierCorner width height
  convert Fin.append_right (walkArcPoint distinguishedStartEdge walk)
    (rightInternalCapPoint width height) (0 : Fin 2) using 1
  · apply congrArg (Fin.append (walkArcPoint distinguishedStartEdge walk)
      (rightInternalCapPoint width height))
    apply Fin.ext
    simp
  · simp [rightInternalCapPoint]


theorem rightContourPoint_lower {n width height : ℕ} (walk : MidEdgeWalkData n) :
    rightContourPoint width height walk (Fin.last (n + 4)) =
      lowerLeftCarrierCorner height := by
  change Fin.append (walkArcPoint distinguishedStartEdge walk)
    (rightInternalCapPoint width height) (Fin.last (n + 4)) = lowerLeftCarrierCorner height
  convert Fin.append_right (walkArcPoint distinguishedStartEdge walk)
    (rightInternalCapPoint width height) (1 : Fin 2) using 1
  · apply congrArg (Fin.append (walkArcPoint distinguishedStartEdge walk)
      (rightInternalCapPoint width height))
    apply Fin.ext
    simp
  · simp [rightInternalCapPoint]


theorem rightContourPoint_walkStart {n width height : ℕ} (walk : MidEdgeWalkData n) :
    rightContourPoint width height walk 0 = scaledEdgeMidpoint distinguishedStartEdge := by
  rw [rightContourPoint_eq_walkArcPoint walk 0 (by simp)]
  exact walkArcPoint_zero _ _


theorem rightCyclicSegment_firstCap {n width height : ℕ} (walk : MidEdgeWalkData n) :
    cyclicSegment (rightContourPoint width height walk) (⟨n + 2, by omega⟩ : Fin (n + 5)) =
      orderedSegment (rightCapPoint width height (walk.endEdge distinguishedStartEdge)) 0 := by
  rw [cyclicSegment]
  have succ_eq : cyclicSucc (⟨n + 2, by omega⟩ : Fin (n + 5)) =
      (⟨n + 3, by omega⟩ : Fin (n + 5)) := by
    rw [cyclicSucc_eq_next (show n + 2 < n + 4 by omega)]
  rw [succ_eq, rightContourPoint_walkEnd, rightContourPoint_upper]
  rfl


theorem rightCyclicSegment_middleCap {n width height : ℕ} (walk : MidEdgeWalkData n) :
    cyclicSegment (rightContourPoint width height walk) (⟨n + 3, by omega⟩ : Fin (n + 5)) =
      orderedSegment (rightCapPoint width height (walk.endEdge distinguishedStartEdge)) 1 := by
  rw [cyclicSegment]
  have succ_eq : cyclicSucc (⟨n + 3, by omega⟩ : Fin (n + 5)) =
      Fin.last (n + 4) := by
    rw [cyclicSucc_eq_next (show n + 3 < n + 4 by omega)]
    apply Fin.ext
    simp
  rw [succ_eq, rightContourPoint_upper, rightContourPoint_lower]
  rfl


theorem rightCyclicSegment_lastCap {n width height : ℕ} (walk : MidEdgeWalkData n) :
    cyclicSegment (rightContourPoint width height walk) (Fin.last (n + 4)) =
      orderedSegment (rightCapPoint width height (walk.endEdge distinguishedStartEdge)) 2 := by
  rw [cyclicSegment, cyclicSucc_last, rightContourPoint_lower, rightContourPoint_walkStart]
  rfl


theorem rightContour_cyclicSegmentSimple {n width height : ℕ}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeRight : IsRightBoundaryEdge width height (walk.endEdge distinguishedStartEdge)) :
    CyclicSegmentSimple (rightContourPoint width height walk) := by
  let capPoint := rightCapPoint width height (walk.endEdge distinguishedStartEdge)
  have startNotFirstCap : scaledEdgeMidpoint distinguishedStartEdge ∉ orderedSegment capPoint 0 := by
    intro startMemFirst
    have startMemLast : scaledEdgeMidpoint distinguishedStartEdge ∈ orderedSegment capPoint 2 :=
      right_mem_segment ℝ _ _
    exact Set.disjoint_left.mp (rightCap_nonadjacent_disjoint endEdgeRight)
      startMemFirst startMemLast
  have endNotLastCap : scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) ∉
      orderedSegment capPoint 2 := by
    intro endMemLast
    have endMemFirst : scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) ∈
        orderedSegment capPoint 0 := left_mem_segment ℝ _ _
    exact Set.disjoint_left.mp (rightCap_nonadjacent_disjoint endEdgeRight)
      endMemFirst endMemLast
  have endNotMiddleCap : scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) ∉
      orderedSegment capPoint 1 := by
    intro endMemMiddle
    have endMemFirst : scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) ∈
        orderedSegment capPoint 0 := left_mem_segment ℝ _ _
    have endIntersection := Set.mem_inter endMemFirst endMemMiddle
    rw [rightCap_adjacent_zero_one_intersection endEdgeRight] at endIntersection
    have end_eq : scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) =
        upperLeftCarrierCorner width height := by simpa [capPoint, rightCapPoint] using endIntersection
    exact upperLeftCarrierCorner_ne_scaledEdgeMidpoint width height
      (walk.endEdge distinguishedStartEdge) end_eq.symm
  have startNotMiddleCap : scaledEdgeMidpoint distinguishedStartEdge ∉
      orderedSegment capPoint 1 := by
    intro startMemMiddle
    have startMemLast : scaledEdgeMidpoint distinguishedStartEdge ∈
        orderedSegment capPoint 2 := right_mem_segment ℝ _ _
    have startIntersection := Set.mem_inter startMemMiddle startMemLast
    rw [rightCap_adjacent_one_two_intersection] at startIntersection
    have start_eq : scaledEdgeMidpoint distinguishedStartEdge = lowerLeftCarrierCorner height := by
      simpa [capPoint, rightCapPoint] using startIntersection
    exact lowerLeftCarrierCorner_ne_scaledEdgeMidpoint height distinguishedStartEdge start_eq.symm
  apply cyclicSegmentSimple_of_three_cap walkValid
    (rightContourPoint_injective walkValid walkContained endEdgeRight)
    (rightContourPoint_eq_walkArcPoint walk)
    (rightCyclicSegment_eq_walkArcSegment walk)
  · rw [rightCyclicSegment_firstCap, rightCyclicSegment_middleCap,
      rightContourPoint_upper]
    exact rightCap_adjacent_zero_one_intersection endEdgeRight
  · rw [rightCyclicSegment_middleCap, rightCyclicSegment_lastCap,
      rightContourPoint_lower]
    exact rightCap_adjacent_one_two_intersection
  · rw [rightCyclicSegment_firstCap, rightCyclicSegment_lastCap]
    exact rightCap_nonadjacent_disjoint endEdgeRight
  · rw [rightCyclicSegment_eq_walkArcSegment walk _ (by simp),
      rightCyclicSegment_firstCap, rightContourPoint_walkEnd]
    exact lastWalkArcSegment_inter_cap walkValid
      (cap := orderedSegment capPoint 0)
      (by
        rintro point ⟨pointArc, pointCap⟩
        apply rightBoundaryWalkArcSet_inter_exteriorCap_subset_endpoints walkContained endEdgeRight
        exact ⟨pointArc, Or.inl pointCap⟩)
      (left_mem_segment ℝ _ _)
  · rw [rightCyclicSegment_lastCap,
      rightCyclicSegment_eq_walkArcSegment walk _ (by simp), rightContourPoint_walkStart]
    rw [Set.inter_comm]
    exact firstWalkArcSegment_inter_cap walkValid
      (cap := orderedSegment capPoint 2)
      (by
        rintro point ⟨pointArc, pointCap⟩
        apply rightBoundaryWalkArcSet_inter_exteriorCap_subset_endpoints walkContained endEdgeRight
        exact ⟨pointArc, Or.inr (Or.inr pointCap)⟩)
      (right_mem_segment ℝ _ _)
  · intro index index_lt index_ne_last
    rw [rightCyclicSegment_eq_walkArcSegment walk index index_lt,
      rightCyclicSegment_firstCap]
    refine walkArcSegment_disjoint_cap_of_endpoint_conditions walkValid
      (index := ⟨index.1, index_lt⟩) ?_ (Or.inl startNotFirstCap)
        (Or.inr (by simpa using index_ne_last))
    rintro point ⟨pointArc, pointCap⟩
    apply rightBoundaryWalkArcSet_inter_exteriorCap_subset_endpoints walkContained endEdgeRight
    exact ⟨pointArc, Or.inl pointCap⟩
  · intro index index_lt
    rw [rightCyclicSegment_eq_walkArcSegment walk index index_lt,
      rightCyclicSegment_middleCap]
    refine walkArcSegment_disjoint_cap_of_endpoint_conditions walkValid
      (index := ⟨index.1, index_lt⟩) ?_ (Or.inl startNotMiddleCap) (Or.inl endNotMiddleCap)
    rintro point ⟨pointArc, pointCap⟩
    apply rightBoundaryWalkArcSet_inter_exteriorCap_subset_endpoints walkContained endEdgeRight
    exact ⟨pointArc, Or.inr (Or.inl pointCap)⟩
  · intro index index_lt index_ne_zero
    rw [rightCyclicSegment_eq_walkArcSegment walk index index_lt,
      rightCyclicSegment_lastCap]
    refine walkArcSegment_disjoint_cap_of_endpoint_conditions walkValid
      (index := ⟨index.1, index_lt⟩) ?_ (Or.inr (by simpa using index_ne_zero))
        (Or.inl endNotLastCap)
    rintro point ⟨pointArc, pointCap⟩
    apply rightBoundaryWalkArcSet_inter_exteriorCap_subset_endpoints walkContained endEdgeRight
    exact ⟨pointArc, Or.inr (Or.inr pointCap)⟩



def rightContourHeadingCode {n : ℕ} (walk : MidEdgeWalkData n) (index : Fin (n + 5)) : Fin 12 :=
  if index_lt : index.1 < n + 2 then
    walkArcSegmentHeadingCode distinguishedStartEdge walk ⟨index.1, index_lt⟩
  else if index.1 = n + 2 then 3 else if index.1 = n + 3 then 7 else 9


theorem rightContour_heading_realized {n width height : ℕ} (walk : MidEdgeWalkData n)
    (endEdgeRight : IsRightBoundaryEdge width height (walk.endEdge distinguishedStartEdge))
    (index : Fin (n + 5)) :
    SegmentHasHeading (rightContourPoint width height walk index)
      (rightContourPoint width height walk (cyclicSucc index))
      (rightContourHeadingCode walk index) := by
  by_cases index_lt : index.1 < n + 2
  · rw [rightContourHeadingCode, dif_pos index_lt]
    have succ_eq : cyclicSucc index = (⟨index.1 + 1, by omega⟩ : Fin (n + 5)) :=
      cyclicSucc_eq_next (by omega)
    rw [rightContourPoint_eq_walkArcPoint walk index (by omega), succ_eq,
      rightContourPoint_eq_walkArcPoint walk _ (by simp; omega)]
    exact walkArcSegment_heading_realized distinguishedStartEdge walk ⟨index.1, index_lt⟩
  · have index_cases : index.1 = n + 2 ∨ index.1 = n + 3 ∨ index.1 = n + 4 := by omega
    rcases index_cases with index_first | index_middle | index_last
    · have index_eq : index = (⟨n + 2, by omega⟩ : Fin (n + 5)) := Fin.ext index_first
      simp only [index_eq]
      simp [rightContourHeadingCode]
      have succ_eq : cyclicSucc (⟨n + 2, by omega⟩ : Fin (n + 5)) =
          (⟨n + 3, by omega⟩ : Fin (n + 5)) := by
        rw [cyclicSucc_eq_next (by omega)]
      rw [succ_eq, rightContourPoint_walkEnd, rightContourPoint_upper]
      exact rightCap_first_heading endEdgeRight
    · have index_eq : index = (⟨n + 3, by omega⟩ : Fin (n + 5)) := Fin.ext index_middle
      simp only [index_eq]
      simp [rightContourHeadingCode]
      have succ_eq : cyclicSucc (⟨n + 3, by omega⟩ : Fin (n + 5)) =
          Fin.last (n + 4) := by
        rw [cyclicSucc_eq_next (by omega)]
        apply Fin.ext
        simp
      rw [succ_eq, rightContourPoint_upper, rightContourPoint_lower]
      exact rightCap_second_heading width height
    · have index_eq : index = Fin.last (n + 4) := Fin.ext (by simpa using index_last)
      simp only [index_eq]
      simp [rightContourHeadingCode]
      rw [cyclicSucc_last, rightContourPoint_lower, rightContourPoint_walkStart]
      exact lowerLeft_to_start_heading height


def topContourHeadingCode {n : ℕ} (walk : MidEdgeWalkData n) (index : Fin (n + 4)) : Fin 12 :=
  if index_lt : index.1 < n + 2 then
    walkArcSegmentHeadingCode distinguishedStartEdge walk ⟨index.1, index_lt⟩
  else if index.1 = n + 2 then 7 else 9


theorem topContour_heading_realized {n width height : ℕ} (walk : MidEdgeWalkData n)
    (endEdgeTop : IsTopBoundaryEdge width height (walk.endEdge distinguishedStartEdge))
    (index : Fin (n + 4)) :
    SegmentHasHeading (topContourPoint height walk index)
      (topContourPoint height walk (cyclicSucc index)) (topContourHeadingCode walk index) := by
  by_cases index_lt : index.1 < n + 2
  · rw [topContourHeadingCode, dif_pos index_lt]
    have succ_eq : cyclicSucc index = (⟨index.1 + 1, by omega⟩ : Fin (n + 4)) :=
      cyclicSucc_eq_next (by omega)
    rw [topContourPoint_eq_walkArcPoint walk index (by omega), succ_eq,
      topContourPoint_eq_walkArcPoint walk _ (by simp; omega)]
    exact walkArcSegment_heading_realized distinguishedStartEdge walk ⟨index.1, index_lt⟩
  · have index_cases : index.1 = n + 2 ∨ index.1 = n + 3 := by omega
    rcases index_cases with index_first | index_last
    · have index_eq : index = (⟨n + 2, by omega⟩ : Fin (n + 4)) := Fin.ext index_first
      simp only [index_eq]
      simp [topContourHeadingCode]
      have succ_eq : cyclicSucc (⟨n + 2, by omega⟩ : Fin (n + 4)) =
          Fin.last (n + 3) := by
        rw [cyclicSucc_eq_next (by omega)]
        apply Fin.ext
        simp
      rw [succ_eq, topContourPoint_walkEnd, topContourPoint_corner]
      exact topCap_first_heading endEdgeTop
    · have index_eq : index = Fin.last (n + 3) := Fin.ext (by simpa using index_last)
      simp only [index_eq]
      simp [topContourHeadingCode]
      rw [cyclicSucc_last, topContourPoint_corner, topContourPoint_walkStart]
      exact lowerLeft_to_start_heading height


def bottomContourHeadingCode {n : ℕ} (walk : MidEdgeWalkData n)
    (index : Fin (n + 4)) : Fin 12 :=
  if index_lt : index.1 < n + 2 then
    walkArcSegmentHeadingCode distinguishedStartEdge walk ⟨index.1, index_lt⟩
  else if index.1 = n + 2 then 5 else 3


theorem bottomContour_heading_realized {n width height : ℕ} (walk : MidEdgeWalkData n)
    (endEdgeBottom : IsBottomBoundaryEdge width height (walk.endEdge distinguishedStartEdge))
    (index : Fin (n + 4)) :
    SegmentHasHeading (bottomContourPoint height walk index)
      (bottomContourPoint height walk (cyclicSucc index))
      (bottomContourHeadingCode walk index) := by
  by_cases index_lt : index.1 < n + 2
  · rw [bottomContourHeadingCode, dif_pos index_lt]
    have succ_eq : cyclicSucc index = (⟨index.1 + 1, by omega⟩ : Fin (n + 4)) :=
      cyclicSucc_eq_next (by omega)
    rw [bottomContourPoint_eq_walkArcPoint walk index (by omega), succ_eq,
      bottomContourPoint_eq_walkArcPoint walk _ (by simp; omega)]
    exact walkArcSegment_heading_realized distinguishedStartEdge walk ⟨index.1, index_lt⟩
  · have index_cases : index.1 = n + 2 ∨ index.1 = n + 3 := by omega
    rcases index_cases with index_first | index_last
    · have index_eq : index = (⟨n + 2, by omega⟩ : Fin (n + 4)) := Fin.ext index_first
      simp only [index_eq]
      simp [bottomContourHeadingCode]
      have succ_eq : cyclicSucc (⟨n + 2, by omega⟩ : Fin (n + 4)) =
          Fin.last (n + 3) := by
        rw [cyclicSucc_eq_next (by omega)]
        apply Fin.ext
        simp
      rw [succ_eq, bottomContourPoint_walkEnd, bottomContourPoint_corner]
      exact bottomCap_first_heading endEdgeBottom
    · have index_eq : index = Fin.last (n + 3) := Fin.ext (by simpa using index_last)
      simp only [index_eq]
      simp [bottomContourHeadingCode]
      rw [cyclicSucc_last, bottomContourPoint_corner, bottomContourPoint_walkStart]
      exact lowerRight_to_start_heading height



theorem topContour_strictlySupported {n width height : ℕ} {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeTop : IsTopBoundaryEdge width height (walk.endEdge distinguishedStartEdge)) :
    @StrictlySupported (n + 3) (topContourPoint height walk)
      (⟨n + 2, by omega⟩ : Fin (n + 4)) 1 := by
  intro index index_ne_support index_ne_corner
  have supportSucc : cyclicSucc (⟨n + 2, by omega⟩ : Fin (n + 4)) =
      Fin.last (n + 3) := by
    apply Fin.ext
    simp [cyclicSucc]
  have index_lt : index.1 < n + 2 := by
    have index_ne_first : index.1 ≠ n + 2 := by
      intro index_first
      exact index_ne_support (Fin.ext index_first)
    have index_ne_last : index.1 ≠ n + 3 := by
      intro index_last
      apply index_ne_corner
      rw [supportSucc]
      exact Fin.ext (by simpa using index_last)
    omega
  have pointX : -(3 * (height : ℝ)) - 1 <
      (topContourPoint height walk index).1 := by
    rw [topContourPoint_eq_walkArcPoint walk index (by omega)]
    by_cases index_zero : index.1 = 0
    · have index_eq : (⟨index.1, by omega⟩ : Fin (n + 3)) = 0 := Fin.ext index_zero
      rw [index_eq, walkArcPoint_zero]
      norm_num [scaledEdgeMidpoint, distinguishedStartEdge, originEdge,
        HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, origin, step,
        scaledVertexEmbedding, boolInt]
      have height_nonneg : (0 : ℝ) ≤ height := by positivity
      linarith
    · have interior := distinguishedWalkArcPoint_mem_midEdgeStripInterior_of_internal
        walkContained (index := ⟨index.1, by omega⟩)
          (by simpa only [Fin.val_mk] using index_zero)
          (by simpa only [Fin.val_mk] using (show index.1 ≠ n + 2 by omega))
      exact interior.1
  obtain ⟨scale, scale_pos, displacement⟩ := topCap_first_heading endEdgeTop
  rw [supportSucc, topContourPoint_walkEnd, topContourPoint_corner, displacement]
  have endX := topBoundaryMidpoint_on_leftFacet endEdgeTop
  have endX' :
      (scaledEdgeMidpoint (walk.endEdge (⟨0, 0, 0⟩ : HoneycombEdge))).1 =
        -(3 * (height : ℝ)) - 1 := by
    simpa [distinguishedStartEdge, originEdge, origin] using endX
  norm_num [cross, headingVector]
  apply mul_pos scale_pos
  nlinarith [pointX, endX']


theorem bottomContour_strictlySupported {n width height : ℕ} {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeBottom : IsBottomBoundaryEdge width height (walk.endEdge distinguishedStartEdge)) :
    @StrictlySupported (n + 3) (bottomContourPoint height walk)
      (⟨n + 2, by omega⟩ : Fin (n + 4)) (-1) := by
  intro index index_ne_support index_ne_corner
  have supportSucc : cyclicSucc (⟨n + 2, by omega⟩ : Fin (n + 4)) =
      Fin.last (n + 3) := by
    apply Fin.ext
    simp [cyclicSucc]
  have index_lt : index.1 < n + 2 := by
    have index_ne_first : index.1 ≠ n + 2 := by
      intro index_first
      exact index_ne_support (Fin.ext index_first)
    have index_ne_last : index.1 ≠ n + 3 := by
      intro index_last
      apply index_ne_corner
      rw [supportSucc]
      exact Fin.ext (by simpa using index_last)
    omega
  have pointY : -(3 * (height : ℝ)) - 1 <
      (bottomContourPoint height walk index).2 := by
    rw [bottomContourPoint_eq_walkArcPoint walk index (by omega)]
    by_cases index_zero : index.1 = 0
    · have index_eq : (⟨index.1, by omega⟩ : Fin (n + 3)) = 0 := Fin.ext index_zero
      rw [index_eq, walkArcPoint_zero]
      norm_num [scaledEdgeMidpoint, distinguishedStartEdge, originEdge,
        HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, origin, step,
        scaledVertexEmbedding, boolInt]
      have height_nonneg : (0 : ℝ) ≤ height := by positivity
      linarith
    · have interior := distinguishedWalkArcPoint_mem_midEdgeStripInterior_of_internal
        walkContained (index := ⟨index.1, by omega⟩)
          (by simpa only [Fin.val_mk] using index_zero)
          (by simpa only [Fin.val_mk] using (show index.1 ≠ n + 2 by omega))
      exact interior.2.1
  obtain ⟨scale, scale_pos, displacement⟩ := bottomCap_first_heading endEdgeBottom
  rw [supportSucc, bottomContourPoint_walkEnd, bottomContourPoint_corner, displacement]
  have endY := bottomBoundaryMidpoint_on_bottomFacet endEdgeBottom
  have endY' :
      (scaledEdgeMidpoint (walk.endEdge (⟨0, 0, 0⟩ : HoneycombEdge))).2 =
        -(3 * (height : ℝ)) - 1 := by
    simpa [distinguishedStartEdge, originEdge, origin] using endY
  norm_num [cross, headingVector]
  apply mul_pos scale_pos
  nlinarith [pointY, endY']


theorem rightContour_strictlySupported {n width height : ℕ} {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeRight : IsRightBoundaryEdge width height (walk.endEdge distinguishedStartEdge)) :
    @StrictlySupported (n + 4) (rightContourPoint width height walk)
      (⟨n + 3, by omega⟩ : Fin (n + 5)) 1 := by
  intro index index_ne_support index_ne_lower
  have supportSucc : cyclicSucc (⟨n + 3, by omega⟩ : Fin (n + 5)) =
      Fin.last (n + 4) := by
    apply Fin.ext
    simp [cyclicSucc]
  have index_lt : index.1 < n + 3 := by
    have index_ne_middle : index.1 ≠ n + 3 := by
      intro index_middle
      exact index_ne_support (Fin.ext index_middle)
    have index_ne_last : index.1 ≠ n + 4 := by
      intro index_last
      apply index_ne_lower
      rw [supportSucc]
      exact Fin.ext (by simpa using index_last)
    omega
  have pointX : -(3 * (height : ℝ)) - 1 <
      (rightContourPoint width height walk index).1 := by
    rw [rightContourPoint_eq_walkArcPoint walk index index_lt]
    by_cases index_zero : index.1 = 0
    · have index_eq : (⟨index.1, index_lt⟩ : Fin (n + 3)) = 0 := Fin.ext index_zero
      rw [index_eq, walkArcPoint_zero]
      norm_num [scaledEdgeMidpoint, distinguishedStartEdge, originEdge,
        HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, origin, step,
        scaledVertexEmbedding, boolInt]
      have height_nonneg : (0 : ℝ) ≤ height := by positivity
      linarith
    by_cases index_end : index.1 = n + 2
    · have index_eq : (⟨index.1, index_lt⟩ : Fin (n + 3)) = Fin.last (n + 2) :=
        Fin.ext (by simpa using index_end)
      rw [index_eq, walkArcPoint_last]
      have endMem := rightBoundaryMidpoint_mem_midEdgeStripCarrier endEdgeRight
      have endXLower : -(3 * (height : ℝ)) - 1 ≤
          (scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge)).1 := endMem.1
      have endXNe : (scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge)).1 ≠
          -(3 * (height : ℝ)) - 1 := by
        intro endX
        apply upperLeftCarrierCorner_ne_scaledEdgeMidpoint width height
          (walk.endEdge distinguishedStartEdge)
        apply Prod.ext
        · simpa [upperLeftCarrierCorner] using endX.symm
        · have endSum := rightBoundaryMidpoint_on_upperFacet endEdgeRight
          change 3 * (width : ℝ) + 3 * height + 5 =
            (scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge)).2
          nlinarith
      exact lt_of_le_of_ne endXLower endXNe.symm
    · have interior := distinguishedWalkArcPoint_mem_midEdgeStripInterior_of_internal
        walkContained (index := ⟨index.1, index_lt⟩)
          (by simpa using index_zero) (by simpa using index_end)
      exact interior.1
  obtain ⟨scale, scale_pos, displacement⟩ := rightCap_second_heading width height
  rw [supportSucc, rightContourPoint_upper, rightContourPoint_lower, displacement]
  norm_num [cross, headingVector, upperLeftCarrierCorner]
  apply mul_pos scale_pos
  linarith

@[simp] theorem length_alternatingHeadingCodes (side : Bool) (directions : List (Fin 3)) :
    (alternatingHeadingCodes side directions).length = directions.length := by
  induction directions generalizing side with
  | nil => rfl
  | cons d ds ih => simp [alternatingHeadingCodes, ih]

theorem get_alternatingHeadingCodes (side : Bool) (directions : List (Fin 3))
    (index : Fin directions.length) :
    (alternatingHeadingCodes side directions).get
        ⟨index.1, by rw [length_alternatingHeadingCodes]; exact index.2⟩ =
      honeycombHeadingCode
        (sideAfterDirections side (directions.take index.1))
        (directions.get index) := by
  induction directions generalizing side with
  | nil => exact Fin.elim0 index
  | cons direction directions ih =>
      refine Fin.cases ?_ (fun tailIndex => ?_) index
      · simp [alternatingHeadingCodes, sideAfterDirections]
      · simpa [alternatingHeadingCodes, sideAfterDirections] using ih (!side) tailIndex

@[simp] theorem sideAfterDirections_not_cons (side : Bool) (direction : Fin 3)
    (directions : List (Fin 3)) :
    sideAfterDirections (!side) (direction :: directions) =
      sideAfterDirections side directions := by
  simp [sideAfterDirections]
theorem walkArcSegmentHeadingCodes_eq {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) :
    List.ofFn (walkArcSegmentHeadingCode startEdge walk) =
      alternatingHeadingCodes (!(walk.startVertex startEdge).side)
        (startEdge.direction :: (List.ofFn walk.directions ++ [walk.endDirection])) := by
  apply List.ext_get
  · simp
  intro index left_lt right_lt
  rw [List.get_ofFn]
  let fullDirections := startEdge.direction :: (List.ofFn walk.directions ++ [walk.endDirection])
  let finIndex : Fin fullDirections.length := ⟨index, by simpa [fullDirections] using right_lt⟩
  have getAlt := get_alternatingHeadingCodes
    (!(walk.startVertex startEdge).side) fullDirections finIndex
  have right_get :
      (alternatingHeadingCodes (!(walk.startVertex startEdge).side)
          (startEdge.direction :: (List.ofFn walk.directions ++ [walk.endDirection]))).get
        ⟨index, right_lt⟩ =
      honeycombHeadingCode
        (sideAfterDirections (!(walk.startVertex startEdge).side)
          (fullDirections.take finIndex.1))
        (fullDirections.get finIndex) := by
    simpa [fullDirections, finIndex] using getAlt
  rw [right_get]
  have left_bound : index < n + 2 := by
    have left_lt' := left_lt
    simp only [List.length_ofFn] at left_lt'
    omega
  change walkArcSegmentHeadingCode startEdge walk ⟨index, left_bound⟩ = _
  rw [walkArcSegmentHeadingCode]
  by_cases index_zero : index = 0
  · subst index
    simp only [List.take_zero, sideAfterDirections, finIndex, fullDirections]
    simp
  by_cases index_last : index = n + 1
  · have endSide :
        sideAfterDirections (!(walk.startVertex startEdge).side)
            (fullDirections.take index) = (walk.endVertex startEdge).side := by
      rw [index_last]
      simp only [fullDirections]
      rw [List.take_cons (by omega)]
      rw [List.take_append_of_le_length (by simp)]
      rw [sideAfterDirections_not_cons]
      have take_eq : n + 1 - 1 = n := by omega
      rw [take_eq]
      have take_all : List.take n (List.ofFn walk.directions) =
          List.ofFn walk.directions := by
        exact List.take_of_length_le (by simp)
      rw [take_all]
      exact (walk_endVertex_side startEdge walk).symm
    have endDirectionGet : fullDirections.get finIndex = walk.endDirection := by
      simp [finIndex, fullDirections, index_last]
    simp only [dif_neg (by simpa using index_zero), dif_pos (by simpa using index_last)]
    rw [endSide, endDirectionGet]
  · let internalIndex : Fin n := ⟨index - 1, by omega⟩
    have internalSide :
        sideAfterDirections (!(walk.startVertex startEdge).side)
            (fullDirections.take index) =
          (vertexAtFrom (walk.startVertex startEdge) walk.directions
            internalIndex.castSucc).side := by
      have index_eq : index = internalIndex.1 + 1 := by
        dsimp [internalIndex]
        omega
      simp only [index_eq]
      simp only [fullDirections]
      rw [List.take_cons (by omega)]
      rw [List.take_append_of_le_length (by simp [internalIndex]; omega)]
      rw [sideAfterDirections_not_cons]
      simp [vertexAtFrom, endpointFrom_side, internalIndex]
    have internalDirectionGet : fullDirections.get finIndex = walk.directions internalIndex := by
      rw [List.get_eq_getElem]
      change getElem fullDirections index (by simpa [finIndex] using finIndex.isLt) = _
      have index_eq : index = internalIndex.1 + 1 := by
        dsimp [internalIndex]
        omega
      simp only [index_eq]
      simp only [fullDirections, List.getElem_cons_succ]
      rw [List.getElem_append_left (by simp only [List.length_ofFn]; omega)]
      rw [List.getElem_ofFn]
    simp only [dif_neg (by simpa using index_zero), dif_neg (by simpa using index_last)]
    rw [internalSide, internalDirectionGet]



private theorem leftContourHeadingCodes_eq {n : ℕ} (walk : MidEdgeWalkData n)
    (capCode : Fin 12) :
    List.ofFn (leftContourHeadingCode walk capCode) =
      List.ofFn (walkArcSegmentHeadingCode distinguishedStartEdge walk) ++ [capCode] := by
  apply List.ext_get
  · simp
  intro index left_lt right_lt
  rw [List.get_ofFn]
  by_cases index_walk : index < n + 2
  · rw [List.get_eq_getElem]
    rw [List.getElem_append_left (by simp only [List.length_ofFn]; omega)]
    rw [List.getElem_ofFn]
    simp [leftContourHeadingCode, index_walk]
  · have index_last : index = n + 2 := by
      have left_lt' := left_lt
      simp only [List.length_ofFn] at left_lt'
      omega
    rw [List.get_eq_getElem]
    rw [List.getElem_append_right (by simp; omega)]
    subst index
    simp [leftContourHeadingCode]

private theorem rightContourHeadingCodes_eq {n : ℕ} (walk : MidEdgeWalkData n) :
    List.ofFn (rightContourHeadingCode walk) =
      List.ofFn (walkArcSegmentHeadingCode distinguishedStartEdge walk) ++ [3, 7, 9] := by
  apply List.ext_get
  · simp
  intro index left_lt right_lt
  rw [List.get_ofFn]
  by_cases index_walk : index < n + 2
  · rw [List.get_eq_getElem]
    rw [List.getElem_append_left (by simp only [List.length_ofFn]; omega)]
    rw [List.getElem_ofFn]
    simp [rightContourHeadingCode, index_walk]
  · have index_cases : index = n + 2 ∨ index = n + 3 ∨ index = n + 4 := by
      have left_lt' := left_lt
      simp only [List.length_ofFn] at left_lt'
      omega
    rw [List.get_eq_getElem]
    rw [List.getElem_append_right (by simp; omega)]
    rcases index_cases with rfl | rfl | rfl <;>
      simp [rightContourHeadingCode]

private theorem topContourHeadingCodes_eq {n : ℕ} (walk : MidEdgeWalkData n) :
    List.ofFn (topContourHeadingCode walk) =
      List.ofFn (walkArcSegmentHeadingCode distinguishedStartEdge walk) ++ [7, 9] := by
  apply List.ext_get
  · simp
  intro index left_lt right_lt
  rw [List.get_ofFn]
  by_cases index_walk : index < n + 2
  · rw [List.get_eq_getElem]
    rw [List.getElem_append_left (by simp only [List.length_ofFn]; omega)]
    rw [List.getElem_ofFn]
    simp [topContourHeadingCode, index_walk]
  · have index_cases : index = n + 2 ∨ index = n + 3 := by
      have left_lt' := left_lt
      simp only [List.length_ofFn] at left_lt'
      omega
    rw [List.get_eq_getElem]
    rw [List.getElem_append_right (by simp; omega)]
    rcases index_cases with rfl | rfl <;>
      simp [topContourHeadingCode]

private theorem bottomContourHeadingCodes_eq {n : ℕ} (walk : MidEdgeWalkData n) :
    List.ofFn (bottomContourHeadingCode walk) =
      List.ofFn (walkArcSegmentHeadingCode distinguishedStartEdge walk) ++ [5, 3] := by
  apply List.ext_get
  · simp
  intro index left_lt right_lt
  rw [List.get_ofFn]
  by_cases index_walk : index < n + 2
  · rw [List.get_eq_getElem]
    rw [List.getElem_append_left (by simp only [List.length_ofFn]; omega)]
    rw [List.getElem_ofFn]
    simp [bottomContourHeadingCode, index_walk]
  · have index_cases : index = n + 2 ∨ index = n + 3 := by
      have left_lt' := left_lt
      simp only [List.length_ofFn] at left_lt'
      omega
    rw [List.get_eq_getElem]
    rw [List.getElem_append_right (by simp; omega)]
    rcases index_cases with rfl | rfl <;>
      simp [bottomContourHeadingCode]

theorem headingTurnCount_append_of_nonempty
    (codes : List (Fin 12)) (first : Fin 12) (rest : List (Fin 12))
    (codes_ne : codes ≠ []) :
    headingTurnCount (codes ++ first :: rest) =
      headingTurnCount codes + headingTurn (codes.getLast codes_ne) first +
        headingTurnCount (first :: rest) := by
  induction codes with
  | nil => contradiction
  | cons code codes ih =>
      cases codes with
      | nil => simp [headingTurnCount]
      | cons next tail =>
          rw [show (code :: next :: tail) ++ first :: rest =
            code :: ((next :: tail) ++ first :: rest) by rfl]
          rw [show headingTurnCount (code :: ((next :: tail) ++ first :: rest)) =
            headingTurn code next + headingTurnCount ((next :: tail) ++ first :: rest) by rfl]
          rw [show headingTurnCount (code :: next :: tail) =
            headingTurn code next + headingTurnCount (next :: tail) by rfl]
          rw [ih (by simp)]
          simp only [List.getLast_cons (by simp : (next :: tail) ≠ [])]
          ring


def cyclicHeadingTurnCount {size : ℕ} (codes : Fin (size + 1) → Fin 12) : ℤ :=
  headingTurnCount (List.ofFn codes ++ [codes 0])

theorem rightCyclicHeadingTurnCount_eq {n width height : ℕ}
    {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeRight : IsRightBoundaryEdge width height (walk.endEdge distinguishedStartEdge)) :
    cyclicHeadingTurnCount (rightContourHeadingCode walk) =
      midEdgeHeadingTurnCount distinguishedStartEdge walk + 12 := by
  have startSide := contained_distinguishedStart_startVertex_side walkContained
  have endSide := endVertex_side_of_rightBoundary walkContained endEdgeRight
  have endDirection : walk.endDirection = 0 := by
    simpa [MidEdgeWalkData.endEdge] using isRightBoundaryEdge_direction endEdgeRight
  let walkCodes := List.ofFn (walkArcSegmentHeadingCode distinguishedStartEdge walk)
  have walkCodes_ne : walkCodes ≠ [] := by simp [walkCodes]
  have endSide' :
      (walk.endVertex (⟨0, 0, 0⟩ : HoneycombEdge)).side = false := by
    simpa [distinguishedStartEdge, originEdge, origin] using endSide
  have startSide' :
      (walk.startVertex (⟨0, 0, 0⟩ : HoneycombEdge)).side = true := by
    simpa [distinguishedStartEdge, originEdge, origin] using startSide
  have walkCodes_last : walkCodes.getLast walkCodes_ne = 0 := by
    change (List.ofFn (walkArcSegmentHeadingCode distinguishedStartEdge walk)).getLast
      (by simp) = 0
    rw [List.getLast_ofFn]
    change walkArcSegmentHeadingCode distinguishedStartEdge walk (Fin.last (n + 1)) = 0
    simp [walkArcSegmentHeadingCode, endSide', endDirection, honeycombHeadingCode,
      distinguishedStartEdge, originEdge, origin]
  have firstCode : rightContourHeadingCode walk 0 = 0 := by
    simp only [rightContourHeadingCode, walkArcSegmentHeadingCode]
    change honeycombHeadingCode (!(walk.startVertex (⟨0, 0, 0⟩ : HoneycombEdge)).side) 0 = 0
    rw [startSide']
    norm_num [honeycombHeadingCode]
  rw [cyclicHeadingTurnCount, rightContourHeadingCodes_eq, firstCode]
  rw [List.append_assoc]
  simp only [List.cons_append, List.nil_append]
  change headingTurnCount (walkCodes ++ [3, 7, 9, 0]) = _
  rw [headingTurnCount_append_of_nonempty walkCodes 3 [7, 9, 0] walkCodes_ne]
  rw [walkCodes_last]
  rw [show headingTurnCount [3, 7, 9, 0] =
    headingTurn 3 7 + headingTurn 7 9 + headingTurn 9 0 by rfl]
  have capContribution := rightCap_heading_contribution
  ring_nf at capContribution ⊢
  rw [capContribution]
  change 12 + headingTurnCount
    (List.ofFn (walkArcSegmentHeadingCode distinguishedStartEdge walk)) = _
  rw [walkArcSegmentHeadingCodes_eq]
  rfl


theorem topCyclicHeadingTurnCount_eq {n width height : ℕ}
    {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeTop : IsTopBoundaryEdge width height (walk.endEdge distinguishedStartEdge)) :
    cyclicHeadingTurnCount (topContourHeadingCode walk) =
      midEdgeHeadingTurnCount distinguishedStartEdge walk + 8 := by
  have startSide := contained_distinguishedStart_startVertex_side walkContained
  have endSide := endVertex_side_of_topBoundary walkContained endEdgeTop
  have endDirection : walk.endDirection = 1 := by
    simpa [MidEdgeWalkData.endEdge] using isTopBoundaryEdge_direction endEdgeTop
  let walkCodes := List.ofFn (walkArcSegmentHeadingCode distinguishedStartEdge walk)
  have walkCodes_ne : walkCodes ≠ [] := by simp [walkCodes]
  have endSide' :
      (walk.endVertex (⟨0, 0, 0⟩ : HoneycombEdge)).side = false := by
    simpa [distinguishedStartEdge, originEdge, origin] using endSide
  have startSide' :
      (walk.startVertex (⟨0, 0, 0⟩ : HoneycombEdge)).side = true := by
    simpa [distinguishedStartEdge, originEdge, origin] using startSide
  have walkCodes_last : walkCodes.getLast walkCodes_ne = 4 := by
    change (List.ofFn (walkArcSegmentHeadingCode distinguishedStartEdge walk)).getLast
      (by simp) = 4
    rw [List.getLast_ofFn]
    change walkArcSegmentHeadingCode distinguishedStartEdge walk (Fin.last (n + 1)) = 4
    simp [walkArcSegmentHeadingCode, endSide', endDirection, honeycombHeadingCode,
      distinguishedStartEdge, originEdge, origin]
  have firstCode : topContourHeadingCode walk 0 = 0 := by
    simp only [topContourHeadingCode, walkArcSegmentHeadingCode]
    change honeycombHeadingCode (!(walk.startVertex (⟨0, 0, 0⟩ : HoneycombEdge)).side) 0 = 0
    rw [startSide']
    norm_num [honeycombHeadingCode]
  rw [cyclicHeadingTurnCount, topContourHeadingCodes_eq, firstCode]
  rw [List.append_assoc]
  simp only [List.cons_append, List.nil_append]
  change headingTurnCount (walkCodes ++ [7, 9, 0]) = _
  rw [headingTurnCount_append_of_nonempty walkCodes 7 [9, 0] walkCodes_ne]
  rw [walkCodes_last]
  rw [show headingTurnCount [7, 9, 0] = headingTurn 7 9 + headingTurn 9 0 by rfl]
  have capContribution := topCap_heading_contribution
  ring_nf at capContribution ⊢
  rw [capContribution]
  change 8 + headingTurnCount
    (List.ofFn (walkArcSegmentHeadingCode distinguishedStartEdge walk)) = _
  rw [walkArcSegmentHeadingCodes_eq]
  rfl


theorem bottomCyclicHeadingTurnCount_eq {n width height : ℕ}
    {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeBottom : IsBottomBoundaryEdge width height (walk.endEdge distinguishedStartEdge)) :
    cyclicHeadingTurnCount (bottomContourHeadingCode walk) =
      midEdgeHeadingTurnCount distinguishedStartEdge walk - 8 := by
  have startSide := contained_distinguishedStart_startVertex_side walkContained
  have endSide := endVertex_side_of_bottomBoundary walkContained endEdgeBottom
  have endDirection : walk.endDirection = 2 := by
    simpa [MidEdgeWalkData.endEdge] using isBottomBoundaryEdge_direction endEdgeBottom
  let walkCodes := List.ofFn (walkArcSegmentHeadingCode distinguishedStartEdge walk)
  have walkCodes_ne : walkCodes ≠ [] := by simp [walkCodes]
  have endSide' :
      (walk.endVertex (⟨0, 0, 0⟩ : HoneycombEdge)).side = false := by
    simpa [distinguishedStartEdge, originEdge, origin] using endSide
  have startSide' :
      (walk.startVertex (⟨0, 0, 0⟩ : HoneycombEdge)).side = true := by
    simpa [distinguishedStartEdge, originEdge, origin] using startSide
  have walkCodes_last : walkCodes.getLast walkCodes_ne = 8 := by
    change (List.ofFn (walkArcSegmentHeadingCode distinguishedStartEdge walk)).getLast
      (by simp) = 8
    rw [List.getLast_ofFn]
    change walkArcSegmentHeadingCode distinguishedStartEdge walk (Fin.last (n + 1)) = 8
    simp [walkArcSegmentHeadingCode, endSide', endDirection, honeycombHeadingCode,
      distinguishedStartEdge, originEdge, origin]
  have firstCode : bottomContourHeadingCode walk 0 = 0 := by
    simp only [bottomContourHeadingCode, walkArcSegmentHeadingCode]
    change honeycombHeadingCode (!(walk.startVertex (⟨0, 0, 0⟩ : HoneycombEdge)).side) 0 = 0
    rw [startSide']
    norm_num [honeycombHeadingCode]
  rw [cyclicHeadingTurnCount, bottomContourHeadingCodes_eq, firstCode]
  rw [List.append_assoc]
  simp only [List.cons_append, List.nil_append]
  change headingTurnCount (walkCodes ++ [5, 3, 0]) = _
  rw [headingTurnCount_append_of_nonempty walkCodes 5 [3, 0] walkCodes_ne]
  rw [walkCodes_last]
  rw [show headingTurnCount [5, 3, 0] = headingTurn 5 3 + headingTurn 3 0 by rfl]
  have capContribution := bottomCap_heading_contribution
  ring_nf at capContribution ⊢
  rw [capContribution]
  change -8 + headingTurnCount
    (List.ofFn (walkArcSegmentHeadingCode distinguishedStartEdge walk)) = _
  rw [walkArcSegmentHeadingCodes_eq]
  rfl


theorem leftCyclicHeadingTurnCount_eq {n width height : ℕ}
    {walk : MidEdgeWalkData n} {capCode : Fin 12}
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeLeft : IsLeftBoundaryEdge width height (walk.endEdge distinguishedStartEdge))
    (capCode_cases : capCode = 9 ∨ capCode = 3) :
    cyclicHeadingTurnCount (leftContourHeadingCode walk capCode) =
      midEdgeHeadingTurnCount distinguishedStartEdge walk +
        if capCode = 9 then 6 else -6 := by
  have startSide := contained_distinguishedStart_startVertex_side walkContained
  have endSide := endVertex_side_of_leftBoundary walkContained endEdgeLeft
  have endDirection : walk.endDirection = 0 := by
    simpa [MidEdgeWalkData.endEdge] using isLeftBoundaryEdge_direction endEdgeLeft
  let walkCodes := List.ofFn (walkArcSegmentHeadingCode distinguishedStartEdge walk)
  have walkCodes_ne : walkCodes ≠ [] := by simp [walkCodes]
  have endSide' :
      (walk.endVertex (⟨0, 0, 0⟩ : HoneycombEdge)).side = true := by
    simpa [distinguishedStartEdge, originEdge, origin] using endSide
  have startSide' :
      (walk.startVertex (⟨0, 0, 0⟩ : HoneycombEdge)).side = true := by
    simpa [distinguishedStartEdge, originEdge, origin] using startSide
  have walkCodes_last : walkCodes.getLast walkCodes_ne = 6 := by
    change (List.ofFn (walkArcSegmentHeadingCode distinguishedStartEdge walk)).getLast
      (by simp) = 6
    rw [List.getLast_ofFn]
    change walkArcSegmentHeadingCode distinguishedStartEdge walk (Fin.last (n + 1)) = 6
    simp [walkArcSegmentHeadingCode, endSide', endDirection, honeycombHeadingCode,
      distinguishedStartEdge, originEdge, origin]
  have firstCode : leftContourHeadingCode walk capCode 0 = 0 := by
    simp only [leftContourHeadingCode, walkArcSegmentHeadingCode]
    change honeycombHeadingCode (!(walk.startVertex (⟨0, 0, 0⟩ : HoneycombEdge)).side) 0 = 0
    rw [startSide']
    norm_num [honeycombHeadingCode]
  rw [cyclicHeadingTurnCount, leftContourHeadingCodes_eq, firstCode]
  rw [List.append_assoc]
  simp only [List.cons_append, List.nil_append]
  change headingTurnCount (walkCodes ++ [capCode, 0]) = _
  rw [headingTurnCount_append_of_nonempty walkCodes capCode [0] walkCodes_ne]
  rw [walkCodes_last]
  rw [show headingTurnCount [capCode, 0] = headingTurn capCode 0 by
    simp [headingTurnCount]]
  rcases capCode_cases with rfl | rfl
  · have capContribution := leftCap_heading_contribution_above
    ring_nf at capContribution ⊢
    rw [capContribution]
    change 6 + headingTurnCount
      (List.ofFn (walkArcSegmentHeadingCode distinguishedStartEdge walk)) = _
    rw [walkArcSegmentHeadingCodes_eq]
    simp [midEdgeHeadingTurnCount]
    ring
  · have capContribution := leftCap_heading_contribution_below
    ring_nf at capContribution ⊢
    rw [capContribution]
    change -6 + headingTurnCount
      (List.ofFn (walkArcSegmentHeadingCode distinguishedStartEdge walk)) = _
    rw [walkArcSegmentHeadingCodes_eq]
    simp [midEdgeHeadingTurnCount]
    ring


open Submission.Phase
noncomputable def scaledToComplex (point : ℝ × ℝ) : ℂ :=
  ((point.1 + point.2) / 2 : ℝ) +
    ((Real.sqrt 3 * (point.2 - point.1) / 6 : ℝ) : ℂ) * Complex.I

noncomputable def principalTurn (left right : ℝ × ℝ) : ℝ :=
  Complex.arg (starRingEnd ℂ (scaledToComplex left) * scaledToComplex right)

theorem scaledToComplex_eq_zero_iff (point : ℝ × ℝ) :
    scaledToComplex point = 0 ↔ point = 0 := by
  constructor
  · intro pointZero
    have realZero := congrArg Complex.re pointZero
    have imagZero := congrArg Complex.im pointZero
    simp [scaledToComplex] at realZero imagZero
    have sqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    apply Prod.ext <;> dsimp
    · nlinarith
    · nlinarith
  · rintro rfl
    simp [scaledToComplex]


theorem principalTurn_coe_angle {left right : ℝ × ℝ}
    (left_ne : left ≠ 0) (right_ne : right ≠ 0) :
    (principalTurn left right : Real.Angle) =
      -(Complex.arg (scaledToComplex left) : Real.Angle) +
        (Complex.arg (scaledToComplex right) : Real.Angle) := by
  have mappedLeft_ne : scaledToComplex left ≠ 0 :=
    (scaledToComplex_eq_zero_iff left).not.mpr left_ne
  have mappedRight_ne : scaledToComplex right ≠ 0 :=
    (scaledToComplex_eq_zero_iff right).not.mpr right_ne
  rw [principalTurn, Complex.arg_mul_coe_angle]
  · rw [Complex.arg_conj_coe_angle]
  · simpa using mappedLeft_ne
  · exact mappedRight_ne


theorem cyclicSucc_eq_finRotate {size : ℕ} (index : Fin (size + 1)) :
    cyclicSucc index = finRotate (size + 1) index := by
  cases size with
  | zero =>
      apply Fin.ext
      simp
  | succ size =>
      rw [finRotate_apply]
      apply Fin.ext
      simp only [Fin.add_def, Fin.val_one]
      by_cases index_lt : index.1 < size + 1
      · rw [cyclicSucc, dif_pos (by omega), Fin.val_mk,
          Nat.mod_eq_of_lt (by omega)]
      · have index_eq : index.1 = size + 1 := by omega
        rw [cyclicSucc, dif_neg (by omega)]
        simp [index_eq]


theorem cyclic_principalTurn_coe_sum_eq_zero {size : ℕ}
    (edges : Fin (size + 1) → ℝ × ℝ)
    (edges_ne : ∀ index, edges index ≠ 0) :
    ((∑ index, principalTurn (edges index) (edges (cyclicSucc index))) : Real.Angle) = 0 := by
  simp_rw [principalTurn_coe_angle (edges_ne _) (edges_ne _)]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have rotatedSum :
      ∑ index, (Complex.arg (scaledToComplex (edges (cyclicSucc index))) : Real.Angle) =
        ∑ index, (Complex.arg (scaledToComplex (edges index)) : Real.Angle) := by
    simp_rw [cyclicSucc_eq_finRotate]
    exact Equiv.sum_comp (finRotate (size + 1))
      (fun index => (Complex.arg (scaledToComplex (edges index)) : Real.Angle))
  rw [rotatedSum]
  simp


theorem cyclic_principalTurn_quantized {size : ℕ}
    (edges : Fin (size + 1) → ℝ × ℝ)
    (edges_ne : ∀ index, edges index ≠ 0) :
    ∃ turns : ℤ,
      ∑ index, principalTurn (edges index) (edges (cyclicSucc index)) =
        turns * (2 * Real.pi) := by
  have coeZero := cyclic_principalTurn_coe_sum_eq_zero edges edges_ne
  have coeZero' : Real.Angle.coeHom
      (∑ index, principalTurn (edges index) (edges (cyclicSucc index))) = 0 := by
    rw [map_sum]
    exact coeZero
  change ((∑ index, principalTurn (edges index) (edges (cyclicSucc index)) : ℝ) :
    Real.Angle) = 0 at coeZero'
  rw [Real.Angle.coe_eq_zero_iff] at coeZero'
  obtain ⟨turns, turnsEq⟩ := coeZero'
  refine ⟨turns, ?_⟩
  rw [← turnsEq]
  ring



theorem scaledToComplex_smul (scale : ℝ) (point : ℝ × ℝ) :
    scaledToComplex (scale • point) = (scale : ℂ) * scaledToComplex point := by
  apply Complex.ext <;> simp [scaledToComplex] <;> ring


theorem scaledToComplex_add (left right : ℝ × ℝ) :
    scaledToComplex (left + right) = scaledToComplex left + scaledToComplex right := by
  apply Complex.ext <;> simp [scaledToComplex] <;> ring


theorem scaledToComplex_sub (left right : ℝ × ℝ) :
    scaledToComplex (left - right) = scaledToComplex left - scaledToComplex right := by
  apply Complex.ext <;> simp [scaledToComplex] <;> ring


theorem scaledToComplex_cross_im (left right : ℝ × ℝ) :
    (starRingEnd ℂ (scaledToComplex left) * scaledToComplex right).im =
      Real.sqrt 3 / 6 * cross left right := by
  have left_re : (scaledToComplex left).re = (left.1 + left.2) / 2 := by
    norm_num [scaledToComplex]
  have left_im : (scaledToComplex left).im = Real.sqrt 3 * (left.2 - left.1) / 6 := by
    norm_num [scaledToComplex]
  have right_re : (scaledToComplex right).re = (right.1 + right.2) / 2 := by
    norm_num [scaledToComplex]
  have right_im : (scaledToComplex right).im = Real.sqrt 3 * (right.2 - right.1) / 6 := by
    norm_num [scaledToComplex]
  rw [Complex.mul_im, Complex.conj_re, Complex.conj_im,
    left_re, left_im, right_re, right_im]
  simp only [cross]
  ring


def polygonEdge {size : ℕ} (points : Fin (size + 1) → ℝ × ℝ)
    (index : Fin (size + 1)) : ℝ × ℝ :=
  points (cyclicSucc index) - points index


theorem polygonEdge_ne_zero_of_injective {size : ℕ}
    {points : Fin (size + 1) → ℝ × ℝ} (size_pos : 0 < size)
    (points_injective : Function.Injective points) (index : Fin (size + 1)) :
    polygonEdge points index ≠ 0 := by
  intro edge_zero
  have points_eq : points (cyclicSucc index) = points index := by
    apply sub_eq_zero.mp
    exact edge_zero
  exact cyclicSucc_ne_self size_pos index (points_injective points_eq)


theorem cyclicSegmentSimple_polygonEdge_ne_zero {size : ℕ}
    {points : Fin (size + 1) → ℝ × ℝ} (size_pos : 0 < size)
    (simple : CyclicSegmentSimple points) (index : Fin (size + 1)) :
    polygonEdge points index ≠ 0 :=
  polygonEdge_ne_zero_of_injective size_pos simple.1 index


theorem polygon_principalTurn_quantized {size : ℕ}
    {points : Fin (size + 1) → ℝ × ℝ} (size_pos : 0 < size)
    (simple : CyclicSegmentSimple points) :
    ∃ turns : ℤ,
      ∑ index, principalTurn (polygonEdge points index)
          (polygonEdge points (cyclicSucc index)) =
        turns * (2 * Real.pi) := by
  apply cyclic_principalTurn_quantized
  exact cyclicSegmentSimple_polygonEdge_ne_zero size_pos simple



theorem continuous_scaledToComplex {α : Type*} [TopologicalSpace α]
    {point : α → ℝ × ℝ} (point_continuous : Continuous point) :
    Continuous fun value => scaledToComplex (point value) := by
  unfold scaledToComplex
  fun_prop


theorem continuous_principalTurn {α : Type*} [TopologicalSpace α]
    {left right : α → ℝ × ℝ} (left_continuous : Continuous left)
    (right_continuous : Continuous right)
    (turn_mem_slitPlane : ∀ value,
      starRingEnd ℂ (scaledToComplex (left value)) * scaledToComplex (right value) ∈
        Complex.slitPlane) :
    Continuous fun value => principalTurn (left value) (right value) := by
  apply Complex.continuousOn_arg.comp_continuous
  · exact (continuous_scaledToComplex left_continuous).star.mul
      (continuous_scaledToComplex right_continuous)
  · exact turn_mem_slitPlane


theorem continuous_cyclicPrincipalTurnSum {α : Type*} [TopologicalSpace α]
    {size : ℕ} {edges : α → Fin (size + 1) → ℝ × ℝ}
    (edge_continuous : ∀ index, Continuous fun value => edges value index)
    (turn_mem_slitPlane : ∀ value index,
      starRingEnd ℂ (scaledToComplex (edges value index)) *
          scaledToComplex (edges value (cyclicSucc index)) ∈ Complex.slitPlane) :
    Continuous fun value =>
      ∑ index, principalTurn (edges value index) (edges value (cyclicSucc index)) := by
  apply continuous_finsetSum
  intro index _
  exact continuous_principalTurn (edge_continuous index)
    (edge_continuous (cyclicSucc index)) (fun value => turn_mem_slitPlane value index)


theorem cyclicPrincipalTurnSum_eq_of_continuous {α : Type*} [TopologicalSpace α]
    [PreconnectedSpace α] {size : ℕ} {edges : α → Fin (size + 1) → ℝ × ℝ}
    (edge_continuous : ∀ index, Continuous fun value => edges value index)
    (edge_ne : ∀ value index, edges value index ≠ 0)
    (turn_mem_slitPlane : ∀ value index,
      starRingEnd ℂ (scaledToComplex (edges value index)) *
          scaledToComplex (edges value (cyclicSucc index)) ∈ Complex.slitPlane)
    (left right : α) :
    (∑ index, principalTurn (edges left index) (edges left (cyclicSucc index))) =
      ∑ index, principalTurn (edges right index) (edges right (cyclicSucc index)) := by
  let turnSum : α → ℝ := fun value =>
    ∑ index, principalTurn (edges value index) (edges value (cyclicSucc index))
  have turnSum_continuous : Continuous turnSum :=
    continuous_cyclicPrincipalTurnSum edge_continuous turn_mem_slitPlane
  have turnSum_mem : ∀ value, turnSum value ∈ AddSubgroup.zmultiples (2 * Real.pi) := by
    intro value
    rw [AddSubgroup.mem_zmultiples_iff]
    obtain ⟨turns, turns_eq⟩ := cyclic_principalTurn_quantized (edges value) (edge_ne value)
    refine ⟨turns, ?_⟩
    simpa [turnSum, zsmul_eq_mul] using turns_eq.symm
  let quantizedTurnSum : α → AddSubgroup.zmultiples (2 * Real.pi) :=
    fun value => ⟨turnSum value, turnSum_mem value⟩
  have quantized_continuous : Continuous quantizedTurnSum :=
    turnSum_continuous.subtype_mk turnSum_mem
  have constant := isPreconnected_univ.constant quantized_continuous.continuousOn
    (Set.mem_univ left) (Set.mem_univ right)
  exact congrArg Subtype.val constant
noncomputable def headingNormalizationScale (code : Fin 12) : ℝ :=
  if code.1 % 2 = 0 then 1 else Real.sqrt 3

noncomputable def normalizedHeading (code : Fin 12) : ℂ :=
  (headingNormalizationScale code : ℂ) * scaledToComplex (headingVector code)

private theorem sqrt_three_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private theorem sqrt_three_cube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
  calc
    Real.sqrt 3 ^ 3 = (Real.sqrt 3 * Real.sqrt 3) * Real.sqrt 3 := by ring
    _ = 3 * Real.sqrt 3 := by rw [sqrt_three_sq]

theorem cis_pi_div_six :
    cis (Real.pi / 6) =
      (Real.sqrt 3 / 2 : ℝ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [cis_eq_cos_add_sin_mul_I, Real.cos_pi_div_six, Real.sin_pi_div_six]


theorem normalizedHeading_zero : normalizedHeading 0 = 1 := by
  norm_num [normalizedHeading, headingNormalizationScale, scaledToComplex, headingVector]


theorem normalizedHeading_succ (code : Fin 11) :
    normalizedHeading code.succ = normalizedHeading code.castSucc * cis (Real.pi / 6) := by
  rw [cis_pi_div_six]
  fin_cases code <;> apply Complex.ext <;>
    norm_num [normalizedHeading, headingNormalizationScale, scaledToComplex, headingVector,
      Complex.mul_re, Complex.mul_im] <;>
    ring_nf at * <;> nlinarith [sqrt_three_sq, sqrt_three_cube]


theorem normalizedHeading_eq_cis (code : Fin 12) :
    normalizedHeading code = cis ((code.1 : ℝ) * Real.pi / 6) := by
  induction code using Fin.induction with
  | zero =>
      rw [normalizedHeading_zero]
      simp [cis]
  | succ code ih =>
      rw [normalizedHeading_succ, ih, ← cis_add]
      congr 1
      simp only [Fin.val_castSucc, Fin.val_succ]
      push_cast
      ring
theorem headingTurn_bounds : ∀ incoming outgoing : Fin 12,
    (-5 : ℤ) ≤ headingTurn incoming outgoing ∧ headingTurn incoming outgoing ≤ 6 := by
  decide


theorem headingTurn_integer_lift (incoming outgoing : Fin 12) :
    ∃ turns : ℤ,
      (outgoing.1 : ℤ) - incoming.1 = headingTurn incoming outgoing + 12 * turns := by
  let difference := (outgoing.1 : ℤ) - incoming.1
  have division := Int.ediv_mul_add_emod difference 12
  unfold headingTurn
  dsimp only
  split_ifs with difference_le
  · refine ⟨difference / 12, ?_⟩
    dsimp [difference] at division ⊢
    linarith
  · refine ⟨difference / 12 + 1, ?_⟩
    dsimp [difference] at division ⊢
    linarith


theorem headingTurn_toIocMod (incoming outgoing : Fin 12) :
    toIocMod Real.two_pi_pos (-Real.pi)
        (((outgoing.1 : ℝ) - incoming.1) * Real.pi / 6) =
      (headingTurn incoming outgoing : ℝ) * Real.pi / 6 := by
  rw [toIocMod_eq_iff]
  constructor
  · obtain ⟨lower, upper⟩ := headingTurn_bounds incoming outgoing
    have lower_real : (-5 : ℝ) ≤ (headingTurn incoming outgoing : ℝ) := by
      exact_mod_cast lower
    have upper_real : (headingTurn incoming outgoing : ℝ) ≤ 6 := by
      exact_mod_cast upper
    constructor
    · have positiveProduct : 0 <
          ((headingTurn incoming outgoing : ℝ) + 6) * Real.pi :=
        mul_pos (by linarith) Real.pi_pos
      nlinarith
    · have nonnegativeProduct : 0 ≤
          (6 - (headingTurn incoming outgoing : ℝ)) * Real.pi :=
        mul_nonneg (by linarith) Real.pi_pos.le
      nlinarith
  · obtain ⟨turns, lift⟩ := headingTurn_integer_lift incoming outgoing
    refine ⟨turns, ?_⟩
    have lift_real : (outgoing.1 : ℝ) - incoming.1 =
        (headingTurn incoming outgoing : ℝ) + 12 * turns := by
      exact_mod_cast lift
    rw [lift_real]
    simp only [zsmul_eq_mul]
    ring

theorem headingNormalizationScale_pos (code : Fin 12) :
    0 < headingNormalizationScale code := by
  unfold headingNormalizationScale
  split
  · norm_num
  · exact Real.sqrt_pos.2 (by norm_num)


theorem normalizedHeading_turn_product (incoming outgoing : Fin 12) :
    starRingEnd ℂ (normalizedHeading incoming) * normalizedHeading outgoing =
      cis (((outgoing.1 : ℝ) - incoming.1) * Real.pi / 6) := by
  rw [normalizedHeading_eq_cis, normalizedHeading_eq_cis, cis_neg, ← cis_add]
  congr 1
  ring


theorem principalTurn_headingVector (incoming outgoing : Fin 12) :
    principalTurn (headingVector incoming) (headingVector outgoing) =
      (headingTurn incoming outgoing : ℝ) * Real.pi / 6 := by
  let scale := headingNormalizationScale incoming * headingNormalizationScale outgoing
  have scale_pos : 0 < scale :=
    mul_pos (headingNormalizationScale_pos incoming) (headingNormalizationScale_pos outgoing)
  have product_eq :
      starRingEnd ℂ (normalizedHeading incoming) * normalizedHeading outgoing =
        (scale : ℂ) *
          (starRingEnd ℂ (scaledToComplex (headingVector incoming)) *
            scaledToComplex (headingVector outgoing)) := by
    apply Complex.ext <;>
      simp [normalizedHeading, scale, Complex.mul_re, Complex.mul_im] <;>
      ring
  have arg_scale := Complex.arg_real_mul
    (starRingEnd ℂ (scaledToComplex (headingVector incoming)) *
      scaledToComplex (headingVector outgoing)) scale_pos
  rw [← product_eq] at arg_scale
  rw [principalTurn, ← arg_scale, normalizedHeading_turn_product, cis,
    Complex.arg_exp_mul_I, headingTurn_toIocMod]


theorem principalTurn_smul_headingVector (incoming outgoing : Fin 12)
    {leftScale rightScale : ℝ} (leftScale_pos : 0 < leftScale)
    (rightScale_pos : 0 < rightScale) :
    principalTurn (leftScale • headingVector incoming)
        (rightScale • headingVector outgoing) =
      (headingTurn incoming outgoing : ℝ) * Real.pi / 6 := by
  have scale_pos : 0 < leftScale * rightScale := mul_pos leftScale_pos rightScale_pos
  have product_eq :
      starRingEnd ℂ (scaledToComplex (leftScale • headingVector incoming)) *
          scaledToComplex (rightScale • headingVector outgoing) =
        ((leftScale * rightScale : ℝ) : ℂ) *
          (starRingEnd ℂ (scaledToComplex (headingVector incoming)) *
            scaledToComplex (headingVector outgoing)) := by
    rw [scaledToComplex_smul, scaledToComplex_smul]
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im] <;>
      ring
  rw [principalTurn, product_eq, Complex.arg_real_mul _ scale_pos]
  simpa only [principalTurn] using principalTurn_headingVector incoming outgoing

lemma headingTurnCount_ofFn_succ {size : ℕ} (codes : Fin (size + 2) → Fin 12) :
    headingTurnCount (List.ofFn codes) =
      headingTurn (codes 0) (codes 1) +
        headingTurnCount (List.ofFn (fun index : Fin (size + 1) => codes index.succ)) := by
  simp only [List.ofFn_succ, headingTurnCount]
  congr 2

lemma headingTurnCount_ofFn_eq_sum : ∀ {size : ℕ} (codes : Fin (size + 1) → Fin 12),
    headingTurnCount (List.ofFn codes) =
      ∑ index : Fin size, headingTurn (codes index.castSucc) (codes index.succ) := by
  intro size
  induction size with
  | zero =>
      intro codes
      simp [List.ofFn_succ, headingTurnCount]
  | succ size ih =>
      intro codes
      rw [headingTurnCount_ofFn_succ]
      rw [ih]
      rw [Fin.sum_univ_succ]
      congr 1

theorem cyclicHeadingTurnCount_eq_sum {size : ℕ} (codes : Fin (size + 1) → Fin 12) :
    cyclicHeadingTurnCount codes =
      ∑ index, headingTurn (codes index) (codes (cyclicSucc index)) := by
  rw [cyclicHeadingTurnCount]
  rw [headingTurnCount_append_of_nonempty (List.ofFn codes) (codes 0) [] (by simp)]
  simp only [headingTurnCount, add_zero]
  rw [headingTurnCount_ofFn_eq_sum, List.getLast_ofFn, Fin.sum_univ_castSucc]
  congr 1
  · apply Finset.sum_congr rfl
    intro index _
    congr 2
    exact (@cyclicSucc_eq_next size index.castSucc index.isLt).symm
  · rw [cyclicSucc_last]
    congr 2

theorem polygonPrincipalTurnSum_eq_headingTurnCount {size : ℕ}
    (points : Fin (size + 1) → ℝ × ℝ) (codes : Fin (size + 1) → Fin 12)
    (realized : ∀ index,
      SegmentHasHeading (points index) (points (cyclicSucc index)) (codes index)) :
    (∑ index, principalTurn (polygonEdge points index)
        (polygonEdge points (cyclicSucc index))) =
      (cyclicHeadingTurnCount codes : ℝ) * Real.pi / 6 := by
  calc
    (∑ index, principalTurn (polygonEdge points index)
        (polygonEdge points (cyclicSucc index))) =
        ∑ index, (headingTurn (codes index) (codes (cyclicSucc index)) : ℝ) *
          Real.pi / 6 := by
            apply Finset.sum_congr rfl
            intro index _
            obtain ⟨leftScale, leftScale_pos, leftRealized⟩ := realized index
            obtain ⟨rightScale, rightScale_pos, rightRealized⟩ :=
              realized (cyclicSucc index)
            rw [polygonEdge, leftRealized, polygonEdge, rightRealized]
            exact principalTurn_smul_headingVector _ _ leftScale_pos rightScale_pos
    _ = ((∑ index, headingTurn (codes index) (codes (cyclicSucc index)) : ℤ) : ℝ) *
          Real.pi / 6 := by
            rw [Int.cast_sum, Finset.sum_mul, Finset.sum_div]
    _ = (cyclicHeadingTurnCount codes : ℝ) * Real.pi / 6 := by
            rw [cyclicHeadingTurnCount_eq_sum]

theorem cyclicHeadingTurnCount_eq_of_principalTurnSum {size : ℕ}
    (points : Fin (size + 1) → ℝ × ℝ) (codes : Fin (size + 1) → Fin 12)
    (orientation : ℤ)
    (realized : ∀ index,
      SegmentHasHeading (points index) (points (cyclicSucc index)) (codes index))
    (principalSum :
      (∑ index, principalTurn (polygonEdge points index)
          (polygonEdge points (cyclicSucc index))) =
        (orientation : ℝ) * (2 * Real.pi)) :
    cyclicHeadingTurnCount codes = 12 * orientation := by
  have transfer := polygonPrincipalTurnSum_eq_headingTurnCount points codes realized
  rw [principalSum] at transfer
  have realEquality : (cyclicHeadingTurnCount codes : ℝ) = 12 * (orientation : ℝ) := by
    nlinarith [Real.pi_pos]
  exact_mod_cast realEquality


lemma principalTurn_pos_of_cross_pos {left right : ℝ × ℝ}
    (cross_pos : 0 < cross left right) :
    0 < principalTurn left right := by
  have sqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have imag_pos : 0 <
      (starRingEnd ℂ (scaledToComplex left) * scaledToComplex right).im := by
    rw [scaledToComplex_cross_im]
    positivity
  have turn_nonneg : 0 ≤ principalTurn left right := by
    rw [principalTurn, Complex.arg_nonneg_iff]
    exact imag_pos.le
  have turn_ne : principalTurn left right ≠ 0 := by
    intro turn_zero
    have imag_zero := (Complex.arg_eq_zero_iff.mp turn_zero).2
    linarith
  exact lt_of_le_of_ne turn_nonneg (Ne.symm turn_ne)

lemma principalTurn_neg_of_cross_neg {left right : ℝ × ℝ}
    (cross_neg : cross left right < 0) :
    principalTurn left right < 0 := by
  have sqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  rw [principalTurn, Complex.arg_neg_iff, scaledToComplex_cross_im]
  exact mul_neg_of_pos_of_neg (div_pos sqrt_pos (by norm_num)) cross_neg

lemma principalTurn_gt_neg_pi (left right : ℝ × ℝ) :
    -Real.pi < principalTurn left right :=
  Complex.neg_pi_lt_arg _

lemma principalTurn_le_pi (left right : ℝ × ℝ) :
    principalTurn left right ≤ Real.pi :=
  Complex.arg_le_pi _

private def triangleEdges (first second third : ℝ × ℝ) : Fin 3 → ℝ × ℝ
  | 0 => first
  | 1 => second
  | _ => third

lemma triangleEdges_ne {first second third : ℝ × ℝ}
    (closure : first + second + third = 0)
    (cross_ne : cross first (-third) ≠ 0) :
    ∀ index, triangleEdges first second third index ≠ 0 := by
  intro index
  fin_cases index
  · intro first_zero
    change first = 0 at first_zero
    rw [first_zero] at cross_ne
    simp [cross] at cross_ne
  · intro second_zero
    change second = 0 at second_zero
    rw [second_zero, add_zero] at closure
    have third_eq : third = -first := by
      apply eq_neg_of_add_eq_zero_right
      exact closure
    apply cross_ne
    rw [third_eq]
    simp only [cross, Prod.fst_neg, Prod.snd_neg]
    ring
  · intro third_zero
    change third = 0 at third_zero
    rw [third_zero] at cross_ne
    simp [cross] at cross_ne

lemma triangle_principalTurn_quantized {first second third : ℝ × ℝ}
    (closure : first + second + third = 0)
    (cross_ne : cross first (-third) ≠ 0) :
    ∃ turns : ℤ,
      principalTurn first second + principalTurn second third + principalTurn third first =
        turns * (2 * Real.pi) := by
  obtain ⟨turns, turns_eq⟩ := cyclic_principalTurn_quantized
    (triangleEdges first second third) (triangleEdges_ne closure cross_ne)
  refine ⟨turns, ?_⟩
  simpa [triangleEdges, cyclicSucc, Fin.sum_univ_succ, add_assoc] using turns_eq

lemma triangle_crosses_eq {first second third : ℝ × ℝ}
    (closure : first + second + third = 0) :
    cross first second = cross second third ∧
      cross second third = cross third first ∧
      cross third first = cross first (-third) := by
  have firstClosure := congrArg Prod.fst closure
  have secondClosure := congrArg Prod.snd closure
  simp only [Prod.fst_add, Prod.fst_zero] at firstClosure
  simp only [Prod.snd_add, Prod.snd_zero] at secondClosure
  simp only [cross]
  constructor
  · linear_combination second.2 * firstClosure - second.1 * secondClosure
  · constructor
    · linear_combination third.2 * firstClosure - third.1 * secondClosure
    · simp only [Prod.fst_neg, Prod.snd_neg]
      ring

lemma supported_triangle_principalTurn
    (first second third : ℝ × ℝ) (orientation : ℤ)
    (orientation_cases : orientation = 1 ∨ orientation = -1)
    (closure : first + second + third = 0)
    (support : 0 < (orientation : ℝ) * cross first (-third)) :
    principalTurn first second + principalTurn second third + principalTurn third first =
      (orientation : ℝ) * (2 * Real.pi) := by
  have cross_ne : cross first (-third) ≠ 0 := by
    intro cross_zero
    rw [cross_zero, mul_zero] at support
    exact lt_irrefl 0 support
  obtain ⟨turns, turns_eq⟩ := triangle_principalTurn_quantized closure cross_ne
  obtain ⟨firstSecond, secondThird, thirdFirst⟩ := triangle_crosses_eq closure
  rcases orientation_cases with rfl | rfl
  · have support_pos : 0 < cross first (-third) := by simpa using support
    have firstSecond_pos : 0 < cross first second := by
      rw [firstSecond, secondThird, thirdFirst]
      exact support_pos
    have secondThird_pos : 0 < cross second third := by
      rw [secondThird, thirdFirst]
      exact support_pos
    have thirdFirst_pos : 0 < cross third first := by
      rw [thirdFirst]
      exact support_pos
    have sum_pos : 0 <
        principalTurn first second + principalTurn second third + principalTurn third first := by
      have firstTurn := principalTurn_pos_of_cross_pos firstSecond_pos
      have secondTurn := principalTurn_pos_of_cross_pos secondThird_pos
      have thirdTurn := principalTurn_pos_of_cross_pos thirdFirst_pos
      linarith
    have sum_le :
        principalTurn first second + principalTurn second third + principalTurn third first ≤
          3 * Real.pi := by
      have firstTurn := principalTurn_le_pi first second
      have secondTurn := principalTurn_le_pi second third
      have thirdTurn := principalTurn_le_pi third first
      linarith
    have turns_pos_real : (0 : ℝ) < turns := by
      rw [turns_eq] at sum_pos
      nlinarith [Real.pi_pos]
    have turns_lt_two_real : (turns : ℝ) < 2 := by
      rw [turns_eq] at sum_le
      nlinarith [Real.pi_pos]
    have turns_pos : (0 : ℤ) < turns := by exact_mod_cast turns_pos_real
    have turns_lt_two : turns < 2 := by exact_mod_cast turns_lt_two_real
    have turns_eq_one : turns = 1 := by omega
    rw [turns_eq, turns_eq_one]
  · have support_neg : cross first (-third) < 0 := by simpa using support
    have firstSecond_neg : cross first second < 0 := by
      rw [firstSecond, secondThird, thirdFirst]
      exact support_neg
    have secondThird_neg : cross second third < 0 := by
      rw [secondThird, thirdFirst]
      exact support_neg
    have thirdFirst_neg : cross third first < 0 := by
      rw [thirdFirst]
      exact support_neg
    have sum_neg :
        principalTurn first second + principalTurn second third + principalTurn third first < 0 := by
      have firstTurn := principalTurn_neg_of_cross_neg firstSecond_neg
      have secondTurn := principalTurn_neg_of_cross_neg secondThird_neg
      have thirdTurn := principalTurn_neg_of_cross_neg thirdFirst_neg
      linarith
    have neg_three_pi_lt_sum :
        -3 * Real.pi <
          principalTurn first second + principalTurn second third + principalTurn third first := by
      have firstTurn := principalTurn_gt_neg_pi first second
      have secondTurn := principalTurn_gt_neg_pi second third
      have thirdTurn := principalTurn_gt_neg_pi third first
      linarith
    have turns_neg_real : (turns : ℝ) < 0 := by
      rw [turns_eq] at sum_neg
      nlinarith [Real.pi_pos]
    have neg_two_lt_turns_real : (-2 : ℝ) < turns := by
      rw [turns_eq] at neg_three_pi_lt_sum
      nlinarith [Real.pi_pos]
    have turns_neg : turns < 0 := by exact_mod_cast turns_neg_real
    have neg_two_lt_turns : (-2 : ℤ) < turns := by exact_mod_cast neg_two_lt_turns_real
    have turns_eq_neg_one : turns = -1 := by omega
    rw [turns_eq, turns_eq_neg_one]

open scoped ComplexOrder

lemma complex_antiparallel_of_conj_mul_not_slit {left right : ℂ}
    (left_ne : left ≠ 0) (right_ne : right ≠ 0)
    (not_slit : starRingEnd ℂ left * right ∉ Complex.slitPlane) :
    ∃ scale : ℝ, 0 < scale ∧ right = ((-scale : ℝ) : ℂ) * left := by
  let product := starRingEnd ℂ left * right
  have product_re_nonpos : product.re ≤ 0 := by
    rw [Complex.mem_slitPlane_iff] at not_slit
    push Not at not_slit
    exact not_slit.1
  have product_im_zero : product.im = 0 := by
    rw [Complex.mem_slitPlane_iff] at not_slit
    push Not at not_slit
    exact not_slit.2
  have product_ne : product ≠ 0 :=
    mul_ne_zero (map_ne_zero (starRingEnd ℂ) |>.2 left_ne) right_ne
  have product_re_neg : product.re < 0 := by
    apply lt_of_le_of_ne product_re_nonpos
    intro product_re_zero
    apply product_ne
    apply Complex.ext
    · simpa using product_re_zero
    · simpa using product_im_zero
  have normSq_pos : 0 < Complex.normSq left := Complex.normSq_pos.2 left_ne
  refine ⟨-product.re / Complex.normSq left, div_pos (neg_pos.2 product_re_neg) normSq_pos, ?_⟩
  have product_eq_real : product = (product.re : ℂ) := by
    apply Complex.ext <;> simp [product_im_zero]
  have multiplied : ((Complex.normSq left : ℝ) : ℂ) * right = left * product := by
    rw [show ((Complex.normSq left : ℝ) : ℂ) = left * starRingEnd ℂ left by
      rw [Complex.mul_conj]]
    simp only [product]
    ring
  apply Complex.ext
  · have multiplied_re := congrArg Complex.re multiplied
    rw [product_eq_real] at multiplied_re
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero,
      neg_div, neg_neg] at multiplied_re ⊢
    field_simp [ne_of_gt normSq_pos]
    nlinarith [multiplied_re]
  · have multiplied_im := congrArg Complex.im multiplied
    rw [product_eq_real] at multiplied_im
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, add_zero,
      neg_div, neg_neg] at multiplied_im ⊢
    field_simp [ne_of_gt normSq_pos]
    nlinarith [multiplied_im]

lemma scaledToComplex_injective : Function.Injective scaledToComplex := by
  intro left right points_eq
  have difference_zero : scaledToComplex (left - right) = 0 := by
    rw [scaledToComplex_sub, points_eq, sub_self]
  have : left - right = 0 := (scaledToComplex_eq_zero_iff (left - right)).mp difference_zero
  exact sub_eq_zero.mp this

lemma antiparallel_of_turn_not_slit {left right : ℝ × ℝ}
    (left_ne : left ≠ 0) (right_ne : right ≠ 0)
    (not_slit : starRingEnd ℂ (scaledToComplex left) * scaledToComplex right ∉
      Complex.slitPlane) :
    ∃ scale : ℝ, 0 < scale ∧ right = (-scale) • left := by
  have leftComplex_ne : scaledToComplex left ≠ 0 := by
    intro leftZero
    exact left_ne ((scaledToComplex_eq_zero_iff left).mp leftZero)
  have rightComplex_ne : scaledToComplex right ≠ 0 := by
    intro rightZero
    exact right_ne ((scaledToComplex_eq_zero_iff right).mp rightZero)
  obtain ⟨scale, scale_pos, relation⟩ :=
    complex_antiparallel_of_conj_mul_not_slit leftComplex_ne rightComplex_ne not_slit
  refine ⟨scale, scale_pos, scaledToComplex_injective ?_⟩
  rw [scaledToComplex_smul]
  simpa using relation
lemma principalTurn_pos_smul (left right : ℝ × ℝ)
    {leftScale rightScale : ℝ} (leftScale_pos : 0 < leftScale)
    (rightScale_pos : 0 < rightScale) :
    principalTurn (leftScale • left) (rightScale • right) =
      principalTurn left right := by
  have scale_pos : 0 < leftScale * rightScale := mul_pos leftScale_pos rightScale_pos
  have product_eq :
      starRingEnd ℂ (scaledToComplex (leftScale • left)) *
          scaledToComplex (rightScale • right) =
        ((leftScale * rightScale : ℝ) : ℂ) *
          (starRingEnd ℂ (scaledToComplex left) * scaledToComplex right) := by
    rw [scaledToComplex_smul, scaledToComplex_smul]
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im] <;>
      ring
  rw [principalTurn, product_eq, Complex.arg_real_mul _ scale_pos]
  rfl

lemma principalTurn_self (vector : ℝ × ℝ) :
    principalTurn vector vector = 0 := by
  rw [principalTurn]
  rw [mul_comm, Complex.mul_conj]
  exact Complex.arg_ofReal_of_nonneg (Complex.normSq_nonneg _)

lemma principalTurn_flat_split (previous direction next : ℝ × ℝ)
    {leftScale rightScale : ℝ} (leftScale_pos : 0 < leftScale)
    (rightScale_pos : 0 < rightScale) :
    principalTurn previous (leftScale • direction) +
        principalTurn (leftScale • direction) (rightScale • direction) +
    principalTurn (rightScale • direction) next =
      principalTurn previous direction + principalTurn direction next := by
  have previousTurn : principalTurn previous (leftScale • direction) =
      principalTurn previous direction := by
    simpa only [one_smul] using
      (principalTurn_pos_smul previous direction (leftScale := 1)
        (rightScale := leftScale) one_pos leftScale_pos)
  have nextTurn : principalTurn (rightScale • direction) next =
      principalTurn direction next := by
    simpa only [one_smul] using
      (principalTurn_pos_smul direction next (leftScale := rightScale)
        (rightScale := 1) rightScale_pos one_pos)
  have middleTurn :
      principalTurn (leftScale • direction) (rightScale • direction) =
        principalTurn direction direction :=
    principalTurn_pos_smul direction direction leftScale_pos rightScale_pos
  rw [previousTurn, middleTurn, nextTurn]
  rw [principalTurn_self]
  ring
lemma adjacentSegments_intersection_ne_singleton_of_antiparallel
    {first middle last : ℝ × ℝ} {scale : ℝ}
    (first_ne_middle : first ≠ middle) (scale_pos : 0 < scale)
    (relation : last - middle = (-scale) • (middle - first)) :
    segment ℝ first middle ∩ segment ℝ middle last ≠ {middle} := by
  let amount : ℝ := min 1 scale / 2
  let point : ℝ × ℝ := middle - amount • (middle - first)
  have amount_pos : 0 < amount := by
    dsimp [amount]
    positivity
  have amount_lt_one : amount < 1 := by
    dsimp [amount]
    have min_le : min 1 scale ≤ 1 := min_le_left _ _
    nlinarith [lt_min one_pos scale_pos]
  have amount_le_scale : amount ≤ scale := by
    dsimp [amount]
    have min_le : min 1 scale ≤ scale := min_le_right _ _
    nlinarith [lt_min one_pos scale_pos]
  have point_mem_first : point ∈ segment ℝ first middle := by
    have lineMem := lineMap_mem_segment ℝ middle first
      (show amount ∈ Set.Icc (0 : ℝ) 1 from ⟨amount_pos.le, amount_lt_one.le⟩)
    rw [segment_symm ℝ first middle]
    convert lineMem using 1
    rw [AffineMap.lineMap_apply_module']
    dsimp only [point]
    module
  have ratio_mem : amount / scale ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg amount_pos.le scale_pos.le
    · exact (div_le_one scale_pos).2 amount_le_scale
  have point_mem_second : point ∈ segment ℝ middle last := by
    have lineMem := lineMap_mem_segment ℝ middle last ratio_mem
    convert lineMem using 1
    rw [AffineMap.lineMap_apply_module']
    dsimp only [point]
    rw [relation, smul_smul]
    have ratio_scale : amount / scale * (-scale) = -amount := by
      field_simp [ne_of_gt scale_pos]
    rw [ratio_scale]
    module
  intro intersection_eq
  have point_eq : point = middle := by
    have : point ∈ ({middle} : Set (ℝ × ℝ)) := by
      rw [← intersection_eq]
      exact ⟨point_mem_first, point_mem_second⟩
    simpa using this
  have scaled_zero : amount • (middle - first) = 0 := by
    dsimp [point] at point_eq
    have difference_eq : middle - amount • (middle - first) - middle = 0 :=
      sub_eq_zero.mpr point_eq
    calc
      amount • (middle - first) =
          -(middle - amount • (middle - first) - middle) := by module
      _ = 0 := by rw [difference_eq]; simp
  have difference_zero : middle - first = 0 := by
    exact (smul_eq_zero.mp scaled_zero).resolve_left (ne_of_gt amount_pos)
  exact first_ne_middle (sub_eq_zero.mp difference_zero).symm

lemma cyclicSegmentSimple_adjacent_turn_mem_slitPlane {size : ℕ}
    {points : Fin (size + 1) → ℝ × ℝ} (size_pos : 0 < size)
    (simple : CyclicSegmentSimple points) (index : Fin (size + 1)) :
    starRingEnd ℂ (scaledToComplex (polygonEdge points index)) *
        scaledToComplex (polygonEdge points (cyclicSucc index)) ∈
      Complex.slitPlane := by
  by_contra not_slit
  have left_ne := cyclicSegmentSimple_polygonEdge_ne_zero size_pos simple index
  have right_ne := cyclicSegmentSimple_polygonEdge_ne_zero size_pos simple (cyclicSucc index)
  obtain ⟨scale, scale_pos, relation⟩ :=
    antiparallel_of_turn_not_slit left_ne right_ne not_slit
  have first_ne_middle : points index ≠ points (cyclicSucc index) :=
    cyclicSegment_endpoints_ne size_pos simple.1 index
  have intersection_ne := adjacentSegments_intersection_ne_singleton_of_antiparallel
    first_ne_middle scale_pos relation
  have indices_ne : index ≠ cyclicSucc index := (cyclicSucc_ne_self size_pos index).symm
  have intersection_eq := simple.2 index (cyclicSucc index) indices_ne
  rw [if_pos rfl] at intersection_eq
  apply intersection_ne
  simpa only [cyclicSegment, polygonEdge] using intersection_eq

lemma polygonPrincipalTurnSum_eq_of_continuousSimple
    {α : Type*} [TopologicalSpace α] [PreconnectedSpace α] {size : ℕ}
    (size_pos : 0 < size) (points : α → Fin (size + 1) → ℝ × ℝ)
    (point_continuous : ∀ index, Continuous fun value => points value index)
    (simple : ∀ value, CyclicSegmentSimple (points value)) (left right : α) :
    (∑ index, principalTurn (polygonEdge (points left) index)
        (polygonEdge (points left) (cyclicSucc index))) =
      ∑ index, principalTurn (polygonEdge (points right) index)
        (polygonEdge (points right) (cyclicSucc index)) := by
  apply cyclicPrincipalTurnSum_eq_of_continuous
    (edges := fun value index => polygonEdge (points value) index)
  · intro index
    exact (point_continuous (cyclicSucc index)).sub (point_continuous index)
  · intro value index
    exact cyclicSegmentSimple_polygonEdge_ne_zero size_pos (simple value) index
  · intro value index
    exact cyclicSegmentSimple_adjacent_turn_mem_slitPlane size_pos (simple value) index


noncomputable def principalTurnCount : List (ℝ × ℝ) → ℝ
  | [] => 0
  | [_] => 0
  | incoming :: outgoing :: rest =>
      principalTurn incoming outgoing + principalTurnCount (outgoing :: rest)

noncomputable def cyclicPrincipalTurnList : List (ℝ × ℝ) → ℝ
  | [] => 0
  | first :: rest => principalTurnCount (first :: rest ++ [first])

lemma principalTurnCount_append_of_nonempty
    (edges : List (ℝ × ℝ)) (first : ℝ × ℝ) (rest : List (ℝ × ℝ))
    (edges_ne : edges ≠ []) :
    principalTurnCount (edges ++ first :: rest) =
      principalTurnCount edges + principalTurn (edges.getLast edges_ne) first +
        principalTurnCount (first :: rest) := by
  induction edges with
  | nil => contradiction
  | cons edge edges ih =>
      cases edges with
      | nil => simp [principalTurnCount]
      | cons next tail =>
          rw [show (edge :: next :: tail) ++ first :: rest =
            edge :: ((next :: tail) ++ first :: rest) by rfl]
          rw [show principalTurnCount (edge :: ((next :: tail) ++ first :: rest)) =
            principalTurn edge next + principalTurnCount ((next :: tail) ++ first :: rest) by rfl]
          rw [show principalTurnCount (edge :: next :: tail) =
            principalTurn edge next + principalTurnCount (next :: tail) by rfl]
          rw [ih (by simp)]
          simp only [List.getLast_cons (by simp : (next :: tail) ≠ [])]
          ring

lemma cyclicPrincipalTurnList_flat_split (direction nextDirection : ℝ × ℝ)
    (rest : List (ℝ × ℝ)) {leftScale rightScale : ℝ}
    (leftScale_pos : 0 < leftScale) (rightScale_pos : 0 < rightScale) :
    cyclicPrincipalTurnList
        (leftScale • direction :: rightScale • direction :: nextDirection :: rest) =
      cyclicPrincipalTurnList (direction :: nextDirection :: rest) := by
  let tail := nextDirection :: rest
  have tail_ne : tail ≠ [] := by simp [tail]
  have oldExpansion :
      cyclicPrincipalTurnList
          (leftScale • direction :: rightScale • direction :: nextDirection :: rest) =
        principalTurn (leftScale • direction) (rightScale • direction) +
          principalTurn (rightScale • direction) nextDirection +
          principalTurnCount tail +
          principalTurn (tail.getLast tail_ne) (leftScale • direction) := by
    rw [cyclicPrincipalTurnList]
    change principalTurn (leftScale • direction) (rightScale • direction) +
      principalTurnCount
        (rightScale • direction :: tail ++ [leftScale • direction]) = _
    rw [principalTurnCount_append_of_nonempty
      (rightScale • direction :: tail) (leftScale • direction) [] (by simp)]
    simp only [principalTurnCount, add_zero]
    change principalTurn (leftScale • direction) (rightScale • direction) +
      (principalTurn (rightScale • direction) nextDirection + principalTurnCount tail +
        principalTurn ((rightScale • direction :: tail).getLast (by simp))
          (leftScale • direction)) = _
    simp only [List.getLast_cons tail_ne]
    ring
  have newExpansion :
      cyclicPrincipalTurnList (direction :: nextDirection :: rest) =
        principalTurn direction nextDirection + principalTurnCount tail +
          principalTurn (tail.getLast tail_ne) direction := by
    rw [cyclicPrincipalTurnList]
    change principalTurn direction nextDirection +
      principalTurnCount (tail ++ [direction]) = _
    rw [principalTurnCount_append_of_nonempty tail direction [] tail_ne]
    simp only [principalTurnCount, add_zero]
    ring
  rw [oldExpansion, newExpansion]
  have flat := principalTurn_flat_split (tail.getLast tail_ne) direction nextDirection
    leftScale_pos rightScale_pos
  ring_nf at flat ⊢
  linarith

lemma principalTurnCount_ofFn_succ {size : ℕ}
    (edges : Fin (size + 2) → ℝ × ℝ) :
    principalTurnCount (List.ofFn edges) =
      principalTurn (edges 0) (edges 1) +
        principalTurnCount (List.ofFn (fun index : Fin (size + 1) => edges index.succ)) := by
  simp only [List.ofFn_succ, principalTurnCount]
  congr 2

lemma principalTurnCount_ofFn_eq_sum :
    ∀ {size : ℕ} (edges : Fin (size + 1) → ℝ × ℝ),
      principalTurnCount (List.ofFn edges) =
        ∑ index : Fin size, principalTurn (edges index.castSucc) (edges index.succ) := by
  intro size
  induction size with
  | zero =>
      intro edges
      simp [List.ofFn_succ, principalTurnCount]
  | succ size ih =>
      intro edges
      rw [principalTurnCount_ofFn_succ]
      rw [ih]
      rw [Fin.sum_univ_succ]
      congr 1

lemma cyclicPrincipalTurnList_ofFn_eq_sum {size : ℕ}
    (edges : Fin (size + 1) → ℝ × ℝ) :
    cyclicPrincipalTurnList (List.ofFn edges) =
      ∑ index, principalTurn (edges index) (edges (cyclicSucc index)) := by
  rw [List.ofFn_succ, cyclicPrincipalTurnList]
  rw [principalTurnCount_append_of_nonempty
    (edges 0 :: List.ofFn fun index => edges index.succ) (edges 0) [] (by simp)]
  simp only [principalTurnCount, add_zero]
  have count_eq :
      principalTurnCount (edges 0 :: List.ofFn fun index => edges index.succ) =
        principalTurnCount (List.ofFn edges) := by
    rw [List.ofFn_succ]
  have last_eq :
      (edges 0 :: List.ofFn fun index => edges index.succ).getLast (by simp) =
        edges (Fin.last size) := by
    cases size with
    | zero => simp
    | succ size =>
        rw [List.getLast_cons (by simp :
          List.ofFn (fun index : Fin (size + 1) => edges index.succ) ≠ [])]
        rw [List.getLast_ofFn]
        congr 1
  rw [count_eq, last_eq, principalTurnCount_ofFn_eq_sum, Fin.sum_univ_castSucc]
  congr 1
  · apply Finset.sum_congr rfl
    intro index _
    congr 2
    exact (@cyclicSucc_eq_next size index.castSucc index.isLt).symm
  · rw [cyclicSucc_last]

lemma polygonPrincipalTurnSum_eq_cyclicList {size : ℕ}
    (points : Fin (size + 1) → ℝ × ℝ) :
    (∑ index, principalTurn (polygonEdge points index)
        (polygonEdge points (cyclicSucc index))) =
      cyclicPrincipalTurnList (List.ofFn (polygonEdge points)) := by
  rw [cyclicPrincipalTurnList_ofFn_eq_sum]


noncomputable def deleteVertexOne {size : ℕ}
    (points : Fin (size + 3) → ℝ × ℝ) : Fin (size + 2) → ℝ × ℝ :=
  Fin.cases (points 0) (fun index : Fin (size + 1) => points index.succ.succ)

noncomputable def flatVertexOne {size : ℕ}
    (points : Fin (size + 3) → ℝ × ℝ) (index : Fin (size + 3)) : ℝ × ℝ :=
  if index = 1 then (1 / 2 : ℝ) • (points 0 + points 2) else points index

@[simp] lemma deleteVertexOne_zero {size : ℕ} (points : Fin (size + 3) → ℝ × ℝ) :
    deleteVertexOne points 0 = points 0 := rfl

@[simp] lemma deleteVertexOne_succ {size : ℕ} (points : Fin (size + 3) → ℝ × ℝ)
    (index : Fin (size + 1)) :
    deleteVertexOne points index.succ = points index.succ.succ := rfl

@[simp] lemma deleteVertexOne_one {size : ℕ} (points : Fin (size + 3) → ℝ × ℝ) :
    deleteVertexOne points 1 = points 2 := by
  change deleteVertexOne points (Fin.succ 0) = _
  rfl

@[simp] lemma flatVertexOne_zero {size : ℕ} (points : Fin (size + 3) → ℝ × ℝ) :
    flatVertexOne points 0 = points 0 := by simp [flatVertexOne]

@[simp] lemma flatVertexOne_one {size : ℕ} (points : Fin (size + 3) → ℝ × ℝ) :
    flatVertexOne points 1 = (1 / 2 : ℝ) • (points 0 + points 2) := by
  simp [flatVertexOne]

@[simp] lemma flatVertexOne_two {size : ℕ} (points : Fin (size + 3) → ℝ × ℝ) :
    flatVertexOne points 2 = points 2 := by
  rw [flatVertexOne, if_neg]
  intro indices_eq
  have values_eq := congrArg Fin.val indices_eq
  have two_val : (2 : Fin (size + 3)).val = 2 := by
    change 2 % (size + 3) = 2
    exact Nat.mod_eq_of_lt (by omega)
  have one_val : (1 : Fin (size + 3)).val = 1 := by
    change 1 % (size + 3) = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [two_val, one_val] at values_eq
  omega

@[simp] lemma flatVertexOne_succ_succ {size : ℕ}
    (points : Fin (size + 3) → ℝ × ℝ) (index : Fin (size + 1)) :
    flatVertexOne points index.succ.succ = points index.succ.succ := by
  rw [flatVertexOne, if_neg]
  intro indices_eq
  have values_eq := congrArg Fin.val indices_eq
  simp at values_eq

lemma deleteVertexOne_polygonEdge_zero {size : ℕ}
    (points : Fin (size + 3) → ℝ × ℝ) :
    polygonEdge (deleteVertexOne points) 0 = points 2 - points 0 := by
  rw [polygonEdge, show cyclicSucc (0 : Fin (size + 2)) = 1 by simp [cyclicSucc]]
  rw [deleteVertexOne_one, deleteVertexOne_zero]

lemma deleteVertexOne_cyclicSucc_succ {size : ℕ}
    (points : Fin (size + 3) → ℝ × ℝ) (index : Fin (size + 1)) :
    deleteVertexOne points (cyclicSucc index.succ) =
      points (cyclicSucc index.succ.succ) := by
  by_cases index_last : index.1 = size
  · have index_eq : index = Fin.last size := Fin.ext index_last
    subst index
    simp [cyclicSucc, deleteVertexOne]
  · have index_lt : index.1 < size := by omega
    simp [cyclicSucc, deleteVertexOne, index_lt]

lemma deleteVertexOne_polygonEdge_succ {size : ℕ}
    (points : Fin (size + 3) → ℝ × ℝ) (index : Fin (size + 1)) :
    polygonEdge (deleteVertexOne points) index.succ =
      polygonEdge points index.succ.succ := by
  rw [polygonEdge, polygonEdge, deleteVertexOne_succ,
    deleteVertexOne_cyclicSucc_succ]

lemma flatVertexOne_polygonEdge_zero {size : ℕ}
    (points : Fin (size + 3) → ℝ × ℝ) :
    polygonEdge (flatVertexOne points) 0 =
      (1 / 2 : ℝ) • (points 2 - points 0) := by
  rw [polygonEdge, show cyclicSucc (0 : Fin (size + 3)) = 1 by simp [cyclicSucc]]
  rw [flatVertexOne_one, flatVertexOne_zero]
  module

lemma flatVertexOne_polygonEdge_one {size : ℕ}
    (points : Fin (size + 3) → ℝ × ℝ) :
    polygonEdge (flatVertexOne points) 1 =
      (1 / 2 : ℝ) • (points 2 - points 0) := by
  have succ_one : cyclicSucc (1 : Fin (size + 3)) = 2 := by
    have one_val : (1 : Fin (size + 3)).val = 1 := by
      change 1 % (size + 3) = 1
      exact Nat.mod_eq_of_lt (by omega)
    have index_lt : (1 : Fin (size + 3)).val < size + 2 := by
      rw [one_val]
      omega
    rw [@cyclicSucc_eq_next (size + 2) (1 : Fin (size + 3)) index_lt]
    apply Fin.ext
    have two_val : (2 : Fin (size + 3)).val = 2 := by
      change 2 % (size + 3) = 2
      exact Nat.mod_eq_of_lt (by omega)
    simp only [one_val, two_val]
  rw [polygonEdge, succ_one, flatVertexOne_two, flatVertexOne_one]
  module

lemma flatVertexOne_polygonEdge_succ_succ {size : ℕ}
    (points : Fin (size + 3) → ℝ × ℝ) (index : Fin (size + 1)) :
    polygonEdge (flatVertexOne points) index.succ.succ =
      polygonEdge points index.succ.succ := by
  unfold polygonEdge
  rw [flatVertexOne_succ_succ]
  by_cases index_last : index.1 = size
  · have index_eq : index = Fin.last size := Fin.ext index_last
    subst index
    simp [cyclicSucc, flatVertexOne]
  · have index_lt : index.1 < size := by omega
    simp [cyclicSucc, flatVertexOne, index_lt]

lemma flatVertexOne_edgeList {size : ℕ} (points : Fin (size + 3) → ℝ × ℝ) :
    List.ofFn (polygonEdge (flatVertexOne points)) =
      (1 / 2 : ℝ) • (points 2 - points 0) ::
        (1 / 2 : ℝ) • (points 2 - points 0) ::
          List.ofFn (fun index : Fin (size + 1) => polygonEdge points index.succ.succ) := by
  rw [List.ofFn_succ, List.ofFn_succ]
  rw [flatVertexOne_polygonEdge_zero]
  change _ :: polygonEdge (flatVertexOne points) (1 : Fin (size + 3)) :: _ = _
  rw [flatVertexOne_polygonEdge_one]
  congr 2
  apply congrArg List.ofFn
  funext index
  exact flatVertexOne_polygonEdge_succ_succ points index

lemma deleteVertexOne_edgeList {size : ℕ} (points : Fin (size + 3) → ℝ × ℝ) :
    List.ofFn (polygonEdge (deleteVertexOne points)) =
      (points 2 - points 0) ::
        List.ofFn (fun index : Fin (size + 1) => polygonEdge points index.succ.succ) := by
  rw [List.ofFn_succ, deleteVertexOne_polygonEdge_zero]
  congr 1
  apply congrArg List.ofFn
  funext index
  exact deleteVertexOne_polygonEdge_succ points index

lemma flatVertexOne_principalTurnSum_eq_deleteVertexOne {size : ℕ}
    (points : Fin (size + 3) → ℝ × ℝ) :
    (∑ index, principalTurn (polygonEdge (flatVertexOne points) index)
        (polygonEdge (flatVertexOne points) (cyclicSucc index))) =
      ∑ index, principalTurn (polygonEdge (deleteVertexOne points) index)
        (polygonEdge (deleteVertexOne points) (cyclicSucc index)) := by
  rw [polygonPrincipalTurnSum_eq_cyclicList, polygonPrincipalTurnSum_eq_cyclicList]
  rw [flatVertexOne_edgeList, deleteVertexOne_edgeList]
  rw [List.ofFn_succ]
  exact cyclicPrincipalTurnList_flat_split _ _ _ (by norm_num) (by norm_num)

noncomputable def earSlideOne {size : ℕ} (points : Fin (size + 3) → ℝ × ℝ)
    (amount : ℝ) (index : Fin (size + 3)) : ℝ × ℝ :=
  if index = 1 then
    AffineMap.lineMap (points 1) ((1 / 2 : ℝ) • (points 0 + points 2)) amount
  else points index

lemma earSlideOne_zero {size : ℕ} (points : Fin (size + 3) → ℝ × ℝ) :
    earSlideOne points 0 = points := by
  funext index
  by_cases index_eq : index = 1
  · subst index
    simp [earSlideOne]
  · simp [earSlideOne, index_eq]

lemma earSlideOne_one {size : ℕ} (points : Fin (size + 3) → ℝ × ℝ) :
    earSlideOne points 1 = flatVertexOne points := by
  funext index
  by_cases index_eq : index = 1
  · subst index
    simp [earSlideOne, flatVertexOne]
  · simp [earSlideOne, flatVertexOne, index_eq]

lemma continuous_earSlideOne {size : ℕ} (points : Fin (size + 3) → ℝ × ℝ)
    (index : Fin (size + 3)) :
    Continuous fun amount : ℝ => earSlideOne points amount index := by
  unfold earSlideOne
  split
  · fun_prop
  · fun_prop

lemma earSlideOne_principalTurnSum_eq_deleteVertexOne {size : ℕ}
    (points : Fin (size + 3) → ℝ × ℝ)
    (simple : ∀ amount : Set.Icc (0 : ℝ) 1,
      CyclicSegmentSimple (earSlideOne points amount.1)) :
    (∑ index, principalTurn (polygonEdge points index)
        (polygonEdge points (cyclicSucc index))) =
      ∑ index, principalTurn (polygonEdge (deleteVertexOne points) index)
        (polygonEdge (deleteVertexOne points) (cyclicSucc index)) := by
  let start : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let finish : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have slideEquality := polygonPrincipalTurnSum_eq_of_continuousSimple
    (size_pos := by omega) (fun amount : Set.Icc (0 : ℝ) 1 =>
      earSlideOne points amount.1)
    (fun index => (continuous_earSlideOne points index).comp continuous_subtype_val)
    simple start finish
  rw [show earSlideOne points start.1 = points by
    simpa [start] using earSlideOne_zero points] at slideEquality
  rw [show earSlideOne points finish.1 = flatVertexOne points by
    simpa [finish] using earSlideOne_one points] at slideEquality
  rw [slideEquality]
  exact flatVertexOne_principalTurnSum_eq_deleteVertexOne points


def deleteIndexOne {size : ℕ} : Fin (size + 2) → Fin (size + 3) :=
  Fin.cases 0 (fun index : Fin (size + 1) => index.succ.succ)

@[simp] lemma deleteIndexOne_zero {size : ℕ} :
    deleteIndexOne (size := size) 0 = 0 := rfl

@[simp] lemma deleteIndexOne_succ {size : ℕ} (index : Fin (size + 1)) :
    deleteIndexOne (size := size) index.succ = index.succ.succ := rfl

lemma deleteVertexOne_apply {size : ℕ} (points : Fin (size + 3) → ℝ × ℝ)
    (index : Fin (size + 2)) :
    deleteVertexOne points index = points (deleteIndexOne index) := by
  cases index using Fin.cases with
  | zero => rfl
  | succ index => rfl

lemma deleteIndexOne_injective {size : ℕ} :
    Function.Injective (@deleteIndexOne size) := by
  intro left right indices_eq
  cases left using Fin.cases with
  | zero =>
      cases right using Fin.cases with
      | zero => rfl
      | succ right =>
          exfalso
          have values_eq := congrArg Fin.val indices_eq
          simp [deleteIndexOne] at values_eq
  | succ left =>
      cases right using Fin.cases with
      | zero =>
          exfalso
          have values_eq := congrArg Fin.val indices_eq
          simp [deleteIndexOne] at values_eq
      | succ right =>
          change left.succ.succ = right.succ.succ at indices_eq
          have once := Fin.succ_injective (size + 2) indices_eq
          exact once

lemma deleteIndexOne_cyclicSucc_succ {size : ℕ} (index : Fin (size + 1)) :
    deleteIndexOne (cyclicSucc index.succ) = cyclicSucc (deleteIndexOne index.succ) := by
  by_cases index_last : index.1 = size
  · have index_eq : index = Fin.last size := Fin.ext index_last
    subst index
    have reduced_last : (Fin.last size).succ = Fin.last (size + 1) := Fin.ext rfl
    have original_last : deleteIndexOne (Fin.last (size + 1)) = Fin.last (size + 2) :=
      Fin.ext rfl
    rw [reduced_last, cyclicSucc_last, deleteIndexOne_zero, original_last,
      cyclicSucc_last]
  · have index_lt : index.1 < size := by omega
    simp [deleteIndexOne, cyclicSucc, index_lt]

lemma deleteVertexOne_strictlySupported {size : ℕ}
    (points : Fin (size + 3) → ℝ × ℝ) (support : Fin (size + 1))
    (orientation : ℝ)
    (supported : @StrictlySupported (size + 2) points support.succ.succ orientation) :
    @StrictlySupported (size + 1) (deleteVertexOne points) support.succ orientation := by
  intro index index_ne_support index_ne_successor
  have mapped_ne_support : deleteIndexOne index ≠ deleteIndexOne support.succ := by
    exact fun mapped_eq => index_ne_support (deleteIndexOne_injective mapped_eq)
  have mapped_ne_successor :
      deleteIndexOne index ≠ cyclicSucc (deleteIndexOne support.succ) := by
    rw [← deleteIndexOne_cyclicSucc_succ]
    exact fun mapped_eq => index_ne_successor (deleteIndexOne_injective mapped_eq)
  have original := supported (deleteIndexOne index) mapped_ne_support mapped_ne_successor
  simpa only [deleteVertexOne_apply, deleteIndexOne_succ,
    deleteIndexOne_cyclicSucc_succ] using original


lemma polygonEdge_triangle_zero (points : Fin 3 → ℝ × ℝ) :
    polygonEdge points 0 = points 1 - points 0 := by
  simp [polygonEdge, cyclicSucc]

lemma polygonEdge_triangle_one (points : Fin 3 → ℝ × ℝ) :
    polygonEdge points 1 = points 2 - points 1 := by
  have succ_one : cyclicSucc (1 : Fin 3) = 2 := by
    rw [@cyclicSucc_eq_next 2 (1 : Fin 3) (by norm_num)]
    apply Fin.ext
    decide
  rw [polygonEdge, succ_one]

lemma polygonEdge_triangle_two (points : Fin 3 → ℝ × ℝ) :
    polygonEdge points 2 = points 0 - points 2 := by
  have two_last : (2 : Fin 3) = Fin.last 2 := by decide
  rw [two_last, polygonEdge, cyclicSucc_last]

lemma triangle_polygonEdge_closure (points : Fin 3 → ℝ × ℝ) :
    polygonEdge points 0 + polygonEdge points 1 + polygonEdge points 2 = 0 := by
  rw [polygonEdge_triangle_zero, polygonEdge_triangle_one, polygonEdge_triangle_two]
  module

lemma triangle_polygon_principalTurn_sum (points : Fin 3 → ℝ × ℝ) :
    (∑ index, principalTurn (polygonEdge points index)
      (polygonEdge points (cyclicSucc index))) =
      principalTurn (polygonEdge points 0) (polygonEdge points 1) +
        principalTurn (polygonEdge points 1) (polygonEdge points 2) +
        principalTurn (polygonEdge points 2) (polygonEdge points 0) := by
  simp [Fin.sum_univ_succ, cyclicSucc]
  ring

lemma supported_triangle_polygon_principalTurn
    (points : Fin 3 → ℝ × ℝ) (support : Fin 3) (orientation : ℤ)
    (orientation_cases : orientation = 1 ∨ orientation = -1)
    (supported : @StrictlySupported 2 points support (orientation : ℝ)) :
    (∑ index, principalTurn (polygonEdge points index)
        (polygonEdge points (cyclicSucc index))) =
      (orientation : ℝ) * (2 * Real.pi) := by
  rw [triangle_polygon_principalTurn_sum]
  fin_cases support
  · have supportCross := supported 2 (by decide) (by decide)
    have base := supported_triangle_principalTurn
      (polygonEdge points 0) (polygonEdge points 1) (polygonEdge points 2)
      orientation orientation_cases (triangle_polygonEdge_closure points)
      (by
        rw [polygonEdge_triangle_zero, polygonEdge_triangle_two]
        simpa [cyclicSucc, neg_sub] using supportCross)
    exact base
  · have supportCross := supported 0 (by decide) (by decide)
    have closure : polygonEdge points 1 + polygonEdge points 2 + polygonEdge points 0 = 0 := by
      calc
        polygonEdge points 1 + polygonEdge points 2 + polygonEdge points 0 =
            polygonEdge points 0 + polygonEdge points 1 + polygonEdge points 2 := by abel
        _ = 0 := triangle_polygonEdge_closure points
    have base := supported_triangle_principalTurn
      (polygonEdge points 1) (polygonEdge points 2) (polygonEdge points 0)
      orientation orientation_cases closure
      (by
        rw [polygonEdge_triangle_one, polygonEdge_triangle_zero]
        simpa [cyclicSucc, neg_sub] using supportCross)
    ring_nf at base ⊢
    exact base
  · have supportCross := supported 1 (by decide) (by decide)
    have closure : polygonEdge points 2 + polygonEdge points 0 + polygonEdge points 1 = 0 := by
      calc
        polygonEdge points 2 + polygonEdge points 0 + polygonEdge points 1 =
            polygonEdge points 0 + polygonEdge points 1 + polygonEdge points 2 := by abel
        _ = 0 := triangle_polygonEdge_closure points
    have base := supported_triangle_principalTurn
      (polygonEdge points 2) (polygonEdge points 0) (polygonEdge points 1)
      orientation orientation_cases closure
      (by
        rw [polygonEdge_triangle_two, polygonEdge_triangle_one]
        simpa [cyclicSucc, neg_sub] using supportCross)
    ring_nf at base ⊢
    exact base


structure ProtectedReduction (size : ℕ) (points : Fin (size + 4) → ℝ × ℝ)
    (support : Fin (size + 4)) (orientation : ℝ) where
  reducedPoints : Fin (size + 3) → ℝ × ℝ
  reducedSupport : Fin (size + 3)
  reducedSimple : CyclicSegmentSimple reducedPoints
  reducedSupported : @StrictlySupported (size + 2) reducedPoints reducedSupport orientation
  principalTurnSum_eq :
    (∑ index, principalTurn (polygonEdge points index)
        (polygonEdge points (cyclicSucc index))) =
      ∑ index, principalTurn (polygonEdge reducedPoints index)
        (polygonEdge reducedPoints (cyclicSucc index))

noncomputable def fixedEarProtectedReduction {size : ℕ}
    (points : Fin (size + 4) → ℝ × ℝ) (support : Fin (size + 2))
    (orientation : ℝ)
    (slideSimple : ∀ amount : Set.Icc (0 : ℝ) 1,
      CyclicSegmentSimple (earSlideOne points amount.1))
    (reducedSimple : CyclicSegmentSimple (deleteVertexOne points))
    (supported : @StrictlySupported (size + 3) points support.succ.succ orientation) :
    ProtectedReduction size points support.succ.succ orientation where
  reducedPoints := deleteVertexOne points
  reducedSupport := support.succ
  reducedSimple := reducedSimple
  reducedSupported := deleteVertexOne_strictlySupported points support orientation supported
  principalTurnSum_eq := earSlideOne_principalTurnSum_eq_deleteVertexOne points slideSimple

lemma supported_polygon_principalTurn_of_reductions
    (orientation : ℤ) (orientation_cases : orientation = 1 ∨ orientation = -1)
    (reductions : ∀ (size : ℕ) (points : Fin (size + 4) → ℝ × ℝ)
      (support : Fin (size + 4)),
      CyclicSegmentSimple points →
      @StrictlySupported (size + 3) points support (orientation : ℝ) →
      ProtectedReduction size points support (orientation : ℝ)) :
    ∀ (excess : ℕ) (points : Fin (excess + 3) → ℝ × ℝ)
      (support : Fin (excess + 3)),
      CyclicSegmentSimple points →
      @StrictlySupported (excess + 2) points support (orientation : ℝ) →
      (∑ index, principalTurn (polygonEdge points index)
          (polygonEdge points (cyclicSucc index))) =
        (orientation : ℝ) * (2 * Real.pi) := by
  intro excess
  induction excess with
  | zero =>
      intro points support _ supported
      exact supported_triangle_polygon_principalTurn points support orientation
        orientation_cases supported
  | succ size inductionHypothesis =>
      intro points support simple supported
      let reduction := reductions size points support simple supported
      rw [reduction.principalTurnSum_eq]
      exact inductionHypothesis reduction.reducedPoints reduction.reducedSupport
        reduction.reducedSimple reduction.reducedSupported


def IsCyclicReindex {size : ℕ} (reindex : Equiv.Perm (Fin (size + 1))) : Prop :=
  ∀ index, reindex (cyclicSucc index) = cyclicSucc (reindex index)

lemma isCyclicReindex_finCycle {size : ℕ} (shift : Fin (size + 1)) :
    IsCyclicReindex (finCycle shift) := by
  intro index
  rw [cyclicSucc_eq_finRotate, cyclicSucc_eq_finRotate]
  simp only [finCycle_apply, finRotate_apply]
  abel

lemma IsCyclicReindex.symm {size : ℕ} {reindex : Equiv.Perm (Fin (size + 1))}
    (cyclic : IsCyclicReindex reindex) : IsCyclicReindex reindex.symm := by
  intro index
  apply reindex.injective
  rw [reindex.apply_symm_apply, cyclic, reindex.apply_symm_apply]

noncomputable def reindexPoints {size : ℕ} (reindex : Equiv.Perm (Fin (size + 1)))
    (points : Fin (size + 1) → ℝ × ℝ) : Fin (size + 1) → ℝ × ℝ :=
  points ∘ reindex

@[simp] lemma reindexPoints_apply {size : ℕ} (reindex : Equiv.Perm (Fin (size + 1)))
    (points : Fin (size + 1) → ℝ × ℝ) (index : Fin (size + 1)) :
    reindexPoints reindex points index = points (reindex index) := rfl

lemma polygonEdge_reindexPoints {size : ℕ} {reindex : Equiv.Perm (Fin (size + 1))}
    (cyclic : IsCyclicReindex reindex) (points : Fin (size + 1) → ℝ × ℝ)
    (index : Fin (size + 1)) :
    polygonEdge (reindexPoints reindex points) index = polygonEdge points (reindex index) := by
  simp only [polygonEdge, reindexPoints_apply]
  rw [cyclic]

lemma cyclicSegment_reindexPoints {size : ℕ}
    {reindex : Equiv.Perm (Fin (size + 1))} (cyclic : IsCyclicReindex reindex)
    (points : Fin (size + 1) → ℝ × ℝ) (index : Fin (size + 1)) :
    cyclicSegment (reindexPoints reindex points) index = cyclicSegment points (reindex index) := by
  simp only [cyclicSegment, reindexPoints_apply]
  rw [cyclic]

lemma cyclicSegmentSimple_reindexPoints {size : ℕ}
    {reindex : Equiv.Perm (Fin (size + 1))} (cyclic : IsCyclicReindex reindex)
    {points : Fin (size + 1) → ℝ × ℝ} (simple : CyclicSegmentSimple points) :
    CyclicSegmentSimple (reindexPoints reindex points) := by
  constructor
  · exact simple.1.comp reindex.injective
  · intro left right indices_ne
    have mapped_ne : reindex left ≠ reindex right := reindex.injective.ne indices_ne
    have original := simple.2 (reindex left) (reindex right) mapped_ne
    by_cases left_next : cyclicSucc left = right
    · have mapped_next : cyclicSucc (reindex left) = reindex right := by
        rw [← cyclic, left_next]
      rw [if_pos left_next]
      rw [if_pos mapped_next] at original
      simpa only [cyclicSegment_reindexPoints cyclic, reindexPoints_apply] using original
    · have mapped_not_next : cyclicSucc (reindex left) ≠ reindex right := by
        intro mapped_next
        apply left_next
        apply reindex.injective
        rw [cyclic, mapped_next]
      rw [if_neg left_next]
      rw [if_neg mapped_not_next] at original
      by_cases right_next : cyclicSucc right = left
      · have mapped_next : cyclicSucc (reindex right) = reindex left := by
          rw [← cyclic, right_next]
        rw [if_pos right_next]
        rw [if_pos mapped_next] at original
        simpa only [cyclicSegment_reindexPoints cyclic, reindexPoints_apply] using original
      · have mapped_not_next : cyclicSucc (reindex right) ≠ reindex left := by
          intro mapped_next
          apply right_next
          apply reindex.injective
          rw [cyclic, mapped_next]
        rw [if_neg right_next]
        rw [if_neg mapped_not_next] at original
        simpa only [cyclicSegment_reindexPoints cyclic] using original

lemma strictlySupported_reindexPoints {size : ℕ}
    {reindex : Equiv.Perm (Fin (size + 1))} (cyclic : IsCyclicReindex reindex)
    {points : Fin (size + 1) → ℝ × ℝ} {support : Fin (size + 1)} {orientation : ℝ}
    (supported : StrictlySupported points support orientation) :
    StrictlySupported (reindexPoints reindex points) (reindex.symm support) orientation := by
  intro index index_ne_support index_ne_successor
  have mapped_ne_support : reindex index ≠ support := by
    intro mapped_eq
    apply index_ne_support
    rw [← mapped_eq, reindex.symm_apply_apply]
  have mapped_ne_successor : reindex index ≠ cyclicSucc support := by
    intro mapped_eq
    apply index_ne_successor
    apply reindex.injective
    rw [cyclic, mapped_eq, reindex.apply_symm_apply]
  have original := supported (reindex index) mapped_ne_support mapped_ne_successor
  simp only [reindexPoints_apply, reindex.apply_symm_apply]
  rw [cyclic, reindex.apply_symm_apply]
  exact original

lemma polygonPrincipalTurnSum_reindexPoints {size : ℕ}
    {reindex : Equiv.Perm (Fin (size + 1))} (cyclic : IsCyclicReindex reindex)
    (points : Fin (size + 1) → ℝ × ℝ) :
    (∑ index, principalTurn (polygonEdge (reindexPoints reindex points) index)
        (polygonEdge (reindexPoints reindex points) (cyclicSucc index))) =
      ∑ index, principalTurn (polygonEdge points index)
        (polygonEdge points (cyclicSucc index)) := by
  have term_eq : ∀ index,
      principalTurn (polygonEdge (reindexPoints reindex points) index)
          (polygonEdge (reindexPoints reindex points) (cyclicSucc index)) =
        principalTurn (polygonEdge points (reindex index))
          (polygonEdge points (cyclicSucc (reindex index))) := by
    intro index
    rw [polygonEdge_reindexPoints cyclic, polygonEdge_reindexPoints cyclic, cyclic]
  simp_rw [term_eq]
  exact Equiv.sum_comp reindex
    (fun index => principalTurn (polygonEdge points index)
      (polygonEdge points (cyclicSucc index)))

noncomputable def reindexedFixedEarProtectedReduction {size : ℕ}
    (points : Fin (size + 4) → ℝ × ℝ) (originalSupport : Fin (size + 4))
    (orientation : ℝ) (reindex : Equiv.Perm (Fin (size + 4)))
    (cyclic : IsCyclicReindex reindex) (fixedSupport : Fin (size + 2))
    (support_eq : reindex fixedSupport.succ.succ = originalSupport)
    (slideSimple : ∀ amount : Set.Icc (0 : ℝ) 1,
      CyclicSegmentSimple (earSlideOne (reindexPoints reindex points) amount.1))
    (reducedSimple :
      CyclicSegmentSimple (deleteVertexOne (reindexPoints reindex points)))
    (supported : @StrictlySupported (size + 3) points originalSupport orientation) :
    ProtectedReduction size points originalSupport orientation := by
  have reindexedSupported : @StrictlySupported (size + 3)
      (reindexPoints reindex points) fixedSupport.succ.succ orientation := by
    have transferred := strictlySupported_reindexPoints cyclic supported
    rwa [← support_eq, reindex.symm_apply_apply] at transferred
  let fixedReduction := fixedEarProtectedReduction (reindexPoints reindex points)
    fixedSupport orientation slideSimple reducedSimple reindexedSupported
  exact
    { reducedPoints := fixedReduction.reducedPoints
      reducedSupport := fixedReduction.reducedSupport
      reducedSimple := fixedReduction.reducedSimple
      reducedSupported := fixedReduction.reducedSupported
      principalTurnSum_eq :=
        (polygonPrincipalTurnSum_reindexPoints cyclic points).symm.trans
          fixedReduction.principalTurnSum_eq }

lemma finCycle_tip_sub_one_apply_one {size : ℕ} (tip : Fin (size + 1)) :
    finCycle (tip - 1) 1 = tip := by
  simp only [finCycle_apply]
  abel

lemma exists_fixedSupport_of_ne_reindex_zero_one {size : ℕ}
    (reindex : Equiv.Perm (Fin (size + 4))) (originalSupport : Fin (size + 4))
    (support_ne_zero : originalSupport ≠ reindex 0)
    (support_ne_one : originalSupport ≠ reindex 1) :
    ∃ fixedSupport : Fin (size + 2),
      reindex fixedSupport.succ.succ = originalSupport := by
  let rotatedSupport := reindex.symm originalSupport
  have rotated_ne_zero : rotatedSupport ≠ 0 := by
    intro rotated_eq
    apply support_ne_zero
    rw [← reindex.apply_symm_apply originalSupport, show reindex.symm originalSupport =
      rotatedSupport by rfl, rotated_eq]
  have rotated_ne_one : rotatedSupport ≠ 1 := by
    intro rotated_eq
    apply support_ne_one
    rw [← reindex.apply_symm_apply originalSupport, show reindex.symm originalSupport =
      rotatedSupport by rfl, rotated_eq]
  have rotated_val_ne_zero : rotatedSupport.1 ≠ 0 := by
    intro value_eq
    exact rotated_ne_zero (Fin.ext value_eq)
  have rotated_val_ne_one : rotatedSupport.1 ≠ 1 := by
    intro value_eq
    apply rotated_ne_one
    apply Fin.ext
    simpa using value_eq
  let fixedSupport : Fin (size + 2) :=
    ⟨rotatedSupport.1 - 2, by omega⟩
  refine ⟨fixedSupport, ?_⟩
  have fixed_eq : fixedSupport.succ.succ = rotatedSupport := by
    apply Fin.ext
    dsimp [fixedSupport]
    omega
  rw [fixed_eq]
  exact reindex.apply_symm_apply originalSupport


noncomputable def earReindex {size : ℕ} (tip : Fin (size + 4)) :
    Equiv.Perm (Fin (size + 4)) :=
  finCycle (tip - 1)

lemma earReindex_cyclic {size : ℕ} (tip : Fin (size + 4)) :
    IsCyclicReindex (earReindex tip) :=
  isCyclicReindex_finCycle _

lemma earReindex_one {size : ℕ} (tip : Fin (size + 4)) :
    earReindex tip 1 = tip :=
  finCycle_tip_sub_one_apply_one tip

def StrongEar {size : ℕ} (points : Fin (size + 4) → ℝ × ℝ)
    (tip : Fin (size + 4)) : Prop :=
  (∀ amount : Set.Icc (0 : ℝ) 1,
    CyclicSegmentSimple
      (earSlideOne (reindexPoints (earReindex tip) points) amount.1)) ∧
  CyclicSegmentSimple
    (deleteVertexOne (reindexPoints (earReindex tip) points))

lemma exists_protectedReduction_of_strongEar {size : ℕ}
    (points : Fin (size + 4) → ℝ × ℝ) (originalSupport tip : Fin (size + 4))
    (orientation : ℝ) (strong : StrongEar points tip)
    (tip_ne_support : tip ≠ originalSupport)
    (tip_ne_successor : tip ≠ cyclicSucc originalSupport)
    (supported : @StrictlySupported (size + 3) points originalSupport orientation) :
    Nonempty (ProtectedReduction size points originalSupport orientation) := by
  let reindex := earReindex tip
  have support_ne_one : originalSupport ≠ reindex 1 := by
    rw [earReindex_one]
    exact tip_ne_support.symm
  have support_ne_zero : originalSupport ≠ reindex 0 := by
    intro support_eq
    apply tip_ne_successor
    rw [← earReindex_one tip]
    have cycleZero := earReindex_cyclic tip 0
    have zeroNext : cyclicSucc (0 : Fin (size + 4)) = 1 := by
      simp [cyclicSucc]
    rw [zeroNext, ← support_eq] at cycleZero
    exact cycleZero
  obtain ⟨fixedSupport, support_eq⟩ :=
    exists_fixedSupport_of_ne_reindex_zero_one reindex originalSupport
      support_ne_zero support_ne_one
  exact ⟨reindexedFixedEarProtectedReduction points originalSupport orientation reindex
    (earReindex_cyclic tip) fixedSupport support_eq strong.1 strong.2 supported⟩

structure TwoStrongEars {size : ℕ} (points : Fin (size + 4) → ℝ × ℝ) where
  first : Fin (size + 4)
  second : Fin (size + 4)
  firstStrong : StrongEar points first
  secondStrong : StrongEar points second
  first_ne_second : first ≠ second
  firstNext_ne_second : cyclicSucc first ≠ second
  secondNext_ne_first : cyclicSucc second ≠ first

lemma TwoStrongEars.exists_away_from_edge {size : ℕ}
    {points : Fin (size + 4) → ℝ × ℝ} (ears : TwoStrongEars points)
    (support : Fin (size + 4)) :
    ∃ tip, StrongEar points tip ∧ tip ≠ support ∧ tip ≠ cyclicSucc support := by
  by_cases first_ne_support : ears.first ≠ support
  · by_cases first_ne_successor : ears.first ≠ cyclicSucc support
    · exact ⟨ears.first, ears.firstStrong, first_ne_support, first_ne_successor⟩
    · have first_eq_successor : ears.first = cyclicSucc support :=
        not_ne_iff.mp first_ne_successor
      refine ⟨ears.second, ears.secondStrong, ?_, ?_⟩
      · intro second_eq_support
        apply ears.secondNext_ne_first
        rw [second_eq_support, first_eq_successor]
      · intro second_eq_successor
        apply ears.first_ne_second
        rw [first_eq_successor, second_eq_successor]
  · have first_eq_support : ears.first = support := not_ne_iff.mp first_ne_support
    refine ⟨ears.second, ears.secondStrong, ?_, ?_⟩
    · intro second_eq_support
      exact ears.first_ne_second (first_eq_support.trans second_eq_support.symm)
    · intro second_eq_successor
      apply ears.firstNext_ne_second
      rw [first_eq_support, second_eq_successor]

noncomputable def protectedReduction_of_twoStrongEars {size : ℕ}
    (points : Fin (size + 4) → ℝ × ℝ) (support : Fin (size + 4))
    (orientation : ℝ) (ears : TwoStrongEars points)
    (supported : @StrictlySupported (size + 3) points support orientation) :
    ProtectedReduction size points support orientation := by
  let tip := Classical.choose (ears.exists_away_from_edge support)
  have tip_spec := Classical.choose_spec (ears.exists_away_from_edge support)
  exact Classical.choice (exists_protectedReduction_of_strongEar points support tip
    orientation tip_spec.1 tip_spec.2.1 tip_spec.2.2 supported)

lemma supported_polygon_principalTurn_of_twoStrongEars
    (orientation : ℤ) (orientation_cases : orientation = 1 ∨ orientation = -1)
    (twoEars : ∀ (size : ℕ) (points : Fin (size + 4) → ℝ × ℝ),
      CyclicSegmentSimple points → TwoStrongEars points) :
    ∀ (excess : ℕ) (points : Fin (excess + 3) → ℝ × ℝ)
      (support : Fin (excess + 3)),
      CyclicSegmentSimple points →
      @StrictlySupported (excess + 2) points support (orientation : ℝ) →
      (∑ index, principalTurn (polygonEdge points index)
          (polygonEdge points (cyclicSucc index))) =
        (orientation : ℝ) * (2 * Real.pi) := by
  apply supported_polygon_principalTurn_of_reductions orientation orientation_cases
  intro size points support simple supported
  exact protectedReduction_of_twoStrongEars points support orientation
    (twoEars size points simple) supported

lemma supported_polygon_cyclicHeadingTurnCount_of_twoStrongEars
    (orientation : ℤ) (orientation_cases : orientation = 1 ∨ orientation = -1)
    (twoEars : ∀ (size : ℕ) (points : Fin (size + 4) → ℝ × ℝ),
      CyclicSegmentSimple points → TwoStrongEars points) {excess : ℕ}
    (points : Fin (excess + 3) → ℝ × ℝ) (codes : Fin (excess + 3) → Fin 12)
    (support : Fin (excess + 3))
    (realized : ∀ index,
      SegmentHasHeading (points index) (points (cyclicSucc index)) (codes index))
    (simple : CyclicSegmentSimple points)
    (supported : @StrictlySupported (excess + 2) points support (orientation : ℝ)) :
    cyclicHeadingTurnCount codes = 12 * orientation := by
  apply cyclicHeadingTurnCount_eq_of_principalTurnSum points codes orientation realized
  exact supported_polygon_principalTurn_of_twoStrongEars orientation orientation_cases twoEars
    excess points support simple supported

end Submission.MixedContour
