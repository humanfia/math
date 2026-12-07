import Mathlib

open Filter
open scoped Topology unitInterval

namespace Submission

noncomputable section

variable {X : Type*} [TopologicalSpace X]

private def binaryCover (path : unitInterval → X) (left right : Set X) (side : Bool) :
    Set unitInterval :=
  path ⁻¹' if side then left else right

private theorem binaryCover_isOpen {x y : X} (path : Path x y) {left right : Set X}
    (left_open : IsOpen left) (right_open : IsOpen right) (side : Bool) :
    IsOpen (binaryCover path left right side) := by
  apply IsOpen.preimage path.continuous
  cases side <;> simp [*]

private theorem binaryCover_covers {x y : X} (path : Path x y) {left right : Set X}
    (path_mem : ∀ t, path t ∈ left ∪ right) :
    Set.univ ⊆ ⋃ side, binaryCover path left right side := by
  intro t _
  rcases path_mem t with point_mem | point_mem
  · exact Set.mem_iUnion.mpr ⟨true, by simpa [binaryCover]⟩
  · exact Set.mem_iUnion.mpr ⟨false, by simpa [binaryCover]⟩

theorem exists_path_subdivision_of_open_binary_cover {x y : X} (path : Path x y)
    {left right : Set X} (left_open : IsOpen left) (right_open : IsOpen right)
    (path_mem : ∀ t, path t ∈ left ∪ right) :
    ∃ (pieceCount : ℕ) (times : Fin (pieceCount + 1) → unitInterval)
      (side : Fin pieceCount → Bool),
      0 < pieceCount ∧ times 0 = 0 ∧ times (Fin.last pieceCount) = 1 ∧
        Monotone times ∧
          ∀ piece,
            Set.range (path.subpath (times piece.castSucc) (times piece.succ)) ⊆
              if side piece then left else right := by
  obtain ⟨times, times_zero, times_mono, ⟨threshold, threshold_spec⟩, interval_spec⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := binaryCover path left right)
      (binaryCover_isOpen path left_open right_open)
      (binaryCover_covers path path_mem)
  have threshold_pos : 0 < threshold := by
    by_contra threshold_not_pos
    have threshold_zero : threshold = 0 := Nat.eq_zero_of_not_pos threshold_not_pos
    have zero_eq_one : (0 : unitInterval) = 1 := by
      rw [← times_zero, ← threshold_spec 0 (threshold_zero ▸ le_rfl)]
    exact zero_ne_one (congr_arg Subtype.val zero_eq_one)
  let finiteTimes : Fin (threshold + 1) → unitInterval := fun index => times index
  have finiteTimes_zero : finiteTimes 0 = 0 := times_zero
  have finiteTimes_last : finiteTimes (Fin.last threshold) = 1 := by
    exact threshold_spec threshold le_rfl
  have finiteTimes_mono : Monotone finiteTimes := fun _ _ h => times_mono h
  choose side interval_subset using interval_spec
  let finiteSide : Fin threshold → Bool := fun piece => side piece
  refine ⟨threshold, finiteTimes, finiteSide, threshold_pos, finiteTimes_zero,
    finiteTimes_last, finiteTimes_mono, ?_⟩
  intro piece point point_mem
  rw [Path.range_subpath_of_le _ _ _
    (finiteTimes_mono (Fin.castSucc_le_succ piece))] at point_mem
  obtain ⟨parameter, parameter_mem, rfl⟩ := point_mem
  have parameter_mem_cover :
      parameter ∈ binaryCover path left right (finiteSide piece) :=
    interval_subset piece parameter_mem
  simpa [binaryCover, finiteSide] using parameter_mem_cover

theorem Path.Homotopic.of_isSimplyConnected {region : Set X}
    (region_simplyConnected : IsSimplyConnected region) {x y : X}
    (first second : Path x y) (first_range : Set.range first ⊆ region)
    (second_range : Set.range second ⊆ region) : first.Homotopic second := by
  let x' : region := ⟨x, first_range first.source_mem_range⟩
  let y' : region := ⟨y, first_range first.target_mem_range⟩
  let first' : Path x' y' :=
    { toFun := fun t => ⟨first t, first_range ⟨t, rfl⟩⟩
      source' := Subtype.ext first.source
      target' := Subtype.ext first.target }
  let second' : Path x' y' :=
    { toFun := fun t => ⟨second t, second_range ⟨t, rfl⟩⟩
      source' := Subtype.ext second.source
      target' := Subtype.ext second.target }
  letI : SimplyConnectedSpace region := region_simplyConnected.simplyConnectedSpace
  have lifted_homotopy : first'.Homotopic second' :=
    SimplyConnectedSpace.paths_homotopic first' second'
  let inclusion : C(region, X) := ⟨((↑) : region → X), continuous_subtype_val⟩
  have first_map : first'.map inclusion.continuous = first := by
    ext t
    rfl
  have second_map : second'.map inclusion.continuous = second := by
    ext t
    rfl
  simpa only [first_map, second_map] using lifted_homotopy.map inclusion

theorem Path.Homotopic.concat_coboundary {pieceCount : ℕ}
    (points : Fin (pieceCount + 1) → X) (base : X)
    (connector : (index : Fin (pieceCount + 1)) → Path (points index) base) :
    (Path.concat points fun piece =>
      (connector piece.castSucc).trans (connector piece.succ).symm).Homotopic
        ((connector 0).trans (connector (Fin.last pieceCount)).symm) := by
  rw [← Path.Homotopic.Quotient.eq]
  induction pieceCount with
  | zero => simp [Path.concat_zero]
  | succ pieceCount inductionHypothesis =>
      rw [Path.concat_succ]
      change (Path.Homotopic.Quotient.mk _).trans
        (Path.Homotopic.Quotient.mk _) = _
      rw [Path.Homotopic.Quotient.mk_trans]
      simp_rw [← Fin.castSucc_succ]
      have prefix_homotopy := inductionHypothesis
        (points := points ∘ Fin.castSucc) (connector := fun index => connector index.castSucc)
      simp only [Function.comp_apply] at prefix_homotopy
      have prefix_eq :
          Path.Homotopic.Quotient.mk
              (Path.concat (points ∘ Fin.castSucc)
                (fun piece => (connector piece.castSucc.castSucc).trans
                  (connector piece.succ.castSucc).symm)) =
            Path.Homotopic.Quotient.mk
              ((connector 0).trans (connector (Fin.last pieceCount).castSucc).symm) := by
        convert prefix_homotopy using 1 <;> simp
      calc
        _ = (Path.Homotopic.Quotient.mk
              ((connector 0).trans (connector (Fin.last pieceCount).castSucc).symm)).trans
              (Path.Homotopic.Quotient.mk
                ((connector (Fin.last pieceCount).castSucc).trans
                  (connector (Fin.last pieceCount).succ).symm)) :=
            congrArg (fun pathClass => pathClass.trans
              (Path.Homotopic.Quotient.mk
                ((connector (Fin.last pieceCount).castSucc).trans
                  (connector (Fin.last pieceCount).succ).symm))) prefix_eq
        _ = _ := by
          simp only [Path.Homotopic.Quotient.mk_trans,
            Path.Homotopic.Quotient.mk_symm, Fin.succ_last]
          rw [← Path.Homotopic.Quotient.trans_assoc]
          rw [Path.Homotopic.Quotient.trans_assoc
                (Path.Homotopic.Quotient.mk (connector 0))
                (Path.Homotopic.Quotient.mk
                  (connector (Fin.last pieceCount).castSucc)).symm
                (Path.Homotopic.Quotient.mk
                  (connector (Fin.last pieceCount).castSucc)),
            Path.Homotopic.Quotient.symm_trans,
            Path.Homotopic.Quotient.trans_refl]

def binaryRegion (left right : Set X) (side : Bool) : Set X :=
  if side then left else right

lemma binaryRegion_isSimplyConnected {left right : Set X}
    (left_sc : IsSimplyConnected left) (right_sc : IsSimplyConnected right) (side : Bool) :
    IsSimplyConnected (binaryRegion left right side) := by
  cases side <;> simp [binaryRegion, *]

lemma binaryRegion_inter_isPathConnected {left right : Set X}
    (left_pc : IsPathConnected left) (right_pc : IsPathConnected right)
    (inter_pc : IsPathConnected (left ∩ right)) (first second : Bool) :
    IsPathConnected (binaryRegion left right first ∩ binaryRegion left right second) := by
  cases first <;> cases second
  · simpa [binaryRegion] using right_pc
  · simpa [binaryRegion, Set.inter_comm] using inter_pc
  · simpa [binaryRegion] using inter_pc
  · simpa [binaryRegion] using left_pc

omit [TopologicalSpace X] in
lemma binaryRegion_mem_of_mem_inter {left right : Set X} {point : X}
    (point_mem : point ∈ left ∩ right) (side : Bool) :
    point ∈ binaryRegion left right side := by
  cases side <;> simp_all [binaryRegion]

theorem simplyConnectedSpace_of_open_binary_cover {left right : Set X}
    (left_open : IsOpen left) (right_open : IsOpen right)
    (left_sc : IsSimplyConnected left) (right_sc : IsSimplyConnected right)
    (inter_pc : IsPathConnected (left ∩ right)) (cover : left ∪ right = Set.univ) :
    SimplyConnectedSpace X := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨pathConnectedSpace_iff_univ.mpr ?_, ?_⟩
  · rw [← cover]
    exact left_sc.isPathConnected.union right_sc.isPathConnected inter_pc.nonempty
  intro base path
  have path_mem (parameter : unitInterval) : path parameter ∈ left ∪ right := by
    rw [cover]
    trivial
  obtain ⟨pieceCount, times, side, pieceCount_pos, times_zero, times_last,
      times_mono, piece_range⟩ :=
    exists_path_subdivision_of_open_binary_cover path left_open right_open path_mem
  obtain ⟨pieceCount, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pieceCount_pos.ne'
  let points : Fin (pieceCount + 1 + 1) → X := fun index => path (times index)
  let pieces : (piece : Fin (pieceCount + 1)) →
      Path (points piece.castSucc) (points piece.succ) := fun piece =>
    path.subpath (times piece.castSucc) (times piece.succ)
  have pieces_range (piece : Fin (pieceCount + 1)) :
      Set.range (pieces piece) ⊆ binaryRegion left right (side piece) := by
    simpa only [binaryRegion, pieces] using piece_range piece
  obtain ⟨commonPoint, commonPoint_mem⟩ := inter_pc.nonempty
  have commonPoint_mem_region (which : Bool) :
      commonPoint ∈ binaryRegion left right which :=
    binaryRegion_mem_of_mem_inter commonPoint_mem which
  have endpoint_eq : points (Fin.last (pieceCount + 1)) = points 0 := by
    simp [points, times_zero, times_last]
  have point_zero_eq : points 0 = base := by
    simp [points, times_zero]
  have zero_mem_first : points 0 ∈ binaryRegion left right (side 0) := by
    exact pieces_range 0 (pieces 0).source_mem_range
  have zero_mem_last : points 0 ∈ binaryRegion left right (side (Fin.last pieceCount)) := by
    rw [← endpoint_eq]
    exact pieces_range (Fin.last pieceCount) (pieces (Fin.last pieceCount)).target_mem_range
  let zeroJoined : JoinedIn
      (binaryRegion left right (side (Fin.last pieceCount)) ∩
        binaryRegion left right (side 0)) (points 0) commonPoint :=
    (binaryRegion_inter_isPathConnected left_sc.isPathConnected right_sc.isPathConnected
      inter_pc _ _).joinedIn (points 0) ⟨zero_mem_last, zero_mem_first⟩ commonPoint
        ⟨commonPoint_mem_region _, commonPoint_mem_region _⟩
  let zeroConnector : Path (points 0) commonPoint := zeroJoined.somePath
  have zeroConnector_range :
      Set.range zeroConnector ⊆
        binaryRegion left right (side (Fin.last pieceCount)) ∩
          binaryRegion left right (side 0) := by
    intro point point_mem
    obtain ⟨parameter, parameter_eq⟩ := point_mem
    rw [← parameter_eq]
    exact zeroJoined.somePath_mem parameter
  have internal_mem (index : Fin pieceCount) :
      points index.castSucc.succ ∈
        binaryRegion left right (side index.castSucc) ∩
          binaryRegion left right (side index.succ) := by
    constructor
    · exact pieces_range index.castSucc (pieces index.castSucc).target_mem_range
    · simpa only [Fin.succ_castSucc] using
        pieces_range index.succ (pieces index.succ).source_mem_range
  let internalJoined (index : Fin pieceCount) : JoinedIn
      (binaryRegion left right (side index.castSucc) ∩
        binaryRegion left right (side index.succ))
      (points index.castSucc.succ) commonPoint :=
    (binaryRegion_inter_isPathConnected left_sc.isPathConnected right_sc.isPathConnected
      inter_pc _ _).joinedIn (points index.castSucc.succ) (internal_mem index) commonPoint
        ⟨commonPoint_mem_region _, commonPoint_mem_region _⟩
  let internalConnector (index : Fin pieceCount) :
      Path (points index.castSucc.succ) commonPoint :=
    (internalJoined index).somePath
  have internalConnector_range (index : Fin pieceCount) :
      Set.range (internalConnector index) ⊆
        binaryRegion left right (side index.castSucc) ∩
          binaryRegion left right (side index.succ) := by
    intro point point_mem
    obtain ⟨parameter, parameter_eq⟩ := point_mem
    rw [← parameter_eq]
    exact (internalJoined index).somePath_mem parameter
  let finiteConnector : (index : Fin (pieceCount + 1)) →
      Path (points index.castSucc) commonPoint :=
    Fin.cases zeroConnector internalConnector
  let connector : (index : Fin (pieceCount + 1 + 1)) → Path (points index) commonPoint :=
    Fin.cases zeroConnector
      (Fin.lastCases (zeroConnector.cast endpoint_eq rfl) internalConnector)
  have connector_start_range (piece : Fin (pieceCount + 1)) :
      Set.range (connector piece.castSucc) ⊆ binaryRegion left right (side piece) := by
    refine Fin.cases ?_ (fun index => ?_) piece
    · change Set.range zeroConnector ⊆ binaryRegion left right (side 0)
      intro point point_mem
      exact (zeroConnector_range point_mem).2
    · rw [Fin.castSucc_succ]
      simp only [connector, Fin.cases_succ, Fin.lastCases_castSucc]
      intro point point_mem
      exact (internalConnector_range index point_mem).2
  have connector_end_range (piece : Fin (pieceCount + 1)) :
      Set.range (connector piece.succ) ⊆ binaryRegion left right (side piece) := by
    refine Fin.lastCases ?_ (fun index => ?_) piece
    · simp only [connector, Fin.cases_succ, Fin.lastCases_last]
      intro point point_mem
      apply (zeroConnector_range ?_).1
      simpa only [Path.cast_coe] using point_mem
    · simp only [connector, Fin.cases_succ, Fin.lastCases_castSucc]
      intro point point_mem
      exact (internalConnector_range index point_mem).1
  let replacement (piece : Fin (pieceCount + 1)) :
      Path (points piece.castSucc) (points piece.succ) :=
    (connector piece.castSucc).trans (connector piece.succ).symm
  have replacement_range (piece : Fin (pieceCount + 1)) :
      Set.range (replacement piece) ⊆ binaryRegion left right (side piece) := by
    simp only [replacement, Path.trans_range, Path.symm_range]
    exact Set.union_subset (connector_start_range piece) (connector_end_range piece)
  have piece_homotopy (piece : Fin (pieceCount + 1)) :
      (pieces piece).Homotopic (replacement piece) :=
    Path.Homotopic.of_isSimplyConnected
      (binaryRegion_isSimplyConnected left_sc right_sc (side piece))
      (pieces piece) (replacement piece) (pieces_range piece) (replacement_range piece)
  have concat_homotopy :
      (Path.concat points pieces).Homotopic (Path.concat points replacement) :=
    Path.Homotopic.concat_hcomp points pieces replacement piece_homotopy
  have replacement_homotopy :
      (Path.concat points replacement).Homotopic
        ((connector 0).trans (connector (Fin.last (pieceCount + 1))).symm) :=
    Path.Homotopic.concat_coboundary points commonPoint connector
  have connector_zero_coe :
      (connector 0 : unitInterval → X) = zeroConnector := by
    rfl
  have connector_last_coe :
      (connector (Fin.last (pieceCount + 1)) : unitInterval → X) = zeroConnector := by
    rw [← Fin.succ_last]
    simp only [connector, Fin.cases_succ, Fin.lastCases_last, Path.cast_coe]
  have terminal_eq :
      (((connector 0).trans (connector (Fin.last (pieceCount + 1))).symm).cast
        rfl endpoint_eq.symm) = zeroConnector.trans zeroConnector.symm := by
    ext parameter
    simp only [Path.cast_coe, Path.trans_apply, Path.symm_apply]
    rw [connector_zero_coe, connector_last_coe]
  have terminal_null :
      (((connector 0).trans (connector (Fin.last (pieceCount + 1))).symm).cast
        rfl endpoint_eq.symm).Homotopic (Path.refl (points 0)) := by
    rw [terminal_eq, ← Path.Homotopic.Quotient.eq]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_symm]
  have replacement_null :
      (Path.concat points replacement).cast rfl endpoint_eq.symm |>.Homotopic
        (Path.refl (points 0)) :=
    (replacement_homotopy.pathCast rfl endpoint_eq.symm).trans terminal_null
  have concat_null :
      (Path.concat points pieces).cast rfl endpoint_eq.symm |>.Homotopic
        (Path.refl (points 0)) :=
    (concat_homotopy.pathCast rfl endpoint_eq.symm).trans replacement_null
  have subdivision_homotopy := Path.Homotopic.concat_subpath path times
  have subdivision_endpoint_eq :
      (path ∘ times) 0 = (path ∘ times) (Fin.last (pieceCount + 1)) := by
    simpa [points] using endpoint_eq.symm
  have subdivision_closed :=
    subdivision_homotopy.pathCast rfl subdivision_endpoint_eq
  let liftedOriginal : Path (points 0) (points 0) := path.cast point_zero_eq point_zero_eq
  have subpath_closed_eq :
      (path.subpath (times 0) (times (Fin.last (pieceCount + 1)))).cast rfl subdivision_endpoint_eq =
        liftedOriginal := by
    ext parameter
    change path (Set.Icc.convexComb (times 0)
      (times (Fin.last (pieceCount + 1))) parameter) = path parameter
    rw [times_zero, times_last, Set.Icc.convexComb_zero_one]
  have lifted_to_concat :
      liftedOriginal.Homotopic ((Path.concat points pieces).cast rfl endpoint_eq.symm) := by
    rw [← subpath_closed_eq]
    exact subdivision_closed.symm
  have lifted_null : liftedOriginal.Homotopic (Path.refl (points 0)) :=
    lifted_to_concat.trans concat_null
  have result := lifted_null.pathCast point_zero_eq.symm point_zero_eq.symm
  convert result using 1
  · ext parameter
    rfl
  · ext parameter
    exact point_zero_eq.symm

theorem isSimplyConnected_union_of_isOpen {left right : Set X}
    (left_open : IsOpen left) (right_open : IsOpen right)
    (left_sc : IsSimplyConnected left) (right_sc : IsSimplyConnected right)
    (inter_pc : IsPathConnected (left ∩ right)) :
    IsSimplyConnected (left ∪ right) := by
  let unionSet := left ∪ right
  let left' : Set unionSet := ((↑) : unionSet → X) ⁻¹' left
  let right' : Set unionSet := ((↑) : unionSet → X) ⁻¹' right
  have left'_open : IsOpen left' := left_open.preimage continuous_subtype_val
  have right'_open : IsOpen right' := right_open.preimage continuous_subtype_val
  have left_image : ((↑) : unionSet → X) '' left' = left := by
    change ((↑) : unionSet → X) '' (((↑) : unionSet → X) ⁻¹' left) = left
    rw [Subtype.image_preimage_val, Set.inter_eq_right]
    exact Set.subset_union_left
  have right_image : ((↑) : unionSet → X) '' right' = right := by
    change ((↑) : unionSet → X) '' (((↑) : unionSet → X) ⁻¹' right) = right
    rw [Subtype.image_preimage_val, Set.inter_eq_right]
    exact Set.subset_union_right
  have left'_sc : IsSimplyConnected left' := by
    rw [← Topology.IsEmbedding.subtypeVal.isSimplyConnected_image, left_image]
    exact left_sc
  have right'_sc : IsSimplyConnected right' := by
    rw [← Topology.IsEmbedding.subtypeVal.isSimplyConnected_image, right_image]
    exact right_sc
  have inter'_pc : IsPathConnected (left' ∩ right') := by
    have preimage_pc := inter_pc.preimage_coe (U := unionSet) (by
      intro point point_mem
      exact Or.inl point_mem.1)
    simpa only [left', right', Set.preimage_inter] using preimage_pc
  have cover' : left' ∪ right' = Set.univ := by
    ext point
    constructor
    · intro
      trivial
    · intro
      exact point.property
  exact simplyConnectedSpace_of_open_binary_cover left'_open right'_open
    left'_sc right'_sc inter'_pc cover'

theorem isSimplyConnected_iUnion_of_directed_isOpen {ι : Type*} [Nonempty ι]
    (sets : ι → Set X) (sets_open : ∀ index, IsOpen (sets index))
    (sets_directed : Directed (· ⊆ ·) sets)
    (sets_isSimplyConnected : ∀ index, IsSimplyConnected (sets index)) :
    IsSimplyConnected (⋃ index, sets index) := by
  rw [isSimplyConnected_iff_exists_homotopy_refl_forall_mem]
  constructor
  · rw [isPathConnected_iff]
    let baseIndex : ι := Classical.choice inferInstance
    obtain ⟨basePoint, basePoint_mem⟩ :=
      (sets_isSimplyConnected baseIndex).nonempty
    refine ⟨⟨basePoint, Set.mem_iUnion.mpr ⟨baseIndex, basePoint_mem⟩⟩, ?_⟩
    intro first first_mem second second_mem
    rw [Set.mem_iUnion] at first_mem second_mem
    obtain ⟨firstIndex, first_mem⟩ := first_mem
    obtain ⟨secondIndex, second_mem⟩ := second_mem
    obtain ⟨commonIndex, first_subset, second_subset⟩ :=
      sets_directed firstIndex secondIndex
    exact (sets_isSimplyConnected commonIndex).isPathConnected.joinedIn first
      (first_subset first_mem) second (second_subset second_mem) |>.mono
        (Set.subset_iUnion sets commonIndex)
  · intro point path path_mem
    have range_compact : IsCompact (Set.range path) :=
      isCompact_range path.continuous
    have range_subset : Set.range path ⊆ ⋃ index, sets index := by
      rintro _ ⟨parameter, rfl⟩
      exact path_mem parameter
    obtain ⟨indices, range_subset_finite_union⟩ :=
      range_compact.elim_finite_subcover sets sets_open range_subset
    obtain ⟨commonIndex, commonIndex_spec⟩ := sets_directed.finset_le indices
    have path_mem_common (parameter : Set.Icc (0 : ℝ) 1) :
        path parameter ∈ sets commonIndex := by
      have path_mem_finite_union :=
        range_subset_finite_union (Set.mem_range_self parameter)
      rw [Set.mem_iUnion] at path_mem_finite_union
      obtain ⟨index, path_mem_finite_union⟩ := path_mem_finite_union
      rw [Set.mem_iUnion] at path_mem_finite_union
      obtain ⟨index_mem, path_mem_index⟩ := path_mem_finite_union
      exact commonIndex_spec index index_mem path_mem_index
    obtain ⟨homotopy, homotopy_mem⟩ :=
      (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp
        (sets_isSimplyConnected commonIndex)).2 point path path_mem_common
    exact ⟨homotopy, fun parameter ↦
      Set.mem_iUnion.mpr ⟨commonIndex, homotopy_mem parameter⟩⟩


end

end Submission
