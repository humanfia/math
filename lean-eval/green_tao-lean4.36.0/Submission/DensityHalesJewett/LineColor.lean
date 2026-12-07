import Submission.DensityHalesJewett.Subspace

open Combinatorics
open scoped symmDiff

namespace Submission.Helpers

@[ext] private structure MarkedFinset where
  support : Finset ℕ
  weight : ℕ

private instance : One MarkedFinset := ⟨⟨∅, 0⟩⟩

private instance : Mul MarkedFinset where
  mul first second :=
    ⟨first.support ∆ second.support, first.weight + second.weight⟩

private instance : CommMonoid MarkedFinset where
  one := 1
  mul := (· * ·)
  one_mul value := by
    apply MarkedFinset.ext
    · change (∅ : Finset ℕ) ∆ value.support = value.support
      exact bot_symmDiff value.support
    · change 0 + value.weight = value.weight
      exact Nat.zero_add _
  mul_one value := by
    apply MarkedFinset.ext
    · change value.support ∆ (∅ : Finset ℕ) = value.support
      exact symmDiff_bot value.support
    · change value.weight + 0 = value.weight
      exact Nat.add_zero _
  mul_assoc first second third := by
    apply MarkedFinset.ext
    · exact symmDiff_assoc first.support second.support third.support
    · simp [HMul.hMul, Mul.mul, Nat.add_assoc]
  mul_comm first second := by
    apply MarkedFinset.ext
    · exact symmDiff_comm first.support second.support
    · simp [HMul.hMul, Mul.mul, Nat.add_comm]

@[simp] private lemma marked_support_one : (1 : MarkedFinset).support = ∅ := rfl

@[simp] private lemma marked_support_mul (first second : MarkedFinset) :
    (first * second).support = first.support ∆ second.support := rfl

private def markedSingletonsFrom (offset : ℕ) : Stream' MarkedFinset :=
  fun index => ⟨{offset + index}, 1⟩

@[simp] private lemma markedSingletonsFrom_zero (offset : ℕ) :
    markedSingletonsFrom offset 0 = ⟨{offset}, 1⟩ := by
  simp [markedSingletonsFrom]

private lemma tail_markedSingletonsFrom (offset : ℕ) :
    (markedSingletonsFrom offset).tail = markedSingletonsFrom (offset + 1) := by
  funext index
  apply MarkedFinset.ext
  · simp only [markedSingletonsFrom, Stream'.get, Stream'.tail, Finset.singleton_inj]
    omega
  · rfl

private lemma marked_mem_fp_shape_aux {stream : Stream' MarkedFinset}
    {value : MarkedFinset} (hvalue : Hindman.FP stream value) :
    ∀ offset, stream = markedSingletonsFrom offset →
    value.weight = value.support.card ∧ value.support.Nonempty ∧
      ∀ index ∈ value.support, offset ≤ index := by
  induction hvalue with
  | head stream =>
      intro offset hstream
      subst stream
      change 1 = ({offset} : Finset ℕ).card ∧
        ({offset} : Finset ℕ).Nonempty ∧
          ∀ index ∈ ({offset} : Finset ℕ), offset ≤ index
      simp
  | of_tail stream value hvalue ih =>
      intro offset hstream
      have htail : stream.tail = markedSingletonsFrom (offset + 1) := by
        rw [hstream, tail_markedSingletonsFrom]
      obtain ⟨hweight, hnonempty, hlower⟩ :=
        ih (offset + 1) htail
      exact ⟨hweight, hnonempty, fun index hindex =>
        (Nat.le_add_right offset 1).trans (hlower index hindex)⟩
  | cons stream value hvalue ih =>
      intro offset hstream
      have htail : stream.tail = markedSingletonsFrom (offset + 1) := by
        rw [hstream, tail_markedSingletonsFrom]
      obtain ⟨hweight, hnonempty, hlower⟩ :=
        ih (offset + 1) htail
      have hhead : stream.head = ⟨{offset}, 1⟩ := by
        rw [hstream]
        rfl
      have hnotMem : offset ∉ value.support := by
        intro hmem
        have := hlower offset hmem
        omega
      have hdisjoint : Disjoint ({offset} : Finset ℕ) value.support := by
        simp [hnotMem]
      have hsymmetric : ({offset} : Finset ℕ) ∆ value.support =
          {offset} ∪ value.support := Finset.symmDiff_eq_union hdisjoint
      constructor
      · rw [hhead]
        change 1 + value.weight = (({offset} : Finset ℕ) ∆ value.support).card
        rw [hsymmetric, Finset.card_union_of_disjoint hdisjoint, hweight]
        simp
      constructor
      · rw [hhead]
        change (({offset} : Finset ℕ) ∆ value.support).Nonempty
        rw [hsymmetric]
        simp
      · intro index hindex
        rw [hhead] at hindex
        change index ∈ ({offset} : Finset ℕ) ∆ value.support at hindex
        rw [hsymmetric] at hindex
        simp only [Finset.mem_union, Finset.mem_singleton] at hindex
        rcases hindex with rfl | hindex
        · exact Nat.le_refl _
        · exact (Nat.le_add_right offset 1).trans (hlower index hindex)

private lemma marked_mem_fp_shape {offset : ℕ} {value : MarkedFinset}
    (hvalue : Hindman.FP (markedSingletonsFrom offset) value) :
    value.weight = value.support.card ∧ value.support.Nonempty ∧
      ∀ index ∈ value.support, offset ≤ index :=
  marked_mem_fp_shape_aux hvalue offset rfl

private lemma disjoint_of_marked_mul_shape (first second : MarkedFinset)
    (hfirst : first.weight = first.support.card)
    (hsecond : second.weight = second.support.card)
    (hmul : (first * second).weight = (first * second).support.card) :
    Disjoint first.support second.support := by
  have hsymmetric :
      (first.support ∆ second.support).card =
        first.support.card + second.support.card := by
    simpa [HMul.hMul, Mul.mul, hfirst, hsecond] using hmul.symm
  have hsubset : first.support ∆ second.support ⊆
      first.support ∪ second.support := Finset.symmDiff_subset_union
  have hcardSubset := Finset.card_le_card hsubset
  have hunion := Finset.card_union_add_card_inter first.support second.support
  have hinter : (first.support ∩ second.support).card = 0 := by omega
  exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter)

private def markedProductSupport (stream : Stream' MarkedFinset)
    (indices : Finset ℕ) : Finset ℕ :=
  (∏ index ∈ indices, stream.get index).support

private lemma markedProductSupport_eq_biUnion (stream : Stream' MarkedFinset)
    (hstream : Pairwise fun first second : ℕ =>
      Disjoint (stream.get first).support (stream.get second).support)
    (indices : Finset ℕ) :
    markedProductSupport stream indices =
      indices.biUnion fun index => (stream.get index).support := by
  classical
  induction indices using Finset.induction with
  | empty => simp [markedProductSupport]
  | @insert index indices hindex ih =>
      have hdisjoint : Disjoint (stream.get index).support
          (indices.biUnion fun other => (stream.get other).support) := by
        rw [Finset.disjoint_biUnion_right]
        intro other hother
        exact hstream fun heq => hindex (heq ▸ hother)
      simp only [markedProductSupport, Finset.prod_insert hindex,
        Finset.biUnion_insert, marked_support_mul]
      change (stream.get index).support ∆ markedProductSupport stream indices = _
      rw [ih]
      exact Finset.symmDiff_eq_union hdisjoint

private abbrev NonemptyFinset (α : Type*) [DecidableEq α] :=
  {values : Finset α // values.Nonempty}

private def unionBlocks {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (blocks : ι → Finset α) (indices : Finset ι) : Finset α :=
  indices.biUnion blocks

private lemma unionBlocks_nonempty {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {blocks : ι → Finset α} (hblocks : ∀ index, (blocks index).Nonempty)
    {indices : Finset ι} (hindices : indices.Nonempty) :
    (unionBlocks blocks indices).Nonempty := by
  obtain ⟨index, hindex⟩ := hindices
  obtain ⟨value, hvalue⟩ := hblocks index
  exact ⟨value, Finset.mem_biUnion.mpr ⟨index, hindex, hvalue⟩⟩

private theorem exists_infinite_monochromatic_blockUnions
    (κ : Type*) [Finite κ] [Nonempty κ] (r : ℕ)
    (color : NonemptyFinset ℕ → κ) :
    ∃ blocks : Fin r → Finset ℕ,
      ∃ hblocks : ∀ index, (blocks index).Nonempty,
      (Pairwise fun first second => Disjoint (blocks first) (blocks second)) ∧
      ∃ value : κ, ∀ indices : NonemptyFinset (Fin r),
        color ⟨unionBlocks blocks indices.1,
          unionBlocks_nonempty hblocks indices.2⟩ = value := by
  classical
  letI := Fintype.ofFinite κ
  let atoms := markedSingletonsFrom 0
  let markedColor : MarkedFinset → κ := fun marked =>
    if hmarked : marked.support.Nonempty then color ⟨marked.support, hmarked⟩
    else Classical.arbitrary κ
  let cell : κ → Set MarkedFinset := fun value =>
    {marked | Hindman.FP atoms marked ∧ markedColor marked = value}
  let cells : Set (Set MarkedFinset) := Set.range cell
  have hcellsFinite : cells.Finite := Set.finite_range cell
  have hcover : ∀ m, Hindman.FP atoms m → m ∈ ⋃₀ cells := by
    intro marked hmarked
    apply Set.mem_sUnion.mpr
    refine ⟨cell (markedColor marked), Set.mem_range_self _, ?_⟩
    exact ⟨hmarked, rfl⟩
  obtain ⟨selected, hselected, stream, hstream⟩ :=
    Hindman.FP_partition_regular atoms cells hcellsFinite hcover
  obtain ⟨value, rfl⟩ := hselected
  have hstreamAtom (index : ℕ) : Hindman.FP atoms (stream.get index) :=
    (hstream _ (Hindman.FP.singleton stream index)).1
  have hstreamShape (index : ℕ) :
      (stream.get index).weight = (stream.get index).support.card ∧
        (stream.get index).support.Nonempty := by
    have hshape := marked_mem_fp_shape (hstreamAtom index)
    exact ⟨hshape.1, hshape.2.1⟩
  have hstreamDisjoint : Pairwise fun first second : ℕ =>
      Disjoint (stream.get first).support (stream.get second).support := by
    intro first second hne
    have hproduct : Hindman.FP stream (stream.get first * stream.get second) := by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact Hindman.FP.mul_two stream first second hlt
      · simpa [mul_comm] using Hindman.FP.mul_two stream second first hlt
    have hproductAtom : Hindman.FP atoms (stream.get first * stream.get second) :=
      (hstream _ hproduct).1
    exact disjoint_of_marked_mul_shape _ _ (hstreamShape first).1
      (hstreamShape second).1 (marked_mem_fp_shape hproductAtom).1
  let blocks : Fin r → Finset ℕ := fun index => (stream.get index).support
  refine ⟨blocks, fun index => (hstreamShape index).2, ?_, value, ?_⟩
  · intro first second hne
    exact hstreamDisjoint (Fin.val_injective.ne hne)
  · intro indices
    let finEmbedding : Fin r ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
    let natIndices := indices.1.map finEmbedding
    have hnatIndices : natIndices.Nonempty := by
      change (indices.1.map finEmbedding).Nonempty
      exact indices.2.map
    have hproduct : Hindman.FP stream (∏ index ∈ natIndices, stream.get index) :=
      Hindman.FP.finsetProd stream natIndices hnatIndices
    have hproductCell := hstream _ hproduct
    have hsupport :
        (∏ index ∈ natIndices, stream.get index).support =
          unionBlocks blocks indices.1 := by
      change markedProductSupport stream natIndices = _
      rw [markedProductSupport_eq_biUnion stream hstreamDisjoint]
      ext element
      constructor
      · intro helement
        obtain ⟨index, hindex, helement⟩ := Finset.mem_biUnion.mp helement
        obtain ⟨finIndex, hfinIndex, rfl⟩ := Finset.mem_map.mp hindex
        exact Finset.mem_biUnion.mpr ⟨finIndex, hfinIndex, helement⟩
      · intro helement
        obtain ⟨finIndex, hfinIndex, helement⟩ := Finset.mem_biUnion.mp helement
        apply Finset.mem_biUnion.mpr
        refine ⟨finIndex, ?_, helement⟩
        exact Finset.mem_map.mpr ⟨finIndex, hfinIndex, rfl⟩
    have hnonempty :
        (∏ index ∈ natIndices, stream.get index).support.Nonempty := by
      rw [hsupport]
      exact unionBlocks_nonempty
        (fun index : Fin r => (hstreamShape index).2) indices.2
    have hmarkedColor :
        markedColor (∏ index ∈ natIndices, stream.get index) =
          color ⟨unionBlocks blocks indices.1,
            unionBlocks_nonempty
              (fun index : Fin r => (hstreamShape index).2) indices.2⟩ := by
      simp only [markedColor, dif_pos hnonempty]
      apply congrArg color
      exact Subtype.ext hsupport
    have hcolor : markedColor (∏ index ∈ natIndices, stream.get index) = value :=
      hproductCell.2
    rw [hmarkedColor] at hcolor
    exact hcolor

private def HasBoundedMonochromaticBlockUnions
    {κ : Type*} [Finite κ] (r bound : ℕ)
    (color : NonemptyFinset ℕ → κ) : Prop :=
  ∃ blocks : Fin r → Finset ℕ,
    ∃ hblocks : ∀ index, (blocks index).Nonempty,
      (Pairwise fun first second => Disjoint (blocks first) (blocks second)) ∧
      (∀ index value, value ∈ blocks index → value < bound) ∧
      ∃ colorValue : κ, ∀ indices : NonemptyFinset (Fin r),
        color ⟨unionBlocks blocks indices.1,
          unionBlocks_nonempty hblocks indices.2⟩ = colorValue

private lemma hasBoundedMonochromaticBlockUnions_mono
    {κ : Type*} [Finite κ] {r firstBound secondBound : ℕ}
    (hbound : firstBound ≤ secondBound) {color : NonemptyFinset ℕ → κ}
    (hcolor : HasBoundedMonochromaticBlockUnions r firstBound color) :
    HasBoundedMonochromaticBlockUnions r secondBound color := by
  obtain ⟨blocks, hblocks, hpairwise, hfirstBound, value, hmono⟩ := hcolor
  exact ⟨blocks, hblocks, hpairwise,
    fun index element helement => (hfirstBound index element helement).trans_le hbound,
    value, hmono⟩

private lemma isOpen_hasBoundedMonochromaticBlockUnions
    {κ : Type*} [Finite κ] [TopologicalSpace κ] [DiscreteTopology κ]
    (r bound : ℕ) :
    IsOpen {color : NonemptyFinset ℕ → κ |
      HasBoundedMonochromaticBlockUnions r bound color} := by
  rw [isOpen_iff_forall_mem_open]
  intro color hcolor
  obtain ⟨blocks, hblocks, hpairwise, hbound, value, hmono⟩ := hcolor
  let neighborhood : Set (NonemptyFinset ℕ → κ) :=
    {otherColor | ∀ indices : NonemptyFinset (Fin r),
      otherColor ⟨unionBlocks blocks indices.1,
        unionBlocks_nonempty hblocks indices.2⟩ = value}
  have hneighborhoodOpen : IsOpen neighborhood := by
    dsimp only [neighborhood]
    rw [show {otherColor : NonemptyFinset ℕ → κ |
        ∀ indices : NonemptyFinset (Fin r),
          otherColor ⟨unionBlocks blocks indices.1,
            unionBlocks_nonempty hblocks indices.2⟩ = value} =
        ⋂ indices : NonemptyFinset (Fin r),
          {otherColor : NonemptyFinset ℕ → κ |
            otherColor ⟨unionBlocks blocks indices.1,
              unionBlocks_nonempty hblocks indices.2⟩ = value} by
      ext otherColor
      simp]
    apply isOpen_iInter_of_finite
    intro indices
    let target : NonemptyFinset ℕ :=
      ⟨unionBlocks blocks indices.1,
        unionBlocks_nonempty hblocks indices.2⟩
    change IsOpen ((fun otherColor : NonemptyFinset ℕ → κ => otherColor target) ⁻¹' {value})
    exact IsOpen.preimage
      (continuous_apply target)
      (isOpen_discrete {value})
  refine ⟨neighborhood, ?_, hneighborhoodOpen, ?_⟩
  · intro otherColor hotherColor
    exact ⟨blocks, hblocks, hpairwise, hbound, value, hotherColor⟩
  · exact hmono

private theorem exists_finite_monochromatic_blockUnions_bound
    (κ : Type*) [Finite κ] [Nonempty κ] (r : ℕ) :
    ∃ bound : ℕ, ∀ color : NonemptyFinset ℕ → κ,
      HasBoundedMonochromaticBlockUnions r bound color := by
  letI : TopologicalSpace κ := ⊥
  letI : DiscreteTopology κ := ⟨rfl⟩
  let coloringSpace := NonemptyFinset ℕ → κ
  have hcover : (Set.univ : Set coloringSpace) ⊆
      ⋃ bound : ℕ, {color | HasBoundedMonochromaticBlockUnions r bound color} := by
    intro color _
    obtain ⟨blocks, hblocks, hpairwise, value, hmono⟩ :=
      exists_infinite_monochromatic_blockUnions κ r color
    let allValues := Finset.univ.biUnion blocks
    let bound := (allValues.sum id) + 1
    have hbounded : ∀ index element, element ∈ blocks index → element < bound := by
      intro index element helement
      have hall : element ∈ allValues := by
        exact Finset.mem_biUnion.mpr ⟨index, Finset.mem_univ _, helement⟩
      have hle : element ≤ allValues.sum id := by
        exact Finset.single_le_sum (f := fun value : ℕ => value)
          (fun _ _ => Nat.zero_le _) hall
      exact Nat.lt_succ_of_le hle
    exact Set.mem_iUnion.mpr ⟨bound,
      ⟨blocks, hblocks, hpairwise, hbounded, value, hmono⟩⟩
  have hopen : ∀ bound : ℕ,
      IsOpen {color : coloringSpace |
        HasBoundedMonochromaticBlockUnions r bound color} :=
    isOpen_hasBoundedMonochromaticBlockUnions r
  obtain ⟨bounds, hbounds⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set coloringSpace)).elim_finite_subcover
      (fun bound => {color | HasBoundedMonochromaticBlockUnions r bound color})
      hopen hcover
  let bound := bounds.sum id + 1
  refine ⟨bound, fun color => ?_⟩
  have hmember := hbounds (Set.mem_univ color)
  obtain ⟨selectedBound, hselectedBound, hcolor⟩ := Set.mem_iUnion₂.mp hmember
  have hselectedLe : selectedBound ≤ bound := by
    have : selectedBound ≤ bounds.sum id :=
      Finset.single_le_sum (f := fun value : ℕ => value)
        (fun _ _ => Nat.zero_le _) hselectedBound
    omega
  exact hasBoundedMonochromaticBlockUnions_mono hselectedLe hcolor

private noncomputable def restrictNatFinset (bound : ℕ) (values : Finset ℕ) :
    Finset (Fin bound) :=
  values.preimage (fun index : Fin bound => index.1) Fin.val_injective.injOn

@[simp] private lemma mem_restrictNatFinset {bound : ℕ} {values : Finset ℕ}
    {index : Fin bound} :
    index ∈ restrictNatFinset bound values ↔ index.1 ∈ values := by
  simp [restrictNatFinset]

private def unitLineSupport {ι : Type*} [Fintype ι] [DecidableEq ι]
    (line : Line Unit ι) : Finset ι :=
  Finset.univ.filter fun index => line.idxFun index = none

@[simp] private lemma mem_unitLineSupport {ι : Type*} [Fintype ι] [DecidableEq ι]
    {line : Line Unit ι} {index : ι} :
    index ∈ unitLineSupport line ↔ line.idxFun index = none := by
  simp [unitLineSupport]

private lemma unitLineSupport_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (line : Line Unit ι) : (unitLineSupport line).Nonempty := by
  obtain ⟨index, hindex⟩ := line.proper
  exact ⟨index, mem_unitLineSupport.mpr hindex⟩

private def unitLineOfSupport {ι : Type*} [DecidableEq ι]
    (support : Finset ι) (hsupport : support.Nonempty) : Line Unit ι where
  idxFun index := if index ∈ support then none else some ()
  proper := by
    obtain ⟨index, hindex⟩ := hsupport
    exact ⟨index, if_pos hindex⟩

@[simp] private lemma unitLineOfSupport_idxFun {ι : Type*} [DecidableEq ι]
    {support : Finset ι} (hsupport : support.Nonempty) (index : ι) :
    (unitLineOfSupport support hsupport).idxFun index = none ↔ index ∈ support := by
  simp [unitLineOfSupport]

private noncomputable def blockOwner {r : ℕ} (blocks : Fin r → Finset ℕ)
    (coordinate : ℕ) : Option (Fin r) :=
  if hcoordinate : ∃ index, coordinate ∈ blocks index then some hcoordinate.choose else none

private lemma blockOwner_eq_some_iff {r : ℕ} {blocks : Fin r → Finset ℕ}
    (hpairwise : Pairwise fun first second => Disjoint (blocks first) (blocks second))
    {coordinate : ℕ} {index : Fin r} :
    blockOwner blocks coordinate = some index ↔ coordinate ∈ blocks index := by
  classical
  constructor
  · intro howner
    unfold blockOwner at howner
    split at howner
    · have heq : ‹∃ index, coordinate ∈ blocks index›.choose = index :=
        Option.some.inj howner
      simpa [heq] using ‹∃ index, coordinate ∈ blocks index›.choose_spec
    · simp at howner
  · intro hmember
    have hexists : ∃ other, coordinate ∈ blocks other := ⟨index, hmember⟩
    rw [blockOwner, dif_pos hexists, Option.some_inj]
    by_contra hne
    have hdisjoint := hpairwise hne
    exact Finset.disjoint_left.mp hdisjoint
      hexists.choose_spec hmember

private noncomputable def unitBlockSubspace {r bound : ℕ}
    (blocks : Fin r → Finset ℕ)
    (hblocks : ∀ index, (blocks index).Nonempty)
    (hpairwise : Pairwise fun first second => Disjoint (blocks first) (blocks second))
    (hbound : ∀ index value, value ∈ blocks index → value < bound) :
    Subspace (Fin r) Unit (Fin bound) where
  idxFun coordinate :=
    match blockOwner blocks coordinate.1 with
    | none => Sum.inl ()
    | some index => Sum.inr index
  proper index := by
    obtain ⟨coordinate, hcoordinate⟩ := hblocks index
    let finiteCoordinate : Fin bound := ⟨coordinate, hbound index coordinate hcoordinate⟩
    refine ⟨finiteCoordinate, ?_⟩
    have howner : blockOwner blocks coordinate = some index :=
      (blockOwner_eq_some_iff hpairwise).mpr hcoordinate
    rw [show finiteCoordinate.1 = coordinate by rfl, howner]

private lemma unitBlockSubspace_compose_idxFun_none_iff {r bound : ℕ}
    {blocks : Fin r → Finset ℕ}
    (hblocks : ∀ index, (blocks index).Nonempty)
    (hpairwise : Pairwise fun first second => Disjoint (blocks first) (blocks second))
    (hbound : ∀ index value, value ∈ blocks index → value < bound)
    (line : Line Unit (Fin r)) (coordinate : Fin bound) :
    (composeLine (unitBlockSubspace blocks hblocks hpairwise hbound) line).idxFun coordinate = none ↔
      ∃ index ∈ unitLineSupport line, coordinate.1 ∈ blocks index := by
  classical
  simp only [composeLine, unitBlockSubspace]
  generalize howner : blockOwner blocks coordinate.1 = owner
  cases owner with
  | none =>
      simp only [Option.some_ne_none, false_iff]
      rintro ⟨index, _, hmember⟩
      have hsome := (blockOwner_eq_some_iff hpairwise).mpr hmember
      rw [howner] at hsome
      contradiction
  | some index =>
      have hmember : coordinate.1 ∈ blocks index :=
        (blockOwner_eq_some_iff hpairwise).mp howner
      simp only
      constructor
      · intro hline
        exact ⟨index, mem_unitLineSupport.mpr hline, hmember⟩
      · rintro ⟨other, hline, hotherMember⟩
        have hotherOwner := (blockOwner_eq_some_iff hpairwise).mpr hotherMember
        rw [howner] at hotherOwner
        have : other = index := Option.some.inj hotherOwner.symm
        subst other
        exact mem_unitLineSupport.mp hline

private theorem exists_lineColor_monochromatic_subspace_one_pairwise
    (κ : Type*) [Finite κ] (r : ℕ) :
    ∃ bound : ℕ, ∀ color : Line Unit (Fin bound) → κ,
      ∃ subspace : Subspace (Fin r) Unit (Fin bound),
        ∀ first second : Line Unit (Fin r),
          color (composeLine subspace first) = color (composeLine subspace second) := by
  classical
  cases isEmpty_or_nonempty κ with
  | inl hempty =>
      letI := hempty
      refine ⟨1, fun color => ?_⟩
      exact isEmptyElim (color (Line.diagonal Unit (Fin 1)))
  | inr hnonempty =>
      letI := hnonempty
      obtain ⟨bound, hbound⟩ := exists_finite_monochromatic_blockUnions_bound κ r
      refine ⟨bound, fun color => ?_⟩
      let globalColor : NonemptyFinset ℕ → κ := fun support =>
        if hfinite : (restrictNatFinset bound support.1).Nonempty then
          color (unitLineOfSupport (restrictNatFinset bound support.1) hfinite)
        else Classical.arbitrary κ
      obtain ⟨blocks, hblocks, hpairwise, hblocksBound, value, hmono⟩ :=
        hbound globalColor
      let subspace := unitBlockSubspace blocks hblocks hpairwise hblocksBound
      refine ⟨subspace, fun first second => ?_⟩
      have lineColor_eq (line : Line Unit (Fin r)) :
          color (composeLine subspace line) = value := by
        let support := unitLineSupport line
        have hsupport : support.Nonempty := unitLineSupport_nonempty line
        let combinedSupport := unionBlocks blocks support
        have hcombinedSupport : combinedSupport.Nonempty :=
          unionBlocks_nonempty hblocks hsupport
        have hfiniteSupport :
            (restrictNatFinset bound combinedSupport).Nonempty := by
          obtain ⟨index, hindex⟩ := hsupport
          obtain ⟨coordinate, hcoordinate⟩ := hblocks index
          let finiteCoordinate : Fin bound :=
            ⟨coordinate, hblocksBound index coordinate hcoordinate⟩
          refine ⟨finiteCoordinate, ?_⟩
          apply mem_restrictNatFinset.mpr
          exact Finset.mem_biUnion.mpr ⟨index, hindex, hcoordinate⟩
        have hline :
            composeLine subspace line =
              unitLineOfSupport (restrictNatFinset bound combinedSupport) hfiniteSupport := by
          apply Line.ext
          funext coordinate
          have hnone :
              (composeLine subspace line).idxFun coordinate = none ↔
                (unitLineOfSupport (restrictNatFinset bound combinedSupport)
                  hfiniteSupport).idxFun coordinate = none := by
            rw [unitBlockSubspace_compose_idxFun_none_iff hblocks hpairwise hblocksBound,
              unitLineOfSupport_idxFun]
            simp only [mem_restrictNatFinset, combinedSupport, unionBlocks,
              Finset.mem_biUnion, support, mem_unitLineSupport]
          generalize hfirst : (composeLine subspace line).idxFun coordinate = firstValue
          generalize hsecond :
            (unitLineOfSupport (restrictNatFinset bound combinedSupport)
              hfiniteSupport).idxFun coordinate = secondValue
          cases firstValue <;> cases secondValue <;> simp_all
        have hglobal : globalColor ⟨combinedSupport, hcombinedSupport⟩ = value :=
          hmono ⟨support, hsupport⟩
        rw [hline]
        simpa only [globalColor, hfiniteSupport, dif_pos] using hglobal
      exact (lineColor_eq first).trans (lineColor_eq second).symm

private def normalizeLetter {α : Type*} [DecidableEq α] (kept merged : α) :
    Option α → Option α
  | none => none
  | some value => some (if value = merged then kept else value)

private lemma normalizeLetter_eq_iff {α : Type*} [DecidableEq α]
    {kept merged : α} {first second : Option α}
    (heq : normalizeLetter kept merged first = normalizeLetter kept merged second) :
    first = second ∨
      (first = some kept ∧ second = some merged) ∨
      (first = some merged ∧ second = some kept) := by
  cases first with
  | none =>
      cases second with
      | none => exact Or.inl rfl
      | some second => simp [normalizeLetter] at heq
  | some first =>
      cases second with
      | none => simp [normalizeLetter] at heq
      | some second =>
          simp only [normalizeLetter, Option.some.injEq] at heq
          by_cases hfirst : first = merged <;> by_cases hsecond : second = merged
          · exact Or.inl (by simp [hfirst, hsecond])
          · right
            right
            constructor
            · exact congrArg some hfirst
            · apply congrArg some
              simpa [hfirst, hsecond] using heq.symm
          · right
            left
            constructor
            · apply congrArg some
              simpa [hfirst, hsecond] using heq
            · exact congrArg some hsecond
          · left
            exact congrArg some (by simpa [hfirst, hsecond] using heq)

private def insertFocusedBlockPattern {α P B I : Type*} [DecidableEq α]
    (kept merged : α) (block : B → Bool) (outside : P ⊕ I → Option α) :
    P ⊕ (B ⊕ I) → Option α
  | Sum.inl p => outside (Sum.inl p)
  | Sum.inr (Sum.inl coordinate) =>
      some (if block coordinate then merged else kept)
  | Sum.inr (Sum.inr tail) => outside (Sum.inr tail)

private def lineOfPattern {α ι : Type*} (pattern : ι → Option α)
    (hproper : ∃ coordinate, pattern coordinate = none) : Line α ι where
  idxFun := pattern
  proper := hproper

private noncomputable def focusedHeadSubspace {α P B I : Type*} [DecidableEq α]
    (kept merged : α) (blockLine : Line Bool B) :
    Subspace ((P ⊕ Unit) ⊕ I) α (P ⊕ (B ⊕ I)) where
  idxFun
    | Sum.inl p => Sum.inr (Sum.inl (Sum.inl p))
    | Sum.inr (Sum.inl coordinate) =>
        match blockLine.idxFun coordinate with
        | none => Sum.inr (Sum.inl (Sum.inr ()))
        | some value => Sum.inl (if value then merged else kept)
    | Sum.inr (Sum.inr tail) => Sum.inr (Sum.inr tail)
  proper
    | Sum.inl (Sum.inl p) => ⟨Sum.inl p, rfl⟩
    | Sum.inl (Sum.inr ()) => by
        obtain ⟨coordinate, hcoordinate⟩ := blockLine.proper
        exact ⟨Sum.inr (Sum.inl coordinate), by simp [hcoordinate]⟩
    | Sum.inr tail => ⟨Sum.inr (Sum.inr tail), rfl⟩

private def outsideHeadPattern {α P I : Type*}
    (line : Line α ((P ⊕ Unit) ⊕ I)) : P ⊕ I → Option α
  | Sum.inl p => line.idxFun (Sum.inl (Sum.inl p))
  | Sum.inr tail => line.idxFun (Sum.inr tail)

private lemma focusedHeadSubspace_compose_idxFun_of_kept
    {α P B I : Type*} [DecidableEq α]
    {kept merged : α} (blockLine : Line Bool B)
    (line : Line α ((P ⊕ Unit) ⊕ I))
    (hhead : line.idxFun (Sum.inl (Sum.inr ())) = some kept) :
    (composeLine (focusedHeadSubspace kept merged blockLine) line).idxFun =
      insertFocusedBlockPattern kept merged (blockLine false) (outsideHeadPattern line) := by
  funext coordinate
  cases coordinate with
  | inl p => rfl
  | inr rest =>
      cases rest with
      | inl blockCoordinate =>
          cases hblock : blockLine.idxFun blockCoordinate with
          | none => simpa [composeLine, focusedHeadSubspace,
              insertFocusedBlockPattern, Line.coe_apply, hblock] using hhead
          | some value =>
              cases value <;> simp [composeLine, focusedHeadSubspace,
                insertFocusedBlockPattern, Line.coe_apply, hblock]
      | inr tail => rfl

private lemma focusedHeadSubspace_compose_idxFun_of_merged
    {α P B I : Type*} [DecidableEq α]
    {kept merged : α} (blockLine : Line Bool B)
    (line : Line α ((P ⊕ Unit) ⊕ I))
    (hhead : line.idxFun (Sum.inl (Sum.inr ())) = some merged) :
    (composeLine (focusedHeadSubspace kept merged blockLine) line).idxFun =
      insertFocusedBlockPattern kept merged (blockLine true) (outsideHeadPattern line) := by
  funext coordinate
  cases coordinate with
  | inl p => rfl
  | inr rest =>
      cases rest with
      | inl blockCoordinate =>
          cases hblock : blockLine.idxFun blockCoordinate with
          | none => simpa [composeLine, focusedHeadSubspace,
              insertFocusedBlockPattern, Line.coe_apply, hblock] using hhead
          | some value =>
              cases value <;> simp [composeLine, focusedHeadSubspace,
                insertFocusedBlockPattern, Line.coe_apply, hblock]
      | inr tail => rfl

private def HeadNormalizeEquivalent {α P I : Type*} [DecidableEq α]
    (kept merged : α) (first second : Line α ((P ⊕ Unit) ⊕ I)) : Prop :=
  (∀ p, first.idxFun (Sum.inl (Sum.inl p)) =
    second.idxFun (Sum.inl (Sum.inl p))) ∧
  normalizeLetter kept merged (first.idxFun (Sum.inl (Sum.inr ()))) =
    normalizeLetter kept merged (second.idxFun (Sum.inl (Sum.inr ()))) ∧
  ∀ tail, first.idxFun (Sum.inr tail) = second.idxFun (Sum.inr tail)

private theorem exists_focusedHeadSubspace
    (α κ P I : Type*) [Finite α] [Finite κ] [Finite P] [Finite I]
    [DecidableEq α] [Nonempty κ] (kept merged : α) :
    ∃ (B : Type) (_ : Fintype B),
      ∀ color : Line α (P ⊕ (B ⊕ I)) → κ,
        ∃ blockLine : Line Bool B,
          ∀ first second : Line α ((P ⊕ Unit) ⊕ I),
            HeadNormalizeEquivalent kept merged first second →
            color (composeLine (focusedHeadSubspace kept merged blockLine) first) =
              color (composeLine (focusedHeadSubspace kept merged blockLine) second) := by
  classical
  obtain ⟨B, hBFinite, hB⟩ :=
    Line.exists_mono_in_high_dimension Bool ((P ⊕ I → Option α) → κ)
  refine ⟨B, hBFinite, fun color => ?_⟩
  let patternColor : (B → Bool) → (P ⊕ I → Option α) → κ :=
    fun block outside =>
      if hproper : ∃ coordinate,
          insertFocusedBlockPattern kept merged block outside coordinate = none then
        color (lineOfPattern
          (insertFocusedBlockPattern kept merged block outside) hproper)
      else Classical.arbitrary κ
  obtain ⟨blockLine, value, hmono⟩ := hB patternColor
  refine ⟨blockLine, fun first second hequivalent => ?_⟩
  obtain ⟨hprefix, hhead, htail⟩ := hequivalent
  rcases normalizeLetter_eq_iff hhead with
    hsame | ⟨⟨hfirst, hsecond⟩ | ⟨hfirst, hsecond⟩⟩
  · have hlines : first = second := by
      apply Line.ext
      funext coordinate
      cases coordinate with
      | inl context =>
          cases context with
          | inl p => exact hprefix p
          | inr _unit => simpa using hsame
      | inr tail => exact htail tail
    subst second
    rfl
  · let outside := outsideHeadPattern first
    have houtside : outsideHeadPattern second = outside := by
      funext coordinate
      cases coordinate with
      | inl p => exact (hprefix p).symm
      | inr tail => exact (htail tail).symm
    have hidxFirst := focusedHeadSubspace_compose_idxFun_of_kept
      (merged := merged) blockLine first (by simpa using hfirst)
    have hidxSecond := focusedHeadSubspace_compose_idxFun_of_merged
      (kept := kept) blockLine second (by simpa using hsecond)
    have hproperFirst : ∃ coordinate,
        insertFocusedBlockPattern kept merged (blockLine false) outside coordinate = none := by
      obtain ⟨coordinate, hcoordinate⟩ :=
        (composeLine (focusedHeadSubspace kept merged blockLine) first).proper
      exact ⟨coordinate, by rw [← hidxFirst]; exact hcoordinate⟩
    have hproperSecond : ∃ coordinate,
        insertFocusedBlockPattern kept merged (blockLine true) outside coordinate = none := by
      obtain ⟨coordinate, hcoordinate⟩ :=
        (composeLine (focusedHeadSubspace kept merged blockLine) second).proper
      refine ⟨coordinate, ?_⟩
      rw [← houtside, ← hidxSecond]
      exact hcoordinate
    have hfirstColor :
        patternColor (blockLine false) outside =
          color (composeLine (focusedHeadSubspace kept merged blockLine) first) := by
      simp only [patternColor, hproperFirst, dif_pos]
      congr 1
      apply Line.ext
      exact hidxFirst.symm
    have hsecondColor :
        patternColor (blockLine true) outside =
          color (composeLine (focusedHeadSubspace kept merged blockLine) second) := by
      simp only [patternColor, hproperSecond, dif_pos]
      congr 1
      apply Line.ext
      rw [hidxSecond, houtside]
      rfl
    rw [← hfirstColor, ← hsecondColor, hmono false, hmono true]
  · let outside := outsideHeadPattern first
    have houtside : outsideHeadPattern second = outside := by
      funext coordinate
      cases coordinate with
      | inl p => exact (hprefix p).symm
      | inr tail => exact (htail tail).symm
    have hidxFirst := focusedHeadSubspace_compose_idxFun_of_merged
      (kept := kept) blockLine first (by simpa using hfirst)
    have hidxSecond := focusedHeadSubspace_compose_idxFun_of_kept
      (merged := merged) blockLine second (by simpa using hsecond)
    have hproperFirst : ∃ coordinate,
        insertFocusedBlockPattern kept merged (blockLine true) outside coordinate = none := by
      obtain ⟨coordinate, hcoordinate⟩ :=
        (composeLine (focusedHeadSubspace kept merged blockLine) first).proper
      exact ⟨coordinate, by rw [← hidxFirst]; exact hcoordinate⟩
    have hproperSecond : ∃ coordinate,
        insertFocusedBlockPattern kept merged (blockLine false) outside coordinate = none := by
      obtain ⟨coordinate, hcoordinate⟩ :=
        (composeLine (focusedHeadSubspace kept merged blockLine) second).proper
      refine ⟨coordinate, ?_⟩
      rw [← houtside, ← hidxSecond]
      exact hcoordinate
    have hfirstColor :
        patternColor (blockLine true) outside =
          color (composeLine (focusedHeadSubspace kept merged blockLine) first) := by
      simp only [patternColor, hproperFirst, dif_pos]
      congr 1
      apply Line.ext
      exact hidxFirst.symm
    have hsecondColor :
        patternColor (blockLine false) outside =
          color (composeLine (focusedHeadSubspace kept merged blockLine) second) := by
      simp only [patternColor, hproperSecond, dif_pos]
      congr 1
      apply Line.ext
      rw [hidxSecond, houtside]
      rfl
    rw [← hfirstColor, ← hsecondColor, hmono true, hmono false]

private lemma composeLine_composeSubspace {α η' η ι : Type*}
    (outer : Subspace η α ι) (inner : Subspace η' α η)
    (line : Line α η') :
    composeLine (composeSubspace outer inner) line =
      composeLine outer (composeLine inner line) := by
  apply Line.ext
  funext coordinate
  simp only [composeLine, composeSubspace]
  cases houter : outer.idxFun coordinate with
  | inl value => rfl
  | inr parameter =>
      cases hinner : inner.idxFun parameter <;> rfl

@[reducible] private def FocusType.{u} (P : Type u) : ℕ → Type u
  | 0 => P
  | m + 1 => FocusType (P ⊕ Unit) m

private def focusPrefix.{u} (P : Type u) : (m : ℕ) → P → FocusType P m
  | 0 => id
  | m + 1 => focusPrefix (P ⊕ Unit) m ∘ Sum.inl

private def AllNormalizeEquivalent {α ι : Type*} [DecidableEq α]
    (kept merged : α) (first second : Line α ι) : Prop :=
  ∀ coordinate, normalizeLetter kept merged (first.idxFun coordinate) =
    normalizeLetter kept merged (second.idxFun coordinate)

private def PrefixNormalizeInsensitive {α κ P I : Type*} [DecidableEq α]
    (kept merged : α) (color : Line α (P ⊕ I) → κ) : Prop :=
  ∀ first second : Line α (P ⊕ I),
    (∀ p, normalizeLetter kept merged (first.idxFun (Sum.inl p)) =
      normalizeLetter kept merged (second.idxFun (Sum.inl p))) →
    (∀ tail, first.idxFun (Sum.inr tail) = second.idxFun (Sum.inr tail)) →
    color first = color second

private def PreservesFocusPrefix {α P I : Type*} {m : ℕ}
    (subspace : Subspace (FocusType P m) α (P ⊕ I)) : Prop :=
  ∀ p, subspace.idxFun (Sum.inl p) = Sum.inr (focusPrefix P m p)

private def prefixIdentitySubspace {α P : Type*} :
    Subspace P α (P ⊕ Empty) where
  idxFun
    | Sum.inl p => Sum.inr p
    | Sum.inr impossible => nomatch impossible
  proper p := ⟨Sum.inl p, rfl⟩

private lemma normalizeLetter_eq_none_iff {α : Type*} [DecidableEq α]
    {kept merged : α} {value : Option α} :
    normalizeLetter kept merged value = none ↔ value = none := by
  cases value <;> simp [normalizeLetter]

private theorem exists_pairInsensitiveSubspace
    (α κ P : Type*) [Finite α] [Finite κ] [Finite P]
    [DecidableEq α] [Nonempty κ] (kept merged : α) :
    ∀ m : ℕ, ∃ (I : Type) (_ : Fintype I),
      ∀ color : Line α (P ⊕ I) → κ,
        PrefixNormalizeInsensitive kept merged color →
        ∃ subspace : Subspace (FocusType P m) α (P ⊕ I),
          PreservesFocusPrefix subspace ∧
          ∀ first second : Line α (FocusType P m),
            AllNormalizeEquivalent kept merged first second →
            color (composeLine subspace first) = color (composeLine subspace second) := by
  intro m
  induction m generalizing P with
  | zero =>
      refine ⟨Empty, inferInstance, fun color hcolor =>
        ⟨prefixIdentitySubspace, fun _ => rfl, ?_⟩⟩
      intro first second hequivalent
      apply hcolor (composeLine prefixIdentitySubspace first)
        (composeLine prefixIdentitySubspace second)
      · intro p
        simpa [composeLine, prefixIdentitySubspace] using hequivalent p
      · intro impossible
        exact nomatch impossible
  | succ m ih =>
      obtain ⟨I, hIFintype, hI⟩ :=
        ih (P := P ⊕ Unit)
      obtain ⟨B, hBFintype, hB⟩ :=
        exists_focusedHeadSubspace α κ P I kept merged
      refine ⟨B ⊕ I, inferInstance, fun color hcolor => ?_⟩
      obtain ⟨blockLine, hblockLine⟩ := hB color
      let headSubspace : Subspace ((P ⊕ Unit) ⊕ I) α (P ⊕ (B ⊕ I)) :=
        focusedHeadSubspace kept merged blockLine
      let pulledColor : Line α ((P ⊕ Unit) ⊕ I) → κ :=
        fun line => color (composeLine headSubspace line)
      have hpulled : PrefixNormalizeInsensitive kept merged pulledColor := by
        intro first second hprefix htail
        let middle : Line α ((P ⊕ Unit) ⊕ I) :=
          { idxFun := fun coordinate =>
              match coordinate with
              | Sum.inl (Sum.inl p) => second.idxFun (Sum.inl (Sum.inl p))
              | Sum.inl (Sum.inr ()) => first.idxFun (Sum.inl (Sum.inr ()))
              | Sum.inr tail => first.idxFun (Sum.inr tail)
            proper := by
              obtain ⟨coordinate, hcoordinate⟩ := second.proper
              cases coordinate with
              | inl context =>
                  cases context with
                  | inl p => exact ⟨Sum.inl (Sum.inl p), hcoordinate⟩
                  | inr _unit =>
                      refine ⟨Sum.inl (Sum.inr ()), ?_⟩
                      apply normalizeLetter_eq_none_iff.mp
                      rw [hprefix (Sum.inr ()), normalizeLetter_eq_none_iff]
                      exact hcoordinate
              | inr tail => exact ⟨Sum.inr tail, by simpa [htail tail] using hcoordinate⟩ }
        have hfirstMiddle :
            color (composeLine headSubspace first) =
              color (composeLine headSubspace middle) := by
          apply hcolor
          · intro p
            simpa [headSubspace, focusedHeadSubspace, composeLine, middle] using
              hprefix (Sum.inl p)
          · intro rest
            cases rest with
            | inl blockCoordinate =>
                cases hline : blockLine.idxFun blockCoordinate <;>
                  simp [headSubspace, focusedHeadSubspace, composeLine, middle, hline]
            | inr tail => simp [headSubspace, focusedHeadSubspace, composeLine, middle]
        have hmiddleSecond :
            color (composeLine headSubspace middle) =
              color (composeLine headSubspace second) := by
          apply hblockLine
          exact ⟨fun p => by simp [middle], hprefix (Sum.inr ()),
            fun tail => by simp [middle, htail tail]⟩
        exact hfirstMiddle.trans hmiddleSecond
      obtain ⟨tailSubspace, htailPrefix, htailMono⟩ := hI pulledColor hpulled
      let subspace := composeSubspace headSubspace tailSubspace
      refine ⟨subspace, ?_, ?_⟩
      · intro p
        change (composeSubspace headSubspace tailSubspace).idxFun (Sum.inl p) = _
        simp only [composeSubspace, headSubspace, focusedHeadSubspace]
        exact htailPrefix (Sum.inl p)
      · intro first second hequivalent
        change color (composeLine (composeSubspace headSubspace tailSubspace) first) =
          color (composeLine (composeSubspace headSubspace tailSubspace) second)
        rw [composeLine_composeSubspace, composeLine_composeSubspace]
        exact htailMono first second hequivalent

private noncomputable def unitEquivFinOne : Unit ≃ Fin 1 :=
  Fintype.equivOfCardEq (by simp)

private noncomputable def unitSumFinEquiv (m : ℕ) : Unit ⊕ Fin m ≃ Fin (m + 1) :=
  (Equiv.sumCongr unitEquivFinOne (Equiv.refl _)).trans <|
    finSumFinEquiv.trans (finCongr (by omega))

private noncomputable def focusTypeEquiv (P : Type*) [Fintype P] :
    (m : ℕ) → FocusType P m ≃ P ⊕ Fin m
  | 0 => (Equiv.sumEmpty P (Fin 0)).symm
  | m + 1 =>
      (@focusTypeEquiv (P ⊕ Unit) (Fintype.ofFinite _) m).trans <|
        (Equiv.sumAssoc P Unit (Fin m)).trans <|
          Equiv.sumCongr (Equiv.refl P) (unitSumFinEquiv m)

private noncomputable def focusEmptyEquivFin (m : ℕ) :
    FocusType Empty m ≃ Fin m :=
  (focusTypeEquiv Empty m).trans (Equiv.emptySum Empty (Fin m))

private lemma composeLine_reindex {α η η' ι ι' : Type*}
    (subspace : Subspace η α ι) (line : Line α η)
    (parameterEquiv : η ≃ η') (coordinateEquiv : ι ≃ ι') :
    composeLine (subspace.reindex parameterEquiv (Equiv.refl α) coordinateEquiv)
        (reindexLine line (Equiv.refl α) parameterEquiv) =
      reindexLine (composeLine subspace line) (Equiv.refl α) coordinateEquiv := by
  apply Line.ext
  funext coordinate
  simp only [composeLine, reindexLine, Subspace.reindex]
  cases hcoordinate : subspace.idxFun (coordinateEquiv.symm coordinate) with
  | inl value => rfl
  | inr parameter => simp

private lemma composeLine_reindex_full {α α' η η' ι ι' : Type*}
    (subspace : Subspace η α ι) (line : Line α η)
    (parameterEquiv : η ≃ η') (alphabetEquiv : α ≃ α')
    (coordinateEquiv : ι ≃ ι') :
    composeLine (subspace.reindex parameterEquiv alphabetEquiv coordinateEquiv)
        (reindexLine line alphabetEquiv parameterEquiv) =
      reindexLine (composeLine subspace line) alphabetEquiv coordinateEquiv := by
  apply Line.ext
  funext coordinate
  simp only [composeLine, reindexLine, Subspace.reindex]
  cases hcoordinate : subspace.idxFun (coordinateEquiv.symm coordinate) with
  | inl value => rfl
  | inr parameter => simp

private def LineColorPairwiseProperty (α κ : Type*) (r : ℕ) : Prop :=
  ∃ n : ℕ, ∀ color : Line α (Fin n) → κ,
    ∃ subspace : Subspace (Fin r) α (Fin n),
      ∀ first second : Line α (Fin r),
        color (composeLine subspace first) = color (composeLine subspace second)

private lemma lineColorPairwiseProperty_equiv {α β κ : Type*}
    (alphabetEquiv : α ≃ β) {r : ℕ}
    (hproperty : LineColorPairwiseProperty α κ r) :
    LineColorPairwiseProperty β κ r := by
  obtain ⟨n, hn⟩ := hproperty
  refine ⟨n, fun color => ?_⟩
  let oldColor : Line α (Fin n) → κ := fun line =>
    color (reindexLine line alphabetEquiv (Equiv.refl _))
  obtain ⟨subspace, hmono⟩ := hn oldColor
  let newSubspace := subspace.reindex (Equiv.refl _) alphabetEquiv (Equiv.refl _)
  refine ⟨newSubspace, fun first second => ?_⟩
  let oldFirst := reindexLine first alphabetEquiv.symm (Equiv.refl _)
  let oldSecond := reindexLine second alphabetEquiv.symm (Equiv.refl _)
  have hroundtripFirst :
      reindexLine oldFirst alphabetEquiv (Equiv.refl _) = first := by
    apply Line.ext
    funext coordinate
    simp [oldFirst, reindexLine]
  have hroundtripSecond :
      reindexLine oldSecond alphabetEquiv (Equiv.refl _) = second := by
    apply Line.ext
    funext coordinate
    simp [oldSecond, reindexLine]
  have hfirst := composeLine_reindex_full subspace oldFirst
    (Equiv.refl _) alphabetEquiv (Equiv.refl _)
  have hsecond := composeLine_reindex_full subspace oldSecond
    (Equiv.refl _) alphabetEquiv (Equiv.refl _)
  rw [hroundtripFirst] at hfirst
  rw [hroundtripSecond] at hsecond
  rw [hfirst, hsecond]
  exact hmono oldFirst oldSecond

private noncomputable def finOneEquivUnit : Fin 1 ≃ Unit :=
  Fintype.equivOfCardEq (by simp)

private def liftFinLine {k : ℕ} {ι : Type*} (line : Line (Fin k) ι) :
    Line (Fin (k + 1)) ι where
  idxFun coordinate := (line.idxFun coordinate).map Fin.castSucc
  proper := by
    obtain ⟨coordinate, hcoordinate⟩ := line.proper
    exact ⟨coordinate, by simp [hcoordinate]⟩

private def liftFinSubspace {k : ℕ} {η ι : Type*}
    (subspace : Subspace η (Fin k) ι) : Subspace η (Fin (k + 1)) ι where
  idxFun coordinate := (subspace.idxFun coordinate).map Fin.castSucc id
  proper parameter := by
    obtain ⟨coordinate, hcoordinate⟩ := subspace.proper parameter
    exact ⟨coordinate, by simp [hcoordinate]⟩

private lemma composeLine_liftFin {k : ℕ} {η ι : Type*}
    (subspace : Subspace η (Fin k) ι) (line : Line (Fin k) η) :
    composeLine (liftFinSubspace subspace) (liftFinLine line) =
      liftFinLine (composeLine subspace line) := by
  apply Line.ext
  funext coordinate
  simp only [composeLine, liftFinSubspace, liftFinLine]
  cases hcoordinate : subspace.idxFun coordinate with
  | inl value => rfl
  | inr parameter =>
      cases hline : line.idxFun parameter <;> rfl

private def lowerFinLetter {k : ℕ} (hk : 0 < k) (value : Fin (k + 1)) : Fin k :=
  if hlast : value = Fin.last k then ⟨0, hk⟩ else value.castPred hlast

private def lowerFinLine {k : ℕ} (hk : 0 < k) {ι : Type*}
    (line : Line (Fin (k + 1)) ι) : Line (Fin k) ι where
  idxFun coordinate := (line.idxFun coordinate).map (lowerFinLetter hk)
  proper := by
    obtain ⟨coordinate, hcoordinate⟩ := line.proper
    exact ⟨coordinate, by simp [hcoordinate]⟩

private lemma liftFinLine_lowerFinLine_idxFun {k : ℕ} (hk : 0 < k)
    {ι : Type*} (line : Line (Fin (k + 1)) ι) (coordinate : ι) :
    (liftFinLine (lowerFinLine hk line)).idxFun coordinate =
      normalizeLetter (⟨0, hk⟩ : Fin k).castSucc (Fin.last k)
        (line.idxFun coordinate) := by
  cases hvalue : line.idxFun coordinate with
  | none => simp [liftFinLine, lowerFinLine, normalizeLetter, hvalue]
  | some value =>
      by_cases hlast : value = Fin.last k
      · subst value
        simp [liftFinLine, lowerFinLine, lowerFinLetter, normalizeLetter, hvalue]
      · simp [liftFinLine, lowerFinLine, lowerFinLetter, normalizeLetter, hvalue,
          hlast, Fin.castSucc_castPred]

private lemma normalizeLetter_idem {α : Type*} [DecidableEq α]
    {kept merged : α} (value : Option α) :
    normalizeLetter kept merged (normalizeLetter kept merged value) =
      normalizeLetter kept merged value := by
  cases value with
  | none => rfl
  | some value =>
      by_cases hvalue : value = merged
      · subst value
        simp [normalizeLetter]
      · simp [normalizeLetter, hvalue]

private lemma liftFinSubspace_normalizeEquivalent {k r m : ℕ} (hk : 0 < k)
    (subspace : Subspace (Fin r) (Fin k) (Fin m))
    (line : Line (Fin (k + 1)) (Fin r)) :
    AllNormalizeEquivalent (⟨0, hk⟩ : Fin k).castSucc (Fin.last k)
      (composeLine (liftFinSubspace subspace) line)
      (liftFinLine (composeLine subspace (lowerFinLine hk line))) := by
  intro coordinate
  simp only [composeLine, liftFinSubspace, liftFinLine]
  cases hcoordinate : subspace.idxFun coordinate with
  | inl value =>
      have hne : value.castSucc ≠ Fin.last k := Fin.castSucc_ne_last value
      simp [normalizeLetter, hne]
  | inr parameter =>
      simp only [Sum.map_inr, id_eq]
      change normalizeLetter (⟨0, hk⟩ : Fin k).castSucc (Fin.last k)
          (line.idxFun parameter) =
        normalizeLetter (⟨0, hk⟩ : Fin k).castSucc (Fin.last k)
          ((liftFinLine (lowerFinLine hk line)).idxFun parameter)
      rw [liftFinLine_lowerFinLine_idxFun]
      exact (normalizeLetter_idem (kept := (⟨0, hk⟩ : Fin k).castSucc)
        (merged := Fin.last k) (line.idxFun parameter)).symm

private theorem exists_pairInsensitiveSubspace_fin
    (α κ : Type*) [Finite α] [Finite κ] [DecidableEq α] [Nonempty κ]
    (kept merged : α) (r : ℕ) :
    ∃ n : ℕ, ∀ color : Line α (Fin n) → κ,
      ∃ subspace : Subspace (Fin r) α (Fin n),
        ∀ first second : Line α (Fin r),
          AllNormalizeEquivalent kept merged first second →
          color (composeLine subspace first) = color (composeLine subspace second) := by
  classical
  obtain ⟨I, hIFintype, hI⟩ :=
    exists_pairInsensitiveSubspace α κ Empty kept merged r
  let ambient := Empty ⊕ I
  let ambientEquiv : ambient ≃ Fin (Fintype.card ambient) := Fintype.equivFin ambient
  let parameterEquiv := focusEmptyEquivFin r
  refine ⟨Fintype.card ambient, fun color => ?_⟩
  let liftedColor : Line α ambient → κ := fun line =>
    color (reindexLine line (Equiv.refl α) ambientEquiv)
  have hemptyInsensitive : PrefixNormalizeInsensitive kept merged liftedColor := by
    intro first second _ htail
    congr 1
    apply Line.ext
    funext coordinate
    cases coordinate with
    | inl impossible => exact nomatch impossible
    | inr tail => exact htail tail
  obtain ⟨subspace, _, hmono⟩ := hI liftedColor hemptyInsensitive
  let finiteSubspace := subspace.reindex parameterEquiv (Equiv.refl α) ambientEquiv
  refine ⟨finiteSubspace, fun first second hequivalent => ?_⟩
  let oldFirst := reindexLine first (Equiv.refl α) parameterEquiv.symm
  let oldSecond := reindexLine second (Equiv.refl α) parameterEquiv.symm
  have holdEquivalent : AllNormalizeEquivalent kept merged oldFirst oldSecond := by
    intro coordinate
    simpa [oldFirst, oldSecond, reindexLine] using
      hequivalent (parameterEquiv coordinate)
  have holdMono := hmono oldFirst oldSecond holdEquivalent
  have hroundtripFirst :
      reindexLine oldFirst (Equiv.refl α) parameterEquiv = first := by
    apply Line.ext
    funext coordinate
    simp [oldFirst, reindexLine]
  have hroundtripSecond :
      reindexLine oldSecond (Equiv.refl α) parameterEquiv = second := by
    apply Line.ext
    funext coordinate
    simp [oldSecond, reindexLine]
  have hcomposeFirst :=
    composeLine_reindex subspace oldFirst parameterEquiv ambientEquiv
  have hcomposeSecond :=
    composeLine_reindex subspace oldSecond parameterEquiv ambientEquiv
  rw [hroundtripFirst] at hcomposeFirst
  rw [hroundtripSecond] at hcomposeSecond
  change color (composeLine finiteSubspace first) =
    color (composeLine finiteSubspace second)
  rw [hcomposeFirst, hcomposeSecond]
  exact holdMono

private theorem exists_lineColor_monochromatic_subspace_fin_pairwise
    (k r : ℕ) (κ : Type*) [Finite κ] :
    LineColorPairwiseProperty (Fin k) κ r := by
  classical
  cases isEmpty_or_nonempty κ with
  | inl hempty =>
      letI := hempty
      refine ⟨1, fun color => ?_⟩
      exact isEmptyElim (color (Line.diagonal (Fin k) (Fin 1)))
  | inr hnonempty =>
      letI := hnonempty
      induction k using Nat.twoStepInduction with
      | zero =>
          refine ⟨r, fun color => ⟨default, fun first second => ?_⟩⟩
          have hlines : first = second := by
            apply Line.ext
            funext coordinate
            cases hfirst : first.idxFun coordinate with
            | none =>
                cases hsecond : second.idxFun coordinate with
                | none => rfl
                | some value => exact Fin.elim0 value
            | some value => exact Fin.elim0 value
          subst second
          rfl
      | one =>
          apply lineColorPairwiseProperty_equiv finOneEquivUnit.symm
          exact exists_lineColor_monochromatic_subspace_one_pairwise κ r
      | more k _ ih =>
          let lowerK := k + 1
          have hlowerK : 0 < lowerK := by simp [lowerK]
          obtain ⟨lowerDimension, hlowerDimension⟩ := ih
          let kept : Fin (lowerK + 1) := (⟨0, hlowerK⟩ : Fin lowerK).castSucc
          let merged : Fin (lowerK + 1) := Fin.last lowerK
          obtain ⟨ambientDimension, hambientDimension⟩ :=
            exists_pairInsensitiveSubspace_fin (Fin (lowerK + 1)) κ
              kept merged lowerDimension
          refine ⟨ambientDimension, fun color => ?_⟩
          obtain ⟨outerSubspace, houterMono⟩ := hambientDimension color
          let lowerColor : Line (Fin lowerK) (Fin lowerDimension) → κ := fun line =>
            color (composeLine outerSubspace (liftFinLine line))
          obtain ⟨lowerSubspace, hlowerMono⟩ := hlowerDimension lowerColor
          let innerSubspace := liftFinSubspace lowerSubspace
          let finalSubspace := composeSubspace outerSubspace innerSubspace
          refine ⟨finalSubspace, fun first second => ?_⟩
          let lowerFirst := lowerFinLine hlowerK first
          let lowerSecond := lowerFinLine hlowerK second
          have hfirstEquivalent : AllNormalizeEquivalent kept merged
              (composeLine innerSubspace first)
              (liftFinLine (composeLine lowerSubspace lowerFirst)) := by
            simpa only [kept, merged, innerSubspace, lowerFirst] using
              liftFinSubspace_normalizeEquivalent hlowerK lowerSubspace first
          have hsecondEquivalent : AllNormalizeEquivalent kept merged
              (composeLine innerSubspace second)
              (liftFinLine (composeLine lowerSubspace lowerSecond)) := by
            simpa only [kept, merged, innerSubspace, lowerSecond] using
              liftFinSubspace_normalizeEquivalent hlowerK lowerSubspace second
          calc
            color (composeLine finalSubspace first) =
                color (composeLine outerSubspace (composeLine innerSubspace first)) := by
              change color (composeLine (composeSubspace outerSubspace innerSubspace) first) = _
              rw [composeLine_composeSubspace]
            _ = color (composeLine outerSubspace
                (liftFinLine (composeLine lowerSubspace lowerFirst))) :=
              houterMono _ _ hfirstEquivalent
            _ = lowerColor (composeLine lowerSubspace lowerFirst) := rfl
            _ = lowerColor (composeLine lowerSubspace lowerSecond) :=
              hlowerMono lowerFirst lowerSecond
            _ = color (composeLine outerSubspace
                (liftFinLine (composeLine lowerSubspace lowerSecond))) := rfl
            _ = color (composeLine outerSubspace (composeLine innerSubspace second)) :=
              (houterMono _ _ hsecondEquivalent).symm
            _ = color (composeLine finalSubspace second) := by
              change _ = color
                (composeLine (composeSubspace outerSubspace innerSubspace) second)
              rw [composeLine_composeSubspace]

theorem exists_lineColor_monochromatic_subspace_fin
    (k r : ℕ) (κ : Type*) [Finite κ] :
    ∃ n : ℕ, ∀ color : Line (Fin k) (Fin n) → κ,
      ∃ subspace : Subspace (Fin r) (Fin k) (Fin n),
        ∃ value : κ, ∀ line : Line (Fin k) (Fin r),
          color (composeLine subspace line) = value := by
  classical
  cases isEmpty_or_nonempty κ with
  | inl hempty =>
      letI := hempty
      refine ⟨1, fun color => ?_⟩
      exact isEmptyElim (color (Line.diagonal (Fin k) (Fin 1)))
  | inr hnonempty =>
      letI := hnonempty
      obtain ⟨n, hn⟩ := exists_lineColor_monochromatic_subspace_fin_pairwise k r κ
      refine ⟨n, fun color => ?_⟩
      obtain ⟨subspace, hmono⟩ := hn color
      by_cases hr : r = 0
      · refine ⟨subspace, Classical.arbitrary κ, fun line => ?_⟩
        obtain ⟨coordinate, _⟩ := line.proper
        exact Fin.elim0 (hr ▸ coordinate)
      · letI : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hr)
        let reference : Line (Fin k) (Fin r) := Line.diagonal (Fin k) (Fin r)
        refine ⟨subspace, color (composeLine subspace reference), fun line => ?_⟩
        exact hmono line reference

end Submission.Helpers
