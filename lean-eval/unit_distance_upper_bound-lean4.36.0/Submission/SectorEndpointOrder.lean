import Submission.CycleEndpointNeighborhood
import Submission.SectorCorners

namespace Submission.SectorEndpointOrder

open scoped Classical Finset
open Submission.CircleArcs Submission.SectorGeometry

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {P : Finset Plane} (S : Finset ↥P)
  (F : Finset (Sym2 ↥P))
  (hsupport : ∀ e ∈ F, e.toFinset ⊆ S)
  (hsimple : F ⊆ simpleArcEdgesInP P)
  (k : SectorIndex)
  (hsector :
    F ⊆ Submission.SectorCombinatorics.sectorEdgesInP P k)
  (T : Submission.SpanningForest.Selection ↥S
    (Submission.PlanarSparsity.restrictedEdges S F hsupport))

/-- The successor selected after an arbitrary virtual germ has the expected
least-above-or-wrap specification, stated directly for forest darts. -/
lemma nextDart_key_spec
    (v : ↥S) (q : ℝ) (d₀ : T.graph.Dart)
    (hd₀ : d₀.fst = v) :
    let next :=
      Submission.SectorCorners.nextDart
        S F hsupport hsimple k hsector T v q d₀ hd₀
    let key :=
      Submission.SectorRotation.dartGermKey
        S F hsupport hsimple T
    (q < key next ∧
        ∀ d : T.graph.Dart, d.fst = v →
          q < key d → key next ≤ key d) ∨
      ((∀ d : T.graph.Dart, d.fst = v → key d ≤ q) ∧
        ∀ d : T.graph.Dart, d.fst = v →
          key next ≤ key d) := by
  dsimp only
  let w₀ : T.graph.neighborSet v :=
    ⟨d₀.snd, by simpa [hd₀] using d₀.adj⟩
  let keyN : T.graph.neighborSet v → ℝ :=
    fun w =>
      Submission.SectorRotation.dartGermKey
        S F hsupport hsimple T
          (T.graph.dartOfNeighborSet v w)
  have hspec :=
    Submission.SectorCorners.nextNeighbor_key_spec
      S F hsupport hsimple k hsector T v q w₀
  dsimp only at hspec
  have hnext :
      T.graph.dartOfNeighborSet v
          (Submission.SectorCorners.nextNeighbor
            S F hsupport hsimple k hsector T v q w₀) =
        Submission.SectorCorners.nextDart
          S F hsupport hsimple k hsector T v q d₀ hd₀ := by
    rfl
  rcases hspec with h | h
  · left
    constructor
    · simpa [keyN, hnext] using h.1
    · intro d hd hqd
      let w : T.graph.neighborSet v :=
        ⟨d.snd, by simpa [hd] using d.adj⟩
      have hw : T.graph.dartOfNeighborSet v w = d := by
        apply SimpleGraph.Dart.ext
        exact Prod.ext hd.symm rfl
      have hle := h.2 w
      simpa [keyN, hnext, hw] using
        hle (by simpa [keyN, hw] using hqd)
  · right
    constructor
    · intro d hd
      let w : T.graph.neighborSet v :=
        ⟨d.snd, by simpa [hd] using d.adj⟩
      have hw : T.graph.dartOfNeighborSet v w = d := by
        apply SimpleGraph.Dart.ext
        exact Prod.ext hd.symm rfl
      simpa [keyN, hw] using h.1 w
    · intro d hd
      let w : T.graph.neighborSet v :=
        ⟨d.snd, by simpa [hd] using d.adj⟩
      have hw : T.graph.dartOfNeighborSet v w = d := by
        apply SimpleGraph.Dart.ext
        exact Prod.ext hd.symm rfl
      simpa [keyN, hnext, hw] using h.2 w

/-- A cyclic rotation gap, with the equality case denoting the full turn at
a one-dart star. -/
def RotationGapContains {α : Type*}
    (key : α → ℝ) (before after : α) (q : ℝ) : Prop :=
  (key before < key after ∧ q ∈ Set.Ioo (key before) (key after)) ∨
    (key after < key before ∧
      (key before < q ∨ q < key after)) ∨
    before = after

/-- The virtual germ used by `nextDart` lies in the cyclic gap from the
predecessor of the selected dart to that selected dart. -/
lemma virtualGerm_mem_rotationGap_of_nextDart
    (v : ↥S) (q : ℝ) (d₀ : T.graph.Dart)
    (hd₀ : d₀.fst = v)
    (hqNe :
      ∀ d : T.graph.Dart, d.fst = v →
        q ≠
          Submission.SectorRotation.dartGermKey
            S F hsupport hsimple T d) :
    let next :=
      Submission.SectorCorners.nextDart
        S F hsupport hsimple k hsector T v q d₀ hd₀
    let R :=
      Submission.SectorRotation.rotationSystem
        S F hsupport hsimple k hsector T
    RotationGapContains
      (Submission.SectorRotation.dartGermKey
        S F hsupport hsimple T)
      (R.rotation.symm next) next q := by
  dsimp only
  let next :=
    Submission.SectorCorners.nextDart
      S F hsupport hsimple k hsector T v q d₀ hd₀
  let R :=
    Submission.SectorRotation.rotationSystem
      S F hsupport hsimple k hsector T
  let key :=
    Submission.SectorRotation.dartGermKey
      S F hsupport hsimple T
  let before := R.rotation.symm next
  have hnextFst : next.fst = v := by
    simp [next, Submission.SectorCorners.nextDart]
  have hrotate : R.rotation before = next := by
    exact R.rotation.apply_symm_apply next
  have hbeforeFst : before.fst = v := by
    have hfst := R.fst_rotation before
    rw [hrotate, hnextFst] at hfst
    exact hfst.symm
  by_cases hsame : before = next
  · exact Or.inr (Or.inr hsame)
  have hkeyNe : key before ≠ key next := by
    intro hkey
    apply hsame
    exact
      Submission.SectorRotation.dartGermKey_injective_on_star
        S F hsupport hsimple k hsector T before next
          (hbeforeFst.trans hnextFst.symm) hkey
  have hspec :=
    nextDart_key_spec
      S F hsupport hsimple k hsector T v q d₀ hd₀
  have hrotation :=
    Submission.SectorRotation.dartGermKey_rotation_order_spec
      S F hsupport hsimple k hsector T before
  have hspec' :
      (q < key next ∧
          ∀ d : T.graph.Dart, d.fst = v →
            q < key d → key next ≤ key d) ∨
        ((∀ d : T.graph.Dart, d.fst = v → key d ≤ q) ∧
          ∀ d : T.graph.Dart, d.fst = v →
            key next ≤ key d) := by
    simpa [next, key] using hspec
  have hrotation' :
      key before < key next ∨
        ((∀ d : T.graph.Dart, d.fst = before.fst →
            key d ≤ key before) ∧
          ∀ d : T.graph.Dart, d.fst = before.fst →
            key next ≤ key d) := by
    simpa [R, key, hrotate] using hrotation
  rcases hrotation' with hadvance | hwrap
  · rcases hspec' with habove | hwrapSelect
    · left
      refine ⟨hadvance, ?_, habove.1⟩
      by_contra hbeforeNot
      have hqLe : q ≤ key before :=
        le_of_not_gt hbeforeNot
      have hqLt : q < key before :=
        lt_of_le_of_ne hqLe
          (hqNe before hbeforeFst)
      have hnextLe :=
        habove.2 before hbeforeFst hqLt
      exact (not_le_of_gt hadvance) hnextLe
    · exfalso
      have hnextLe :=
        hwrapSelect.2 before hbeforeFst
      exact (not_le_of_gt hadvance) hnextLe
  · right
    left
    have hnextLe : key next ≤ key before := by
      exact hwrap.2 before rfl
    have hnextLt : key next < key before :=
      lt_of_le_of_ne hnextLe hkeyNe.symm
    refine ⟨hnextLt, ?_⟩
    rcases hspec' with habove | hwrapSelect
    · exact Or.inr habove.1
    · left
      have hbeforeLe := hwrapSelect.1 before hbeforeFst
      exact
        lt_of_le_of_ne hbeforeLe
          (hqNe before hbeforeFst).symm

include k hsector

/-- A non-tree germ cannot have the same tangent key as any forest germ at
the same endpoint. -/
lemma nonTreeGermKey_ne_dartGermKey
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (hv : v ∈ e.1.toFinset)
    (d : T.graph.Dart) (hd : d.fst = v) :
    Submission.SectorRotation.edgeGermKey
        S F hsupport hsimple
          (Submission.SectorCorners.nonTreeEdge S F hsupport T e) v ≠
      Submission.SectorRotation.dartGermKey
        S F hsupport hsimple T d := by
  intro hkey
  let ee :=
    Submission.SectorCorners.nonTreeEdge S F hsupport T e
  let ed :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T d
  have hvEe : v ∈ ee.1.toFinset := by
    simpa [ee, Submission.SectorCorners.nonTreeEdge] using hv
  have hvEd : v ∈ ed.1.toFinset := by
    simp [ed, Submission.RestrictedDrawing.dartRestrictedEdge,
      SimpleGraph.Dart.edge, Sym2.mem_iff, hd, - SimpleGraph.Dart.sym2Mk_fst_snd]
  have hedge : ee = ed := by
    apply
      Submission.SectorRotation.edgeGermKey_injective
        S F hsupport hsimple k hsector ee ed v hvEe hvEd
    simpa [ee, ed, hd, Submission.SectorRotation.dartGermKey] using hkey
  have hval : e.1 = d.edge := congrArg Subtype.val hedge
  exact (Finset.mem_sdiff.1 e.2).2 <| by
    rw [hval]
    exact SimpleGraph.mem_edgeFinset.2 d.edge_mem

lemma firstGermKey_ne_dartGermKey
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart) (hd : d.fst = e.1.out.1) :
    Submission.SectorCorners.firstGermKey
        S F hsupport hsimple T e ≠
      Submission.SectorRotation.dartGermKey
        S F hsupport hsimple T d := by
  apply
    nonTreeGermKey_ne_dartGermKey
      S F hsupport hsimple k hsector T e e.1.out.1
  · exact Sym2.mem_toFinset.2 (Sym2.out_fst_mem e.1)
  · exact hd

lemma secondGermKey_ne_dartGermKey
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart) (hd : d.fst = e.1.out.2) :
    Submission.SectorCorners.secondGermKey
        S F hsupport hsimple T e ≠
      Submission.SectorRotation.dartGermKey
        S F hsupport hsimple T d := by
  apply
    nonTreeGermKey_ne_dartGermKey
      S F hsupport hsimple k hsector T e e.1.out.2
  · exact Sym2.mem_toFinset.2 (Sym2.out_snd_mem e.1)
  · exact hd

/-- Direct least-above-or-wrap specification of the first cut corner. -/
lemma firstCorner_key_spec
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    let first :=
      Submission.SectorCorners.firstCorner
        S F hsupport hsimple k hsector T e
    let q :=
      Submission.SectorCorners.firstGermKey
        S F hsupport hsimple T e
    let key :=
      Submission.SectorRotation.dartGermKey
        S F hsupport hsimple T
    (q < key first ∧
        ∀ d : T.graph.Dart, d.fst = e.1.out.1 →
          q < key d → key first ≤ key d) ∨
      ((∀ d : T.graph.Dart, d.fst = e.1.out.1 →
          key d ≤ q) ∧
        ∀ d : T.graph.Dart, d.fst = e.1.out.1 →
          key first ≤ key d) := by
  simpa [Submission.SectorCorners.firstCorner] using
    nextDart_key_spec
      S F hsupport hsimple k hsector T e.1.out.1
        (Submission.SectorCorners.firstGermKey
          S F hsupport hsimple T e)
        (Submission.SectorCorners.firstEndpointDart
          S F hsupport hsimple T e)
        (Submission.SectorCorners.firstEndpointDart_fst
          S F hsupport hsimple T e)

/-- Direct least-above-or-wrap specification of the second cut corner. -/
lemma secondCorner_key_spec
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    let second :=
      Submission.SectorCorners.secondCorner
        S F hsupport hsimple k hsector T e
    let q :=
      Submission.SectorCorners.secondGermKey
        S F hsupport hsimple T e
    let key :=
      Submission.SectorRotation.dartGermKey
        S F hsupport hsimple T
    (q < key second ∧
        ∀ d : T.graph.Dart, d.fst = e.1.out.2 →
          q < key d → key second ≤ key d) ∨
      ((∀ d : T.graph.Dart, d.fst = e.1.out.2 →
          key d ≤ q) ∧
        ∀ d : T.graph.Dart, d.fst = e.1.out.2 →
          key second ≤ key d) := by
  simpa [Submission.SectorCorners.secondCorner] using
    nextDart_key_spec
      S F hsupport hsimple k hsector T e.1.out.2
        (Submission.SectorCorners.secondGermKey
          S F hsupport hsimple T e)
        (Submission.SectorCorners.secondEndpointDart
          S F hsupport hsimple T e)
        (Submission.SectorCorners.secondEndpointDart_fst
          S F hsupport hsimple T e)

/-- The first closing germ lies in the unique cyclic rotation gap ending at
`firstCorner`. -/
lemma firstGerm_mem_predecessor_gap
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    let first :=
      Submission.SectorCorners.firstCorner
        S F hsupport hsimple k hsector T e
    let R :=
      Submission.SectorRotation.rotationSystem
        S F hsupport hsimple k hsector T
    RotationGapContains
      (Submission.SectorRotation.dartGermKey
        S F hsupport hsimple T)
      (R.rotation.symm first) first
      (Submission.SectorCorners.firstGermKey
        S F hsupport hsimple T e) := by
  simpa [Submission.SectorCorners.firstCorner] using
    virtualGerm_mem_rotationGap_of_nextDart
      S F hsupport hsimple k hsector T e.1.out.1
        (Submission.SectorCorners.firstGermKey
          S F hsupport hsimple T e)
        (Submission.SectorCorners.firstEndpointDart
          S F hsupport hsimple T e)
        (Submission.SectorCorners.firstEndpointDart_fst
          S F hsupport hsimple T e)
        (fun d hd =>
          firstGermKey_ne_dartGermKey
            S F hsupport hsimple k hsector T e d hd)

/-- The second closing germ lies in the unique cyclic rotation gap ending at
`secondCorner`. -/
lemma secondGerm_mem_predecessor_gap
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    let second :=
      Submission.SectorCorners.secondCorner
        S F hsupport hsimple k hsector T e
    let R :=
      Submission.SectorRotation.rotationSystem
        S F hsupport hsimple k hsector T
    RotationGapContains
      (Submission.SectorRotation.dartGermKey
        S F hsupport hsimple T)
      (R.rotation.symm second) second
      (Submission.SectorCorners.secondGermKey
        S F hsupport hsimple T e) := by
  simpa [Submission.SectorCorners.secondCorner] using
    virtualGerm_mem_rotationGap_of_nextDart
      S F hsupport hsimple k hsector T e.1.out.2
        (Submission.SectorCorners.secondGermKey
          S F hsupport hsimple T e)
        (Submission.SectorCorners.secondEndpointDart
          S F hsupport hsimple T e)
        (Submission.SectorCorners.secondEndpointDart_fst
          S F hsupport hsimple T e)
        (fun d hd =>
          secondGermKey_ne_dartGermKey
            S F hsupport hsimple k hsector T e d hd)

/-- A least-above-or-wrap successor lies in an open-closed key interval
exactly when the inserted virtual key lies in the corresponding open
interval. -/
lemma virtualKey_mem_Ioo_iff_nextDart_key_mem_Ioc
    (v : ↥S) (q : ℝ) (d₀ dFirst dSecond : T.graph.Dart)
    (hd₀ : d₀.fst = v)
    (hdFirst : dFirst.fst = v)
    (hdSecond : dSecond.fst = v)
    (hqFirst :
      q ≠
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dFirst)
    (_hFirstSecond :
      Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dFirst <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dSecond) :
    let next :=
      Submission.SectorCorners.nextDart
        S F hsupport hsimple k hsector T v q d₀ hd₀
    let key :=
      Submission.SectorRotation.dartGermKey
        S F hsupport hsimple T
    q ∈ Set.Ioo (key dFirst) (key dSecond) ↔
      key next ∈ Set.Ioc (key dFirst) (key dSecond) := by
  dsimp only
  let next :=
    Submission.SectorCorners.nextDart
      S F hsupport hsimple k hsector T v q d₀ hd₀
  let key :=
    Submission.SectorRotation.dartGermKey
      S F hsupport hsimple T
  have hspec :=
    nextDart_key_spec
      S F hsupport hsimple k hsector T v q d₀ hd₀
  rcases hspec with habove | hwrap
  · constructor
    · intro hq
      have hnextLe :
          key next ≤ key dSecond :=
        habove.2 dSecond hdSecond hq.2
      exact ⟨hq.1.trans habove.1, hnextLe⟩
    · intro hnext
      refine ⟨?_, habove.1.trans_le hnext.2⟩
      by_contra hnot
      have hqLe : q ≤ key dFirst := le_of_not_gt hnot
      have hqLt : q < key dFirst :=
        lt_of_le_of_ne hqLe hqFirst
      have hnextLe :=
        habove.2 dFirst hdFirst hqLt
      exact (not_le_of_gt hnext.1) hnextLe
  · constructor
    · intro hq
      exact False.elim <|
        (not_lt_of_ge (hwrap.1 dSecond hdSecond)) hq.2
    · intro hnext
      have hnextLe := hwrap.2 dFirst hdFirst
      exact False.elim <| (not_le_of_gt hnext.1) hnextLe

/-- Away from the newly selected successor, rotation carries the
closed-open interval ending at a virtual key to the corresponding open
interval. -/
lemma dartGermKey_mem_Ico_virtual_iff_rotation_mem_Ioo_virtual
    (v : ↥S) (q : ℝ) (d₀ dBase z : T.graph.Dart)
    (hd₀ : d₀.fst = v)
    (hdBase : dBase.fst = v)
    (hz : z.fst = v)
    (_hBaseQ :
      Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dBase < q)
    (hqNe :
      ∀ d : T.graph.Dart, d.fst = v →
        q ≠
          Submission.SectorRotation.dartGermKey
            S F hsupport hsimple T d)
    (hnotSelected :
      let next :=
        Submission.SectorCorners.nextDart
          S F hsupport hsimple k hsector T v q d₀ hd₀
      let R :=
        Submission.SectorRotation.rotationSystem
          S F hsupport hsimple k hsector T
      R.rotation z ≠ next) :
    let key :=
      Submission.SectorRotation.dartGermKey
        S F hsupport hsimple T
    let R :=
      Submission.SectorRotation.rotationSystem
        S F hsupport hsimple k hsector T
    key z ∈ Set.Ico (key dBase) q ↔
      key (R.rotation z) ∈ Set.Ioo (key dBase) q := by
  dsimp only at hnotSelected ⊢
  let key :=
    Submission.SectorRotation.dartGermKey
      S F hsupport hsimple T
  let R :=
    Submission.SectorRotation.rotationSystem
      S F hsupport hsimple k hsector T
  let next :=
    Submission.SectorCorners.nextDart
      S F hsupport hsimple k hsector T v q d₀ hd₀
  have hnextFst : next.fst = v := by
    simp [next, Submission.SectorCorners.nextDart]
  have hrotFst : (R.rotation z).fst = v :=
    (R.fst_rotation z).trans hz
  have hnext :
      (q < key next ∧
          ∀ d : T.graph.Dart, d.fst = v →
            q < key d → key next ≤ key d) ∨
        ((∀ d : T.graph.Dart, d.fst = v → key d ≤ q) ∧
          ∀ d : T.graph.Dart, d.fst = v →
            key next ≤ key d) := by
    simpa [next, key] using
      nextDart_key_spec
        S F hsupport hsimple k hsector T v q d₀ hd₀
  have hrotation :
      key z < key (R.rotation z) ∨
        ((∀ d : T.graph.Dart, d.fst = z.fst →
            key d ≤ key z) ∧
          ∀ d : T.graph.Dart, d.fst = z.fst →
            key (R.rotation z) ≤ key d) := by
    simpa [R, key] using
      Submission.SectorRotation.dartGermKey_rotation_order_spec
        S F hsupport hsimple k hsector T z
  constructor
  · intro hzInterval
    rcases hrotation with hadvance | hwrap
    · refine ⟨hzInterval.1.trans_lt hadvance, ?_⟩
      by_contra hnot
      have hqRot :
          q < key (R.rotation z) :=
        lt_of_le_of_ne (le_of_not_gt hnot)
          (hqNe (R.rotation z) hrotFst)
      rcases hnext with habove | hselectWrap
      · have hnextLe :
            key next ≤ key (R.rotation z) :=
          habove.2 (R.rotation z) hrotFst hqRot
        have hrotLe : key (R.rotation z) ≤ key next := by
          apply le_of_not_gt
          intro hnextRot
          exact
            Submission.SectorRotation.not_dartGermKey_mem_Ioo_rotation
              S F hsupport hsimple k hsector T z next
                (hnextFst.trans hz.symm)
              ⟨hzInterval.2.trans habove.1, hnextRot⟩
        have hkeyEq : key (R.rotation z) = key next :=
          le_antisymm hrotLe hnextLe
        apply hnotSelected
        exact
          Submission.SectorRotation.dartGermKey_injective_on_star
            S F hsupport hsimple k hsector T
              (R.rotation z) next
              (hrotFst.trans hnextFst.symm) hkeyEq
      · exact (not_lt_of_ge
          (hselectWrap.1 (R.rotation z) hrotFst)) hqRot
    · exfalso
      rcases hnext with habove | hselectWrap
      · exact
          (not_lt_of_ge (hwrap.1 next
            (hnextFst.trans hz.symm)))
            (hzInterval.2.trans habove.1)
      · have hrotLeNext :
            key (R.rotation z) ≤ key next :=
          hwrap.2 next (hnextFst.trans hz.symm)
        have hnextLeRot :
            key next ≤ key (R.rotation z) :=
          hselectWrap.2 (R.rotation z) hrotFst
        have hkeyEq : key (R.rotation z) = key next :=
          le_antisymm hrotLeNext hnextLeRot
        apply hnotSelected
        exact
          Submission.SectorRotation.dartGermKey_injective_on_star
            S F hsupport hsimple k hsector T
              (R.rotation z) next
              (hrotFst.trans hnextFst.symm) hkeyEq
  · intro hrotInterval
    rcases hrotation with hadvance | hwrap
    · constructor
      · apply le_of_not_gt
        intro hzBase
        exact
          Submission.SectorRotation.not_dartGermKey_mem_Ioo_rotation
            S F hsupport hsimple k hsector T z dBase
              (hdBase.trans hz.symm)
            ⟨hzBase, hrotInterval.1⟩
      · exact hadvance.trans hrotInterval.2
    · exfalso
      exact
        (not_lt_of_ge
          (hwrap.2 dBase (hdBase.trans hz.symm)))
          hrotInterval.1

/-- Away from the newly selected successor, rotation carries the open
interval beginning at a virtual key to its open-closed counterpart. -/
lemma dartGermKey_mem_Ioo_virtual_iff_rotation_mem_Ioc_virtual
    (v : ↥S) (q : ℝ) (d₀ dBase z : T.graph.Dart)
    (hd₀ : d₀.fst = v)
    (hdBase : dBase.fst = v)
    (hz : z.fst = v)
    (_hQBase :
      q <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dBase)
    (hqNe :
      ∀ d : T.graph.Dart, d.fst = v →
        q ≠
          Submission.SectorRotation.dartGermKey
            S F hsupport hsimple T d)
    (hnotSelected :
      let next :=
        Submission.SectorCorners.nextDart
          S F hsupport hsimple k hsector T v q d₀ hd₀
      let R :=
        Submission.SectorRotation.rotationSystem
          S F hsupport hsimple k hsector T
      R.rotation z ≠ next) :
    let key :=
      Submission.SectorRotation.dartGermKey
        S F hsupport hsimple T
    let R :=
      Submission.SectorRotation.rotationSystem
        S F hsupport hsimple k hsector T
    key z ∈ Set.Ioo q (key dBase) ↔
      key (R.rotation z) ∈ Set.Ioc q (key dBase) := by
  dsimp only at hnotSelected ⊢
  let key :=
    Submission.SectorRotation.dartGermKey
      S F hsupport hsimple T
  let R :=
    Submission.SectorRotation.rotationSystem
      S F hsupport hsimple k hsector T
  let next :=
    Submission.SectorCorners.nextDart
      S F hsupport hsimple k hsector T v q d₀ hd₀
  have hnextFst : next.fst = v := by
    simp [next, Submission.SectorCorners.nextDart]
  have hrotFst : (R.rotation z).fst = v :=
    (R.fst_rotation z).trans hz
  have hnext :
      (q < key next ∧
          ∀ d : T.graph.Dart, d.fst = v →
            q < key d → key next ≤ key d) ∨
        ((∀ d : T.graph.Dart, d.fst = v → key d ≤ q) ∧
          ∀ d : T.graph.Dart, d.fst = v →
            key next ≤ key d) := by
    simpa [next, key] using
      nextDart_key_spec
        S F hsupport hsimple k hsector T v q d₀ hd₀
  have hrotation :
      key z < key (R.rotation z) ∨
        ((∀ d : T.graph.Dart, d.fst = z.fst →
            key d ≤ key z) ∧
          ∀ d : T.graph.Dart, d.fst = z.fst →
            key (R.rotation z) ≤ key d) := by
    simpa [R, key] using
      Submission.SectorRotation.dartGermKey_rotation_order_spec
        S F hsupport hsimple k hsector T z
  constructor
  · intro hzInterval
    rcases hrotation with hadvance | hwrap
    · refine ⟨hzInterval.1.trans hadvance, ?_⟩
      apply le_of_not_gt
      intro hbaseRot
      exact
        Submission.SectorRotation.not_dartGermKey_mem_Ioo_rotation
          S F hsupport hsimple k hsector T z dBase
            (hdBase.trans hz.symm)
          ⟨hzInterval.2, hbaseRot⟩
    · exfalso
      exact
        (not_lt_of_ge
          (hwrap.1 dBase (hdBase.trans hz.symm)))
          hzInterval.2
  · intro hrotInterval
    rcases hrotation with hadvance | hwrap
    · refine ⟨?_, hadvance.trans_le hrotInterval.2⟩
      by_contra hnot
      have hzQ :
          key z < q :=
        lt_of_le_of_ne (le_of_not_gt hnot)
          (hqNe z hz).symm
      rcases hnext with habove | hselectWrap
      · have hnextLe :
            key next ≤ key (R.rotation z) :=
          habove.2 (R.rotation z) hrotFst hrotInterval.1
        have hrotLe : key (R.rotation z) ≤ key next := by
          apply le_of_not_gt
          intro hnextRot
          exact
            Submission.SectorRotation.not_dartGermKey_mem_Ioo_rotation
              S F hsupport hsimple k hsector T z next
                (hnextFst.trans hz.symm)
              ⟨hzQ.trans habove.1, hnextRot⟩
        have hkeyEq : key (R.rotation z) = key next :=
          le_antisymm hrotLe hnextLe
        apply hnotSelected
        exact
          Submission.SectorRotation.dartGermKey_injective_on_star
            S F hsupport hsimple k hsector T
              (R.rotation z) next
              (hrotFst.trans hnextFst.symm) hkeyEq
      · exact
          (not_lt_of_ge
            (hselectWrap.1 (R.rotation z) hrotFst))
            hrotInterval.1
    · rcases hnext with habove | hselectWrap
      · have hnextLe :
            key next ≤ key (R.rotation z) :=
          habove.2 (R.rotation z) hrotFst hrotInterval.1
        have hrotLeNext :
            key (R.rotation z) ≤ key next :=
          hwrap.2 next (hnextFst.trans hz.symm)
        have hkeyEq : key (R.rotation z) = key next :=
          le_antisymm hrotLeNext hnextLe
        exfalso
        apply hnotSelected
        exact
          Submission.SectorRotation.dartGermKey_injective_on_star
            S F hsupport hsimple k hsector T
              (R.rotation z) next
              (hrotFst.trans hnextFst.symm) hkeyEq
      · exfalso
        exact
          (not_lt_of_ge
            (hselectWrap.1 (R.rotation z) hrotFst))
            hrotInterval.1

/-- If a fixed forest germ precedes the virtual key, then the predecessor
of the selected successor lies in that closed-open interval. -/
lemma rotation_symm_nextDart_key_mem_Ico_of_lt_virtual
    (v : ↥S) (q : ℝ) (d₀ dBase : T.graph.Dart)
    (hd₀ : d₀.fst = v)
    (hdBase : dBase.fst = v)
    (hBaseQ :
      Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dBase < q)
    (hqNe :
      ∀ d : T.graph.Dart, d.fst = v →
        q ≠
          Submission.SectorRotation.dartGermKey
            S F hsupport hsimple T d) :
    let next :=
      Submission.SectorCorners.nextDart
        S F hsupport hsimple k hsector T v q d₀ hd₀
    let R :=
      Submission.SectorRotation.rotationSystem
        S F hsupport hsimple k hsector T
    let key :=
      Submission.SectorRotation.dartGermKey
        S F hsupport hsimple T
    key (R.rotation.symm next) ∈ Set.Ico (key dBase) q := by
  dsimp only
  let next :=
    Submission.SectorCorners.nextDart
      S F hsupport hsimple k hsector T v q d₀ hd₀
  let R :=
    Submission.SectorRotation.rotationSystem
      S F hsupport hsimple k hsector T
  let before := R.rotation.symm next
  let key :=
    Submission.SectorRotation.dartGermKey
      S F hsupport hsimple T
  have hnextFst : next.fst = v := by
    simp [next, Submission.SectorCorners.nextDart]
  have hrotate : R.rotation before = next :=
    R.rotation.apply_symm_apply next
  have hbeforeFst : before.fst = v := by
    have hfst := R.fst_rotation before
    rw [hrotate, hnextFst] at hfst
    exact hfst.symm
  have hnext :
      (q < key next ∧
          ∀ d : T.graph.Dart, d.fst = v →
            q < key d → key next ≤ key d) ∨
        ((∀ d : T.graph.Dart, d.fst = v → key d ≤ q) ∧
          ∀ d : T.graph.Dart, d.fst = v →
            key next ≤ key d) := by
    simpa [next, key] using
      nextDart_key_spec
        S F hsupport hsimple k hsector T v q d₀ hd₀
  have hrotation :
      key before < key next ∨
        ((∀ d : T.graph.Dart, d.fst = before.fst →
            key d ≤ key before) ∧
          ∀ d : T.graph.Dart, d.fst = before.fst →
            key next ≤ key d) := by
    simpa [R, key, hrotate] using
      Submission.SectorRotation.dartGermKey_rotation_order_spec
        S F hsupport hsimple k hsector T before
  rcases hnext with habove | hselectWrap
  · rcases hrotation with hadvance | hrotateWrap
    · constructor
      · apply le_of_not_gt
        intro hbeforeBase
        exact
          Submission.SectorRotation.not_dartGermKey_mem_Ioo_rotation
            S F hsupport hsimple k hsector T before dBase
              (hdBase.trans hbeforeFst.symm)
            (by
              rw [hrotate]
              exact ⟨hbeforeBase, hBaseQ.trans habove.1⟩)
      · by_contra hnot
        have hqBefore :
            q < key before :=
          lt_of_le_of_ne (le_of_not_gt hnot)
            (hqNe before hbeforeFst)
        have hnextLe :=
          habove.2 before hbeforeFst hqBefore
        exact (not_le_of_gt hadvance) hnextLe
    · exfalso
      have hnextLe :=
        hrotateWrap.2 dBase (hdBase.trans hbeforeFst.symm)
      exact (not_le_of_gt (hBaseQ.trans habove.1)) hnextLe
  · rcases hrotation with hadvance | hrotateWrap
    · exfalso
      have hnextLe :=
        hselectWrap.2 before hbeforeFst
      exact (not_le_of_gt hadvance) hnextLe
    · constructor
      · exact hrotateWrap.1 dBase
          (hdBase.trans hbeforeFst.symm)
      · exact
          lt_of_le_of_ne
            (hselectWrap.1 before hbeforeFst)
            (hqNe before hbeforeFst).symm

/-- If the virtual key precedes a fixed forest germ, the selected successor
lies in the corresponding open-closed interval, while its predecessor
does not lie in the open interval. -/
lemma nextDart_key_mem_Ioc_and_rotation_symm_not_mem_Ioo_of_virtual_lt
    (v : ↥S) (q : ℝ) (d₀ dBase : T.graph.Dart)
    (hd₀ : d₀.fst = v)
    (hdBase : dBase.fst = v)
    (hQBase :
      q <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dBase) :
    let next :=
      Submission.SectorCorners.nextDart
        S F hsupport hsimple k hsector T v q d₀ hd₀
    let R :=
      Submission.SectorRotation.rotationSystem
        S F hsupport hsimple k hsector T
    let key :=
      Submission.SectorRotation.dartGermKey
        S F hsupport hsimple T
    key next ∈ Set.Ioc q (key dBase) ∧
      key (R.rotation.symm next) ∉ Set.Ioo q (key dBase) := by
  dsimp only
  let next :=
    Submission.SectorCorners.nextDart
      S F hsupport hsimple k hsector T v q d₀ hd₀
  let R :=
    Submission.SectorRotation.rotationSystem
      S F hsupport hsimple k hsector T
  let before := R.rotation.symm next
  let key :=
    Submission.SectorRotation.dartGermKey
      S F hsupport hsimple T
  have hnextFst : next.fst = v := by
    simp [next, Submission.SectorCorners.nextDart]
  have hrotate : R.rotation before = next :=
    R.rotation.apply_symm_apply next
  have hbeforeFst : before.fst = v := by
    have hfst := R.fst_rotation before
    rw [hrotate, hnextFst] at hfst
    exact hfst.symm
  have hnext :
      (q < key next ∧
          ∀ d : T.graph.Dart, d.fst = v →
            q < key d → key next ≤ key d) ∨
        ((∀ d : T.graph.Dart, d.fst = v → key d ≤ q) ∧
          ∀ d : T.graph.Dart, d.fst = v →
            key next ≤ key d) := by
    simpa [next, key] using
      nextDart_key_spec
        S F hsupport hsimple k hsector T v q d₀ hd₀
  rcases hnext with habove | hselectWrap
  · have hnextInterval : key next ∈ Set.Ioc q (key dBase) :=
      ⟨habove.1, habove.2 dBase hdBase hQBase⟩
    refine ⟨hnextInterval, ?_⟩
    intro hbeforeInterval
    have hrotation :
        key before < key next ∨
          ((∀ d : T.graph.Dart, d.fst = before.fst →
              key d ≤ key before) ∧
            ∀ d : T.graph.Dart, d.fst = before.fst →
              key next ≤ key d) := by
      simpa [R, key, hrotate] using
        Submission.SectorRotation.dartGermKey_rotation_order_spec
          S F hsupport hsimple k hsector T before
    rcases hrotation with hadvance | hrotateWrap
    · have hnextLe :=
        habove.2 before hbeforeFst hbeforeInterval.1
      exact (not_le_of_gt hadvance) hnextLe
    · exact
        (not_lt_of_ge
          (hrotateWrap.1 dBase
            (hdBase.trans hbeforeFst.symm)))
          hbeforeInterval.2
  · exact False.elim <|
      (not_lt_of_ge (hselectWrap.1 dBase hdBase)) hQBase

/-- First-endpoint specialization of
`virtualKey_mem_Ioo_iff_nextDart_key_mem_Ioc`. -/
lemma firstGerm_mem_Ioo_iff_firstCorner_key_mem_Ioc
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (dFirst dSecond : T.graph.Dart)
    (hdFirst : dFirst.fst = e.1.out.1)
    (hdSecond : dSecond.fst = e.1.out.1)
    (hFirstSecond :
      Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dFirst <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dSecond) :
    let key :=
      Submission.SectorRotation.dartGermKey
        S F hsupport hsimple T
    Submission.SectorCorners.firstGermKey
          S F hsupport hsimple T e ∈
        Set.Ioo (key dFirst) (key dSecond) ↔
      key
          (Submission.SectorCorners.firstCorner
            S F hsupport hsimple k hsector T e) ∈
        Set.Ioc (key dFirst) (key dSecond) := by
  simpa [Submission.SectorCorners.firstCorner] using
    virtualKey_mem_Ioo_iff_nextDart_key_mem_Ioc
      S F hsupport hsimple k hsector T e.1.out.1
        (Submission.SectorCorners.firstGermKey
          S F hsupport hsimple T e)
        (Submission.SectorCorners.firstEndpointDart
          S F hsupport hsimple T e)
        dFirst dSecond
        (Submission.SectorCorners.firstEndpointDart_fst
          S F hsupport hsimple T e)
        hdFirst hdSecond
        (firstGermKey_ne_dartGermKey
          S F hsupport hsimple k hsector T e dFirst hdFirst)
        hFirstSecond

/-- Second-endpoint specialization of
`virtualKey_mem_Ioo_iff_nextDart_key_mem_Ioc`. -/
lemma secondGerm_mem_Ioo_iff_secondCorner_key_mem_Ioc
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (dFirst dSecond : T.graph.Dart)
    (hdFirst : dFirst.fst = e.1.out.2)
    (hdSecond : dSecond.fst = e.1.out.2)
    (hFirstSecond :
      Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dFirst <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dSecond) :
    let key :=
      Submission.SectorRotation.dartGermKey
        S F hsupport hsimple T
    Submission.SectorCorners.secondGermKey
          S F hsupport hsimple T e ∈
        Set.Ioo (key dFirst) (key dSecond) ↔
      key
          (Submission.SectorCorners.secondCorner
            S F hsupport hsimple k hsector T e) ∈
        Set.Ioc (key dFirst) (key dSecond) := by
  simpa [Submission.SectorCorners.secondCorner] using
    virtualKey_mem_Ioo_iff_nextDart_key_mem_Ioc
      S F hsupport hsimple k hsector T e.1.out.2
        (Submission.SectorCorners.secondGermKey
          S F hsupport hsimple T e)
        (Submission.SectorCorners.secondEndpointDart
          S F hsupport hsimple T e)
        dFirst dSecond
        (Submission.SectorCorners.secondEndpointDart_fst
          S F hsupport hsimple T e)
        hdFirst hdSecond
        (secondGermKey_ne_dartGermKey
          S F hsupport hsimple k hsector T e dFirst hdFirst)
        hFirstSecond

end Submission.SectorEndpointOrder
