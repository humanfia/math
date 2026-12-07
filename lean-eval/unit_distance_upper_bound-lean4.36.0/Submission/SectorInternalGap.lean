import Submission.SectorCycleVertex
import Submission.SectorDartSide

namespace Submission.SectorInternalGap

open scoped Classical Finset
open Submission.CircleArcs Submission.SectorGeometry

abbrev Plane := EuclideanSpace ℝ (Fin 2)

private lemma assemble_flipped_labels
    {Sd Sz Sq Sl Cz Cq Cl : Prop}
    (hreverse : Sd ↔ ¬Sz)
    (hz : (Sz ↔ Sl) ↔ (Cz ↔ Cl))
    (hq : (Sq ↔ Sl) ↔ (Cq ↔ Cl))
    (hstep : Cq ↔ ¬Cz) :
    Sd ↔ Sq := by
  tauto

private lemma assemble_preserved_labels
    {Sd Sz Sq Sl Cz Cq Cl : Prop}
    (hreverse : Sd ↔ Sz)
    (hz : (Sz ↔ Sl) ↔ (Cz ↔ Cl))
    (hq : (Sq ↔ Sl) ↔ (Cq ↔ Cl))
    (hstep : Cq ↔ Cz) :
    Sd ↔ Sq := by
  tauto

variable {P : Finset Plane} (S : Finset ↥P)
  (F : Finset (Sym2 ↥P))
  (hsupport : ∀ e ∈ F, e.toFinset ⊆ S)
  (hsimple : F ⊆ simpleArcEdgesInP P)
  (k : SectorIndex)
  (hsector :
    F ⊆ Submission.SectorCombinatorics.sectorEdgesInP P k)
  (T : Submission.SpanningForest.Selection ↥S
    (Submission.PlanarSparsity.restrictedEdges S F hsupport))

private lemma dart_eq_of_edge_eq_of_fst_eq
    {d f : T.graph.Dart}
    (hedge : d.edge = f.edge) (hfst : d.fst = f.fst) :
    d = f := by
  rcases (SimpleGraph.dart_edge_eq_iff d f).1 hedge with h | h
  · exact h
  · exfalso
    apply f.fst_ne_snd
    calc
      f.fst = d.fst := hfst.symm
      _ = f.snd := by simp [h]

/-- The half-open cyclic sector between the two outward fundamental-walk
germs at an internal vertex.  Sorting the two keys makes the definition
independent of the arbitrary order in which `InternalDarts` stores the two
incident walk edges. -/
noncomputable def InternalGapClass
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S)
    (hv :
      v ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support)
    (hvFirst : v ≠ e.1.out.1)
    (hvSecond : v ≠ e.1.out.2)
    (z : T.graph.Dart) : Prop :=
  let D :=
    Submission.FundamentalWalk.internalDarts
      S F hsupport hsimple T e v hv hvFirst hvSecond
  let key :=
    Submission.SectorRotation.dartGermKey
      S F hsupport hsimple T
  if key D.left < key D.right then
    key D.left < key z ∧ key z ≤ key D.right
  else
    key D.right < key z ∧ key z ≤ key D.left

/-- The exact geometric statement at one internal walk vertex: equality
of Jordan gap labels is the same two-class partition as membership in the
cyclic key sector between the two walk germs.  Stating equality relative
to one selected germ avoids choosing which local region is bounded. -/
def InternalGapClassifiesDartSides
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S)
    (hv :
      v ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support)
    (hvFirst : v ≠ e.1.out.1)
    (hvSecond : v ≠ e.1.out.2) : Prop :=
  let D :=
    Submission.FundamentalWalk.internalDarts
      S F hsupport hsimple T e v hv hvFirst hvSecond
  ∀ z : T.graph.Dart, z.fst = v →
    ((Submission.SectorDartSide.DartGapSide
          S F hsupport hsimple k T e z ↔
        Submission.SectorDartSide.DartGapSide
          S F hsupport hsimple k T e D.left) ↔
      (InternalGapClass
          S F hsupport hsimple T
            e v hv hvFirst hvSecond z ↔
        InternalGapClass
          S F hsupport hsimple T
            e v hv hvFirst hvSecond D.left))

include k hsector in
/-- The two selected walk germs have distinct tangent keys. -/
lemma internalDarts_key_ne
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S)
    (hv :
      v ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support)
    (hvFirst : v ≠ e.1.out.1)
    (hvSecond : v ≠ e.1.out.2) :
    let D :=
      Submission.FundamentalWalk.internalDarts
        S F hsupport hsimple T e v hv hvFirst hvSecond
    Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T D.left ≠
      Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T D.right := by
  dsimp only
  let D :=
    Submission.FundamentalWalk.internalDarts
      S F hsupport hsimple T e v hv hvFirst hvSecond
  intro hkey
  have hdart :=
    Submission.SectorRotation.dartGermKey_injective_on_star
      S F hsupport hsimple k hsector T
      D.left D.right
      (D.left_fst.trans D.right_fst.symm) hkey
  exact D.edges_ne (congrArg SimpleGraph.Dart.edge hdart)

include k hsector in
/-- Consequently one of the two strict key orders holds. -/
lemma internalDarts_key_lt_or_gt
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S)
    (hv :
      v ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support)
    (hvFirst : v ≠ e.1.out.1)
    (hvSecond : v ≠ e.1.out.2) :
    let D :=
      Submission.FundamentalWalk.internalDarts
        S F hsupport hsimple T e v hv hvFirst hvSecond
    let key :=
      Submission.SectorRotation.dartGermKey
        S F hsupport hsimple T
    key D.left < key D.right ∨ key D.right < key D.left := by
  dsimp only
  exact
    lt_or_gt_of_ne
      (internalDarts_key_ne
        S F hsupport hsimple k hsector T
        e v hv hvFirst hvSecond)

include k hsector in
/-- The two fundamental-walk germs lie in opposite halves of the
half-open key partition.  Which one is in the displayed interval depends
only on their linear key order. -/
lemma internalGapClass_left_iff_not_right
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S)
    (hv :
      v ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support)
    (hvFirst : v ≠ e.1.out.1)
    (hvSecond : v ≠ e.1.out.2) :
    let D :=
      Submission.FundamentalWalk.internalDarts
        S F hsupport hsimple T e v hv hvFirst hvSecond
    InternalGapClass
          S F hsupport hsimple T
            e v hv hvFirst hvSecond D.left ↔
      ¬InternalGapClass
          S F hsupport hsimple T
            e v hv hvFirst hvSecond D.right := by
  dsimp only
  let D :=
    Submission.FundamentalWalk.internalDarts
      S F hsupport hsimple T e v hv hvFirst hvSecond
  let key :=
    Submission.SectorRotation.dartGermKey
      S F hsupport hsimple T
  rcases
      internalDarts_key_lt_or_gt
        S F hsupport hsimple k hsector T
          e v hv hvFirst hvSecond with
    horder | horder
  · simp [InternalGapClass, horder]
  · simp [InternalGapClass, horder]

include hsector in
/-- A geometric classifier in particular says that the two contour gaps
selected by the incident walk branches are on opposite Jordan sides. -/
lemma dartGapSide_left_iff_not_right_of_internal_classifier
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S)
    (hv :
      v ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support)
    (hvFirst : v ≠ e.1.out.1)
    (hvSecond : v ≠ e.1.out.2)
    (hclass :
      InternalGapClassifiesDartSides
        S F hsupport hsimple k T
          e v hv hvFirst hvSecond) :
    let D :=
      Submission.FundamentalWalk.internalDarts
        S F hsupport hsimple T e v hv hvFirst hvSecond
    Submission.SectorDartSide.DartGapSide
          S F hsupport hsimple k T e D.left ↔
      ¬Submission.SectorDartSide.DartGapSide
          S F hsupport hsimple k T e D.right := by
  dsimp only
  let D :=
    Submission.FundamentalWalk.internalDarts
      S F hsupport hsimple T e v hv hvFirst hvSecond
  have hclassified := hclass D.right D.right_fst
  have hclasses :=
    internalGapClass_left_iff_not_right
      S F hsupport hsimple k hsector T
        e v hv hvFirst hvSecond
  simp [D] at hclassified hclasses ⊢
  tauto

/-- Advancing one step in the tangent rotation preserves the internal
gap class except at the two fundamental-walk germs, where it reverses the
class. -/
lemma internalGapClass_rotation_iff
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S)
    (hv :
      v ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support)
    (hvFirst : v ≠ e.1.out.1)
    (hvSecond : v ≠ e.1.out.2)
    (z : T.graph.Dart) (hz : z.fst = v) :
    let R :=
      Submission.SectorRotation.rotationSystem
        S F hsupport hsimple k hsector T
    InternalGapClass
          S F hsupport hsimple T
          e v hv hvFirst hvSecond (R.rotation z) ↔
      if z.edge ∈
          (Submission.FundamentalWalk.forestWalk
            S F hsupport hsimple T e).edges then
        ¬InternalGapClass
          S F hsupport hsimple T
          e v hv hvFirst hvSecond z
      else
        InternalGapClass
          S F hsupport hsimple T
          e v hv hvFirst hvSecond z := by
  dsimp only
  let D :=
    Submission.FundamentalWalk.internalDarts
      S F hsupport hsimple T e v hv hvFirst hvSecond
  let key :=
    Submission.SectorRotation.dartGermKey
      S F hsupport hsimple T
  let R :=
    Submission.SectorRotation.rotationSystem
      S F hsupport hsimple k hsector T
  have hleftFst : D.left.fst = z.fst :=
    D.left_fst.trans hz.symm
  have hrightFst : D.right.fst = z.fst :=
    D.right_fst.trans hz.symm
  have hstepLeftRight :=
    Submission.SectorRotation.dartGermKey_mem_Ico_iff_rotation_mem_Ioc
      S F hsupport hsimple k hsector T z D.left D.right
        hleftFst hrightFst
  have hstepRightLeft :=
    Submission.SectorRotation.dartGermKey_mem_Ico_iff_rotation_mem_Ioc
      S F hsupport hsimple k hsector T z D.right D.left
        hrightFst hleftFst
  by_cases hwalk :
      z.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges
  · rw [if_pos hwalk]
    rcases D.incident_edge_eq z hz hwalk with hedge | hedge
    · have hzLeft : z = D.left :=
        dart_eq_of_edge_eq_of_fst_eq
          S F hsupport T hedge
            (hz.trans D.left_fst.symm)
      subst z
      rcases
          internalDarts_key_lt_or_gt
            S F hsupport hsimple k hsector T
              e v hv hvFirst hvSecond with
        horder | horder
      · simp only [InternalGapClass, if_pos horder]
        simpa [D, key, R, horder] using
          hstepLeftRight.symm
      · simp only [InternalGapClass,
          if_neg (not_lt_of_ge horder.le)]
        simpa [D, key, R, horder] using
          hstepRightLeft.symm
    · have hzRight : z = D.right :=
        dart_eq_of_edge_eq_of_fst_eq
          S F hsupport T hedge
            (hz.trans D.right_fst.symm)
      subst z
      rcases
          internalDarts_key_lt_or_gt
            S F hsupport hsimple k hsector T
              e v hv hvFirst hvSecond with
        horder | horder
      · simp only [InternalGapClass, if_pos horder]
        simpa [D, key, R, horder] using
          hstepLeftRight.symm
      · simp only [InternalGapClass,
          if_neg (not_lt_of_ge horder.le)]
        simpa [D, key, R, horder] using
          hstepRightLeft.symm
  · rw [if_neg hwalk]
    have hzLeft : z ≠ D.left := by
      intro h
      apply hwalk
      simpa [h] using D.left_edge_mem
    have hzRight : z ≠ D.right := by
      intro h
      apply hwalk
      simpa [h] using D.right_edge_mem
    have hkeyLeft : key D.left ≠ key z := by
      intro hkey
      apply hzLeft
      exact
        (Submission.SectorRotation.dartGermKey_injective_on_star
          S F hsupport hsimple k hsector T
            D.left z hleftFst hkey).symm
    have hkeyRight : key z ≠ key D.right := by
      intro hkey
      apply hzRight
      exact
        Submission.SectorRotation.dartGermKey_injective_on_star
          S F hsupport hsimple k hsector T
            z D.right hrightFst.symm hkey
    rcases
        internalDarts_key_lt_or_gt
          S F hsupport hsimple k hsector T
            e v hv hvFirst hvSecond with
      horder | horder
    · have hinterval :
          key z ∈ Set.Ico (key D.left) (key D.right) ↔
            key z ∈ Set.Ioc (key D.left) (key D.right) := by
        constructor
        · rintro ⟨hlo, hhi⟩
          exact
            ⟨lt_of_le_of_ne hlo hkeyLeft,
              hhi.le⟩
        · rintro ⟨hlo, hhi⟩
          exact
            ⟨hlo.le, lt_of_le_of_ne hhi hkeyRight⟩
      exact
        (by
          simp only [InternalGapClass, if_pos horder]
          simpa [D, key, R] using
            hstepLeftRight.symm.trans hinterval)
    · have hinterval :
          key z ∈ Set.Ico (key D.right) (key D.left) ↔
            key z ∈ Set.Ioc (key D.right) (key D.left) := by
        constructor
        · rintro ⟨hlo, hhi⟩
          exact
            ⟨lt_of_le_of_ne hlo (Ne.symm hkeyRight),
              hhi.le⟩
        · rintro ⟨hlo, hhi⟩
          exact
            ⟨hlo.le, lt_of_le_of_ne hhi (Ne.symm hkeyLeft)⟩
      exact
        (by
          simp only [InternalGapClass,
            if_neg (not_lt_of_ge horder.le)]
          simpa [D, key, R] using
            hstepRightLeft.symm.trans hinterval)

/-- Once the local geometric classifier is known, the actual Jordan gap
label is preserved by the forest-boundary step through that internal
vertex.  Reversal flips both the geometric label and the key class exactly
on the two fundamental-walk edges. -/
lemma dartGapSide_iff_boundaryStep_of_internal_classifier
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S)
    (hv :
      v ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support)
    (hvFirst : v ≠ e.1.out.1)
    (hvSecond : v ≠ e.1.out.2)
    (hclass :
      InternalGapClassifiesDartSides
        S F hsupport hsimple k T
          e v hv hvFirst hvSecond)
    (d : T.graph.Dart) (hdv : d.snd = v) :
    let R :=
      Submission.SectorRotation.rotationSystem
        S F hsupport hsimple k hsector T
    Submission.SectorDartSide.DartGapSide
          S F hsupport hsimple k T e d ↔
      Submission.SectorDartSide.DartGapSide
          S F hsupport hsimple k T e (R.boundaryStep d) := by
  dsimp only
  let R :=
    Submission.SectorRotation.rotationSystem
      S F hsupport hsimple k hsector T
  let z := d.symm
  let q := R.rotation z
  let D :=
    Submission.FundamentalWalk.internalDarts
      S F hsupport hsimple T e v hv hvFirst hvSecond
  have hzv : z.fst = v := by
    simpa [z] using hdv
  have hqv : q.fst = v := by
    exact (R.fst_rotation z).trans hzv
  have hclassZ :
      ((Submission.SectorDartSide.DartGapSide
            S F hsupport hsimple k T e z ↔
          Submission.SectorDartSide.DartGapSide
            S F hsupport hsimple k T e D.left) ↔
        (InternalGapClass
            S F hsupport hsimple T
              e v hv hvFirst hvSecond z ↔
          InternalGapClass
            S F hsupport hsimple T
              e v hv hvFirst hvSecond D.left)) := by
    simpa [InternalGapClassifiesDartSides, D] using
      hclass z hzv
  have hclassQ :
      ((Submission.SectorDartSide.DartGapSide
            S F hsupport hsimple k T e q ↔
          Submission.SectorDartSide.DartGapSide
            S F hsupport hsimple k T e D.left) ↔
        (InternalGapClass
            S F hsupport hsimple T
              e v hv hvFirst hvSecond q ↔
          InternalGapClass
            S F hsupport hsimple T
              e v hv hvFirst hvSecond D.left)) := by
    simpa [InternalGapClassifiesDartSides, D] using
      hclass q hqv
  have hstep :=
    internalGapClass_rotation_iff
      S F hsupport hsimple k hsector T
        e v hv hvFirst hvSecond z hzv
  change
    Submission.SectorDartSide.DartGapSide
          S F hsupport hsimple k T e d ↔
      Submission.SectorDartSide.DartGapSide
          S F hsupport hsimple k T e q
  by_cases hwalk :
      d.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges
  · have hreverse :=
      Submission.SectorDartSide.dartGapSide_symm_iff_not_of_edge_mem_walk
          S F hsupport hsimple k hsector T hembedded e d hwalk
    have hstep' :
        InternalGapClass
              S F hsupport hsimple T
                e v hv hvFirst hvSecond q ↔
          ¬InternalGapClass
              S F hsupport hsimple T
                e v hv hvFirst hvSecond z := by
      simpa [R, q, z, hwalk] using hstep
    exact
      assemble_flipped_labels hreverse hclassZ hclassQ hstep'
  · have hreverse :=
      Submission.SectorDartSide.dartGapSide_symm_iff_of_edge_not_mem_walk
          S F hsupport hsimple k hsector T hembedded e d hwalk
    have hstep' :
        InternalGapClass
              S F hsupport hsimple T
                e v hv hvFirst hvSecond q ↔
          InternalGapClass
              S F hsupport hsimple T
                e v hv hvFirst hvSecond z := by
      simpa [R, q, z, hwalk] using hstep
    exact
      assemble_preserved_labels hreverse hclassZ hclassQ hstep'

end Submission.SectorInternalGap
