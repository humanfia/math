import Submission.OrderedRotation
import Submission.RestrictedDrawing
import Submission.SectorCombinatorics

namespace Submission.SectorRotation

open scoped Classical Finset
open Submission.CircleArcs Submission.SectorGeometry

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {P : Finset Plane} (S : Finset ↥P)
  (F : Finset (Sym2 ↥P))
  (hsupport : ∀ e ∈ F, e.toFinset ⊆ S)
  (hsimple : F ⊆ simpleArcEdgesInP P)
  (k : SectorIndex) (hsector : F ⊆
    Submission.SectorCombinatorics.sectorEdgesInP P k)

/-- The selected centre-labelled circular arc underlying a restricted
edge. -/
noncomputable def edgeWitness
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport)) :
    ↥(arcWitnesses P) :=
  chosenArc P
    ⟨(Submission.RestrictedDrawing.originalEdge
        S F hsupport e).1,
      hsimple
        (Submission.RestrictedDrawing.originalEdge
          S F hsupport e).2⟩

lemma edgeWitness_endpoint
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (v : ↥S) (hv : v ∈ e.1.toFinset) :
    (v.1 : Plane) = (edgeWitness S F hsupport hsimple e).1.2.1 ∨
      (v.1 : Plane) = (edgeWitness S F hsupport hsimple e).1.2.2 := by
  have hvout :
      (v.1 : Plane) = e.1.out.1.1 ∨
        (v.1 : Plane) = e.1.out.2.1 := by
    rw [← e.1.out_eq, Sym2.toFinset_mk_eq] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hv | hv
    · exact Or.inl <| congrArg (fun z : ↥S => (z.1 : Plane)) hv
    · exact Or.inr <| congrArg (fun z : ↥S => (z.1 : Plane)) hv
  apply
    (Submission.DrawingPaths.chosenArc_endpoint_iff_out
      P
      ⟨(Submission.RestrictedDrawing.originalEdge
          S F hsupport e).1,
        hsimple
          (Submission.RestrictedDrawing.originalEdge
            S F hsupport e).2⟩
      (v.1 : Plane)).2
  exact
    (Submission.RestrictedDrawing.original_endpoint_iff
      S F hsupport e (v.1 : Plane)).2 hvout

/-- Whether `v` is the left endpoint of the positively oriented selected
witness of `e`. -/
def IsLeft
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (v : ↥S) : Prop :=
  (v.1 : Plane) = (edgeWitness S F hsupport hsimple e).1.2.1

lemma edgeWitness_left_ne_right
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport)) :
    (edgeWitness S F hsupport hsimple e).1.2.1 ≠
      (edgeWitness S F hsupport hsimple e).1.2.2 := by
  intro h
  have hangle :=
    arcWitness_angle_lt P (edgeWitness S F hsupport hsimple e).2
  rw [h] at hangle
  exact (lt_irrefl _) hangle

/-- The two graph endpoints are exactly the left and right endpoints of
the selected positive arc, in one of the two possible `Sym2.out`
orientations. -/
lemma isLeft_xor_out
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport)) :
    (IsLeft S F hsupport hsimple e e.1.out.1 ∧
        ¬IsLeft S F hsupport hsimple e e.1.out.2) ∨
      (¬IsLeft S F hsupport hsimple e e.1.out.1 ∧
        IsLeft S F hsupport hsimple e e.1.out.2) := by
  have hfst :=
    edgeWitness_endpoint S F hsupport hsimple e e.1.out.1
      (Sym2.mem_toFinset.2 (Sym2.out_fst_mem e.1))
  have hsnd :=
    edgeWitness_endpoint S F hsupport hsimple e e.1.out.2
      (Sym2.mem_toFinset.2 (Sym2.out_snd_mem e.1))
  have hlr :=
    edgeWitness_left_ne_right S F hsupport hsimple e
  rcases hfst with hfst | hfst <;>
    rcases hsnd with hsnd | hsnd
  · have hout : e.1.out.1 = e.1.out.2 :=
      Subtype.ext (Subtype.ext (hfst.trans hsnd.symm))
    exfalso
    exact
      (Submission.PlanarSparsity.restrictedEdges_not_isDiag
        S F hsimple hsupport e.2) <| by
          rw [← e.1.out_eq, Sym2.mk_isDiag_iff]
          exact hout
  · exact Or.inl ⟨hfst, fun h => hlr (h.symm.trans hsnd)⟩
  · exact Or.inr ⟨(fun h => hlr (h.symm.trans hfst)), hsnd⟩
  · have hout : e.1.out.1 = e.1.out.2 :=
      Subtype.ext (Subtype.ext (hfst.trans hsnd.symm))
    exfalso
    exact
      (Submission.PlanarSparsity.restrictedEdges_not_isDiag
        S F hsimple hsupport e.2) <| by
          rw [← e.1.out_eq, Sym2.mk_isDiag_iff]
          exact hout

lemma edgeWitness_right_of_not_left
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (v : ↥S) (hv : v ∈ e.1.toFinset)
    (hleft : ¬IsLeft S F hsupport hsimple e v) :
    (v.1 : Plane) = (edgeWitness S F hsupport hsimple e).1.2.2 :=
  (edgeWitness_endpoint S F hsupport hsimple e v hv).resolve_left hleft

include hsector

lemma edgeWitness_sector
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport)) :
    k.Contains
        (angleFrom
          (edgeWitness S F hsupport hsimple e).1.1
          (edgeWitness S F hsupport hsimple e).1.2.1) ∧
      k.Contains
        (angleFrom
          (edgeWitness S F hsupport hsimple e).1.1
          (edgeWitness S F hsupport hsimple e).1.2.2) := by
  obtain ⟨_he, hleft, hright⟩ :=
    (Submission.SectorCombinatorics.mem_sectorEdgesInP_iff P k).1
      (hsector
        (Submission.RestrictedDrawing.originalEdge
          S F hsupport e).2)
  simpa [edgeWitness] using And.intro hleft hright

/-- Every restricted edge in the sector is directed strictly forward by
the common sweep coordinate when oriented from its selected left endpoint
to its selected right endpoint. -/
lemma edgeWitness_sweepCoord_left_lt_right
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport)) :
    k.sweepCoord
        (edgeWitness S F hsupport hsimple e).1.2.1 <
      k.sweepCoord
        (edgeWitness S F hsupport hsimple e).1.2.2 := by
  have hsectors :=
    edgeWitness_sector S F hsupport hsimple k hsector e
  exact
    k.sweepCoord_lt_of_angleFrom_lt
      (Finset.mem_filter.1
        (arcWitness_left_mem_neighbors P
          (edgeWitness S F hsupport hsimple e).2)).2.2
      (Finset.mem_filter.1
        (arcWitness_right_mem_neighbors P
          (edgeWitness S F hsupport hsimple e).2)).2.2
      hsectors.1 hsectors.2
      (arcWitness_angle_lt P
        (edgeWitness S F hsupport hsimple e).2)

/-- A real lift of the tangent direction in which `e` leaves `v`.
At a left endpoint the selected arc is followed in its positive
orientation; at a right endpoint it is followed backwards. -/
noncomputable def edgeGermKey
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (v : ↥S) : ℝ :=
  if IsLeft S F hsupport hsimple e v then
    angleFrom
        (edgeWitness S F hsupport hsimple e).1.1
        (edgeWitness S F hsupport hsimple e).1.2.1 +
      Real.pi / 2
  else
    angleFrom
        (edgeWitness S F hsupport hsimple e).1.1
        (edgeWitness S F hsupport hsimple e).1.2.2 -
      Real.pi / 2

/-- A positively oriented left-endpoint germ lies above the upper boundary
of the common sector in the lifted tangent order. -/
lemma upper_le_edgeGermKey_of_left
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (v : ↥S) (hleft : IsLeft S F hsupport hsimple e v) :
    k.upper ≤ edgeGermKey S F hsupport hsimple e v := by
  rw [edgeGermKey, if_pos hleft,
    ← k.lower_add_pi_div_two]
  simpa only [add_comm] using
    add_le_add_right
      (edgeWitness_sector S F hsupport hsimple k hsector e).1.1
      (Real.pi / 2)

/-- The other endpoint-sector inequality bounds an outgoing germ from
above. -/
lemma edgeGermKey_le_upper_add_pi_div_two_of_left
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (v : ↥S) (hleft : IsLeft S F hsupport hsimple e v) :
    edgeGermKey S F hsupport hsimple e v ≤
      k.upper + Real.pi / 2 := by
  rw [edgeGermKey, if_pos hleft]
  simpa only [add_comm] using
    add_le_add_right
      (edgeWitness_sector S F hsupport hsimple k hsector e).1.2
      (Real.pi / 2)

/-- A backwards-oriented right-endpoint germ lies below the lower boundary
of the common sector in the lifted tangent order. -/
lemma edgeGermKey_le_lower_of_not_left
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (v : ↥S) (hleft : ¬IsLeft S F hsupport hsimple e v) :
    edgeGermKey S F hsupport hsimple e v ≤ k.lower := by
  rw [edgeGermKey, if_neg hleft,
    ← k.upper_sub_pi_div_two]
  exact sub_le_sub_right
    (edgeWitness_sector S F hsupport hsimple k hsector e).2.2 _

/-- The other endpoint-sector inequality bounds an incoming germ from
below. -/
lemma lower_sub_pi_div_two_le_edgeGermKey_of_not_left
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (v : ↥S) (hleft : ¬IsLeft S F hsupport hsimple e v) :
    k.lower - Real.pi / 2 ≤
      edgeGermKey S F hsupport hsimple e v := by
  rw [edgeGermKey, if_neg hleft]
  exact sub_le_sub_right
    (edgeWitness_sector S F hsupport hsimple k hsector e).2.1 _

/-- At every vertex all incoming germs precede all outgoing germs in the
lifted tangent order. -/
lemma edgeGermKey_lt_of_not_left_of_left
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (v : ↥S)
    (he : ¬IsLeft S F hsupport hsimple e v)
    (hf : IsLeft S F hsupport hsimple f v) :
    edgeGermKey S F hsupport hsimple e v <
      edgeGermKey S F hsupport hsimple f v :=
  (edgeGermKey_le_lower_of_not_left
      S F hsupport hsimple k hsector e v he).trans_lt <|
    k.lower_lt_upper.trans_le <|
      upper_le_edgeGermKey_of_left
        S F hsupport hsimple k hsector f v hf

omit hsector in
/-- Within the outgoing block, germ-key order is exactly radial-angle
order at the selected left endpoints. -/
lemma angleFrom_left_lt_of_edgeGermKey_lt
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (v : ↥S)
    (he : IsLeft S F hsupport hsimple e v)
    (hf : IsLeft S F hsupport hsimple f v)
    (hkey :
      edgeGermKey S F hsupport hsimple e v <
        edgeGermKey S F hsupport hsimple f v) :
    angleFrom
        (edgeWitness S F hsupport hsimple e).1.1
        (edgeWitness S F hsupport hsimple e).1.2.1 <
      angleFrom
        (edgeWitness S F hsupport hsimple f).1.1
        (edgeWitness S F hsupport hsimple f).1.2.1 := by
  simpa [edgeGermKey, he, hf] using hkey

omit hsector in
/-- Within the incoming block, germ-key order is exactly radial-angle
order at the selected right endpoints. -/
lemma angleFrom_right_lt_of_edgeGermKey_lt
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (v : ↥S)
    (he : ¬IsLeft S F hsupport hsimple e v)
    (hf : ¬IsLeft S F hsupport hsimple f v)
    (hkey :
      edgeGermKey S F hsupport hsimple e v <
        edgeGermKey S F hsupport hsimple f v) :
    angleFrom
        (edgeWitness S F hsupport hsimple e).1.1
        (edgeWitness S F hsupport hsimple e).1.2.2 <
      angleFrom
        (edgeWitness S F hsupport hsimple f).1.1
        (edgeWitness S F hsupport hsimple f).1.2.2 := by
  simpa [edgeGermKey, he, hf] using hkey

omit hsector in
private lemma originalEdge_eq_of_edgeWitness_eq
    {e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport)}
    (hw :
      edgeWitness S F hsupport hsimple e =
        edgeWitness S F hsupport hsimple f) :
    Submission.RestrictedDrawing.originalEdge S F hsupport e =
      Submission.RestrictedDrawing.originalEdge S F hsupport f := by
  have hselected :
      (⟨(Submission.RestrictedDrawing.originalEdge
          S F hsupport e).1,
        hsimple
          (Submission.RestrictedDrawing.originalEdge
            S F hsupport e).2⟩ :
          ↥(simpleArcEdgesInP P)) =
      ⟨(Submission.RestrictedDrawing.originalEdge
          S F hsupport f).1,
        hsimple
          (Submission.RestrictedDrawing.originalEdge
            S F hsupport f).2⟩ :=
    Submission.SectorCombinatorics.chosenArc_injective P hw
  have hval :
      (Submission.RestrictedDrawing.originalEdge S F hsupport e).1 =
        (Submission.RestrictedDrawing.originalEdge S F hsupport f).1 :=
    congrArg (fun x : ↥(simpleArcEdgesInP P) => x.1) hselected
  exact Subtype.ext hval

/-- In one fixed quarter-sector the lifted tangent key distinguishes all
restricted edges incident to a fixed vertex. -/
lemma edgeGermKey_injective
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (v : ↥S) (hve : v ∈ e.1.toFinset) (hvf : v ∈ f.1.toFinset)
    (hkey :
      edgeGermKey S F hsupport hsimple e v =
        edgeGermKey S F hsupport hsimple f v) :
    e = f := by
  classical
  by_cases he : IsLeft S F hsupport hsimple e v
  · by_cases hf : IsLeft S F hsupport hsimple f v
    · have hangle :
          angleFrom
              (edgeWitness S F hsupport hsimple e).1.1
              (edgeWitness S F hsupport hsimple e).1.2.1 =
            angleFrom
              (edgeWitness S F hsupport hsimple f).1.1
              (edgeWitness S F hsupport hsimple f).1.2.1 := by
        simpa [edgeGermKey, he, hf] using hkey
      have hleft :
          (edgeWitness S F hsupport hsimple e).1.2.1 =
            (edgeWitness S F hsupport hsimple f).1.2.1 :=
        he.symm.trans hf
      have hcenter :
          (edgeWitness S F hsupport hsimple e).1.1 =
            (edgeWitness S F hsupport hsimple f).1.1 := by
        apply center_eq_of_unit_dist_of_angleFrom_eq
          (x := (edgeWitness S F hsupport hsimple e).1.2.1)
        · exact
            (Finset.mem_filter.1
              (arcWitness_left_mem_neighbors P
                (edgeWitness S F hsupport hsimple e).2)).2.2
        · simpa [hleft] using
            (Finset.mem_filter.1
              (arcWitness_left_mem_neighbors P
                (edgeWitness S F hsupport hsimple f).2)).2.2
        · simpa [hleft] using hangle
      have hw :
          edgeWitness S F hsupport hsimple e =
            edgeWitness S F hsupport hsimple f :=
        Subtype.ext <|
          arcWitness_eq_of_center_eq_of_left_eq P
            (edgeWitness S F hsupport hsimple e).2
            (edgeWitness S F hsupport hsimple f).2
            hcenter hleft
      apply Equiv.injective
        (Submission.PlanarSparsity.restrictEdgeEquiv
          S F hsupport).symm
      exact originalEdge_eq_of_edgeWitness_eq
        S F hsupport hsimple hw
    · have hleftSector :=
        (edgeWitness_sector
          S F hsupport hsimple k hsector e).1
      have hrightSector :=
        (edgeWitness_sector
          S F hsupport hsimple k hsector f).2
      have hseparation :=
        k.sub_lt_pi_of_contains hleftSector hrightSector
      have heq :
          angleFrom
                (edgeWitness S F hsupport hsimple f).1.1
                (edgeWitness S F hsupport hsimple f).1.2.2 -
              angleFrom
                (edgeWitness S F hsupport hsimple e).1.1
                (edgeWitness S F hsupport hsimple e).1.2.1 =
            Real.pi := by
        dsimp [edgeGermKey] at hkey
        rw [if_pos he, if_neg hf] at hkey
        linarith
      linarith
  · by_cases hf : IsLeft S F hsupport hsimple f v
    · have hrightSector :=
        (edgeWitness_sector
          S F hsupport hsimple k hsector e).2
      have hleftSector :=
        (edgeWitness_sector
          S F hsupport hsimple k hsector f).1
      have hseparation :=
        k.sub_lt_pi_of_contains hleftSector hrightSector
      have heq :
          angleFrom
                (edgeWitness S F hsupport hsimple e).1.1
                (edgeWitness S F hsupport hsimple e).1.2.2 -
              angleFrom
                (edgeWitness S F hsupport hsimple f).1.1
                (edgeWitness S F hsupport hsimple f).1.2.1 =
            Real.pi := by
        dsimp [edgeGermKey] at hkey
        rw [if_neg he, if_pos hf] at hkey
        linarith
      linarith
    · have heright :=
        edgeWitness_right_of_not_left
          S F hsupport hsimple e v hve he
      have hfright :=
        edgeWitness_right_of_not_left
          S F hsupport hsimple f v hvf hf
      have hangle :
          angleFrom
              (edgeWitness S F hsupport hsimple e).1.1
              (edgeWitness S F hsupport hsimple e).1.2.2 =
            angleFrom
              (edgeWitness S F hsupport hsimple f).1.1
              (edgeWitness S F hsupport hsimple f).1.2.2 := by
        simpa [edgeGermKey, he, hf] using hkey
      have hright :
          (edgeWitness S F hsupport hsimple e).1.2.2 =
            (edgeWitness S F hsupport hsimple f).1.2.2 :=
        heright.symm.trans hfright
      have hcenter :
          (edgeWitness S F hsupport hsimple e).1.1 =
            (edgeWitness S F hsupport hsimple f).1.1 := by
        apply center_eq_of_unit_dist_of_angleFrom_eq
          (x := (edgeWitness S F hsupport hsimple e).1.2.2)
        · exact
            (Finset.mem_filter.1
              (arcWitness_right_mem_neighbors P
                (edgeWitness S F hsupport hsimple e).2)).2.2
        · simpa [hright] using
            (Finset.mem_filter.1
              (arcWitness_right_mem_neighbors P
                (edgeWitness S F hsupport hsimple f).2)).2.2
        · simpa [hright] using hangle
      have hw :
          edgeWitness S F hsupport hsimple e =
            edgeWitness S F hsupport hsimple f :=
        Subtype.ext <|
          arcWitness_eq_of_center_eq_of_right_eq P
            (edgeWitness S F hsupport hsimple e).2
            (edgeWitness S F hsupport hsimple f).2
            hcenter hright
      apply Equiv.injective
        (Submission.PlanarSparsity.restrictEdgeEquiv
          S F hsupport).symm
      exact originalEdge_eq_of_edgeWitness_eq
        S F hsupport hsimple hw

section Forest

variable
  (T : Submission.SpanningForest.Selection ↥S
    (Submission.PlanarSparsity.restrictedEdges S F hsupport))

omit hsector in
private lemma dart_fst_mem_edge (d : T.graph.Dart) :
    d.fst ∈
      (Submission.RestrictedDrawing.dartRestrictedEdge
        S F hsupport T d).1.toFinset := by
  simp [Submission.RestrictedDrawing.dartRestrictedEdge,
    SimpleGraph.Dart.edge, - SimpleGraph.Dart.sym2Mk_fst_snd]

/-- The tangent key of an oriented forest dart. -/
noncomputable def dartGermKey (d : T.graph.Dart) : ℝ :=
  edgeGermKey S F hsupport hsimple
    (Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T d) d.fst

lemma dartGermKey_injective_on_star
    (d e : T.graph.Dart) (hfst : d.fst = e.fst)
    (hkey :
      dartGermKey S F hsupport hsimple T d =
        dartGermKey S F hsupport hsimple T e) :
    d = e := by
  have hedge :
      Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d =
        Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T e := by
    apply edgeGermKey_injective
      S F hsupport hsimple k hsector _ _ d.fst
      (dart_fst_mem_edge S F hsupport T d)
    · simpa [hfst] using dart_fst_mem_edge S F hsupport T e
    · simpa [dartGermKey, hfst] using hkey
  have hdartEdge : d.edge = e.edge :=
    congrArg Subtype.val hedge
  rcases (SimpleGraph.dart_edge_eq_iff d e).1 hdartEdge with hde | hde
  · exact hde
  · exfalso
    apply e.snd_ne_fst
    calc
      e.snd = d.fst := by simp [hde]
      _ = e.fst := hfst

/-- The geometric rotation system on the selected spanning forest. -/
noncomputable def rotationSystem :
    Submission.ForestRotation.RotationSystem T.graph :=
  Submission.OrderedRotation.system T.graph
    (dartGermKey S F hsupport hsimple T)
    (dartGermKey_injective_on_star
      S F hsupport hsimple k hsector T)

/-- No outgoing forest germ lies strictly between a dart and its cyclic
successor in the geometric rotation. -/
lemma not_dartGermKey_mem_Ioo_rotation
    (d z : T.graph.Dart) (hz : z.fst = d.fst) :
    ¬(dartGermKey S F hsupport hsimple T z ∈
      Set.Ioo
        (dartGermKey S F hsupport hsimple T d)
        (dartGermKey S F hsupport hsimple T
          ((rotationSystem
            S F hsupport hsimple k hsector T).rotation d))) := by
  let key := dartGermKey S F hsupport hsimple T
  let x : T.graph.neighborSet d.fst :=
    ⟨d.snd, d.adj⟩
  let y : T.graph.neighborSet d.fst :=
    ⟨z.snd, by simpa [hz] using z.adj⟩
  let keyInj :=
    dartGermKey_injective_on_star
      S F hsupport hsimple k hsector T
  letI : LinearOrder (T.graph.neighborSet d.fst) :=
    Submission.OrderedRotation.neighborOrder
      T.graph key keyInj d.fst
  have hlt (a b : T.graph.neighborSet d.fst) :
      @LT.lt _ (Submission.OrderedRotation.neighborOrder T.graph key keyInj d.fst).toLT a b ↔
        key ⟨(d.fst, a.1), a.2⟩ <
          key ⟨(d.fst, b.1), b.2⟩ :=
    Iff.rfl
  have hnone :=
    Submission.OrderedRotation.not_mem_Ioo_localRotation
      T.graph key keyInj d.fst x y
  simp only [Set.mem_Ioo, hlt] at hnone
  have hdartX :
      (⟨(d.fst, x.1), x.2⟩ : T.graph.Dart) = d := by
    apply SimpleGraph.Dart.ext
    simp [x]
  have hdartY :
      (⟨(d.fst, y.1), y.2⟩ : T.graph.Dart) = z := by
    apply SimpleGraph.Dart.ext
    apply Prod.ext
    · exact hz.symm
    · rfl
  let xrot :=
    Submission.OrderedRotation.localRotation
      T.graph key keyInj d.fst x
  have hrot :
      (⟨(d.fst, xrot.1), xrot.2⟩ : T.graph.Dart) =
        (rotationSystem
          S F hsupport hsimple k hsector T).rotation d := by
    apply SimpleGraph.Dart.ext
    rfl
  rw [hdartX, hdartY, hrot] at hnone
  exact hnone

/-- The geometric rotation either advances strictly in tangent-key order,
or wraps from the greatest outgoing germ at a vertex to the least one. -/
lemma dartGermKey_rotation_order_spec
    (d : T.graph.Dart) :
    let R :=
      rotationSystem S F hsupport hsimple k hsector T
    dartGermKey S F hsupport hsimple T d <
          dartGermKey S F hsupport hsimple T (R.rotation d) ∨
      ((∀ z : T.graph.Dart, z.fst = d.fst →
          dartGermKey S F hsupport hsimple T z ≤
            dartGermKey S F hsupport hsimple T d) ∧
        ∀ z : T.graph.Dart, z.fst = d.fst →
          dartGermKey S F hsupport hsimple T (R.rotation d) ≤
            dartGermKey S F hsupport hsimple T z) := by
  dsimp only
  let key := dartGermKey S F hsupport hsimple T
  let x : T.graph.neighborSet d.fst :=
    ⟨d.snd, d.adj⟩
  let keyInj :=
    dartGermKey_injective_on_star
      S F hsupport hsimple k hsector T
  letI : LinearOrder (T.graph.neighborSet d.fst) :=
    Submission.OrderedRotation.neighborOrder
      T.graph key keyInj d.fst
  have hlt (a b : T.graph.neighborSet d.fst) :
      @LT.lt _ (Submission.OrderedRotation.neighborOrder T.graph key keyInj d.fst).toLT a b ↔
        key ⟨(d.fst, a.1), a.2⟩ <
          key ⟨(d.fst, b.1), b.2⟩ :=
    Iff.rfl
  have hle (a b : T.graph.neighborSet d.fst) :
      @LE.le _ (Submission.OrderedRotation.neighborOrder T.graph key keyInj d.fst).toLE a b ↔
        key ⟨(d.fst, a.1), a.2⟩ ≤
          key ⟨(d.fst, b.1), b.2⟩ :=
    Iff.rfl
  have hspec :=
    Submission.OrderedRotation.localRotation_order_spec
      T.graph key keyInj d.fst x
  have hdartX :
      (⟨(d.fst, x.1), x.2⟩ : T.graph.Dart) = d := by
    apply SimpleGraph.Dart.ext
    simp [x]
  let xrot :=
    Submission.OrderedRotation.localRotation
      T.graph key keyInj d.fst x
  have hrot :
      (⟨(d.fst, xrot.1), xrot.2⟩ : T.graph.Dart) =
        (rotationSystem
          S F hsupport hsimple k hsector T).rotation d := by
    apply SimpleGraph.Dart.ext
    rfl
  rcases hspec with hadvance | hwrap
  · left
    rw [hlt] at hadvance
    rw [hdartX, hrot] at hadvance
    exact hadvance
  · right
    constructor
    · intro z hz
      let y : T.graph.neighborSet d.fst :=
        ⟨z.snd, by simpa [hz] using z.adj⟩
      have hy := hwrap.1 y
      rw [hle] at hy
      have hdartY :
          (⟨(d.fst, y.1), y.2⟩ : T.graph.Dart) = z := by
        apply SimpleGraph.Dart.ext
        apply Prod.ext
        · exact hz.symm
        · rfl
      rw [hdartY, hdartX] at hy
      exact hy
    · intro z hz
      let y : T.graph.neighborSet d.fst :=
        ⟨z.snd, by simpa [hz] using z.adj⟩
      have hy := hwrap.2 y
      rw [hle] at hy
      have hdartY :
          (⟨(d.fst, y.1), y.2⟩ : T.graph.Dart) = z := by
        apply SimpleGraph.Dart.ext
        apply Prod.ext
        · exact hz.symm
        · rfl
      rw [hrot, hdartY] at hy
      exact hy

/-- For two ordered marked germs in one star, the half-open key interval
after a dart agrees with the corresponding interval before its cyclic
successor. -/
lemma dartGermKey_mem_Ico_iff_rotation_mem_Ioc
    (d a b : T.graph.Dart)
    (ha : a.fst = d.fst) (hb : b.fst = d.fst) :
    let R :=
      rotationSystem S F hsupport hsimple k hsector T
    (dartGermKey S F hsupport hsimple T d ∈
          Set.Ico
            (dartGermKey S F hsupport hsimple T a)
            (dartGermKey S F hsupport hsimple T b) ↔
      dartGermKey S F hsupport hsimple T (R.rotation d) ∈
          Set.Ioc
            (dartGermKey S F hsupport hsimple T a)
            (dartGermKey S F hsupport hsimple T b)) := by
  dsimp only
  let R :=
    rotationSystem S F hsupport hsimple k hsector T
  have hnoneA :
      ¬(dartGermKey S F hsupport hsimple T a ∈
        Set.Ioo
          (dartGermKey S F hsupport hsimple T d)
          (dartGermKey S F hsupport hsimple T (R.rotation d))) := by
    simpa [R] using
      not_dartGermKey_mem_Ioo_rotation
        S F hsupport hsimple k hsector T d a ha
  have hnoneB :
      ¬(dartGermKey S F hsupport hsimple T b ∈
        Set.Ioo
          (dartGermKey S F hsupport hsimple T d)
          (dartGermKey S F hsupport hsimple T (R.rotation d))) := by
    simpa [R] using
      not_dartGermKey_mem_Ioo_rotation
        S F hsupport hsimple k hsector T d b hb
  rcases
      dartGermKey_rotation_order_spec
        S F hsupport hsimple k hsector T d with
    hadvance | hwrap
  · constructor
    · rintro ⟨had, hdb⟩
      constructor
      · exact had.trans_lt hadvance
      · apply le_of_not_gt
        intro hbr
        exact hnoneB ⟨hdb, hbr⟩
    · rintro ⟨har, hrb⟩
      constructor
      · apply le_of_not_gt
        intro hda
        exact hnoneA ⟨hda, har⟩
      · exact hadvance.trans_le hrb
  · have hbd :
        dartGermKey S F hsupport hsimple T b ≤
          dartGermKey S F hsupport hsimple T d :=
      hwrap.1 b hb
    have hra :
        dartGermKey S F hsupport hsimple T (R.rotation d) ≤
          dartGermKey S F hsupport hsimple T a :=
      hwrap.2 a ha
    constructor
    · intro hd
      exact False.elim ((not_lt_of_ge hbd) hd.2)
    · intro hr
      exact False.elim ((not_lt_of_ge hra) hr.1)

end Forest

end Submission.SectorRotation
