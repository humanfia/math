import Submission.Helpers
import Submission.JordanTransport

namespace Submission.CircleArcs

open LeanEval.Combinatorics
open scoped Classical Finset

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {α β : Type*}

/-- The points of `P` lying on the unit circle with centre `c`. -/
noncomputable def unitNeighbors (P : Finset Plane) (c : Plane) : Finset Plane :=
  P.filter fun p => p ≠ c ∧ dist p c = 1

/-- The principal argument of the unit direction from `c` to `p`.
It is defined for every pair of points, although it is only used when
`dist p c = 1`. -/
noncomputable def angleFrom (c p : Plane) : ℝ :=
  Complex.arg (Submission.Transport.planeEquiv (p - c))

lemma angleFrom_injectiveOn_unitCircle (c : Plane) :
    Set.InjOn (angleFrom c) {p | dist p c = 1} := by
  intro p hp q hq hpq
  let zp : Circle :=
    ⟨Submission.Transport.planeEquiv (p - c), by
      apply mem_sphere_zero_iff_norm.2
      rw [LinearIsometryEquiv.norm_map, ← dist_eq_norm]
      exact hp⟩
  let zq : Circle :=
    ⟨Submission.Transport.planeEquiv (q - c), by
      apply mem_sphere_zero_iff_norm.2
      rw [LinearIsometryEquiv.norm_map, ← dist_eq_norm]
      exact hq⟩
  have hz : zp = zq := Circle.injective_arg hpq
  have hsub : p - c = q - c := by
    apply Submission.Transport.planeEquiv.injective
    exact congrArg Subtype.val hz
  exact sub_left_injective hsub

lemma angleFrom_injectiveOn_neighbors (P : Finset Plane) (c : Plane) :
    Set.InjOn (angleFrom c) (unitNeighbors P c : Set Plane) := by
  intro p hp q hq h
  exact angleFrom_injectiveOn_unitCircle c
    ((Finset.mem_filter.1 hp).2.2)
    ((Finset.mem_filter.1 hq).2.2) h

/-- Consecutive pairs in a list.  The final point is deliberately not joined
back to the first one; thus the resulting arcs form a path rather than a
cycle and there are exactly `length - 1` of them. -/
def adjacentPairs [DecidableEq α] : List α → Finset (α × α)
  | [] => ∅
  | [_] => ∅
  | a :: b :: l => insert (a, b) (adjacentPairs (b :: l))

lemma adjacentPairs_fst_mem [DecidableEq α] {l : List α} {a b : α}
    (h : (a, b) ∈ adjacentPairs l) : a ∈ l := by
  induction l generalizing a b with
  | nil => simp [adjacentPairs] at h
  | cons x l ih =>
      cases l with
      | nil => simp [adjacentPairs] at h
      | cons y l =>
          simp only [adjacentPairs, Finset.mem_insert] at h
          rcases h with h | h
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
            simp
          · exact List.mem_cons_of_mem x (ih h)

lemma adjacentPairs_snd_mem [DecidableEq α] {l : List α} {a b : α}
    (h : (a, b) ∈ adjacentPairs l) : b ∈ l := by
  induction l generalizing a b with
  | nil => simp [adjacentPairs] at h
  | cons x l ih =>
      cases l with
      | nil => simp [adjacentPairs] at h
      | cons y l =>
          simp only [adjacentPairs, Finset.mem_insert] at h
          rcases h with h | h
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
            simp
          · exact List.mem_cons_of_mem x (ih h)

lemma adjacentPairs_snd_mem_tail [DecidableEq α] {x : α} {l : List α}
    {a b : α} (h : (a, b) ∈ adjacentPairs (x :: l)) :
    b ∈ l := by
  cases l with
  | nil =>
      simp [adjacentPairs] at h
  | cons y l =>
      simp only [adjacentPairs, Finset.mem_insert] at h
      rcases h with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact List.mem_cons_self
      · exact adjacentPairs_snd_mem h

lemma adjacentPairs_ne [DecidableEq α] {l : List α} (hl : l.Nodup)
    {a b : α} (h : (a, b) ∈ adjacentPairs l) : a ≠ b := by
  induction l generalizing a b with
  | nil => simp [adjacentPairs] at h
  | cons x l ih =>
      cases l with
      | nil => simp [adjacentPairs] at h
      | cons y l =>
          have hxy : x ≠ y := by
            exact fun hxy => (List.nodup_cons.1 hl).1 (hxy ▸ List.mem_cons_self)
          have htail : (y :: l).Nodup := (List.nodup_cons.1 hl).2
          simp only [adjacentPairs, Finset.mem_insert] at h
          rcases h with h | h
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
            exact hxy
          · exact ih htail h

lemma adjacentPairs_eq_of_fst_eq [DecidableEq α] {l : List α}
    (hl : l.Nodup) {a b c d : α}
    (hab : (a, b) ∈ adjacentPairs l)
    (hcd : (c, d) ∈ adjacentPairs l) (hac : a = c) :
    (a, b) = (c, d) := by
  induction l generalizing a b c d with
  | nil =>
      simp [adjacentPairs] at hab
  | cons x l ih =>
      cases l with
      | nil =>
          simp [adjacentPairs] at hab
      | cons y l =>
          have htail : (y :: l).Nodup := (List.nodup_cons.1 hl).2
          have hxNot : x ∉ y :: l := (List.nodup_cons.1 hl).1
          simp only [adjacentPairs, Finset.mem_insert] at hab hcd
          rcases hab with hab | hab <;> rcases hcd with hcd | hcd
          · exact hab.trans hcd.symm
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
            exfalso
            apply hxNot
            rw [hac]
            exact adjacentPairs_fst_mem hcd
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcd
            exfalso
            apply hxNot
            rw [← hac]
            exact adjacentPairs_fst_mem hab
          · exact ih htail hab hcd hac

lemma adjacentPairs_eq_of_snd_eq [DecidableEq α] {l : List α}
    (hl : l.Nodup) {a b c d : α}
    (hab : (a, b) ∈ adjacentPairs l)
    (hcd : (c, d) ∈ adjacentPairs l) (hbd : b = d) :
    (a, b) = (c, d) := by
  induction l generalizing a b c d with
  | nil =>
      simp [adjacentPairs] at hab
  | cons x l ih =>
      cases l with
      | nil =>
          simp [adjacentPairs] at hab
      | cons y l =>
          have htail : (y :: l).Nodup := (List.nodup_cons.1 hl).2
          have hyNot : y ∉ l := (List.nodup_cons.1 htail).1
          simp only [adjacentPairs, Finset.mem_insert] at hab hcd
          rcases hab with hab | hab <;> rcases hcd with hcd | hcd
          · exact hab.trans hcd.symm
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
            exfalso
            apply hyNot
            rw [hbd]
            exact adjacentPairs_snd_mem_tail hcd
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcd
            exfalso
            apply hyNot
            rw [← hbd]
            exact adjacentPairs_snd_mem_tail hab
          · exact ih htail hab hcd hbd

lemma adjacentPairs_rel [DecidableEq α] {r : α → α → Prop} {l : List α}
    (hl : l.Pairwise r) {a b : α} (h : (a, b) ∈ adjacentPairs l) : r a b := by
  induction l generalizing a b with
  | nil => simp [adjacentPairs] at h
  | cons x l ih =>
      cases l with
      | nil => simp [adjacentPairs] at h
      | cons y l =>
          have hhead : r x y :=
            (List.pairwise_cons.1 hl).1 y (List.mem_cons_self)
          have htail : (y :: l).Pairwise r := (List.pairwise_cons.1 hl).2
          simp only [adjacentPairs, Finset.mem_insert] at h
          rcases h with h | h
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
            exact hhead
          · exact ih htail h

lemma adjacentPairs_no_between [DecidableEq α] [LinearOrder β]
    (f : α → β) {l : List α}
    (hl : l.Pairwise fun x y => f x ≤ f y)
    {a b p : α} (hab : (a, b) ∈ adjacentPairs l) (hp : p ∈ l) :
    ¬(f a < f p ∧ f p < f b) := by
  induction l generalizing a b p with
  | nil => simp at hp
  | cons x l ih =>
      cases l with
      | nil => simp [adjacentPairs] at hab
      | cons y l =>
          have htail :
              (y :: l).Pairwise fun u v => f u ≤ f v :=
            (List.pairwise_cons.1 hl).2
          simp only [adjacentPairs, Finset.mem_insert] at hab
          rcases hab with hab | hab
          · have hpair : a = x ∧ b = y := Prod.mk.inj hab
            rcases List.mem_cons.1 hp with hpx | hp
            · intro h
              exact
                (lt_irrefl (f x)) <| by
                  simpa [hpair.1, hpx] using h.1
            · have hyp : f y ≤ f p := by
                rcases List.mem_cons.1 hp with hpy | hp
                · simp [hpy]
                · exact (List.pairwise_cons.1 htail).1 p hp
              intro h
              exact
                (not_lt_of_ge hyp) <| by
                  simpa [hpair.2] using h.2
          · rcases List.mem_cons.1 hp with hpx | hp
            · have haTail : a ∈ y :: l := adjacentPairs_fst_mem hab
              have hxa : f x ≤ f a :=
                (List.pairwise_cons.1 hl).1 a haTail
              intro h
              exact
                (not_lt_of_ge hxa) <| by
                  simpa [hpx] using h.1
            · exact ih htail hab hp

lemma adjacentPairs_eq_of_common_between [DecidableEq α] [LinearOrder β]
    (f : α → β) {l : List α}
    (hl : l.Pairwise fun x y => f x ≤ f y)
    {a b c d : α}
    (hab : (a, b) ∈ adjacentPairs l)
    (hcd : (c, d) ∈ adjacentPairs l)
    {t : β} (habt : f a < t ∧ t < f b)
    (hcdt : f c < t ∧ t < f d) :
    (a, b) = (c, d) := by
  induction l generalizing a b c d t with
  | nil => simp [adjacentPairs] at hab
  | cons x l ih =>
      cases l with
      | nil => simp [adjacentPairs] at hab
      | cons y l =>
          have htail :
              (y :: l).Pairwise fun u v => f u ≤ f v :=
            (List.pairwise_cons.1 hl).2
          simp only [adjacentPairs, Finset.mem_insert] at hab hcd
          rcases hab with hab | hab <;> rcases hcd with hcd | hcd
          · exact hab.trans hcd.symm
          · have hab' : a = x ∧ b = y := Prod.mk.inj hab
            have hcTail : c ∈ y :: l := adjacentPairs_fst_mem hcd
            have hyc : f y ≤ f c := by
              rcases List.mem_cons.1 hcTail with hcy | hcTail
              · simp [hcy]
              · exact (List.pairwise_cons.1 htail).1 c hcTail
            have hcy : f c < f y :=
              hcdt.1.trans <| by simpa [hab'.2] using habt.2
            exact ((not_lt_of_ge hyc) hcy).elim
          · have hcd' : c = x ∧ d = y := Prod.mk.inj hcd
            have haTail : a ∈ y :: l := adjacentPairs_fst_mem hab
            have hya : f y ≤ f a := by
              rcases List.mem_cons.1 haTail with hay | haTail
              · simp [hay]
              · exact (List.pairwise_cons.1 htail).1 a haTail
            have hay : f a < f y :=
              habt.1.trans <| by simpa [hcd'.2] using hcdt.2
            exact ((not_lt_of_ge hya) hay).elim
          · exact ih htail hab hcd habt hcdt

/-- At most one consecutive pair of a sorted list strictly straddles a
fixed cut. -/
lemma card_filter_adjacentPairs_straddles_le_one
    [DecidableEq α] [LinearOrder β]
    (f : α → β) {l : List α}
    (hl : l.Pairwise fun x y => f x ≤ f y) (t : β) :
    #((adjacentPairs l).filter fun ab =>
        f ab.1 < t ∧ t < f ab.2) ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro ab hab cd hcd
  have hab' := Finset.mem_filter.1 hab
  have hcd' := Finset.mem_filter.1 hcd
  exact adjacentPairs_eq_of_common_between f hl
    hab'.1 hcd'.1 hab'.2 hcd'.2

lemma card_adjacentPairs [DecidableEq α] {l : List α} (hl : l.Nodup) :
    #(adjacentPairs l) = l.length - 1 := by
  induction l with
  | nil => simp [adjacentPairs]
  | cons a l ih =>
      cases l with
      | nil => simp [adjacentPairs]
      | cons b l =>
          have hab : a ∉ b :: l := (List.nodup_cons.1 hl).1
          have htail : (b :: l).Nodup := (List.nodup_cons.1 hl).2
          have hnot : (a, b) ∉ adjacentPairs (b :: l) := by
            intro hmem
            exact hab (adjacentPairs_fst_mem hmem)
          rw [adjacentPairs, Finset.card_insert_of_notMem hnot, ih htail]
          simp

/-- The order on the neighbours of `c` induced by principal argument. -/
@[reducible]
noncomputable def neighborOrder (P : Finset Plane) (c : Plane) :
    LinearOrder ↥(unitNeighbors P c) :=
  LinearOrder.lift'
    (fun p : ↥(unitNeighbors P c) => angleFrom c p)
    (fun p q h => Subtype.ext
      (angleFrom_injectiveOn_neighbors P c p.2 q.2 h))

/-- The neighbours of `c`, in increasing principal-argument order. -/
noncomputable def orderedNeighbors (P : Finset Plane) (c : Plane) : List Plane :=
  letI : LinearOrder ↥(unitNeighbors P c) := neighborOrder P c
  ((Finset.univ : Finset ↥(unitNeighbors P c)).sort
      (fun a b => @LE.le _ (neighborOrder P c).toLE a b)).map Subtype.val

lemma orderedNeighbors_nodup (P : Finset Plane) (c : Plane) :
    (orderedNeighbors P c).Nodup := by
  classical
  letI : LinearOrder ↥(unitNeighbors P c) := neighborOrder P c
  change
    (((Finset.univ : Finset ↥(unitNeighbors P c)).sort
      (fun a b => @LE.le _ (neighborOrder P c).toLE a b)).map
      Subtype.val).Nodup
  exact (Finset.sort_nodup _ _).map Subtype.val_injective

@[simp]
lemma length_orderedNeighbors (P : Finset Plane) (c : Plane) :
    (orderedNeighbors P c).length = #(unitNeighbors P c) := by
  classical
  letI : LinearOrder ↥(unitNeighbors P c) := neighborOrder P c
  change
    (((Finset.univ : Finset ↥(unitNeighbors P c)).sort
      (fun a b => @LE.le _ (neighborOrder P c).toLE a b)).map
      Subtype.val).length = #(unitNeighbors P c)
  simp

lemma mem_orderedNeighbors (P : Finset Plane) (c p : Plane) :
    p ∈ orderedNeighbors P c ↔ p ∈ unitNeighbors P c := by
  classical
  letI : LinearOrder ↥(unitNeighbors P c) := neighborOrder P c
  change
    p ∈ (((Finset.univ : Finset ↥(unitNeighbors P c)).sort
      (fun a b => @LE.le _ (neighborOrder P c).toLE a b)).map
      Subtype.val) ↔ p ∈ unitNeighbors P c
  simp

lemma orderedNeighbors_pairwise (P : Finset Plane) (c : Plane) :
    (orderedNeighbors P c).Pairwise
      (fun p q => angleFrom c p ≤ angleFrom c q) := by
  classical
  letI : LinearOrder ↥(unitNeighbors P c) := neighborOrder P c
  change
    (((Finset.univ : Finset ↥(unitNeighbors P c)).sort
      (fun a b => @LE.le _ (neighborOrder P c).toLE a b)).map
      Subtype.val).Pairwise
        (fun p q => angleFrom c p ≤ angleFrom c q)
  rw [List.pairwise_map]
  change
    ((Finset.univ : Finset ↥(unitNeighbors P c)).sort
      (fun a b => @LE.le _ (neighborOrder P c).toLE a b)).Pairwise
      (fun p q => @LE.le _ (neighborOrder P c).toLE p q)
  exact Finset.pairwise_sort _ _

/-- The consecutive unit-circle arcs associated with one centre. -/
noncomputable def centerArcs (P : Finset Plane) (c : Plane) :
    Finset (Plane × Plane) :=
  adjacentPairs (orderedNeighbors P c)

@[simp]
lemma card_centerArcs (P : Finset Plane) (c : Plane) :
    #(centerArcs P c) = #(unitNeighbors P c) - 1 := by
  simpa [centerArcs] using
    card_adjacentPairs (orderedNeighbors_nodup P c)

/-- All centre-labelled consecutive arcs. -/
noncomputable def arcWitnesses (P : Finset Plane) :
    Finset (Σ _c : Plane, Plane × Plane) :=
  P.sigma fun c => centerArcs P c

@[simp]
lemma card_arcWitnesses (P : Finset Plane) :
    #(arcWitnesses P) =
      ∑ c ∈ P, (#(unitNeighbors P c) - 1) := by
  simp [arcWitnesses]

/-- Forget the centre labelling and retain only the unordered endpoints. -/
def arcEndpoints (a : Σ _c : Plane, Plane × Plane) : Sym2 Plane :=
  s(a.2.1, a.2.2)

/-- The simple graph obtained by retaining one copy of every endpoint pair. -/
noncomputable def simpleArcEdges (P : Finset Plane) : Finset (Sym2 Plane) :=
  (arcWitnesses P).image arcEndpoints

lemma arcWitness_left_mem_neighbors (P : Finset Plane)
    {a : Σ _c : Plane, Plane × Plane} (ha : a ∈ arcWitnesses P) :
    a.2.1 ∈ unitNeighbors P a.1 := by
  have harc : a.2 ∈ centerArcs P a.1 := (Finset.mem_sigma.1 ha).2
  exact (mem_orderedNeighbors P a.1 a.2.1).1
    (adjacentPairs_fst_mem
      (show a.2 ∈ adjacentPairs (orderedNeighbors P a.1) from harc))

lemma arcWitness_right_mem_neighbors (P : Finset Plane)
    {a : Σ _c : Plane, Plane × Plane} (ha : a ∈ arcWitnesses P) :
    a.2.2 ∈ unitNeighbors P a.1 := by
  have harc : a.2 ∈ centerArcs P a.1 := (Finset.mem_sigma.1 ha).2
  exact (mem_orderedNeighbors P a.1 a.2.2).1
    (adjacentPairs_snd_mem
      (show a.2 ∈ adjacentPairs (orderedNeighbors P a.1) from harc))

lemma arcWitness_endpoints_ne (P : Finset Plane)
    {a : Σ _c : Plane, Plane × Plane} (ha : a ∈ arcWitnesses P) :
    a.2.1 ≠ a.2.2 := by
  have harc : a.2 ∈ centerArcs P a.1 := (Finset.mem_sigma.1 ha).2
  exact adjacentPairs_ne (orderedNeighbors_nodup P a.1)
    (show a.2 ∈ adjacentPairs (orderedNeighbors P a.1) from harc)

/-- Endpoints regarded as vertices of the finite type `P`. -/
noncomputable def arcEndpointsInP (P : Finset Plane)
    (a : ↥(arcWitnesses P)) : Sym2 ↥P :=
  s(⟨a.1.2.1,
      (Finset.mem_filter.1 (arcWitness_left_mem_neighbors P a.2)).1⟩,
    ⟨a.1.2.2,
      (Finset.mem_filter.1 (arcWitness_right_mem_neighbors P a.2)).1⟩)

/-- The same simple arc graph, now on its natural finite vertex type. -/
noncomputable def simpleArcEdgesInP (P : Finset Plane) : Finset (Sym2 ↥P) :=
  (arcWitnesses P).attach.image (arcEndpointsInP P)

def forgetArcEdge (P : Finset Plane) : Sym2 ↥P → Sym2 Plane :=
  Sym2.map Subtype.val

lemma forgetArcEdge_injective (P : Finset Plane) :
    Function.Injective (forgetArcEdge P) :=
  Sym2.map.injective Subtype.val_injective

@[simp]
lemma forgetArcEndpointsInP (P : Finset Plane)
    (a : ↥(arcWitnesses P)) :
    forgetArcEdge P (arcEndpointsInP P a) = arcEndpoints a.1 := rfl

lemma image_forgetArcEdge (P : Finset Plane) :
    (simpleArcEdgesInP P).image (forgetArcEdge P) = simpleArcEdges P := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨eP, heP, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 heP
    exact Finset.mem_image.2 ⟨a.1, a.2, by simp⟩
  · intro he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 he
    refine Finset.mem_image.2
      ⟨arcEndpointsInP P ⟨a, ha⟩, ?_, by simp⟩
    exact Finset.mem_image.2 ⟨⟨a, ha⟩, by simp, rfl⟩

lemma card_simpleArcEdgesInP (P : Finset Plane) :
    #(simpleArcEdgesInP P) = #(simpleArcEdges P) := by
  rw [← image_forgetArcEdge P,
    Finset.card_image_of_injective _ (forgetArcEdge_injective P)]

/-- A chosen centre-labelled representative for a simple arc edge. -/
noncomputable def chosenArc (P : Finset Plane)
    (e : ↥(simpleArcEdgesInP P)) : ↥(arcWitnesses P) :=
  (Finset.mem_image.1 e.2).choose

lemma chosenArc_mem (P : Finset Plane)
    (e : ↥(simpleArcEdgesInP P)) :
    (chosenArc P e).1 ∈ arcWitnesses P :=
  (chosenArc P e).2

lemma chosenArc_endpoints (P : Finset Plane)
    (e : ↥(simpleArcEdgesInP P)) :
    arcEndpointsInP P (chosenArc P e) = e.1 :=
  (Finset.mem_image.1 e.2).choose_spec.2

/-- The centre labelling the chosen representative of an edge. -/
noncomputable def chosenCenter (P : Finset Plane)
    (e : ↥(simpleArcEdgesInP P)) : ↥P :=
  ⟨(chosenArc P e).1.1,
    (Finset.mem_sigma.1 (chosenArc P e).2).1⟩

lemma simpleArcEdge_not_isDiag (P : Finset Plane)
    {e : Sym2 ↥P} (he : e ∈ simpleArcEdgesInP P) :
    ¬e.IsDiag := by
  let es : ↥(simpleArcEdgesInP P) := ⟨e, he⟩
  have hend : arcEndpointsInP P (chosenArc P es) = e := by
    simpa [es] using chosenArc_endpoints P es
  rw [← hend]
  simp only [arcEndpointsInP, Sym2.mk_isDiag_iff, Subtype.mk.injEq]
  exact arcWitness_endpoints_ne P (chosenArc_mem P es)

lemma arcWitness_angle_lt (P : Finset Plane)
    {a : Σ _c : Plane, Plane × Plane} (ha : a ∈ arcWitnesses P) :
    angleFrom a.1 a.2.1 < angleFrom a.1 a.2.2 := by
  have harc : a.2 ∈ centerArcs P a.1 := (Finset.mem_sigma.1 ha).2
  have hsorted :
      (orderedNeighbors P a.1).Pairwise
        (fun p q => angleFrom a.1 p ≤ angleFrom a.1 q) :=
    orderedNeighbors_pairwise P a.1
  have hle : angleFrom a.1 a.2.1 ≤ angleFrom a.1 a.2.2 :=
    adjacentPairs_rel hsorted
      (show a.2 ∈ adjacentPairs (orderedNeighbors P a.1) from harc)
  exact hle.lt_of_ne fun heq =>
    arcWitness_endpoints_ne P ha
      (angleFrom_injectiveOn_neighbors P a.1
        (arcWitness_left_mem_neighbors P ha)
        (arcWitness_right_mem_neighbors P ha) heq)

lemma arcWitness_no_neighbor_between (P : Finset Plane)
    {a : Σ _c : Plane, Plane × Plane} (ha : a ∈ arcWitnesses P)
    {p : Plane} (hp : p ∈ unitNeighbors P a.1) :
    ¬(angleFrom a.1 a.2.1 < angleFrom a.1 p ∧
      angleFrom a.1 p < angleFrom a.1 a.2.2) := by
  have harc : a.2 ∈ centerArcs P a.1 := (Finset.mem_sigma.1 ha).2
  have hpList : p ∈ orderedNeighbors P a.1 :=
    (mem_orderedNeighbors P a.1 p).2 hp
  exact adjacentPairs_no_between (angleFrom a.1)
    (orderedNeighbors_pairwise P a.1) harc hpList

/-- The closed principal-argument arc represented by a centre-labelled
witness. -/
def arcCarrier (a : Σ _c : Plane, Plane × Plane) : Set Plane :=
  {x | dist x a.1 = 1 ∧
    angleFrom a.1 x ∈ Set.Icc (angleFrom a.1 a.2.1) (angleFrom a.1 a.2.2)}

/-- The relative interior of a represented circle arc. -/
def arcInterior (a : Σ _c : Plane, Plane × Plane) : Set Plane :=
  {x | dist x a.1 = 1 ∧
    angleFrom a.1 x ∈ Set.Ioo (angleFrom a.1 a.2.1) (angleFrom a.1 a.2.2)}

lemma arcInterior_disjoint_points (P : Finset Plane)
    {a : Σ _c : Plane, Plane × Plane} (ha : a ∈ arcWitnesses P) :
    Disjoint (arcInterior a) (P : Set Plane) := by
  rw [Set.disjoint_left]
  intro p hpArc hpP
  have hpNe : p ≠ a.1 := by
    intro h
    subst p
    simpa [arcInterior] using hpArc.1
  have hpNeighbor : p ∈ unitNeighbors P a.1 :=
    Finset.mem_filter.2 ⟨hpP, hpNe, hpArc.1⟩
  exact arcWitness_no_neighbor_between P ha hpNeighbor hpArc.2

lemma arcWitness_eq_of_same_center_of_mem_interiors
    (P : Finset Plane)
    {a b : Σ _c : Plane, Plane × Plane}
    (ha : a ∈ arcWitnesses P) (hb : b ∈ arcWitnesses P)
    (hcenter : a.1 = b.1) {x : Plane}
    (hxa : x ∈ arcInterior a) (hxb : x ∈ arcInterior b) :
    a = b := by
  rcases a with ⟨ca, ⟨al, ar⟩⟩
  rcases b with ⟨cb, ⟨bl, br⟩⟩
  simp only at hcenter
  subst cb
  have haPair :
      (al, ar) ∈ adjacentPairs (orderedNeighbors P ca) :=
    (Finset.mem_sigma.1 ha).2
  have hbPair :
      (bl, br) ∈ adjacentPairs (orderedNeighbors P ca) :=
    (Finset.mem_sigma.1 hb).2
  have hpairs : (al, ar) = (bl, br) :=
    adjacentPairs_eq_of_common_between (angleFrom ca)
      (orderedNeighbors_pairwise P ca) haPair hbPair hxa.2 hxb.2
  rcases Prod.mk.inj hpairs with ⟨rfl, rfl⟩
  rfl

/-- At one centre, an oriented consecutive arc is determined by its left
endpoint. -/
lemma arcWitness_eq_of_center_eq_of_left_eq
    (P : Finset Plane) {a b : Σ _c : Plane, Plane × Plane}
    (ha : a ∈ arcWitnesses P) (hb : b ∈ arcWitnesses P)
    (hcenter : a.1 = b.1) (hleft : a.2.1 = b.2.1) :
    a = b := by
  rcases a with ⟨c, ⟨x, y⟩⟩
  rcases b with ⟨d, ⟨u, v⟩⟩
  simp only at hcenter hleft
  subst d
  subst u
  have hpairs :
      (x, y) = (x, v) :=
    adjacentPairs_eq_of_fst_eq
      (orderedNeighbors_nodup P c)
      (Finset.mem_sigma.1 ha).2
      (Finset.mem_sigma.1 hb).2 rfl
  exact Sigma.ext rfl (heq_of_eq hpairs)

/-- At one centre, an oriented consecutive arc is determined by its right
endpoint. -/
lemma arcWitness_eq_of_center_eq_of_right_eq
    (P : Finset Plane) {a b : Σ _c : Plane, Plane × Plane}
    (ha : a ∈ arcWitnesses P) (hb : b ∈ arcWitnesses P)
    (hcenter : a.1 = b.1) (hright : a.2.2 = b.2.2) :
    a = b := by
  rcases a with ⟨c, ⟨x, y⟩⟩
  rcases b with ⟨d, ⟨u, v⟩⟩
  simp only at hcenter hright
  subst d
  subst v
  have hpairs :
      (x, y) = (u, y) :=
    adjacentPairs_eq_of_snd_eq
      (orderedNeighbors_nodup P c)
      (Finset.mem_sigma.1 ha).2
      (Finset.mem_sigma.1 hb).2 rfl
  exact Sigma.ext rfl (heq_of_eq hpairs)

/-- The chosen open arc of a graph edge; it is empty outside the edge
finset. -/
noncomputable def chosenArcInterior (P : Finset Plane)
    (e : Sym2 ↥P) : Set Plane :=
  if he : e ∈ simpleArcEdgesInP P then
    arcInterior (chosenArc P ⟨e, he⟩).1
  else ∅

/-- Two simple edges have a proper crossing if their endpoint sets are
disjoint and the relative interiors of the chosen circle arcs meet. -/
noncomputable def ProperCrosses (P : Finset Plane)
    (e f : Sym2 ↥P) : Prop :=
  Disjoint e.toFinset f.toFinset ∧
    (chosenArcInterior P e ∩ chosenArcInterior P f).Nonempty

/-- Candidate centres common to two unit circles. -/
noncomputable def commonCenters (P : Finset Plane) (p q : Plane) : Finset Plane :=
  P.filter fun c => dist c p = 1 ∧ dist c q = 1

lemma card_commonCenters_le_two (P : Finset Plane) {p q : Plane} (hpq : p ≠ q) :
    #(commonCenters P p q) ≤ 2 := by
  exact Helpers.commonUnitNeighbors_card_le_two P hpq

lemma arcEndpoint_fiber_card_le_eight (P : Finset Plane)
    {a₀ : Σ _c : Plane, Plane × Plane} (ha₀ : a₀ ∈ arcWitnesses P) :
    #((arcWitnesses P).filter
        fun a => arcEndpoints a = arcEndpoints a₀) ≤ 8 := by
  classical
  let T : Finset (Plane × (Plane × Plane)) :=
    commonCenters P a₀.2.1 a₀.2.2 ×ˢ
      ({a₀.2.1, a₀.2.2} ×ˢ {a₀.2.1, a₀.2.2})
  let f : (Σ _c : Plane, Plane × Plane) → Plane × (Plane × Plane) :=
    fun a => (a.1, a.2)
  have hmaps :
      Set.MapsTo f
        (((arcWitnesses P).filter
          fun a => arcEndpoints a = arcEndpoints a₀) : Set _) T := by
    intro a ha
    have ha' := Finset.mem_filter.1 ha
    have hal := arcWitness_left_mem_neighbors P ha'.1
    have har := arcWitness_right_mem_neighbors P ha'.1
    have he := Sym2.eq_iff.1 ha'.2
    have hends :
        (a.2.1 = a₀.2.1 ∧ a.2.2 = a₀.2.2) ∨
          (a.2.1 = a₀.2.2 ∧ a.2.2 = a₀.2.1) := he
    have hcP : a.1 ∈ P := (Finset.mem_sigma.1 ha'.1).1
    have hcl : dist a.2.1 a.1 = 1 := (Finset.mem_filter.1 hal).2.2
    have hcr : dist a.2.2 a.1 = 1 := (Finset.mem_filter.1 har).2.2
    change (a.1, a.2) ∈ T
    simp only [T, Finset.mem_product]
    rcases hends with hends | hends
    · rcases hends with ⟨hal₀, har₀⟩
      refine ⟨Finset.mem_filter.2 ⟨hcP, ?_, ?_⟩, ?_, ?_⟩
      · simpa [hal₀, dist_comm] using hcl
      · simpa [har₀, dist_comm] using hcr
      · simp [hal₀]
      · simp [har₀]
    · rcases hends with ⟨hal₀, har₀⟩
      refine ⟨Finset.mem_filter.2 ⟨hcP, ?_, ?_⟩, ?_, ?_⟩
      · simpa [har₀, dist_comm] using hcr
      · simpa [hal₀, dist_comm] using hcl
      · simp [hal₀]
      · simp [har₀]
  have hinj :
      ((((arcWitnesses P).filter
        fun a => arcEndpoints a = arcEndpoints a₀) : Set _).InjOn f) := by
    intro a _ b _ hab
    rcases a with ⟨ac, ae⟩
    rcases b with ⟨bc, be⟩
    simp only [f, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl⟩
    rfl
  calc
    #((arcWitnesses P).filter
        fun a => arcEndpoints a = arcEndpoints a₀) ≤ #T :=
      Finset.card_le_card_of_injOn f hmaps hinj
    _ ≤ 8 := by
      have hc := card_commonCenters_le_two P
        (arcWitness_endpoints_ne P ha₀)
      have hp : #{a₀.2.1, a₀.2.2} ≤ 2 := Finset.card_insert_le _ _
      calc
        #T =
            #(commonCenters P a₀.2.1 a₀.2.2) *
              (#{a₀.2.1, a₀.2.2} * #{a₀.2.1, a₀.2.2}) := by
          simp [T]
        _ ≤ 2 * (2 * 2) :=
          Nat.mul_le_mul hc (Nat.mul_le_mul hp hp)
        _ = 8 := by norm_num

lemma card_arcWitnesses_le_eight_mul_card_simpleArcEdges (P : Finset Plane) :
    #(arcWitnesses P) ≤ 8 * #(simpleArcEdges P) := by
  classical
  have hmaps :
      ((arcWitnesses P : Set _) : Set _).MapsTo arcEndpoints
        (simpleArcEdges P : Set _) := by
    intro a ha
    exact Finset.mem_image.2 ⟨a, ha, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc
    (∑ e ∈ simpleArcEdges P,
        #((arcWitnesses P).filter fun a => arcEndpoints a = e))
        ≤ ∑ _e ∈ simpleArcEdges P, 8 := by
      apply Finset.sum_le_sum
      intro e he
      obtain ⟨a, ha, hae⟩ := Finset.mem_image.1 he
      subst e
      exact arcEndpoint_fiber_card_le_eight P ha
    _ = 8 * #(simpleArcEdges P) := by
      simp [mul_comm]

lemma directedUnitDist_le_card_arcWitnesses_add_card (P : Finset Plane) :
    Helpers.directedUnitDist P ≤ #(arcWitnesses P) + #P := by
  rw [Helpers.directedUnitDist_eq_sum, card_arcWitnesses]
  have hterm (c : Plane) :
      #(unitNeighbors P c) ≤ (#(unitNeighbors P c) - 1) + 1 := by
    omega
  calc
    (∑ c ∈ P, #(unitNeighbors P c))
        ≤ ∑ c ∈ P, ((#(unitNeighbors P c) - 1) + 1) :=
      Finset.sum_le_sum fun c _ => hterm c
    _ = (∑ c ∈ P, (#(unitNeighbors P c) - 1)) + #P := by
      simp [Finset.sum_add_distrib]

lemma directedUnitDist_le_eight_mul_simpleArcEdges_add_card (P : Finset Plane) :
    Helpers.directedUnitDist P ≤ 8 * #(simpleArcEdges P) + #P := by
  exact (directedUnitDist_le_card_arcWitnesses_add_card P).trans
    (Nat.add_le_add_right
      (card_arcWitnesses_le_eight_mul_card_simpleArcEdges P) #P)

lemma directedUnitDist_le_eight_mul_simpleArcEdgesInP_add_card
    (P : Finset Plane) :
    Helpers.directedUnitDist P ≤ 8 * #(simpleArcEdgesInP P) + #P := by
  rw [card_simpleArcEdgesInP]
  exact directedUnitDist_le_eight_mul_simpleArcEdges_add_card P

end Submission.CircleArcs
