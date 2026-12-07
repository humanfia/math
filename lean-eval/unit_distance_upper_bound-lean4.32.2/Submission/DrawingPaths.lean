import Submission.ArcPaths

namespace Submission.DrawingPaths

open scoped Classical
open Submission.CircleArcs

noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def oneThird : unitInterval :=
  ⟨1 / 3, by norm_num⟩

def twoThirds : unitInterval :=
  ⟨2 / 3, by norm_num⟩

/-- The closed middle third of a path. Its carrier lies in the open part
of the original path. -/
def middleThird {X : Type*} [TopologicalSpace X] {x y : X}
    (p : Path x y) : Path (p oneThird) (p twoThirds) :=
  p.subpath oneThird twoThirds

lemma range_middleThird_subset_open
    {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y) :
    Set.range (middleThird p) ⊆
      p '' {t : unitInterval | (t : ℝ) ∈ Set.Ioo 0 1} := by
  rw [middleThird, Path.range_subpath_of_le]
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨t, ?_, rfl⟩
    change (0 : ℝ) < t ∧ (t : ℝ) < 1
    constructor
    · have ht₁ : (oneThird : ℝ) ≤ (t : ℝ) := ht.1
      linarith [show (0 : ℝ) < (oneThird : ℝ) by norm_num [oneThird]]
    · have ht₂ : (t : ℝ) ≤ (twoThirds : ℝ) := ht.2
      linarith [show (twoThirds : ℝ) < 1 by norm_num [twoThirds]]
  · norm_num [oneThird, twoThirds]

section Reorientation

variable {X : Type*} {a b x y : X}

private lemma second_eq_of_sym2_eq_of_first_eq
    (h : s(a, b) = s(x, y)) (hax : a = x) : b = y := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨_, hby⟩ | ⟨hay, hbx⟩
  · exact hby
  · exact hbx.trans (hax.symm.trans hay)

private lemma swapped_eq_of_sym2_eq_of_first_ne
    (h : s(a, b) = s(x, y)) (hax : a ≠ x) :
    b = x ∧ a = y := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨hax', _⟩ | hswap
  · exact (hax hax').elim
  · exact ⟨hswap.2, hswap.1⟩

variable [TopologicalSpace X]

/-- Orient a path according to a specified orientation of its unordered
endpoint pair. -/
noncomputable def reorient (p : Path a b)
    (h : s(a, b) = s(x, y)) : Path x y :=
  if hax : a = x then
    p.cast hax.symm (second_eq_of_sym2_eq_of_first_eq h hax).symm
  else
    p.symm.cast
      (swapped_eq_of_sym2_eq_of_first_ne h hax).1.symm
      (swapped_eq_of_sym2_eq_of_first_ne h hax).2.symm

lemma range_reorient (p : Path a b)
    (h : s(a, b) = s(x, y)) :
    Set.range (reorient p h) = Set.range p := by
  classical
  by_cases hax : a = x
  · simp [reorient, hax]
  · simp [reorient, hax]

lemma injective_reorient (p : Path a b)
    (hp : Function.Injective p)
    (h : s(a, b) = s(x, y)) :
    Function.Injective (reorient p h) := by
  classical
  by_cases hax : a = x
  · simpa [reorient, hax] using hp
  · simp only [reorient, hax]
    intro u v huv
    apply unitInterval.symm_bijective.injective
    apply hp
    exact huv

lemma reorient_open_avoids (p : Path a b)
    (h : s(a, b) = s(x, y)) (S : Set X)
    (hp : ∀ t : unitInterval, (t : ℝ) ∈ Set.Ioo 0 1 → p t ∉ S)
    (t : unitInterval) (ht : (t : ℝ) ∈ Set.Ioo 0 1) :
    reorient p h t ∉ S := by
  classical
  by_cases hax : a = x
  · simpa [reorient, hax] using hp t ht
  · simp only [reorient, hax]
    apply hp (unitInterval.symm t)
    rw [unitInterval.coe_symm_eq]
    constructor <;> linarith [ht.1, ht.2]

end Reorientation

/-- Concatenating two simple arcs which meet only at their common endpoint
again gives a simple arc. -/
lemma injective_path_trans
    {X : Type*} [TopologicalSpace X] {a b c : X}
    (p : Path a b) (q : Path b c)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hinter : Set.range p ∩ Set.range q ⊆ {b}) :
    Function.Injective (p.trans q) := by
  intro u v huv
  simp only [Path.trans_apply] at huv
  split_ifs at huv with hu hv
  · apply Subtype.ext
    have harg := congrArg Subtype.val (hp huv)
    dsimp only at harg
    linarith
  · let pu : unitInterval :=
      ⟨2 * u, by
        constructor
        · linarith [u.2.1]
        · linarith⟩
    let qv : unitInterval :=
      ⟨2 * v - 1, by
        constructor
        · linarith [lt_of_not_ge hv]
        · linarith [v.2.2]⟩
    have hpb : p pu = b := by
      have hmem : p pu ∈ Set.range p ∩ Set.range q := by
        refine ⟨⟨pu, rfl⟩, ⟨qv, ?_⟩⟩
        exact huv.symm
      simpa using hinter hmem
    have hqb : q qv = b := huv.symm.trans hpb
    have hpu : pu = 1 :=
      hp (hpb.trans p.target.symm)
    have hqv : qv = 0 :=
      hq (hqb.trans q.source.symm)
    apply Subtype.ext
    have hpu' := congrArg Subtype.val hpu
    have hqv' := congrArg Subtype.val hqv
    dsimp only [pu, qv] at hpu' hqv'
    norm_num at hpu' hqv'
    have hv' : (1 / 2 : ℝ) < v := lt_of_not_ge hv
    linarith
  · let qu : unitInterval :=
      ⟨2 * u - 1, by
        constructor
        · linarith [lt_of_not_ge hu]
        · linarith [u.2.2]⟩
    let pv : unitInterval :=
      ⟨2 * v, by
        constructor
        · linarith [v.2.1]
        · linarith⟩
    have hpb : p pv = b := by
      have hmem : p pv ∈ Set.range p ∩ Set.range q := by
        refine ⟨⟨pv, rfl⟩, ⟨qu, ?_⟩⟩
        exact huv
      simpa using hinter hmem
    have hqb : q qu = b := huv.trans hpb
    have hpv : pv = 1 :=
      hp (hpb.trans p.target.symm)
    have hqu : qu = 0 :=
      hq (hqb.trans q.source.symm)
    apply Subtype.ext
    have hpv' := congrArg Subtype.val hpv
    have hqu' := congrArg Subtype.val hqu
    dsimp only [pv, qu] at hpv' hqu'
    norm_num at hpv' hqu'
    have hu' : (1 / 2 : ℝ) < u := lt_of_not_ge hu
    linarith
  · apply Subtype.ext
    have harg := congrArg Subtype.val (hq huv)
    dsimp only at harg
    linarith

section WalkPaths

variable {V X : Type*} [TopologicalSpace X] {G : SimpleGraph V}

/-- Concatenate a nonempty walk without appending a stationary path at its
terminal vertex. -/
def nonemptyWalkPath (point : V → X)
    (dartPath : ∀ d : G.Dart, Path (point d.fst) (point d.snd))
    {u v w : V} (h : G.Adj u v) :
    G.Walk v w → Path (point u) (point w)
  | .nil => dartPath ⟨(u, v), h⟩
  | .cons h' p =>
      (dartPath ⟨(u, v), h⟩).trans
        (nonemptyWalkPath point dartPath h' p)

@[simp]
lemma nonemptyWalkPath_nil (point : V → X)
    (dartPath : ∀ d : G.Dart, Path (point d.fst) (point d.snd))
    {u v : V} (h : G.Adj u v) :
    nonemptyWalkPath point dartPath h
        (SimpleGraph.Walk.nil : G.Walk v v) =
      dartPath ⟨(u, v), h⟩ :=
  rfl

@[simp]
lemma nonemptyWalkPath_cons (point : V → X)
    (dartPath : ∀ d : G.Dart, Path (point d.fst) (point d.snd))
    {u v w z : V} (h : G.Adj u v) (h' : G.Adj v w)
    (p : G.Walk w z) :
    nonemptyWalkPath point dartPath h (SimpleGraph.Walk.cons h' p) =
      (dartPath ⟨(u, v), h⟩).trans
        (nonemptyWalkPath point dartPath h' p) :=
  rfl

lemma range_nonemptyWalkPath (point : V → X)
    (dartPath : ∀ d : G.Dart, Path (point d.fst) (point d.snd))
    {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    Set.range (nonemptyWalkPath point dartPath h p) =
      ⋃ d ∈ (SimpleGraph.Walk.cons h p).darts,
        Set.range (dartPath d) := by
  induction p generalizing u with
  | nil =>
      simp [nonemptyWalkPath]
  | cons h' p ih =>
      rw [nonemptyWalkPath_cons, Path.trans_range, ih h']
      simp only [SimpleGraph.Walk.darts_cons, List.mem_cons]
      aesop

end WalkPaths

/-- The selected circular arc of a simple arc edge, oriented from the first
chosen representative of the unordered edge to the second. -/
noncomputable def edgeArcPath
    (P : Finset Plane) (e : ↥(simpleArcEdgesInP P)) :
    Path (e.1.out.1 : Plane) (e.1.out.2 : Plane) := by
  let a := chosenArc P e
  let p := Submission.ArcPaths.arcPath P a.1 a.2
  apply reorient p
  calc
    s(a.1.2.1, a.1.2.2) =
        Sym2.map (fun v : ↥P => (v : Plane))
          (arcEndpointsInP P a) := rfl
    _ = Sym2.map (fun v : ↥P => (v : Plane)) e.1 :=
      congrArg (Sym2.map fun v : ↥P => (v : Plane))
        (chosenArc_endpoints P e)
    _ = s((e.1.out.1 : Plane), (e.1.out.2 : Plane)) := by
      calc
        Sym2.map (fun v : ↥P => (v : Plane)) e.1 =
            Sym2.map (fun v : ↥P => (v : Plane))
              s(e.1.out.1, e.1.out.2) :=
          congrArg (Sym2.map fun v : ↥P => (v : Plane))
            e.1.out_eq.symm
        _ = s((e.1.out.1 : Plane), (e.1.out.2 : Plane)) :=
          Sym2.map_mk _ _ _

lemma range_edgeArcPath
    (P : Finset Plane) (e : ↥(simpleArcEdgesInP P)) :
    Set.range (edgeArcPath P e) =
      arcCarrier (chosenArc P e).1 := by
  unfold edgeArcPath
  rw [range_reorient, Submission.ArcPaths.range_arcPath]

lemma edgeArcPath_injective
    (P : Finset Plane) (e : ↥(simpleArcEdgesInP P)) :
    Function.Injective (edgeArcPath P e) := by
  unfold edgeArcPath
  apply injective_reorient
  exact Submission.ArcPaths.arcPath_injective P
    (chosenArc P e).1 (chosenArc P e).2

lemma edgeArcPath_open_avoids_points
    (P : Finset Plane) (e : ↥(simpleArcEdgesInP P))
    (t : unitInterval) (ht : (t : ℝ) ∈ Set.Ioo 0 1) :
    edgeArcPath P e t ∉ P := by
  unfold edgeArcPath
  apply reorient_open_avoids
  · intro u hu
    exact Submission.ArcPaths.arcPath_open_avoids_points
      P (chosenArc P e).1 (chosenArc P e).2 hu
  · exact ht

/-- Replacing the chosen orientation of an edge by `Sym2.out` does not
change its two geometric endpoints. -/
lemma chosenArc_endpoint_iff_out
    (P : Finset Plane) (e : ↥(simpleArcEdgesInP P)) (x : Plane) :
    (x = (chosenArc P e).1.2.1 ∨
        x = (chosenArc P e).1.2.2) ↔
      (x = (e.1.out.1 : Plane) ∨ x = (e.1.out.2 : Plane)) := by
  have hend :
      s((chosenArc P e).1.2.1, (chosenArc P e).1.2.2) =
        s((e.1.out.1 : Plane), (e.1.out.2 : Plane)) := by
    calc
      s((chosenArc P e).1.2.1, (chosenArc P e).1.2.2) =
          Sym2.map (fun v : ↥P => (v : Plane))
            (arcEndpointsInP P (chosenArc P e)) := rfl
      _ = Sym2.map (fun v : ↥P => (v : Plane)) e.1 :=
        congrArg (Sym2.map fun v : ↥P => (v : Plane))
          (chosenArc_endpoints P e)
      _ = s((e.1.out.1 : Plane), (e.1.out.2 : Plane)) := by
        calc
          Sym2.map (fun v : ↥P => (v : Plane)) e.1 =
              Sym2.map (fun v : ↥P => (v : Plane))
                s(e.1.out.1, e.1.out.2) :=
            congrArg (Sym2.map fun v : ↥P => (v : Plane))
              e.1.out_eq.symm
          _ = s((e.1.out.1 : Plane), (e.1.out.2 : Plane)) :=
            Sym2.map_mk _ _ _
  rw [Sym2.eq_iff] at hend
  rcases hend with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · simp [h₁, h₂]
  · simp [h₁, h₂, or_comm]

end

end Submission.DrawingPaths
