import ChallengeDeps

namespace Submission.Noninterlacing

open scoped Classical Finset
set_option linter.dupNamespace false

/-- An unordered chord written with its endpoints in increasing order. -/
structure Chord (α : Type*) [LT α] where
  lo : α
  hi : α
  lo_lt_hi : lo < hi
deriving DecidableEq

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- Vertices strictly between the endpoints of a chord. -/
def interior (e : Chord α) : Finset α :=
  Finset.univ.filter fun x => e.lo < x ∧ x < e.hi

@[simp]
lemma mem_interior (e : Chord α) (x : α) :
    x ∈ interior e ↔ e.lo < x ∧ x < e.hi := by
  simp [interior]

/-- Two chords cross when their four endpoints alternate. -/
def Crosses (e f : Chord α) : Prop :=
  (e.lo < f.lo ∧ f.lo < e.hi ∧ e.hi < f.hi) ∨
    (f.lo < e.lo ∧ e.lo < f.hi ∧ f.hi < e.hi)

omit [Fintype α] in
lemma crosses_symm {e f : Chord α} : Crosses e f ↔ Crosses f e := by
  simp only [Crosses]
  tauto

/-- When the corresponding lower and upper endpoints are distinct,
alternation says exactly that one endpoint of the second chord lies strictly
between the endpoints of the first. This is the separation form used by the
geometric contour argument. -/
lemma crosses_iff_one_endpoint_mem_interior
    {e f : Chord α}
    (hflo_elo : f.lo ≠ e.lo) (hfhi_ehi : f.hi ≠ e.hi) :
    Crosses e f ↔
      ((f.lo ∈ interior e ∧ f.hi ∉ interior e) ∨
        (f.lo ∉ interior e ∧ f.hi ∈ interior e)) := by
  simp only [Crosses, mem_interior]
  constructor
  · rintro (h | h)
    · refine Or.inl ⟨⟨h.1, h.2.1⟩, ?_⟩
      exact fun hfhi => (not_lt_of_ge h.2.2.le) hfhi.2
    · refine Or.inr ⟨?_, ⟨h.2.1, h.2.2⟩⟩
      exact fun hflo => (not_lt_of_ge h.1.le) hflo.1
  · rintro (h | h)
    · have hnot : ¬f.hi < e.hi := by
        intro hfhi
        exact h.2
          ⟨h.1.1.trans f.lo_lt_hi, hfhi⟩
      have hehi_fhi : e.hi < f.hi :=
        lt_of_le_of_ne (le_of_not_gt hnot) hfhi_ehi.symm
      exact Or.inl ⟨h.1.1, h.1.2, hehi_fhi⟩
    · have hnot : ¬e.lo < f.lo := by
        intro hflo
        exact h.1
          ⟨hflo, f.lo_lt_hi.trans h.2.2⟩
      have hflo_elo' : f.lo < e.lo :=
        lt_of_le_of_ne (le_of_not_gt hnot) hflo_elo
      exact Or.inr ⟨hflo_elo', h.2.1, h.2.2⟩

/-- A finite chord family has no alternating pair. -/
def Noninterlacing (E : Finset (Chord α)) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, e ≠ f → ¬Crosses e f

/-- A boundary chord joins consecutive elements of the finite order. -/
def IsBoundary (e : Chord α) : Prop :=
  interior e = ∅

lemma boundary_eq_of_lo_eq {e f : Chord α}
    (he : IsBoundary e) (hf : IsBoundary f) (hlo : e.lo = f.lo) :
    e = f := by
  have hhi : e.hi = f.hi := by
    rcases lt_trichotomy e.hi f.hi with hlt | heq | hgt
    · have : e.hi ∈ interior f := by
        rw [mem_interior, ← hlo]
        exact ⟨e.lo_lt_hi, hlt⟩
      exfalso
      have hfEmpty : interior f = ∅ := hf
      rw [hfEmpty] at this
      simp at this
    · exact heq
    · have : f.hi ∈ interior e := by
        rw [mem_interior, hlo]
        exact ⟨f.lo_lt_hi, hgt⟩
      exfalso
      have heEmpty : interior e = ∅ := he
      rw [heEmpty] at this
      simp at this
  cases e
  cases f
  simp_all

lemma boundary_eq_of_hi_eq {e f : Chord α}
    (he : IsBoundary e) (hf : IsBoundary f) (hhi : e.hi = f.hi) :
    e = f := by
  have hlo : e.lo = f.lo := by
    rcases lt_trichotomy e.lo f.lo with hlt | heq | hgt
    · have : f.lo ∈ interior e := by
        rw [mem_interior, hhi]
        exact ⟨hlt, f.lo_lt_hi⟩
      exfalso
      have heEmpty : interior e = ∅ := he
      rw [heEmpty] at this
      simp at this
    · exact heq
    · have : e.lo ∈ interior f := by
        rw [mem_interior, ← hhi]
        exact ⟨hgt, e.lo_lt_hi⟩
      exfalso
      have hfEmpty : interior f = ∅ := hf
      rw [hfEmpty] at this
      simp at this
  cases e
  cases f
  simp_all

/-- There are at most as many boundary chords as vertices. -/
lemma card_filter_isBoundary_le (E : Finset (Chord α)) :
    #(E.filter IsBoundary) ≤ Fintype.card α := by
  classical
  have hinj : Set.InjOn (fun e : Chord α => e.lo)
      (E.filter IsBoundary : Set (Chord α)) := by
    intro e he f hf hlo
    exact boundary_eq_of_lo_eq
      (Finset.mem_filter.1 he).2 (Finset.mem_filter.1 hf).2 hlo
  calc
    #(E.filter IsBoundary) =
        #((E.filter IsBoundary).image fun e : Chord α => e.lo) :=
      (Finset.card_image_iff.mpr hinj).symm
    _ ≤ #(Finset.univ : Finset α) :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card α := Finset.card_univ

/-- Incidence of a chord with a vertex. -/
def Incident (x : α) (e : Chord α) : Prop :=
  e.lo = x ∨ e.hi = x

/-- The vertices used by a chord family. -/
def support (E : Finset (Chord α)) : Finset α :=
  E.biUnion fun e => {e.lo, e.hi}

omit [Fintype α] in
lemma lo_mem_support (E : Finset (Chord α)) {e : Chord α} (he : e ∈ E) :
    e.lo ∈ support E := by
  exact Finset.mem_biUnion.2 ⟨e, he, by simp⟩

omit [Fintype α] in
lemma hi_mem_support (E : Finset (Chord α)) {e : Chord α} (he : e ∈ E) :
    e.hi ∈ support E := by
  exact Finset.mem_biUnion.2 ⟨e, he, by simp⟩

/-- Reindex a member of `E` by the finite ordered type `support E`. -/
def toSupport (E : Finset (Chord α)) (e : ↥E) :
    Chord ↥(support E) where
  lo := ⟨e.1.lo, lo_mem_support E e.2⟩
  hi := ⟨e.1.hi, hi_mem_support E e.2⟩
  lo_lt_hi := e.1.lo_lt_hi

omit [Fintype α] in
lemma toSupport_injective (E : Finset (Chord α)) :
    Function.Injective (toSupport E) := by
  intro e f hef
  apply Subtype.ext
  cases e with
  | mk e he =>
      cases f with
      | mk f hf =>
          simp only [toSupport] at hef
          have hlo : e.lo = f.lo :=
            congrArg (fun z : Chord ↥(support E) => (z.lo : α)) hef
          have hhi : e.hi = f.hi :=
            congrArg (fun z : Chord ↥(support E) => (z.hi : α)) hef
          cases e
          cases f
          simp_all

/-- The same chord family on its support type. -/
def onSupport (E : Finset (Chord α)) :
    Finset (Chord ↥(support E)) :=
  E.attach.image (toSupport E)

omit [Fintype α] in
lemma card_onSupport (E : Finset (Chord α)) :
    #(onSupport E) = #E := by
  classical
  rw [onSupport, Finset.card_image_of_injective _ (toSupport_injective E),
    Finset.card_attach]

omit [Fintype α] in
lemma noninterlacing_onSupport (E : Finset (Chord α))
    (hnc : Noninterlacing E) :
    Noninterlacing (onSupport E) := by
  classical
  intro e he f hf hef hcross
  obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.1 he
  obtain ⟨f₀, hf₀, rfl⟩ := Finset.mem_image.1 hf
  have he₀E : e₀.1 ∈ E := e₀.2
  have hf₀E : f₀.1 ∈ E := f₀.2
  have he₀f₀ : e₀.1 ≠ f₀.1 := by
    intro h
    apply hef
    exact congrArg (toSupport E) (Subtype.ext h)
  apply hnc e₀.1 he₀E f₀.1 hf₀E he₀f₀
  rcases hcross with hcross | hcross
  · exact Or.inl hcross
  · exact Or.inr hcross

/-- At a fixed vertex there are at most two boundary chords. -/
lemma card_boundary_incident_le_two (E : Finset (Chord α)) (x : α) :
    #(E.filter fun e => IsBoundary e ∧ Incident x e) ≤ 2 := by
  classical
  let L := E.filter fun e => IsBoundary e ∧ e.lo = x
  let R := E.filter fun e => IsBoundary e ∧ e.hi = x
  have hL : #L ≤ 1 := by
    rw [Finset.card_le_one]
    intro e he f hf
    exact boundary_eq_of_lo_eq
      (Finset.mem_filter.1 he).2.1 (Finset.mem_filter.1 hf).2.1
      ((Finset.mem_filter.1 he).2.2.trans
        (Finset.mem_filter.1 hf).2.2.symm)
  have hR : #R ≤ 1 := by
    rw [Finset.card_le_one]
    intro e he f hf
    exact boundary_eq_of_hi_eq
      (Finset.mem_filter.1 he).2.1 (Finset.mem_filter.1 hf).2.1
      ((Finset.mem_filter.1 he).2.2.trans
        (Finset.mem_filter.1 hf).2.2.symm)
  have hsub :
      E.filter (fun e => IsBoundary e ∧ Incident x e) ⊆ L ∪ R := by
    intro e he
    have he' := Finset.mem_filter.1 he
    rcases he'.2.2 with hlo | hhi
    · exact Finset.mem_union_left _
        (Finset.mem_filter.2 ⟨he'.1, he'.2.1, hlo⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨he'.1, he'.2.1, hhi⟩)
  calc
    #(E.filter fun e => IsBoundary e ∧ Incident x e) ≤ #(L ∪ R) :=
      Finset.card_le_card hsub
    _ ≤ #L + #R := Finset.card_union_le L R
    _ ≤ 1 + 1 := Nat.add_le_add hL hR
    _ = 2 := by omega

/-- A nonempty noninterlacing chord family has a vertex incident to at most
two chords. -/
lemma exists_incident_degree_le_two
    (E : Finset (Chord α)) (hE : E.Nonempty) (hnc : Noninterlacing E) :
    ∃ x : α, #(E.filter (Incident x)) ≤ 2 := by
  classical
  let N := E.filter fun e => ¬IsBoundary e
  by_cases hN : N.Nonempty
  · obtain ⟨e, heN, hmin⟩ :=
      Finset.exists_min_image N (fun e => #(interior e)) hN
    have heE : e ∈ E := (Finset.mem_filter.1 heN).1
    have heInterior : (interior e).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      exact (Finset.mem_filter.1 heN).2
    obtain ⟨x, hx⟩ := heInterior
    have hxBounds : e.lo < x ∧ x < e.hi := (mem_interior e x).1 hx
    have hboundary :
        ∀ f ∈ E, Incident x f → IsBoundary f := by
      intro f hfE hfx
      by_contra hfBoundary
      have hfN : f ∈ N := Finset.mem_filter.2 ⟨hfE, hfBoundary⟩
      have hminimal : #(interior e) ≤ #(interior f) := hmin f hfN
      rcases hfx with hflo | hfhi
      · have hef : e ≠ f := by
          intro hef
          have : e.lo = x := by simpa [hef] using hflo
          exact (ne_of_lt hxBounds.1) this
        have hfUpper : f.hi ≤ e.hi := by
          by_contra h
          have hehi : e.hi < f.hi := lt_of_not_ge h
          exact (hnc e heE f hfE hef)
            (Or.inl ⟨by simpa [hflo] using hxBounds.1,
              by simpa [hflo] using hxBounds.2, hehi⟩)
        have hsub : interior f ⊆ interior e := by
          intro y hy
          rw [mem_interior] at hy ⊢
          have hxy : x < y := by simpa [hflo] using hy.1
          exact ⟨hxBounds.1.trans hxy, hy.2.trans_le hfUpper⟩
        have hxNot : x ∉ interior f := by
          rw [mem_interior, hflo]
          exact fun h => (lt_irrefl x h.1)
        have hne : interior f ≠ interior e := by
          intro h
          exact hxNot (h.symm ▸ hx)
        have hlt : #(interior f) < #(interior e) :=
          Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
        exact (Nat.not_le_of_lt hlt) hminimal
      · have hef : e ≠ f := by
          intro hef
          have : e.hi = x := by simpa [hef] using hfhi
          exact (ne_of_gt hxBounds.2) this
        have hfLower : e.lo ≤ f.lo := by
          by_contra h
          have hflo : f.lo < e.lo := lt_of_not_ge h
          exact (hnc e heE f hfE hef)
            (Or.inr ⟨hflo, by simpa [hfhi] using hxBounds.1,
              by simpa [hfhi] using hxBounds.2⟩)
        have hsub : interior f ⊆ interior e := by
          intro y hy
          rw [mem_interior] at hy ⊢
          have hyx : y < x := by simpa [hfhi] using hy.2
          exact ⟨hfLower.trans_lt hy.1, hyx.trans hxBounds.2⟩
        have hxNot : x ∉ interior f := by
          rw [mem_interior, hfhi]
          exact fun h => (lt_irrefl x h.2)
        have hne : interior f ≠ interior e := by
          intro h
          exact hxNot (h.symm ▸ hx)
        have hlt : #(interior f) < #(interior e) :=
          Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
        exact (Nat.not_le_of_lt hlt) hminimal
    refine ⟨x, ?_⟩
    apply (Finset.card_le_card ?_).trans
      (card_boundary_incident_le_two E x)
    intro f hf
    have hf' := Finset.mem_filter.1 hf
    exact Finset.mem_filter.2
      ⟨hf'.1, hboundary f hf'.1 hf'.2, hf'.2⟩
  · obtain ⟨e, heE⟩ := hE
    refine ⟨e.lo, ?_⟩
    apply (Finset.card_le_card ?_).trans
      (card_boundary_incident_le_two E e.lo)
    intro f hf
    have hf' := Finset.mem_filter.1 hf
    have hfBoundary : IsBoundary f := by
      by_contra h
      exact hN ⟨f, Finset.mem_filter.2 ⟨hf'.1, h⟩⟩
    exact Finset.mem_filter.2 ⟨hf'.1, hfBoundary, hf'.2⟩

omit [Fintype α] in
/-- The low-degree vertex can be chosen from the support of the family. -/
lemma exists_support_vertex_incident_degree_le_two
    (E : Finset (Chord α)) (hE : E.Nonempty) (hnc : Noninterlacing E) :
    ∃ x ∈ support E, #(E.filter (Incident x)) ≤ 2 := by
  classical
  have hOnSupport : (onSupport E).Nonempty := by
    apply Finset.card_pos.1
    rw [card_onSupport]
    exact Finset.card_pos.2 hE
  obtain ⟨x, hx⟩ :=
    exists_incident_degree_le_two (onSupport E) hOnSupport
      (noninterlacing_onSupport E hnc)
  let D := E.attach.filter fun e => Incident (x : α) e.1
  let D' := (onSupport E).filter (Incident x)
  have hmaps :
      ((D : Finset ↥E) : Set ↥E).MapsTo (toSupport E) (D' : Set _) := by
    intro e he
    have heD := Finset.mem_filter.1 he
    refine Finset.mem_filter.2 ⟨?_, ?_⟩
    · exact Finset.mem_image.2 ⟨e, by simp, rfl⟩
    · rcases heD.2 with hlo | hhi
      · exact Or.inl (Subtype.ext hlo)
      · exact Or.inr (Subtype.ext hhi)
  have hDle : #D ≤ #D' :=
    Finset.card_le_card_of_injOn (toSupport E) hmaps
      (toSupport_injective E).injOn
  have hcardD : #D = #(E.filter (Incident (x : α))) := by
    have himage :
        D.image (fun e : ↥E => e.1) =
          E.filter (Incident (x : α)) := by
      ext e
      simp [D, and_comm]
    calc
      #D = #(D.image fun e : ↥E => e.1) := by
        symm
        exact Finset.card_image_of_injective _ Subtype.val_injective
      _ = #(E.filter (Incident (x : α))) := by rw [himage]
  refine ⟨x, x.2, ?_⟩
  rw [← hcardD]
  exact hDle.trans hx

omit [Fintype α] in
/-- A simple noninterlacing chord family has at most twice as many edges as
vertices in its support. -/
lemma card_le_two_mul_card_support
    (E : Finset (Chord α)) (hnc : Noninterlacing E) :
    #E ≤ 2 * #(support E) := by
  classical
  let P : ℕ → Prop := fun n =>
    ∀ E : Finset (Chord α), #E = n →
      Noninterlacing E → #E ≤ 2 * #(support E)
  have hP : ∀ n, P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro E hcard hnc
        by_cases hE : E.Nonempty
        · obtain ⟨x, hxSupport, hdegree⟩ :=
            exists_support_vertex_incident_degree_le_two E hE hnc
          let D := E.filter (Incident x)
          let E' := E.filter fun e => ¬Incident x e
          have hDNonempty : D.Nonempty := by
            obtain ⟨e, heE, hxe⟩ := Finset.mem_biUnion.1 hxSupport
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
            refine ⟨e, Finset.mem_filter.2 ⟨heE, ?_⟩⟩
            rcases hxe with hxe | hxe
            · exact Or.inl hxe.symm
            · exact Or.inr hxe.symm
          have hsplit : #D + #E' = #E := by
            simpa [D, E'] using
              (Finset.card_filter_add_card_filter_not
                (s := E) (Incident x))
          have hE'lt : #E' < n := by
            have hDpos : 0 < #D := Finset.card_pos.2 hDNonempty
            omega
          have hnc' : Noninterlacing E' := by
            intro e he f hf hef
            exact hnc e (Finset.mem_filter.1 he).1
              f (Finset.mem_filter.1 hf).1 hef
          have hIH : #E' ≤ 2 * #(support E') :=
            ih (#E') hE'lt E' rfl hnc'
          have hsupport :
              support E' ⊆ support E \ {x} := by
            intro y hy
            obtain ⟨e, heE', hye⟩ := Finset.mem_biUnion.1 hy
            have he' := Finset.mem_filter.1 heE'
            have hyE : y ∈ support E :=
              Finset.mem_biUnion.2 ⟨e, he'.1, hye⟩
            have hyx : y ≠ x := by
              intro hyx
              subst y
              apply he'.2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hye
              rcases hye with hxe | hxe
              · exact Or.inl hxe.symm
              · exact Or.inr hxe.symm
            exact Finset.mem_sdiff.2 ⟨hyE, by simpa using hyx⟩
          have hsupportCard :
              #(support E') ≤ #(support E) - 1 := by
            calc
              #(support E') ≤ #(support E \ {x}) :=
                Finset.card_le_card hsupport
              _ = #((support E).erase x) := by
                rw [Finset.sdiff_singleton_eq_erase]
              _ = #(support E) - 1 :=
                Finset.card_erase_of_mem hxSupport
          have hDle : #D ≤ 2 := by
            simpa [D] using hdegree
          have hSupportPos : 0 < #(support E) :=
            Finset.card_pos.2 ⟨x, hxSupport⟩
          omega
        · have : E = ∅ := Finset.not_nonempty_iff_eq_empty.1 hE
          simp [this, support]
  exact hP #E E rfl hnc

/-- A chord is `foreign` when one of the used corners strictly between its
ends belongs to a third graph vertex.  This is the right replacement for
having a completely noninterlacing chord diagram: crossings between chords
which share a graph vertex are harmless. -/
def HasForeignInterior
    {V ι : Type*} (I : Finset ι) (vertex : α → V)
    (chord : ι → Chord α) (i : ι) : Prop :=
  ∃ x ∈ support (I.image chord),
    (chord i).lo < x ∧ x < (chord i).hi ∧
      vertex x ≠ vertex (chord i).lo ∧
      vertex x ≠ vertex (chord i).hi

/-- A chord family labelled by the edges of a simple graph.  The last field
only rules out alternating chords when their graph edges are independent;
chords carrying adjacent edges may alternate. -/
structure LabeledFamily
    (V ι : Type*) (I : Finset ι) where
  vertex : α → V
  chord : ι → Chord α
  edge : ι → Sym2 V
  edge_eq :
    ∀ i ∈ I, edge i = s(vertex (chord i).lo, vertex (chord i).hi)
  endpoint_ne :
    ∀ i ∈ I, vertex (chord i).lo ≠ vertex (chord i).hi
  edge_injective : Set.InjOn edge I
  independently_noninterlacing :
    ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      (∀ v, v ∈ edge i → v ∉ edge j) →
      ¬Crosses (chord i) (chord j)

namespace LabeledFamily

variable {V ι : Type*} {I J : Finset ι}

/-- Restrict a labelled family to a subfamily. -/
def restrict (C : LabeledFamily (α := α) V ι I)
    (J : Finset ι) (hJI : J ⊆ I) :
    LabeledFamily (α := α) V ι J where
  vertex := C.vertex
  chord := C.chord
  edge := C.edge
  edge_eq i hi := C.edge_eq i (hJI hi)
  endpoint_ne i hi := C.endpoint_ne i (hJI hi)
  edge_injective := C.edge_injective.mono hJI
  independently_noninterlacing i hi j hj hij hdisj :=
    C.independently_noninterlacing i (hJI hi) j (hJI hj) hij hdisj

/-- If `x` is strictly inside `e`, a chord incident with `x` and not
alternating with `e` has a strictly smaller open interval. -/
lemma card_interior_lt_of_incident_of_not_crosses
    {e f : Chord α} {x : α} (hx : x ∈ interior e)
    (hfx : Incident x f) (hnc : ¬Crosses e f) :
    #(interior f) < #(interior e) := by
  classical
  have hxBounds : e.lo < x ∧ x < e.hi := (mem_interior e x).1 hx
  rcases hfx with hflo | hfhi
  · have hef : e ≠ f := by
      intro hef
      have : e.lo = x := by simpa [hef] using hflo
      exact (ne_of_lt hxBounds.1) this
    have hfUpper : f.hi ≤ e.hi := by
      by_contra h
      have hehi : e.hi < f.hi := lt_of_not_ge h
      apply hnc
      exact Or.inl
        ⟨by simpa [hflo] using hxBounds.1,
          by simpa [hflo] using hxBounds.2, hehi⟩
    have hsub : interior f ⊆ interior e := by
      intro y hy
      rw [mem_interior] at hy ⊢
      have hxy : x < y := by simpa [hflo] using hy.1
      exact ⟨hxBounds.1.trans hxy, hy.2.trans_le hfUpper⟩
    have hxNot : x ∉ interior f := by
      rw [mem_interior, hflo]
      exact fun h => (lt_irrefl x h.1)
    have hne : interior f ≠ interior e := by
      intro h
      exact hxNot (h.symm ▸ hx)
    exact Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
  · have hef : e ≠ f := by
      intro hef
      have : e.hi = x := by simpa [hef] using hfhi
      exact (ne_of_gt hxBounds.2) this
    have hfLower : e.lo ≤ f.lo := by
      by_contra h
      have hflo : f.lo < e.lo := lt_of_not_ge h
      apply hnc
      exact Or.inr
        ⟨hflo, by simpa [hfhi] using hxBounds.1,
          by simpa [hfhi] using hxBounds.2⟩
    have hsub : interior f ⊆ interior e := by
      intro y hy
      rw [mem_interior] at hy ⊢
      have hyx : y < x := by simpa [hfhi] using hy.2
      exact ⟨hfLower.trans_lt hy.1, hyx.trans hxBounds.2⟩
    have hxNot : x ∉ interior f := by
      rw [mem_interior, hfhi]
      exact fun h => (lt_irrefl x h.2)
    have hne : interior f ≠ interior e := by
      intro h
      exact hxNot (h.symm ▸ hx)
    exact Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)

omit [Fintype α] in
/-- At a fixed corner there are at most two non-foreign chords.  On either
side of the corner, two such chords would have nested intervals; the inner
far endpoint then forces the two chords to carry the same simple edge. -/
lemma card_filter_not_hasForeignInterior_and_incident_le_two
    (C : LabeledFamily (α := α) V ι I) (x : α) :
    #(I.filter fun i =>
        ¬HasForeignInterior I C.vertex C.chord i ∧
          Incident x (C.chord i)) ≤ 2 := by
  classical
  let R := I.filter fun i =>
    ¬HasForeignInterior I C.vertex C.chord i ∧ (C.chord i).lo = x
  let L := I.filter fun i =>
    ¬HasForeignInterior I C.vertex C.chord i ∧ (C.chord i).hi = x
  have hR : #R ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    have hi' := Finset.mem_filter.1 hi
    have hj' := Finset.mem_filter.1 hj
    have hiI : i ∈ I := hi'.1
    have hjI : j ∈ I := hj'.1
    have hiBad := hi'.2.1
    have hjBad := hj'.2.1
    have hiLo := hi'.2.2
    have hjLo := hj'.2.2
    rcases lt_trichotomy (C.chord i).hi (C.chord j).hi with hlt | heq | hgt
    · have hySupport :
          (C.chord i).hi ∈ support (I.image C.chord) := by
        apply hi_mem_support
        exact Finset.mem_image.2 ⟨i, hiI, rfl⟩
      have hyLabels :
          C.vertex (C.chord i).hi = C.vertex (C.chord j).lo ∨
            C.vertex (C.chord i).hi = C.vertex (C.chord j).hi := by
        by_contra h
        rw [not_or] at h
        apply hjBad
        exact ⟨(C.chord i).hi, hySupport,
          by simpa [hiLo, hjLo] using (C.chord i).lo_lt_hi,
          hlt, h.1, h.2⟩
      have hne :
          C.vertex (C.chord i).hi ≠ C.vertex (C.chord j).lo := by
        intro h
        apply C.endpoint_ne i hiI
        calc
          C.vertex (C.chord i).lo =
              C.vertex (C.chord j).lo := by rw [hiLo, hjLo]
          _ = C.vertex (C.chord i).hi := h.symm
      have hlabels :
          C.vertex (C.chord i).hi = C.vertex (C.chord j).hi :=
        hyLabels.resolve_left hne
      apply C.edge_injective hiI hjI
      rw [C.edge_eq i hiI, C.edge_eq j hjI, hiLo, hjLo, hlabels]
    · apply C.edge_injective hiI hjI
      rw [C.edge_eq i hiI, C.edge_eq j hjI, hiLo, hjLo, heq]
    · have hySupport :
          (C.chord j).hi ∈ support (I.image C.chord) := by
        apply hi_mem_support
        exact Finset.mem_image.2 ⟨j, hjI, rfl⟩
      have hyLabels :
          C.vertex (C.chord j).hi = C.vertex (C.chord i).lo ∨
            C.vertex (C.chord j).hi = C.vertex (C.chord i).hi := by
        by_contra h
        rw [not_or] at h
        apply hiBad
        exact ⟨(C.chord j).hi, hySupport,
          by simpa [hiLo, hjLo] using (C.chord j).lo_lt_hi,
          hgt, h.1, h.2⟩
      have hne :
          C.vertex (C.chord j).hi ≠ C.vertex (C.chord i).lo := by
        intro h
        apply C.endpoint_ne j hjI
        calc
          C.vertex (C.chord j).lo =
              C.vertex (C.chord i).lo := by rw [hiLo, hjLo]
          _ = C.vertex (C.chord j).hi := h.symm
      have hlabels :
          C.vertex (C.chord j).hi = C.vertex (C.chord i).hi :=
        hyLabels.resolve_left hne
      apply C.edge_injective hiI hjI
      rw [C.edge_eq i hiI, C.edge_eq j hjI, hiLo, hjLo, hlabels]
  have hL : #L ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    have hi' := Finset.mem_filter.1 hi
    have hj' := Finset.mem_filter.1 hj
    have hiI : i ∈ I := hi'.1
    have hjI : j ∈ I := hj'.1
    have hiBad := hi'.2.1
    have hjBad := hj'.2.1
    have hiHi := hi'.2.2
    have hjHi := hj'.2.2
    rcases lt_trichotomy (C.chord i).lo (C.chord j).lo with hlt | heq | hgt
    · have hySupport :
          (C.chord j).lo ∈ support (I.image C.chord) := by
        apply lo_mem_support
        exact Finset.mem_image.2 ⟨j, hjI, rfl⟩
      have hyLabels :
          C.vertex (C.chord j).lo = C.vertex (C.chord i).lo ∨
            C.vertex (C.chord j).lo = C.vertex (C.chord i).hi := by
        by_contra h
        rw [not_or] at h
        apply hiBad
        exact ⟨(C.chord j).lo, hySupport, hlt,
          by simpa [hiHi, hjHi] using (C.chord j).lo_lt_hi,
          h.1, h.2⟩
      have hne :
          C.vertex (C.chord j).lo ≠ C.vertex (C.chord i).hi := by
        intro h
        apply C.endpoint_ne j hjI
        calc
          C.vertex (C.chord j).lo =
              C.vertex (C.chord i).hi := h
          _ = C.vertex (C.chord j).hi := by rw [hiHi, hjHi]
      have hlabels :
          C.vertex (C.chord j).lo = C.vertex (C.chord i).lo :=
        hyLabels.resolve_right hne
      apply C.edge_injective hiI hjI
      rw [C.edge_eq i hiI, C.edge_eq j hjI, hiHi, hjHi, hlabels]
    · apply C.edge_injective hiI hjI
      rw [C.edge_eq i hiI, C.edge_eq j hjI, hiHi, hjHi, heq]
    · have hySupport :
          (C.chord i).lo ∈ support (I.image C.chord) := by
        apply lo_mem_support
        exact Finset.mem_image.2 ⟨i, hiI, rfl⟩
      have hyLabels :
          C.vertex (C.chord i).lo = C.vertex (C.chord j).lo ∨
            C.vertex (C.chord i).lo = C.vertex (C.chord j).hi := by
        by_contra h
        rw [not_or] at h
        apply hjBad
        exact ⟨(C.chord i).lo, hySupport, hgt,
          by simpa [hiHi, hjHi] using (C.chord i).lo_lt_hi,
          h.1, h.2⟩
      have hne :
          C.vertex (C.chord i).lo ≠ C.vertex (C.chord j).hi := by
        intro h
        apply C.endpoint_ne i hiI
        calc
          C.vertex (C.chord i).lo =
              C.vertex (C.chord j).hi := h
          _ = C.vertex (C.chord i).hi := by rw [hiHi, hjHi]
      have hlabels :
          C.vertex (C.chord i).lo = C.vertex (C.chord j).lo :=
        hyLabels.resolve_right hne
      apply C.edge_injective hiI hjI
      rw [C.edge_eq i hiI, C.edge_eq j hjI, hiHi, hjHi, hlabels]
  have hsub :
      I.filter (fun i =>
          ¬HasForeignInterior I C.vertex C.chord i ∧
            Incident x (C.chord i)) ⊆ R ∪ L := by
    intro i hi
    have hi' := Finset.mem_filter.1 hi
    rcases hi'.2.2 with hlo | hhi
    · exact Finset.mem_union_left _
        (Finset.mem_filter.2 ⟨hi'.1, hi'.2.1, hlo⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨hi'.1, hi'.2.1, hhi⟩)
  calc
    #(I.filter fun i =>
        ¬HasForeignInterior I C.vertex C.chord i ∧
          Incident x (C.chord i)) ≤ #(R ∪ L) :=
      Finset.card_le_card hsub
    _ ≤ #R + #L := Finset.card_union_le R L
    _ ≤ 1 + 1 := Nat.add_le_add hR hL
    _ = 2 := by omega

/-- A nonempty independently noninterlacing labelled family has a used
corner incident with at most four chords. -/
lemma exists_support_corner_incident_degree_le_four
    (C : LabeledFamily (α := α) V ι I) (hI : I.Nonempty) :
    ∃ x ∈ support (I.image C.chord),
      #(I.filter fun i => Incident x (C.chord i)) ≤ 4 := by
  classical
  let G := I.filter fun i =>
    HasForeignInterior I C.vertex C.chord i
  by_cases hG : G.Nonempty
  · obtain ⟨e, heG, hmin⟩ :=
      Finset.exists_min_image G (fun i => #(interior (C.chord i))) hG
    have heI : e ∈ I := (Finset.mem_filter.1 heG).1
    have heForeign :
        HasForeignInterior I C.vertex C.chord e :=
      (Finset.mem_filter.1 heG).2
    obtain ⟨x, hxSupport, hxLo, hxHi, hxVertexLo, hxVertexHi⟩ :=
      heForeign
    have hxInterior : x ∈ interior (C.chord e) :=
      (mem_interior (C.chord e) x).2 ⟨hxLo, hxHi⟩
    let DG := I.filter fun i =>
      HasForeignInterior I C.vertex C.chord i ∧
        Incident x (C.chord i)
    let DB := I.filter fun i =>
      ¬HasForeignInterior I C.vertex C.chord i ∧
        Incident x (C.chord i)
    let targets : Finset (Sym2 V) :=
      {s(C.vertex x, C.vertex (C.chord e).lo),
        s(C.vertex x, C.vertex (C.chord e).hi)}
    have hDGImage : DG.image C.edge ⊆ targets := by
      intro z hz
      obtain ⟨f, hfDG, rfl⟩ := Finset.mem_image.1 hz
      have hf' := Finset.mem_filter.1 hfDG
      have hfI : f ∈ I := hf'.1
      have hfForeign := hf'.2.1
      have hfIncident := hf'.2.2
      have hfG : f ∈ G :=
        Finset.mem_filter.2 ⟨hfI, hfForeign⟩
      have hef : e ≠ f := by
        intro hef
        subst f
        rcases hfIncident with hfLo | hfHi
        · exact (ne_of_lt hxLo) hfLo
        · exact (ne_of_gt hxHi) hfHi
      have hcross : Crosses (C.chord e) (C.chord f) := by
        by_contra hnc
        have hlt :=
          card_interior_lt_of_incident_of_not_crosses
            hxInterior hfIncident hnc
        exact (Nat.not_le_of_lt hlt) (hmin f hfG)
      have hshare :
          ∃ q, q ∈ C.edge e ∧ q ∈ C.edge f := by
        by_contra h
        have hdisjoint :
            ∀ q, q ∈ C.edge e → q ∉ C.edge f := by
          intro q hqe hqf
          exact h ⟨q, hqe, hqf⟩
        exact
          (C.independently_noninterlacing
            e heI f hfI hef hdisjoint) hcross
      obtain ⟨q, hqe, hqf⟩ := hshare
      rw [C.edge_eq e heI, Sym2.mem_iff] at hqe
      rw [C.edge_eq f hfI, Sym2.mem_iff] at hqf
      have hqNeX : q ≠ C.vertex x := by
        intro hqx
        rcases hqe with hqLo | hqHi
        · exact hxVertexLo (hqx.symm.trans hqLo)
        · exact hxVertexHi (hqx.symm.trans hqHi)
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hfIncident with hfLo | hfHi
      · have hqNeLo : q ≠ C.vertex (C.chord f).lo := by
          simpa [hfLo] using hqNeX
        have hqOther : q = C.vertex (C.chord f).hi :=
          hqf.resolve_left hqNeLo
        rcases hqe with hqLo | hqHi
        · exact Or.inl <| by
            rw [C.edge_eq f hfI, hfLo,
              ← hqOther, hqLo]
        · exact Or.inr <| by
            rw [C.edge_eq f hfI, hfLo,
              ← hqOther, hqHi]
      · have hqNeHi : q ≠ C.vertex (C.chord f).hi := by
          simpa [hfHi] using hqNeX
        have hqOther : q = C.vertex (C.chord f).lo :=
          hqf.resolve_right hqNeHi
        rcases hqe with hqLo | hqHi
        · exact Or.inl <| by
            calc
              C.edge f =
                  s(C.vertex (C.chord f).lo, C.vertex x) := by
                    rw [C.edge_eq f hfI, hfHi]
              _ = s(C.vertex x, C.vertex (C.chord f).lo) :=
                Sym2.eq_swap
              _ = s(C.vertex x, C.vertex (C.chord e).lo) := by
                rw [← hqOther, hqLo]
        · exact Or.inr <| by
            calc
              C.edge f =
                  s(C.vertex (C.chord f).lo, C.vertex x) := by
                    rw [C.edge_eq f hfI, hfHi]
              _ = s(C.vertex x, C.vertex (C.chord f).lo) :=
                Sym2.eq_swap
              _ = s(C.vertex x, C.vertex (C.chord e).hi) := by
                rw [← hqOther, hqHi]
    have hDG : #DG ≤ 2 := by
      have hinj : Set.InjOn C.edge (DG : Set ι) :=
        C.edge_injective.mono fun i hi =>
          (Finset.mem_filter.1 hi).1
      calc
        #DG = #(DG.image C.edge) :=
          (Finset.card_image_iff.mpr hinj).symm
        _ ≤ #targets := Finset.card_le_card hDGImage
        _ ≤ 2 := by
          dsimp only [targets]
          exact (Finset.card_insert_le _ _).trans_eq (by simp)
    have hDB : #DB ≤ 2 := by
      simpa [DB] using
        card_filter_not_hasForeignInterior_and_incident_le_two C x
    have hdegreeSubset :
        I.filter (fun i => Incident x (C.chord i)) ⊆ DG ∪ DB := by
      intro i hi
      have hi' := Finset.mem_filter.1 hi
      by_cases hforeign :
          HasForeignInterior I C.vertex C.chord i
      · exact Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨hi'.1, hforeign, hi'.2⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨hi'.1, hforeign, hi'.2⟩)
    refine ⟨x, hxSupport, ?_⟩
    calc
      #(I.filter fun i => Incident x (C.chord i)) ≤ #(DG ∪ DB) :=
        Finset.card_le_card hdegreeSubset
      _ ≤ #DG + #DB := Finset.card_union_le DG DB
      _ ≤ 2 + 2 := Nat.add_le_add hDG hDB
      _ = 4 := by omega
  · obtain ⟨e, heI⟩ := hI
    have hxSupport :
        (C.chord e).lo ∈ support (I.image C.chord) := by
      apply lo_mem_support
      exact Finset.mem_image.2 ⟨e, heI, rfl⟩
    have hsubset :
        I.filter (fun i => Incident (C.chord e).lo (C.chord i)) ⊆
          I.filter (fun i =>
            ¬HasForeignInterior I C.vertex C.chord i ∧
              Incident (C.chord e).lo (C.chord i)) := by
      intro i hi
      have hi' := Finset.mem_filter.1 hi
      have hnotForeign :
          ¬HasForeignInterior I C.vertex C.chord i := by
        intro hforeign
        exact hG ⟨i, Finset.mem_filter.2 ⟨hi'.1, hforeign⟩⟩
      exact Finset.mem_filter.2 ⟨hi'.1, hnotForeign, hi'.2⟩
    refine ⟨(C.chord e).lo, hxSupport, ?_⟩
    calc
      #(I.filter fun i => Incident (C.chord e).lo (C.chord i)) ≤
          #(I.filter fun i =>
            ¬HasForeignInterior I C.vertex C.chord i ∧
              Incident (C.chord e).lo (C.chord i)) :=
        Finset.card_le_card hsubset
      _ ≤ 2 :=
        card_filter_not_hasForeignInterior_and_incident_le_two C _
      _ ≤ 4 := by omega

/-- Independent noninterlacing is enough for a linear chord bound. -/
lemma card_le_four_mul_card_support
    (C : LabeledFamily (α := α) V ι I) :
    #I ≤ 4 * #(support (I.image C.chord)) := by
  classical
  let P : ℕ → Prop := fun n =>
    ∀ (J : Finset ι) (D : LabeledFamily (α := α) V ι J),
      #J = n → #J ≤ 4 * #(support (J.image D.chord))
  have hP : ∀ n, P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro J D hcard
        by_cases hJ : J.Nonempty
        · obtain ⟨x, hxSupport, hdegree⟩ :=
            exists_support_corner_incident_degree_le_four D hJ
          let R := J.filter fun i => Incident x (D.chord i)
          let J' := J.filter fun i => ¬Incident x (D.chord i)
          have hRNonempty : R.Nonempty := by
            obtain ⟨e, heImage, hxe⟩ :=
              Finset.mem_biUnion.1 hxSupport
            obtain ⟨i, hiJ, rfl⟩ := Finset.mem_image.1 heImage
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
            refine ⟨i, Finset.mem_filter.2 ⟨hiJ, ?_⟩⟩
            rcases hxe with hxe | hxe
            · exact Or.inl hxe.symm
            · exact Or.inr hxe.symm
          have hsplit : #R + #J' = #J := by
            simpa [R, J'] using
              (Finset.card_filter_add_card_filter_not
                (s := J) (fun i => Incident x (D.chord i)))
          have hJ'lt : #J' < n := by
            have hRpos : 0 < #R := Finset.card_pos.2 hRNonempty
            omega
          have hJ'subset : J' ⊆ J := by
            intro i hi
            exact (Finset.mem_filter.1 hi).1
          let D' := D.restrict J' hJ'subset
          have hIH :
              #J' ≤ 4 * #(support (J'.image D'.chord)) :=
            ih (#J') hJ'lt J' D' rfl
          have hsupport :
              support (J'.image D'.chord) ⊆
                support (J.image D.chord) \ {x} := by
            intro y hy
            obtain ⟨e, heImage, hye⟩ := Finset.mem_biUnion.1 hy
            obtain ⟨i, hiJ', rfl⟩ := Finset.mem_image.1 heImage
            have hi' := Finset.mem_filter.1 hiJ'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hye
            change
              y = (D.chord i).lo ∨ y = (D.chord i).hi at hye
            have hyBig : y ∈ support (J.image D.chord) := by
              apply Finset.mem_biUnion.2
              refine ⟨D.chord i,
                Finset.mem_image.2 ⟨i, hi'.1, rfl⟩, ?_⟩
              simpa only [Finset.mem_insert, Finset.mem_singleton] using hye
            have hyx : y ≠ x := by
              intro hyx
              subst y
              apply hi'.2
              rcases hye with hxe | hxe
              · exact Or.inl hxe.symm
              · exact Or.inr hxe.symm
            exact Finset.mem_sdiff.2 ⟨hyBig, by simpa using hyx⟩
          have hsupportCard :
              #(support (J'.image D'.chord)) ≤
                #(support (J.image D.chord)) - 1 := by
            calc
              #(support (J'.image D'.chord)) ≤
                  #(support (J.image D.chord) \ {x}) :=
                Finset.card_le_card hsupport
              _ = #((support (J.image D.chord)).erase x) := by
                rw [Finset.sdiff_singleton_eq_erase]
              _ = #(support (J.image D.chord)) - 1 :=
                Finset.card_erase_of_mem hxSupport
          have hR : #R ≤ 4 := by
            simpa [R] using hdegree
          have hSupportPos :
              0 < #(support (J.image D.chord)) :=
            Finset.card_pos.2 ⟨x, hxSupport⟩
          omega
        · have : J = ∅ := Finset.not_nonempty_iff_eq_empty.1 hJ
          simp [this, support]
  exact hP #I I C rfl

end LabeledFamily

/-- The finite information supplied by a spanning-forest contour.  Tree
edges are paid for directly.  Every remaining edge is represented by a
noninterlacing chord between at most two corners per original vertex. -/
structure ContourCertificate
    (V : Type*) [Fintype V] (E : Finset (Sym2 V)) where
  treeEdges : Finset (Sym2 V)
  treeEdges_subset : treeEdges ⊆ E
  card_treeEdges_le : #treeEdges ≤ Fintype.card V
  Corner : Type*
  cornerFintype : Fintype Corner
  cornerLinearOrder : LinearOrder Corner
  chord : ↥(E \ treeEdges) → Chord Corner
  chord_injective : Function.Injective chord
  card_corners_le : Fintype.card Corner ≤ 2 * Fintype.card V
  noninterlacing :
    Noninterlacing ((E \ treeEdges).attach.image chord)

namespace ContourCertificate

variable {V : Type*} [Fintype V] {E : Finset (Sym2 V)}

attribute [local instance] ContourCertificate.cornerFintype
attribute [local instance] ContourCertificate.cornerLinearOrder

/-- The non-tree chord family has the same cardinality as the non-tree edge
family. -/
lemma card_chord_family (C : ContourCertificate V E) :
    #((E \ C.treeEdges).attach.image C.chord) =
      #(E \ C.treeEdges) := by
  rw [Finset.card_image_of_injective _ C.chord_injective,
    Finset.card_attach]

/-- A contour certificate gives a coarse `5 |V|` planar edge estimate. -/
lemma card_edges_le_five_mul_card_vertices
    (C : ContourCertificate V E) :
    #E ≤ 5 * Fintype.card V := by
  let chords :=
    (E \ C.treeEdges).attach.image C.chord
  have hchords :
      #chords ≤ 2 * Fintype.card C.Corner := by
    calc
      #chords ≤ 2 * #(support chords) :=
        card_le_two_mul_card_support chords C.noninterlacing
      _ ≤ 2 * Fintype.card C.Corner := by
        gcongr
        exact Finset.card_le_univ _
  have hnonTree : #(E \ C.treeEdges) ≤ 4 * Fintype.card V := by
    rw [← C.card_chord_family]
    calc
      #chords ≤ 2 * Fintype.card C.Corner := hchords
      _ ≤ 2 * (2 * Fintype.card V) := by
        gcongr
        exact C.card_corners_le
      _ = 4 * Fintype.card V := by omega
  have hsplit :
      #(E \ C.treeEdges) + #C.treeEdges = #E :=
    Finset.card_sdiff_add_card_eq_card C.treeEdges_subset
  have htree := C.card_treeEdges_le
  omega

end ContourCertificate

/-- A contour certificate in which only chords labelled by independent graph
edges must be noninterlacing.  This is stable under all tangencies and
crossings between edges sharing a graph vertex. -/
structure IndependentContourCertificate
    (V : Type*) [Fintype V] (E : Finset (Sym2 V)) where
  treeEdges : Finset (Sym2 V)
  treeEdges_subset : treeEdges ⊆ E
  card_treeEdges_le : #treeEdges ≤ Fintype.card V
  Corner : Type*
  cornerFintype : Fintype Corner
  cornerLinearOrder : LinearOrder Corner
  vertex : Corner → V
  chord : ↥(E \ treeEdges) → Chord Corner
  chord_endpoints :
    ∀ e, (e.1 : Sym2 V) =
      s(vertex (chord e).lo, vertex (chord e).hi)
  endpoint_ne :
    ∀ e, vertex (chord e).lo ≠ vertex (chord e).hi
  card_corners_le : Fintype.card Corner ≤ 2 * Fintype.card V
  independently_noninterlacing :
    ∀ e f, e ≠ f →
      (∀ v, v ∈ (e.1 : Sym2 V) → v ∉ (f.1 : Sym2 V)) →
      ¬Crosses (chord e) (chord f)

namespace IndependentContourCertificate

variable {V : Type*} [Fintype V] {E : Finset (Sym2 V)}

attribute [local instance] IndependentContourCertificate.cornerFintype
attribute [local instance] IndependentContourCertificate.cornerLinearOrder

/-- Regard all non-tree contour chords as a labelled family. -/
noncomputable def labeledFamily
    (C : IndependentContourCertificate V E) :
    LabeledFamily (α := C.Corner) V ↥(E \ C.treeEdges)
      (Finset.univ : Finset ↥(E \ C.treeEdges)) where
  vertex := C.vertex
  chord := C.chord
  edge := Subtype.val
  edge_eq e _ := C.chord_endpoints e
  endpoint_ne e _ := C.endpoint_ne e
  edge_injective := fun _ _ _ _ hef => Subtype.ext hef
  independently_noninterlacing e _ f _ hef hdisjoint :=
    C.independently_noninterlacing e f hef hdisjoint

/-- An independent contour certificate gives a coarse `9 |V|` edge
estimate. -/
lemma card_edges_le_nine_mul_card_vertices
    (C : IndependentContourCertificate V E) :
    #E ≤ 9 * Fintype.card V := by
  classical
  have hchords :
      #(E \ C.treeEdges) ≤ 4 * Fintype.card C.Corner := by
    calc
      #(E \ C.treeEdges) =
          #(Finset.univ : Finset ↥(E \ C.treeEdges)) := by simp
      _ ≤ 4 *
          #(support
            ((Finset.univ : Finset ↥(E \ C.treeEdges)).image C.chord)) :=
        LabeledFamily.card_le_four_mul_card_support C.labeledFamily
      _ ≤ 4 * Fintype.card C.Corner := by
        gcongr
        exact Finset.card_le_univ _
  have hnonTree :
      #(E \ C.treeEdges) ≤ 8 * Fintype.card V := by
    calc
      #(E \ C.treeEdges) ≤ 4 * Fintype.card C.Corner := hchords
      _ ≤ 4 * (2 * Fintype.card V) := by
        gcongr
        exact C.card_corners_le
      _ = 8 * Fintype.card V := by omega
  have hsplit :
      #(E \ C.treeEdges) + #C.treeEdges = #E :=
    Finset.card_sdiff_add_card_eq_card C.treeEdges_subset
  have htree := C.card_treeEdges_le
  omega

end IndependentContourCertificate

end Submission.Noninterlacing
