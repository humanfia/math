import Mathlib.Topology.Subpath
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.GroupTheory.PushoutI

open scoped unitInterval
open CategoryTheory

namespace Submission.VanKampen

noncomputable section

theorem groupoid_connector_cancel {C : Type*} [Groupoid C] {o a b c : C}
    (ca : o ⟶ a) (p : a ⟶ b) (cb : o ⟶ b) (q : b ⟶ c) (cc : o ⟶ c) :
    ca ≫ ((p ≫ q) ≫ Groupoid.inv cc) =
      (ca ≫ (p ≫ Groupoid.inv cb)) ≫ (cb ≫ (q ≫ Groupoid.inv cc)) := by
  simp only [Category.assoc]
  rw [← Category.assoc (Groupoid.inv cb) cb, Groupoid.inv_comp, Category.id_comp]

variable {X : Type*} [TopologicalSpace X]

abbrev CoverPiece (U : Fin 2 → Set X) (i : Fin 2) := U i

abbrev CoverOverlap (U : Fin 2 → Set X) := {x : X // x ∈ U 0 ∧ x ∈ U 1}

abbrev overlapToPiece (U : Fin 2 → Set X) (i : Fin 2) :
    C(CoverOverlap U, CoverPiece U i) where
  toFun x := ⟨x, by
    fin_cases i
    · exact x.property.1
    · exact x.property.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk continuous_subtype_val

abbrev pieceToSpace (U : Fin 2 → Set X) (i : Fin 2) : C(CoverPiece U i, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

abbrev overlapToSpace (U : Fin 2 → Set X) : C(CoverOverlap U, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

abbrev overlapBase (U : Fin 2 → Set X) (x : X) (hx : x ∈ U 0 ∧ x ∈ U 1) :
    CoverOverlap U := ⟨x, hx⟩

abbrev pieceBase (U : Fin 2 → Set X) (x : X) (hx : x ∈ U 0 ∧ x ∈ U 1)
    (i : Fin 2) : CoverPiece U i :=
  overlapToPiece U i (overlapBase U x hx)

def coverDiagram (U : Fin 2 → Set X) (x : X) (hx : x ∈ U 0 ∧ x ∈ U 1)
    (i : Fin 2) :
    FundamentalGroup (CoverOverlap U) (overlapBase U x hx) →*
      FundamentalGroup (CoverPiece U i) (pieceBase U x hx i) :=
  FundamentalGroup.map (overlapToPiece U i) (overlapBase U x hx)

abbrev CoverPushout (U : Fin 2 → Set X) (x : X) (hx : x ∈ U 0 ∧ x ∈ U 1) :=
  Monoid.PushoutI (coverDiagram U x hx)

def pieceFundamentalGroupMap (U : Fin 2 → Set X) (x : X)
    (hx : x ∈ U 0 ∧ x ∈ U 1) (i : Fin 2) :
    FundamentalGroup (CoverPiece U i) (pieceBase U x hx i) →* FundamentalGroup X x :=
  FundamentalGroup.map (pieceToSpace U i) (pieceBase U x hx i)

def overlapFundamentalGroupMap (U : Fin 2 → Set X) (x : X)
    (hx : x ∈ U 0 ∧ x ∈ U 1) :
    FundamentalGroup (CoverOverlap U) (overlapBase U x hx) →* FundamentalGroup X x :=
  FundamentalGroup.map (overlapToSpace U) (overlapBase U x hx)

theorem cover_maps_commute (U : Fin 2 → Set X) (x : X)
    (hx : x ∈ U 0 ∧ x ∈ U 1) (i : Fin 2) :
    (pieceFundamentalGroupMap U x hx i).comp (coverDiagram U x hx i) =
      overlapFundamentalGroupMap U x hx := by
  ext p
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
      rfl

def coverToFundamentalGroup (U : Fin 2 → Set X) (x : X)
    (hx : x ∈ U 0 ∧ x ∈ U 1) :
    CoverPushout U x hx →* FundamentalGroup X x :=
  Monoid.PushoutI.lift (pieceFundamentalGroupMap U x hx)
    (overlapFundamentalGroupMap U x hx) (cover_maps_commute U x hx)

variable (U : Fin 2 → Set X) (x : X) (hx : x ∈ U 0 ∧ x ∈ U 1)

def PathLiesIn {a b : X} (i : Fin 2) (p : Path a b) : Prop :=
  ∀ t, p t ∈ U i

theorem pathLiesInOfBoth {a b : X} (i : Fin 2) (p : Path a b)
    (hp : PathLiesIn U 0 p ∧ PathLiesIn U 1 p) : PathLiesIn U i p := by
  fin_cases i
  · exact hp.1
  · exact hp.2

def pathInPiece {a b : X} (i : Fin 2) (p : Path a b) (hp : PathLiesIn U i p) :
    Path (⟨a, p.source ▸ hp 0⟩ : CoverPiece U i)
      (⟨b, p.target ▸ hp 1⟩ : CoverPiece U i) where
  toFun t := ⟨p t, hp t⟩
  continuous_toFun := Continuous.subtype_mk p.continuous _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

def pathInOverlap {a b : X} (p : Path a b)
    (hp : PathLiesIn U 0 p ∧ PathLiesIn U 1 p) :
    Path (⟨a, p.source ▸ hp.1 0, p.source ▸ hp.2 0⟩ : CoverOverlap U)
      (⟨b, p.target ▸ hp.1 1, p.target ▸ hp.2 1⟩ : CoverOverlap U) where
  toFun t := ⟨p t, hp.1 t, hp.2 t⟩
  continuous_toFun := Continuous.subtype_mk p.continuous _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

def overlapConnector [PathConnectedSpace (CoverOverlap U)]
    (y : X) (hy : y ∈ U 0 ∧ y ∈ U 1) :
    Path (overlapBase U x hx) (⟨y, hy⟩ : CoverOverlap U) := by
  classical
  by_cases h : y = x
  · subst y
    exact Path.refl (overlapBase U x hx)
  · exact PathConnectedSpace.somePath _ _

def pieceConnector [∀ i, PathConnectedSpace (CoverPiece U i)]
    [PathConnectedSpace (CoverOverlap U)] (i : Fin 2) (y : X) (hy : y ∈ U i) :
    Path (pieceBase U x hx i) (⟨y, hy⟩ : CoverPiece U i) := by
  classical
  by_cases hyOverlap : y ∈ U 0 ∧ y ∈ U 1
  · exact (overlapConnector U x hx y hyOverlap).map (overlapToPiece U i).continuous
  · exact PathConnectedSpace.somePath _ _

theorem pieceConnector_of_overlap [∀ i, PathConnectedSpace (CoverPiece U i)]
    [PathConnectedSpace (CoverOverlap U)] (i : Fin 2) (y : X)
    (hy : y ∈ U 0 ∧ y ∈ U 1) :
    pieceConnector U x hx i y (by fin_cases i <;> simp_all) =
      (overlapConnector U x hx y hy).map (overlapToPiece U i).continuous := by
  classical
  simp [pieceConnector, hy]

def pieceLoop [∀ i, PathConnectedSpace (CoverPiece U i)]
    [PathConnectedSpace (CoverOverlap U)] {a b : X} (i : Fin 2) (p : Path a b)
  (hp : PathLiesIn U i p) : Path (pieceBase U x hx i) (pieceBase U x hx i) :=
  (pieceConnector U x hx i a (p.source ▸ hp 0)).trans
    ((pathInPiece U i p hp).trans
      (pieceConnector U x hx i b (p.target ▸ hp 1)).symm)

def pieceLoopQuotient [∀ i, PathConnectedSpace (CoverPiece U i)]
    [PathConnectedSpace (CoverOverlap U)] {a b : X} (i : Fin 2) (p : Path a b)
    (hp : PathLiesIn U i p) :
    Path.Homotopic.Quotient (pieceBase U x hx i) (pieceBase U x hx i) :=
  Path.Homotopic.Quotient.mk (pieceLoop U x hx i p hp)

def pieceLoopClass [∀ i, PathConnectedSpace (CoverPiece U i)]
    [PathConnectedSpace (CoverOverlap U)] {a b : X} (i : Fin 2) (p : Path a b)
    (hp : PathLiesIn U i p) : FundamentalGroup (CoverPiece U i) (pieceBase U x hx i) :=
  FundamentalGroup.fromPath (pieceLoopQuotient U x hx i p hp)

def piecePathLoop [∀ i, PathConnectedSpace (CoverPiece U i)]
    [PathConnectedSpace (CoverOverlap U)] (i : Fin 2)
    {a b : CoverPiece U i} (p : Path a b) :
    Path (pieceBase U x hx i) (pieceBase U x hx i) :=
  (pieceConnector U x hx i a a.property).trans
    (p.trans (pieceConnector U x hx i b b.property).symm)

def piecePathLoopClass [∀ i, PathConnectedSpace (CoverPiece U i)]
    [PathConnectedSpace (CoverOverlap U)] (i : Fin 2)
    {a b : CoverPiece U i} (p : Path a b) :
    FundamentalGroup (CoverPiece U i) (pieceBase U x hx i) :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (piecePathLoop U x hx i p))

theorem pieceLoopClass_eq_piecePathLoopClass
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b : X} (i : Fin 2) (p : Path a b) (hp : PathLiesIn U i p) :
    pieceLoopClass U x hx i p hp = piecePathLoopClass U x hx i (pathInPiece U i p hp) := by
  rfl

theorem piecePathLoopClass_eq_of_pointwise
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    (i : Fin 2) {a b c d : CoverPiece U i} (p : Path a b) (q : Path c d)
    (h : ∀ t, p t = q t) :
    piecePathLoopClass U x hx i p = piecePathLoopClass U x hx i q := by
  have hac : a = c := by
    calc
      a = p 0 := p.source.symm
      _ = q 0 := h 0
      _ = c := q.source
  have hbd : b = d := by
    calc
      b = p 1 := p.target.symm
      _ = q 1 := h 1
      _ = d := q.target
  subst c
  subst d
  have hpq : p = q := by
    apply Path.ext
    funext t
    exact h t
  subst q
  rfl

theorem piecePathLoopClass_eq_of_homotopy
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    (i : Fin 2) {a b : CoverPiece U i} {p q : Path a b} (H : p.Homotopy q) :
    piecePathLoopClass U x hx i p = piecePathLoopClass U x hx i q := by
  change Path.Homotopic.Quotient.mk (piecePathLoop U x hx i p) =
    Path.Homotopic.Quotient.mk (piecePathLoop U x hx i q)
  exact Quotient.sound ⟨(Path.Homotopy.refl (pieceConnector U x hx i a a.property)).hcomp
    (H.hcomp (Path.Homotopy.refl (pieceConnector U x hx i b b.property).symm))⟩

theorem piecePathLoopClass_trans
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    (i : Fin 2) {a b c : CoverPiece U i} (p : Path a b) (q : Path b c) :
    piecePathLoopClass U x hx i (p.trans q) =
      piecePathLoopClass U x hx i q * piecePathLoopClass U x hx i p := by
  change Path.Homotopic.Quotient.mk (piecePathLoop U x hx i (p.trans q)) =
    (Path.Homotopic.Quotient.mk (piecePathLoop U x hx i p)).trans
      (Path.Homotopic.Quotient.mk (piecePathLoop U x hx i q))
  simp only [piecePathLoop, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm]
  exact groupoid_connector_cancel (C := FundamentalGroupoid (CoverPiece U i))
    (Path.Homotopic.Quotient.mk (pieceConnector U x hx i a a.property))
    (Path.Homotopic.Quotient.mk p)
    (Path.Homotopic.Quotient.mk (pieceConnector U x hx i b b.property))
    (Path.Homotopic.Quotient.mk q)
    (Path.Homotopic.Quotient.mk (pieceConnector U x hx i c c.property))

theorem piecePathLoopClass_concat_nonempty
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    (i : Fin 2) {n : ℕ} (v : Fin (n + 2) → CoverPiece U i)
    (F : (k : Fin (n + 1)) → Path (v k.castSucc) (v k.succ)) :
    piecePathLoopClass U x hx i (Path.concat v F) =
      (List.ofFn (fun k => piecePathLoopClass U x hx i (F k))).reverse.prod := by
  induction n with
  | zero =>
      rcases Path.Homotopic.concat_one v F with ⟨H⟩
      rw [piecePathLoopClass_eq_of_homotopy U x hx i H]
      simp
  | succ n ih =>
      let v' := v ∘ Fin.castSucc
      let F' := fun k : Fin (n + 1) => F k.castSucc
      rw [Path.concat_succ]
      change piecePathLoopClass U x hx i ((Path.concat v' F').trans (F (Fin.last (n + 1)))) = _
      rw [piecePathLoopClass_trans U x hx i (Path.concat v' F') (F (Fin.last (n + 1)))]
      rw [ih v' F']
      conv_rhs =>
        rw [List.ofFn_succ_last, List.reverse_append, List.reverse_singleton,
          List.prod_append, List.prod_singleton]

def coveredPathLetter [∀ i, PathConnectedSpace (CoverPiece U i)]
    [PathConnectedSpace (CoverOverlap U)] {a b : X} (i : Fin 2) (p : Path a b)
    (hp : PathLiesIn U i p) : CoverPushout U x hx :=
  Monoid.PushoutI.of i (pieceLoopClass U x hx i p hp)

def overlapLoop [PathConnectedSpace (CoverOverlap U)] {a b : X} (p : Path a b)
    (hp : PathLiesIn U 0 p ∧ PathLiesIn U 1 p) :
    Path (overlapBase U x hx) (overlapBase U x hx) :=
  (overlapConnector U x hx a
      ⟨p.source ▸ hp.1 0, p.source ▸ hp.2 0⟩).trans
    ((pathInOverlap U p hp).trans
      (overlapConnector U x hx b
        ⟨p.target ▸ hp.1 1, p.target ▸ hp.2 1⟩).symm)

theorem pathInOverlap_map_zero {a b : X} (p : Path a b)
    (hp : PathLiesIn U 0 p ∧ PathLiesIn U 1 p) :
    (pathInOverlap U p hp).map (overlapToPiece U 0).continuous =
      pathInPiece U 0 p hp.1 := by
  apply Path.ext
  rfl

theorem pathInOverlap_map_one {a b : X} (p : Path a b)
    (hp : PathLiesIn U 0 p ∧ PathLiesIn U 1 p) :
    (pathInOverlap U p hp).map (overlapToPiece U 1).continuous =
      pathInPiece U 1 p hp.2 := by
  apply Path.ext
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem map_overlapLoop_zero_heq [∀ i, PathConnectedSpace (CoverPiece U i)]
    [PathConnectedSpace (CoverOverlap U)] {a b : X} (p : Path a b)
    (hp : PathLiesIn U 0 p ∧ PathLiesIn U 1 p) :
    Path.Homotopic.Quotient.mk
      ((overlapLoop U x hx p hp).map (overlapToPiece U 0).continuous)
      = pieceLoopQuotient U x hx 0 p hp.1 := by
  apply congrArg Path.Homotopic.Quotient.mk
  rw [overlapLoop, Path.map_trans, Path.map_trans, ← Path.map_symm,
    pathInOverlap_map_zero]
  unfold pieceLoop
  rw [pieceConnector_of_overlap, pieceConnector_of_overlap]

set_option backward.isDefEq.respectTransparency false in
theorem map_overlapLoop_one_heq [∀ i, PathConnectedSpace (CoverPiece U i)]
    [PathConnectedSpace (CoverOverlap U)] {a b : X} (p : Path a b)
    (hp : PathLiesIn U 0 p ∧ PathLiesIn U 1 p) :
    Path.Homotopic.Quotient.mk
      ((overlapLoop U x hx p hp).map (overlapToPiece U 1).continuous)
      = pieceLoopQuotient U x hx 1 p hp.2 := by
  apply congrArg Path.Homotopic.Quotient.mk
  rw [overlapLoop, Path.map_trans, Path.map_trans, ← Path.map_symm,
    pathInOverlap_map_one]
  unfold pieceLoop
  rw [pieceConnector_of_overlap, pieceConnector_of_overlap]

theorem coveredPathLetter_eq_of_overlap [∀ i, PathConnectedSpace (CoverPiece U i)]
    [PathConnectedSpace (CoverOverlap U)] {a b : X} (p : Path a b)
    (hp : PathLiesIn U 0 p ∧ PathLiesIn U 1 p) :
    coveredPathLetter U x hx 0 p hp.1 = coveredPathLetter U x hx 1 p hp.2 := by
  rw [coveredPathLetter, coveredPathLetter,
    pieceLoopClass, pieceLoopClass]
  rw [← map_overlapLoop_zero_heq U x hx p hp,
    ← map_overlapLoop_one_heq U x hx p hp]
  change Monoid.PushoutI.of (φ := coverDiagram U x hx) 0
      (coverDiagram U x hx 0 (Path.Homotopic.Quotient.mk (overlapLoop U x hx p hp))) =
    Monoid.PushoutI.of (φ := coverDiagram U x hx) 1
      (coverDiagram U x hx 1 (Path.Homotopic.Quotient.mk (overlapLoop U x hx p hp)))
  rw [Monoid.PushoutI.of_apply_eq_base, Monoid.PushoutI.of_apply_eq_base]

theorem coveredPathLetter_eq_of_two_covers [∀ i, PathConnectedSpace (CoverPiece U i)]
    [PathConnectedSpace (CoverOverlap U)] {a b : X} (p : Path a b)
    (i j : Fin 2) (hi : PathLiesIn U i p) (hj : PathLiesIn U j p) :
    coveredPathLetter U x hx i p hi = coveredPathLetter U x hx j p hj := by
  fin_cases i <;> fin_cases j
  · rfl
  · exact coveredPathLetter_eq_of_overlap U x hx p ⟨hi, hj⟩
  · exact (coveredPathLetter_eq_of_overlap U x hx p ⟨hj, hi⟩).symm
  · rfl

theorem coveredPathLetter_eq_of_pointwise [∀ i, PathConnectedSpace (CoverPiece U i)]
    [PathConnectedSpace (CoverOverlap U)] {a b c d : X} (i : Fin 2)
    (p : Path a b) (q : Path c d) (hp : PathLiesIn U i p) (hq : PathLiesIn U i q)
    (h : ∀ t, p t = q t) :
    coveredPathLetter U x hx i p hp = coveredPathLetter U x hx i q hq := by
  have hac : a = c := by
    calc
      a = p 0 := p.source.symm
      _ = q 0 := h 0
      _ = c := q.source
  have hbd : b = d := by
    calc
      b = p 1 := p.target.symm
      _ = q 1 := h 1
      _ = d := q.target
  subst c
  subst d
  have hpq : p = q := by
    apply Path.ext
    funext t
    exact h t
  subst q
  rfl

theorem pathLiesIn_trans {a b c : X} (i : Fin 2) (p : Path a b) (q : Path b c)
    (hp : PathLiesIn U i p) (hq : PathLiesIn U i q) :
    PathLiesIn U i (p.trans q) := by
  intro t
  have ht : p.trans q t ∈ Set.range p ∪ Set.range q := by
    rw [← Path.trans_range]
    exact Set.mem_range_self t
  rcases ht with ht | ht
  · rcases ht with ⟨s, hs⟩
    rw [← hs]
    exact hp s
  · rcases ht with ⟨s, hs⟩
    rw [← hs]
    exact hq s

theorem pathInPiece_trans {a b c : X} (i : Fin 2) (p : Path a b) (q : Path b c)
    (hp : PathLiesIn U i p) (hq : PathLiesIn U i q) :
    pathInPiece U i (p.trans q) (pathLiesIn_trans U i p q hp hq) =
      (pathInPiece U i p hp).trans (pathInPiece U i q hq) := by
  apply Path.ext
  funext t
  apply Subtype.ext
  change (p.trans q) t =
    (((pathInPiece U i p hp).trans (pathInPiece U i q hq)) t : CoverPiece U i)
  rw [Path.trans_apply (pathInPiece U i p hp) (pathInPiece U i q hq) t]
  rw [Path.trans_apply p q t]
  split_ifs <;> rfl

theorem pieceLoopClass_trans [∀ i, PathConnectedSpace (CoverPiece U i)]
    [PathConnectedSpace (CoverOverlap U)] {a b c : X} (i : Fin 2)
    (p : Path a b) (q : Path b c) (hp : PathLiesIn U i p) (hq : PathLiesIn U i q) :
    pieceLoopClass U x hx i (p.trans q) (pathLiesIn_trans U i p q hp hq) =
      pieceLoopClass U x hx i q hq * pieceLoopClass U x hx i p hp := by
  change pieceLoopQuotient U x hx i (p.trans q) (pathLiesIn_trans U i p q hp hq) =
    (pieceLoopQuotient U x hx i p hp).trans (pieceLoopQuotient U x hx i q hq)
  simp only [pieceLoopQuotient, pieceLoop]
  rw [pathInPiece_trans U i p q hp hq]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  have hmiddle :
      pieceConnector U x hx i b (p.target ▸ hp 1) =
        pieceConnector U x hx i b (q.source ▸ hq 0) := by
    rfl
  rw [hmiddle]
  exact groupoid_connector_cancel (C := FundamentalGroupoid (CoverPiece U i))
    (Path.Homotopic.Quotient.mk (pieceConnector U x hx i a (p.source ▸ hp 0)))
    (Path.Homotopic.Quotient.mk (pathInPiece U i p hp))
    (Path.Homotopic.Quotient.mk (pieceConnector U x hx i b (q.source ▸ hq 0)))
    (Path.Homotopic.Quotient.mk (pathInPiece U i q hq))
    (Path.Homotopic.Quotient.mk (pieceConnector U x hx i c (q.target ▸ hq 1)))

def homotopyInPiece {a b : X} (i : Fin 2) {p q : Path a b}
    (H : p.Homotopy q) (hp : PathLiesIn U i p) (hq : PathLiesIn U i q)
    (hH : ∀ z, H z ∈ U i) :
    (pathInPiece U i p hp).Homotopy (pathInPiece U i q hq) where
  toFun z := ⟨H z, hH z⟩
  continuous_toFun := Continuous.subtype_mk H.continuous_toFun _
  map_zero_left t := Subtype.ext (H.map_zero_left t)
  map_one_left t := Subtype.ext (H.map_one_left t)
  prop' s _ hs := by
    apply Subtype.ext
    exact H.prop' s _ hs

theorem pieceLoopClass_eq_of_homotopy [∀ i, PathConnectedSpace (CoverPiece U i)]
    [PathConnectedSpace (CoverOverlap U)] {a b : X} (i : Fin 2) {p q : Path a b}
    (H : p.Homotopy q) (hp : PathLiesIn U i p) (hq : PathLiesIn U i q)
    (hH : ∀ z, H z ∈ U i) :
    pieceLoopClass U x hx i p hp = pieceLoopClass U x hx i q hq := by
  change pieceLoopQuotient U x hx i p hp = pieceLoopQuotient U x hx i q hq
  apply Quotient.sound
  refine ⟨(Path.Homotopy.refl (pieceConnector U x hx i a (p.source ▸ hp 0))).hcomp
    ((homotopyInPiece U i H hp hq hH).hcomp
      (Path.Homotopy.refl (pieceConnector U x hx i b (p.target ▸ hp 1)).symm))⟩

theorem exists_monotone_path_subdivision {a b : X} (p : Path a b)
    (hopen : ∀ i, IsOpen (U i)) (hcover : U 0 ∪ U 1 = Set.univ) :
    ∃ t : ℕ → Set.Icc (0 : ℝ) 1, t 0 = 0 ∧ Monotone t ∧
      (∃ n, ∀ m ≥ n, t m = 1) ∧
      ∀ n, ∃ i, Set.Icc (t n) (t (n + 1)) ⊆ p ⁻¹' U i := by
  apply exists_monotone_Icc_subset_open_cover_unitInterval
  · intro i
    exact (hopen i).preimage p.continuous
  · intro t _
    have ht : p t ∈ U 0 ∪ U 1 := by rw [hcover]; trivial
    rcases ht with h | h
    · exact Set.mem_iUnion.mpr ⟨0, h⟩
    · exact Set.mem_iUnion.mpr ⟨1, h⟩

theorem uniform_interval_cover {ι : Sort*} {c : ι → Set ℝ}
    (hcOpen : ∀ i, IsOpen (c i)) (hcCover : Set.Icc (0 : ℝ) 1 ⊆ ⋃ i, c i) :
    ∃ n : ℕ, 0 < n ∧ ∀ k < n, ∃ i, Set.Icc ((k : ℝ) / n) ((k + 1 : ℝ) / n) ⊆ c i := by
  rcases lebesgue_number_lemma_of_metric isCompact_Icc hcOpen hcCover with
    ⟨δ, hδ, hball⟩
  rcases Real.instArchimedean.arch 2 hδ with ⟨n, hn⟩
  have hnPos : 0 < n := by
    by_contra hn0
    have hnZero : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst n
    norm_num at hn
  refine ⟨n, hnPos, ?_⟩
  intro k hk
  let midpoint : ℝ := (2 * k + 1 : ℝ) / (2 * n : ℝ)
  have hnReal : (0 : ℝ) < n := by exact_mod_cast hnPos
  have hmidInterval : midpoint ∈ Set.Icc ((k : ℝ) / n) ((k + 1 : ℝ) / n) := by
    constructor
    · dsimp [midpoint]
      apply (div_le_div_iff₀ hnReal (mul_pos (by norm_num) hnReal)).mpr
      nlinarith
    · dsimp [midpoint]
      apply (div_le_div_iff₀ (mul_pos (by norm_num) hnReal) hnReal).mpr
      nlinarith
  have hmidUnit : midpoint ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (by positivity) (by positivity)
    · apply (div_le_one₀ (by positivity)).mpr
      exact_mod_cast (show 2 * k + 1 ≤ 2 * n by omega)
  rcases hball midpoint hmidUnit with ⟨i, hi⟩
  refine ⟨i, fun y hy => hi ?_⟩
  have hmesh : (1 : ℝ) / n < δ := by
    apply (div_lt_iff₀ hnReal).mpr
    have hnδ : (2 : ℝ) ≤ n * δ := by simpa [nsmul_eq_mul] using hn
    linarith
  apply (Real.dist_le_of_mem_Icc hy hmidInterval).trans_lt
  rw [show ((k + 1 : ℝ) / n - (k : ℝ) / n) = 1 / n by
    field_simp
    ring]
  exact hmesh

theorem monotone_square_cover {ι : Sort*} {c : ι → Set (I × I)}
    (hcOpen : ∀ i, IsOpen (c i)) (hcCover : Set.univ ⊆ ⋃ i, c i) :
    ∃ t : ℕ → I, t 0 = 0 ∧ Monotone t ∧ (∃ n, ∀ m ≥ n, t m = 1) ∧
      ∀ n m, ∃ i,
        Set.Icc (t n) (t (n + 1)) ×ˢ Set.Icc (t m) (t (m + 1)) ⊆ c i :=
  exists_monotone_Icc_subset_open_cover_unitInterval_prod_self hcOpen hcCover

def uniformPoint (n : ℕ) (hn : 0 < n) (k : Fin (n + 1)) : Set.Icc (0 : ℝ) 1 :=
  ⟨(k : ℝ) / n, by
    constructor
    · exact div_nonneg (by positivity) (by positivity)
    · apply (div_le_one₀ (by exact_mod_cast hn)).mpr
      exact_mod_cast Nat.le_of_lt_succ k.isLt⟩

@[simp]
theorem uniformPoint_coe (n : ℕ) (hn : 0 < n) (k : Fin (n + 1)) :
    (uniformPoint n hn k : ℝ) = (k : ℝ) / n := rfl

theorem uniform_square_cover {ι : Sort*} {c : ι → Set (I × I)}
    (hcOpen : ∀ i, IsOpen (c i)) (hcCover : Set.univ ⊆ ⋃ i, c i) :
    ∃ n : ℕ, ∃ hn : 0 < n, ∀ k l : Fin n, ∃ i,
      Set.Icc (uniformPoint n hn k.castSucc) (uniformPoint n hn k.succ) ×ˢ
        Set.Icc (uniformPoint n hn l.castSucc) (uniformPoint n hn l.succ) ⊆ c i := by
  rcases lebesgue_number_lemma_of_metric isCompact_univ hcOpen hcCover with
    ⟨δ, hδ, hball⟩
  rcases Real.instArchimedean.arch 2 hδ with ⟨n, hn⟩
  have hnPos : 0 < n := by
    by_contra hn0
    have hnZero : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst n
    norm_num at hn
  have hnReal : (0 : ℝ) < n := by exact_mod_cast hnPos
  have hmesh : (1 : ℝ) / n < δ := by
    apply (div_lt_iff₀ hnReal).mpr
    have hnδ : (2 : ℝ) ≤ n * δ := by simpa [nsmul_eq_mul] using hn
    linarith
  refine ⟨n, hnPos, fun k l => ?_⟩
  let corner : I × I := (uniformPoint n hnPos k.castSucc,
    uniformPoint n hnPos l.castSucc)
  rcases hball corner trivial with ⟨i, hi⟩
  refine ⟨i, fun y hy => hi ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  constructor
  · rw [Subtype.dist_eq]
    apply (Real.dist_le_of_mem_Icc hy.1 ?_).trans_lt
    · rw [uniformPoint_coe, uniformPoint_coe, Fin.val_castSucc, Fin.val_succ,
        Nat.cast_add, Nat.cast_one,
        show ((k : ℝ) + 1) / n - (k : ℝ) / n = 1 / n by
          field_simp
          ring]
      exact hmesh
    · constructor
      · exact le_rfl
      · dsimp only [corner]
        simp only [uniformPoint_coe, Fin.val_castSucc, Fin.val_succ]
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity)
  · rw [Subtype.dist_eq]
    apply (Real.dist_le_of_mem_Icc hy.2 ?_).trans_lt
    · rw [uniformPoint_coe, uniformPoint_coe, Fin.val_castSucc, Fin.val_succ,
        Nat.cast_add, Nat.cast_one,
        show ((l : ℝ) + 1) / n - (l : ℝ) / n = 1 / n by
          field_simp
          ring]
      exact hmesh
    · constructor
      · exact le_rfl
      · dsimp only [corner]
        simp only [uniformPoint_coe, Fin.val_castSucc, Fin.val_succ]
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ l) (by positivity)

def uniformSubpath {a b : X} (p : Path a b) (n : ℕ) (hn : 0 < n) (k : Fin n) :
    Path (p (uniformPoint n hn k.castSucc)) (p (uniformPoint n hn k.succ)) :=
  p.subpath (uniformPoint n hn k.castSucc) (uniformPoint n hn k.succ)

def UniformlyCovered {a b : X} (p : Path a b) (n : ℕ) (hn : 0 < n) : Prop :=
  ∀ k : Fin n, ∃ i : Fin 2, PathLiesIn U i (uniformSubpath p n hn k)

structure UniformCoverData {a b : X} (p : Path a b) (n : ℕ) (hn : 0 < n) where
  label : Fin n → Fin 2
  lies : ∀ k, PathLiesIn U (label k) (uniformSubpath p n hn k)

structure SomeUniformCoverData {a b : X} (p : Path a b) where
  n : ℕ
  positive : 0 < n
  data : UniformCoverData U p n positive

theorem exists_uniformlyCovered {a b : X} (p : Path a b)
    (hopen : ∀ i, IsOpen (U i)) (hcover : U 0 ∪ U 1 = Set.univ) :
    ∃ n, ∃ hn : 0 < n, UniformlyCovered U p n hn := by
  let c : Fin 2 → Set ℝ := fun i => p.extend ⁻¹' U i
  have hcOpen : ∀ i, IsOpen (c i) := fun i => (hopen i).preimage p.continuous_extend
  have hcCover : Set.Icc (0 : ℝ) 1 ⊆ ⋃ i, c i := by
    intro t ht
    have hp : p.extend t = p ⟨t, ht⟩ := p.extend_apply ht
    have htUnion : p ⟨t, ht⟩ ∈ U 0 ∪ U 1 := by rw [hcover]; trivial
    rcases htUnion with h | h
    · apply Set.mem_iUnion.mpr
      refine ⟨0, ?_⟩
      change p.extend t ∈ U 0
      rw [hp]
      exact h
    · apply Set.mem_iUnion.mpr
      refine ⟨1, ?_⟩
      change p.extend t ∈ U 1
      rw [hp]
      exact h
  rcases uniform_interval_cover hcOpen hcCover with ⟨n, hn, hsub⟩
  refine ⟨n, hn, fun k => ?_⟩
  rcases hsub k k.isLt with ⟨i, hi⟩
  refine ⟨i, fun s => ?_⟩
  have hle : uniformPoint n hn k.castSucc ≤ uniformPoint n hn k.succ := by
    rw [← Subtype.coe_le_coe, uniformPoint_coe, uniformPoint_coe]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity)
  have hsRange : uniformSubpath p n hn k s ∈ Set.range (uniformSubpath p n hn k) :=
    Set.mem_range_self s
  rw [uniformSubpath, Path.range_subpath_of_le p _ _ hle] at hsRange
  rcases hsRange with ⟨t, ht, hst⟩
  change p.subpath (uniformPoint n hn k.castSucc) (uniformPoint n hn k.succ) s ∈ U i
  rw [← hst]
  have htReal : (t : ℝ) ∈ Set.Icc ((k : ℝ) / n) ((k + 1 : ℝ) / n) := by
    constructor
    · have htl : (uniformPoint n hn k.castSucc : ℝ) ≤ (t : ℝ) := ht.1
      simpa only [uniformPoint_coe, Fin.val_castSucc] using htl
    · have htu : (t : ℝ) ≤ (uniformPoint n hn k.succ : ℝ) := ht.2
      simpa only [uniformPoint_coe, Fin.val_succ, Nat.cast_add, Nat.cast_one] using htu
  have hit := hi htReal
  change p.extend (t : ℝ) ∈ U i at hit
  rw [p.extend_apply t.property] at hit
  exact hit

noncomputable def chooseUniformCoverData {a b : X} (p : Path a b)
    (hopen : ∀ i, IsOpen (U i)) (hcover : U 0 ∪ U 1 = Set.univ) :
    SomeUniformCoverData U p := by
  let hex := exists_uniformlyCovered U p hopen hcover
  let n := Classical.choose hex
  let hn := Classical.choose (Classical.choose_spec hex)
  let hcov := Classical.choose_spec (Classical.choose_spec hex)
  exact
    { n := n
      positive := hn
      data :=
    { label := fun k => Classical.choose (hcov k)
      lies := fun k => Classical.choose_spec (hcov k) } }

def subdivisionLetter [∀ i, PathConnectedSpace (CoverPiece U i)]
    [PathConnectedSpace (CoverOverlap U)] {a b : X} (p : Path a b)
    {n : ℕ} {hn : 0 < n} (D : UniformCoverData U p n hn) (k : Fin n) :
    CoverPushout U x hx :=
  coveredPathLetter U x hx (D.label k) (uniformSubpath p n hn k) (D.lies k)

def subdivisionWord [∀ i, PathConnectedSpace (CoverPiece U i)]
    [PathConnectedSpace (CoverOverlap U)] {a b : X} (p : Path a b)
    {n : ℕ} {hn : 0 < n} (D : UniformCoverData U p n hn) : CoverPushout U x hx :=
  (List.ofFn (subdivisionLetter U x hx p D)).reverse.prod

theorem subdivisionLetter_eq [∀ i, PathConnectedSpace (CoverPiece U i)]
    [PathConnectedSpace (CoverOverlap U)] {a b : X} (p : Path a b)
    {n : ℕ} {hn : 0 < n} (D E : UniformCoverData U p n hn) (k : Fin n) :
    subdivisionLetter U x hx p D k = subdivisionLetter U x hx p E k := by
  exact coveredPathLetter_eq_of_two_covers U x hx _ _ _ (D.lies k) (E.lies k)

theorem subdivisionWord_eq_of_same_mesh [∀ i, PathConnectedSpace (CoverPiece U i)]
    [PathConnectedSpace (CoverOverlap U)] {a b : X} (p : Path a b)
    {n : ℕ} {hn : 0 < n} (D E : UniformCoverData U p n hn) :
    subdivisionWord U x hx p D = subdivisionWord U x hx p E := by
  apply congrArg List.prod
  apply congrArg List.reverse
  apply List.ofFn_inj.mpr
  funext k
  exact subdivisionLetter_eq U x hx p D E k

theorem subpath_lies_of_Icc_subset {a b : X} (p : Path a b) (i : Fin 2)
    (t₀ t₁ s₀ s₁ : Set.Icc (0 : ℝ) 1) (ht : t₀ ≤ t₁) (hs : s₀ ≤ s₁)
    (hsub : Set.Icc t₀ t₁ ⊆ Set.Icc s₀ s₁)
    (hp : PathLiesIn U i (p.subpath s₀ s₁)) :
    PathLiesIn U i (p.subpath t₀ t₁) := by
  intro r
  have hr : p.subpath t₀ t₁ r ∈ Set.range (p.subpath t₀ t₁) := Set.mem_range_self r
  rw [Path.range_subpath_of_le p t₀ t₁ ht] at hr
  rcases hr with ⟨t, htt, htr⟩
  have hcoarse : p t ∈ Set.range (p.subpath s₀ s₁) := by
    rw [Path.range_subpath_of_le p s₀ s₁ hs]
    exact ⟨t, hsub htt, rfl⟩
  rcases hcoarse with ⟨s, hsEq⟩
  rw [← htr, ← hsEq]
  exact hp s

def coarseIndex {n m : ℕ} (hm : 0 < m) (k : Fin (n * m)) : Fin n :=
  ⟨k / m, (Nat.div_lt_iff_lt_mul hm).mpr k.isLt⟩

theorem fine_interval_subset_coarse {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (k : Fin (n * m)) :
    Set.Icc (uniformPoint (n * m) (Nat.mul_pos hn hm) k.castSucc)
        (uniformPoint (n * m) (Nat.mul_pos hn hm) k.succ) ⊆
      Set.Icc (uniformPoint n hn (coarseIndex hm k).castSucc)
        (uniformPoint n hn (coarseIndex hm k).succ) := by
  intro t ht
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnmR : (0 : ℝ) < n * m := by positivity
  have hlNat : k / m * m ≤ k := Nat.div_mul_le_self k m
  have huNat : k + 1 ≤ (k / m + 1) * m := by
    have hmod := Nat.mod_lt k hm
    have hdecomp := Nat.div_add_mod k m
    calc
      k + 1 = m * (k / m) + k % m + 1 := by omega
      _ ≤ m * (k / m) + m := by omega
      _ = (k / m + 1) * m := by ring
  have hl : ((k / m : ℕ) : ℝ) / n ≤ (k : ℝ) / (n * m) := by
    apply (div_le_div_iff₀ hnR hnmR).mpr
    exact_mod_cast (by
      simpa [mul_comm, mul_left_comm, mul_assoc] using Nat.mul_le_mul_left n hlNat)
  have hu : ((k : ℝ) + 1) / (n * m) ≤ (((k / m : ℕ) : ℝ) + 1) / n := by
    apply (div_le_div_iff₀ hnmR hnR).mpr
    exact_mod_cast (by
      simpa [mul_comm, mul_left_comm, mul_assoc] using Nat.mul_le_mul_left n huNat)
  constructor
  · have htLow : (k : ℝ) / (n * m) ≤ (t : ℝ) := by
      simpa only [uniformPoint_coe, Fin.val_castSucc, Nat.cast_mul] using
        (show (uniformPoint (n * m) (Nat.mul_pos hn hm) k.castSucc : ℝ) ≤ (t : ℝ)
          from ht.1)
    exact hl.trans htLow
  · have htHigh : (t : ℝ) ≤ ((k : ℝ) + 1) / (n * m) := by
      simpa only [uniformPoint_coe, Fin.val_succ, Nat.cast_add, Nat.cast_one,
        Nat.cast_mul] using
        (show (t : ℝ) ≤ (uniformPoint (n * m) (Nat.mul_pos hn hm) k.succ : ℝ)
          from ht.2)
    have hu' : ((k : ℝ) + 1) / (n * m) ≤
        (uniformPoint n hn (coarseIndex hm k).succ : ℝ) := by
      simpa only [uniformPoint_coe, Fin.val_succ, coarseIndex, Nat.cast_add,
        Nat.cast_one] using hu
    exact htHigh.trans hu'

def refineUniformCoverData {a b : X} (p : Path a b) {n m : ℕ}
    {hn : 0 < n} (D : UniformCoverData U p n hn) (hm : 0 < m) :
    UniformCoverData U p (n * m) (Nat.mul_pos hn hm) where
  label k := D.label (coarseIndex hm k)
  lies k := by
    apply subpath_lies_of_Icc_subset U p (D.label (coarseIndex hm k))
      (uniformPoint (n * m) (Nat.mul_pos hn hm) k.castSucc)
      (uniformPoint (n * m) (Nat.mul_pos hn hm) k.succ)
      (uniformPoint n hn (coarseIndex hm k).castSucc)
      (uniformPoint n hn (coarseIndex hm k).succ)
    · rw [← Subtype.coe_le_coe, uniformPoint_coe, uniformPoint_coe,
        Fin.val_castSucc, Fin.val_succ]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity)
    · rw [← Subtype.coe_le_coe, uniformPoint_coe, uniformPoint_coe,
        Fin.val_castSucc, Fin.val_succ]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.le_succ (coarseIndex hm k)) (by positivity)
    · exact fine_interval_subset_coarse hn hm k
    · exact D.lies (coarseIndex hm k)

theorem pathInPiece_refl (i : Fin 2) (a : X) (ha : a ∈ U i) :
    pathInPiece U i (Path.refl a) (fun _ => ha) =
      Path.refl (⟨a, ha⟩ : CoverPiece U i) := by
  apply Path.ext
  rfl

theorem pieceLoopClass_refl [∀ i, PathConnectedSpace (CoverPiece U i)]
    [PathConnectedSpace (CoverOverlap U)] (i : Fin 2) (a : X) (ha : a ∈ U i) :
    pieceLoopClass U x hx i (Path.refl a) (fun _ => ha) = 1 := by
  change pieceLoopQuotient U x hx i (Path.refl a) (fun _ => ha) =
    Path.Homotopic.Quotient.refl (pieceBase U x hx i)
  simp only [pieceLoopQuotient, pieceLoop, pathInPiece_refl,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl]
  let c := pieceConnector U x hx i a ha
  change (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk c)) ≫
    (𝟙 _ ≫ Groupoid.inv (FundamentalGroupoid.fromPath
      (Path.Homotopic.Quotient.mk c))) = 𝟙 _
  rw [Category.id_comp, Groupoid.inv_eq_inv, IsIso.comp_inv_eq, Category.id_comp]

theorem pieceLoopClass_eq_of_path_eq [∀ i, PathConnectedSpace (CoverPiece U i)]
    [PathConnectedSpace (CoverOverlap U)] {a b : X} (i : Fin 2)
    {p q : Path a b} (hp : PathLiesIn U i p) (hq : PathLiesIn U i q) (h : p = q) :
    pieceLoopClass U x hx i p hp = pieceLoopClass U x hx i q hq := by
  subst q
  rfl

theorem concatPathLies (i : Fin 2) {n : ℕ} (v : Fin (n + 1) → X)
    (F : (k : Fin n) → Path (v k.castSucc) (v k.succ))
    (hv : v 0 ∈ U i) (hF : ∀ k, PathLiesIn U i (F k)) :
    PathLiesIn U i (Path.concat v F) := by
  induction n with
  | zero =>
      intro t
      rw [Path.concat_zero]
      exact hv
  | succ n ih =>
      rw [Path.concat_succ]
      apply pathLiesIn_trans U i
      · exact ih (v := v ∘ Fin.castSucc) (F := fun k => F k.castSucc) hv
          (fun k => hF k.castSucc)
      · exact hF (Fin.last n)

theorem pieceLoopClass_concat [∀ i, PathConnectedSpace (CoverPiece U i)]
    [PathConnectedSpace (CoverOverlap U)] (i : Fin 2) {n : ℕ}
    (v : Fin (n + 1) → X) (F : (k : Fin n) → Path (v k.castSucc) (v k.succ))
    (hv : v 0 ∈ U i) (hF : ∀ k, PathLiesIn U i (F k)) :
    pieceLoopClass U x hx i (Path.concat v F) (concatPathLies U i v F hv hF) =
      (List.ofFn (fun k => pieceLoopClass U x hx i (F k) (hF k))).reverse.prod := by
  induction n with
  | zero =>
      simp only [Path.concat_zero, List.ofFn_zero, List.reverse_nil, List.prod_nil]
      exact pieceLoopClass_refl U x hx i (v 0) hv
  | succ n ih =>
      let v' := v ∘ Fin.castSucc
      let F' := fun k : Fin n => F k.castSucc
      have hv' : v' 0 ∈ U i := hv
      have hF' : ∀ k, PathLiesIn U i (F' k) := fun k => hF k.castSucc
      have hfirst := concatPathLies U i v' F' hv' hF'
      have hlast := hF (Fin.last n)
      have htrans := pathLiesIn_trans U i (Path.concat v' F') (F (Fin.last n)) hfirst hlast
      calc
        pieceLoopClass U x hx i (Path.concat v F) _ =
            pieceLoopClass U x hx i
              ((Path.concat v' F').trans (F (Fin.last n))) htrans := by
          apply pieceLoopClass_eq_of_path_eq U x hx i
          exact Path.concat_succ v F
        _ = pieceLoopClass U x hx i (F (Fin.last n)) hlast *
              pieceLoopClass U x hx i (Path.concat v' F') hfirst :=
          pieceLoopClass_trans U x hx i _ _ _ _
        _ = (List.ofFn (fun k => pieceLoopClass U x hx i (F k) (hF k))).reverse.prod := by
          rw [ih v' F' hv' hF']
          rw [List.ofFn_succ_last, List.reverse_append, List.reverse_singleton,
            List.prod_append, List.prod_singleton]

def blockFineIndex {n m : ℕ} (k : Fin n) (j : Fin m) : Fin (n * m) :=
  ⟨k * m + j, by
    calc
      k * m + j < k * m + m := Nat.add_lt_add_left j.isLt _
      _ = (k + 1) * m := by ring
      _ ≤ n * m := Nat.mul_le_mul_right m (Nat.succ_le_iff.mpr k.isLt)⟩

theorem uniformSubpath_nested_pointwise {a b : X} (p : Path a b)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (k : Fin n) (j : Fin m) (t) :
    uniformSubpath (uniformSubpath p n hn k) m hm j t =
      uniformSubpath p (n * m) (Nat.mul_pos hn hm) (blockFineIndex k j) t := by
  apply congrArg p
  apply Subtype.ext
  simp only [Set.Icc.coe_convexComb, uniformPoint_coe, Fin.val_castSucc,
    Fin.val_succ, blockFineIndex,
    Nat.cast_add, Nat.cast_one, Nat.cast_mul]
  field_simp
  ring

theorem uniformSubpath_nested_lies {a b : X} (p : Path a b) (i : Fin 2)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (k : Fin n)
    (hp : PathLiesIn U i (uniformSubpath p n hn k)) (j : Fin m) :
    PathLiesIn U i (uniformSubpath (uniformSubpath p n hn k) m hm j) := by
  intro t
  exact hp _

theorem uniformSubpath_zero_last_pointwise {a b : X} (p : Path a b)
    {m : ℕ} (hm : 0 < m) (t) :
    p.subpath (uniformPoint m hm 0) (uniformPoint m hm (Fin.last m)) t = p t := by
  apply congrArg p
  apply Subtype.ext
  simp only [Set.Icc.coe_convexComb, uniformPoint_coe, Fin.val_zero, Fin.val_last,
    Nat.cast_zero, zero_div]
  field_simp
  ring

theorem piecePathLoopClass_eq_nested_product
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    (i : Fin 2) {a b : CoverPiece U i} (p : Path a b) {m : ℕ} (hm : 0 < m) :
    piecePathLoopClass U x hx i p =
      (List.ofFn (fun j : Fin m =>
        piecePathLoopClass U x hx i (uniformSubpath p m hm j))).reverse.prod := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 :=
    ⟨m - 1, (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm.ne')).symm⟩
  let points : Fin (r + 1 + 1) → Set.Icc (0 : ℝ) 1 := uniformPoint (r + 1) (by omega)
  let paths := fun j : Fin (r + 1) => uniformSubpath p (r + 1) (by omega) j
  have hconcat := piecePathLoopClass_concat_nonempty U x hx i (p ∘ points) paths
  have H := Path.Homotopic.concat_subpath p points
  have hhom : piecePathLoopClass U x hx i (Path.concat (p ∘ points) paths) =
      piecePathLoopClass U x hx i
        (p.subpath (points 0) (points (Fin.last (r + 1)))) :=
    piecePathLoopClass_eq_of_homotopy U x hx i H.some
  have hend : piecePathLoopClass U x hx i
        (p.subpath (points 0) (points (Fin.last (r + 1)))) =
      piecePathLoopClass U x hx i p := by
    apply piecePathLoopClass_eq_of_pointwise U x hx i
    intro t
    exact uniformSubpath_zero_last_pointwise p (by omega) t
  rw [← hend, ← hhom]
  exact hconcat

@[simp]
theorem coarseIndex_blockFineIndex {n m : ℕ} (hm : 0 < m)
    (k : Fin n) (j : Fin m) : coarseIndex hm (blockFineIndex k j) = k := by
  apply Fin.ext
  simp only [coarseIndex, blockFineIndex]
  rw [mul_comm (k : ℕ) m]
  rw [Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

theorem refined_block_letter_eq_nested
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b : X} (p : Path a b) {n m : ℕ} {hn : 0 < n}
    (D : UniformCoverData U p n hn) (hm : 0 < m) (k : Fin n) (j : Fin m) :
    subdivisionLetter U x hx p (refineUniformCoverData U p D hm) (blockFineIndex k j) =
      Monoid.PushoutI.of (φ := coverDiagram U x hx) (D.label k)
        (piecePathLoopClass U x hx (D.label k)
          (uniformSubpath (pathInPiece U (D.label k) (uniformSubpath p n hn k) (D.lies k))
            m hm j)) := by
  let E := refineUniformCoverData U p D hm
  let fine := uniformSubpath p (n * m) (Nat.mul_pos hn hm) (blockFineIndex k j)
  have hFine : PathLiesIn U (D.label k) fine := by
    intro t
    rw [← uniformSubpath_nested_pointwise p hn hm k j t]
    exact D.lies k _
  calc
    subdivisionLetter U x hx p E (blockFineIndex k j) =
        coveredPathLetter U x hx (D.label k) fine hFine := by
      exact coveredPathLetter_eq_of_two_covers U x hx fine
        (E.label (blockFineIndex k j)) (D.label k) (E.lies _) hFine
    _ = Monoid.PushoutI.of (φ := coverDiagram U x hx) (D.label k)
        (piecePathLoopClass U x hx (D.label k)
          (uniformSubpath (pathInPiece U (D.label k) (uniformSubpath p n hn k) (D.lies k))
            m hm j)) := by
      unfold coveredPathLetter
      apply congrArg (Monoid.PushoutI.of (φ := coverDiagram U x hx) (D.label k))
      rw [pieceLoopClass_eq_piecePathLoopClass]
      apply piecePathLoopClass_eq_of_pointwise U x hx (D.label k)
      intro t
      apply Subtype.ext
      exact (uniformSubpath_nested_pointwise p hn hm k j t).symm

theorem subdivisionLetter_eq_refined_block
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b : X} (p : Path a b) {n m : ℕ} {hn : 0 < n}
    (D : UniformCoverData U p n hn) (hm : 0 < m) (k : Fin n) :
    subdivisionLetter U x hx p D k =
      (List.ofFn (fun j : Fin m => subdivisionLetter U x hx p
        (refineUniformCoverData U p D hm) (blockFineIndex k j))).reverse.prod := by
  simp only [subdivisionLetter, coveredPathLetter]
  rw [pieceLoopClass_eq_piecePathLoopClass]
  rw [piecePathLoopClass_eq_nested_product U x hx (D.label k) _ hm]
  rw [map_list_prod, List.map_reverse]
  apply congrArg List.prod
  apply congrArg List.reverse
  rw [List.map_ofFn]
  apply List.ofFn_inj.mpr
  funext j
  exact (refined_block_letter_eq_nested U x hx p D hm k j).symm

theorem reverse_prod_flatten {M : Type*} [Monoid M] (L : List (List M)) :
    L.flatten.reverse.prod = (L.map fun l => l.reverse.prod).reverse.prod := by
  rw [List.reverse_flatten, List.prod_flatten, List.map_reverse]
  simp only [List.map_map]
  change (List.map (fun l => l.reverse.prod) L).reverse.prod = _
  rfl

theorem subdivisionWord_refine
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b : X} (p : Path a b) {n m : ℕ} {hn : 0 < n}
    (D : UniformCoverData U p n hn) (hm : 0 < m) :
    subdivisionWord U x hx p D =
      subdivisionWord U x hx p (refineUniformCoverData U p D hm) := by
  unfold subdivisionWord
  conv_rhs =>
    rw [List.ofFn_mul, reverse_prod_flatten, List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.reverse
  apply List.ofFn_inj.mpr
  funext k
  exact subdivisionLetter_eq_refined_block U x hx p D hm k

def castUniformCoverData {a b : X} (p : Path a b) {n m : ℕ}
    {hn : 0 < n} {hm : 0 < m} (h : n = m) (D : UniformCoverData U p n hn) :
    UniformCoverData U p m hm := by
  subst m
  exact D

theorem subdivisionWord_cast
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b : X} (p : Path a b) {n m : ℕ} {hn : 0 < n} {hm : 0 < m}
    (h : n = m) (D : UniformCoverData U p n hn) :
    subdivisionWord U x hx p (castUniformCoverData U p (hm := hm) h D) =
      subdivisionWord U x hx p D := by
  subst m
  rfl

theorem subdivisionWord_independent
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b : X} (p : Path a b) {n m : ℕ} {hn : 0 < n} {hm : 0 < m}
    (D : UniformCoverData U p n hn) (E : UniformCoverData U p m hm) :
    subdivisionWord U x hx p D = subdivisionWord U x hx p E := by
  let D' := refineUniformCoverData U p D hm
  let E' := refineUniformCoverData U p E hn
  let E'' : UniformCoverData U p (n * m) (Nat.mul_pos hn hm) :=
    castUniformCoverData U p (Nat.mul_comm m n) E'
  calc
    subdivisionWord U x hx p D = subdivisionWord U x hx p D' :=
      subdivisionWord_refine U x hx p D hm
    _ = subdivisionWord U x hx p E'' :=
      subdivisionWord_eq_of_same_mesh U x hx p D' E''
    _ = subdivisionWord U x hx p E' :=
      subdivisionWord_cast U x hx p (Nat.mul_comm m n) E'
    _ = subdivisionWord U x hx p E :=
      (subdivisionWord_refine U x hx p E hn).symm

noncomputable def pathWord
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b : X} (p : Path a b) (hopen : ∀ i, IsOpen (U i))
    (hcover : U 0 ∪ U 1 = Set.univ) : CoverPushout U x hx :=
  let D := chooseUniformCoverData U p hopen hcover
  subdivisionWord U x hx p D.data

theorem pathWord_eq_subdivisionWord
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b : X} (p : Path a b) (hopen : ∀ i, IsOpen (U i))
    (hcover : U 0 ∪ U 1 = Set.univ) {n : ℕ} {hn : 0 < n}
    (D : UniformCoverData U p n hn) :
    pathWord U x hx p hopen hcover = subdivisionWord U x hx p D := by
  unfold pathWord
  exact subdivisionWord_independent U x hx p _ D

def reflCoverData (a : X) (i : Fin 2) (ha : a ∈ U i) :
    UniformCoverData U (Path.refl a) 1 (by omega) where
  label _ := i
  lies _ _ := ha

theorem pathWord_refl
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    (hopen : ∀ i, IsOpen (U i)) (hcover : U 0 ∪ U 1 = Set.univ) :
    pathWord U x hx (Path.refl x) hopen hcover = 1 := by
  rw [pathWord_eq_subdivisionWord U x hx _ hopen hcover (reflCoverData U x 0 hx.1)]
  unfold subdivisionWord subdivisionLetter coveredPathLetter
  simp only [List.ofFn_succ, List.ofFn_zero, List.reverse_singleton, List.prod_singleton]
  dsimp only [reflCoverData]
  have hsubpath : uniformSubpath (Path.refl x) 1 (by omega) 0 = Path.refl x := by
    apply Path.ext
    rfl
  have hsubpathLies :
      PathLiesIn U 0 (uniformSubpath (Path.refl x) 1 (by omega) 0) := by
    intro t
    change x ∈ U 0
    exact hx.1
  have hreflLies : PathLiesIn U 0 (Path.refl x) := fun _ => hx.1
  rw [pieceLoopClass_eq_of_path_eq U x hx 0 hsubpathLies hreflLies hsubpath]
  change Monoid.PushoutI.of (φ := coverDiagram U x hx) 0
    (pieceLoopClass U x hx 0 (Path.refl x) hreflLies) = 1
  rw [pieceLoopClass_refl U x hx 0 x hx.1, map_one]

theorem trans_uniform_first_pointwise {a b c : X} (p : Path a b) (q : Path b c)
    {n : ℕ} (hn : 0 < n) (k : Fin n) (t) :
    uniformSubpath (p.trans q) (n + n) (Nat.add_pos_left hn n) (Fin.castAdd n k) t =
      uniformSubpath p n hn k t := by
  let s := Set.Icc.convexComb
    (uniformPoint (n + n) (Nat.add_pos_left hn n) (Fin.castAdd n k).castSucc)
    (uniformPoint (n + n) (Nat.add_pos_left hn n) (Fin.castAdd n k).succ) t
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsFormula : (s : ℝ) = ((k : ℝ) + (t : ℝ)) / (n + n) := by
    dsimp [s]
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hs : (s : ℝ) ≤ 1 / 2 := by
    rw [hsFormula]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < n + n)).mpr
    have hk : (k : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_iff.mpr k.isLt
    nlinarith [t.property.2]
  change (p.trans q) s = _
  rw [Path.trans_apply, dif_pos hs]
  apply congrArg p
  apply Subtype.ext
  change 2 * (s : ℝ) =
    (Set.Icc.convexComb (uniformPoint n hn k.castSucc)
      (uniformPoint n hn k.succ) t : ℝ)
  rw [hsFormula]
  simp only [Set.Icc.coe_convexComb, uniformPoint_coe, Fin.val_castSucc, Fin.val_succ,
    Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem trans_uniform_second_pointwise {a b c : X} (p : Path a b) (q : Path b c)
    {n : ℕ} (hn : 0 < n) (k : Fin n) (t) :
    uniformSubpath (p.trans q) (n + n) (Nat.add_pos_left hn n) (Fin.natAdd n k) t =
      uniformSubpath q n hn k t := by
  let s := Set.Icc.convexComb
    (uniformPoint (n + n) (Nat.add_pos_left hn n) (Fin.natAdd n k).castSucc)
    (uniformPoint (n + n) (Nat.add_pos_left hn n) (Fin.natAdd n k).succ) t
  let r := Set.Icc.convexComb (uniformPoint n hn k.castSucc)
    (uniformPoint n hn k.succ) t
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsFormula : (s : ℝ) = (n + (k : ℝ) + (t : ℝ)) / (n + n) := by
    dsimp [s]
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hrFormula : (r : ℝ) = ((k : ℝ) + (t : ℝ)) / n := by
    dsimp [r]
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hs : 1 / 2 ≤ (s : ℝ) := by
    rw [hsFormula]
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < n + n)).mpr
    have hk : (0 : ℝ) ≤ k := by positivity
    nlinarith [t.property.1]
  have hsr : 2 * (s : ℝ) - 1 = (r : ℝ) := by
    rw [hsFormula, hrFormula]
    field_simp
    ring
  change (p.trans q) s = q r
  rw [← (p.trans q).extend_apply s.property, Path.extend_trans_of_half_le p q hs, hsr,
    q.extend_apply r.property]

def transUniformCoverData {a b c : X} (p : Path a b) (q : Path b c)
    {n : ℕ} {hn : 0 < n} (D : UniformCoverData U p n hn)
    (E : UniformCoverData U q n hn) :
    UniformCoverData U (p.trans q) (n + n) (Nat.add_pos_left hn n) where
  label := Fin.addCases D.label E.label
  lies k := by
    refine Fin.addCases (motive := fun k =>
      PathLiesIn U (Fin.addCases D.label E.label k)
        (uniformSubpath (p.trans q) (n + n) (Nat.add_pos_left hn n) k)) ?_ ?_ k
    · intro j t
      rw [trans_uniform_first_pointwise p q hn j t]
      simpa only [Fin.addCases_left] using D.lies j t
    · intro j t
      rw [trans_uniform_second_pointwise p q hn j t]
      simpa only [Fin.addCases_right] using E.lies j t

theorem subdivisionWord_trans
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b c : X} (p : Path a b) (q : Path b c) {n : ℕ} {hn : 0 < n}
    (D : UniformCoverData U p n hn) (E : UniformCoverData U q n hn) :
    subdivisionWord U x hx (p.trans q) (transUniformCoverData U p q D E) =
      subdivisionWord U x hx q E * subdivisionWord U x hx p D := by
  unfold subdivisionWord
  rw [List.ofFn_add, List.reverse_append, List.prod_append]
  congr 1
  · apply congrArg List.prod
    apply congrArg List.reverse
    apply List.ofFn_inj.mpr
    funext k
    unfold subdivisionLetter
    simp only [transUniformCoverData, Fin.addCases_right]
    apply coveredPathLetter_eq_of_pointwise U x hx (E.label k)
    intro t
    exact trans_uniform_second_pointwise p q hn k t
  · apply congrArg List.prod
    apply congrArg List.reverse
    apply List.ofFn_inj.mpr
    funext k
    have hcast :
        Fin.castLE (Nat.le_add_right n n) k = Fin.castAdd n k := by
      apply Fin.ext
      rfl
    rw [hcast]
    unfold subdivisionLetter
    simp only [transUniformCoverData, Fin.addCases_left]
    apply coveredPathLetter_eq_of_pointwise U x hx (D.label k)
    intro t
    exact trans_uniform_first_pointwise p q hn k t

theorem pathWord_trans
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b c : X} (p : Path a b) (q : Path b c)
    (hopen : ∀ i, IsOpen (U i)) (hcover : U 0 ∪ U 1 = Set.univ) :
    pathWord U x hx (p.trans q) hopen hcover =
      pathWord U x hx q hopen hcover * pathWord U x hx p hopen hcover := by
  let DP := chooseUniformCoverData U p hopen hcover
  let DQ := chooseUniformCoverData U q hopen hcover
  let P' := refineUniformCoverData U p DP.data DQ.positive
  let Q'₀ := refineUniformCoverData U q DQ.data DP.positive
  let Q' : UniformCoverData U q (DP.n * DQ.n) (Nat.mul_pos DP.positive DQ.positive) :=
    castUniformCoverData U q (Nat.mul_comm DQ.n DP.n) Q'₀
  calc
    pathWord U x hx (p.trans q) hopen hcover =
        subdivisionWord U x hx (p.trans q) (transUniformCoverData U p q P' Q') :=
      pathWord_eq_subdivisionWord U x hx _ hopen hcover _
    _ = subdivisionWord U x hx q Q' * subdivisionWord U x hx p P' :=
      subdivisionWord_trans U x hx p q P' Q'
    _ = pathWord U x hx q hopen hcover * pathWord U x hx p hopen hcover := by
      rw [pathWord_eq_subdivisionWord U x hx q hopen hcover Q',
        pathWord_eq_subdivisionWord U x hx p hopen hcover P']

def uniformSegmentPoint (n : ℕ) (hn : 0 < n) (k : Fin n) (t : I) : I :=
  Set.Icc.convexComb (uniformPoint n hn k.castSucc) (uniformPoint n hn k.succ) t

theorem continuous_uniformSegmentPoint (n : ℕ) (hn : 0 < n) (k : Fin n) :
    Continuous (uniformSegmentPoint n hn k) :=
  Set.Icc.continuous_convexComb _ _

def uniformSegmentPath (n : ℕ) (hn : 0 < n) (k : Fin n) :
    Path (uniformPoint n hn k.castSucc) (uniformPoint n hn k.succ) where
  toFun := uniformSegmentPoint n hn k
  continuous_toFun := continuous_uniformSegmentPoint n hn k
  source' := by simp [uniformSegmentPoint]
  target' := by simp [uniformSegmentPoint]

theorem uniformPoint_castSucc_le_succ (n : ℕ) (hn : 0 < n) (k : Fin n) :
    uniformPoint n hn k.castSucc ≤ uniformPoint n hn k.succ := by
  change ((k : ℝ) / n) ≤ ((k + 1 : ℕ) : ℝ) / n
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity)

theorem uniformSegmentPoint_mem (n : ℕ) (hn : 0 < n) (k : Fin n) (t : I) :
    uniformSegmentPoint n hn k t ∈
      Set.Icc (uniformPoint n hn k.castSucc) (uniformPoint n hn k.succ) := by
  have hend := uniformPoint_castSucc_le_succ n hn k
  have hendReal : (uniformPoint n hn k.castSucc : ℝ) ≤
      (uniformPoint n hn k.succ : ℝ) := hend
  constructor
  · change (uniformPoint n hn k.castSucc : ℝ) ≤ (uniformSegmentPoint n hn k t : ℝ)
    rw [uniformSegmentPoint, Set.Icc.coe_convexComb]
    nlinarith [t.property.1, t.property.2, hendReal]
  · change (uniformSegmentPoint n hn k t : ℝ) ≤ (uniformPoint n hn k.succ : ℝ)
    rw [uniformSegmentPoint, Set.Icc.coe_convexComb]
    nlinarith [t.property.1, t.property.2, hendReal]

structure HomotopyCoverData {a b : X} {p q : Path a b} (H : p.Homotopy q)
    (n : ℕ) (hn : 0 < n) where
  label : Fin n → Fin n → Fin 2
  lies : ∀ r c (z : I × I),
    z.1 ∈ Set.Icc (uniformPoint n hn r.castSucc) (uniformPoint n hn r.succ) →
    z.2 ∈ Set.Icc (uniformPoint n hn c.castSucc) (uniformPoint n hn c.succ) →
    H z ∈ U (label r c)

theorem exists_homotopyCoverData {a b : X} {p q : Path a b} (H : p.Homotopy q)
    (hopen : ∀ i, IsOpen (U i)) (hcover : U 0 ∪ U 1 = Set.univ) :
    ∃ n : ℕ, ∃ hn : 0 < n, Nonempty (HomotopyCoverData U H n hn) := by
  rcases uniform_square_cover
      (c := fun i => H ⁻¹' U i)
      (fun i => (hopen i).preimage H.continuous_toFun) (by
        intro z _
        have hz : H z ∈ U 0 ∪ U 1 := by rw [hcover]; trivial
        rcases hz with hz | hz
        · exact Set.mem_iUnion.mpr ⟨0, hz⟩
        · exact Set.mem_iUnion.mpr ⟨1, hz⟩) with ⟨n, hn, hcells⟩
  refine ⟨n, hn, ⟨{
    label := fun r c => Classical.choose (hcells r c)
    lies := fun r c z hr hc => Classical.choose_spec (hcells r c) ⟨hr, hc⟩ }⟩⟩

def horizontalGridPath {a b : X} {p q : Path a b} (H : p.Homotopy q)
    (n : ℕ) (hn : 0 < n) (r : Fin (n + 1)) (c : Fin n) :
    Path (H (uniformPoint n hn r, uniformPoint n hn c.castSucc))
      (H (uniformPoint n hn r, uniformPoint n hn c.succ)) :=
  uniformSubpath (H.eval (uniformPoint n hn r)) n hn c

def verticalGridPath {a b : X} {p q : Path a b} (H : p.Homotopy q)
    (n : ℕ) (hn : 0 < n) (r : Fin n) (c : Fin (n + 1)) :
    Path (H (uniformPoint n hn r.castSucc, uniformPoint n hn c))
      (H (uniformPoint n hn r.succ, uniformPoint n hn c)) :=
  (H.toHomotopy.evalAt (uniformPoint n hn c)).subpath
    (uniformPoint n hn r.castSucc) (uniformPoint n hn r.succ)

theorem horizontalGridPath_lies_bottom {a b : X} {p q : Path a b}
    (H : p.Homotopy q) {n : ℕ} {hn : 0 < n} (D : HomotopyCoverData U H n hn)
    (r c : Fin n) :
    PathLiesIn U (D.label r c) (horizontalGridPath H n hn r.castSucc c) := by
  intro t
  exact D.lies r c _ ⟨le_rfl, uniformPoint_castSucc_le_succ n hn r⟩
    (uniformSegmentPoint_mem n hn c t)

theorem horizontalGridPath_lies_top {a b : X} {p q : Path a b}
    (H : p.Homotopy q) {n : ℕ} {hn : 0 < n} (D : HomotopyCoverData U H n hn)
    (r c : Fin n) :
    PathLiesIn U (D.label r c) (horizontalGridPath H n hn r.succ c) := by
  intro t
  exact D.lies r c _ ⟨uniformPoint_castSucc_le_succ n hn r, le_rfl⟩
    (uniformSegmentPoint_mem n hn c t)

theorem verticalGridPath_lies_left {a b : X} {p q : Path a b}
    (H : p.Homotopy q) {n : ℕ} {hn : 0 < n} (D : HomotopyCoverData U H n hn)
    (r c : Fin n) :
    PathLiesIn U (D.label r c) (verticalGridPath H n hn r c.castSucc) := by
  intro t
  exact D.lies r c _ (uniformSegmentPoint_mem n hn r t)
    ⟨le_rfl, uniformPoint_castSucc_le_succ n hn c⟩

theorem verticalGridPath_lies_right {a b : X} {p q : Path a b}
    (H : p.Homotopy q) {n : ℕ} {hn : 0 < n} (D : HomotopyCoverData U H n hn)
    (r c : Fin n) :
    PathLiesIn U (D.label r c) (verticalGridPath H n hn r c.succ) := by
  intro t
  exact D.lies r c _ (uniformSegmentPoint_mem n hn r t)
    ⟨uniformPoint_castSucc_le_succ n hn c, le_rfl⟩

def gridRowHomotopy {a b : X} {p q : Path a b} (H : p.Homotopy q)
    (n : ℕ) (hn : 0 < n) (r : Fin n) :
    (H.eval (uniformPoint n hn r.castSucc)).toContinuousMap.Homotopy
      (H.eval (uniformPoint n hn r.succ)).toContinuousMap where
  toFun z := H (uniformSegmentPoint n hn r z.1, z.2)
  continuous_toFun := H.continuous_toFun.comp
    ((continuous_uniformSegmentPoint n hn r).comp continuous_fst |>.prodMk continuous_snd)
  map_zero_left t := by
    simp [uniformSegmentPoint]
  map_one_left t := by
    simp [uniformSegmentPoint]

theorem gridCell_boundary_homotopic {a b : X} {p q : Path a b}
    (H : p.Homotopy q) (n : ℕ) (hn : 0 < n) (r c : Fin n) :
    ((horizontalGridPath H n hn r.castSucc c).trans
      (verticalGridPath H n hn r c.succ)).Homotopic
    ((verticalGridPath H n hn r c.castSucc).trans
      (horizontalGridPath H n hn r.succ c)) := by
  let K := gridRowHomotopy H n hn r
  let parameter := uniformSegmentPath n hn c
  let lhs := (parameter.map (H.eval (uniformPoint n hn r.castSucc)).continuous).trans
    (K.evalAt (uniformPoint n hn c.succ))
  let rhs := (K.evalAt (uniformPoint n hn c.castSucc)).trans
    (parameter.map (H.eval (uniformPoint n hn r.succ)).continuous)
  have h : lhs.Homotopic rhs := Path.Homotopic.map_trans_evalAt K parameter
  have hs : H (uniformPoint n hn r.castSucc, uniformPoint n hn c.castSucc) =
      (H.eval (uniformPoint n hn r.castSucc)) (uniformPoint n hn c.castSucc) := rfl
  have ht : H (uniformPoint n hn r.succ, uniformPoint n hn c.succ) =
      (H.eval (uniformPoint n hn r.succ)) (uniformPoint n hn c.succ) := rfl
  have hc := h.pathCast hs ht
  have hlhs : lhs.cast hs ht =
      (horizontalGridPath H n hn r.castSucc c).trans
        (verticalGridPath H n hn r c.succ) := by
    apply Path.ext
    rfl
  have hrhs : rhs.cast hs ht =
      (verticalGridPath H n hn r c.castSucc).trans
        (horizontalGridPath H n hn r.succ c) := by
    apply Path.ext
    rfl
  rwa [hlhs, hrhs] at hc

def gridCellPieceHomotopy {a b : X} {p q : Path a b} (H : p.Homotopy q)
    {n : ℕ} {hn : 0 < n} (D : HomotopyCoverData U H n hn) (r c : Fin n) :
    (pathInPiece U (D.label r c) (horizontalGridPath H n hn r.castSucc c)
      (horizontalGridPath_lies_bottom U H D r c)).toContinuousMap.Homotopy
    (pathInPiece U (D.label r c) (horizontalGridPath H n hn r.succ c)
      (horizontalGridPath_lies_top U H D r c)).toContinuousMap where
  toFun z := ⟨H (uniformSegmentPoint n hn r z.1, uniformSegmentPoint n hn c z.2),
    D.lies r c _ (uniformSegmentPoint_mem n hn r z.1)
      (uniformSegmentPoint_mem n hn c z.2)⟩
  continuous_toFun := Continuous.subtype_mk
    (H.continuous_toFun.comp
      ((continuous_uniformSegmentPoint n hn r).comp continuous_fst |>.prodMk
        ((continuous_uniformSegmentPoint n hn c).comp continuous_snd))) _
  map_zero_left t := by
    apply Subtype.ext
    change H (uniformSegmentPoint n hn r 0, uniformSegmentPoint n hn c t) =
      horizontalGridPath H n hn r.castSucc c t
    rw [show uniformSegmentPoint n hn r 0 = uniformPoint n hn r.castSucc by
      simp [uniformSegmentPoint]]
    rfl
  map_one_left t := by
    apply Subtype.ext
    change H (uniformSegmentPoint n hn r 1, uniformSegmentPoint n hn c t) =
      horizontalGridPath H n hn r.succ c t
    rw [show uniformSegmentPoint n hn r 1 = uniformPoint n hn r.succ by
      simp [uniformSegmentPoint]]
    rfl

theorem gridCell_piece_boundary_homotopic {a b : X} {p q : Path a b}
    (H : p.Homotopy q) {n : ℕ} {hn : 0 < n} (D : HomotopyCoverData U H n hn)
    (r c : Fin n) :
    ((pathInPiece U (D.label r c) (horizontalGridPath H n hn r.castSucc c)
        (horizontalGridPath_lies_bottom U H D r c)).trans
      (pathInPiece U (D.label r c) (verticalGridPath H n hn r c.succ)
        (verticalGridPath_lies_right U H D r c))).Homotopic
    ((pathInPiece U (D.label r c) (verticalGridPath H n hn r c.castSucc)
        (verticalGridPath_lies_left U H D r c)).trans
      (pathInPiece U (D.label r c) (horizontalGridPath H n hn r.succ c)
        (horizontalGridPath_lies_top U H D r c))) := by
  let K := gridCellPieceHomotopy U H D r c
  have h := Path.Homotopic.map_trans_evalAt K Path.id
  have hs :
      (⟨H (uniformPoint n hn r.castSucc, uniformPoint n hn c.castSucc),
        D.lies r c _ ⟨le_rfl, uniformPoint_castSucc_le_succ n hn r⟩
          ⟨le_rfl, uniformPoint_castSucc_le_succ n hn c⟩⟩ : CoverPiece U (D.label r c)) =
      (pathInPiece U (D.label r c) (horizontalGridPath H n hn r.castSucc c)
        (horizontalGridPath_lies_bottom U H D r c)) 0 := by
    apply Subtype.ext
    change H (uniformPoint n hn r.castSucc, uniformPoint n hn c.castSucc) =
      H (uniformPoint n hn r.castSucc, uniformSegmentPoint n hn c 0)
    simp [uniformSegmentPoint]
  have ht :
      (⟨H (uniformPoint n hn r.succ, uniformPoint n hn c.succ),
        D.lies r c _ ⟨uniformPoint_castSucc_le_succ n hn r, le_rfl⟩
          ⟨uniformPoint_castSucc_le_succ n hn c, le_rfl⟩⟩ : CoverPiece U (D.label r c)) =
      (pathInPiece U (D.label r c) (horizontalGridPath H n hn r.succ c)
        (horizontalGridPath_lies_top U H D r c)) 1 := by
    apply Subtype.ext
    change H (uniformPoint n hn r.succ, uniformPoint n hn c.succ) =
      H (uniformPoint n hn r.succ, uniformSegmentPoint n hn c 1)
    simp [uniformSegmentPoint]
  have hc := h.pathCast hs ht
  have hbottom (t : I) :
      ((Path.id.map
        (pathInPiece U (D.label r c) (horizontalGridPath H n hn r.castSucc c)
          (horizontalGridPath_lies_bottom U H D r c)).continuous) t).val =
      (pathInPiece U (D.label r c) (horizontalGridPath H n hn r.castSucc c)
        (horizontalGridPath_lies_bottom U H D r c) t).val := by
    rfl
  have hright (t : I) :
      (K.evalAt 1 t).val =
      (pathInPiece U (D.label r c) (verticalGridPath H n hn r c.succ)
        (verticalGridPath_lies_right U H D r c) t).val := by
    change H (uniformSegmentPoint n hn r t, uniformSegmentPoint n hn c 1) =
      verticalGridPath H n hn r c.succ t
    rw [show uniformSegmentPoint n hn c 1 = uniformPoint n hn c.succ by
      simp [uniformSegmentPoint]]
    rfl
  have hleft (t : I) :
      (K.evalAt 0 t).val =
      (pathInPiece U (D.label r c) (verticalGridPath H n hn r c.castSucc)
        (verticalGridPath_lies_left U H D r c) t).val := by
    change H (uniformSegmentPoint n hn r t, uniformSegmentPoint n hn c 0) =
      verticalGridPath H n hn r c.castSucc t
    rw [show uniformSegmentPoint n hn c 0 = uniformPoint n hn c.castSucc by
      simp [uniformSegmentPoint]]
    rfl
  have htop (t : I) :
      ((Path.id.map
        (pathInPiece U (D.label r c) (horizontalGridPath H n hn r.succ c)
          (horizontalGridPath_lies_top U H D r c)).continuous) t).val =
      (pathInPiece U (D.label r c) (horizontalGridPath H n hn r.succ c)
        (horizontalGridPath_lies_top U H D r c) t).val := by
    rfl
  have hlhs :
      (((Path.id.map
        (pathInPiece U (D.label r c) (horizontalGridPath H n hn r.castSucc c)
          (horizontalGridPath_lies_bottom U H D r c)).continuous).trans
        (K.evalAt 1)).cast hs ht) =
      (pathInPiece U (D.label r c) (horizontalGridPath H n hn r.castSucc c)
          (horizontalGridPath_lies_bottom U H D r c)).trans
        (pathInPiece U (D.label r c) (verticalGridPath H n hn r c.succ)
          (verticalGridPath_lies_right U H D r c)) := by
    apply Path.ext
    funext t
    apply Subtype.ext
    change
      (((Path.id.map
        (pathInPiece U (D.label r c) (horizontalGridPath H n hn r.castSucc c)
          (horizontalGridPath_lies_bottom U H D r c)).continuous).trans
        (K.evalAt 1)) t).val =
      (((pathInPiece U (D.label r c) (horizontalGridPath H n hn r.castSucc c)
          (horizontalGridPath_lies_bottom U H D r c)).trans
        (pathInPiece U (D.label r c) (verticalGridPath H n hn r c.succ)
          (verticalGridPath_lies_right U H D r c))) t).val
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact hbottom _
    · exact hright _
  have hrhs :
      (((K.evalAt 0).trans
        (Path.id.map
          (pathInPiece U (D.label r c) (horizontalGridPath H n hn r.succ c)
            (horizontalGridPath_lies_top U H D r c)).continuous)).cast hs ht) =
      (pathInPiece U (D.label r c) (verticalGridPath H n hn r c.castSucc)
          (verticalGridPath_lies_left U H D r c)).trans
        (pathInPiece U (D.label r c) (horizontalGridPath H n hn r.succ c)
          (horizontalGridPath_lies_top U H D r c)) := by
    apply Path.ext
    funext t
    apply Subtype.ext
    change
      (((K.evalAt 0).trans
        (Path.id.map
          (pathInPiece U (D.label r c) (horizontalGridPath H n hn r.succ c)
            (horizontalGridPath_lies_top U H D r c)).continuous)) t).val =
      (((pathInPiece U (D.label r c) (verticalGridPath H n hn r c.castSucc)
          (verticalGridPath_lies_left U H D r c)).trans
        (pathInPiece U (D.label r c) (horizontalGridPath H n hn r.succ c)
          (horizontalGridPath_lies_top U H D r c))) t).val
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact hleft _
    · exact htop _
  rwa [hlhs, hrhs] at hc

theorem gridCell_relation
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b : X} {p q : Path a b} (H : p.Homotopy q) {n : ℕ} {hn : 0 < n}
    (D : HomotopyCoverData U H n hn) (r c : Fin n) :
    coveredPathLetter U x hx (D.label r c) (verticalGridPath H n hn r c.succ)
        (verticalGridPath_lies_right U H D r c) *
      coveredPathLetter U x hx (D.label r c) (horizontalGridPath H n hn r.castSucc c)
        (horizontalGridPath_lies_bottom U H D r c) =
    coveredPathLetter U x hx (D.label r c) (horizontalGridPath H n hn r.succ c)
        (horizontalGridPath_lies_top U H D r c) *
      coveredPathLetter U x hx (D.label r c) (verticalGridPath H n hn r c.castSucc)
        (verticalGridPath_lies_left U H D r c) := by
  simp only [coveredPathLetter, ← map_mul]
  rw [pieceLoopClass_eq_piecePathLoopClass, pieceLoopClass_eq_piecePathLoopClass,
    pieceLoopClass_eq_piecePathLoopClass, pieceLoopClass_eq_piecePathLoopClass,
    ← piecePathLoopClass_trans, ← piecePathLoopClass_trans]
  apply congrArg (Monoid.PushoutI.of (φ := coverDiagram U x hx) (D.label r c))
  exact piecePathLoopClass_eq_of_homotopy U x hx (D.label r c)
    (gridCell_piece_boundary_homotopic U H D r c).some

theorem telescope_reverse_prod {G : Type*} [Monoid G] {n : ℕ}
    (bottom top : Fin n → G) (vertical : Fin (n + 1) → G)
    (hcell : ∀ k, vertical k.succ * bottom k = top k * vertical k.castSucc) :
    vertical (Fin.last n) * (List.ofFn bottom).reverse.prod =
      (List.ofFn top).reverse.prod * vertical 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [List.ofFn_succ_last, List.reverse_append, List.reverse_singleton,
        List.prod_append, List.prod_singleton]
      calc
        vertical (Fin.last (n + 1)) *
            (bottom (Fin.last n) * (List.ofFn fun k => bottom k.castSucc).reverse.prod) =
          (vertical (Fin.last (n + 1)) * bottom (Fin.last n)) *
            (List.ofFn fun k => bottom k.castSucc).reverse.prod := by rw [mul_assoc]
        _ = (top (Fin.last n) * vertical (Fin.last n).castSucc) *
            (List.ofFn fun k => bottom k.castSucc).reverse.prod := by
              rw [← Fin.succ_last, hcell]
        _ = top (Fin.last n) *
            (vertical (Fin.last n).castSucc *
              (List.ofFn fun k => bottom k.castSucc).reverse.prod) := by rw [mul_assoc]
        _ = top (Fin.last n) *
            ((List.ofFn fun k => top k.castSucc).reverse.prod * vertical 0) := by
              rw [ih (fun k => bottom k.castSucc) (fun k => top k.castSucc)
                (fun k => vertical k.castSucc) (fun k => hcell k.castSucc)]
              congr 3
        _ = (top (Fin.last n) * (List.ofFn fun k => top k.castSucc).reverse.prod) *
            vertical 0 := by rw [mul_assoc]

def gridBottomLetter
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b : X} {p q : Path a b} (H : p.Homotopy q) {n : ℕ} {hn : 0 < n}
    (D : HomotopyCoverData U H n hn) (r c : Fin n) : CoverPushout U x hx :=
  coveredPathLetter U x hx (D.label r c) (horizontalGridPath H n hn r.castSucc c)
    (horizontalGridPath_lies_bottom U H D r c)

def gridTopLetter
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b : X} {p q : Path a b} (H : p.Homotopy q) {n : ℕ} {hn : 0 < n}
    (D : HomotopyCoverData U H n hn) (r c : Fin n) : CoverPushout U x hx :=
  coveredPathLetter U x hx (D.label r c) (horizontalGridPath H n hn r.succ c)
    (horizontalGridPath_lies_top U H D r c)

def gridLeftLetter
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b : X} {p q : Path a b} (H : p.Homotopy q) {n : ℕ} {hn : 0 < n}
    (D : HomotopyCoverData U H n hn) (r c : Fin n) : CoverPushout U x hx :=
  coveredPathLetter U x hx (D.label r c) (verticalGridPath H n hn r c.castSucc)
    (verticalGridPath_lies_left U H D r c)

def gridRightLetter
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b : X} {p q : Path a b} (H : p.Homotopy q) {n : ℕ} {hn : 0 < n}
    (D : HomotopyCoverData U H n hn) (r c : Fin n) : CoverPushout U x hx :=
  coveredPathLetter U x hx (D.label r c) (verticalGridPath H n hn r c.succ)
    (verticalGridPath_lies_right U H D r c)

def verticalVertexLetter
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b : X} {p q : Path a b} (H : p.Homotopy q) {n : ℕ} (hn : 0 < n)
    (D : HomotopyCoverData U H n hn) (r : Fin n) : Fin (n + 1) → CoverPushout U x hx :=
  Fin.cases (gridLeftLetter U x hx H D r ⟨0, hn⟩)
    (fun c => gridRightLetter U x hx H D r c)

@[simp]
theorem verticalVertexLetter_succ
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b : X} {p q : Path a b} (H : p.Homotopy q) {n : ℕ} (hn : 0 < n)
    (D : HomotopyCoverData U H n hn) (r c : Fin n) :
    verticalVertexLetter U x hx H hn D r c.succ = gridRightLetter U x hx H D r c :=
  Fin.cases_succ c

theorem verticalVertexLetter_castSucc
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b : X} {p q : Path a b} (H : p.Homotopy q) {n : ℕ} (hn : 0 < n)
    (D : HomotopyCoverData U H n hn) (r c : Fin n) :
    verticalVertexLetter U x hx H hn D r c.castSucc = gridLeftLetter U x hx H D r c := by
  cases n with
  | zero => omega
  | succ m =>
      refine Fin.cases ?_ (fun j => ?_) c
      · rfl
      · unfold verticalVertexLetter gridRightLetter gridLeftLetter
        simp only [Fin.castSucc_succ, Fin.cases_succ]
        exact coveredPathLetter_eq_of_two_covers U x hx
          (verticalGridPath H (m + 1) hn r j.castSucc.succ)
          (D.label r j.castSucc) (D.label r j.succ)
          (verticalGridPath_lies_right U H D r j.castSucc)
          (by simpa only [Fin.castSucc_succ] using
            verticalGridPath_lies_left U H D r j.succ)

theorem gridCell_vertex_relation
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b : X} {p q : Path a b} (H : p.Homotopy q) {n : ℕ} (hn : 0 < n)
    (D : HomotopyCoverData U H n hn) (r c : Fin n) :
    verticalVertexLetter U x hx H hn D r c.succ * gridBottomLetter U x hx H D r c =
      gridTopLetter U x hx H D r c *
        verticalVertexLetter U x hx H hn D r c.castSucc := by
  rw [verticalVertexLetter_succ, verticalVertexLetter_castSucc]
  exact gridCell_relation U x hx H D r c

theorem coveredPathLetter_refl
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    (i : Fin 2) (a : X) (ha : a ∈ U i) :
    coveredPathLetter U x hx i (Path.refl a) (fun _ => ha) = 1 := by
  unfold coveredPathLetter
  rw [pieceLoopClass_refl U x hx i a ha, map_one]

theorem coveredPathLetter_eq_one_of_constant
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b : X} (i : Fin 2) (p : Path a b) (hp : PathLiesIn U i p)
    (z : X) (h : ∀ t, p t = z) : coveredPathLetter U x hx i p hp = 1 := by
  have hz : z ∈ U i := by rw [← h 0]; exact hp 0
  calc
    coveredPathLetter U x hx i p hp =
        coveredPathLetter U x hx i (Path.refl z) (fun _ => hz) := by
      apply coveredPathLetter_eq_of_pointwise U x hx i
      intro t
      exact h t
    _ = 1 := coveredPathLetter_refl U x hx i z hz

theorem uniformPoint_zero (n : ℕ) (hn : 0 < n) :
    uniformPoint n hn (0 : Fin (n + 1)) = 0 := by
  apply Subtype.ext
  simp [uniformPoint]

theorem uniformPoint_last (n : ℕ) (hn : 0 < n) :
    uniformPoint n hn (Fin.last n) = 1 := by
  apply Subtype.ext
  simp [uniformPoint, Nat.ne_of_gt hn]

theorem verticalGridPath_zero_pointwise {a b : X} {p q : Path a b}
    (H : p.Homotopy q) (n : ℕ) (hn : 0 < n) (r : Fin n) (t : I) :
    verticalGridPath H n hn r 0 t = a := by
  change H (uniformSegmentPoint n hn r t, uniformPoint n hn 0) = a
  rw [uniformPoint_zero]
  exact H.source _

theorem verticalGridPath_one_pointwise {a b : X} {p q : Path a b}
    (H : p.Homotopy q) (n : ℕ) (hn : 0 < n) (r : Fin n) (t : I) :
    verticalGridPath H n hn r (Fin.last n) t = b := by
  change H (uniformSegmentPoint n hn r t, uniformPoint n hn (Fin.last n)) = b
  rw [uniformPoint_last]
  exact H.target _

theorem verticalVertexLetter_zero
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b : X} {p q : Path a b} (H : p.Homotopy q) {n : ℕ} (hn : 0 < n)
    (D : HomotopyCoverData U H n hn) (r : Fin n) :
    verticalVertexLetter U x hx H hn D r 0 = 1 := by
  unfold verticalVertexLetter gridLeftLetter
  rw [Fin.cases_zero]
  apply coveredPathLetter_eq_one_of_constant U x hx
  exact verticalGridPath_zero_pointwise H n hn r

theorem verticalVertexLetter_last
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b : X} {p q : Path a b} (H : p.Homotopy q) {n : ℕ} (hn : 0 < n)
    (D : HomotopyCoverData U H n hn) (r : Fin n) :
    verticalVertexLetter U x hx H hn D r (Fin.last n) = 1 := by
  cases n with
  | zero => omega
  | succ m =>
      rw [← Fin.succ_last, verticalVertexLetter_succ]
      unfold gridRightLetter
      apply coveredPathLetter_eq_one_of_constant U x hx
      intro t
      rw [Fin.succ_last]
      exact verticalGridPath_one_pointwise H (m + 1) hn r t

def homotopyBottomCoverData {a b : X} {p q : Path a b} (H : p.Homotopy q)
    {n : ℕ} {hn : 0 < n} (D : HomotopyCoverData U H n hn) (r : Fin n) :
    UniformCoverData U (H.eval (uniformPoint n hn r.castSucc)) n hn where
  label := D.label r
  lies c := horizontalGridPath_lies_bottom U H D r c

def homotopyTopCoverData {a b : X} {p q : Path a b} (H : p.Homotopy q)
    {n : ℕ} {hn : 0 < n} (D : HomotopyCoverData U H n hn) (r : Fin n) :
    UniformCoverData U (H.eval (uniformPoint n hn r.succ)) n hn where
  label := D.label r
  lies c := horizontalGridPath_lies_top U H D r c

theorem gridRow_words_equal
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b : X} {p q : Path a b} (H : p.Homotopy q) {n : ℕ} (hn : 0 < n)
    (D : HomotopyCoverData U H n hn) (r : Fin n) :
    (List.ofFn (gridBottomLetter U x hx H D r)).reverse.prod =
      (List.ofFn (gridTopLetter U x hx H D r)).reverse.prod := by
  have htel := telescope_reverse_prod
    (gridBottomLetter U x hx H D r) (gridTopLetter U x hx H D r)
    (verticalVertexLetter U x hx H hn D r)
    (gridCell_vertex_relation U x hx H hn D r)
  rw [verticalVertexLetter_last U x hx H hn D r,
    verticalVertexLetter_zero U x hx H hn D r, one_mul, mul_one] at htel
  exact htel

theorem pathWord_adjacent_homotopy_rows
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b : X} {p q : Path a b} (H : p.Homotopy q) {n : ℕ} (hn : 0 < n)
    (D : HomotopyCoverData U H n hn) (r : Fin n)
    (hopen : ∀ i, IsOpen (U i)) (hcover : U 0 ∪ U 1 = Set.univ) :
    pathWord U x hx (H.eval (uniformPoint n hn r.castSucc)) hopen hcover =
      pathWord U x hx (H.eval (uniformPoint n hn r.succ)) hopen hcover := by
  rw [pathWord_eq_subdivisionWord U x hx _ hopen hcover
      (homotopyBottomCoverData U H D r),
    pathWord_eq_subdivisionWord U x hx _ hopen hcover
      (homotopyTopCoverData U H D r)]
  change (List.ofFn (gridBottomLetter U x hx H D r)).reverse.prod =
    (List.ofFn (gridTopLetter U x hx H D r)).reverse.prod
  exact gridRow_words_equal U x hx H hn D r

theorem fin_chain_eq {α : Sort*} {n : ℕ} (f : Fin (n + 1) → α)
    (h : ∀ k : Fin n, f k.castSucc = f k.succ) : f 0 = f (Fin.last n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      calc
        f 0 = f (Fin.last n).castSucc :=
          ih (fun k => f k.castSucc) (fun k => h k.castSucc)
        _ = f (Fin.last n).succ := h (Fin.last n)
        _ = f (Fin.last (n + 1)) := by rw [Fin.succ_last]

theorem pathWord_eq_of_homotopy
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b : X} {p q : Path a b} (H : p.Homotopy q)
    (hopen : ∀ i, IsOpen (U i)) (hcover : U 0 ∪ U 1 = Set.univ) :
    pathWord U x hx p hopen hcover = pathWord U x hx q hopen hcover := by
  rcases exists_homotopyCoverData U H hopen hcover with ⟨n, hn, ⟨D⟩⟩
  have hrows := fin_chain_eq
    (fun r : Fin (n + 1) => pathWord U x hx (H.eval (uniformPoint n hn r)) hopen hcover)
    (pathWord_adjacent_homotopy_rows U x hx H hn D · hopen hcover)
  simpa only [uniformPoint_zero, uniformPoint_last, Path.Homotopy.eval_zero,
    Path.Homotopy.eval_one] using hrows

noncomputable def pathWordClass
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    (hopen : ∀ i, IsOpen (U i)) (hcover : U 0 ∪ U 1 = Set.univ)
    (g : FundamentalGroup X x) : CoverPushout U x hx :=
  Quotient.lift (fun p : Path x x => pathWord U x hx p hopen hcover)
    (fun p q (h : Path.Homotopic p q) =>
      pathWord_eq_of_homotopy U x hx h.some hopen hcover) g

@[simp]
theorem pathWordClass_mk
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    (hopen : ∀ i, IsOpen (U i)) (hcover : U 0 ∪ U 1 = Set.univ) (p : Path x x) :
    pathWordClass U x hx hopen hcover (Path.Homotopic.Quotient.mk p) =
      pathWord U x hx p hopen hcover := rfl

noncomputable def fundamentalGroupToCoverPushout
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    (hopen : ∀ i, IsOpen (U i)) (hcover : U 0 ∪ U 1 = Set.univ) :
    FundamentalGroup X x →* CoverPushout U x hx where
  toFun := pathWordClass U x hx hopen hcover
  map_one' := pathWord_refl U x hx hopen hcover
  map_mul' g h := by
    induction g, h using Path.Homotopic.Quotient.ind₂ with
    | mk p q =>
        exact pathWord_trans U x hx q p hopen hcover

theorem pathWord_eq_coveredPathLetter
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b : X} (p : Path a b) (i : Fin 2) (hp : PathLiesIn U i p)
    (hopen : ∀ i, IsOpen (U i)) (hcover : U 0 ∪ U 1 = Set.univ) :
    pathWord U x hx p hopen hcover = coveredPathLetter U x hx i p hp := by
  let D : UniformCoverData U p 1 (by omega) :=
    { label := fun _ => i
      lies := fun _ _ => hp _ }
  rw [pathWord_eq_subdivisionWord U x hx p hopen hcover D]
  unfold subdivisionWord subdivisionLetter
  simp only [List.ofFn_succ, List.ofFn_zero, List.reverse_singleton, List.prod_singleton]
  apply coveredPathLetter_eq_of_pointwise U x hx i
  intro t
  exact uniformSubpath_zero_last_pointwise p (by omega) t

theorem overlapConnector_self [PathConnectedSpace (CoverOverlap U)] :
    overlapConnector U x hx x hx = Path.refl (overlapBase U x hx) := by
  simp [overlapConnector]

theorem pieceConnector_self
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    (i : Fin 2) :
    pieceConnector U x hx i x (pieceBase U x hx i).property =
      Path.refl (pieceBase U x hx i) := by
  rw [pieceConnector_of_overlap U x hx i x hx]
  rw [overlapConnector_self U x hx]
  apply Path.ext
  rfl

theorem pieceLoopClass_of_based_piece_path
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    (i : Fin 2) (p : Path (pieceBase U x hx i) (pieceBase U x hx i)) :
    pieceLoopClass U x hx i (p.map continuous_subtype_val) (fun t => (p t).property) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) := by
  refine (pieceLoopClass_eq_piecePathLoopClass U x hx i _ _).trans ?_
  have hpath : pathInPiece U i (p.map continuous_subtype_val)
      (fun t => (p t).property) = p := by
    apply Path.ext
    funext t
    apply Subtype.ext
    rfl
  rw [hpath]
  change Path.Homotopic.Quotient.mk (piecePathLoop U x hx i p) =
    Path.Homotopic.Quotient.mk p
  unfold piecePathLoop
  change Path.Homotopic.Quotient.mk
      ((pieceConnector U x hx i x (pieceBase U x hx i).property).trans
        (p.trans (pieceConnector U x hx i x (pieceBase U x hx i).property).symm)) =
    Path.Homotopic.Quotient.mk p
  rw [pieceConnector_self U x hx i]
  apply Quotient.sound
  exact ⟨(Path.Homotopy.reflTrans _).trans (Path.Homotopy.transRefl p)⟩

theorem fundamentalGroupToCoverPushout_coverTo_of
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    (hopen : ∀ i, IsOpen (U i)) (hcover : U 0 ∪ U 1 = Set.univ)
    (i : Fin 2) (g : FundamentalGroup (CoverPiece U i) (pieceBase U x hx i)) :
    fundamentalGroupToCoverPushout U x hx hopen hcover
        (coverToFundamentalGroup U x hx (Monoid.PushoutI.of i g)) =
      Monoid.PushoutI.of (φ := coverDiagram U x hx) i g := by
  induction g using Path.Homotopic.Quotient.ind with
  | mk p =>
      change pathWord U x hx (p.map continuous_subtype_val) hopen hcover =
        Monoid.PushoutI.of (φ := coverDiagram U x hx) i
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
      rw [pathWord_eq_coveredPathLetter U x hx (p.map continuous_subtype_val) i
        (fun t => (p t).property) hopen hcover]
      unfold coveredPathLetter
      rw [pieceLoopClass_of_based_piece_path U x hx i p]

theorem fundamentalGroupToCoverPushout_comp_coverTo
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    (hopen : ∀ i, IsOpen (U i)) (hcover : U 0 ∪ U 1 = Set.univ) :
    (fundamentalGroupToCoverPushout U x hx hopen hcover).comp
        (coverToFundamentalGroup U x hx) = MonoidHom.id (CoverPushout U x hx) := by
  apply Monoid.PushoutI.hom_ext_nonempty
  intro i
  ext g
  exact fundamentalGroupToCoverPushout_coverTo_of U x hx hopen hcover i g

def connectorLoopClass {n : ℕ} (v : Fin (n + 1) → X)
    (connector : (j : Fin (n + 1)) → Path x (v j))
    (edge : (k : Fin n) → Path (v k.castSucc) (v k.succ)) (k : Fin n) :
  FundamentalGroup X x :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((connector k.castSucc).trans ((edge k).trans (connector k.succ).symm)))

theorem connectorLoopClass_concat {n : ℕ} (v : Fin (n + 1) → X)
    (connector : (j : Fin (n + 1)) → Path x (v j))
    (edge : (k : Fin n) → Path (v k.castSucc) (v k.succ)) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((connector 0).trans ((Path.concat v edge).trans (connector (Fin.last n)).symm))) =
      (List.ofFn (fun k => connectorLoopClass (x := x) v connector edge k)).reverse.prod := by
  induction n with
  | zero =>
      have hlast : (Fin.last 0 : Fin 1) = 0 := by apply Fin.ext; rfl
      simp only [List.ofFn_zero, List.reverse_nil, List.prod_nil]
      rw [Path.concat_zero]
      cases hlast
      change (FundamentalGroupoid.fromPath
          (Path.Homotopic.Quotient.mk (connector 0))) ≫
        (𝟙 _ ≫ Groupoid.inv (FundamentalGroupoid.fromPath
          (Path.Homotopic.Quotient.mk (connector 0)))) = 𝟙 _
      rw [Category.id_comp, Groupoid.inv_eq_inv, IsIso.comp_inv_eq]
      rw [Category.id_comp]
  | succ n ih =>
      let v' := v ∘ Fin.castSucc
      let connector' : (j : Fin (n + 1)) → Path x (v' j) :=
        fun j => connector j.castSucc
      let edge' : (k : Fin n) → Path (v' k.castSucc) (v' k.succ) :=
        fun k => edge k.castSucc
      rw [Path.concat_succ]
      calc
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            ((connector 0).trans
              (((Path.concat v' edge').trans (edge (Fin.last n))).trans
                (connector (Fin.last (n + 1))).symm))) =
          connectorLoopClass (x := x) v connector edge (Fin.last n) *
            FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
              ((connector' 0).trans
                ((Path.concat v' edge').trans (connector' (Fin.last n)).symm))) := by
          let ca := FundamentalGroupoid.fromPath
            (Path.Homotopic.Quotient.mk (connector 0))
          let fp := FundamentalGroupoid.fromPath
            (Path.Homotopic.Quotient.mk (Path.concat v' edge'))
          let cb := FundamentalGroupoid.fromPath
            (Path.Homotopic.Quotient.mk (connector (Fin.last n).castSucc))
          let fq := FundamentalGroupoid.fromPath
            (Path.Homotopic.Quotient.mk (edge (Fin.last n)))
          let cc := FundamentalGroupoid.fromPath
            (Path.Homotopic.Quotient.mk (connector (Fin.last (n + 1))))
          change ca ≫ ((fp ≫ fq) ≫ Groupoid.inv cc) =
            (ca ≫ (fp ≫ Groupoid.inv cb)) ≫ (cb ≫ (fq ≫ Groupoid.inv cc))
          exact groupoid_connector_cancel ca fp cb fq cc
        _ = connectorLoopClass (x := x) v connector edge (Fin.last n) *
            (List.ofFn (fun k => connectorLoopClass (x := x) v' connector' edge' k)).reverse.prod := by
          exact congrArg (fun z => connectorLoopClass (x := x) v connector edge (Fin.last n) * z)
            (ih v' connector' edge')
        _ = (List.ofFn (fun k => connectorLoopClass (x := x) v connector edge k)).reverse.prod := by
          rw [List.ofFn_succ_last, List.reverse_append, List.reverse_singleton,
            List.prod_append, List.prod_singleton]
          rfl

def globalPieceConnector
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    (i : Fin 2) (y : X) (hy : y ∈ U i) : Path x y :=
  (pieceConnector U x hx i y hy).map continuous_subtype_val

theorem globalPieceConnector_eq_of_two_covers
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    (y : X) (i j : Fin 2) (hi : y ∈ U i) (hj : y ∈ U j) :
    globalPieceConnector U x hx i y hi = globalPieceConnector U x hx j y hj := by
  fin_cases i <;> fin_cases j
  · rfl
  · unfold globalPieceConnector
    change (pieceConnector U x hx 0 y hi).map continuous_subtype_val =
      (pieceConnector U x hx 1 y hj).map continuous_subtype_val
    rw [
      pieceConnector_of_overlap U x hx 0 y ⟨hi, hj⟩,
      pieceConnector_of_overlap U x hx 1 y ⟨hi, hj⟩]
    apply Path.ext
    rfl
  · exact (globalPieceConnector_eq_of_two_covers y 0 1 hj hi).symm
  · rfl

theorem subdivisionStartMem {a b : X} (p : Path a b) {n : ℕ} {hn : 0 < n}
    (D : UniformCoverData U p n hn) (k : Fin n) :
    p (uniformPoint n hn k.castSucc) ∈ U (D.label k) :=
  (uniformSubpath p n hn k).source ▸ D.lies k 0

theorem subdivisionEndMem {a b : X} (p : Path a b) {n : ℕ} {hn : 0 < n}
    (D : UniformCoverData U p n hn) (k : Fin n) :
    p (uniformPoint n hn k.succ) ∈ U (D.label k) :=
  (uniformSubpath p n hn k).target ▸ D.lies k 1

def subdivisionStartConnector
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b : X} (p : Path a b) {n : ℕ} {hn : 0 < n}
    (D : UniformCoverData U p n hn) (k : Fin n) :
    Path x (p (uniformPoint n hn k.castSucc)) :=
  globalPieceConnector U x hx (D.label k) _ (subdivisionStartMem U p D k)

def subdivisionEndConnector
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b : X} (p : Path a b) {n : ℕ} {hn : 0 < n}
    (D : UniformCoverData U p n hn) (k : Fin n) :
    Path x (p (uniformPoint n hn k.succ)) :=
  globalPieceConnector U x hx (D.label k) _ (subdivisionEndMem U p D k)

def subdivisionConnector
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b : X} (p : Path a b) {n : ℕ} (hn : 0 < n)
    (D : UniformCoverData U p n hn) :
    (j : Fin (n + 1)) → Path x (p (uniformPoint n hn j)) :=
  Fin.cases (subdivisionStartConnector U x hx p D ⟨0, hn⟩)
    (fun k => subdivisionEndConnector U x hx p D k)

@[simp]
theorem subdivisionConnector_succ
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b : X} (p : Path a b) {n : ℕ} (hn : 0 < n)
    (D : UniformCoverData U p n hn) (k : Fin n) :
    subdivisionConnector U x hx p hn D k.succ = subdivisionEndConnector U x hx p D k :=
  Fin.cases_succ k

theorem subdivisionConnector_castSucc
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b : X} (p : Path a b) {n : ℕ} (hn : 0 < n)
    (D : UniformCoverData U p n hn) (k : Fin n) :
    subdivisionConnector U x hx p hn D k.castSucc =
      subdivisionStartConnector U x hx p D k := by
  cases n with
  | zero => omega
  | succ m =>
      refine Fin.cases ?_ (fun j => ?_) k
      · rfl
      · unfold subdivisionConnector subdivisionEndConnector subdivisionStartConnector
        simp only [Fin.castSucc_succ, Fin.cases_succ]
        exact globalPieceConnector_eq_of_two_covers U x hx _ _ _
          (subdivisionEndMem U p D j.castSucc)
          (by simpa only [Fin.castSucc_succ] using subdivisionStartMem U p D j.succ)

theorem coverTo_subdivisionLetter
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b : X} (p : Path a b) {n : ℕ} (hn : 0 < n)
    (D : UniformCoverData U p n hn) (k : Fin n) :
    coverToFundamentalGroup U x hx (subdivisionLetter U x hx p D k) =
      connectorLoopClass (x := x) (n := n)
        (fun j : Fin (n + 1) => p (uniformPoint n hn j))
        (subdivisionConnector U x hx p hn D)
        (fun j : Fin n => uniformSubpath p n hn j) k := by
  unfold connectorLoopClass
  rw [subdivisionConnector_castSucc U x hx p hn D k,
    subdivisionConnector_succ U x hx p hn D k]
  unfold subdivisionLetter coveredPathLetter coverToFundamentalGroup
  rw [Monoid.PushoutI.lift_of]
  unfold pieceFundamentalGroupMap pieceLoopClass pieceLoopQuotient
  change Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.mk
        (pieceLoop U x hx (D.label k) (uniformSubpath p n hn k) (D.lies k)))
      (pieceToSpace U (D.label k)) =
    Path.Homotopic.Quotient.mk
      ((subdivisionStartConnector U x hx p D k).trans
        ((uniformSubpath p n hn k).trans (subdivisionEndConnector U x hx p D k).symm))
  rw [← Path.Homotopic.Quotient.mk_map]
  apply congrArg Path.Homotopic.Quotient.mk
  unfold pieceLoop subdivisionStartConnector subdivisionEndConnector globalPieceConnector
  rw [Path.map_trans, Path.map_trans, Path.map_symm]
  apply Path.ext
  rfl

theorem coverTo_subdivisionWord
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    {a b : X} (p : Path a b) {n : ℕ} (hn : 0 < n)
    (D : UniformCoverData U p n hn) :
    coverToFundamentalGroup U x hx (subdivisionWord U x hx p D) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (((subdivisionConnector U x hx p hn D) 0).trans
          ((Path.concat (fun j : Fin (n + 1) => p (uniformPoint n hn j))
            (fun j : Fin n => uniformSubpath p n hn j)).trans
            ((subdivisionConnector U x hx p hn D) (Fin.last n)).symm))) := by
  calc
    coverToFundamentalGroup U x hx (subdivisionWord U x hx p D) =
        (List.ofFn (fun k => connectorLoopClass (x := x)
          (fun j : Fin (n + 1) => p (uniformPoint n hn j))
          (subdivisionConnector U x hx p hn D)
          (fun j : Fin n => uniformSubpath p n hn j) k)).reverse.prod := by
      unfold subdivisionWord
      rw [map_list_prod, List.map_reverse, List.map_ofFn]
      apply congrArg List.prod
      apply congrArg List.reverse
      apply List.ofFn_inj.mpr
      funext k
      exact coverTo_subdivisionLetter U x hx p hn D k
    _ = _ := (connectorLoopClass_concat
      (x := x) (fun j : Fin (n + 1) => p (uniformPoint n hn j))
      (subdivisionConnector U x hx p hn D)
      (fun j : Fin n => uniformSubpath p n hn j)).symm

theorem globalPieceConnector_eq_cast_refl
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    (i : Fin 2) (y : X) (hy : y ∈ U i) (h : y = x) :
    globalPieceConnector U x hx i y hy = (Path.refl x).cast rfl h := by
  subst y
  unfold globalPieceConnector
  change (pieceConnector U x hx i x (pieceBase U x hx i).property).map
      continuous_subtype_val = Path.refl x
  rw [pieceConnector_self U x hx i]
  apply Path.ext
  rfl

theorem subdivisionConnector_zero_eq_cast_refl
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    (p : Path x x) {n : ℕ} (hn : 0 < n) (D : UniformCoverData U p n hn)
    (hzero : p (uniformPoint n hn 0) = x) :
    subdivisionConnector U x hx p hn D 0 = (Path.refl x).cast rfl hzero := by
  unfold subdivisionConnector
  simp only [Fin.cases]
  unfold subdivisionStartConnector
  exact globalPieceConnector_eq_cast_refl U x hx _ _ _ hzero

theorem subdivisionConnector_last_eq_cast_refl
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    (p : Path x x) {n : ℕ} (hn : 0 < n) (D : UniformCoverData U p n hn)
    (hone : p (uniformPoint n hn (Fin.last n)) = x) :
    subdivisionConnector U x hx p hn D (Fin.last n) = (Path.refl x).cast rfl hone := by
  cases n with
  | zero => omega
  | succ m =>
      unfold subdivisionConnector
      simp only [Fin.last, Fin.cases]
      unfold subdivisionEndConnector
      exact globalPieceConnector_eq_cast_refl U x hx _ _ _ hone

theorem subdivisionConnector_concat_homotopic
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    (p : Path x x) {n : ℕ} (hn : 0 < n) (D : UniformCoverData U p n hn) :
    ((subdivisionConnector U x hx p hn D 0).trans
      ((Path.concat (fun j : Fin (n + 1) => p (uniformPoint n hn j))
        (fun j : Fin n => uniformSubpath p n hn j)).trans
        (subdivisionConnector U x hx p hn D (Fin.last n)).symm)).Homotopic p := by
  let vertices := fun j : Fin (n + 1) => p (uniformPoint n hn j)
  let edges := fun j : Fin n => uniformSubpath p n hn j
  let concatenated := Path.concat vertices edges
  have hzero : p (uniformPoint n hn 0) = x := by
    rw [uniformPoint_zero]
    exact p.source
  have hone : p (uniformPoint n hn (Fin.last n)) = x := by
    rw [uniformPoint_last]
    exact p.target
  let middle : Path x x := concatenated.cast hzero.symm hone.symm
  have hconcat : middle.Homotopy p := by
    have h := (Path.Homotopy.concatSubpath p
      (fun j : Fin (n + 1) => uniformPoint n hn j)).pathCast hzero.symm hone.symm
    have hsubpath :
        (p.subpath (uniformPoint n hn 0) (uniformPoint n hn (Fin.last n))).cast
          hzero.symm hone.symm = p := by
      apply Path.ext
      funext t
      exact uniformSubpath_zero_last_pointwise p hn t
    exact hsubpath ▸ h
  have htotal :
      (subdivisionConnector U x hx p hn D 0).trans
          (concatenated.trans (subdivisionConnector U x hx p hn D (Fin.last n)).symm) =
        (Path.refl x).trans (middle.trans (Path.refl x).symm) := by
    rw [subdivisionConnector_zero_eq_cast_refl U x hx p hn D hzero,
      subdivisionConnector_last_eq_cast_refl U x hx p hn D hone]
    apply Path.ext
    rfl
  rw [htotal]
  exact ⟨(Path.Homotopy.reflTrans _).trans
    ((Path.Homotopy.transRefl middle).trans hconcat)⟩

theorem coverTo_fundamentalGroupToCoverPushout_apply
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    (hopen : ∀ i, IsOpen (U i)) (hcover : U 0 ∪ U 1 = Set.univ)
    (g : FundamentalGroup X x) :
    coverToFundamentalGroup U x hx
        (fundamentalGroupToCoverPushout U x hx hopen hcover g) = g := by
  induction g using Path.Homotopic.Quotient.ind with
  | mk p =>
      let D := chooseUniformCoverData U p hopen hcover
      change coverToFundamentalGroup U x hx (pathWord U x hx p hopen hcover) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)
      rw [pathWord_eq_subdivisionWord U x hx p hopen hcover D.data]
      rw [coverTo_subdivisionWord U x hx p D.positive D.data]
      apply Quotient.sound
      exact subdivisionConnector_concat_homotopic U x hx p D.positive D.data

theorem coverTo_comp_fundamentalGroupToCoverPushout
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    (hopen : ∀ i, IsOpen (U i)) (hcover : U 0 ∪ U 1 = Set.univ) :
    (coverToFundamentalGroup U x hx).comp
        (fundamentalGroupToCoverPushout U x hx hopen hcover) =
      MonoidHom.id (FundamentalGroup X x) := by
  ext g
  exact coverTo_fundamentalGroupToCoverPushout_apply U x hx hopen hcover g

noncomputable def coverPushoutEquivFundamentalGroup
    [∀ i, PathConnectedSpace (CoverPiece U i)] [PathConnectedSpace (CoverOverlap U)]
    (hopen : ∀ i, IsOpen (U i)) (hcover : U 0 ∪ U 1 = Set.univ) :
    CoverPushout U x hx ≃* FundamentalGroup X x :=
  MonoidHom.toMulEquiv (coverToFundamentalGroup U x hx)
    (fundamentalGroupToCoverPushout U x hx hopen hcover)
    (fundamentalGroupToCoverPushout_comp_coverTo U x hx hopen hcover)
    (coverTo_comp_fundamentalGroupToCoverPushout U x hx hopen hcover)

end

end Submission.VanKampen
