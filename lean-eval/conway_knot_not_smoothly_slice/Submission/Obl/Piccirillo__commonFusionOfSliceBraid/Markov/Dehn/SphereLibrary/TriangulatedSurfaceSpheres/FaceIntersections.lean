-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/TriangulatedSurfaceSpheres/FaceIntersections.lean.
-- Adapted from: here:o022
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.PlaneFacts
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.FlagLevels
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.SurfaceEdges

open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function Topology

open Submission.Lib
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.MarkedWeights

variable {V : Type} [Fintype V] [DecidableEq V]

theorem face_meet {s t : Finset V} {x : V → ℝ} (hs : x ∈ face s) (ht : x ∈ face t) :
    x ∈ face (s ∩ t) :=
  ⟨hs.1,fun i hi => by
    by_cases h : i ∈ s
    · exact ht.2 i (fun h' => hi (Finset.mem_inter.mpr ⟨h,h'⟩))
    · exact hs.2 i h⟩

theorem flagLevel_edge (P : Finset (Finset V)) {s : Finset V} (hs : s.card = 3) {a b : V}
    (ab : a ≠ b) (ha : a ∈ s) (hb : b ∈ s) {x : V → ℝ} (hx : x ∈ face {a,b}) :
    flagLevel P s x = if {a,b} ∈ P then 0 else 2*min (x a) (x b) := by
  obtain ⟨c,ca,cb,rfl⟩ := third_vertex hs ab ha hb
  have hc : x c = 0 := hx.2 c (by simp [ca,cb])
  have hmin := le_min (hx.1.1 a) (hx.1.1 b)
  rw [flagLevel_triple P ab (Ne.symm ca) (Ne.symm cb),hc]
  simp only [tripleLevel,edgeBump,min_eq_right (hx.1.1 b),min_eq_right (hx.1.1 a),zero_sub,
    max_eq_right (neg_nonpos.mpr (hx.1.1 a)),max_eq_right (neg_nonpos.mpr (hx.1.1 b)),
    ite_self,sub_zero,max_eq_left hmin,mul_zero,zero_add]
  split <;> simp

theorem flagLevel_single (P : Finset (Finset V)) {s : Finset V} (hs : s.card = 3) {a : V}
    (ha : a ∈ s) {x : V → ℝ} (hx : x ∈ face {a}) : flagLevel P s x = 0 := by
  obtain ⟨b,hb,bn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a} : Finset V).card < s.card by rw [hs]; simp)
  have ba : b ≠ a := fun eq => bn (eq ▸ Finset.mem_singleton_self _)
  rw [flagLevel_edge P hs (Ne.symm ba) ha hb (face_mono (by simp) hx),hx.2 b bn,min_eq_right (hx.1.1 a)]
  simp

omit [Fintype V] in
theorem distinct_triangle_inter_card {s t : Finset V} (hs : s.card = 3) (ht : t.card = 3) (ne : s ≠ t) :
    (s ∩ t).card ≤ 2 := by
  by_contra! h
  have eq : s ∩ t = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have sub : s ⊆ t := eq ▸ Finset.inter_subset_right
  exact ne (Finset.eq_of_subset_of_card_le sub (by omega))

/-- The flag height agrees on shared faces, even if the common support
consists of just a vertex. -/
theorem flagLevel_compatible (P : Finset (Finset V)) {s t : Finset V}
    (hs : s.card = 3) (ht : t.card = 3) {x : V → ℝ} (xs : x ∈ face s) (xt : x ∈ face t) :
    flagLevel P s x = flagLevel P t x := by
  by_cases eq : s = t
  · rw [eq]
  have xm := face_meet xs xt
  have h := distinct_triangle_inter_card hs ht eq
  have non : (s ∩ t).Nonempty := by
    by_contra! empty
    have m := mass_of_face xm
    rw [empty] at m
    simp [mass] at m
  have pos := Finset.card_pos.mpr non
  rcases (show (s ∩ t).card = 1 ∨ (s ∩ t).card = 2 by omega) with one | two
  · obtain ⟨a,ha⟩ := Finset.card_eq_one.mp one
    have am := Finset.mem_inter.mp (ha.symm ▸ Finset.mem_singleton_self a)
    rw [flagLevel_single P hs am.1 (ha ▸ xm),flagLevel_single P ht am.2 (ha ▸ xm)]
  · obtain ⟨a,b,ab,hp⟩ := Finset.card_eq_two.mp two
    have ma := Finset.mem_inter.mp (hp.symm ▸ (by simp : a ∈ ({a,b} : Finset V)))
    have mb := Finset.mem_inter.mp (hp.symm ▸ (by simp : b ∈ ({a,b} : Finset V)))
    rw [flagLevel_edge P hs ab ma.1 mb.1 (hp ▸ xm),flagLevel_edge P ht ab ma.2 mb.2 (hp ▸ xm)]

/-- The middle half of a barycentric edge. -/
def middleEdge (a b : V) : Set (V → ℝ) := {x | x ∈ face {a,b} ∧ 1/4 ≤ x a ∧ 1/4 ≤ x b}

theorem middleEdge_arc {a b : V} (ab : a ≠ b) : Nonempty (unitInterval ≃ₜ middleEdge a b) := by
  let r (t : unitInterval) : ℝ := 1/4+(t:ℝ)/2
  let f (t : unitInterval) := r t • point a + (1-r t) • point b
  have ca (t : unitInterval) : f t a = r t := by simp [f,Pi.add_apply,Pi.smul_apply,point,ab]
  have cb (t : unitInterval) : f t b = 1-r t := by simp [f,Pi.add_apply,Pi.smul_apply,point,Ne.symm ab]
  have cr : Continuous r := by unfold r; fun_prop
  have cf : Continuous f := (cr.smul continuous_const).add ((continuous_const.sub cr).smul continuous_const)
  have bounds (t : unitInterval) : 1/4 ≤ r t ∧ r t ≤ 3/4 := by
    unfold r
    exact ⟨by linarith [t.property.1],by linarith [t.property.2]⟩
  have mem (t : unitInterval) : f t ∈ middleEdge a b := by
    have ⟨lo,hi⟩ := bounds t
    exact ⟨convex_face _ (point_mem (by simp)) (point_mem (by simp)) (by linarith) (by linarith) (by ring),
      ca t ▸ lo, cb t ▸ (by linarith)⟩
  let g (t : unitInterval) : middleEdge a b := ⟨f t,mem t⟩
  have cg : Continuous g := cf.subtype_mk _
  have inj : Injective g := by
    intro t u eq
    have h : f t a = f u a := congrArg (fun z : middleEdge a b => z.val a) eq
    rw [ca,ca] at h
    unfold r at h
    exact Subtype.ext (by linarith)
  have sur : Surjective g := by
    intro x
    obtain ⟨xm,xa,xb⟩ := x.property
    have sum := mass_of_face xm
    simp [mass,ab] at sum
    let t : unitInterval := ⟨2*(x.val a-1/4),by constructor <;> linarith⟩
    refine ⟨t,Subtype.ext (funext (fun i => ?_))⟩
    change f t i = x.val i
    by_cases ia : i = a
    · rw [ia,ca]; change 1/4+(2*(_-1/4))/2 = _; ring
    by_cases ib : i = b
    · rw [ib,cb]; change 1-(1/4+(2*(_-1/4))/2) = _; linarith
    · rw [(mem t).1.2 i (by simp [ia,ib]),xm.2 i (by simp [ia,ib])]
  exact ⟨cg.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨inj,sur⟩)⟩

/-- Two distinct face pieces intersect on the middle half of their common
edge precisely when this edge is outside the primal tree. -/
theorem facePiece_cross (P : Finset (Finset V)) {s t : Finset V} (hs : s.card = 3) (ht : t.card = 3)
    {a b : V} (ab : a ≠ b) (edge : s ∩ t = {a,b}) :
    facePiece P s ∩ facePiece P t = if {a,b} ∈ P then ∅ else middleEdge a b := by
  have sub := edge ▸ (Finset.inter_subset_left : s ∩ t ⊆ s)
  have sub' := edge ▸ (Finset.inter_subset_right : s ∩ t ⊆ t)
  ext x
  have ea := flagLevel_edge P hs ab (sub (by simp)) (sub (by simp)) (x := x)
  have eb := flagLevel_edge P ht ab (sub' (by simp)) (sub' (by simp)) (x := x)
  constructor
  · intro h
    have xm : x ∈ face {a,b} := edge ▸ face_meet h.1.1 h.2.1
    have high := h.1.2
    change 1/2 ≤ flagLevel P s x at high
    rw [ea xm] at high
    by_cases hp : {a,b} ∈ P
    · norm_num [hp] at high
    · simp only [ite_eq_right hp] at high ⊢
      have m : 1/4 ≤ min (x a) (x b) := by linarith
      exact ⟨xm,le_min_iff.mp m⟩
  · by_cases hp : {a,b} ∈ P
    · simp [hp]
    · simp only [ite_eq_right hp]
      rintro ⟨xm,xa,xb⟩
      have m := le_min xa xb
      have high : 1/2 ≤ 2*min (x a) (x b) := by linarith
      refine ⟨⟨face_mono sub xm,?_⟩,⟨face_mono sub' xm,?_⟩⟩
      · change 1/2 ≤ flagLevel P s x
        rwa [ea xm,ite_eq_right hp]
      · change 1/2 ≤ flagLevel P t x
        rwa [eb xm,ite_eq_right hp]

theorem edge_of_facePiece_meeting (P : Finset (Finset V)) {s t : Finset V} (hs : s.card = 3)
    (ht : t.card = 3) (ne : s ≠ t) (meet : (facePiece P s ∩ facePiece P t).Nonempty) :
    ∃ a b, a ≠ b ∧ s ∩ t = {a,b} ∧ {a,b} ∉ P := by
  obtain ⟨x,hx⟩ := meet
  have small := distinct_triangle_inter_card hs ht ne
  have two : (s ∩ t).card = 2 := by
    by_contra! no
    have small' : (s ∩ t).card ≤ 1 := by omega
    have xm := face_meet hx.1.1 hx.2.1
    by_cases non : (s ∩ t).Nonempty
    · obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (show (s ∩ t).card = 1 by have := Finset.card_pos.mpr non; omega)
      have am := Finset.mem_inter.mp (ha.symm ▸ Finset.mem_singleton_self a)
      have hz := flagLevel_single P hs am.1 (ha ▸ xm)
      have high := hx.1.2
      change 1/2 ≤ flagLevel P s x at high
      linarith
    · have m := mass_of_face xm
      rw [Finset.not_nonempty_iff_eq_empty.mp non] at m
      simp [mass] at m
  obtain ⟨a,b,ab,eq⟩ := Finset.card_eq_two.mp two
  refine ⟨a,b,ab,eq,fun tree => ?_⟩
  have bad := (facePiece_cross P hs ht ab eq).subset hx
  simp [tree] at bad

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.MarkedWeights
