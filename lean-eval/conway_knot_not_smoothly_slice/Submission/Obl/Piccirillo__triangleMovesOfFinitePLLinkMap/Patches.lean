import Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap.LinkClasses
import Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL.Expansion

namespace Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap

open LeanEval.KnotTheory Set Function AffineMap
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL
open Submission.Lib.OrientedPolygonMoves Submission.Lib.OrientedBraidClosure
open Submission.Lib.PolygonMotion Submission.Lib.PolygonPresentations Submission.Lib.PolygonalMoves

noncomputable section

def Clear (S : Set PLKnot) (D : Set R3) := ∀ R ∈ S, Disjoint D R.image

theorem Clear.subset {S D E} (h : Clear S D) (he : E ⊆ D) : Clear S E :=
  fun R hr => (h R hr).mono_left he

theorem Clear.union {S D E} (h : Clear S D) (k : Clear S E) : Clear S (D ∪ E) :=
  fun R hr => disjoint_union_left.mpr ⟨h R hr,k R hr⟩

/-- A fixed oriented arc runs from the second vertex back to the first. Its
interior avoids the disk, and the whole local move avoids every other component. -/
structure Patch (S : Set PLKnot) (a b c : R3) (l : List R3) : Prop where
  nonempty : l ≠ []
  link : IsLink S
  embedded : Embedded (b::l) a
  attached : Attached (trace (b::l) a) a b c
  diskClear : Clear S (disk a b c)
  arcClear : Clear S (trace (b::l) a)

variable {S : Set PLKnot} {a b c : R3} {l : List R3}

def basePolygon (a b : R3) (l : List R3) (hl : l ≠ []) : PLKnot :=
  ⟨a::b::l,by cases l <;> simp_all⟩

def expandedPolygon (a b c : R3) (l : List R3) : PLKnot := ⟨a::c::b::l,by simp⟩

theorem Patch.adjoin_front (h : Patch S a b c l) (v : List R3) (P : PLKnot)
    (hv : P.vertices = v ++ b::l) (hh : P.vertices.headD 0 = a)
    (hi : Embedded v b) (hd : trace v b ⊆ disk a b c) : Adjoins S P := by
  refine ⟨h.link,(simple_iff_walk P).2 ?_,?_⟩
  · rw [hh,hv]
    exact simple_join rfl hi h.embedded (fun x hx hr => h.attached x hr (hd hx))
  · change Clear S P.image
    rw [image_eq_trace,hh,hv,trace_append,List.headD_cons]
    exact (h.diskClear.subset hd).union h.arcClear

theorem Patch.adjoin_base (h : Patch S a b c l) :
    Adjoins S (basePolygon a b l h.nonempty) :=
  h.adjoin_front [a] _ rfl rfl (embedded_single (embedded_ne h.embedded).symm)
    (by rw [trace_single]; exact (disk_sides a b c).1)

theorem Patch.adjoin_expanded (h : Patch S a b c l) (hf : Embedded [a,c] b) :
    Adjoins S (expandedPolygon a b c l) :=
  h.adjoin_front [a,c] _ rfl rfl hf (by
    rw [trace_two]
    exact union_subset (disk_sides a b c).2.1 (disk_sides a b c).2.2)

theorem independent_front (hi : Independent a b c) : Embedded [a,c] b := by
  apply (embedded_append [a] [c] b).2
  exact ⟨embedded_single hi.rotate.rotate.ne.symm,embedded_single hi.rotate.ne.symm,
    by simpa only [List.headD_cons,trace_single] using hi.corner⟩

theorem Patch.triangle (h : Patch S a b c l) :
    TriangleExpansion (basePolygon a b l h.nonempty) (expandedPolygon a b c l) := by
  let P := basePolygon a b l h.nonempty
  refine ⟨a,b,c,l,rfl,rfl,fun s hs hx => ?_⟩
  let t := s-1
  have ht : t ∈ Ioo 0 ((b::l).length:ℝ) := by
    have := hs.2
    change s < ((a::b::l).length:ℝ) at this
    simp only [List.length_cons,Nat.cast_add_one] at this ⊢
    exact ⟨sub_pos.mpr hs.1,by dsimp [t]; linarith⟩
  have hs' : s ∈ Ico 0 (P.vertices.length:ℝ) := ⟨by linarith [hs.1],hs.2⟩
  have he : plCurve P.vertices s = walk (b::l) a t := by
    rw [← walk_eq_plCurve P hs']
    change walk ([a]++b::l) a s = _
    simpa [t] using walk_append_right [a] (b::l) a ht.1.le
  change plCurve P.vertices s ∈ disk a b c at hx
  rw [he] at hx
  have ht' := Ioo_subset_Icc_self ht
  rcases h.attached _ ⟨t,ht',rfl⟩ hx with ha | hb
  · exact ht.2.ne (h.embedded ht' ⟨by positivity,le_rfl⟩ (ha.trans (walk_end ..).symm))
  · exact ht.1.ne' (h.embedded ht' ⟨le_rfl,by positivity⟩ (hb.trans (walk_zero (b::l) a).symm))

theorem Patch.step (h : Patch S a b c l) (hf : Embedded [a,c] b) :
    Step (insert (basePolygon a b l h.nonempty) S) (insert (expandedPolygon a b c l) S) := by
  apply Step.expand _ _ _ h.adjoin_base.not_mem (h.adjoin_expanded hf).not_mem
    h.adjoin_base.link (h.adjoin_expanded hf).link h.triangle
  intro R hr
  have eq : {x | x ∈ (expandedPolygon a b c l).vertices.take 3} = ({a,b,c} : Set R3) := by
    ext x
    simp [expandedPolygon,List.take_succ_cons,or_comm]
  rw [eq]
  exact h.diskClear R hr

theorem WalkMap.trace_image {f v b w} (h : WalkMap f v b w) :
    f '' trace v b = trace w (f b) := by
  obtain ⟨s,s0,sn,he⟩ := h
  rw [trace,trace,image_image]
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨s t,⟨s0 ▸ s.monotone ht.1,sn ▸ s.monotone ht.2⟩,(he t ht).symm⟩
  · rintro ⟨t,ht,rfl⟩
    have ht' : s.symm t ∈ Icc 0 (v.length:ℝ) := ⟨s.le_symm_apply.mpr (s0.trans_le ht.1),
      s.symm_apply_le.mpr (ht.2.trans_eq sn.symm)⟩
    exact ⟨_,ht',by simpa using he _ ht'⟩

theorem WalkMap.embedded {f v b w} (h : WalkMap f v b w) (hi : Injective f) (hv : Embedded v b) :
    Embedded w (f b) := by
  obtain ⟨s,s0,sn,he⟩ := h
  have pre {t : ℝ} (ht : t ∈ Icc 0 (w.length:ℝ)) :
      s.symm t ∈ Icc 0 (v.length:ℝ) := ⟨s.le_symm_apply.mpr (s0.trans_le ht.1),s.symm_apply_le.mpr (ht.2.trans_eq sn.symm)⟩
  intro t ht r hr eq
  apply s.symm.injective (hv (pre ht) (pre hr) (hi ?_))
  simpa only [he _ (pre ht),he _ (pre hr),s.apply_symm_apply] using eq

/-- All lists around a triangle with this ordering have the same link class
before and after the directed expansion. -/
def SweepsTriangle {f : R3 ≃ₜ R3} (F : Realization f) (a b c : R3) : Prop :=
  ∀ S l, Patch S a b c l → F.classes S (a::b::l) = F.classes S (a::c::b::l)

theorem affine_sweep {f : R3 ≃ₜ R3} (F : Realization f) (hf : FinitePL f)
    {A : R3 →ᵃ[ℝ] R3} (hA : EqOn f A (disk a b c)) (hi : Independent a b c) :
    SweepsTriangle F a b c := by
  intro S l h
  obtain ⟨w,hw,hmap⟩ := mapWalk_exists f hf (b::l) a
  cases w with
  | nil => simp at hw
  | cons z w =>
    have ez : f b = z := hmap.head
    subst z
    have hw' : w ≠ [] := by
      rintro rfl
      cases l with
      | nil => exact h.nonempty rfl
      | cons x l => simp at hw
    have hv := disk_vertices a b c
    have hD : f '' disk a b c = disk (f a) (f b) (f c) := by
      rw [image_congr hA]
      simp [disk,A.image_convexHull,hA hv.1,hA hv.2.1,hA hv.2.2]
    have hc {D : Set R3} (hc : Clear S D) : Clear (F.poly '' S) (f '' D) := by
      rintro _ ⟨R,hr,rfl⟩
      rw [F.image]
      exact disjoint_image_of_injective f.injective (hc R hr)
    have patch : Patch (F.poly '' S) (f a) (f b) (f c) w := by
      refine ⟨hw',F.link h.link,hmap.embedded f.injective h.embedded,?_,hD ▸ hc h.diskClear,
        hmap.trace_image ▸ hc h.arcClear⟩
      intro y hy hmem
      rw [← hmap.trace_image] at hy
      obtain ⟨x,hx,rfl⟩ := hy
      rw [← hD,f.injective.mem_set_image] at hmem
      exact (h.attached x hx hmem).imp (congrArg f) (congrArg f)
    have hsides := disk_sides a b c
    have hab := WalkMap.affineEdge (hA.mono hsides.1)
    have hac := WalkMap.affineEdge (hA.mono hsides.2.1)
    have hcb := WalkMap.affineEdge (hA.mono hsides.2.2)
    have hfront : WalkMap f [a,c] b [f a,f c] :=
      WalkMap.append (v' := [c]) (w' := [f c]) hac hcb
    have hstep := patch.step (hfront.embedded f.injective (independent_front hi))
    let P := basePolygon a b l h.nonempty
    let Q := expandedPolygon a b c l
    have src : Carries f (loop P) (loop (basePolygon (f a) (f b) w hw')) :=
      WalkMap.closed (WalkMap.append (v := [a]) (v' := b::l) (w := [f a]) (w' := f b::w) hab hmap)
    have tgt : Carries f (loop Q) (loop (expandedPolygon (f a) (f b) (f c) w)) :=
      WalkMap.closed (WalkMap.append (v := [a,c]) (v' := b::l) (w := [f a,f c]) (w' := f b::w) hfront hmap)
    change F.classes S P.vertices = F.classes S Q.vertices
    rw [F.classes_eq h.adjoin_base,F.classes_eq (h.adjoin_expanded (independent_front hi)),
      F.present h.adjoin_base src,F.present (h.adjoin_expanded (independent_front hi)) tgt,
      Quot.sound hstep]

end
end Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap
