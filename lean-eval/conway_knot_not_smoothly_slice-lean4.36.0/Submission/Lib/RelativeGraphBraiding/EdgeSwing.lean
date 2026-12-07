-- Adapted from: here:o004
import Submission.Lib.RelativeGraphBraiding.CrossingSubdivision

namespace Submission.Lib.RelativeGraphBraiding

open LeanEval.KnotTheory Set Function AffineMap
open Submission.Lib.KnotTrace (Plane)
open TriangleVisibility

noncomputable section

private abbrev project : R3 →ᵃ[ℝ] Plane := horizontal.toLinearMap.toAffineMap

def signedArea (a b : Plane) : Plane →ᵃ[ℝ] ℝ :=
  (turn (b-a)).toAffineMap - AffineMap.const ℝ Plane (turn (b-a) a)

theorem signedArea_apply (a b q : Plane) : signedArea a b q = turn (b-a) (q-a) := by
  change turn (b-a) q - turn (b-a) a = _
  rw [map_sub]

theorem signedArea_lineMap (a b : Plane) (s : ℝ) :
    signedArea a b (lineMap a b s) = 0 := by
  rw [(signedArea a b).apply_lineMap]
  simp [signedArea_apply,turn_self]

theorem signedArea_cut (a b q : Plane) (s t : ℝ) :
    signedArea (lineMap a b s) (lineMap a b t) q = (t-s) * signedArea a b q := by
  simp [signedArea_apply,turn_apply,lineMap_apply_module,smul_eq_mul]
  ring

/-- A side from a point on the edge to an apex off its projected line can
only shadow the original edge at its own attaching point. -/
theorem leg_intersection {a b c : R3} (hne : project a ≠ project b)
    (hoff : signedArea (project a) (project b) (project c) ≠ 0) (s : ℝ)
    {x y : R3} (hx : x ∈ segment ℝ (lineMap a b s) c)
    (hy : y ∈ segment ℝ a b) (he : project x = project y) : x = lineMap a b s ∧ x = y := by
  obtain ⟨u,_,rfl⟩ := segment_eq_image_lineMap ℝ (lineMap a b s) c ▸ hx
  obtain ⟨t,_,rfl⟩ := segment_eq_image_lineMap ℝ a b ▸ hy
  let f := signedArea (project a) (project b)
  have hh := congrArg f he
  simp only [project.apply_lineMap, f.apply_lineMap] at hh
  have zero (r : ℝ) : lineMap (f (project a)) (f (project b)) r = 0 := by
    rw [← f.apply_lineMap]
    exact signedArea_lineMap _ _ _
  rw [zero,zero,lineMap_apply_ring] at hh
  simp only [mul_zero,zero_add,mul_eq_zero] at hh
  obtain rfl := hh.resolve_right hoff
  simp only [lineMap_apply_zero] at he ⊢
  rw [project.apply_lineMap,project.apply_lineMap] at he
  exact ⟨trivial,congrArg (lineMap a b) (lineMap_injective (k := ℝ) hne he)⟩

variable {ι : Type*} {first last : ι → R3} {a b : R3}

def EdgeCuts.point (C : EdgeCuts first last a b) (i : Fin (C.size+1)) : R3 :=
  lineMap a b (C.parameter i)

theorem EdgeCuts.negative_piece (C : EdgeCuts first last a b) (neg : turn (project a) (project b) < 0)
    (i : Fin C.size) : turn (project (C.point i.castSucc)) (project (C.point i.succ)) < 0 := by
  unfold point
  rw [project.apply_lineMap,project.apply_lineMap,turn_lineMap]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr (C.increasing i.castSucc_lt_succ)) neg

/-- The two new edges around each apex both run forward in angle. -/
def EdgeCuts.Forward (C : EdgeCuts first last a b) (q : Fin C.size → Plane) : Prop :=
  ∀ i, 0 < turn (project (C.point i.castSucc)) (q i) ∧
    0 < turn (q i) (project (C.point i.succ))

theorem EdgeCuts.off_line (C : EdgeCuts first last a b) (neg : turn (project a) (project b) < 0)
    {q : Fin C.size → Plane} (h : C.Forward q) (i : Fin C.size) :
    signedArea (project a) (project b) (q i) ≠ 0 := by
  let u := project (C.point i.castSucc)
  let v := project (C.point i.succ)
  have eq : signedArea u v (q i) = turn u v - turn u (q i) - turn (q i) v := by
    simp only [signedArea_apply,turn_apply,Prod.fst_sub,Prod.snd_sub]
    ring
  have sign : signedArea u v (q i) < 0 := by
    rw [eq]
    linarith [(h i).1,(h i).2,C.negative_piece neg i]
  have formula : signedArea u v (q i) =
      (C.parameter i.succ - C.parameter i.castSucc) * signedArea (project a) (project b) (q i) := by
    simp only [u,v,EdgeCuts.point,project.apply_lineMap,signedArea_cut]
  intro hz
  rw [formula,hz,mul_zero] at sign
  exact (lt_irrefl 0) sign

theorem EdgeCuts.point_mem (C : EdgeCuts first last a b) (i : Fin (C.size+1)) :
    C.point i ∈ segment ℝ a b :=
  lineMap_mem_segment ℝ _ _ ⟨C.start ▸ C.increasing.monotone (Fin.zero_le i),
    C.finish ▸ C.increasing.monotone (Fin.le_last i)⟩

theorem EdgeCuts.piece_subset (C : EdgeCuts first last a b) (i : Fin C.size) :
    segment ℝ (C.point i.castSucc) (C.point i.succ) ⊆ segment ℝ a b :=
  (convex_segment ..).segment_subset (C.point_mem _) (C.point_mem _)

private def lift (q : Plane) (z : ℝ) : R3 := BraidClosure.mkR3 q.1 q.2 z

private theorem lift_proj (v : R3) : lift (project v) (v 2) = v := by
  ext i
  fin_cases i <;> rfl

/-- The successive triangular disks avoid the fixed obstacles and all sides
installed by earlier swings. The projected apex sequence is freely prescribed
in the forward sectors before their heights are chosen. -/
theorem EdgeCuts.swing [Finite ι] (C : EdgeCuts first last a b)
    (neg : turn (project a) (project b) < 0) (q : Fin C.size → Plane) (forward : C.Forward q) :
    ∃ c : Fin C.size → R3, (∀ i, project (c i) = q i) ∧
      ∀ i : Fin C.size,
        let base := segment ℝ (C.point i.castSucc) (C.point i.succ)
        let disk := convexHull ℝ ({C.point i.castSucc, C.point i.succ, c i} : Set R3)
        (∀ j, segment ℝ (first j) (last j) ∩ disk ⊆ base) ∧
        ∀ j : Fin C.size, j < i →
          (segment ℝ (C.point j.castSucc) (c j) ∪ segment ℝ (C.point j.succ) (c j)) ∩ disk ⊆ base := by
  classical
  have ne : project a ≠ project b := by rintro he; rw [he,turn_self] at neg; exact (lt_irrefl 0) neg
  let legs (i : Fin C.size) (before : ∀ j : Fin C.size, j < i → ℝ) (k : {j // j < i} × Bool) :=
    (if k.2 then C.point k.1.val.succ else C.point k.1.val.castSucc, lift (q k.1.val) (before _ k.1.property))
  let Good (i : Fin C.size) (before : ∀ j : Fin C.size, j < i → ℝ) (z : ℝ) :=
    ∀ j : ι ⊕ ({j // j < i} × Bool),
      segment ℝ (j.elim first (fun k => (legs i before k).1)) (j.elim last (fun k => (legs i before k).2)) ∩
        convexHull ℝ ({C.point i.castSucc,C.point i.succ,lift (q i) z} : Set R3) ⊆
        segment ℝ (C.point i.castSucc) (C.point i.succ)
  have step (i : Fin C.size) (before : ∀ j : Fin C.size, j < i → ℝ) : ∃ z, Good i before z := by
    let f : ι ⊕ ({j // j < i} × Bool) → R3 := (Sum.elim first fun k => (legs i before k).1)
    let g : ι ⊕ ({j // j < i} × Bool) → R3 := (Sum.elim last fun k => (legs i before k).2)
    obtain ⟨c,pc,_,_,clear⟩ := positive_replacement f g (C.negative_piece neg i) (C.sign i)
      (by rcases C.unitSign i with h | h <;> rw [h] <;> norm_num) (by
        intro j x hx y hy he
        cases j with
        | inl j => exact C.crossings i j x hx y hy he
        | inr k =>
          have off : signedArea (project a) (project b) (project (lift (q k.1.val) (before _ k.1.property))) ≠ 0 :=
            C.off_line neg forward _
          rcases k with ⟨j,(_|_)⟩ <;>
            obtain rfl := (leg_intersection ne off _ hx (C.piece_subset i hy) he).2 <;> exact le_rfl)
      (forward i).1 (forward i).2
    refine ⟨c 2,?_⟩
    have eq : lift (q i) (c 2) = c := pc ▸ lift_proj c
    simpa only [Good,eq] using clear
  let z := (wellFounded_lt (α := Fin C.size)).fix (fun i before => (step i before).choose)
  have good (i : Fin C.size) : Good i (fun j _ => z j) (z i) := by
    generalize he : z i = t
    rw [show z i = (step i (fun j _ => z j)).choose from WellFounded.fix_eq ..] at he
    exact he ▸ (step i (fun j _ => z j)).choose_spec
  refine ⟨fun i => lift (q i) (z i), fun _ => rfl,fun i => ⟨fun j => good i (.inl j),?_⟩⟩
  intro j hj x hx
  rcases hx with ⟨left | right, hd⟩
  · exact good i (.inr (⟨j,hj⟩,false)) ⟨left,hd⟩
  · exact good i (.inr (⟨j,hj⟩,true)) ⟨right,hd⟩

end
end Submission.Lib.RelativeGraphBraiding
