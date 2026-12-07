-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0325 at 42d917d,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/Static/Cover.lean.
-- Adapted from o143/x0318, commit 52d5e45, Cover.lean.
import Submission.Lib.KirbyBands

/-! An oriented triangle table covers the interior of its rectangular boundary.
A vertical ray has cancelling contributions on all paired internal edges. -/

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.Static

open Set AffineMap Submission.Lib.KirbyBands

structure Face where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq, Inhabited

def Face.edges (f : Face) : List (ℕ × ℕ) := [(f.a,f.b),(f.b,f.c),(f.c,f.a)]
def Face.corners (f : Face) (p : ℕ → Plane) : Set Plane := {p f.a,p f.b,p f.c}
def Face.region (f : Face) (p : ℕ → Plane) := convexHull ℚ (f.corners p)

private def hitY (a b : Plane) (x : ℚ) : ℚ :=
  a.2 + ((x-a.1)/(b.1-a.1))*(b.2-a.2)

private theorem hit_mem {a b : Plane} {x : ℚ} (ha : a.1 ≤ x) (hb : x < b.1) :
    (x,hitY a b x) ∈ segment ℚ a b := by
  let t := (x-a.1)/(b.1-a.1)
  have pos : 0 < b.1-a.1 := sub_pos.mpr (ha.trans_lt hb)
  rw [segment_eq_image_lineMap]
  refine ⟨t,⟨div_nonneg (sub_nonneg.mpr ha) pos.le,(div_le_one pos).mpr (by linarith)⟩,?_⟩
  ext <;> simp [lineMap_apply_module,t,hitY] <;> field_simp <;> ring

private def ray (z a b : Plane) : ℤ :=
  (if a.1 ≤ z.1 ∧ z.1 < b.1 ∧ hitY a b z.1 ≤ z.2 then 1 else 0) -
  (if b.1 ≤ z.1 ∧ z.1 < a.1 ∧ hitY b a z.1 ≤ z.2 then 1 else 0)

private theorem ray_swap (z a b : Plane) : ray z b a = -ray z a b := by simp [ray]

private theorem betweenY {C : Set Plane} (hc : Convex ℚ C) {z : Plane} {u v : ℚ}
    (hu : (z.1,u) ∈ C) (hv : (z.1,v) ∈ C) (lo : u ≤ z.2) (hi : z.2 ≤ v) : z ∈ C := by
  let A : ℚ →ᵃ[ℚ] Plane := (AffineMap.const ℚ ℚ z.1).prod (AffineMap.id ℚ ℚ)
  have h := (hc.affine_preimage A).segment_subset hu hv
  exact h ((segment_eq_Icc (lo.trans hi)).symm ▸ ⟨lo,hi⟩ : z.2 ∈ segment ℚ u v)

private theorem outsideRay {C : Set Plane} {z : Plane} (hc : Convex ℚ C) (hz : z ∉ C) :
    ∃ d : Plane → ℤ, ∀ a ∈ C, ∀ b ∈ C, ray z a b = d a - d b := by
  by_cases low : ∃ u : ℚ, (z.1,u) ∈ C ∧ u ≤ z.2
  · obtain ⟨u,hu,lo⟩ := low
    have below (a b : Plane) (ha : a ∈ C) (hb : b ∈ C) (h₁ : a.1 ≤ z.1) (h₂ : z.1 < b.1) :
        hitY a b z.1 ≤ z.2 := by
      by_contra! h
      exact hz (betweenY hc hu (hc.segment_subset ha hb (hit_mem h₁ h₂)) lo h.le)
    refine ⟨fun a => if a.1 ≤ z.1 then 1 else 0,fun a ha b hb => ?_⟩
    by_cases g : a.1 ≤ z.1 <;> by_cases k : b.1 ≤ z.1
    · simp [ray,g,k,not_lt.mpr g,not_lt.mpr k]
    · simp [ray,g,k,lt_of_not_ge k,below a b ha hb g (lt_of_not_ge k)]
    · simp [ray,g,k,lt_of_not_ge g,below b a hb ha k (lt_of_not_ge g)]
    · simp [ray,g,k]
  · have no (a b : Plane) (ha : a ∈ C) (hb : b ∈ C) :
        ¬(a.1 ≤ z.1 ∧ z.1 < b.1 ∧ hitY a b z.1 ≤ z.2) :=
      fun ⟨h₁,h₂,h₃⟩ => low ⟨_,hc.segment_subset ha hb (hit_mem h₁ h₂),h₃⟩
    exact ⟨fun _ => 0, fun a ha b hb => by simp [ray,no _ _ ha hb,no _ _ hb ha]⟩

private def score (p : ℕ → Plane) (z : Plane) (es : List (ℕ × ℕ)) : ℤ :=
  (es.map (fun e => ray z (p e.1) (p e.2))).sum

private theorem score_reverse (p : ℕ → Plane) (z : Plane) (es : List (ℕ × ℕ)) :
    score p z (es.map Prod.swap) = -score p z es := by
  induction es with
  | nil => simp [score]
  | cons e es ih =>
    change ray z (p e.2) (p e.1) + score p z (es.map Prod.swap) = -(ray z (p e.1) (p e.2) + score p z es)
    rw [ray_swap,ih]; abel

private theorem zero_outside (p : ℕ → Plane) (z : Plane) (faces : List Face)
    (out : ∀ f ∈ faces, z ∉ f.region p) : score p z (faces.flatMap Face.edges) = 0 := by
  induction faces with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨d,h⟩ := outsideRay (convex_convexHull ℚ (f.corners p)) (out f (by simp))
    have mem {i} (hi : i ∈ [f.a,f.b,f.c]) : p i ∈ f.region p := by
      apply subset_convexHull
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl <;> simp [Face.corners]
    change ray z (p f.a) (p f.b) + (ray z (p f.b) (p f.c) + (ray z (p f.c) (p f.a) + score p z (fs.flatMap Face.edges))) = _
    rw [h _ (mem (by simp)) _ (mem (by simp)),h _ (mem (by simp)) _ (mem (by simp)),
      h _ (mem (by simp)) _ (mem (by simp)),ih (fun g hg => out g (by simp [hg]))]
    abel

def BalancedBoundary (faces : List Face) (rim : List (ℕ × ℕ)) : Prop :=
  let es := faces.flatMap Face.edges
  (es ++ rim.map Prod.swap).Perm ((es.map Prod.swap) ++ rim)

theorem covered_of_ray {p : ℕ → Plane} {z : Plane} {faces : List Face}
    {rim : List (ℕ × ℕ)} (hb : BalancedBoundary faces rim) (hr : score p z rim ≠ 0) :
    ∃ f ∈ faces, z ∈ f.region p := by
  by_contra! missing
  have sum := (hb.map (fun e => ray z (p e.1) (p e.2))).sum_eq
  have append (a b) : score p z (a++b) = score p z a + score p z b := by simp [score]
  change score p z (_ ++ _) = score p z (_ ++ _) at sum
  rw [append,append,score_reverse,score_reverse,zero_outside _ _ _ missing] at sum
  omega

def squareRim (a b c d : ℕ) : List (ℕ × ℕ) := [(a,b),(b,c),(c,d),(d,a)]

theorem covered_rectangle {p : ℕ → Plane} {z : Plane} {faces : List Face} {a b c d : ℕ}
    {l r s t : ℚ} (hb : BalancedBoundary faces (squareRim a b c d))
    (pa : p a = (l,s)) (pb : p b = (r,s)) (pc : p c = (r,t)) (pd : p d = (l,t))
    (hx : z.1 ∈ Ico l r) (hy : z.2 ∈ Ico s t) : ∃ f ∈ faces, z ∈ f.region p := by
  apply covered_of_ray hb
  simp [score,squareRim,ray,hitY,pa,pb,pc,pd,hx.1,hx.2,hy.1,hy.2.not_ge,hx.2.not_ge,hx.1.not_gt]

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.Static
