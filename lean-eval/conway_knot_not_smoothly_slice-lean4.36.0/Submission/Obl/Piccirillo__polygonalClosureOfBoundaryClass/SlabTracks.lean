-- Adapted from o011 x0019, 66c7cf0, SlabTracks.lean.
import Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid.Slabs
import Submission.Lib.DiskMeridians

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.RectanglePages

open Function Set Complex LeanEval.KnotTheory
open Submission.Lib.BraidLee
open Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid
open Submission.Lib.DiskMeridians (crossingPoint)

noncomputable def across (t : ℝ) := max 0 (min 1 (2*t-1/2))
noncomputable def height (t : ℝ) := min 1 (4*min t (1-t))

/-- The fiber point at normalized depth t of one actual PL crossing slab. -/
noncomputable def boxPoint (g : ℤ) (t : ℝ) (p : ℕ) : ℂ :=
  let u := if p = overSlot g then across t else t
  ⟨(1-u)*p+u*endPos [g] p, if p = overSlot g then height t else 0⟩

private theorem at_raised {l : SlabPiece} (hl : l ∈ [.rise,.bridge,.fall]) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    across (l.depth u) = l.across u ∧ height (l.depth u) = l.liftY u := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl <;>
    simp only [across,height,SlabPiece.depth,SlabPiece.across,SlabPiece.liftY]
  all_goals grind

theorem boxPoint_at_depth (g : ℤ) (j p : ℕ) (l : SlabPiece) (hl : l ∈ pieces g p)
    (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : boxPoint g (l.depth u) p =
    ⟨slabPoint g j p l u 0,slabPoint g j p l u 1⟩ := by
  by_cases ho : p = overSlot g
  · obtain ⟨ha,hh⟩ := at_raised (by simpa [pieces,ho] using hl) hu
    apply Complex.ext <;> simp [boxPoint,ho,ha,hh,slabPoint,LeanEval.KnotTheory.BraidClosure.mkR3]
  · obtain rfl : l = .ground := by simpa [pieces,ho] using hl
    apply Complex.ext <;> simp [boxPoint,ho,SlabPiece.depth,SlabPiece.across,SlabPiece.liftY,
      slabPoint,LeanEval.KnotTheory.BraidClosure.mkR3]

theorem slab_in_front {m j : ℕ} (hj : j < m) (g : ℤ) (p : ℕ) (l : SlabPiece)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    let v := slabPoint g j p l u
    v 1 ∈ Icc (0:ℝ) 1 ∧ v 1 ≤ 4*(-(v 2)) ∧ v 1 ≤ 4*(m+v 2) := by
  have hj' : (j:ℝ)+1 ≤ m := by exact_mod_cast hj
  have h₀ : 0 ≤ (j:ℝ) := by positivity
  change l.liftY u ∈ Icc (0:ℝ) 1 ∧ l.liftY u ≤ 4*(-(-(j:ℝ)-l.depth u)) ∧
    l.liftY u ≤ 4*(m+(-(j:ℝ)-l.depth u))
  cases l <;> simp only [SlabPiece.liftY,SlabPiece.depth,mem_Icc] <;>
    exact ⟨⟨by linarith [hu.1,hu.2],by linarith [hu.1,hu.2]⟩,by linarith [hu.1,hu.2],by linarith [hu.1,hu.2]⟩

private theorem across_bounds (t : ℝ) : across t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩

private theorem height_pos {t : ℝ} (lo : 0 < t) (hi : t < 1) : 0 < height t :=
  lt_min zero_lt_one (mul_pos (by norm_num) (lt_min lo (sub_pos.mpr hi)))

/-- Linear deformation of the actual lifted/ground tracks to the signed
parabolic exchange in the displayed geometric generator. -/
noncomputable def slabHomotopy (g : ℤ) (s t : ℝ) (p : ℕ) : ℂ :=
  let a := boxPoint g t p
  let b := crossingPoint g.natAbs t p
  let c := if 0 < g then b else star b
  (1-(s:ℂ))*a+s*c

theorem slabHomotopy_cont (g : ℤ) (p : ℕ) : Continuous fun z : ℝ × ℝ => slabHomotopy g z.1 z.2 p := by
  have mk {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) : Continuous (fun t => (⟨a t,b t⟩ : ℂ)) :=
    equivRealProdCLM.symm.continuous.comp (ha.prodMk hb)
  have ax : Continuous across := by unfold across; fun_prop
  have ay : Continuous height := by unfold height; fun_prop
  have ca : Continuous (fun t => boxPoint g t p) := by
    by_cases ho : p = overSlot g <;> simp only [boxPoint,ho,↓reduceIte]
    all_goals apply mk <;> fun_prop (disch := assumption)
  have cb : Continuous (fun t => crossingPoint g.natAbs t p) := by unfold crossingPoint; split_ifs <;> fun_prop
  unfold slabHomotopy
  split_ifs <;> fun_prop (disch := assumption)

private theorem end_left (g : ℤ) : endPos [g] g.natAbs = g.natAbs+1 := by simp [endPos]
private theorem end_right (g : ℤ) : endPos [g] (g.natAbs+1) = g.natAbs := by simp [endPos]

theorem slabHomotopy_range {g : ℤ} {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    {p : ℕ} (h : p = g.natAbs ∨ p = g.natAbs+1) :
    (slabHomotopy g s t p).re ∈ Icc (g.natAbs:ℝ) (g.natAbs+1) := by
  let k : ℝ := g.natAbs
  have linear {x y a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc k (k+1)) (hy : y ∈ Icc k (k+1)) :
      (1-a)*x+a*y ∈ Icc k (k+1) := (convex_Icc k (k+1)) hx hy (sub_nonneg.mpr ha.2) ha.1 (by ring)
  have left : k ∈ Icc k (k+1) := ⟨le_rfl,by linarith⟩
  have right : k+1 ∈ Icc k (k+1) := ⟨by linarith,le_rfl⟩
  have hbox : (boxPoint g t p).re ∈ Icc k (k+1) := by
    rcases h with rfl|rfl <;> simp only [boxPoint,end_left,end_right,Nat.cast_add,Nat.cast_one]
    · exact linear (by split_ifs <;> first | exact ht | exact across_bounds t) left right
    · exact linear (by split_ifs <;> first | exact ht | exact across_bounds t) right left
  have hcross : (crossingPoint g.natAbs t p).re ∈ Icc k (k+1) := by
    rcases h with rfl|rfl <;> simp [crossingPoint,k] <;> constructor <;> linarith [ht.1,ht.2]
  have re : (slabHomotopy g s t p).re = (1-s)*(boxPoint g t p).re+s*(crossingPoint g.natAbs t p).re := by
    by_cases hg : 0 < g <;> simp [slabHomotopy,hg]
  rw [re]; exact linear hs hbox hcross

theorem slabHomotopy_fixed {g : ℤ} {p : ℕ} (l : p ≠ g.natAbs) (r : p ≠ g.natAbs+1) (s t : ℝ) :
    slabHomotopy g s t p = p := by
  have o : p ≠ overSlot g := by unfold overSlot; split_ifs <;> assumption
  have e : endPos [g] p = p := by simp [endPos,l,r]
  have a : boxPoint g t p = p := by apply Complex.ext <;> simp [boxPoint,o,e] <;> ring
  simp [slabHomotopy,crossingPoint,l,r,a]; ring

theorem slabHomotopy_zero (g : ℤ) (p : ℕ) (s : ℝ) : slabHomotopy g s 0 p = p := by
  have a : boxPoint g 0 p = p := by
    apply Complex.ext <;> by_cases h : p = overSlot g <;> simp [boxPoint,h,across,height]
  simp [slabHomotopy,crossingPoint,a]; ring

theorem slabHomotopy_one (g : ℤ) (p : ℕ) (s : ℝ) :
    slabHomotopy g s 1 p = ((Equiv.swap g.natAbs (g.natAbs+1) p : ℕ) : ℂ) := by
  have a : boxPoint g 1 p = endPos [g] p := by
    apply Complex.ext <;> by_cases h : p = overSlot g <;> norm_num [boxPoint,h,across,height]
  by_cases l : p = g.natAbs
  · subst p; simp [slabHomotopy,crossingPoint,a,end_left] <;> ring
  by_cases r : p = g.natAbs+1
  · subst p; simp [slabHomotopy,crossingPoint,a,end_right] <;> ring
  rw [slabHomotopy_fixed l r,Equiv.swap_apply_of_ne_of_ne l r]

private theorem distinct_heights {g : ℤ} {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (lo : 0 < t) (hi : t < 1) :
    (slabHomotopy g s t g.natAbs).im ≠ (slabHomotopy g s t (g.natAbs+1)).im := by
  have a : 0 < height t := height_pos lo hi
  have b : 0 < t*(1-t) := mul_pos lo (sub_pos.mpr hi)
  have pos : 0 < (1-s)*height t+s*(2*(t*(1-t))) := by
    rcases eq_or_lt_of_le hs.1 with h|h
    · rw [← h]; simpa using a
    · positivity [hs.2]
  by_cases h : 0 < g <;> simp [slabHomotopy,boxPoint,crossingPoint,overSlot,h] <;> linarith

theorem slabHomotopy_injective (g : ℤ) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    Injective (slabHomotopy g s t) := by
  rcases eq_or_lt_of_le ht.1 with h|lo
  · rw [← h,show slabHomotopy g s 0 = Nat.cast from funext fun p => slabHomotopy_zero g p s]
    exact Nat.cast_injective
  rcases eq_or_lt_of_le ht.2 with h|hi
  · rw [h,show slabHomotopy g s 1 = Nat.cast ∘ Equiv.swap g.natAbs (g.natAbs+1) from
      funext fun p => slabHomotopy_one g p s]
    exact Nat.cast_injective.comp (Equiv.swap ..).injective
  have disj {i j : ℕ} (a : i = g.natAbs ∨ i = g.natAbs+1) (l : j ≠ g.natAbs) (r : j ≠ g.natAbs+1) :
      slabHomotopy g s t i ≠ slabHomotopy g s t j := by
    intro e
    have h := slabHomotopy_range hs ht a
    rw [e,slabHomotopy_fixed l r] at h
    have h₁ : g.natAbs ≤ j := by exact_mod_cast h.1
    have h₂ : j ≤ g.natAbs+1 := by exact_mod_cast h.2
    omega
  intro i j e
  by_cases a : i = g.natAbs ∨ i = g.natAbs+1
  · by_cases b : j = g.natAbs ∨ j = g.natAbs+1
    · rcases a with rfl|rfl <;> rcases b with rfl|rfl
      · rfl
      · exact (distinct_heights hs lo hi (congrArg Complex.im e)).elim
      · exact (distinct_heights hs lo hi (congrArg Complex.im e.symm)).elim
      · rfl
    · exact (disj a (fun h => b (Or.inl h)) (fun h => b (Or.inr h)) e).elim
  · by_cases b : j = g.natAbs ∨ j = g.natAbs+1
    · exact (disj b (fun h => a (Or.inl h)) (fun h => a (Or.inr h)) e.symm).elim
    · rw [slabHomotopy_fixed (fun h => a (Or.inl h)) (fun h => a (Or.inr h)),
        slabHomotopy_fixed (fun h => b (Or.inl h)) (fun h => b (Or.inr h))] at e
      exact Nat.cast_injective e

end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.RectanglePages
