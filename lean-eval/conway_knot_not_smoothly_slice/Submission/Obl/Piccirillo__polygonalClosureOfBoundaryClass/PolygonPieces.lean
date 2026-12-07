import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.PolygonSheets
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.Diamond
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.SlabTracks
import Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid.EdgeLists

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass

open LeanEval.KnotTheory BraidClosure Set Function
open Lib Lib.ClosedBraidTrace Lib.DiskMeridians Lib.BraidBands Lib.BraidLee Lib.BraidCircuits
open Piccirillo__orientedPolygonsOfValidBraid
open scoped unitInterval

noncomputable section

/-- The endpoint formulas for the single ambient motion that aligns the whole rectangle. -/
structure BoxAlignment (m : ℕ) (c : ℝ) (F : R3 → R3) : Prop where
  front : ∀ x y z : ℝ, y ∈ Icc (0:ℝ) 1 → y ≤ 4*(-z) → y ≤ 4*(m+z) →
    F (mkR3 x y z) = diamondPoint c x (-(1-y/50)) ((1-y/50)*(1+2*z/m))
  rear : ∀ x y z : ℝ, y = 100 ∨ z = 0 ∨ z = -(m:ℝ) →
    F (mkR3 x y z) = diamondPoint c x (y/50-1) (1+2*z/m)

private def sideTime (j : Fin 4) : C(I,I) where
  toFun u := ⟨j.val/4+cornerClock u,by
    have bot := cornerClock_strictMono.monotone u.2.1
    have top := cornerClock_strictMono.monotone u.2.2
    rw [cornerClock_zero] at bot
    rw [cornerClock_one] at top
    have hj : (j.val : ℝ) ≤ 3 := by exact_mod_cast (show j.val ≤ 3 by omega)
    exact ⟨by positivity,by linarith⟩⟩
  continuous_toFun := (continuous_const.add (cornerClock_continuous.comp continuous_subtype_val)).subtype_mk _

private theorem sideTime_mono (j : Fin 4) : StrictMono (sideTime j) :=
  fun _ _ h => add_lt_add_right (cornerClock_strictMono h) _

private def depthTime (m k : ℕ) (hk : k < m) (l : SlabPiece) : C(I,I) where
  toFun u := ⟨(k+l.depth u)/m,by
    have h : l.depth (u:ℝ) ∈ Icc (0:ℝ) 1 := by
      cases l <;> simp only [SlabPiece.depth,mem_Icc] <;> constructor <;> linarith [u.2.1,u.2.2]
    have hm : (0:ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt hk
    have hb : (k:ℝ)+1 ≤ m := by exact_mod_cast hk
    exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg k) h.1) hm.le,(div_le_one hm).mpr (by linarith [h.2])⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    cases l <;> dsimp only [SlabPiece.depth] <;> fun_prop

private theorem depthTime_mono {m k : ℕ} (hk : k < m) (l : SlabPiece) :
    StrictMono (depthTime m k hk l) := by
  intro u v huv
  change ((k:ℝ)+l.depth u)/m < (k+l.depth v)/m
  apply div_lt_div_of_pos_right _ (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk))
  have h : (u:ℝ) < v := huv
  cases l <;> dsimp only [SlabPiece.depth] <;> linarith

/-- A crossing piece contributes its strictly increasing positive page angle.
The slab depth and the polygon's edge parameter can have different speeds. -/
theorem onPage_slab {n : ℕ} {w : List ℤ} {K : Conf n} {p : Path K K} {c : ℝ}
    (hp : HasPolygonPages w c p) {F : R3 → R3} (hF : BoxAlignment w.length c F)
    (j : Fin w.length) (i : Fin n) (l : SlabPiece) (hl : l ∈ pieces w[j] (i.val+1)) :
    OnPolygonPage p (fun u => F (slabPoint w[j] j.val (i.val+1) l u)) := by
  let d := depthTime w.length j.val j.isLt l
  let θ := (sideTime 0).comp d
  refine ⟨θ,(sideTime_mono 0).comp (depthTime_mono j.isLt l),?_⟩
  intro u
  let v := slabPoint w[j] j.val (i.val+1) l u
  have hs := RectanglePages.slab_in_front j.isLt w[j] (i.val+1) l u.2
  have hv : mkR3 (v 0) (v 1) (v 2) = v := by ext k; fin_cases k <;> rfl
  have f : F v = diamondPoint c (v 0) (-(1-v 1/50)) ((1-v 1/50)*(1-2*(d u:ℝ))) := by
    have eq : 1+2*(v 2)/w.length = 1-2*(d u:ℝ) := by
      change 1+2*(-(j.val:ℝ)-l.depth u)/w.length = 1-2*((j.val+l.depth u)/w.length)
      ring
    exact (congrArg F hv.symm).trans (eq ▸ hF.front _ _ _ hs.1 hs.2.1 hs.2.2)
  have hd : l.depth (u:ℝ) ∈ Icc (0:ℝ) 1 := by
    cases l <;> simp only [SlabPiece.depth,mem_Icc] <;> constructor <;> linarith [u.2.1,u.2.2]
  let b : I := ⟨l.depth u,hd⟩
  have hpc := hp.1 j b (θ u) (by change (0:ℝ)/4+cornerClock _ = _; simp [cornerClock,sideAngle,d,b,depthTime])
  have hb := RectanglePages.boxPoint_at_depth w[j] j.val (i.val+1) l hl u u.2
  change RectanglePages.boxPoint w[j] b (i.val+1) = ⟨v 0,v 1⟩ at hb
  have mem : diamondFiber c (d u) (v 0) (v 1) ∈ ((p (θ u)).val : Set ℂ) := by
    rw [hpc]
    refine ⟨i,?_⟩
    change diamondFiber c (d u) (RectanglePages.boxPoint w[j] b (i.val+1)).re
      (RectanglePages.boxPoint w[j] b (i.val+1)).im = _
    rw [hb]
  refine ⟨_,mem,?_⟩
  change tubePoint (phase ((0:ℝ)/4 + cornerClock (d u))) _ = F v
  simpa only [zero_div,zero_add,f] using (diamond_front c (d u) (v 0) (v 1)).symm

private theorem onPage_return {n : ℕ} {w : List ℤ} {K : Conf n} {p : Path K K} {c : ℝ}
    (hp : HasPolygonPages w c p) {F : R3 → R3} (j : Fin 4) (hj : j.val ≠ 0)
    (i : Fin n) {v : I → R3}
    (h : ∀ u : I, F (v u) =
      tubePoint (phase (j.val/4+cornerClock u)) (diamondFiber c u (i.val+1) 0)) :
    OnPolygonPage p (fun u => F (v u)) := by
  refine ⟨sideTime j,sideTime_mono j,fun u => ?_⟩
  have he := hp.2 j (.inl hj) u (sideTime j u) rfl
  refine ⟨diamondFiber c u (i.val+1) 0,?_,(h u).symm⟩
  rw [he]
  exact ⟨i,by change diamondFiber c u _ _ = _; simp [standardPoint]⟩

theorem onPage_returns {n : ℕ} {w : List ℤ} {K : Conf n} {p : Path K K} {c : ℝ}
    (hw : w ≠ []) (hp : HasPolygonPages w c p) {F : R3 → R3} (hF : BoxAlignment w.length c F)
    (i : Fin n) (e : ClosureEdge) (he : e ∈ [.bottom (i.val+1),.back (i.val+1),.top (i.val+1)]) :
    OnPolygonPage p (fun u => F (e.point w.length u)) := by
  have hm : (w.length:ℝ) ≠ 0 := (Nat.cast_pos.mpr (List.length_pos_iff.mpr hw)).ne'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl
  · apply onPage_return hp (1 : Fin 4) (by decide) i
    intro u
    rw [ClosureEdge.point,hF.rear _ _ _ (.inr (.inr rfl))]
    convert diamond_bottom c u (i.val+1) using 2 <;>
      push_cast <;> (try dsimp) <;> field_simp [hm] <;> ring
  · apply onPage_return hp (2 : Fin 4) (by decide) i
    intro u
    rw [ClosureEdge.point,hF.rear _ _ _ (.inl rfl)]
    convert diamond_back c u (i.val+1) using 2 <;>
      push_cast <;> (try dsimp) <;> field_simp [hm] <;> ring
  · apply onPage_return hp (3 : Fin 4) (by decide) i
    intro u
    rw [ClosureEdge.point,hF.rear _ _ _ (.inr (.inl rfl))]
    convert diamond_top c u (i.val+1) using 2 <;>
      push_cast <;> (try dsimp) <;> field_simp [hm] <;> ring

end
end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
