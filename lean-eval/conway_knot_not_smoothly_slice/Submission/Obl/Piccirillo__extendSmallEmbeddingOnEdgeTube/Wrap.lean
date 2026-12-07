import Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube.Coordinates

noncomputable section
namespace Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube
open Set Filter Topology Function Change

theorem change_ext {a b : Change E} (h : a.f = b.f) (k : a.g = b.g) : a = b := by
  cases a; cases b; congr

def copy (a : Change E) (i : Fin 3) (m : ℤ) := carry (slide i m) a

theorem copy_add (a : Change E) i m n : copy (copy a i n) i m = copy a i (m+n) := by
  apply change_ext <;> funext k x <;> simp [copy,carry,slide_symm,slide_add,add_comm]

def tile (a : Change E) (i : Fin 3) : Change E :=
  ⟨fun n x => (copy a i ⌊x i⌋).f n x,fun n x => (copy a i ⌊x i⌋).g n x⟩

def wrap (a : Change E) (i : Fin 3) := tile (seam a i) i

private theorem tile_same {a : Change E} {i : Fin 3} {x : E} (m : ℤ)
    (hm : m = ⌊x i⌋) (hmatch : x i = m → Same (copy a i (m-1)) (copy a i m) x) :
    Same (tile a i) (copy a i m) x := by
  have hl : (m:ℝ) ≤ x i := hm ▸ Int.floor_le _
  have hr : x i < (m:ℝ)+1 := hm ▸ Int.lt_floor_add_one _
  have hh : ∀ᶠ p in near x, p.2 i < (m:ℝ)+1 :=
    tendsto_snd.eventually ((continuous_apply i).continuousAt.eventually_lt continuousAt_const hr)
  rcases hl.eq_or_lt with he | he
  · have hb : ∀ᶠ p in near x, (m:ℝ)-1 < p.2 i := tendsto_snd.eventually
      (continuousAt_const.eventually_lt (continuous_apply i).continuousAt (by linarith))
    have prop {y : E} (hb : (m:ℝ)-1 < y i) (ht : y i < (m:ℝ)+1) :
        ⌊y i⌋ = m-1 ∨ ⌊y i⌋ = m := by
      by_cases hy : (m:ℝ) ≤ y i
      · exact Or.inr (Int.floor_eq_iff.mpr ⟨hy,ht⟩)
      · left
        apply Int.floor_eq_iff.mpr
        push_cast
        constructor <;> linarith
    constructor
    · filter_upwards [hb,hh,(hmatch he.symm).1] with p lo hi eq
      rcases prop lo hi with h|h <;> simp [tile,h,eq]
    · filter_upwards [hb,hh,(hmatch he.symm).2] with p lo hi eq
      rcases prop lo hi with h|h <;> simp [tile,h,eq]
  · have hb : ∀ᶠ p in near x, (m:ℝ) < p.2 i := tendsto_snd.eventually
      (continuousAt_const.eventually_lt (continuous_apply i).continuousAt he)
    have h : ∀ᶠ p in near x, ⌊p.2 i⌋ = m := hb.mp (hh.mono fun _ ht hl =>
      Int.floor_eq_iff.mpr ⟨hl.le,ht⟩)
    constructor <;> filter_upwards [h] with p hp <;> simp [tile,hp]

def fiber (i : Fin 3) (x : E) : Set E := {y | ∀ j ≠ i, y j = x j}

private theorem copy_at_zero (a : Change E) i : copy a i 0 = a := by
  apply change_ext <;> funext n x <;> simp [copy,carry,slide_symm]

private theorem wrap_piece {a : Change E} {i} {x : E}
    (H : ∀ y ∈ fiber i x, |y i| ≤ 3 → a.At y y) :
    Same (wrap a i) (copy (seam a i) i ⌊x i⌋) x ∧
      (copy (seam a i) i ⌊x i⌋).At x x := by
  let m := ⌊x i⌋
  let y := (slide i m).symm x
  have hy : y ∈ fiber i x := fun j hj => by simp [y,slide_symm,slide_other hj]
  have hy' : y i = x i - m := by simp [y,slide_symm,sub_eq_add_neg]
  have hy0 : 0 ≤ y i := by rw [hy']; linarith [Int.floor_le (x i)]
  have hy1 : y i < 1 := by rw [hy']; linarith [Int.lt_floor_add_one (x i)]
  have ha {z : E} (hz : z ∈ fiber i x) (l : -1 ≤ z i) (u : z i ≤ 2) : a.At z z :=
    H _ hz (abs_le.mpr ⟨by linarith,by linarith⟩)
  have reg := ha hy (by linarith) (by linarith)
  have shiftreg : a.At ((slide i 1).symm y) ((slide i 1).symm y) := by
    apply ha
    · intro j hj; simpa [slide_symm,slide_other hj] using hy j hj
    all_goals simp only [slide_symm,slide_same,Int.cast_neg,Int.cast_one]; linarith
  have stre : stretchAxis i y i = y i + min 1 (max 0 (2*y i-1/2)) := by
    simp [stretchAxis,Piccirillo__nestedBallAnnulusChart.stretch]
  have kreg : a.At ((slide i 1).symm (stretchAxis i y)) ((slide i 1).symm (stretchAxis i y)) := by
    apply ha
    · intro j hj; simpa [slide_symm,slide_other hj,stretch_other hj] using hy j hj
    all_goals simp only [slide_symm,slide_same,Int.cast_neg,Int.cast_one,stre]
    · linarith [le_min (by norm_num : (0:ℝ) ≤ 1) (le_max_left 0 (2*y i-1/2))]
    · linarith [min_le_left 1 (max 0 (2*y i-1/2))]
  refine ⟨tile_same m rfl ?_,carry_at _ (seam_at reg shiftreg kreg)⟩
  intro he
  have y0 : y i = 0 := by rw [hy',he,sub_self]
  let z := (slide i (m-1)).symm x
  have z1 : z i = 1 := by simp [z,slide_symm,he]
  have zmem : z ∈ fiber i x := fun j hj => by simp [z,slide_symm,slide_other hj]
  have zy : (slide i 1).symm z = y := by simp [z,y,slide_symm,slide_add,sub_eq_add_neg,add_assoc,add_comm]
  have high := seam_high z1 (ha zmem (by linarith) (by linarith)) (zy ▸ reg)
  have hcopy := carry_same (slide i (m-1)) (y := x) high
  change Same (copy (seam a i) i (m-1)) (copy (copy a i 1) i (m-1)) x at hcopy
  rw [copy_add,sub_add_cancel] at hcopy
  exact hcopy.trans (carry_same (slide i m) (y := x) (seam_low (by linarith : y i < 1/4) reg shiftreg)).symm

theorem wrap_at {a : Change E} {i} {x : E}
    (H : ∀ y ∈ fiber i x, |y i| ≤ 3 → a.At y y) : (wrap a i).At x x :=
  (wrap_piece H).2.congr (wrap_piece H).1

theorem wrap_agree {a : Change E} {i} {x : E} (hx : x i = 0)
    (H : ∀ y ∈ fiber i x, |y i| ≤ 3 → a.At y y) : Same (wrap a i) a x := by
  have he := (wrap_piece H).1
  rw [hx,Int.floor_zero,copy_at_zero] at he
  apply he.trans (seam_low (by rw [hx]; norm_num) (H _ (fun _ _ => rfl) (by simp [hx])) ?_)
  apply H
  · intro j hj; simp [slide_symm,slide_other hj]
  · simp [slide_symm,hx]

/-- An entire fixed coordinate fiber only calls identity germs when the other
coordinate is wrapped. This preserves exact support bounds in tangential directions. -/
theorem wrap_fixed {a : Change E} {i} {x : E} {n : ℕ}
    (H : ∀ y ∈ fiber i x, a.f n y = y ∧ a.g n y = y) :
    (wrap a i).f n x = x ∧ (wrap a i).g n x = x := by
  have shiftmem (y : E) (hy : y ∈ fiber i x) (k : ℤ) : slide i k y ∈ fiber i x :=
    fun j hj => by rw [slide_other hj]; exact hy j hj
  have kmem (y : E) (hy : y ∈ fiber i x) : stretchAxis i y ∈ fiber i x :=
    fun j hj => (stretch_other hj _).trans (hy j hj)
  have T {y : E} (hy : y ∈ fiber i x) : (carry (slide i 1) a).f n y = y ∧
      (carry (slide i 1) a).g n y = y := by
    have hy' : (slide i 1).symm y ∈ fiber i x := by rw [slide_symm]; exact shiftmem _ hy _
    simp [carry,(H _ hy').1,(H _ hy').2]
  let y := (slide i ⌊x i⌋).symm x
  have hy : y ∈ fiber i x := by dsimp [y]; rw [slide_symm]; exact shiftmem x (fun _ _ => rfl) _
  have f₁ : (seam a i).f n y = y := by
    simp [seam,Change.trans,Change.symm,ofHomeo,(H _ hy).1,(T (kmem _ hy)).2,(T hy).1]
  have g₁ : (seam a i).g n y = y := by
    simp [seam,Change.trans,Change.symm,ofHomeo,(H _ hy).2,(T (kmem _ hy)).1,(T hy).2]
  change slide i ⌊x i⌋ ((seam a i).f n y) = x ∧ slide i ⌊x i⌋ ((seam a i).g n y) = x
  simp [f₁,g₁,y]

end Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube
