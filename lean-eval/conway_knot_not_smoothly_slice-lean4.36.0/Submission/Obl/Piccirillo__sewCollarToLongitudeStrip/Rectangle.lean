import Submission.Obl.Piccirillo__sewCollarToLongitudeStrip.Clocks

/-! Parametrize each nested rectangle about the left hole. On each side
the change of width is linear on the two triangles of the parameter square. -/
namespace Submission.Obl.Piccirillo__sewCollarToLongitudeStrip
open Set Submission.Lib.KirbyBands
noncomputable section

abbrev unitSeg := Icc (0:ℚ) 1
abbrev clockSeg := Icc (0:ℚ) 4
abbrev stripDom : Set Plane := clockSeg ×ˢ unitSeg

def xmax (u : ℚ) := (5-u)/2
def ymax (u : ℚ) := 3-u

def baseLen (i : Fin 4) : ℚ := ![3, 5/2, 3, 5/2] i

def width (i : Fin 4) (u : ℚ) := baseLen i - (baseLen i - 1)*u

theorem base_ge (i : Fin 4) : 1 ≤ baseLen i := by fin_cases i <;> norm_num [baseLen]

def tick (i : Fin 4) (u s : ℚ) := min (baseLen i * s) (s + (baseLen i-1)*(1-u))

private theorem tick_mono (i : Fin 4) (u : ℚ) : StrictMono (tick i u) := by
  intro x y h
  exact min_lt_min (mul_lt_mul_of_pos_left h (by linarith [base_ge i])) (by linarith)

private theorem tick_zero (i : Fin 4) {u : ℚ} (hu : u ∈ unitSeg) : tick i u 0 = 0 := by
  simp [tick, mul_nonneg (sub_nonneg.mpr (base_ge i)) (sub_nonneg.mpr hu.2)]

private theorem tick_one (i : Fin 4) {u : ℚ} (hu : u ∈ unitSeg) : tick i u 1 = width i u := by
  rw [tick,mul_one,min_eq_right]; unfold width; ring
  nlinarith [mul_nonneg (sub_nonneg.mpr (base_ge i)) hu.1]

private theorem tick_mem (i : Fin 4) {u s : ℚ} (hu : u ∈ unitSeg) (hs : s ∈ unitSeg) :
    tick i u s ∈ Icc 0 (width i u) := by
  rw [← tick_zero i hu, ← tick_one i hu]
  exact ⟨(tick_mono i u).monotone hs.1, (tick_mono i u).monotone hs.2⟩

private theorem tick_onto (i : Fin 4) {u w : ℚ} (hu : u ∈ unitSeg)
    (hw : w ∈ Icc 0 (width i u)) : ∃ s ∈ unitSeg, tick i u s = w := by
  let k := (baseLen i-1)*(1-u)
  have hk : 0 ≤ k := mul_nonneg (sub_nonneg.mpr (base_ge i)) (sub_nonneg.mpr hu.2)
  have hL : 0 < baseLen i := by linarith [base_ge i]
  let s := max (w / baseLen i) (w-k)
  have hval : tick i u s = w := by
    change min (baseLen i * max _ _) (max _ _ + k) = w
    rcases le_total (w/baseLen i) (w-k) with h | h
    · rw [max_eq_right h, sub_add_cancel,min_eq_right]
      simpa only [mul_div_cancel₀ _ hL.ne'] using mul_le_mul_of_nonneg_left h hL.le
    · rw [max_eq_left h, mul_div_cancel₀ _ hL.ne', min_eq_left]
      linarith
  refine ⟨s,⟨?_,?_⟩,hval⟩
  · exact (tick_mono i u).le_iff_le.mp (by rw [tick_zero i hu,hval]; exact hw.1)
  · exact (tick_mono i u).le_iff_le.mp (by rw [tick_one i hu,hval]; exact hw.2)

def sidePoint (i : Fin 4) (w u : ℚ) : Plane :=
  ![(xmax u,u+w), (xmax u-w,ymax u), (u,ymax u-w), (u+w,u)] i

def sideIndex (t : ℚ) : Fin 4 := if t < 1 then 0 else if t < 2 then 1 else if t < 3 then 2 else 3

def draw (z : Plane) : Plane :=
  let i := sideIndex z.1
  sidePoint i (tick i z.2 (z.1-i.val)) z.2

private theorem side_fraction {t : ℚ} (ht : t ∈ clockSeg) :
    t - (sideIndex t).val ∈ unitSeg := by
  unfold sideIndex; split_ifs <;> norm_num [unitSeg] at * <;> constructor <;> linarith [ht.1,ht.2]

private theorem side_fraction_lt {t : ℚ} (ht : t ∈ Ico 0 4) :
    t - (sideIndex t).val < 1 := by
  unfold sideIndex; split_ifs <;> norm_num at * <;> linarith [ht.2]

/-- The four parameter squares agree all the way across each common radial edge. -/
theorem draw_side (i : Fin 4) {s u : ℚ} (hs : s ∈ unitSeg) (hu : u ∈ unitSeg) :
    draw (i.val+s,u) = sidePoint i (tick i u s) u := by
  rcases hs.2.lt_or_eq with h | rfl
  · have hi : sideIndex (i.val+s) = i := by
      fin_cases i <;> unfold sideIndex <;> split_ifs <;> norm_num at * <;> linarith [hs.1]
    simp [draw,hi]
  · fin_cases i <;> norm_num [draw,sideIndex,tick_zero _ hu,tick_one _ hu,
      sidePoint,width,baseLen,xmax,ymax] <;> ring

private theorem draw_hit (i : Fin 4) {u w : ℚ} (hu : u ∈ unitSeg)
    (hw : w ∈ Icc 0 (width i u)) :
    ∃ t ∈ Icc (i.val : ℚ) (i.val+1), draw (t,u) = sidePoint i w u := by
  obtain ⟨s,hs,rfl⟩ := tick_onto i hu hw
  exact ⟨i.val+s, ⟨by linarith [hs.1],by linarith [hs.2]⟩,draw_side i hs hu⟩

def level (u : ℚ) := rim u (xmax u) u (ymax u)

private theorem side_mem (i : Fin 4) {u w : ℚ} (hu : u ∈ unitSeg)
    (hw : w ∈ Icc 0 (width i u)) : sidePoint i w u ∈ level u := by
  fin_cases i <;> norm_num [sidePoint,level,rim,rectangle,inside,xmax,ymax,width,baseLen,
    unitSeg] at * <;> grind

theorem draw_mem {t u : ℚ} (ht : t ∈ clockSeg) (hu : u ∈ unitSeg) : draw (t,u) ∈ level u :=
  side_mem _ hu (tick_mem _ hu (side_fraction ht))

private theorem level_sides {p : Plane} {u : ℚ} (hp : p ∈ level u) :
    ∃ (i : Fin 4), ∃ w ∈ Icc 0 (width i u), sidePoint i w u = p := by
  rcases p with ⟨x,y⟩
  simp [level,rim,rectangle,inside] at hp
  by_cases hr : x = xmax u
  · exact ⟨0,y-u,by simp [width,baseLen]; unfold ymax at hp; grind,by simp [sidePoint,hr]⟩
  by_cases ht : y = ymax u
  · exact ⟨1,xmax u-x,by norm_num [width,baseLen]; unfold xmax at *; grind,
      by simp [sidePoint,ht]⟩
  by_cases hl : x = u
  · exact ⟨2,ymax u-y,by norm_num [width,baseLen]; unfold ymax at *; grind,
      by simp [sidePoint,hl]⟩
  · have hb : y = u := by grind
    exact ⟨3,x-u,by norm_num [width,baseLen]; unfold xmax at *; grind,by simp [sidePoint,hb]⟩

theorem draw_level {p : Plane} {u : ℚ} (hu : u ∈ unitSeg) :
    p ∈ level u ↔ ∃ t ∈ clockSeg, draw (t,u) = p := by
  constructor
  · intro hp
    obtain ⟨i,w,hw,rfl⟩ := level_sides hp
    obtain ⟨t,ht,he⟩ := draw_hit i hu hw
    exact ⟨t, ⟨(Nat.cast_nonneg i.val).trans ht.1, ht.2.trans (by exact_mod_cast i.isLt)⟩,he⟩
  · rintro ⟨t,ht,rfl⟩; exact draw_mem ht hu

def depth (p : Plane) := min (min p.1 (5-2*p.1)) (min p.2 (3-p.2))

theorem level_depth {p : Plane} {u : ℚ} (hp : p ∈ level u) : depth p = u := by
  rcases p with ⟨a,b⟩
  simp [level,rim,rectangle,inside,xmax,ymax] at hp
  dsimp [depth]
  grind

def halfPants : Set Plane := rectangle 0 (5/2) 0 3 \ inside 1 2 1 2

theorem half_iff {p : Plane} : p ∈ halfPants ↔ ∃ u ∈ unitSeg, p ∈ level u := by
  rcases p with ⟨a,b⟩
  constructor
  · intro h
    refine ⟨depth (a,b), ?_, ?_⟩ <;>
      simp [depth,halfPants,level,rim,inside,rectangle,xmax,ymax,unitSeg] at * <;> grind
  · rintro ⟨u,hu,h⟩
    simp [halfPants,level,rim,inside,rectangle,xmax,ymax,unitSeg] at *
    grind

theorem draw_image : draw '' stripDom = halfPants := by
  ext p
  rw [half_iff]
  constructor
  · rintro ⟨⟨t,u⟩,⟨ht,hu⟩,rfl⟩; exact ⟨u,hu,draw_mem ht hu⟩
  · rintro ⟨u,hu,hp⟩
    obtain ⟨t,ht,rfl⟩ := (draw_level hu).mp hp
    exact ⟨(t,u),⟨ht,hu⟩,rfl⟩

theorem level_one : level 1 = rim 1 2 1 2 := by norm_num [level,xmax,ymax]

theorem draw_shared {t : ℚ} (h : t ∈ unitSeg) : draw (t,0) = (5/2,3*t) := by
  have := draw_side 0 h (show (0:ℚ) ∈ unitSeg by norm_num [unitSeg])
  simpa [sidePoint,tick,baseLen,xmax,min_eq_left (show 3*t ≤ t+(3-1) by linarith [h.2])] using this

theorem draw_wrap (t u : ℚ) (hu : u ∈ unitSeg) : draw (wrap t,u) = draw (t,u) := by
  by_cases h : t = 4
  · subst t
    norm_num [wrap,draw,sideIndex,tick_zero _ hu,tick_one _ hu,sidePoint,width,baseLen,xmax,ymax]
    ring
  · simp [wrap,h]

private theorem side_unique (i j : Fin 4) {u w v : ℚ} (hu : u ∈ unitSeg)
    (hw : w ∈ Ico 0 (width i u)) (hv : v ∈ Ico 0 (width j u))
    (he : sidePoint i w u = sidePoint j v u) : i = j ∧ w = v := by
  fin_cases i <;> fin_cases j <;>
    norm_num [sidePoint,xmax,ymax,width,baseLen,unitSeg,Prod.mk.injEq] at * <;> grind

theorem draw_eq_wrap {t s u v : ℚ} (ht : t ∈ clockSeg) (hs : s ∈ clockSeg)
    (hu : u ∈ unitSeg) (hv : v ∈ unitSeg) (he : draw (t,u) = draw (s,v)) :
    u = v ∧ wrap t = wrap s := by
  have huv : u = v := (level_depth (draw_mem ht hu)).symm.trans
    ((congrArg depth he).trans (level_depth (draw_mem hs hv)))
  subst v
  refine ⟨rfl,?_⟩
  rw [← draw_wrap t u hu, ← draw_wrap s u hu] at he
  have hcode (p : ℚ) (hp : p ∈ Ico 0 4) :
      tick (sideIndex p) u (p-(sideIndex p).val) ∈ Ico 0 (width (sideIndex p) u) := by
    rw [← tick_zero (sideIndex p) hu, ← tick_one (sideIndex p) hu]
    exact ⟨(tick_mono _ _).monotone (side_fraction ⟨hp.1,hp.2.le⟩).1,
      tick_mono _ _ (side_fraction_lt hp)⟩
  obtain ⟨hidx,hw⟩ := side_unique _ _ hu (hcode _ (wrap_mem ht)) (hcode _ (wrap_mem hs)) he
  rw [hidx] at hw
  linarith only [(tick_mono _ _).injective hw]

def outerHalf : Set Plane := {p | 0 ≤ p.1 ∧ p.1 ≤ 5/2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 3 ∧
  (p.1 = 0 ∨ p.2 = 0 ∨ p.2 = 3)}

theorem draw_return : (fun t => draw (t,0)) '' Icc 1 4 = outerHalf := by
  have hu : (0:ℚ) ∈ unitSeg := by norm_num [unitSeg]
  ext p
  constructor
  · rintro ⟨t,ht,rfl⟩
    have h : sideIndex t ≠ 0 := by
      unfold sideIndex; split_ifs <;> norm_num at *; linarith [ht.1]
    have hmem (i : Fin 4) (h : i ≠ 0) (w : ℚ) (hw : w ∈ Icc 0 (width i 0)) :
        sidePoint i w 0 ∈ outerHalf := by
      fin_cases i <;> norm_num [width,baseLen,sidePoint,outerHalf,xmax,ymax] at * <;> grind
    exact hmem _ h _ (tick_mem _ hu (side_fraction ⟨by linarith [ht.1],ht.2⟩))
  · rcases p with ⟨x,y⟩
    rintro ⟨hx,hx',hy,hy',he⟩
    have hit (i : Fin 4) (hi : 1 ≤ i.val) (w : ℚ) (hw : w ∈ Icc 0 (width i 0))
        (hs : sidePoint i w 0 = (x,y)) : (x,y) ∈ (fun t => draw (t,0)) '' Icc 1 4 := by
      obtain ⟨t,ht,he⟩ := draw_hit i hu hw
      exact ⟨t,⟨(show (1:ℚ) ≤ i.val by exact_mod_cast hi).trans ht.1,
        ht.2.trans (by exact_mod_cast i.isLt)⟩,he.trans hs⟩
    rcases he with he | he | he
    · exact hit 2 (by decide) (3-y) (by norm_num [width,baseLen]; grind)
        (by simp [sidePoint,ymax]; exact he.symm)
    · exact hit 3 (by decide) x (by norm_num [width,baseLen]; grind)
        (by simpa [sidePoint] using he.symm)
    · exact hit 1 (by decide) (5/2-x) (by norm_num [width,baseLen]; grind)
        (by simp [sidePoint,xmax,ymax]; exact he.symm)

/-- Each planar sector is an affine image of the graph of a scalar minimum. -/
private def sideAffine (i : Fin 4) : Plane →ᵃ[ℚ] Plane :=
  let W : Plane →ᵃ[ℚ] ℚ := AffineMap.fst
  let U : Plane →ᵃ[ℚ] ℚ := AffineMap.snd
  let X := (1/2:ℚ) • (AffineMap.const ℚ Plane (5:ℚ) - U)
  let Y := AffineMap.const ℚ Plane (3:ℚ) - U
  ![X.prod (U+W),(X-W).prod Y,U.prod (Y-W),(U+W).prod U] i

private theorem sideAffine_apply (i : Fin 4) (w u : ℚ) :
    sideAffine i (w,u) = sidePoint i w u := by
  fin_cases i <;> apply Prod.ext <;>
    simp [sideAffine,sidePoint,xmax,ymax] <;> ring

theorem strip_poly : Poly stripDom := (Poly.interval 0 4).prod (Poly.interval 0 1)

theorem draw_pl : PL stripDom draw := by
  classical
  let S (i : Fin 4) := Icc (i.val:ℚ) (i.val+1) ×ˢ unitSeg
  have pieces (i : Fin 4) : PL (S i) draw := by
    have hs : Poly (S i) := (Poly.interval _ _).prod (Poly.interval 0 1)
    let U : Plane →ᵃ[ℚ] ℚ := AffineMap.snd
    let T : Plane →ᵃ[ℚ] ℚ := AffineMap.fst - AffineMap.const ℚ Plane (i.val:ℚ)
    let A := baseLen i • T
    let B := T + (baseLen i - 1) • (AffineMap.const ℚ Plane (1:ℚ) - U)
    apply (((PL.minAffine hs A B).pair (PL.affine _ hs U)).post (sideAffine i)).congr
    rintro ⟨t,u⟩ ⟨ht,hu⟩
    change sideAffine i (tick i u (t-i.val),u) = _
    rw [sideAffine_apply]
    have hfrac : t - i.val ∈ unitSeg := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa using (draw_side i hfrac hu).symm
  unfold PL
  convert Poly.biUnion Finset.univ (fun i => graphOn (S i) draw) (fun i _ => pieces i) using 1
  ext ⟨⟨t,u⟩,p⟩
  simp only [mem_iUnion,Finset.mem_univ,exists_prop,true_and]
  constructor
  · rintro ⟨⟨ht,hu⟩,he⟩
    have hs := side_fraction ht
    exact ⟨sideIndex t,⟨⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,hu⟩,he⟩⟩
  · rintro ⟨i,⟨⟨ht,hu⟩,he⟩⟩
    refine ⟨⟨⟨(Nat.cast_nonneg i.val).trans ht.1,ht.2.trans ?_⟩,hu⟩,he⟩
    exact_mod_cast i.isLt

end
end Submission.Obl.Piccirillo__sewCollarToLongitudeStrip
