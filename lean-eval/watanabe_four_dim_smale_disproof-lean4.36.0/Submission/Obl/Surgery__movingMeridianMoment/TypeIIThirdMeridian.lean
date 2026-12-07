-- Adapted from o012/x0027, Surgery__nonzeroClutchedTetrahedronIntegral/TypeIIThirdMeridian.lean, in this LOT tree.
-- Adapted from o005/x0066, commit c2a3d7c, Submission/Obl/Disk__framedTetrahedronPeriod/TypeIIThirdMeridian.lean.
import Submission.Obl.Surgery__movingMeridianMoment.TypeIICollar
import Submission.Obl.Surgery__movingMeridianMoment.TypeIIFillings

/-!
# The marked-ball meridian across the type-II vertex

In each deletion filling, take the difference of two images under the same
diffeomorphism. This supplies a nonzero vector everywhere off the marked
center. Use the tunnel-preserving filling on the tunnel and exterior collars
and the peg-preserving filling on the peg collar. On the moving sphere both
motions translate, so the meridian restricts to the ordinary radial vector.
-/

namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIIThirdMeridian

open Set Metric Filter Topology TypeIISurface TypeIIPush TypeIICollar
open scoped unitInterval ContDiff

noncomputable section

variable (K : FilledMotions)

private def near (d : ℝ) := 1-Real.smoothTransition ((d-K.r)/K.r)
private def far (d : ℝ) := Real.smoothTransition ((d-(K.R-K.r))/K.r)

private theorem near_one {d : ℝ} (h : d ≤ K.r) : near K d = 1 := by
  rw [near, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) K.positive.le), sub_zero]

private theorem near_zero {d : ℝ} (h : 2*K.r ≤ d) : near K d = 0 := by
  rw [near, Real.smoothTransition.one_of_one_le ((one_le_div K.positive).mpr (by linarith)), sub_self]

private theorem near_mem (d : ℝ) : near K d ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

private theorem far_one {d : ℝ} (h : K.R ≤ d) : far K d = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div K.positive).mpr (by linarith))

private theorem far_zero {d : ℝ} (h : d ≤ K.R-K.r) : far K d = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) K.positive.le)

private theorem far_mem (d : ℝ) : far K d ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

def firstAmount (x : V) := 1-(1-near K ‖x.fst‖)*(1-far K ‖x‖)
def secondAmount (x : V) := near K ‖x-peg‖

theorem first_mem (x : V) : firstAmount K x ∈ Icc 0 1 := by
  have hn := near_mem K ‖x.fst‖
  have hf := far_mem K ‖x‖
  have h := mul_le_mul_of_nonneg_right (sub_le_self 1 hn.1) (sub_nonneg.mpr hf.2)
  exact ⟨sub_nonneg.mpr (by linarith [hf.1]), sub_le_self _
    (mul_nonneg (sub_nonneg.mpr hn.2) (sub_nonneg.mpr hf.2))⟩

theorem second_mem (x : V) : secondAmount K x ∈ Icc 0 1 := near_mem K _

private theorem norm_peg : ‖peg‖ = 1 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 peg
  change ‖peg‖^2 = ‖(1:ℂ)‖^2 + ‖(0:ℝ)‖^2 at h
  simp only [norm_one, norm_zero, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero] at h
  nlinarith [norm_nonneg peg]

private theorem disjoint_amounts (x : V) : secondAmount K x = 0 ∨ firstAmount K x = 0 := by
  rcases le_total (2*K.r) ‖x-peg‖ with h | h
  · exact Or.inl (near_zero K h)
  · right
    have h1 := norm_add_le (x-peg) peg
    rw [sub_add_cancel, norm_peg] at h1
    have h2 := norm_sub_norm_le (1:ℂ) x.fst
    rw [norm_sub_rev, norm_one] at h2
    have h3 : ‖x.fst-1‖ ≤ ‖x-peg‖ := WithLp.norm_fst_le ℂ (x-peg)
    rw [firstAmount, near_zero K (by linarith [K.small]), far_zero K (by linarith [K.room,K.small])]
    norm_num

private def displacement (b : Bool) (u s t : ℝ) (x : V) : V :=
  K.move b ((u,s),t) x - K.move b ((u,s),t) mark

private theorem displacement_ne {x : V} (hx : x ≠ mark) (b : Bool) (u s t : ℝ) :
    displacement K b u s t x ≠ 0 := sub_ne_zero.mpr (fun h ↦ hx ((K.move b _).injective h))

private theorem common (s t : ℝ) (x : V) : displacement K false 0 s t x = displacement K true 0 s t x := by
  simp [displacement, K.agree]

def vector (p : ℝ × ℝ) (x : V) : V :=
  displacement K false (firstAmount K x) p.1 p.2 x +
    (displacement K true (secondAmount K x) p.1 p.2 x - displacement K true 0 p.1 p.2 x)

private theorem first_case (s t : ℝ) {x : V} (h : secondAmount K x = 0) :
    vector K (s,t) x = displacement K false (firstAmount K x) s t x := by simp [vector, h]

private theorem second_case (s t : ℝ) {x : V} (h : firstAmount K x = 0) :
    vector K (s,t) x = displacement K true (secondAmount K x) s t x := by
  simp [vector, h, common]

theorem vector_ne {x : V} (hx : x ≠ mark) (s t : ℝ) : vector K (s,t) x ≠ 0 := by
  rcases disjoint_amounts K x with h | h
  · rw [first_case K _ _ h]; exact displacement_ne K hx _ _ _ _
  · rw [second_case K _ _ h]; exact displacement_ne K hx _ _ _ _

private theorem displacement_inner (b : Bool) (u s t : I) {x : V} (h : radius x ≤ K.r) :
    displacement K b u s t x = x-mark := by
  have he := K.translate b u s t (x-mark) h
  have hm := K.translate b u s t 0 (show ‖(0:V)‖ ≤ K.r by simpa using K.positive.le)
  simp only [add_zero,add_sub_cancel] at he hm
  rw [displacement, he, hm, add_sub_cancel_left]

theorem vector_inner (s t : I) {x : V} (h : radius x ≤ K.r) : vector K (s,t) x = x-mark := by
  let u : I := ⟨firstAmount K x, first_mem K x⟩
  let v : I := ⟨secondAmount K x, second_mem K x⟩
  rcases disjoint_amounts K x with he | he
  · exact (first_case K _ _ he).trans (displacement_inner K false u s t h)
  · exact (second_case K _ _ he).trans (displacement_inner K true v s t h)

theorem vector_start (s : ℝ) (x : V) : vector K (s,0) x = x-mark := by
  simp [vector, displacement, K.start]

theorem vector_seam {s : ℝ} (h : s ≤ 1/8 ∨ 7/8 ≤ s) (t : ℝ) (x : V) :
    vector K (s,t) x = x-mark := by
  simp [vector, displacement, K.seam _ _ _ _ h]

private theorem first_fix {x : V} (h : firstAmount K x ≠ 0) (u s t : I) :
    K.move false ((u,s),t) x = x := by
  rcases le_total ‖x.fst‖ (2*K.r) with he | he
  · exact K.tunnel u s t x he
  rcases le_total (K.R-K.r) ‖x‖ with hf | hf
  · exact K.exterior false u s t x hf
  · exact (h (by simp [firstAmount, near_zero K he, far_zero K hf])).elim

private theorem second_fix {x : V} (h : secondAmount K x ≠ 0) (u s t : I) :
    K.move true ((u,s),t) x = x := by
  apply K.peg_fixed u s t
  by_contra! he
  exact h (near_zero K he.le)

theorem vector_end (s : I) (x : V) : vector K (s,1) x = K.vertex.move (s,1) x-mark := by
  have hm (b : Bool) (u : I) : K.move b (((u:ℝ),(s:ℝ)),1) mark = mark :=
    K.top_mark b u s mark (by simp [K.positive.le])
  have hm0 (b : Bool) : K.move b ((0,(s:ℝ)),1) mark = mark := hm b 0
  rcases disjoint_amounts K x with h | h
  · rw [first_case K _ _ h, displacement]
    by_cases h0 : firstAmount K x = 0
    · rw [h0, hm0]; rfl
    · let u : I := ⟨firstAmount K x, first_mem K x⟩
      have e₁ : K.move false ((firstAmount K x,(s:ℝ)),1) x = x := first_fix K h0 u s 1
      have e₀ : K.move false ((0,(s:ℝ)),1) x = x := first_fix K h0 0 s 1
      have em : K.move false ((firstAmount K x,(s:ℝ)),1) mark = mark := hm false u
      change _ = K.move false ((0,(s:ℝ)),1) x-mark
      rw [e₁,e₀,em]
  · rw [second_case K _ _ h, displacement]
    change _ = K.move false ((0,(s:ℝ)),1) x-mark
    rw [K.agree]
    by_cases h0 : secondAmount K x = 0
    · rw [h0, hm0]
    · let u : I := ⟨secondAmount K x, second_mem K x⟩
      have e₁ : K.move true ((secondAmount K x,(s:ℝ)),1) x = x := second_fix K h0 u s 1
      have e₀ : K.move true ((0,(s:ℝ)),1) x = x := second_fix K h0 0 s 1
      have em : K.move true ((secondAmount K x,(s:ℝ)),1) mark = mark := hm true u
      change _ = K.move true ((0,(s:ℝ)),1) x-mark
      rw [e₁,e₀,em]

theorem vector_outside (s t : I) {x : V} (hf : K.vertex.clearance x ≤ 0) :
    vector K (s,t) x = x-mark := by
  rcases le_total (radius x) K.r with hi | hi
  · exact vector_inner K s t hi
  have hb : K.R ≤ ‖x‖ ∨ ‖x.fst‖ ≤ K.r ∨ ‖x-peg‖ ≤ K.r := by
    by_contra! h
    have ha : 0 < K.vertex.clearance x := lt_min (sub_pos.mpr h.1)
      (lt_min (sub_pos.mpr h.2.1) (lt_min (sub_pos.mpr h.2.2)
        (sub_pos.mpr (by change K.r/2 < radius x; linarith [K.positive]))))
    exact ha.not_ge hf
  have step (b : Bool) : displacement K b 1 s t x = x-mark := by simp [displacement, K.trivial]
  rcases disjoint_amounts K x with he | he
  · rw [first_case K _ _ he]
    have h1 : firstAmount K x = 1 := by
      rcases hb with h | h | h
      · simp [firstAmount, far_one K h]
      · simp [firstAmount, near_one K h]
      · have h1 : secondAmount K x = 1 := near_one K h
        linarith
    rw [h1, step]
  · rw [second_case K _ _ he]
    have h1 : secondAmount K x = 1 := by
      rcases hb with h | h | h
      · simp [firstAmount, far_one K h] at he
      · simp [firstAmount, near_one K h] at he
      · exact near_one K h
    rw [h1, step]

private theorem smooth_near : ContDiff ℝ ∞ (near K) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

private theorem smooth_far : ContDiff ℝ ∞ (far K) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

private theorem smooth_amounts {x : V} (ha : x.fst ≠ 0) (hp : x-peg ≠ 0) :
    ContDiffAt ℝ ∞ (firstAmount K) x ∧ ContDiffAt ℝ ∞ (secondAmount K) x := by
  have hx0 : x ≠ 0 := by rintro rfl; exact ha rfl
  have hf : ContDiff ℝ ∞ (fun y : V ↦ y.fst) :=
    contDiff_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).contDiff
  have hax := (contDiffAt_norm ℝ ha).fun_comp (f := fun y : V ↦ y.fst) x hf.contDiffAt
  exact ⟨contDiffAt_const.sub ((contDiffAt_const.sub ((smooth_near K).contDiffAt.comp _ hax)).mul
    (contDiffAt_const.sub ((smooth_far K).contDiffAt.comp _ (contDiffAt_norm ℝ hx0)))),
    (smooth_near K).contDiffAt.comp _ ((contDiffAt_norm ℝ hp).comp x (contDiffAt_id.sub contDiffAt_const))⟩

private theorem smooth_displacement (b : Bool) :
    ContDiff ℝ ∞ (fun p : Q × V ↦ displacement K b p.1.1.1 p.1.1.2 p.1.2 p.2) :=
  (K.smooth b).sub ((K.smooth b).comp (contDiff_fst.prodMk contDiff_const))

theorem smooth_vector (p : (ℝ × ℝ) × V) (hax : p.2.fst ≠ 0) (hp : p.2 ≠ peg) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ vector K z.1 z.2) p := by
  have h (u : V → ℝ) (hu : ContDiffAt ℝ ∞ u p.2) (b : Bool) :
      ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ displacement K b (u z.2) z.1.1 z.1.2 z.2) p := by
    let tr (z : (ℝ × ℝ) × V) : Q × V := (((u z.2,z.1.1),z.1.2),z.2)
    have ha := hu.fun_comp (f := Prod.snd) p contDiffAt_snd
    have hs : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ z.1.1) p := (contDiff_fst.comp contDiff_fst).contDiffAt
    have ht' : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ z.1.2) p := (contDiff_snd.comp contDiff_fst).contDiffAt
    have ht : ContDiffAt ℝ ∞ tr p := (((ha.prodMk hs).prodMk ht').prodMk contDiffAt_snd)
    exact (smooth_displacement K b).contDiffAt.comp (f := tr) p ht
  obtain ⟨ha,hb⟩ := smooth_amounts K hax (sub_ne_zero.mpr hp)
  exact (h _ ha false).add ((h _ hb true).sub (h (fun _ ↦ 0) contDiffAt_const true))

def direction (p : ℝ × ℝ) (x : V) : ℂ × ℝ := TypeIIMeridians.unitVector (WithLp.ofLp (vector K p x))

def stationaryDirection (x : V) := TypeIIMeridians.unitVector (WithLp.ofLp (x-mark))

theorem smooth_direction_of_regular (p : (ℝ × ℝ) × V) (hax : p.2.fst ≠ 0) (hp : p.2 ≠ peg)
    (ha : p.2 ≠ mark) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ direction K z.1 z.2) p := by
  have h0 : WithLp.ofLp (vector K p.1 p.2) ≠ 0 := by simpa using vector_ne K ha p.1.1 p.1.2
  have hf : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ WithLp.ofLp (vector K z.1 z.2)) p :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).contDiff.contDiffAt.comp p (smooth_vector K p hax hp)
  exact (TypeIIMeridians.smooth_unitVector h0).comp p hf

theorem smooth_direction (p : (ℝ × ℝ) × V) (hx : p.2 ∈ K.vertex.region) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ direction K z.1 z.2) p := by
  obtain ⟨ha,hp,hm⟩ := region_bounds K.vertex hx
  exact smooth_direction_of_regular K p (norm_pos_iff.mp (K.positive.trans_le ha))
    (sub_ne_zero.mp (norm_pos_iff.mp (K.positive.trans_le hp))) (away_mark K.vertex hx)

theorem direction_inner (s t : I) {x : V} (h : radius x ≤ K.r) :
    direction K (s,t) x = stationaryDirection x := by rw [direction, vector_inner K s t h]; rfl

theorem direction_end (s : I) (x : V) : direction K (s,1) x = stationaryDirection (K.vertex.move (s,1) x) := by
  rw [direction, vector_end]; rfl

theorem direction_start (s : ℝ) (x : V) : direction K (s,0) x = stationaryDirection x := by
  rw [direction, vector_start]; rfl

theorem direction_seam {s : ℝ} (h : s ≤ 1/8 ∨ 7/8 ≤ s) (t : ℝ) (x : V) :
    direction K (s,t) x = stationaryDirection x := by rw [direction, vector_seam K h]; rfl

theorem direction_side (s t : I) {x : V} (h : x ∈ frontier K.vertex.region) :
    direction K (s,t) x = stationaryDirection x := by rw [direction, vector_outside K s t (K.vertex.clearance_frontier h)]; rfl

end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIIThirdMeridian
