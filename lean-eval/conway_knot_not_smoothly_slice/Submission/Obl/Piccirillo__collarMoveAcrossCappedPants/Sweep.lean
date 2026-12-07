import Submission.Obl.Piccirillo__collarMoveAcrossCappedPants.Transport
import Submission.Lib.CompactChartMotion

namespace Submission.Obl.Piccirillo__collarMoveAcrossCappedPants

open Set Filter Function Topology LeanEval.KnotTheory
open Submission.Lib.KnotTrace
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open scoped ContDiff

noncomputable section

def center (t : ℝ) : Plane := (2*t-2,0)
def cuff (t : ℝ) (u : Plane) (w y d : ℝ) : Q :=
  ((center t + (1+w+3*t) • u,y),d)
def seed (p : (Plane × ℝ) × (ℝ × ℝ)) : Q := (((1+p.1.2) • p.1.1,p.2.1),p.2.2)
def seeds : Set Q := seed '' ((circle1 ×ˢ Icc (-(1/16:ℝ)) (1/16)) ×ˢ
    (Icc (-(1/16:ℝ)) (1/16) ×ˢ Icc 0 1))

theorem seeds_compact : IsCompact seeds :=
  ((circle_compact.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)).image
    (show Continuous seed by unfold seed; fun_prop)

/-- Smooth continuation of positive radius from the annulus to the entire plane. -/
private def den (x : Plane) := Real.sqrt
  ((x.1^2+x.2^2) + expNegInvGlue (1/4-(x.1^2+x.2^2)))

private theorem den_arg_pos (x : Plane) : 0 < (x.1^2+x.2^2) + expNegInvGlue (1/4-(x.1^2+x.2^2)) := by
  rcases eq_or_lt_of_le (show 0 ≤ x.1^2+x.2^2 by positivity) with e | h
  · rw [← e,zero_add,sub_zero]
    exact expNegInvGlue.pos_of_pos (by norm_num)
  · exact add_pos_of_pos_of_nonneg h (expNegInvGlue.nonneg _)

private theorem den_pos (x : Plane) : 0 < den x := Real.sqrt_pos.mpr (den_arg_pos x)
private theorem den_smooth : ContDiff ℝ ∞ den := by
  unfold den
  exact ContDiff.sqrt (by fun_prop) (fun p => (den_arg_pos p).ne')

private theorem den_eq {x : Plane} (h : 1/2 ≤ radius x) : den x = radius x := by
  have s : 1/4 - (x.1^2+x.2^2) ≤ 0 := by rw [← radius_sq]; nlinarith
  rw [den,expNegInvGlue.zero_of_nonpos s,add_zero]; rfl

def travel (t : ℝ) (p : Q) : Q := ((center t + (1+3*t/den p.1.1) • p.1.1,p.1.2),p.2)

theorem travel_smooth : ContDiff ℝ ∞ (uncurry travel) := by
  have v : ContDiff ℝ ∞ (fun z : ℝ × Q => den z.2.1.1) := den_smooth.comp (f := fun z : ℝ × Q => z.2.1.1) (by fun_prop)
  unfold uncurry travel center
  fun_prop (disch := first | exact fun _ => (den_pos _).ne' | exact (den_pos _).ne')

private theorem travel_at (t : ℝ) {u : Plane} (hu : u ∈ circle1) {w : ℝ} (hw : -(1/16) ≤ w)
    (y d : ℝ) : travel t (seed ((u,w),(y,d))) = cuff t u w y d := by
  have pos : 0 < 1+w := by linarith
  have r : radius ((1+w) • u) = 1+w := by rw [radius_smul,abs_of_pos pos,mem_circle.mp hu,mul_one]
  change ((center t + (1+3*t/den ((1+w) • u)) • ((1+w) • u),y),d) = _
  rw [den_eq (by rw [r]; linarith),r,smul_smul]
  have e : (1 + 3*t/(1+w))*(1+w) = 1+w+3*t := by field_simp
  rw [e]; rfl

def untravel (t : ℝ) (p : Q) : Q :=
  (((1-3*t/radius (p.1.1-center t)) • (p.1.1-center t),p.1.2),p.2)

private theorem undo_travel {t : ℝ} (ht : 0 ≤ t) {p : Q} (hr : 1/2 < radius p.1.1) :
    untravel t (travel t p) = p ∧ 0 < radius ((travel t p).1.1-center t) := by
  let r := radius p.1.1
  have pos : 0 < r := by dsimp [r]; linarith
  have cpos : 0 < 1+3*t/r := by positivity
  have e : (travel t p).1.1-center t = (1+3*t/r) • p.1.1 := by simp [travel,den_eq hr.le,r]
  have a : radius ((travel t p).1.1-center t) = r+3*t := by
    rw [e,radius_smul,abs_of_pos cpos]
    change (1+3*t/r)*r = r+3*t
    field_simp
  have b : (1-3*t/(r+3*t))*(1+3*t/r) = 1 := by field_simp; ring
  refine ⟨?_,a.symm ▸ (by positivity : 0 < r+3*t)⟩
  unfold untravel
  rw [a,e,smul_smul,b,one_smul]; rfl

private def band : Set Q := {p | 1/2 < radius p.1.1}
private theorem band_open : IsOpen band :=
  isOpen_lt continuous_const (radius_cont.comp (show Continuous (fun p : Q => p.1.1) by fun_prop))

private theorem travel_slice (t : ℝ) : ContDiff ℝ ∞ (travel t) :=
  travel_smooth.comp (f := fun z : Q => (t,z)) (contDiff_const.prodMk contDiff_id)

private theorem travel_reg {t : ℝ} (ht : 0 ≤ t) {p : Q} (hp : p ∈ band) : RegularAt (travel t) p := by
  apply regularAt_of_leftInverse (f := travel t) (g := untravel t) (travel_slice t).contDiffAt
  · have r := (undo_travel (p := p) ht hp).2
    have dr : ContDiffAt ℝ ∞ (fun z : Q => radius (z.1.1-center t)) (travel t p) :=
      (radius_smooth r).comp (travel t p) (f := fun z : Q => z.1.1-center t) (by fun_prop)
    apply ContDiffAt.differentiableAt (n := ∞) _ (by simp)
    unfold untravel; fun_prop (disch := exact r.ne')
  · filter_upwards [band_open.mem_nhds hp] with z hz using (undo_travel (p := z) ht hz).1

private theorem regular_chart {f : Q → Q} {A K : Set Q} (ao : IsOpen A) (s : ContDiff ℝ ∞ f)
    (hi : InjOn f A) (hr : ∀ p ∈ A, RegularAt f p) (sub : K ⊆ A) :
    ∃ e : OpenPartialHomeomorph Q Q, K ⊆ e.source ∧ EqOn e f e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  obtain ⟨op,ri⟩ := inverse_chart ao hi hr
  let e : OpenPartialHomeomorph Q Q := {
    toFun := f, invFun := invFunOn f A, source := A, target := f '' A
    map_source' := fun _ h => mem_image_of_mem _ h, map_target' := fun _ h => invFunOn_mem h
    left_inv' := fun _ h => hi.leftInvOn_invFunOn h, right_inv' := fun _ h => invFunOn_eq h
    open_source := ao, open_target := op, continuousOn_toFun := s.continuous.continuousOn
    continuousOn_invFun := fun x h => (ri x h).smooth.continuousAt.continuousWithinAt }
  exact ⟨e,sub,fun _ _ => rfl,fun x h => (ri x h).smooth.contDiffWithinAt⟩

private theorem travel_charts (t : ℝ) (ht : t ∈ Icc 0 1) : ∃ e : OpenPartialHomeomorph Q Q,
    seeds ⊆ e.source ∧ EqOn e (travel t) e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have left : LeftInvOn (untravel t) (travel t) band := fun p hp => (undo_travel (p := p) ht.1 hp).1
  apply regular_chart band_open (travel_slice t) left.injOn (fun p hp => travel_reg ht.1 hp)
  rintro _ ⟨⟨⟨u,w⟩,y,d⟩,⟨⟨hu,hw⟩,_⟩,rfl⟩
  change 1/2 < radius ((1+w) • u)
  rw [radius_smul,mem_circle.mp hu,abs_of_pos (by linarith [hw.1]),mul_one]
  linarith [hw.1]

theorem cuff_wide {t w y d : ℝ} {u : Plane} (ht : t ∈ Icc 0 1) (hu : u ∈ circle1)
    (hw : w ∈ Icc (-(1/16)) (1/16)) (hy : y ∈ Icc (-(1/16)) (1/16)) (hd : d ∈ Icc 0 1) :
    cuff t u w y d ∈ wide := by
  have pos : 0 < 1+w+3*t := by linarith [hw.1,ht.1]
  have rad : radius ((1+w+3*t) • u) = 1+w+3*t := by simp [radius_smul,mem_circle.mp hu,abs_of_pos pos]
  have c : radius (center t) = 2-2*t := by
    simp [center,radius,Real.sqrt_sq_eq_abs,abs_of_nonpos (show 2*t-2 ≤ 0 by linarith [ht.2])]
  have cb : radius (center t-blue) = 2*t := by
    simp [center,blue,radius,Real.sqrt_sq_eq_abs, abs_of_nonneg ht.1]
  let x := center t + (1+w+3*t) • u
  have a := rad_add (center t) ((1+w+3*t) • u)
  rw [c,rad] at a
  have b := rad_tri x blue (center t)
  rw [show x-center t = (1+w+3*t) • u by simp [x],rad,rad_sub_comm blue _,cb] at b
  refine ⟨(abs_le.mpr hy).trans_lt (by norm_num),hd.2.trans_lt (by norm_num),
    ?_,?_⟩
  · change radius x < 9/2
    change radius x ≤ _ at a
    linarith [hw.2,ht.2]
  · change 1/2 < radius (x-blue)
    linarith [hw.1,ht.1]

theorem planar_motion : ∃ (g : Q ≃ₜ Q) (K : Set Q), IsCompact K ∧ K ⊆ wide ∧ EqOn g id Kᶜ ∧
    ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ g.symm ∧ (∀ p, (g p).2 = p.2) ∧
    ∀ u ∈ circle1, ∀ w ∈ Icc (-(1/16)) (1/16), ∀ y ∈ Icc (-(1/16)) (1/16),
    ∀ d ∈ Icc 0 1, g (cuff 1 u w y d) = cuff 0 u w y d := by
  let T := Icc (0:ℝ) 1 ×ˢ seeds
  have tc : IsCompact T := isCompact_Icc.prod seeds_compact
  have inside : uncurry travel '' T ⊆ wide := by
    rintro _ ⟨⟨t,p⟩,⟨ht,⟨⟨⟨u,w⟩,y,d⟩,⟨⟨hu,hw⟩,hy,hd⟩,rfl⟩⟩,rfl⟩
    change travel t (seed ((u,w),(y,d))) ∈ wide
    rw [travel_at t hu hw.1]
    exact cuff_wide ht hu hw hy hd
  obtain ⟨K,kc,ki,kw⟩ := exists_compact_between (tc.image travel_smooth.continuous) wide_open inside
  obtain ⟨g,gs,gi,fix,hd,act⟩ := Submission.Lib.CompactChartMotion.extend_on_compact travel travel_smooth
    seeds seeds_compact (interior K) isOpen_interior (fun t ht p hp => ki ⟨(t,p),⟨ht,hp⟩,rfl⟩)
    (ContinuousLinearMap.snd ℝ (Plane × ℝ) ℝ) (fun _ _ => rfl) travel_charts
  refine ⟨g.symm,K,kc,kw,fun x hx => g.symm_apply_eq.mpr (fix (fun h => hx (interior_subset h))).symm,
    gi,gs,fun p => ?_,?_⟩
  · exact (hd (g.symm p)).symm.trans (congrArg Prod.snd (g.apply_symm_apply p))
  · intro u hu w hw y hy d h
    apply g.symm_apply_eq.mpr
    have e := act (seed ((u,w),(y,d))) ⟨((u,w),(y,d)),⟨⟨hu,hw⟩,hy,h⟩,rfl⟩
    rw [travel_at _ hu hw.1,travel_at _ hu hw.1] at e
    exact e.symm

end
end Submission.Obl.Piccirillo__collarMoveAcrossCappedPants
