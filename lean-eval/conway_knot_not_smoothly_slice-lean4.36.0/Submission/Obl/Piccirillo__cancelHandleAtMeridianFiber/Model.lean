import Submission.Obl.Piccirillo__cancelHandleAtMeridianFiber.Graph
import Submission.Obl.Piccirillo__cancelHandleAtMeridianFiber.Radial

namespace Submission.Obl.Piccirillo__cancelHandleAtMeridianFiber

open Set Function Filter LeanEval.KnotTheory Submission.Lib.KnotTrace
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open scoped Topology ContDiff

noncomputable section

/-- The cap and vertical rim in the positive core ray. -/
def drill (u : Plane) : Set Model := {p | ∃ s : ℝ, p.1 = s • u ∧ 1 < s ∧
  s ≤ 3 ∧ radius p.2 ≤ 7/4 ∧ (s = 3 ∨ radius p.2 = 7/4)}

def withoutCore : Set Model := {p ∈ filled | p.1 ≠ 0}

private def orient (u : Plane) (q : Lines) : Model :=
  ((q.1*u.1 - q.2.1*u.2,q.1*u.2 + q.2.1*u.1),q.2.2)

private def unorient (u : Plane) (p : Model) : Lines :=
  (p.1.1*u.1 + p.1.2*u.2,p.1.2*u.1 - p.1.1*u.2,p.2)

private theorem orient_left {u : Plane} (hu : u ∈ circle1) : LeftInverse (unorient u) (orient u) := by
  rintro ⟨x,y,z⟩
  change u.1^2+u.2^2 = 1 at hu
  apply Prod.ext
  · change (x*u.1-y*u.2)*u.1 + (x*u.2+y*u.1)*u.2 = x
    linear_combination x*hu
  · refine Prod.ext ?_ rfl
    change (x*u.2+y*u.1)*u.1 - (x*u.1-y*u.2)*u.2 = y
    linear_combination y*hu

private theorem orient_right {u : Plane} (hu : u ∈ circle1) : RightInverse (unorient u) (orient u) := by
  rintro ⟨⟨x,y⟩,z⟩
  change u.1^2+u.2^2 = 1 at hu
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · change (x*u.1+y*u.2)*u.1 - (y*u.1-x*u.2)*u.2 = x
    linear_combination x*hu
  · change (x*u.1+y*u.2)*u.2 + (y*u.1-x*u.2)*u.1 = y
    linear_combination y*hu

private theorem orient_axis (u : Plane) (x : ℝ) (z : Plane) :
    orient u (x,0,z) = (x • u,z) := by simp [orient]; rfl

private def orientedCoord {u : Plane} (hu : u ∈ circle1) : Coord (univ : Set Lines) (univ : Set Model) := by
  have cs : ContDiff ℝ ∞ (orient u) := by unfold orient; fun_prop
  have ds : ContDiff ℝ ∞ (unorient u) := by unfold unorient; fun_prop
  exact ⟨orient u,unorient u,mapsTo_univ _ _,mapsTo_univ _ _,fun x _ => orient_left hu x,
    fun x _ => orient_right hu x,fun x _ => regularAt_of_leftInverse cs.contDiffAt
      (ds.differentiable (by simp) _) (Eventually.of_forall (orient_left hu)),
    fun x _ => regularAt_of_leftInverse ds.contDiffAt
      (cs.differentiable (by simp) _) (Eventually.of_forall (orient_right hu))⟩

/-- A signed function of the longitudinal variable detecting both faces of the drill. -/
private def level (u z : Plane) (s : ℝ) :=
  max (s-3) (radius (expand ((max s 0) • u,z)).2 - 7/4)

private theorem level_cont (u : Plane) : Continuous (fun p : ℝ × Plane => level u p.2 p.1) := by
  have ce := expand_smooth.continuous
  have cr := radius_cont
  unfold level
  fun_prop

private theorem level_slice (u : Plane) (b : ℝ) : Continuous (fun z : Plane => level u z b) := by
  let ins (z : Plane) : ℝ × Plane := (b,z)
  change Continuous ((fun p : ℝ × Plane => level u p.2 p.1) ∘ ins)
  exact (level_cont u).comp (continuous_const.prodMk continuous_id)

private theorem level_mono {u : Plane} (hu : u ∈ circle1) (z : Plane) : Monotone (level u z) := by
  intro a b h
  exact max_le_max (by linarith) (sub_le_sub_right
    (ray_mono hu z (le_max_right _ _) (max_le_max_right 0 h)) _)

private theorem level_one {u : Plane} (hu : u ∈ circle1) (z : Plane) : level u z 1 < 0 := by
  simp only [level,max_eq_left (zero_le_one' ℝ),one_smul,max_lt_iff]
  constructor <;> linarith [ray_one hu z]

private theorem level_strict {u z : Plane} (hu : u ∈ circle1) (hz : z ≠ 0)
    {a b : ℝ} (ha : 1 ≤ a) (h : a < b) : level u z a < level u z b := by
  have ha' : 0 ≤ a := by linarith
  have hb' : 0 ≤ b := by linarith
  simp only [level,max_eq_left ha',max_eq_left hb']
  exact max_lt_max (by linarith) (sub_lt_sub_right (ray_strict hu hz ha h) _)

private theorem drill_graph {u : Plane} (hu : u ∈ circle1) :
    ∃ g : Plane → ℝ, Continuous g ∧ (∀ z, g z ∈ Ioc 1 3) ∧
      ∀ z x, level u z x = 0 ↔ x = g z := by
  have root (z : Plane) : ∃ x ∈ Icc (1:ℝ) 3, level u z x = 0 := by
    have c := (level_cont u).comp (continuous_id.prodMk (continuous_const (y := z)))
    apply intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 3) c.continuousOn
    exact ⟨(level_one hu z).le,(by
      change 0 ≤ max (3-3:ℝ) _
      exact (sub_self (3:ℝ)) ▸ le_max_left _ _)⟩
  choose g bounds zero using root
  have lb (z) : 1 < g z := lt_of_le_of_ne (bounds z).1 fun he =>
    (level_one hu z).ne (he ▸ zero z)
  have unique (z x) (h : level u z x = 0) : x = g z := by
    have hx : 1 < x := lt_of_not_ge fun h' => by
      have := (level_mono hu z h').trans_lt (level_one hu z)
      linarith
    by_cases hz : z = 0
    · subst z
      have hh := zero 0
      simp only [level,expand_axis,radius_zero,zero_sub] at hh h
      rcases le_total (x-3) (-(7/4:ℝ)) with le | le
      · rw [max_eq_right le] at h; linarith
      · rw [max_eq_left le] at h
        rcases le_total (g 0-3) (-(7/4:ℝ)) with le' | le'
        · rw [max_eq_right le'] at hh; linarith
        · rw [max_eq_left le'] at hh; linarith
    · rcases lt_trichotomy x (g z) with h' | he | h'
      · have := level_strict hu hz hx.le h'; linarith [zero z]
      · exact he
      · have := level_strict hu hz (lb z).le h'; linarith [zero z]
  have lt (z x) : x < g z ↔ level u z x < 0 := by
    constructor
    · intro h
      exact lt_of_le_of_ne ((level_mono hu z h.le).trans_eq (zero z)) fun e => h.ne (unique z x e)
    · intro h
      contrapose! h
      exact (zero z).symm.le.trans (level_mono hu z h)
  have gt (z x) : g z < x ↔ 0 < level u z x := by
    constructor
    · intro h
      exact lt_of_le_of_ne ((zero z).symm.le.trans (level_mono hu z h.le)) fun e => h.ne (unique z x e.symm).symm
    · intro h
      contrapose! h
      exact (level_mono hu z h).trans_eq (zero z)
  refine ⟨g,continuous_iff_continuousAt.mpr (fun z => tendsto_order.mpr ⟨?_,?_⟩),
    fun z => ⟨lb z,(bounds z).2⟩,fun z x => ⟨unique z x,fun e => e ▸ zero z⟩⟩
  · intro b h
    have c : Continuous (fun z : Plane => level u z b) :=
      level_slice u b
    filter_upwards [c.continuousAt (Iio_mem_nhds ((lt z b).mp h))] with t ht
    exact (lt t b).mpr ht
  · intro b h
    have c : Continuous (fun z : Plane => level u z b) :=
      level_slice u b
    filter_upwards [c.continuousAt (Ioi_mem_nhds ((gt z b).mp h))] with t ht
    exact (gt t b).mpr ht

private theorem level_eq {u z : Plane} {x : ℝ} (hx : 0 ≤ x) : level u z x = 0 ↔
    x ≤ 3 ∧ radius (expand (x • u,z)).2 ≤ 7/4 ∧ (x = 3 ∨ radius (expand (x • u,z)).2 = 7/4) := by
  simp only [level,max_eq_left hx]
  rcases le_total (x-3) (radius (expand (x • u,z)).2-7/4) with h | h
  · rw [max_eq_right h]
    constructor
    · intro he; exact ⟨by linarith,by linarith,Or.inr (by linarith)⟩
    · rintro ⟨_,he,he' | he'⟩ <;> linarith
  · rw [max_eq_left h]
    constructor
    · intro he; exact ⟨by linarith,by linarith,Or.inl (by linarith)⟩
    · rintro ⟨he,_,he' | he'⟩ <;> linarith

/-- Straighten the drilled disk in the local filled manifold. -/
theorem model_cancellation {u : Plane} (hu : u ∈ circle1) :
    ∃ e : Coord (filled \ drill u) withoutCore,
      ∀ p ∈ filled \ drill u, 29/16 ≤ radius p.2 → e.f p = p := by
  obtain ⟨g,cg,bg,gr⟩ := drill_graph hu
  let k := (orientedCoord hu).trans radialCoord
  have kf (q : Lines) : k.f q = expand (orient u q) := rfl
  have ray {x s y : ℝ} {z : Plane} (he : (orient u (x,y,z)).1 = s • u) : x = s ∧ y = 0 := by
    have e : orient u (x,y,z) = orient u (s,0,z) := by
      rw [orient_axis]; exact Prod.ext he rfl
    simpa using (orient_left hu).injective e
  have hd (q : Lines) : k.f q ∈ drill u ↔ q.2.1 = 0 ∧ q.1 = g q.2.2 := by
    rcases q with ⟨x,y,z⟩
    constructor
    · rintro ⟨s,he,hs,hl⟩
      obtain ⟨rfl,rfl⟩ := ray he
      have hl' := hl
      rw [kf,orient_axis] at hl'
      exact ⟨rfl,(gr z x).mp ((level_eq (by linarith)).mpr hl')⟩
    · rintro ⟨(hy : y = 0),(hx : x = g z)⟩
      subst x; subst y
      have h := (bg z).1
      rw [kf,orient_axis]
      exact ⟨g z,rfl,h,(level_eq (by linarith)).mp ((gr z _).mpr rfl)⟩
  let dc : Coord (offGraph g) (filled \ drill u) := k.restrict (subset_univ (offGraph g)) (sdiff_subset (s := filled) (t := drill u)) (by
    intro q h
    change _ ↔ k.f q ∈ filled ∧ k.f q ∉ drill u
    rw [and_iff_right (k.fm h),hd]
    change (_ ∨ _) ↔ ¬(_ ∧ _)
    tauto)
  let cc : Coord (offGraph 0) withoutCore := k.restrict (subset_univ (offGraph 0)) (show withoutCore ⊆ filled from fun _ h => h.1)
    (by
      rintro ⟨x,y,z⟩ h
      change _ ↔ k.f _ ∈ filled ∧ _ ≠ _
      rw [and_iff_right (k.fm h)]
      change (y ≠ 0 ∨ x ≠ 0) ↔ (orient u (x,y,z)).1 ≠ 0
      constructor
      · rintro hh he
        have h0 := ray (s := 0) (he.trans (zero_smul ℝ u).symm)
        tauto
      · contrapose!
        rintro ⟨rfl,rfl⟩
        rw [orient_axis,zero_smul])
  let O : Set Lines := {q | |q.1| < 5 ∧ radius (k.f q).2 < 29/16}
  have ok : Continuous k.f := expand_smooth.continuous.comp (show Continuous (orient u) by unfold orient; fun_prop)
  obtain ⟨e,ef⟩ := straighten_graph g cg (fun z => ⟨by linarith [(bg z).1],(bg z).2⟩) O
    ((isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt (radius_cont.comp (continuous_snd.comp ok)) continuous_const))
    (by
      intro z x hx
      obtain ⟨lo,hi⟩ := hx
      refine ⟨by change |x| < 5; rw [abs_of_nonneg lo]; linarith [(bg z).2],?_⟩
      rw [kf,orient_axis]
      have h := (level_eq (by linarith [(bg z).1] : 0 ≤ g z)).mp ((gr z _).mpr rfl)
      linarith [ray_mono hu z lo hi,h.2.1])
    (fun _ h => h.1)
  refine ⟨dc.symm.trans (e.trans cc),fun p hp hr => ?_⟩
  have hr' : dc.g p ∉ O := by
    intro h
    have h' := h.2
    change radius (dc.f (dc.g p)).2 < 29/16 at h'
    rw [dc.right hp] at h'
    linarith
  change k.f (e.f (dc.g p)) = p
  rw [ef _ (dc.gm hp) hr']
  exact dc.right hp

end
end Submission.Obl.Piccirillo__cancelHandleAtMeridianFiber
