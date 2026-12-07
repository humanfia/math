import Submission.Obl.Configuration__tetrahedronIntegralProduct.Splice

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct

open Set Filter NormedSpace Submission.Lib Submission.Lib.TetrahedronIntegral
open scoped ContDiff Topology

noncomputable section

def collisionMap : PairChart → PolarChart :=
  fiberMap (fun y : E × E ↦ (y.1, (0 : ℝ), normalize y.2))

def frameVector (p : SmoothLoop) (z : PairChart) : E := p.frame (z.1, z.2.1) z.2.2

theorem frameVector_smooth (p : SmoothLoop) : ContDiff ℝ ∞ (frameVector p) := by
  unfold frameVector
  have h := p.smooth_frame
  fun_prop

private theorem frozen_collision {p : SmoothLoop} (u : Propagator p) {b : unitInterval}
    (hb : p.path b = FramedDisk.basepoint 4) {z : PairChart} (hs : z.1.1 ∈ Icc 0 1)
    (hn : z.2.2 ≠ 0) :
    pull (changeTime (fun _ ↦ (b : ℝ))) (pull collisionMap u.form) z =
      pull (fun y : PairChart ↦ y.2.2) DiskAngular.normalizedAngular z := by
  have hc := contDiff_changeTime (X := E × E) (contDiff_const (c := (b : ℝ)) (E := ℝ) (𝕜 := ℝ) (n := ∞))
  calc
    _ = pull (changeTime (fun _ ↦ (b : ℝ))) (pull (frameVector p) DiskAngular.normalizedAngular) z :=
      pull_congr_value _ (u.collision _ ⟨hs, b.2⟩ hn)
    _ = pull (frameVector p ∘ changeTime (fun _ ↦ (b : ℝ))) DiskAngular.normalizedAngular z :=
      pull_comp_at _ (hc.differentiable (by simp) _) ((frameVector_smooth p).differentiable (by simp) _)
    _ = _ := by
      apply pull_congr_map _ (timeDomain_uniqueDiff uniqueDiffOn_Icc_zero_one uniqueDiffOn_univ)
        (show z ∈ timeDomain (E × E) (Icc 0 1) univ from ⟨⟨hs, trivial⟩, trivial⟩) _
        (((frameVector_smooth p).comp hc).differentiable (by simp) _) (by fun_prop)
      intro y hy
      change p.frame ((y.1.1, b), y.2.1) y.2.2 = y.2.2
      rw [frame_at_base hb hy.1.1]
      rfl

private theorem collision_splice (A B : ThreeForm PolarChart) {z : PairChart} (hn : z.2.2 ≠ 0) :
    pull collisionMap (splice A B) z = splice (pull collisionMap A) (pull collisionMap B) z := by
  apply pull_fiberMap_splice
  have hnorm := (contDiffAt_norm (n := ∞) ℝ hn).differentiableAt (by simp)
  have hdir : DifferentiableAt ℝ NormedSpace.normalize z.2.2 :=
    (hnorm.inv (norm_ne_zero_iff.mpr hn)).smul differentiableAt_id
  exact differentiableAt_fst.prodMk ((differentiableAt_const _).prodMk (hdir.comp _ differentiableAt_snd))

/-- Data on one closed half of the parameter interval. The comparison of
derivatives also holds at the seam since each closed half is a set of unique
differentiability. -/
structure Half {p q : SmoothLoop} (u : Propagator p) (v : Propagator q) where
  loop : SmoothLoop
  prop : Propagator loop
  clock : ℝ → ℝ
  smooth : ContDiff ℝ ∞ clock
  range_unit : ∀ t, clock t ∈ Icc 0 1
  at_zero : clock 0 = 0
  at_one : clock 1 = 1
  times : Set ℝ
  unique : UniqueDiffOn ℝ times
  motion : ∀ t ∈ times, ∀ x, joinMotion p q (t, x) = loop.motion (clock t, x)
  frame : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ times, ∀ x, joinFrame p q ((s,t), x) =
    loop.frame ((s, clock t), x)
  pairs : ∀ z : PairChart, z.1.1 ∈ Icc 0 1 → z.1.2 ∈ times → z.2.1 ≠ z.2.2 →
    interior (splice u.form v.form) z = pull (changeTime clock) (interior prop.form) z
  collision : ∀ z : PairChart, z.1.1 ∈ Icc 0 1 → z.1.2 ∈ times → z.2.2 ≠ 0 →
    pull collisionMap (splice u.form v.form) z = pull (changeTime clock) (pull collisionMap prop.form) z
  radius_le : prop.exterior.choose ≤ max u.exterior.choose v.exterior.choose

def firstHalf {p q : SmoothLoop} (u : Propagator p) (v : Propagator q) : Half u v where
  loop := p
  prop := u
  clock := firstTime
  smooth := firstTime_smooth
  range_unit := firstTime_mem
  at_zero := by simp [firstTime]
  at_one := firstTime_one (by norm_num)
  times := Iic (1 / 2)
  unique := uniqueDiffOn_Iic _
  motion _ := joinMotion_first _ _
  frame _ hs _ := joinFrame_first _ _ hs
  pairs _ _ ht hn := joined_interior_first u v hn ht
  collision z _ ht hn := (collision_splice _ _ hn).trans (splice_first _ _ ht)
  radius_le := le_max_left _ _

def secondHalf {p q : SmoothLoop} (u : Propagator p) (v : Propagator q) : Half u v where
  loop := q
  prop := v
  clock := secondTime
  smooth := secondTime_smooth
  range_unit := secondTime_mem
  at_zero := secondTime_zero (by norm_num)
  at_one := by norm_num [secondTime]
  times := Ici (1 / 2)
  unique := uniqueDiffOn_Ici _
  motion _ := joinMotion_second _ _
  frame _ hs _ := joinFrame_second _ _ hs
  pairs _ hs ht hn := joined_interior_second u v hn hs ht
  collision z hs ht hn := (collision_splice _ _ hn).trans (splice_second _ _ ht <|
    (frozen_collision u p.path.target hs hn).trans (frozen_collision v q.path.source hs hn).symm)
  radius_le := le_max_right _ _

theorem exists_half {p q : SmoothLoop} (u : Propagator p) (v : Propagator q) (t : ℝ) :
    ∃ h : Half u v, t ∈ h.times := by
  rcases le_total t (1 / 2) with h | h
  · exact ⟨firstHalf u v, h⟩
  · exact ⟨secondHalf u v, h⟩

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct
