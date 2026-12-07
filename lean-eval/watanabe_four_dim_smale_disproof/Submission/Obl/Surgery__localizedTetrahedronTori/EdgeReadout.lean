import Submission.Obl.Surgery__localizedTetrahedronTori.SixSpatialEdges
import Submission.Obl.Surgery__localizedTetrahedronTori.RoundLink.LinkPullback

/-! Identify each endpoint chord with the ordinary Cartesian Hopf chord
on the physical circle phase and two-sphere. A further radial homotopy
adjusts the meridian radius to that of the normalized product primitive. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori
namespace EdgeReadout

open Submission.Lib.TetrahedronIntegral LinkedSpines PageRadial PageHeights PageLimits CoreSpheres
open PageRetraction DrilledPages PhysicalNormals SixSpatialEdges RoundLink NormedSpace Metric Filter
open scoped ContDiff Topology

noncomputable section

def read (l : Leaf) (x : E) : E := NormedSpace.normalize (original (owner l) (site l) x)

def supportOpen (l : Leaf) : Set E := {x | normal l.1 (physical (owner l) (site l)) x ≠ 0}

theorem isOpen_support (l : Leaf) : IsOpen (supportOpen l) :=
  isOpen_ne_fun (smooth_normal ..).continuous continuous_const

theorem read_shell {l : Leaf} {x : E} (hx : x ∈ supportOpen l) : read l x ∈ shell l.1 := by
  have hh : normal (leaf (owner l) (site l)).1 (physical (owner l) (site l)) x ≠ 0 := by simpa only [leaf_site,supportOpen,Set.mem_ofPred_eq] using hx
  have H := unitAt_shell (t := 1) (by simp) hh
  rwa [unitAt_one,leaf_site] at H

theorem read_smooth {l : Leaf} {x : E} (hx : x ∈ supportOpen l) : ContDiffAt ℝ ∞ (read l) x := by
  have hh : normal (leaf (owner l) (site l)).1 (physical (owner l) (site l)) x ≠ 0 := by simpa only [leaf_site,supportOpen,Set.mem_ofPred_eq] using hx
  have H := (smooth_unitAt (z := (1,x)) (by simp) hh).comp (f := fun y : E ↦ ((1:ℝ),y)) x (contDiffAt_const.prodMk contDiffAt_id)
  simp only [Function.comp_def,Function.uncurry_apply_pair,unitAt_one] at H
  exact H

def plane (x : E) : LinkPlane := WithLp.toLp 2 ![x 0,x 1]
def space (x : E) : LinkSpace := WithLp.toLp 2 ![x 0,x 1,x 2]

private theorem smooth_plane : ContDiff ℝ ∞ plane := by
  apply contDiff_euclidean.mpr
  intro k
  fin_cases k <;> simp [plane] <;> fun_prop

private theorem smooth_space : ContDiff ℝ ∞ space := by
  apply contDiff_euclidean.mpr
  intro k
  fin_cases k <;> simp [space] <;> fun_prop

def leaves (e : Fin 6) (p : E × E) : LinkPair := (plane (read (true,e) p.1),space (read (false,e) p.2))

def regular (e : Fin 6) : Set (E × E) := supportOpen (true,e) ×ˢ supportOpen (false,e)
theorem isOpen_regular (e : Fin 6) : IsOpen (regular e) := (isOpen_support _).prod (isOpen_support _)

theorem body_regular {e : Fin 6} {R : Fin 4 → ℝ} {r : Fin 4 → Fin 3 → ℝ} (hr : ∀ i j, 0 < r i j) {p : E × E}
    (hx : p.1 ∈ body (owner (true,e)) R r) (hy : p.2 ∈ body (owner (false,e)) R r) : p ∈ regular e :=
  ⟨by simpa only [leaf_site,supportOpen,Set.mem_ofPred_eq] using body_clear hr hx (site (true,e)),by simpa only [leaf_site,supportOpen,Set.mem_ofPred_eq] using body_clear hr hy (site (false,e))⟩

theorem leaves_smooth {e : Fin 6} {p : E × E} (hp : p ∈ regular e) : ContDiffAt ℝ ∞ (leaves e) p :=
  ((smooth_plane.contDiffAt.comp p.1 (read_smooth hp.1)).comp p contDiffAt_fst).prodMk
    ((smooth_space.contDiffAt.comp p.2 (read_smooth hp.2)).comp p contDiffAt_snd)

private theorem plane_one {u : E} (h : u ∈ shell true) : ‖plane u‖ = 1 := by
  have h₂ : 0 = u 2 := congrArg (fun v : E ↦ v 2) h.1
  have h₃ : 0 = u 3 := congrArg (fun v : E ↦ v 3) h.1
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
  have he := EuclideanSpace.real_norm_sq_eq u
  rw [h.2,Fin.sum_univ_four] at he
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  simpa [plane,← h₂,← h₃] using he.symm

private theorem space_one {u : E} (h : u ∈ shell false) : ‖space u‖ = 1 := by
  have h₃ : 0 = u 3 := congrArg (fun v : E ↦ v 3) h.1
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
  have he := EuclideanSpace.real_norm_sq_eq u
  rw [h.2,Fin.sum_univ_four] at he
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  simpa [space,← h₃] using he.symm

theorem leaves_mem {e : Fin 6} {p : E × E} (hp : p ∈ regular e) : leaves e p ∈ linkDomain :=
  ⟨show dist (plane (read (true,e) p.1)) 0 = 1 by rw [dist_zero_right,plane_one (read_shell hp.1)],
    show dist (space (read (false,e) p.2)) 0 = 1 by rw [dist_zero_right,space_one (read_shell hp.2)]⟩

private theorem round_read (l : Leaf) {p : E} (h : p ∈ supportOpen l) :
    round (owner l) (site l) (read l p) =
      if l.1 then pt (center l+radius l*read l p 0) 0 0 (radius l*read l p 1)
      else pt (center l+radius l*read l p 0) (radius l*read l p 1) (radius l*read l p 2) 0 := by
  have hs := read_shell h
  simpa only [CoreSpheres.round,leaf_site] using PageBend.bend_leaf_formula l (read l p) hs.1 hs.2.le

theorem coreChord_cartesian {e : Fin 6} {p : E × E} (hp : p ∈ regular e) :
    coreChord e p.1 p.2 = -linkChord (1/2) (leaves e p) := by
  change round (owner (false,e)) (site (false,e)) (read (false,e) p.2) -
    round (owner (true,e)) (site (true,e)) (read (true,e) p.1) = _
  rw [round_read _ hp.1,round_read _ hp.2]
  ext k
  fin_cases k <;> simp [leaves,linkChord,meridianPoint,spherePoint,plane,space,center,radius,pt,PiLp.sub_apply]; ring

def widen (e : Fin 6) (z : ℝ × E × E) : E := -linkChord ((1+z.1)/2) (leaves e z.2)

private theorem joint_chord : ContDiff ℝ ∞ (fun z : ℝ × LinkPair ↦ linkChord z.1 z.2) := by
  apply ContDiff.sub _ (smooth_spherePoint.comp (contDiff_snd.comp contDiff_snd))
  apply contDiff_euclidean.mpr
  intro k
  fin_cases k <;> simp [meridianPoint] <;> fun_prop

theorem widen_smooth (e : Fin 6) {z : ℝ × E × E} (hz : z.2 ∈ regular e) : ContDiffAt ℝ ∞ (widen e) z :=
  (joint_chord.contDiffAt.comp (f := fun w : ℝ × E × E ↦ ((1+w.1)/2,leaves e w.2)) z
    (((contDiffAt_const.add contDiffAt_fst).div_const _).prodMk ((leaves_smooth hz).comp z contDiffAt_snd))).neg

theorem widen_ne (e : Fin 6) {z : ℝ × E × E} (ht : z.1 ∈ Set.Icc 0 1) (hz : z.2 ∈ regular e) : widen e z ≠ 0 :=
  neg_ne_zero.mpr (linkChord_ne_zero (by linarith [ht.1]) (by linarith [ht.2]) (leaves_mem hz))

theorem widen_start {e : Fin 6} {p : E × E} (hp : p ∈ regular e) :
    widen e (0,p) = coreChord e p.1 p.2 := by rw [coreChord_cartesian hp]; simp [widen]

theorem widen_finish (e : Fin 6) (p : E × E) : widen e (1,p) = -linkChord 1 (leaves e p) := by norm_num [widen]

end
end EdgeReadout
end Submission.Obl.Surgery__localizedTetrahedronTori
