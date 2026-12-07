import Submission.Obl.Surgery__localizedTetrahedronTori.SmoothPhysicalPair

/-! On the distinguished fiber the two moving paths are at the identity.
In each of two open sets the full switched pair map is one smooth
stationary family, including the change of its reference coordinates. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.MarkedPairSlice

open PhysicalSurgerySystem PhysicalKernels PairChoice RawAssembly
open Submission.Lib.TetrahedronIntegral Set Function Filter Topology
open scoped ContDiff Manifold
noncomputable section

def site (j : Bool) : Fin 4 := if j then 1 else 0
def color (j : Bool) : LeafColor := if j then .mark else .peg
def bit (j a b : Bool) := if j then b else a

private theorem le_site (j : Bool) : (site j).val ≤ 1 := by cases j <;> decide
private theorem switch_site (j a b : Bool) : switchOn a b (site j) = bit j a b := by cases j <;> rfl

variable (S : PhysicalSurgerySystem.System)
def localCut (j enabled : Bool) := (PhysicalKernels.cut S (site j) (le_site j) (color j)).toggle enabled
def large (j : Bool) := (placed S (site j)).enlarged (color j)

theorem room (j enabled : Bool) : (localCut S j enabled).room = large S j :=
  ResidualCharts.Cut.toggle_room ..

theorem apart (j : Bool) : Disjoint (large S j) (large S (!j)) := by
  have h := first_second S false false
  cases j
  · exact h
  · exact h.symm

theorem local_input (j a b : Bool) {x : E} (hx : x ∉ large S (!j)) :
    input S a b x = (localCut S j (bit j a b)).perm.symm x := by
  cases j
  · exact ((first S a).inverse_join_left (second S b) (first_second S a b)
      (by rwa [show (second S b).room = large S true from room S true b])).self_of_nhds
  · exact ((first S a).inverse_join_right (second S b) (first_second S a b)
      (by rwa [show (first S a).room = large S false from room S false a])).self_of_nhds

private theorem still_outside (j a b : Bool) {x : E} (hx : x ∉ large S (!j)) :
    input S a b x ∉ S.disk.room (site (!j)) := by
  rw [local_input S j a b hx]
  let A := localCut S j (bit j a b)
  intro hv
  have h : A.perm.symm x ∈ large S (!j) := (room_iff_fills S _ _).mp hv (color (!j))
  have ha : A.perm.symm x ∉ A.room := (room S ..).symm ▸ disjoint_right.mp (apart S j) h
  have he : A.perm (A.perm.symm x) = A.perm.symm x := A.fixed ha
  exact hx ((A.perm.apply_symm_apply x).symm.trans he ▸ h)

def reference (j : Bool) := completion S (site j) (color j)

def member (j : Bool) (w : ℝ × ℝ) (x : E) : E :=
  staticAmbient S (site j) (w.1,w.2,0) (reference S j x)

theorem smooth_member (j : Bool) :
    ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × E ↦ member S j z.1 z.2) := by
  unfold member
  exact (smooth_staticAmbient S (site j)).comp
    (f := fun z : (ℝ × ℝ) × E ↦ ((z.1.1,z.1.2,0),reference S j z.2))
    (((contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).prodMk contDiff_const)).prodMk
      ((reference S j).contDiff.comp contDiff_snd))

variable {S} (F : Selection S)
def flags (j : Bool) (x y : E) := (F.flags (site j)).controls (reference S j x) (reference S j y)

theorem smooth_flags (j : Bool) : ContDiff ℝ ∞ (flags F j).uncurry := by
  let f := F.flags (site j)
  have h : ContDiff ℝ ∞ (fun z : E × E ↦ (reference S j z.1,reference S j z.2)) :=
    ((reference S j).contDiff.comp contDiff_fst).prodMk ((reference S j).contDiff.comp contDiff_snd)
  exact ((smooth_eitherFlag f.smooth_mark).prodMk (smooth_eitherFlag f.smooth_peg)).comp h

theorem flags_swap (j : Bool) (x y : E) : flags F j y x = flags F j x y := Kernel.control_swap ..

def single (j enabled : Bool) (x y : E) := if enabled then member S j (flags F j x y) x else x

private theorem single_raw (j enabled : Bool) (x y : E) :
    single F j enabled x y = (placed S (site j)).point (F.flags (site j)) (enabled,0)
      ((localCut S j enabled).perm.symm x) ((localCut S j enabled).perm.symm y) := by
  cases enabled
  · simp only [single,Bool.false_eq_true,ite_false]
    have he (z : E) : (localCut S j false).perm.symm z = z := rfl
    rw [he,he,Kernel.point,inactive_motion S (le_site j)]
  · let A := localCut S j true
    have read (z : E) : (placed S (site j)).read (A.perm.symm z) = reference S j z := by
      rw [read_residual S (site j) (le_site j) (color j)]
      exact congrArg (reference S j) (A.perm.apply_symm_apply z)
    change member S j (flags F j x y) x = (placed S (site j)).motion
      ((F.flags _).controls ((placed S _).read (A.perm.symm x)) ((placed S _).read (A.perm.symm y)))
      (true,0) (A.perm.symm x)
    rw [active_motion S (le_site j),read,read]
    exact rfl

theorem single_outside (j enabled : Bool) {x : E} (hx : x ∉ large S j) (y : E) : single F j enabled x y = x := by
  rw [single_raw, (localCut S j enabled).symm_fixed (by rwa [room])]
  apply ((placed S (site j)).action (F.flags _) (F.demand _)).outside
  exact fun h ↦ hx ((placed S _).inside (color j) h)

private theorem moving_start {i : Fin 4} (hi : 1 < i.val) (w : ℝ × ℝ) (d : Bool) (x : E) :
    (placed S i).motion w (d,0) x = x := by
  let e := chart S.stationary S.moving S.disk i
  rw [moving_motion S hi]
  change e (S.moving.path _ (e.symm x)) = x
  rw [S.moving.path_start,e.apply_symm_apply]

theorem output (j a b : Bool) {x y : E} (hx : x ∉ large S (!j)) (hy : y ∉ large S (!j)) :
    F.output a b (0,x,y) = single F j (bit j a b) x y := by
  let u := input S a b x
  let v := input S a b y
  let q := times a b 0
  have hi : F.rawSystem.point q u v = (F.rawSystem.vertex (site j)).point (q (site j)) u v := by
    rw [RawAssembly.System.point, Finset.sum_eq_single (site j)]
    · abel
    · intro k _ hk
      apply sub_eq_zero.mpr
      by_cases hm : 1 < k.val
      · change (placed S k).motion _ (switchOn a b k,localTime k 0) u = u
        have ht : localTime k 0 = 0 := by simp [localTime]
        rw [ht,moving_start hm]
      · have he : k = site (!j) := by
          cases j <;> fin_cases k <;> first | rfl | contradiction
        subst k
        apply (F.rawSystem.vertex _).outside
        change u ∉ F.rawSystem.room (site (!j))
        rw [F.room_eq]
        exact still_outside S j a b hx
    · simp
  change F.rawSystem.point q u v = _
  rw [hi,single_raw,← local_input S j a b hx,← local_input S j a b hy]
  have ht : q (site j) = (bit j a b,0) := by
    simp [q,times,switch_site,localTime]
  rw [ht]
  rfl

end
end Submission.Obl.Surgery__localizedTetrahedronTori.MarkedPairSlice
