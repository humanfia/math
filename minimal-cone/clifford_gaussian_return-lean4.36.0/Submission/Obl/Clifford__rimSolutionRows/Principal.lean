import Submission.Obl.Clifford__rimSolutionRows.Bounds

open Filter Set
open scoped Topology ContDiff
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordSamples (Word partials basis)
open Submission.Lib.CliffordRim Submission.Lib.CliffordRimJets
open CliffordGaussianReturn
open Submission.Obl.Clifford__rimDirectionRows.Direction
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__rimSolutionRows

/-! Keep the terms in which zero, one, or all of the derivatives
land on a principal coefficient. In the last of these terms only
the slope contribution needs to be kept. -/

variable {R : Region}

namespace Trial

def A (s : Trial R) (i j : Index) : Profile := s.pull (field R.L i j)

def H (s : Trial R) (i j : Index) : Profile := part i (part j s.V)

def lead (s : Trial R) (i j : Index) (w : Word) :=
  s.A i j s.p * partials (s.H i j) w s.p + first (s.A i j) (s.H i j) w s.p

def response (s : Trial R) (i j : Index) (w : Word) :=
  (s.e * s.H i j s.p) * s.slope (field R.L i j) w

variable (s : Trial R)

theorem A_sm (i j : Index) : Smooth (s.A i j) s.p := s.pull_sm (nice_field R i j)

theorem H_sm (i j : Index) : Smooth (s.H i j) s.p := (s.smooth.part j).part i

theorem H_word (i j : Index) (w : Word) :
    partials (s.H i j) w s.p = partials s.V (i :: j :: w) s.p := turn₂ s.smooth i j w

end Trial

theorem principal_error (i j : Index) (w : Word) (hw : w.length ≤ R.n) :
    Bd Trial.B (fun s : Trial R => partials (s.A i j * s.H i j) w s.p -
      (s.lead i j w + s.response i j w)) := by
  have hn := R.hn
  have hH : Bd 1 (fun s : Trial R => s.H i j s.p) := bd_V_low [i,j] (by simp; omega)
  have hA := nice_field R i j
  by_cases hm : 2 ≤ w.length
  · have h : Bd Trial.B (fun s : Trial R =>
        partials (s.A i j * s.H i j) w s.p - s.A i j s.p * partials (s.H i j) w s.p -
          first (s.A i j) (s.H i j) w s.p - partials (s.A i j) w s.p * s.H i j s.p) := by
      apply middle_bd (fun s => s.A_sm i j) (fun s => s.H_sm i j) w hm
      intro u v huv hu hv
      exact (hA.mixed u (i :: j :: v) (by omega) (by simp; omega) (by simp; omega)).congr
        fun s => by rw [s.H_word]; rfl
    apply (h.add ((hA.pull_error w hw).mul_right hH)).congr
    intro s
    unfold Trial.lead Trial.response Trial.A
    ring
  · have h : Bd Trial.B (fun s : Trial R =>
        partials (s.A i j * s.H i j) w s.p - s.A i j s.p * partials (s.H i j) w s.p -
          first (s.A i j) (s.H i j) w s.p) := by
      apply twice_bd (fun s => s.A_sm i j) (fun s => s.H_sm i j)
      intro u v huv hu
      omega
    have hs : Bd Trial.B (fun s : Trial R => s.slope (field R.L i j) w) := by
      apply Bd.sum
      intro k
      exact ((hA.d (gradDir k)).pull_low [] (by simp)).mul
        (bd_V (k :: w) (by simp; omega))
    apply (h.sub (((bd_e R).mul hH).mul hs)).congr
    intro s
    unfold Trial.lead Trial.response
    ring

namespace Trial

variable (s : Trial R)

theorem equation (w : Word) :
    (∑ i, ∑ j, partials (s.A i j * s.H i j) w s.p) + s.increment R.L.lower w = 0 := by
  let G := fun y => ∑ i, ∑ j, (s.A i j * s.H i j) y
  have hg i j := (s.A_sm i j).mul (s.H_sm i j)
  have hg' i := Smooth.sum (hg i)
  have hG : Smooth G s.p := Smooth.sum hg'
  have hL := s.pull_sm (nice_lower R)
  have he : ∀ᶠ y in 𝓝[side] s.p, (s.e • G + s.pull R.L.lower) y = 0 := by
    filter_upwards [s.sol, (eventually_eventually_nhds.mpr s.smooth).filter_mono
      nhdsWithin_le_nhds] with y hy hv
    rw [← hy]
    change s.e * (∑ i, ∑ j, s.A i j y * s.H i j y) + _ =
      (∑ i, ∑ j, s.A i j y * partials (s.e • s.V) [i,j] y) + s.pull R.L.lower y
    simp only [Finset.mul_sum, part_scale hv]
    refine congrArg (· + s.pull R.L.lower y) (Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_)
    exact mul_left_comm _ _ _
  have eq := word_zero ((smooth_scale hG s.e).add hL) s.hp he w
  have hzero := word_zero (s.ref_sm (nice_lower R)) s.hp s.zero w
  rw [(word_add (smooth_scale hG s.e) hL w).eq_of_nhds, Pi.add_apply, part_scale hG,
    s.pull_eq, hzero, zero_add, ← mul_add] at eq
  have e' := (mul_eq_zero.mp eq).resolve_left s.pos.ne'
  unfold G at e'
  rw [(dir_sum hg' w).eq_of_nhds] at e'
  simp only [(dir_sum (hg _) w).eq_of_nhds] at e'
  exact e'

theorem drift_formula (k : Index) :
    drift R.L (s.e^2) s.t (s.e • s.V) s.p k =
      (∑ i, ∑ j, (s.e * s.H i j s.p) *
        s.pull (dir (gradDir k) (field R.L i j)) s.p) +
      s.pull (dir (gradDir k) R.L.lower) s.p := by
  have hu := (smooth_scale s.smooth s.e).self_of_nhds
  have hr : RegularAt R.L (jet (s.e^2) s.t (s.e • s.V) s.p).1 :=
    (R.regular _ s.mem).self_of_nhds
  rw [drift_eq hr hu, resp_apply]
  apply congrArg₂ (· + ·) _ rfl
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : (jet (s.e^2) s.t (s.e • s.V) s.p).2 (basis i) (basis j) = s.e * s.H i j s.p :=
    (dir_dir hu (basis i) (basis j)).symm.trans (part_scale s.smooth s.e [i,j])
  rw [he]
  rfl

theorem drift_sum (w : Word) :
    (∑ k, drift R.L (s.e^2) s.t (s.e • s.V) s.p k * partials s.V (k :: w) s.p) =
      (∑ i, ∑ j, s.response i j w) + s.slope R.L.lower w := by
  simp only [s.drift_formula, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
    response, slope, Finset.mul_sum, mul_assoc]
  apply congrArg (· + s.slope R.L.lower w)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem row_formula (w : Word) :
    row R.L (s.e^2) s.t (s.e • s.V) s.V s.p w =
      (∑ i, ∑ j, (s.lead i j w + s.response i j w)) + s.slope R.L.lower w := by
  rw [row_eq, s.drift_sum, ← add_assoc]
  simp only [Finset.sum_add_distrib, lead, first, s.H_word]
  rfl

end Trial

theorem row_bd (w : Word) (hw : w.length ≤ R.n) :
    Bd Trial.B (fun s : Trial R => row R.L (s.e^2) s.t (s.e • s.V) s.V s.p w) := by
  have hA := Bd.sum fun i => Bd.sum fun j => principal_error i j w hw
  have hL := (nice_lower R).increment_error w hw
  apply ((Bd.zero Trial.B).sub (hA.add hL)).congr
  intro s
  rw [s.row_formula]
  simp only [Finset.sum_sub_distrib]
  linear_combination -s.equation w

end Submission.Obl.Clifford__rimSolutionRows
