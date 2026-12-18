import Submission.Obl.Clifford__rimDirectionRows.Direction.Row

/-! # Linearization by differentiating on the space of two-jets -/

open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordRim Submission.Lib.CliffordRimJets Submission.Lib.CliffordSamples
open Submission.Lib.CliffordJacobi (dir dir_dir dir_smooth commute)
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__rimDirectionRows.Direction
open Submission.Lib
variable {L : Law} {V W f g : Profile} {o p : Point} {l t e B M K : ℝ}
  {n : ℕ} {w : Word}

abbrev Hess := Point →L[ℝ] Point →L[ℝ] ℝ
abbrev Data2 := Args × Hess

def jet (l t : ℝ) (V : Profile) (p : Point) : Data2 :=
  ((p,l,t,V p,fderiv ℝ V p),fderiv ℝ (fderiv ℝ V) p)

def field (L : Law) (i j : Index) (a : Args) := L.entry a i j

def resp (L : Law) (x : Data2) : Args →L[ℝ] ℝ :=
  (∑ i, ∑ j, x.2 (basis i) (basis j) • fderiv ℝ (field L i j) x.1) + fderiv ℝ L.lower x.1

def valDir : Args := (0,0,0,1,0)
def gradDir (i : Index) : Args := (0,0,0,0,component i)
def potential (L : Law) (l t : ℝ) (V : Profile) (p : Point) := resp L (jet l t V p) valDir

def RegularAt (L : Law) (a : Args) :=
  (∀ i j, ContDiffAt ℝ ∞ (field L i j) a) ∧ ContDiffAt ℝ ∞ L.lower a

theorem resp_apply (L : Law) (x : Data2) (d : Args) :
    resp L x d = (∑ i, ∑ j, x.2 (basis i) (basis j) * fderiv ℝ (field L i j) x.1 d) +
      fderiv ℝ L.lower x.1 d := by
  simp only [resp,add_apply,sum_apply,smul_apply,smul_eq_mul]

theorem resp_smooth {x : Data2} (hs : RegularAt L x.1) (d : Args) :
    ContDiffAt ℝ ∞ (fun y => resp L y d) x := by
  have hc (g : Args → ℝ) (h : ContDiffAt ℝ ∞ g x.1) :
      ContDiffAt ℝ ∞ (fun y : Data2 => fderiv ℝ g y.1 d) x :=
    ((deriv_smooth h).comp x contDiffAt_fst).clm_apply (contDiffAt_const (c := d))
  have hd (i j : Index) :
      ContDiffAt ℝ ∞ (fun y : Data2 => y.2 (basis i) (basis j)) x := by fun_prop
  simp only [resp_apply]
  exact (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (hd i j).mul (hc _ (hs.1 i j))).add (hc _ hs.2)

theorem slope_decomp (W : Profile) (p : Point) :
    ((0,0,0,W p,fderiv ℝ W p) : Args) =
    (∑ i, part i W p • gradDir i) + W p • valDir := by
  rw [Fintype.sum_option]
  have hf : fderiv ℝ W p =
      (∑ i, part (some i) W p • coord i) + part none W p • ContinuousLinearMap.snd ℝ X ℝ :=
    (slope_record W [] p).symm
  let γ : (Point →L[ℝ] ℝ) →L[ℝ] Args :=
    (0 : (Point →L[ℝ] ℝ) →L[ℝ] Point).prod ((0 : (Point →L[ℝ] ℝ) →L[ℝ] ℝ).prod
      ((0 : (Point →L[ℝ] ℝ) →L[ℝ] ℝ).prod ((0 : (Point →L[ℝ] ℝ) →L[ℝ] ℝ).prod
        (ContinuousLinearMap.id ℝ _))))
  have hh := congrArg γ hf
  rw [map_add,map_sum,add_comm] at hh
  simp only [map_smul] at hh
  rw [← show γ (fderiv ℝ W p) = part none W p • gradDir none +
    ∑ i, part (some i) W p • gradDir (some i) from hh]
  simp [γ,valDir,Prod.smul_mk,Prod.mk_add_mk]

theorem resp_deriv {x : Data2} {z : ℝ → Args} {d : Args}
    {U : Index → Index → ℝ → ℝ} {T : Index → Index → ℝ}
    (hs : RegularAt L x.1) (hz : HasDerivAt z d 0) (he : z 0 = x.1)
    (hu : ∀ i j, HasDerivAt (U i j) (T i j) 0)
    (hv : ∀ i j, U i j 0 = x.2 (basis i) (basis j)) :
    deriv (fun r => (∑ i, ∑ j, L.entry (z r) i j * U i j r) + L.lower (z r)) 0 =
      (∑ i, ∑ j, L.entry x.1 i j * T i j) + resp L x d := by
  have h {g : Args → ℝ} (hg : ContDiffAt ℝ ∞ g x.1) :
      HasDerivAt (fun r => g (z r)) (fderiv ℝ g x.1 d) 0 := by
    rw [← he] at hg ⊢
    exact (hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hz
  have hf := ((HasDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) =>
    HasDerivAt.fun_sum (fun j (_ : j ∈ Finset.univ) =>
      (h (hs.1 i j)).fun_mul (hu i j)))).fun_add (h hs.2)).deriv
  rw [resp_apply]
  refine hf.trans ?_
  simp only [field,he,hv,Finset.sum_add_distrib,mul_comm]
  ring

theorem drift_eq (hs : RegularAt L (jet l t V p).1) (hv : ContDiffAt ℝ ∞ V p) (i : Index) :
    drift L l t V p i = resp L (jet l t V p) (gradDir i) := by
  let z (r : ℝ) : Args := (p,l,t,V p,fderiv ℝ V p + r • component i)
  have he : z 0 = (jet l t V p).1 := by simp [z,jet]
  have hd : HasDerivAt z (gradDir i) 0 := by
    refine (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
      ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk ?_)))
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (component i)).const_add (fderiv ℝ V p))
  have hh := resp_deriv hs hd he (fun j k => hasDerivAt_const 0 (partials V [j,k] p))
    (fun _ _ => dir_dir hv _ _)
  simp only [mul_zero,Finset.sum_const_zero,zero_add] at hh
  exact hh

theorem linear_eq (hs : RegularAt L (jet (e^2) t (e • V) p).1)
    (hv : ContDiffAt ℝ ∞ V p) (hw : ContDiffAt ℝ ∞ W p) :
    L.linear e t V W p =
      lin (principal L (e^2) t (e • V)) (driftFn L (e^2) t (e • V))
        (potential L (e^2) t (e • V)) W p := by
  let u := e • V
  have hu : ContDiffAt ℝ ∞ u p := hv.const_smul e
  let z (r : ℝ) : Args := (p,e^2+r^2,t,(u+r • W) p,fderiv ℝ (u+r • W) p)
  have hd : HasDerivAt z (0,0,0,W p,fderiv ℝ W p) 0 := by
    refine (hasDerivAt_const _ _).prodMk (HasDerivAt.prodMk ?_
      ((hasDerivAt_const _ _).prodMk (HasDerivAt.prodMk ?_ ?_)))
    · simpa using (((hasDerivAt_id' (0:ℝ)).pow 2).const_add (e^2))
    · simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (W p)).const_add (u p))
    · have hf (r : ℝ) : fderiv ℝ (u + r • W) p = fderiv ℝ u p + r • fderiv ℝ W p := by
        apply ContinuousLinearMap.ext
        intro v
        exact CliffordJacobi.dir_add_smul (v := v) (hu.differentiableAt (by simp))
          (hw.differentiableAt (by simp)) r
      simp only [hf]
      simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (fderiv ℝ W p)).const_add (fderiv ℝ u p))
  have hder (i j : Index) : HasDerivAt (fun r : ℝ => partials (u+r • W) [i,j] p)
      (partials W [i,j] p) 0 := by
    have hh (r : ℝ) : partials (u+r • W) [i,j] p =
        partials u [i,j] p + r * partials W [i,j] p :=
      CliffordJacobi.dir2_add_smul (v := basis i) (w := basis j) hu hw _
    simp only [hh]
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (partials W [i,j] p)).const_add
      (partials u [i,j] p))
  have he : z 0 = (jet (e^2) t u p).1 := by simp [z,jet]
  have h := resp_deriv hs hd he hder (fun i j => by
    rw [zero_smul,add_zero]
    exact dir_dir hu _ _)
  rw [slope_decomp,map_add,map_sum] at h
  refine h.trans ?_
  simp only [lin,Pi.add_apply,Pi.mul_apply,driftFn,drift_eq hs hu,map_smul,smul_eq_mul,
    potential,mul_comm,add_assoc]
  rfl

end Submission.Obl.Clifford__rimDirectionRows.Direction
