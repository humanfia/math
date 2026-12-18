import Submission.Obl.Clifford__rimSolutionRows.Product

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

/-! Expand a derivative of a coefficient pulled back along the scaled
first jet. The explicit point dependence does not carry a scale factor. -/

def args (e t : ℝ) (V : Profile) (y : Point) : Args := (jet (e^2) t (e • V) y).1

def pointDir (a : Index) : Args := (basis a,0,0,0,0)

variable {V : Profile} {p : Point} {e t : ℝ} {F : Args → ℝ}

theorem args_smooth (h : ContDiffAt ℝ ∞ V p) : ContDiffAt ℝ ∞ (args e t V) p :=
  (jet_sm (l := e^2) (t := t) (h.const_smul e)).fst

theorem pull_smooth (h : Smooth V p)
    (hF : ∀ᶠ z in 𝓝 (args e t V p), ContDiffAt ℝ ∞ F z) :
    Smooth (F ∘ args e t V) p := by
  filter_upwards [h, (args_smooth h.self_of_nhds).continuousAt.eventually hF] with y hy hf
  exact hf.comp y (args_smooth hy)

theorem fderiv_args (h : ContDiffAt ℝ ∞ V p) (a : Index) :
    fderiv ℝ (args e t V) p (basis a) =
    pointDir a + ((0,0,0,part a (e • V) p,fderiv ℝ (part a (e • V)) p) : Args) := by
  let u := e • V
  have hu : ContDiffAt ℝ ∞ u p := h.const_smul e
  have h₂ : fderiv ℝ (fderiv ℝ u) p (basis a) = fderiv ℝ (part a u) p := by
    apply ContinuousLinearMap.ext
    intro v
    exact (dir_dir hu (basis a) v).symm.trans (commute hu _ _)
  have hd := (hasFDerivAt_id (𝕜 := ℝ) p).prodMk ((hasFDerivAt_const (e^2) p).prodMk
    ((hasFDerivAt_const t p).prodMk ((hu.differentiableAt (by simp)).hasFDerivAt.prodMk
      ((deriv_smooth hu).differentiableAt (by simp)).hasFDerivAt)))
  change fderiv ℝ (fun y => (id y,e^2,t,u y,fderiv ℝ u y)) p (basis a) = _
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.prod_apply, h₂, pointDir, Prod.mk_add_mk, add_zero, zero_add]
  rfl

theorem chain_one (h : Smooth V p) (hF : ContDiffAt ℝ ∞ F (args e t V p)) (a : Index) :
    part a (F ∘ args e t V) p =
      dir (pointDir a) F (args e t V p) +
        e * ((dir valDir F (args e t V p) * part a V p) +
          ∑ i, dir (gradDir i) F (args e t V p) * part i (part a V) p) := by
  have h₁ : part a (e • V) p = e * part a V p := part_scale h e [a]
  have h₂ (i : Index) : part i (part a (e • V)) p = e * part i (part a V) p :=
    part_scale h e [i,a]
  change fderiv ℝ (F ∘ args e t V) p (basis a) = _
  rw [fderiv_comp p (hF.differentiableAt (by simp))
    ((args_smooth h.self_of_nhds).differentiableAt (by simp)), ContinuousLinearMap.comp_apply,
    fderiv_args h.self_of_nhds, slope_decomp, map_add, map_add, map_sum]
  simp only [map_smul, smul_eq_mul, h₁, h₂, dir, mul_add, Finset.mul_sum, mul_assoc]
  simp only [mul_comm, add_comm]

theorem chain_word (h : Smooth V p)
    (hF : ∀ᶠ z in 𝓝 (args e t V p), ContDiffAt ℝ ∞ F z) (a : Index) (w : Word) :
    partials (F ∘ args e t V) (a :: w) p =
      partials (dir (pointDir a) F ∘ args e t V) w p +
        e * (partials ((dir valDir F ∘ args e t V) * part a V) w p +
          ∑ i, partials ((dir (gradDir i) F ∘ args e t V) * part i (part a V)) w p) := by
  let z := args e t V
  let f := (dir valDir F ∘ z) * part a V
  let g := fun i => (dir (gradDir i) F ∘ z) * part i (part a V)
  have hs (d : Args) : Smooth (dir d F ∘ z) p :=
    pull_smooth h (hF.mono fun _ hy => dir_smooth hy d)
  have hf : Smooth f p := (hs _).mul (h.part a)
  have hg (i) : Smooth (g i) p := (hs _).mul ((h.part a).part i)
  have hsum := Smooth.sum hg
  have he : part a (F ∘ z) =ᶠ[𝓝 p] (dir (pointDir a) F ∘ z) +
      e • (f + fun y => ∑ i, g i y) := by
    filter_upwards [eventually_eventually_nhds.mpr h,
      (args_smooth h.self_of_nhds).continuousAt.eventually hF] with y hy hf'
    exact chain_one hy hf' a
  rw [← (turn (pull_smooth h hF) a w).eq_of_nhds, (equiv_word he w).eq_of_nhds,
    (word_add (hs _) (smooth_scale (hf.add hsum) e) w).eq_of_nhds, Pi.add_apply,
    part_scale (hf.add hsum), (word_add hf hsum w).eq_of_nhds, Pi.add_apply,
    (dir_sum hg w).eq_of_nhds]

end Submission.Obl.Clifford__rimSolutionRows
