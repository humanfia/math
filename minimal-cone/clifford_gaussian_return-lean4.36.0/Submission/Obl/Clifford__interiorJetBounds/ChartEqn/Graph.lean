import Submission.Obl.Clifford__interiorJetBounds.ChartEqn.Principal

/-! Isolating the principal term by replacing the graphing function by its affine tangent. -/
open Filter Set CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
  Submission.Lib.CliffordElliptic Submission.Lib.CliffordInterior
noncomputable section
namespace Submission.Obl.Clifford__interiorJetBounds.ChartEqn

section Chain

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E}

theorem dd_add {f g : E → ℝ} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    dd (fun y => f y + g y) x = dd f x + dd g x := by
  have he : fderiv ℝ (fun y => f y + g y) =ᶠ[𝓝 x]
      fun y => fderiv ℝ f y + fderiv ℝ g y := by
    filter_upwards [near_diff hf,near_diff hg] with _ h h' using fderiv_fun_add h h'
  rw [dd,he.fderiv_eq]
  exact fderiv_fun_add ((deriv_smooth hf).differentiableAt (by simp))
    ((deriv_smooth hg).differentiableAt (by simp))

theorem dd_comp {f : F → ℝ} {g : E → F} (hg : ContDiffAt ℝ ∞ g x)
    (hf : ContDiffAt ℝ ∞ f (g x)) (v w : E) :
    dd (f ∘ g) x v w = fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ g) x v w) +
      dd f (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) := by
  have he : fderiv ℝ (f ∘ g) =ᶠ[𝓝 x] fun y =>
      (fderiv ℝ f (g y)).comp (fderiv ℝ g y) := by
    filter_upwards [near_diff hg,hg.continuousAt.eventually (near_diff hf)] with y h h'
    exact fderiv_comp y h' h
  have h := ((((deriv_smooth hf).differentiableAt (by simp)).hasFDerivAt.comp x
    (hg.differentiableAt (by simp)).hasFDerivAt).clm_comp
      ((deriv_smooth hg).differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [dd,he.fderiv_eq]
  change fderiv ℝ (fun y => ((fderiv ℝ f ∘ g) y).comp (fderiv ℝ g y)) x v w = _
  rw [h]
  rfl

def affine (y : F) (j : OneJet F) (z : F) := j.1 + j.2 (z-y)

theorem affine_sm (y : F) (j : OneJet F) : ContDiff ℝ ∞ (affine y j) := by
  unfold affine; fun_prop

theorem affine_diff (y : F) (j : OneJet F) : fderiv ℝ (affine y j) = fun _ => j.2 := by
  funext z
  exact ((j.2.hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const y)).const_add j.1).fderiv

def graph (H R : E → ℝ) (π : E → F) (f : F → ℝ) (p : E) := H p + R p * f (π p)

theorem graph_sm {H R : E → ℝ} {π : E → F} {f : F → ℝ}
    (hh : ContDiffAt ℝ ∞ H x) (hr : ContDiffAt ℝ ∞ R x) (hp : ContDiffAt ℝ ∞ π x)
    (hf : ContDiffAt ℝ ∞ f (π x)) : ContDiffAt ℝ ∞ (graph H R π f) x :=
  hh.add (hr.mul (hf.comp x hp))

theorem graph_compare {H R : E → ℝ} {π : E → F} {f : F → ℝ} {y : F}
    (hh : ContDiffAt ℝ ∞ H x) (hr : ContDiffAt ℝ ∞ R x) (hp : ContDiffAt ℝ ∞ π x)
    (hy : π x = y) (hs : R x = 1) (hf : ContDiffAt ℝ ∞ f y) :
    let g := affine y (oneJet f y)
    fderiv ℝ (graph H R π f) x = fderiv ℝ (graph H R π g) x ∧
    ∀ v, dd (graph H R π f) x v v =
      dd (graph H R π g) x v v + dd f y (fderiv ℝ π x v) (fderiv ℝ π x v) := by
  subst y
  intro g
  have hg : ContDiffAt ℝ ∞ g (π x) := (affine_sm ..).contDiffAt
  have hfc := hf.comp x hp
  have hgc := hg.comp x hp
  have he : (g ∘ π) x = (f ∘ π) x := by unfold g; delta oneJet; simp [affine]
  have hd : fderiv ℝ (g ∘ π) x = fderiv ℝ (f ∘ π) x := by
    rw [fderiv_comp x (hg.differentiableAt (by simp)) (hp.differentiableAt (by simp)),
      fderiv_comp x (hf.differentiableAt (by simp)) (hp.differentiableAt (by simp))]
    unfold g
    rw [affine_diff]
    rfl
  have hdd (v : E) : dd (f ∘ π) x v v = dd (g ∘ π) x v v +
      dd f (π x) (fderiv ℝ π x v) (fderiv ℝ π x v) := by
    rw [dd_comp hp hf,dd_comp hp hg]
    unfold dd g
    rw [affine_diff]
    delta oneJet; simp
  change fderiv ℝ (fun p => H p + R p * (f ∘ π) p) x =
      fderiv ℝ (fun p => H p + R p * (g ∘ π) p) x ∧
    ∀ v, dd (fun p => H p + R p * (f ∘ π) p) x v v =
      dd (fun p => H p + R p * (g ∘ π) p) x v v + _
  constructor
  · rw [fderiv_fun_add (hh.differentiableAt (by simp)) ((hr.mul hfc).differentiableAt (by simp)),
      fderiv_fun_add (hh.differentiableAt (by simp)) ((hr.mul hgc).differentiableAt (by simp)),
      fderiv_fun_mul (hr.differentiableAt (by simp)) (hfc.differentiableAt (by simp)),
      fderiv_fun_mul (hr.differentiableAt (by simp)) (hgc.differentiableAt (by simp)),hd,he]
  · intro v
    rw [dd_add hh (hr.mul hfc),dd_add hh (hr.mul hgc),dd_mul hr hfc,dd_mul hr hgc,hd,he,hs,
      one_smul,one_smul]
    simp only [add_apply,hdd]
    ring

end Chain

theorem graph_residual {H R : Profile} {π : Point → Y} {f : Y → ℝ} {y : Y} {p : Point}
    (hh : ContDiffAt ℝ ∞ H p) (hr : ContDiffAt ℝ ∞ R p) (hp : ContDiffAt ℝ ∞ π p)
    (hy : π p = y) (hs : R p = 1) (hf : ContDiffAt ℝ ∞ f y) (l t : ℝ) :
    let G := graph H R π (affine y (oneJet f y))
    residual H l t (graph H R π f) p =
      principal l p (fderiv ℝ G p) (fderiv ℝ π p) (dd f y) + residual H l t G p := by
  intro G
  have hg : ContDiffAt ℝ ∞ G p := graph_sm hh hr hp (affine_sm ..).contDiffAt
  obtain ⟨hd,hdd⟩ := graph_compare hh hr hp hy hs hf
  delta Submission.Lib.CliffordGauge.residual
  rw [equation_parts (graph_sm hh hr hp (by rwa [hy] : ContDiffAt ℝ ∞ f (π p))),
    equation_parts hg,hd,principal_apply]
  unfold paired
  simp only [hdd,mul_add,Finset.sum_add_distrib]
  unfold G
  ring

end Submission.Obl.Clifford__interiorJetBounds.ChartEqn
