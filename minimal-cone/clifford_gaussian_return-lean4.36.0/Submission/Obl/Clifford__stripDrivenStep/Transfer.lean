import Submission.Obl.Clifford__stripDrivenStep.Graph
import Submission.Obl.Clifford__stripDrivenStep.Reconstruct
import Submission.Obl.Clifford__roundOperator.Symmetry

/-! The signed defining function and the prescribed equation on a graph. -/
open Filter Set
open CliffordGaussianReturn hiding chart
open scoped Topology ContDiff
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStripDrive (defect speedSq)
open Submission.Lib.CliffordPolynomial (lift embed)
open Submission.Lib.CliffordProfile
open Submission.Lib.CliffordTriangle.Triangle (chart)
open Submission.Lib.CliffordJets
open Submission.Obl.Clifford__angularPerturbation.Transfer
open Submission.Obl.Clifford__roundOperator (Geo)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__stripDrivenStep

def lifted (k : ℕ) (F : Triple → ℝ) := coneFn k (lift (F ∘ invs))
def cube {k : ℕ} (v : W k) := Real.sqrt (dot v v) ^ 3
def law (k : ℕ) (f : Shape) (t : ℝ) (F : Triple → ℝ) (y : W k) :=
  curvature (lifted k F) y - t * f (coordinates (partX y)) * cube (grad (lifted k F) y)

variable {A G f : Shape} {p : Pair} {F : Triple → ℝ} {k : ℕ} {y : W k}

theorem graph_factor (ha : ContDiff ℝ ∞ A) (hg : ContDiff ℝ ∞ G)
    (he : G ∘ chart A =ᶠ[𝓝 p] D A) (hp : p ∈ domain)
    (ho : map (chart A) (𝓝 p) = 𝓝 (chart A p))
    (hf : ContDiff ℝ ∞ F) (hz : ∀ᶠ s in 𝓝 p, F (data A s) = 0) :
    ∃ m : Triple → ℝ, ContDiff ℝ ∞ m ∧
      (F =ᶠ[𝓝 (data A p)] fun z => m z * (G (basePt z) - z.2.2)) ∧
      m (data A p) = normalSlope F p (A p) * Graph.ratio A p := by
  let m := fun z => -average G F z
  have hm : ContDiff ℝ ∞ m := by
    rw [show m = fun z => factor G F 1 z + 1 by funext z; unfold m factor; ring]
    exact (factor_smooth hg hf 1).add contDiff_const
  have hz' : ∀ᶠ s in 𝓝 (chart A p), F (s.1,s.2,G s) = 0 := by
    rw [← ho,eventually_map]
    filter_upwards [hz,he] with s hs h
    rw [Function.comp_apply] at h
    rw [h]
    exact hs
  have hx : F =ᶠ[𝓝 (data A p)] fun z => m z * (G (basePt z) - z.2.2) := by
    have hc : Continuous basePt := continuous_fst.prodMk continuous_snd.fst
    filter_upwards [(hc.tendsto (data A p)).eventually hz'] with z h
    have h' := average_mul hf G z.1 z.2.1 z.2.2
    rw [show F (z.1,z.2.1,G (z.1,z.2.1)) = 0 from h,sub_zero] at h'
    change F (z.1,z.2.1,z.2.2) = -average G F (z.1,z.2.1,z.2.2) * (G (z.1,z.2.1) - z.2.2)
    rw [← h']
    ring
  refine ⟨m,hm,hx,?_⟩
  have hd : normalSlope F p (A p) =
      m (data A p) * (dt G (chart A p) + 2*p.1*A p) := by
    let x := data A p
    have h₁ : HasFDerivAt basePt _ x := (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).prodMk ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).fst)
    have h₂ := ((hg.differentiable (by simp) (basePt x)).hasFDerivAt.comp x h₁).sub
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).snd)
    have h₃ := (hm.differentiable (by simp) x).hasFDerivAt.fun_mul h₂
    change fderiv ℝ F x (transv p (A p)) = _
    erw [hx.fderiv_eq,h₃.fderiv]
    have h₄ : G (basePt x) = x.2.2 := he.eq_of_nhds
    change _ = m x * (dt G (basePt x) + 2*p.1*A p)
    simp [Function.comp_apply,h₄,ContinuousLinearMap.comp_apply,transv,dt]
  rw [hd,mul_assoc,(Graph.slopes ha hg he hp).1,mul_one]

open Submission.Lib.CliffordAngular Submission.Lib.CliffordJacobi Submission.Lib.CliffordSobolev
open Submission.Lib.CliffordStationary (dir_mul_zero)
theorem norm_mul (l : ℝ) {M H : Profile} {x : X × ℝ}
    (hm : ContDiffAt ℝ ∞ M x) (hh : ContDiffAt ℝ ∞ H x) (hz : H x = 0) :
    normalSq l (M * H) x = M x ^ 2 * normalSq l H x := by
  have hd : ds (M * H) x = M x * ds H x := dir_mul_zero hm hh hz timeDir
  have hg : gx (M * H) x = M x • gx H x := funext fun i => dir_mul_zero hm hh hz (space i)
  rw [normalSq,hd,hg,dot_left,dot_right,normalSq]
  ring

theorem law_eq (hk : 2 ≤ k) (t : ℝ) (ha : ContDiff ℝ ∞ A) (hs : 0 < dt (T A) p)
    (hp : p ∈ domain) (hf : ContDiff ℝ ∞ F) (hz : ∀ᶠ s in 𝓝 p, F (data A s) = 0)
    (hd : 0 < normalSlope F p (A p)) (hy : orbit (scale k) y = embed (partX y))
    (hx : invs (partX y) = data A p) :
    law k f t F y = normalSlope F p (A p) ^ 3 * defect k f t A p := by
  obtain ⟨G,hg,he,ho⟩ := Graph.patch ha hs
  obtain ⟨m,hm,h₁,h₂⟩ := graph_factor ha hg he hp ho hf hz
  let x := partX y
  let M : Profile := m ∘ invs ∘ Submission.Lib.CliffordJets.normalize
  let H := lift (surface G)
  have hn := (normalize_smooth (pos_embed x))
  have hm' : ContDiffAt ℝ ∞ M (embed x) :=
    hm.contDiffAt.comp _ (invs_sm.contDiffAt.comp _ hn)
  have hh : ContDiffAt ℝ ∞ H (embed x) := (lift_near (smooth hg) x).self_of_nhds
  have hl : lifted k F =ᶠ[𝓝 y] coneFn k (M * H) := by
    have hc : Tendsto (invs ∘ Submission.Lib.CliffordJets.normalize ∘ (orbit (k := k) (scale k)))
        (𝓝 y) (𝓝 (data A p)) := by
      rw [← hx,← normalize_embed (partX y)] -- normalize the section
      apply Tendsto.comp (invs_sm.continuous.tendsto _)
      apply Tendsto.comp hn.continuousAt
      exact hy ▸ (orbit_smooth k (scale k)).continuous.tendsto y
    filter_upwards [hc.eventually h₁] with z hz
    let q := orbit (scale k) z
    let u := Submission.Lib.CliffordJets.normalize q
    change radius q * F (invs u) = m (invs u) * (radius q * (G (basePt (invs u)) - (invs u).2.2))
    change F (invs u) = _ at hz
    rw [hz]
    simp only [Function.comp_apply,u,q]
    ring
  have hc : ContDiffAt ℝ ∞ (M * H) (orbit (scale k) y) := by rw [hy]; exact hm'.mul hh
  have hgrad : grad (lifted k F) y = grad (coneFn k (M * H)) y :=
    funext fun i => DFunLike.congr_fun (hl.fderiv_eq (𝕜 := ℝ)) (axis i)
  have hnorm : dot (grad (coneFn k (M * H)) y) (grad (coneFn k (M * H)) y) =
      normalSq (scale k) (M * H) (orbit (scale k) y) := normalSq_eq (hc.differentiableAt (by simp))
  have h₃ : coordinates (partX y) = (p.1,T A p) := congrArg basePt hx
  have h₄ : BlockGraph.bX (partX y) = D A p := congrArg (fun z => z.2.2) hx
  have h₅ : H (embed (partX y)) = 0 := by
    unfold H
    rw [lift_embed,surface,h₃,h₄]
    exact sub_eq_zero.mpr he.eq_of_nhds
  have h₆ : M (embed (partX y)) = normalSlope F p (A p) * Graph.ratio A p := by
    simp only [M,Function.comp_apply,normalize_embed,hx,h₂]
  have h₇ : normalSq (scale k) (M * H) (embed (partX y)) =
      normalSlope F p (A p)^2 * speedSq (scale k) A p := by
    rw [norm_mul _ hm' hh h₅,h₆,Graph.speed ha hg he hp hx,mul_pow,mul_assoc]
  rw [law,Geo.curvature_congr hl,cone_curvature hk hc,cube,hgrad,hnorm,hy,h₇,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hd.le,equation_mul _ hm' hh h₅,h₆,
    h₃,defect,Graph.scalar_eq ha hg he hp hx]
  unfold H
  ring

end Submission.Obl.Clifford__stripDrivenStep
