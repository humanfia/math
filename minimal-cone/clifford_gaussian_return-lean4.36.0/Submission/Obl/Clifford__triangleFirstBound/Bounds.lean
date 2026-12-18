import Submission.Obl.Clifford__triangleFirstBound.Slope
import Submission.Lib.CliffordImplicit
import Submission.Lib.CliffordElliptic.Direction

/-! Uniform spatial derivatives on compacta. Integrating a derivative from
the axis gives these estimates for the smooth quotient by the coordinate. -/

open Set Filter
open scoped Topology ContDiff
open Submission.Lib
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordTriangle.Triangle (chart time target)
open Submission.Lib.CliffordAngularCenter (defect)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__triangleFirstBound

open CliffordElliptic (UJ)
open CliffordImplicit (compact_bound)
open Metric

variable {E F Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

structure Bounds (f : ℕ → E → F) : Prop where
  smooth : ∀ k, ContDiff ℝ ∞ (f k)
  jets : ∀ K : Set E, IsCompact K → ∀ n, UJ K n f

namespace Bounds

variable {f : ℕ → E → F} {g : ℕ → E → Y}

theorem of_bound (hf : ∀ k, ContDiff ℝ ∞ (f k))
    (hb : ∀ K : Set E, IsCompact K → ∀ j : ℕ, ∃ C : ℝ,
       ∀ k, ∀ z ∈ K, ‖iteratedFDeriv ℝ j (f k) z‖ ≤ C) : Bounds f := by
  refine ⟨hf, fun K hK n => ⟨fun k _ _ => (hf k).contDiffAt,fun j _ => ?_⟩⟩
  obtain ⟨C,hC⟩ := hb K hK j
  refine ⟨max C 0,le_max_right _ _,fun k z hz => ?_⟩
  simpa using (hC k z hz).trans (le_max_left C 0)

theorem of_uniform {u : E → F} (hf : ∀ k, ContDiff ℝ ∞ (f k)) (hu : ContDiff ℝ ∞ u)
    (hc : ∀ S : Set E, IsCompact S → ∀ j : ℕ, TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ j (f k)) (iteratedFDeriv ℝ j u) atTop S) :
    Bounds f := by
  apply of_bound hf
  intro K hK j
  exact compact_bound hK (fun k => (hf k).continuous_iteratedFDeriv (by simp))
    (hu.continuous_iteratedFDeriv (by simp)) (hc K hK j)

theorem fixed {u : E → F} (hu : ContDiff ℝ ∞ u) : Bounds (fun _ : ℕ => u) :=
  ⟨fun _ => hu,fun _ hK n => UJ.fixed ℕ n hK (fun _ _ => hu.contDiffAt)⟩

theorem pair (hf : Bounds f) (hg : Bounds g) : Bounds (fun k z => (f k z,g k z)) :=
  ⟨fun k => (hf.smooth k).prodMk (hg.smooth k),
    fun K hK n => (hf.jets K hK n).pair (hg.jets K hK n)⟩

theorem mul {u v : ℕ → E → ℝ} (hu : Bounds u) (hv : Bounds v) :
    Bounds (fun k z => u k z * v k z) :=
  ⟨fun k => (hu.smooth k).mul (hv.smooth k),
    fun K hK n => UJ.mul (hu.jets K hK n) (hv.jets K hK n)⟩

theorem comp [FiniteDimensional ℝ F] {v : ℕ → F → Y} (hv : Bounds v) (hf : Bounds f) :
    Bounds (fun k => v k ∘ f k) := by
  refine ⟨fun k => (hv.smooth k).comp (hf.smooth k),fun K hK n => ?_⟩
  obtain ⟨S,hS,hi⟩ := UJ.bounded (hf.jets K hK n)
  exact UJ.comp (hf.jets K hK n) (hv.jets S hS n) hi

theorem diff (hf : Bounds f) : Bounds (fun k => fderiv ℝ (f k)) :=
  ⟨fun k => (hf.smooth k).fderiv_right (by simp),
    fun K hK n => (hf.jets K hK (n+1)).diff le_rfl⟩

theorem linear (hf : Bounds f) (L : F →L[ℝ] Y) : Bounds (fun k x => L (f k x)) :=
  ⟨fun k => L.contDiff.comp (hf.smooth k),
    fun K hK n => (hf.jets K hK n).linear L⟩

theorem integral_bound {u : ℕ → E × ℝ → F} (hu : Bounds u)
    {K : Set E} (hK : IsCompact K) (j : ℕ) :
    ∃ C : ℝ, ∀ k, ∀ z ∈ K, ‖iteratedFDeriv ℝ j (fun x => ∫ s : ℝ in 0..1, u k (x,s)) z‖ ≤ C := by
  induction j generalizing F with
  | zero =>
    obtain ⟨C,_,hC⟩ := UJ.bound (hu.jets _ (hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))) 0) 0 le_rfl
    refine ⟨C,fun k z hz => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    have h (s : ℝ) (hs : s ∈ uIoc (0 : ℝ) 1) : ‖u k (z,s)‖ ≤ C := by
      rw [uIoc_of_le zero_le_one] at hs
      simpa only [norm_iteratedFDeriv_zero] using hC k (z,s) ⟨hz,hs.1.le,hs.2⟩
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const h
  | succ j ih =>
    let L := (ContinuousLinearMap.compL ℝ E (E × ℝ) F).flip (ContinuousLinearMap.inl ℝ E ℝ)
    let v := fun k x => L (fderiv ℝ (u k) x)
    have hv : Bounds v := hu.diff.linear L
    obtain ⟨C,hC⟩ := ih hv
    refine ⟨C,fun k z hz => ?_⟩
    have eq : fderiv ℝ (fun x => ∫ s : ℝ in 0..1, u k (x,s)) =
        fun x => ∫ s : ℝ in 0..1, v k (x,s) := by
      funext x
      rw [(intervalIntegral.hasFDerivAt_integral_of_contDiffOn
        (f := fun x s => u k (x,s)) (a := 0) (b := 1) (x₀ := x) (μ := MeasureTheory.volume)
        univ_mem ((hu.smooth k).of_le (by simp)).contDiffOn).fderiv]
      have e (s : ℝ) : fderiv ℝ (fun y => u k (y,s)) x = v k (x,s) := by
        exact (((hu.smooth k).differentiable (by simp) (x,s)).hasFDerivAt.comp x
          ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const s x))).fderiv
      simp_rw [e]
    rw [← norm_iteratedFDeriv_fderiv,eq]
    exact hC k z hz

theorem integral {u : ℕ → E × ℝ → F} (hu : Bounds u) :
    Bounds (fun k x => ∫ s : ℝ in 0..1, u k (x,s)) :=
  of_bound (fun k => (hu.smooth k).parametric_intervalIntegral)
    (fun _ hK => integral_bound hu hK)

end Bounds


variable {A G : Shape} {U : ℕ → Shape} {m : Triple → ℝ}

theorem quotient_bounds (hu : Bounds U) : Bounds (fun k => quotient (U k)) := by
  have hd : Bounds (fun k => dt (U k)) := hu.diff.linear
    (ContinuousLinearMap.apply ℝ ℝ ((0,1) : Pair))
  have hs : ContDiff ℝ ∞ (fun x : Pair × ℝ => (x.1.1,x.2*x.1.2)) :=
    contDiff_fst.fst.prodMk (contDiff_snd.mul contDiff_fst.snd)
  exact (hd.comp (Bounds.fixed hs)).integral

theorem forcing_bounds (ha : CliffordTriangle.Triangle.Data A)
    (hm : Reciprocal A G m) (hu : Bounds U) :
    Bounds (fun k => forcing A (U k) m) :=
  (Bounds.fixed hm.smooth).mul ((Bounds.fixed (level_smooth ha)).mul
    ((quotient_bounds hu).comp (Bounds.fixed (sample_smooth ha))))

theorem global_bounds {B : ℕ → Triple → ℝ} (hb : Bounds B)
    (h0 : ∀ k x, 2 ≤ ‖x‖ → B k x = 0) (j : ℕ) :
    ∃ C : ℝ, ∀ k x, ‖iteratedFDeriv ℝ j (B k) x‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := UJ.bound (hb.jets _ (isCompact_closedBall 0 2) j) j le_rfl
  refine ⟨C,fun k x => ?_⟩
  rcases le_or_gt ‖x‖ 2 with hx|hx
  · exact h k x (by simpa [mem_closedBall])
  have he : B k =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact h0 _ _ (le_of_lt hy)
  rw [(he.iteratedFDeriv ℝ j).self_of_nhds]
  change ‖iteratedFDeriv ℝ j (0 : Triple → ℝ) x‖ ≤ C
  simpa using hC

theorem graph_bounds (hu : Bounds U) :
    Bounds (fun k => CliffordImplicit.start (U k)) :=
  (Bounds.fixed contDiff_fst).pair ((Bounds.fixed contDiff_snd).pair hu)

end Submission.Obl.Clifford__triangleFirstBound
