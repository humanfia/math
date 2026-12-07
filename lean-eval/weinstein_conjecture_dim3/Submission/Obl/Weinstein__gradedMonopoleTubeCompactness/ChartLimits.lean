import Submission.Obl.Weinstein__gradedMonopoleTubeCompactness.JetLimits
import Submission.Obl.Weinstein__smallCurvaturePrimitive.ChartGauges

/-! # Patching smooth limits on the finite coordinate cover -/

noncomputable section

namespace Submission.Obl.Weinstein__gradedMonopoleTubeCompactness

set_option backward.isDefEq.respectTransparency false

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Obl.Weinstein__smallCurvaturePrimitive (box_ball box_open box_in_double region region_open)
open Filter Set Metric Function
open scoped ContDiff Manifold Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  (c : BoxCover I M) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [IsManifold I ∞ M] in
private theorem mfderiv_via_chart (e : OpenPartialHomeomorph BoxSpace M) {p : BoxSpace}
    (hp : p ∈ e.source) (he : ContMDiffAt 𝓘(ℝ,BoxSpace) I ∞ e p)
    (he' : ContMDiffAt I 𝓘(ℝ,BoxSpace) ∞ e.symm (e p)) {f : M → V}
    (hf : ContMDiff I 𝓘(ℝ,V) ∞ f) :
    mfderiv I 𝓘(ℝ,V) f (e p) =
      (fderiv ℝ (f ∘ e) p).comp (mfderiv I 𝓘(ℝ, BoxSpace) e.symm (e p)) := by
  have hval : p = e.symm (e p) := (e.left_inv hp).symm
  have hF := (hf (e p)).comp p he
  have hd := mfderiv_comp (e p) (hval ▸ hF.mdifferentiableAt (by simp)) (he'.mdifferentiableAt (by simp))
  have heq : (f ∘ e) ∘ e.symm =ᶠ[𝓝 (e p)] f := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hp)] with x hx
    simp only [comp_apply, e.right_inv hx]
  rw [heq.mfderiv_eq, mfderiv_eq_fderiv] at hd
  change mfderiv I 𝓘(ℝ,V) f (e p) = (fderiv ℝ (f ∘ e) (e.symm (e p))).comp _ at hd
  simpa only [e.left_inv hp] using hd

/-- All coordinate jets bounded on the closed unit boxes give a smooth global
limit, uniform convergence, and convergence of the intrinsic first derivative
at every point. -/
theorem manifold_subsequence_of_jet_bounds [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ V]
    (F : ℕ → M → V) (hs : ∀ n, ContMDiff I 𝓘(ℝ,V) ∞ (F n))
    (hb : ∀ i m, ∃ C : ℝ, ∀ n p, p ∈ closedBall (0:BoxSpace) 1 →
      ‖iteratedFDeriv ℝ m (F n ∘ c.chart i) p‖ ≤ C) :
    ∃ (k : ℕ → ℕ), StrictMono k ∧ ∃ f : M → V, ContMDiff I 𝓘(ℝ,V) ∞ f ∧
      TendstoUniformly (F ∘ k) f atTop ∧
      ∀ x, Tendsto (fun n => mfderiv I 𝓘(ℝ,V) (F (k n)) x) atTop (𝓝 (mfderiv I 𝓘(ℝ,V) f x)) := by
  let K := closedBall (0:BoxSpace) 1
  have hsub : box ⊆ K := box_ball ▸ ball_subset_closedBall
  have hS (i : Fin c.size) (n : ℕ) (x : BoxSpace) (hx : x ∈ K) :
      ContDiffAt ℝ ∞ (F n ∘ c.chart i) x :=
    ((hs n _).comp x (c.smooth i x (closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 2) hx)).2.1).contDiffAt
  obtain ⟨k,hk,hlim⟩ := extract_jets (fun (i : Fin c.size) n => F n ∘ c.chart i)
    (isCompact_closedBall (0:BoxSpace) 1) (convex_closedBall ..) hS hb
  have hloc (i : Fin c.size) : ∃ v, ContDiffOn ℝ ∞ v box ∧
      TendstoUniformlyOn (fun n => F (k n) ∘ c.chart i) v atTop box ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (F (k n) ∘ c.chart i)) (fderiv ℝ v) atTop box := by
    obtain ⟨J,hJ⟩ := hlim i
    exact smooth_limit_of_convergent_jets _ box_open (fun n x hx => hS i (k n) x (hsub hx))
      J (fun m => (hJ m).mono hsub)
  choose v hv hconv hder using hloc
  have hpt (x : M) : ∃ z : V, Tendsto (fun n => F (k n) x) atTop (𝓝 z) := by
    obtain ⟨i,p,hp,rfl⟩ := c.covers x
    exact ⟨_,(hconv i).tendsto_at hp⟩
  choose f hf using hpt
  have hchart (i) (p) (hp : p ∈ box) : f (c.chart i p) = v i p :=
    tendsto_nhds_unique (hf _) ((hconv i).tendsto_at hp)
  have hfd (i) (p) (hp : p ∈ box) := (c.smooth i p (box_in_double hp))
  have smooth : ContMDiff I 𝓘(ℝ,V) ∞ f := by
    intro x
    obtain ⟨i,p,hp,rfl⟩ := c.covers x
    let e := c.chart i
    have hreg : ContMDiffAt 𝓘(ℝ,BoxSpace) 𝓘(ℝ,V) ∞ (v i) (e.symm (e p)) := by
      rw [e.left_inv (hfd i p hp).1]
      exact contMDiffAt_iff_contDiffAt.mpr ((hv i p hp).contDiffAt (box_open.mem_nhds hp))
    apply (hreg.comp (e p) (hfd i p hp).2.2).congr_of_eventuallyEq
    filter_upwards [(region_open c i).mem_nhds (mem_image_of_mem e hp)] with y hy
    obtain ⟨t,ht,rfl⟩ := hy
    change f (e t) = v i (e.symm (e t))
    rw [e.left_inv (hfd i t ht).1, hchart i t ht]
  refine ⟨k,hk,f,smooth,?_,?_⟩
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have hnear := eventually_all.mpr (fun i => Metric.tendstoUniformlyOn_iff.mp (hconv i) ε hε)
    filter_upwards [hnear] with n hn x
    obtain ⟨i,p,hp,rfl⟩ := c.covers x
    rw [hchart i p hp]
    exact hn i p hp
  · intro x
    obtain ⟨i,p,hp,rfl⟩ := c.covers x
    have heq : (f ∘ c.chart i) =ᶠ[𝓝 p] v i :=
      Filter.mem_of_superset (box_open.mem_nhds hp) fun t ht => hchart i t ht
    have h := (hder i).tendsto_at hp
    have formula (f : M → V) (hf : ContMDiff I 𝓘(ℝ,V) ∞ f) :=
      mfderiv_via_chart (c.chart i) (hfd i p hp).1 (hfd i p hp).2.1 (hfd i p hp).2.2 hf
    simp_rw [formula _ smooth, formula _ (hs _), heq.fderiv_eq]
    exact ((continuous_id (X := BoxSpace →L[ℝ] V)).clm_comp_const
      (mfderiv I 𝓘(ℝ,BoxSpace) (c.chart i).symm (c.chart i p))).continuousAt.tendsto.comp h

end Submission.Obl.Weinstein__gradedMonopoleTubeCompactness
