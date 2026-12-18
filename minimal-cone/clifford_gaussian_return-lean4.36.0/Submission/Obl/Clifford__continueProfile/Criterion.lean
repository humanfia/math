import Submission.Obl.Clifford__continueProfile.Geometry
import Submission.Obl.Clifford__continueProfile.Detect
import Submission.Lib.CliffordMean.Gaussian

-- Adapted from x0007 on o002, 7016b46, Submission/Lib/CliffordContinuation.lean.
/-!
# Continuation from compact a priori bounds and local solvability

Interpolate the defect at the Gaussian profile to zero. Both loss of
injectivity and exit from a ball of radius √λ are tested by one compact
family of signed perturbations. The criterion uses no prescribed zero
sets or charts and requires only a local step at regular solutions.
-/
open CliffordGaussianReturn Filter Set
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__continueProfile
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn Submission.Lib.CliffordGauge
open Submission.Lib.CliffordChart

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  {A : B → Profile} {a : B} {H : Profile} {l t : ℝ} {K W : Set B}

/-- Failure of the forced equation is open at a profile with regular zeros.
In particular no restriction to positive heights is needed. -/
theorem path_failure (h : Admissible H) (ha : Smooth A) (hb : Admissible (A a))
    (he : ¬ OnPath H l t (A a)) :
    ∀ᶠ z in 𝓝 (t,a), ¬ OnPath H l z.1 (A z.2) := by
  delta OnPath at he
  push Not at he
  obtain ⟨p,hs,hp,hz,hn⟩ := he
  let g := gx (A a) p
  have dg : fderiv ℝ (A a) p (g,0) ≠ 0 := by
    rw [fderiv_dot]
    exact (hb.regular p hs hp hz).ne'
  obtain ⟨r,r0,cr,er⟩ := follow_zero ha hp hz dg
  let q (z : ℝ × B) := p + r z.2 • ((g,0):Point)
  have q0 : q (t,a) = p := by simp [q,r0]
  have cq : ContDiffAt ℝ ∞ q (t,a) := by
    have cr' := cr.comp (f := @Prod.snd ℝ B) (t,a) contDiffAt_snd
    unfold q
    exact contDiffAt_const.add (cr'.smul contDiffAt_const)
  have d := residual_smooth h (ha.reparam (f := @Prod.snd ℝ B) contDiff_snd)
    cq (q0 ▸ hp : q (t,a) ≠ 0) (contDiffAt_const (c := l)) contDiffAt_fst
  have he' : residual H l t (A a) (q (t,a)) ≠ 0 := by rw [q0]; exact hn
  filter_upwards [d.continuousAt.eventually_ne he', er.prod_inr_nhds t,
    cq.continuousAt.eventually_ne (q0 ▸ hp : q (t,a) ≠ 0)] with z he₁ he₂ he₃ hu
  exact he₁ (hu (q z) (by simpa [q] using hs) he₃ he₂)

/-- Compactness of the normalized solutions and exceptional directions
is separated from the fixed-parameter local step. At a solution in K the
step may fail if that direction belongs to W (boundary) or if a direction
in W is invisible to the moving-zero derivative (kernel). -/
def LocalStep (H : Profile) (e : ℝ) (A : B → Profile) (K W : Set B) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ a ∈ K, OnPath H (e^2) t (H + e • A a) →
    a ∉ W → (∀ b ∈ W, Detected H (e^2) t (H + e • A a) (A b)) →
    ∀ᶠ r in 𝓝 t, r ∈ Icc (0:ℝ) 1 → ∃ a' ∈ K, OnPath H (e^2) r (H + e • A a')

theorem connected_step {e : ℝ} (h : Admissible H) (hs : Solves 0 H)
    (ha : Smooth A) (hk : IsCompact K) (h0 : ∃ b ∈ K, A b = 0)
    (had : ∀ a ∈ K, Admissible (H + e • A a))
    (hl : ∀ t ∈ Icc (0:ℝ) 1, ∀ a ∈ K, OnPath H (e^2) t (H + e • A a) →
      ∀ᶠ r in 𝓝 t, r ∈ Icc (0:ℝ) 1 → ∃ a' ∈ K, OnPath H (e^2) r (H + e • A a')) :
    ∃ a ∈ K, Solves (e^2) (H + e • A a) := by
  let D : Set (Icc (0:ℝ) 1) := {t | ∃ a ∈ K, OnPath H (e^2) t (H + e • A a)}
  have op : IsOpen D := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨a,h₁,h₂⟩
    filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually
      (hl t t.property a h₁ h₂)] with r hr
    exact hr r.property
  have cl : IsClosed D := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro t ht
    have cf : Smooth (fun a => H + e • A a) :=
      (smooth_const h).add (ha.smul contDiff_const)
    have ev : ∀ᶠ r in 𝓝 t.val, ∀ a ∈ K, ¬ OnPath H (e^2) r (H + e • A a) := by
      apply uniform hk
      exact fun a h₁ => path_failure h cf (had a h₁) (fun h₂ => ht ⟨a,h₁,h₂⟩)
    filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually ev] with r hr h'
    obtain ⟨a,h₁,h₂⟩ := h'
    exact hr a h₁ h₂
  have hc : IsClopen D := ⟨cl,op⟩
  have one : (⟨1,zero_le_one,le_rfl⟩ : Icc (0:ℝ) 1) ∈ D := by
    obtain ⟨b,hb,hb'⟩ := h0
    refine ⟨b,hb,?_⟩
    rw [hb',smul_zero,add_zero]
    exact onPath_start hs
  have full := (isClopen_iff.mp hc).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨_,one⟩)
  have zero : (⟨0,le_rfl,zero_le_one⟩ : Icc (0:ℝ) 1) ∈ D := by rw [full]; trivial
  obtain ⟨a,h₁,h₂⟩ := zero
  refine ⟨a,h₁,fun p hp hn hz => ?_⟩
  simpa [residual_def] using h₂ p hp hn hz

/-- A criterion for continuation using only a local alternative and compact
a priori controls. K contains the normalized solution parameters and W
contains exceptional directions. They need not be disjoint. -/
theorem continuation_of_local_step
    (h : Admissible H) (ht : Transverse H) (hs : Solves 0 H) (hn : Nondegenerate H)
    (ha : Smooth A) (hk : IsCompact K) (hw : IsCompact W)
    (h0 : ∃ b ∈ K, A b = 0)
    (hv : ∀ b ∈ K, Variation (A b))
    (hm : ∀ b ∈ W, Variation (A b) ∧ Moves H (A b))
    (hl : ∀ᶠ k in atTop, LocalStep H (Real.sqrt (scale k)) A K W) :
    ∃ (P : ℕ → Profile) (N : ℕ), 2 ≤ N ∧
      (∀ k ≥ N, Admissible (P k) ∧ Transverse (P k) ∧ Solves (scale k) (P k)) ∧
      SliceConvergence P H := by
  let e (k : ℕ) := Real.sqrt (scale k)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e] using Submission.Lib.CliffordMean.scale_limit.sqrt
  have result : ∀ᶠ k in atTop, ∃ a ∈ K, Admissible (H + e k • A a) ∧
      Transverse (H + e k • A a) ∧ Solves (scale k) (H + e k • A a) := by
    filter_upwards [he.eventually (stable_nearby h ht ha hk hv),
      he.eventually (detects_nearby h hs hn ha hk hw hm),
      he.eventually (excludes_nearby h hs hn ha hw hm), hl, eventually_ge_atTop 2]
      with k st det ex step h₂
    have hep : 0 < e k := Real.sqrt_pos.mpr (scale_pos h₂)
    obtain ⟨a,h₁,hsol⟩ := connected_step (e := e k) h hs ha hk h0
      (fun a h₁ => (st a h₁).1) (fun t ht' b hb hy =>
        step t ht' b hb hy (fun hb' => hep.ne' (ex t ht' b hb' hy)) (det t ht' b hb))
    rw [show (e k)^2 = scale k from Real.sq_sqrt (scale_pos h₂).le] at hsol
    exact ⟨a,h₁,(st a h₁).1,(st a h₁).2,hsol⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp result
  choose! a hmem hr using hN
  refine ⟨fun k => H + e k • A (a k), max 2 N, le_max_left _ _,
    fun k hk' => hr k ((le_max_right _ _).trans hk'),slice_converges h ha hk he ?_⟩
  exact eventually_atTop.mpr ⟨N,hmem⟩

end Submission.Obl.Clifford__continueProfile
