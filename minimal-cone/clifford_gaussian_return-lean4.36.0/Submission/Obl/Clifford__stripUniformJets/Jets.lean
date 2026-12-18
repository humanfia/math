import Submission.Obl.Clifford__collarJetBounds.Collar.Absorb
import Submission.Obl.Clifford__rimSolutionRows
import Submission.Obl.Clifford__continueProfile.Smooth

/-! # Uniform jets of families at moving points

The index may encode the solution, dimension and evaluation point. Composition
preserves bounds through a fixed order. For an implicit scalar function we
iterate the first derivative formula on a compact set of regular slopes.
-/

open CliffordGaussianReturn Filter Set
open scoped Topology ContDiff
open Submission.Lib Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordSamples (Word partials basis coord)
open Submission.Lib.CliffordJacobi (space timeDir dir dir_dir)
open Submission.Lib.CliffordRim Submission.Lib.CliffordRimJets
open Submission.Obl.Clifford__collarJetBounds
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__stripUniformJets

variable {ι E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Uniform bounds through order n, evaluated at a family of points. -/
structure JB (n : ℕ) (p : ι → E) (f : ι → E → F) : Prop where
  sm : ∀ i, ContDiffAt ℝ ∞ (f i) (p i)
  bd : ∀ j ≤ n, ∃ C : ℝ, ∀ i, ‖iteratedFDeriv ℝ j (f i) (p i)‖ ≤ C

namespace JB
variable {p : ι → E} {f g : ι → E → F} {n m : ℕ}

theorem mono (h : JB n p f) (hm : m ≤ n) : JB m p f :=
  ⟨h.sm,fun j hj => h.bd j (hj.trans hm)⟩

theorem reindex {κ : Type} (h : JB n p f) (k : κ → ι) : JB n (fun i => p (k i)) (fun i => f (k i)) :=
  ⟨fun i => h.sm (k i),fun j hj => (h.bd j hj).imp fun _ hb i => hb (k i)⟩

theorem val (h : JB n p f) : ∃ C : ℝ, ∀ i, ‖f i (p i)‖ ≤ C := by
  simpa only [norm_iteratedFDeriv_zero] using h.bd 0 (Nat.zero_le _)

theorem fixed {K : Set E} (n : ℕ) (hk : IsCompact K) (hp : ∀ i, p i ∈ K)
    {u : E → F} (hu : ∀ x ∈ K, ContDiffAt ℝ ∞ u x) : JB n p (fun _ => u) := by
  refine ⟨fun i => hu _ (hp i),fun j _ => ?_⟩
  obtain ⟨C,hc⟩ := hk.exists_bound_of_continuousOn (f := iteratedFDeriv ℝ j u)
    fun x hx => ((hu _ hx).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  exact ⟨C,fun i => hc _ (hp i)⟩

theorem ident [FiniteDimensional ℝ E] (n : ℕ) (hp : ∃ C : ℝ, ∀ i, ‖p i‖ ≤ C) :
    JB n p (fun _ => id) := by
  obtain ⟨C,hc⟩ := hp
  exact fixed n (isCompact_closedBall (0 : E) C)
    (fun i => by simpa [Metric.mem_closedBall] using hc i) (fun _ _ => contDiffAt_id)

theorem const {v : ι → F} (n : ℕ) (p : ι → E) (hv : ∃ C : ℝ, ∀ i, ‖v i‖ ≤ C) :
    JB n p (fun i _ => v i) := by
  refine ⟨fun _ => contDiffAt_const,fun j _ => ?_⟩
  cases j
  · simpa only [norm_iteratedFDeriv_zero] using hv
  · exact ⟨0,fun _ => by simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _)]⟩

theorem pair {u : ι → E → G} (h : JB n p f) (hu : JB n p u) :
    JB n p (fun i y => (f i y,u i y)) := by
  refine ⟨fun i => (h.sm i).prodMk (hu.sm i),fun j hj => ?_⟩
  obtain ⟨C,hc⟩ := h.bd _ hj
  obtain ⟨D,hd⟩ := hu.bd _ hj
  refine ⟨max C D,fun i => ?_⟩
  rw [iteratedFDeriv_prodMk (h.sm i) (hu.sm i) (by simp),ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (hc i) (hd i)

theorem congr (h : JB n p f) (he : ∀ i, f i =ᶠ[𝓝 (p i)] g i) : JB n p g := by
  refine ⟨fun i => (h.sm i).congr_of_eventuallyEq (he i).symm,fun j hj => ?_⟩
  obtain ⟨C,hc⟩ := h.bd j hj
  exact ⟨C,fun i => by rw [← ((he i).iteratedFDeriv ℝ j).eq_of_nhds]; exact hc _⟩

theorem diff (h : JB (n+1) p f) : JB n p (fun i => fderiv ℝ (f i)) :=
  ⟨fun i => deriv_smooth (h.sm i),fun j hj => by
    simpa only [norm_iteratedFDeriv_fderiv] using h.bd (j+1) (by omega)⟩

theorem step (hs : ∀ i, ContDiffAt ℝ ∞ (f i) (p i)) (hv : ∃ C : ℝ, ∀ i, ‖f i (p i)‖ ≤ C)
    (hd : JB n p (fun i => fderiv ℝ (f i))) : JB (n+1) p f := by
  refine ⟨hs,fun j hj => ?_⟩
  cases j with
  | zero => simpa only [norm_iteratedFDeriv_zero] using hv
  | succ j => simpa only [norm_iteratedFDeriv_fderiv] using hd.bd j (by omega)

theorem together (h : JB n p f) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j ≤ n, ∀ i, ‖iteratedFDeriv ℝ j (f i) (p i)‖ ≤ C := by
  choose B hb using fun j : Fin (n+1) => h.bd j (by omega)
  obtain ⟨C,hc⟩ := (finite_range B).bddAbove
  exact ⟨max 1 C,le_max_left ..,fun j hj i => (hb ⟨j,by omega⟩ i).trans
    ((hc (mem_range_self _)).trans (le_max_right ..))⟩

open Submission.Obl.Clifford__rimDirectionRows.Direction (diff_open)

theorem comp {u : ι → F → G} (hu : JB n (fun i => f i (p i)) u) (h : JB n p f) :
    JB n p (fun i => u i ∘ f i) := by
  obtain ⟨C,_,hc⟩ := hu.together
  obtain ⟨D,hD,hd⟩ := h.together
  refine ⟨fun i => (hu.sm i).comp _ (h.sm i),fun j hj => ⟨j.factorial*C*D^j,fun i => ?_⟩⟩
  obtain ⟨T,ht,hpt,hu'⟩ := diff_open (hu.sm i) j
  obtain ⟨S,hs,hps,hf⟩ := diff_open (h.sm i) j
  obtain ⟨W,hw,ho,hpw⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (hs.mem_nhds hps) ((h.sm i).continuousAt (ht.mem_nhds hpt)))
  rw [← iteratedFDerivWithin_of_isOpen j ho hpw]
  refine norm_iteratedFDerivWithin_comp_le hu' (hf.mono (hw.trans inter_subset_left)) le_rfl
    ht.uniqueDiffOn ho.uniqueDiffOn (fun _ hx => (hw hx).2) hpw ?_ ?_
  · intro a ha
    rw [iteratedFDerivWithin_of_isOpen a ht hpt]
    exact hc _ (ha.trans hj) _
  · intro a h₁ h₂
    rw [iteratedFDerivWithin_of_isOpen a ho hpw]
    exact (hd _ (h₂.trans hj) _).trans (le_self_pow₀ hD (by omega))

theorem thenJ {u : ι → F → G} (h : JB n p f) (hu : JB n (fun i => f i (p i)) u) :
    JB n p (fun i => u i ∘ f i) := comp hu h

theorem post [FiniteDimensional ℝ F] (h : JB n p f) {u : F → G} (hu : ContDiff ℝ ∞ u) :
    JB n p (fun i y => u (f i y)) := by
  obtain ⟨C,hc⟩ := h.val
  exact (fixed (p := fun i => f i (p i)) n (isCompact_closedBall (0 : F) C)
    (fun i => by simpa [Metric.mem_closedBall] using hc i) (fun _ _ => hu.contDiffAt)).comp h

theorem size {p : ι → Point} {f : ι → Profile} (h : JB n p f) :
    ∃ M : ℝ, ∀ i, Size n (f i) (p i) M := Collar.uniform_size h.bd

theorem of_size {p : ι → Point} {f : ι → Profile} {M : ℝ}
    (h : ∀ i, ContDiffAt ℝ ∞ (f i) (p i)) (hb : ∀ i, Size n (f i) (p i) M) :
    JB n p f := ⟨h,fun _ hj => ⟨√M,fun i => Real.le_sqrt_of_sq_le ((hb i).2 _ hj)⟩⟩

variable [FiniteDimensional ℝ E] {H : ι → E × ℝ → ℝ} {u : ι → E → ℝ} {c : ℝ}

/-- Solve a scalar equation at the jet level. -/
def solve (D : E × ℝ →L[ℝ] ℝ) : E →L[ℝ] ℝ :=
  (-(D (0,1))⁻¹) • (D.comp (.inl ℝ E ℝ))

omit [FiniteDimensional ℝ E] in
theorem first {H : E × ℝ → ℝ} {u : E → ℝ} {p : E} (hs : ContDiffAt ℝ ∞ u p)
    (hh : ContDiffAt ℝ ∞ H (p,u p)) (hd : fderiv ℝ H (p,u p) (0,1) ≠ 0)
    (hz : ∀ᶠ y in 𝓝 p, H (y,u y) = 0) :
    fderiv ℝ u p = solve (fderiv ℝ H (p,u p)) := by
  have he : H ∘ (fun y => (y,u y)) =ᶠ[𝓝 p] (fun _ => (0:ℝ)) := hz
  have hf := ((hh.differentiableAt (by simp)).hasFDerivAt.comp p
    ((hasFDerivAt_id p).prodMk (hs.differentiableAt (by simp)).hasFDerivAt))
  have he' := (hf.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_const ..)
  ext v
  have h := DFunLike.congr_fun he' v
  change fderiv ℝ H (p,u p) (v,fderiv ℝ u p v) = 0 at h
  let D := fderiv ℝ H (p,u p)
  have hv : (v,fderiv ℝ u p v) = (v,(0:ℝ)) + fderiv ℝ u p v • ((0,1) : E × ℝ) := by
    simp [Prod.mk_add_mk]
  rw [hv,map_add,map_smul,smul_eq_mul] at h
  change fderiv ℝ u p v = -(D (0,1))⁻¹ * D (v,0)
  unfold D
  field_simp
  linarith

theorem implicit (hp : ∃ C : ℝ, ∀ i, ‖p i‖ ≤ C) (hu : ∀ i, ContDiffAt ℝ ∞ (u i) (p i))
    (hv : ∃ C : ℝ, ∀ i, ‖u i (p i)‖ ≤ C)
    (hh : ∀ i, ∀ᶠ y in 𝓝 (p i,u i (p i)), ContDiffAt ℝ ∞ (H i) y)
    (hs : ∀ i, ∀ᶠ y in 𝓝 (p i), ContDiffAt ℝ ∞ (u i) y)
    (he : ∀ i, ∀ᶠ y in 𝓝 (p i), H i (y,u i y) = 0)
    (hc : 0 < c) (hd : ∀ i, c ≤ |fderiv ℝ (H i) (p i,u i (p i)) (0,1)|)
    (hb : JB n (fun i => (p i,u i (p i))) H) : JB n p u := by
  induction n with
  | zero =>
    refine ⟨hu,fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    simpa only [norm_iteratedFDeriv_zero] using hv
  | succ n ih =>
    have hx := ih (hb.mono (Nat.le_succ _))
    have hf := (ident n hp).pair hx
    have hg := hf.thenJ hb.diff
    obtain ⟨R,hR⟩ := hg.val
    let K := Metric.closedBall (0 : E × ℝ →L[ℝ] ℝ) R ∩ {D | c ≤ |D (0,1)|}
    have hk : IsCompact K := (isCompact_closedBall ..).inter_right (isClosed_le
      continuous_const (by fun_prop))
    have hm (i) : fderiv ℝ (H i) (p i,u i (p i)) ∈ K :=
      ⟨by rw [Metric.mem_closedBall,dist_zero_right]; exact hR i,hd i⟩
    have hsm (D : E × ℝ →L[ℝ] ℝ) (h : D ∈ K) : ContDiffAt ℝ ∞ solve D := by
      have hne : D (0,1) ≠ 0 := abs_pos.mp (hc.trans_le h.2)
      unfold solve
      fun_prop
    refine step hu hv ((hg.thenJ (fixed n hk hm hsm)).congr ?_)
    intro i
    have ht := (hf.sm i).continuousAt
    have hne : fderiv ℝ (H i) (p i,u i (p i)) (0,1) ≠ 0 := abs_pos.mp (hc.trans_le (hd i))
    have ht' := ((hb.sm i).continuousAt_fderiv (by simp)).clm_apply
      (continuousAt_const (y := ((0,1) : E × ℝ)))
    filter_upwards [ht.eventually (hh i),hs i,(he i).eventually_nhds,
      ht.eventually (ht'.eventually_ne hne)] with y hh' hs' hy hne'
    exact (first hs' hh' hne' hy).symm
end JB
end Submission.Obl.Clifford__stripUniformJets
