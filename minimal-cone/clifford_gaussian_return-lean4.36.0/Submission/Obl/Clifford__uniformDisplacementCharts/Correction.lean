import Submission.Obl.Clifford__uniformDisplacementCharts.Jets
import Submission.Obl.Clifford__radialParametrizations.Inverse
import Submission.Obl.Clifford__continueProfile.Smooth

/-! A smooth correction in a fixed direction near a compact set of transverse
zeros. The size of the neighborhood can depend on the whole function. -/
open CliffordGaussianReturn Filter Set Metric
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordStationary Submission.Lib.CliffordGraph
open Submission.Lib.CliffordDisplacement (cylinder shift)
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__uniformDisplacementCharts

open Submission.Obl.Clifford__radialParametrizations (inverseCompact invertible)
open Submission.Obl.Clifford__continueProfile (uniform)

variable {K : Set Point} {e : Point} {H W : Profile} {d : ℝ}

theorem globalize (hk : IsCompact K)
    (h : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ W y) :
    ∃ V : Profile, ContDiff ℝ ∞ V ∧ ∀ x ∈ K, V =ᶠ[𝓝 x] W := by
  let S := {y | ContDiffAt ℝ ∞ W y}
  have hs : K ⊆ interior S := fun x hx => mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨U,hU,hKU,hUS⟩ := normal_exists_closure_subset hk.isClosed isOpen_interior hs
  obtain ⟨T,hT,hKT,hTU⟩ := normal_exists_closure_subset hk.isClosed hU hKU
  obtain ⟨χ,hχ,_,hχU,hχT⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hU isClosed_closure hTU
  refine ⟨fun x => χ x * W x,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro x
    by_cases hx : x ∈ closure U
    · exact hχ.contDiffAt.mul (show ContDiffAt ℝ ∞ W x from interior_subset (hUS hx))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      have he : χ y = 0 := Function.notMem_support.mp
        (by rw [hχU]; exact fun h => hy (subset_closure h))
      exact (congrArg (· * W y) he).trans (zero_mul _)
  · intro x hx
    filter_upwards [hT.mem_nhds (hKT hx)] with y hy
    exact (congrArg (· * W y) ((hχT y).mp (subset_closure hy))).trans (one_mul _)

set_option maxHeartbeats 600000 in
/-- Use the inverse of (x,t) ↦ (x−te,H(x)) around K × {0}. The input
(y,0) then returns both a zero of H and its displacement from y. -/
theorem correction (hk : IsCompact K)
    (hs : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ H y)
    (hz : ∀ x ∈ K, H x = 0) (ht : ∀ x ∈ K, fderiv ℝ H x e ≠ 0) :
    ∃ W : Profile, ContDiff ℝ ∞ W ∧ (∀ x ∈ K, W x = 0) ∧
      ∀ x ∈ K, ∀ᶠ y in 𝓝 x, H (lifted e W y) = 0 := by
  let F (z : Point × ℝ) := (z.1 - z.2 • e,H z.1)
  let L := K ×ˢ {(0 : ℝ)}
  have hF : EqOn F id L := by
    rintro ⟨x,t⟩ ⟨hx,ht'⟩
    obtain rfl : t = 0 := ht'
    simp [F,hz x hx]
  have hi : InjOn F L := fun _ hx _ hy hxy => (hF hx).symm.trans (hxy.trans (hF hy))
  have hsm : ∀ᶠ z in 𝓝ˢ L, ContDiffAt ℝ ∞ F z := by
    rw [eventually_nhdsSet_iff_forall]
    intro z hz'
    filter_upwards [continuousAt_fst.eventually (hs z.1 hz'.1)] with w hw
    exact (contDiffAt_fst.sub (contDiffAt_snd.fun_smul contDiffAt_const)).prodMk
      (hw.comp w contDiffAt_fst)
  have hD (z : Point × ℝ) (hz' : z ∈ L) : (fderiv ℝ F z).IsInvertible := by
    have h := ((hs z.1 hz'.1).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h' := (hasFDerivAt_fst.fun_sub (hasFDerivAt_snd.smul_const e)).prodMk
      (h.comp z hasFDerivAt_fst)
    unfold F
    simp only [Function.comp_apply] at h'
    rw [h'.fderiv]
    apply invertible
    rw [injective_iff_map_eq_zero]
    rintro ⟨v,a⟩ ha
    have hv : v - a • e = 0 := congrArg Prod.fst ha
    have hd : fderiv ℝ H z.1 v = 0 := congrArg Prod.snd ha
    rw [sub_eq_zero.mp hv,map_smul,smul_eq_mul] at hd
    have he := (mul_eq_zero.mp hd).resolve_right (ht _ hz'.1)
    exact Prod.ext ((sub_eq_zero.mp hv).trans (by rw [he,zero_smul]; rfl)) he
  obtain ⟨G,hG,hG'⟩ := inverseCompact (hk.prod isCompact_singleton) hi hsm hD
  rw [hF.image_eq,image_id,eventually_nhdsSet_iff_forall] at hG'
  let u (y : Point) := (G (y,0)).2
  have hu (x) (hx : x ∈ K) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ u y ∧ H (lifted e u y) = 0 := by
    have hc : ContDiff ℝ ∞ (fun y : Point => (y,(0:ℝ))) := by fun_prop
    filter_upwards [(hc.continuous.tendsto x).eventually (hG' (x,0) ⟨hx,rfl⟩)] with y hy
    have he : (G (y,0)).1 - (G (y,0)).2 • e = y := congrArg Prod.fst hy.1
    have hq : (G (y,0)).1 = lifted e u y := sub_eq_iff_eq_add.mp he
    exact ⟨(hy.2.comp y hc.contDiffAt).snd, hq ▸ (show H (G (y,0)).1 = 0 from
      congrArg Prod.snd hy.1)⟩
  obtain ⟨W,hW,hWu⟩ := globalize (W := u) hk (fun x hx => (hu x hx).mono fun _ h => h.1)
  refine ⟨W,hW,fun x hx => ?_,fun x hx => ?_⟩
  · have hp : (x,(0:ℝ)) ∈ L := ⟨hx,rfl⟩
    have he := hG.self_of_nhdsSet _ hp
    rw [hF hp] at he
    exact (hWu x hx).self_of_nhds.trans (congrArg Prod.snd he)
  · filter_upwards [hWu x hx,hu x hx] with y hy hy'
    simpa only [lifted,hy] using hy'.2

/-- Bound increments uniformly around the compact set using strict
differentiability at its points. -/
theorem increments {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Point → F} {P : Point → Prop} {A : ℝ} (ha : 0 < A) (hk : IsCompact K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x ∧ ‖fderiv ℝ f x‖ < A)
    (hp : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, P y) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, ∀ w : Point, ‖w‖ < r →
      ‖f (x+w) - f x‖ ≤ A * ‖w‖ ∧ P (x+w) := by
  have h : ∀ᶠ w : Point in 𝓝 0, ∀ x ∈ K,
      ‖f (x+w) - f x‖ ≤ A * ‖w‖ ∧ P (x+w) := by
    apply uniform hk
    intro x hx
    obtain ⟨hs,hb⟩ := hf x hx
    obtain ⟨S,hS,hl⟩ := (hs.hasStrictFDerivAt_fderiv (by simp)
      ).exists_lipschitzOnWith_of_nnNorm_lt ⟨A,ha.le⟩ (NNReal.coe_lt_coe.mp hb)
    have ht : Tendsto (fun z : Point × Point => z.2 + z.1) (𝓝 (0,x)) (𝓝 x) := by
      simpa using! (continuous_snd.add continuous_fst).tendsto ((0 : Point),x)
    filter_upwards [ht.eventually (hp x hx), ht.eventually (eventually_mem_set.mpr hS),
      continuousAt_snd.eventually (eventually_mem_set.mpr hS)] with z hP hz hx'
    refine ⟨?_,hP⟩
    simpa only [add_sub_cancel_left] using! hl.norm_sub_le hz hx'
  obtain ⟨r,hr,h'⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨r,hr,fun x hx w hw => h' (by rwa [dist_zero_right]) x hx⟩

structure Step (K : Set Point) (H : Profile) (e : Point) (A r : ℝ) (W : Profile) : Prop where
  sm : ContDiff ℝ ∞ W
  center : ∀ x ∈ K, W x = 0
  move : ∀ x ∈ K, ∀ w : Point, ‖w‖ < r →
    ‖W (x+w)‖ ≤ A * ‖w‖ ∧
    ‖fderiv ℝ H (lifted e W (x+w)) - fderiv ℝ H x‖ ≤ A * ‖w‖ ∧
    ∀ᶠ y in 𝓝 (x+w), H (lifted e W y) = 0

/-- The Lipschitz constant A is chosen before K, e and H. Only
the step radius r needs to be chosen after the correction has been constructed. -/
theorem small_step (hd : 0 < d) (C : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (K : Set Point) (e : Point) (H : Profile),
      IsCompact K → ‖e‖ ≤ 1 → (∀ x ∈ K, ‖x‖ ≤ 5) →
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ H y) →
      (∀ x ∈ K, H x = 0) → (∀ x ∈ K, d ≤ |fderiv ℝ H x e|) →
      (∀ x ∈ K, Jets 3 C H x) →
      ∃ (r : ℝ) (W : Profile), 0 < r ∧ Step K H e A r W := by
  obtain ⟨M,hM⟩ := implicit_jets hd C 1 (by decide)
  obtain ⟨D,hD⟩ := lifted_jets 1 M
  let A := max 0 (max M (cost 1 C D)) + 1
  have ha : 0 < A := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  refine ⟨A,ha,fun K e H hk he hx hs hz ht hj => ?_⟩
  obtain ⟨W,hw,hw0,hz'⟩ := correction hk hs hz
    (fun x h => abs_pos.mp (hd.trans_le (ht x h)))
  have hl (x) (h : x ∈ K) : lifted e W x = x := by simp [lifted,hw0 x h]
  let f := fun x => (W x,fderiv ℝ H (lifted e W x))
  have hb (x) (h : x ∈ K) : ContDiffAt ℝ ∞ f x ∧ ‖fderiv ℝ f x‖ < A := by
    have hh : Jets 3 C H (lifted e W x) := by rw [hl x h]; exact hj x h
    have hW := hM W H x e (hx x h) he hw.contDiffAt (by simp [hw0 x h])
      hh (hz' x h) (by rw [hl x h]; exact ht x h)
    have hF : Jets 1 (max M (cost 1 C D)) f x :=
      hW.pair ((hh.deriv (by decide : 1+1 ≤ 3)).comp (hD W x e (hx x h) he hW))
    refine ⟨hF.sm,?_⟩
    rw [← norm_iteratedFDeriv_one]
    exact (hF.bd 1 le_rfl).trans_lt (lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one)
  obtain ⟨r,hr,hin⟩ := increments ha hk hb (P := fun u => ∀ᶠ y in 𝓝 u, H (lifted e W y) = 0)
    (fun x h => (hz' x h).eventually_nhds)
  refine ⟨r,W,hr,hw,hw0,fun x h w hw' => ?_⟩
  obtain ⟨h₁,h₂⟩ := hin x h w hw'
  rw [Prod.norm_def,max_le_iff] at h₁
  simpa only [f,Prod.fst_sub,Prod.snd_sub,hw0 x h,sub_zero,hl x h] using
    And.intro h₁.1 (And.intro h₁.2 h₂)

end Submission.Obl.Clifford__uniformDisplacementCharts
