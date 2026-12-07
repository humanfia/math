import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.InverseContinuity
import Submission.Obl.attachment_periodic_access_height.Rays

/-! Joint continuity of dynamic rays above the critical Green level. -/

open Set Filter Topology Complex
open scoped Real

namespace Submission.Obl.attachment_periodic_access_height

/-- A jointly continuous inverse family gives jointly continuous dynamic
rays wherever their potential exceeds the critical level. -/
theorem family_ray_continuousOn (b : ℂ → OpenPartialHomeomorph ℂ ℂ) {τ : ℂ → ℝ}
    (htarget : ∀ c, (b c).target = {w : ℂ | Real.exp (τ c) < ‖w‖})
    (hInv : ContinuousOn (fun p : ℂ × ℂ => (b p.1).symm p.2)
      {p | p.2 ∈ (b p.1).target}) (k : ℤ) :
    ContinuousOn (fun p : ℂ × ℝ => ray (b p.1) k p.2)
      {p | τ p.1 < (1024 : ℝ) ^ p.2} := by
  have hcoord : Continuous (fun p : ℂ × ℝ => (p.1, rayPoint k p.2)) :=
    continuous_fst.prodMk ((continuous_rayPoint k).comp continuous_snd)
  apply hInv.comp hcoord.continuousOn
  intro p hp
  change rayPoint k p.2 ∈ (b p.1).target
  rw [htarget, mem_ofPred_eq, norm_rayPoint, Real.exp_lt_exp]
  exact hp

/-- At a parameter with critical Green level zero, every finite piece of a
dynamic ray varies continuously through nearby escaping parameters. -/
theorem family_ray_continuousAt_zero_level (b : ℂ → OpenPartialHomeomorph ℂ ℂ)
    {τ : ℂ → ℝ} (hτ : Continuous τ)
    (htarget : ∀ c, (b c).target = {w : ℂ | Real.exp (τ c) < ‖w‖})
    (hInv : ContinuousOn (fun p : ℂ × ℂ => (b p.1).symm p.2)
      {p | p.2 ∈ (b p.1).target}) (k : ℤ) {c : ℂ} (hc : τ c = 0) (s : ℝ) :
    ContinuousAt (fun p : ℂ × ℝ => ray (b p.1) k p.2) (c, s) := by
  have hopen : IsOpen {p : ℂ × ℝ | τ p.1 < (1024 : ℝ) ^ p.2} :=
    isOpen_lt (hτ.comp continuous_fst)
      ((Real.continuous_const_rpow (by norm_num : (1024 : ℝ) ≠ 0)).comp continuous_snd)
  have hmem : (c, s) ∈ {p : ℂ × ℝ | τ p.1 < (1024 : ℝ) ^ p.2} := by
    change τ c < (1024 : ℝ) ^ s
    rw [hc]
    exact Real.rpow_pos_of_pos (by norm_num) s
  exact (family_ray_continuousOn b htarget hInv k _ hmem).continuousAt (hopen.mem_nhds hmem)

/-- On every compact time interval the nearby rays converge uniformly to
the ray at a parameter whose critical Green level is zero. -/
theorem family_ray_tendstoUniformlyOn (b : ℂ → OpenPartialHomeomorph ℂ ℂ)
    {τ : ℂ → ℝ} (hτ : Continuous τ)
    (htarget : ∀ c, (b c).target = {w : ℂ | Real.exp (τ c) < ‖w‖})
    (hInv : ContinuousOn (fun p : ℂ × ℂ => (b p.1).symm p.2)
      {p | p.2 ∈ (b p.1).target}) (k : ℤ) {c : ℂ} (hc : τ c = 0)
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun d => ray (b d) k) (ray (b c) k) (𝓝 c) K := by
  obtain ⟨a, ha⟩ := hK.bddBelow
  let V : Set ℂ := {d | τ d < (1024 : ℝ) ^ a}
  have hV : V ∈ 𝓝 c := hτ.continuousAt
    (gt_mem_nhds (by rw [hc]; exact Real.rpow_pos_of_pos (by norm_num) a))
  have hVK : ∀ d ∈ V, ∀ s ∈ K, τ d < (1024 : ℝ) ^ s := by
    intro d hd s hs
    exact hd.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (ha hs))
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcont : ContinuousOn (fun p : ℂ × K => ray (b p.1) k p.2) (V ×ˢ univ) := by
    apply (family_ray_continuousOn b htarget hInv k).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
    intro p hp
    exact hVK p.1 hp.1 p.2 p.2.2
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  exact ContinuousOn.tendstoUniformly (f := fun d (s : K) => ray (b d) k s) hV hcont

end Submission.Obl.attachment_periodic_access_height
