import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.BottcherUnique
import Submission.Obl.attachment_periodic_access_height.GreenRayContinuity
import Submission.Obl.attachment_periodic_access_height.Rays

/-!
# Dynamic rays of all parameters

The canonical charts `bchart c` form a family to which the ray-continuity results apply:
`ray (bchart d) k → ray (bchart c) k` uniformly on compact time sets as `d → c` for every
Mandelbar parameter `c` (in particular through escaping parameters). At Mandelbar
parameters `bchart c` is a `Bottcher c` coordinate, and every `Bottcher c` coordinate has the
same rays.
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

lemma bchart_source (c : ℂ) : (bchart c).source = {z | green c 0 < green c z} :=
  (bchart_spec c).1

lemma bchart_target (c : ℂ) : (bchart c).target = {w : ℂ | Real.exp (green c 0) < ‖w‖} :=
  (bchart_spec c).2.1

lemma bchart_apply (c w : ℂ) : bchart c w = bott c w := (bchart_spec c).2.2.1 w

lemma green_eq_log_bchart (c : ℂ) : ∀ z ∈ (bchart c).source, green c z = Real.log ‖bchart c z‖ := by
  intro z hz
  rw [bchart_source] at hz
  rw [bchart_apply, norm_bott hz, Real.log_exp]

lemma continuousOn_bchart_joint :
    ContinuousOn (fun p : ℂ × ℂ => bchart p.1 p.2) {p | green p.1 0 < green p.1 p.2} := by
  have : (fun p : ℂ × ℂ => bchart p.1 p.2) = fun p : ℂ × ℂ => bott p.1 p.2 := by
    funext p; exact bchart_apply p.1 p.2
  rw [this]
  exact continuousOn_bott_joint

/-- Joint continuity of the inverse Böttcher charts. -/
theorem continuousOn_bchart_symm_joint :
    ContinuousOn (fun p : ℂ × ℂ => (bchart p.1).symm p.2) {p | p.2 ∈ (bchart p.1).target} := by
  apply green_inverse_family_continuousOn bchart bchart_source continuousOn_bchart_joint
    green_eq_log_bchart
  intro c w hw he
  rw [bchart_target] at hw
  simp only [mem_ofPred_eq, he, norm_zero] at hw
  linarith [Real.exp_pos (green c 0)]

/-- Rays converge uniformly on compact time sets at every Mandelbar parameter. -/
theorem bchart_ray_tendstoUniformlyOn (k : ℤ) {c : ℂ} (hc : c ∈ Mandelbar) {K : Set ℝ}
    (hK : IsCompact K) :
    TendstoUniformlyOn (fun d => ray (bchart d) k) (ray (bchart c) k) (𝓝 c) K :=
  green_family_ray_tendstoUniformlyOn bchart bchart_source bchart_target
    continuousOn_bchart_joint green_eq_log_bchart k hc hK

/-- At a Mandelbar parameter the canonical chart is a Böttcher coordinate in the sense of
`Rays.lean` (the conclusion of o067). -/
theorem bchart_bottcher {c : ℂ} (hc : c ∈ Mandelbar) : Bottcher c (bchart c) := by
  have h0 : green c 0 = 0 := (mem_mandelbar_iff_green c).mp hc
  obtain ⟨hs, ht, hb, ha, has⟩ := bchart_spec c
  refine ⟨?_, ?_, ha, has, ?_, ?_⟩
  · rw [hs]; ext w; exact mem_bdom_iff_escapes hc
  · rw [ht, h0, Real.exp_zero]
  · intro w hw
    rw [hs] at hw
    rw [hb, hb, bott_tantibar hw]
  · have : (fun w => bchart c w / w) = fun w => bott c w / w := by
      funext w; rw [hb]
    rw [this]; exact tendsto_bott_div c

/-- Any Böttcher coordinate of a Mandelbar parameter agrees with the canonical chart. -/
theorem bottcher_eq_bchart {c : ℂ} (hc : c ∈ Mandelbar) {b : OpenPartialHomeomorph ℂ ℂ}
    (hb : Bottcher c b) : ∀ w ∈ b.source, b w = bchart c w := by
  obtain ⟨hs, ht, ha, has, hfe, hn⟩ := hb
  intro w hw
  rw [bchart_apply]
  rw [hs] at hw
  refine eqOn_bott_of_escaping_boettcher hc (b := fun w => b w) (hs ▸ ha)
    (fun v hv => hfe v (hs ▸ hv)) hn w hw

/-- Any Böttcher coordinate of a Mandelbar parameter has the canonical rays. -/
theorem ray_eq_bchart_ray {c : ℂ} (hc : c ∈ Mandelbar) {b : OpenPartialHomeomorph ℂ ℂ}
    (hb : Bottcher c b) (k : ℤ) : ray b k = ray (bchart c) k := by
  have hbc := bchart_bottcher hc
  funext s
  have hp : rayPoint k s ∈ b.target := by rw [hb.2.1]; exact one_lt_norm_rayPoint k s
  have hp' : rayPoint k s ∈ (bchart c).target := by rw [hbc.2.1]; exact one_lt_norm_rayPoint k s
  -- both inverse images are escaping points with the same canonical coordinate
  have h1 : b.symm (rayPoint k s) ∈ b.source := b.map_target hp
  have h2 : (bchart c).symm (rayPoint k s) ∈ (bchart c).source := (bchart c).map_target hp'
  have hsrc : b.source = (bchart c).source := by rw [hb.1, hbc.1]
  have heq : bchart c (b.symm (rayPoint k s)) = bchart c ((bchart c).symm (rayPoint k s)) := by
    rw [← bottcher_eq_bchart hc hb _ h1, b.right_inv hp, (bchart c).right_inv hp']
  exact (bchart c).injOn (hsrc ▸ h1) h2 heq

end Submission.Obl.attachment_periodic_access_height
