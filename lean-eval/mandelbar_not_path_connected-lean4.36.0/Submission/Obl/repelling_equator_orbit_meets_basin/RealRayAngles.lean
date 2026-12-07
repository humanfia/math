import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.AntiholomorphicAngles
import Submission.Obl.repelling_equator_orbit_meets_basin.SectorCritical
import Submission.Obl.repelling_equator_orbit_meets_basin.CircularAngles

/-! Landing angles represented in one real turn. -/

open Complex Set Filter Topology Function
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open root_essential_loop_component_classification
open basin_graph_saturation_local_equations

noncomputable def turnPoint (θ : ℝ) : ℂ := exp (2 * (Real.pi : ℂ) * I * θ)

lemma turnPoint_norm (θ : ℝ) : ‖turnPoint θ‖ = 1 := by simp [turnPoint, norm_exp]

lemma boettcherHyp_of_isBoettcher {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (hb : IsBoettcher c b) : BoettcherHyp c b :=
  ⟨hb.source_eq, hb.target_eq, hb.analytic, hb.symm_analytic, hb.conj_sq, hb.ratio⟩

lemma anglesAt_of_rayLands {p : ℂ} {b : OpenPartialHomeomorph ℂ ℂ} {θ : ℝ}
    (hθ : RayLands b θ p) : turnPoint θ ∈ anglesAt b p := by
  refine ⟨turnPoint_norm θ, ?_⟩
  have hlog : Tendsto Real.log (𝓝[>] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Real.log_pos hs
  have h := hθ.comp hlog
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  change b.symm (exp ((Real.log s : ℂ) + 2 * (Real.pi : ℂ) * I * θ)) =
    b.symm ((s : ℂ) * turnPoint θ)
  rw [exp_add, ← ofReal_exp, Real.exp_log hs0]
  rfl

lemma turnPoint_injOn_Ico : InjOn turnPoint (Ico (0 : ℝ) 1) := by
  intro a ha b hb heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have him := congrArg Complex.im hk
  have hrel : a = b + (k : ℝ) := by
    simp at him
    nlinarith [Real.pi_pos]
  have hlow : (-1 : ℝ) < (k : ℝ) := by linarith [ha.1, hb.2]
  have hhigh : (k : ℝ) < 1 := by linarith [ha.2, hb.1]
  have hlowi : (-1 : ℤ) < k := by exact_mod_cast hlow
  have hhighi : k < (1 : ℤ) := by exact_mod_cast hhigh
  have hk0 : k = 0 := by omega
  simpa [hk0] using hrel

noncomputable def realRayAction (θ : ℝ) : ℝ := toIcoMod (by norm_num : (0 : ℝ) < 1) 0 (-2 * θ)

lemma realRayAction_mem (θ : ℝ) : realRayAction θ ∈ Ico (0 : ℝ) 1 := by
  simpa [realRayAction] using toIcoMod_mem_Ico (by norm_num : (0 : ℝ) < 1) 0 (-2 * θ)

lemma realRayAction_lift (θ : ℝ) : ∃ k : ℤ, realRayAction θ + 2 * θ = k := by
  have h := (toIcoMod_eq_iff (by norm_num : (0 : ℝ) < 1)).mp
    (rfl : toIcoMod (by norm_num : (0 : ℝ) < 1) 0 (-2 * θ) = realRayAction θ)
  obtain ⟨k, hk⟩ := h.2
  change -2 * θ = realRayAction θ + k • (1 : ℝ) at hk
  simp only [zsmul_eq_mul, mul_one] at hk
  refine ⟨-k, ?_⟩
  push_cast
  linarith

lemma rayLands_realRayAction {c p : ℂ} {b : OpenPartialHomeomorph ℂ ℂ} {θ : ℝ}
    (hB : BoettcherHyp c b) (hθ : RayLands b θ p) :
    RayLands b (realRayAction θ) (Tantibar c p) := by
  obtain ⟨k, hk⟩ := realRayAction_lift θ
  have heq : realRayAction θ = -2 * θ + (k : ℝ) := by linarith
  rw [heq]
  exact rayLands_add_int (rayLands_tantibar hB hθ) k

lemma realRayAction_injOn_landing {c p : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (hB : BoettcherHyp c b)
    (h0 : ∀ θ : ℝ, RayLands b θ p → (0 : ℂ) ∉ rayCl b p θ) :
    InjOn realRayAction {θ : ℝ | θ ∈ Ico (0 : ℝ) 1 ∧ RayLands b θ p} := by
  intro a ha b hb heq
  obtain ⟨ka, hka⟩ := realRayAction_lift a
  obtain ⟨kb, hkb⟩ := realRayAction_lift b
  have hrel : ((kb - ka : ℤ) : ℝ) = 2 * (b - a) := by push_cast; rw [heq] at hka; linarith
  have hlo : (-2 : ℝ) < ((kb - ka : ℤ) : ℝ) := by rw [hrel]; linarith [ha.1.2, hb.1.1]
  have hhi : ((kb - ka : ℤ) : ℝ) < 2 := by rw [hrel]; linarith [ha.1.1, hb.1.2]
  have hloi : (-2 : ℤ) < kb - ka := by exact_mod_cast hlo
  have hhii : kb - ka < (2 : ℤ) := by exact_mod_cast hhi
  have hgap : b - a ≠ 1 / 2 := landing_gap_ne_half hB ha.2 hb.2
    (by simp [h0 a ha.2, h0 b hb.2])
  have hgap' : a - b ≠ 1 / 2 := landing_gap_ne_half hB hb.2 ha.2
    (by simp [h0 a ha.2, h0 b hb.2])
  have hk : kb - ka = -1 ∨ kb - ka = 0 ∨ kb - ka = 1 := by omega
  rcases hk with hk | hk | hk
  · rw [hk] at hrel
    norm_num at hrel
    exact (hgap' (by linarith)).elim
  · rw [hk] at hrel
    norm_num at hrel
    linarith
  · rw [hk] at hrel
    norm_num at hrel
    exact (hgap (by linarith)).elim

lemma real_landing_action_involutive {c p : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (hB : BoettcherHyp c b) (hp : Tantibar c p = p)
    (hfin : (anglesAt b p).Finite)
    (h0 : ∀ θ : ℝ, RayLands b θ p → (0 : ℂ) ∉ rayCl b p θ) :
    ∀ θ : ℝ, θ ∈ Ico (0 : ℝ) 1 → RayLands b θ p →
      realRayAction (realRayAction θ) = θ := by
  classical
  let S : Set ℝ := {θ | θ ∈ Ico (0 : ℝ) 1 ∧ RayLands b θ p}
  have hSfin : S.Finite :=
    Set.Finite.of_finite_image (hfin.subset (by rintro _ ⟨θ, hθ, rfl⟩; exact anglesAt_of_rayLands hθ.2))
      (turnPoint_injOn_Ico.mono fun _ h => h.1)
  let : Finite S := hSfin.to_subtype
  have hmap : MapsTo realRayAction S S := by
    intro θ hθ
    exact ⟨realRayAction_mem θ, by simpa only [hp] using rayLands_realRayAction hB hθ.2⟩
  let σ : S → S := fun θ => ⟨realRayAction θ, hmap θ.property⟩
  have hσ : Function.Injective σ := by
    intro a b hab
    exact Subtype.ext (realRayAction_injOn_landing hB h0 a.property b.property (congrArg Subtype.val hab))
  let e : Equiv.Perm S := Equiv.ofBijective σ ⟨hσ, Finite.surjective_of_injective hσ⟩
  have hinvol := minus_two_perm_involutive hSfin (fun _ h => h.1) e
    (fun θ => realRayAction_lift θ) (by
      intro a b c hab hbc
      exact landing_three_has_long_gap hB a.property.2 b.property.2 c.property.2 hab hbc
        (by linarith [a.property.1.1, c.property.1.2])
        (h0 _ a.property.2) (h0 _ b.property.2) (h0 _ c.property.2))
  intro θ hθ hland
  exact congrArg Subtype.val (hinvol ⟨θ, hθ, hland⟩)

end Submission.Obl.repelling_equator_orbit_meets_basin
