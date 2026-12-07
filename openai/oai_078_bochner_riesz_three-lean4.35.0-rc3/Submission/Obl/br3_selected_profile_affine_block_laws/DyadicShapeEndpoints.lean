/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/DyadicShapeEndpoints.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/DyadicShapeEndpoints.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.DyadicShapeCompactness

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Filter Topology Set
open scoped FiniteApertureMesh

def dyadicTop : DyadicTimeIndex := ⟨0, Fin.last (dyadicMenuSize 0)⟩

theorem dyadicIndexTime_top : dyadicIndexTime dyadicTop = 1 :=
  dyadicMenuTime_last 0

theorem dyadicIndexTime_mem (q : DyadicTimeIndex) : dyadicIndexTime q ∈ Ioc (0 : ℝ) 1 := by
  refine ⟨lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℝ) < 4) (dyadicMenuGap_pos q.1))
    (dyadicMenuTime_lower q.1 q.2), ?_⟩
  simpa only [dyadicIndexTime, dyadicMenuTime_last] using
    (dyadicMenuTime_strictMono q.1).monotone (Fin.le_last q.2)

namespace CriticalDyadicMeshes

variable {γ β m : ℝ} {F : CriticalInput γ β m} (S : CriticalDyadicMeshes F)

theorem terminal_samples (q : DyadicTimeIndex) (hq : dyadicIndexTime q = 1)
    (n : ℕ) (hn : q.1 ≤ n) :
    S.bSample n q = 0 ∧ S.aSample n q = F.seq.a (S.index n) := by
  have hi : dyadicObservationIndex q n = Fin.last (dyadicMenuSize n) := by
    apply (dyadicMenuTime_strictMono n).injective
    rw [dyadicObservationTime_exact q n hn, hq, dyadicMenuTime_last]
  have hh := (S.mesh n).terminal_shape (Fin.last (dyadicMenuSize n))
    (by simp only [roundedClockStages, ite_true])
  change ((S.mesh n).observation (dyadicObservationIndex q n)).b = 0 ∧
    ((S.mesh n).observation (dyadicObservationIndex q n)).a = F.seq.a (S.index n)
  exact ⟨(congrArg (fun i => ((S.mesh n).observation i).b) hi).trans hh.1,
    (congrArg (fun i => ((S.mesh n).observation i).a) hi).trans
      (by simpa only [add_sub_cancel_left] using hh.2)⟩

end CriticalDyadicMeshes

namespace DyadicShapeLimits

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
  (R : DyadicShapeLimits S)

theorem terminal (q : DyadicTimeIndex) (hq : dyadicIndexTime q = 1) :
    R.b q = 0 ∧ R.a q = m := by
  have he : ∀ᶠ n in atTop, S.bSample n q = 0 ∧ S.aSample n q = F.seq.a (S.index n) := by
    filter_upwards [eventually_ge_atTop q.1] with n hn
    exact S.terminal_samples q hq n hn
  have hev := R.index_strict.tendsto_atTop.eventually he
  have hb : Tendsto (fun n => S.bSample (R.index n) q) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h => h.1.symm)
  have ha : Tendsto (fun n => S.aSample (R.index n) q) atTop (𝓝 m) :=
    ((F.seq.aspect_tendsto.comp S.index_strict.tendsto_atTop).comp
      R.index_strict.tendsto_atTop).congr' (hev.mono fun _ h => h.2.symm)
  exact ⟨tendsto_nhds_unique (R.b_tendsto q) hb, tendsto_nhds_unique (R.a_tendsto q) ha⟩

theorem shape_horizon (q : DyadicTimeIndex) : R.a q + dyadicIndexTime q ≤ 1 + m := by
  have hqt : dyadicIndexTime q ≤ dyadicIndexTime dyadicTop := by
    rw [dyadicIndexTime_top]
    exact (dyadicIndexTime_mem q).2
  have hh := (R.nesting hqt).2
  rw [(R.terminal dyadicTop dyadicIndexTime_top).2, dyadicIndexTime_top] at hh
  linarith only [hh]

end DyadicShapeLimits

end Submission.Obl.br3_selected_profile_affine_block_laws
