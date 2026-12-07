import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_gleason_gauge
import Submission.Obl.hs304_exponential_chart
import Submission.Obl.hs304_smooth_identity_chart
import Submission.Obl.hs304_lie_of_nss.IdentityAtlas
set_option linter.unusedVariables false

/-!
# `Submission.hs304_lie_of_nss`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_lie_of_nss`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_lie_of_nss/`
belong to this obligation.
-/

theorem Submission.hs304_lie_of_nss : ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G], (∃ U ∈ nhds (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥) → ∃ (k : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin k)) G), LieGroup (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin k))) ((⊤ : ℕ∞) : WithTop ℕ∞) G := by
  intro G _ _ _ _ _ _ hNSS
  obtain ⟨k, hExp⟩ := Submission.hs304_exponential_chart (G := G)
    (Submission.hs304_gleason_gauge (G := G) hNSS)
  obtain ⟨c, h1, h0, hmul, hinv, hconj⟩ :=
    Submission.hs304_smooth_identity_chart (G := G) k hExp
  let q : Submission.Obl.hs304_lie_of_nss.SmoothIdentityChart G k :=
    { chart := c
      one_mem_source := h1
      chart_one := h0
      mul_smooth := hmul
      inv_smooth := hinv
      conj_smooth := hconj }
  obtain ⟨atlas, hLie⟩ :=
    Submission.Obl.hs304_lie_of_nss.lieGroup_of_smoothIdentityChart q
  exact ⟨k, atlas, hLie⟩
