import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic

noncomputable section

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Filter
open scoped Topology ContDiff
variable {A B E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Type*} [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.SmoothFamilyOver, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SmoothFamily.lean:16-19, lib 73afa41051ce.
/-- A family has smooth local coordinate expressions jointly in its parameter. -/
def SmoothFamilyOver (q : Y → E) (H : A → Y → Y) : Prop :=
  ∀ a y, ∃ F : A × E → E, ContDiffAt ℝ ∞ F (a, q y) ∧
    ∀ᶠ p : A × Y in 𝓝 (a, y), q (H p.1 p.2) = F (p.1, q p.2)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Filter
open scoped Topology ContDiff
variable {A B E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Type*} [TopologicalSpace Y]
namespace SmoothFamilyOver
variable {q : Y → E} {H G : A → Y → Y}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.SmoothFamilyOver.refl, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SmoothFamily.lean:24-26, lib 73afa41051ce.
lemma refl (q : Y → E) : SmoothFamilyOver (A := A) q (fun _ y => y) := by
  intro a y
  exact ⟨Prod.snd, contDiff_snd.contDiffAt, Eventually.of_forall (fun _ => rfl)⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.SmoothFamilyOver.comp, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SmoothFamily.lean:36-46, lib 73afa41051ce.
lemma comp (hG : SmoothFamilyOver q G) (hH : SmoothFamilyOver q H)
    (hHc : Continuous (fun p : A × Y => H p.1 p.2)) :
    SmoothFamilyOver q (fun a y => G a (H a y)) := by
  intro a y
  obtain ⟨F, hF, hFeq⟩ := hH a y
  obtain ⟨K, hK, hKeq⟩ := hG a (H a y)
  have hF0 : q (H a y) = F (a, q y) := hFeq.self_of_nhds
  have hK' : ContDiffAt ℝ ∞ K (a, F (a, q y)) := by rwa [← hF0]
  refine ⟨fun p => K (p.1, F p), hK'.comp (a, q y) (contDiffAt_fst.prodMk hF), ?_⟩
  filter_upwards [hFeq, (continuous_fst.prodMk hHc).continuousAt.eventually hKeq] with p hp hpK
  exact hpK.trans (congrArg (fun v => K (p.1, v)) hp)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.SmoothFamilyOver.precomp, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SmoothFamily.lean:48-56, lib 73afa41051ce.
lemma precomp (hH : SmoothFamilyOver q H) {k : B → A} (hk : ContDiff ℝ ∞ k) :
    SmoothFamilyOver q (fun b y => H (k b) y) := by
  intro b y
  obtain ⟨F, hF, hFeq⟩ := hH (k b) y
  refine ⟨fun p => F (k p.1, p.2),
    hF.comp (b, q y) ((hk.contDiffAt.comp (b, q y) contDiffAt_fst).prodMk contDiffAt_snd), ?_⟩
  have hc : ContinuousAt (fun p : B × Y => (k p.1, p.2)) (b, y) :=
    ((hk.continuous.comp continuous_fst).prodMk continuous_snd).continuousAt
  exact hc.eventually hFeq

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.SmoothFamilyOver.contDiffAt_comp, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SmoothFamily.lean:68-77, lib 73afa41051ce.
/-- Smoothness along any smooth parameter and coordinate map follows from the
local formulas, even when the lift to `Y` is merely stated as continuous. -/
lemma contDiffAt_comp (hH : SmoothFamilyOver q H) {p : B → A} {g : B → Y} {b : B}
    (hp : ContDiffAt ℝ ∞ p b) (hgc : ContinuousAt g b)
    (hg : ContDiffAt ℝ ∞ (q ∘ g) b) :
    ContDiffAt ℝ ∞ (fun v => q (H (p v) (g v))) b := by
  obtain ⟨F, hF, hFeq⟩ := hH (p b) (g b)
  have hc := hF.comp b (hp.prodMk hg)
  apply hc.congr_of_eventuallyEq
  exact (hp.continuousAt.prodMk hgc).eventually hFeq

end SmoothFamilyOver
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
