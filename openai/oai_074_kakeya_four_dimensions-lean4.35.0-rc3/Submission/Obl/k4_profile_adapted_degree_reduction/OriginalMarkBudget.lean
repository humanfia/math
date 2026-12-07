import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalMarkGeometry
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalWorldMass

namespace Submission.Obl.k4_profile_adapted_degree_reduction.OriginalMarkBudget

open MeasureTheory Set Metric
open scoped ENNReal
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPreclassCatalog
open Submission.Obl.k4_profile_adapted_degree_reduction.OriginalCorePreparation
open Submission.Obl.k4_profile_adapted_degree_reduction.OriginalWorldMass

noncomputable section
set_option autoImplicit false

theorem mark_card_le {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    (Fintype.card (Mark r t) : ℝ) ≤ 4*(4/r+5)^3*(1/(2*t)+5)^3 := by
  rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_right (card_refinedMark_le hr ht) (by norm_num : (0 : ℝ)≤2)).trans_eq
    (by ring)

theorem exception_cost {d : ProblemData} {S η : ℝ} (hd : d.Valid S η)
    {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    {hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp}
    {a : Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AtlasData p}
    {α loss τ r t : ℝ} {hr : 0 < r} {ht : 0 < t}
    {Good : Fin (d.W k) → Set Incidence} {θ₀ θc θf : ENNReal} {Acrit : ℝ} {J : ℕ}
    (cuts : CoreCuts hp a α Good loss τ r t hr ht θ₀ θc θf Acrit J) :
    worldMass d k (OriginalMarkGeometry.exception cuts) ≤
      worldMass d k (fun w => (Good w)ᶜ)+
        (θ₀+(Fintype.card (CoreSignMark r) : ENNReal)*θc+
          (Fintype.card (Mark r t) : ENNReal)*θf+
          (Fintype.card (RefinedMark r t) : ENNReal)*
            (quarterPacketBaseFactor (d.N k) loss τ p.κ (r*t)*ENNReal.ofReal Acrit⁻¹))*
              (ENNReal.ofReal (d.N k ^ α)*ENNReal.ofReal (m : ℝ)) := by
  have hsc := (worldMass_union d k cuts.safeBad
    (fun w => cuts.coarseBad w ∪ (cuts.fineBad w ∪ cuts.criticalBad w))).trans
    (add_le_add cuts.safeBad_cost ((worldMass_union d k cuts.coarseBad
      (fun w => cuts.fineBad w ∪ cuts.criticalBad w)).trans
      (add_le_add cuts.coarseBad_cost ((worldMass_union d k cuts.fineBad cuts.criticalBad).trans
        (add_le_add cuts.fineBad_cost cuts.criticalBad_cost)))))
  have he := (worldMass_union d k (fun _ => univ ×ˢ p.blockEnds)
    (fun w => cuts.safeBad w ∪ (cuts.coarseBad w ∪ (cuts.fineBad w ∪ cuts.criticalBad w)))).trans
    (add_le_add (worldMass_ends hd k p).le hsc)
  exact ((worldMass_union d k (fun w => (Good w)ᶜ) _).trans (add_le_add le_rfl he)).trans_eq
    (by ring)

end
end Submission.Obl.k4_profile_adapted_degree_reduction.OriginalMarkBudget
