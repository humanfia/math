import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalMarkBudget
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PreclassNumerics

namespace Submission.Obl.k4_profile_adapted_degree_reduction.OriginalEnvelopeBudget

open MeasureTheory Set
open scoped ENNReal
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPreclassCatalog
open Submission.Obl.k4_profile_adapted_degree_reduction.OriginalCorePreparation
open Submission.Obl.k4_profile_adapted_degree_reduction.OriginalWorldMass

noncomputable section
set_option autoImplicit false

theorem total_bill_envelope {N loss τ κ α H : ℝ} {m : ℕ}
    (hN : 0 < N) (hκ : 1 ≤ κ) (hH : 729 ≤ H) (hmH : 64*(m : ℝ) ≤ H)
    (hκH : κ ≤ H) (hαH : N^α ≤ H) (hloss : N^loss ≤ H) (hτ : N^τ ≤ H) (J : ℕ) :
    (ENNReal.ofReal (H^5)⁻¹+
      (Fintype.card (CoreSignMark ((H^100)⁻¹)) : ENNReal)*ENNReal.ofReal (H^310)⁻¹+
      (Fintype.card (Mark ((H^100)⁻¹) (preclassRefineMesh H J)) : ENNReal)*
        ENNReal.ofReal (H^preclassMarkedPower J)⁻¹+
      (Fintype.card (RefinedMark ((H^100)⁻¹) (preclassRefineMesh H J)) : ENNReal)*
        (quarterPacketBaseFactor N loss τ κ ((H^100)⁻¹*preclassRefineMesh H J)*
          ENNReal.ofReal (H^preclassMarkedPower J)⁻¹))*
      (ENNReal.ofReal (N^α)*ENNReal.ofReal (m : ℝ)) ≤ ENNReal.ofReal (H^2)⁻¹ := by
  have hH0 : 0 < H := by linarith only [hH]
  have hH1 : 1 ≤ H := by linarith only [hH]
  let budget := ENNReal.ofReal (N^α)*ENNReal.ofReal (m : ℝ)
  have hb : budget ≤ ENNReal.ofReal (H^2) := by
    calc
      _ ≤ ENNReal.ofReal H*ENNReal.ofReal H := by
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hαH)
          (ENNReal.ofReal_le_ofReal (by have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m; nlinarith only [hmH,hm]))
      _ = _ := by rw [← ENNReal.ofReal_mul hH0.le,pow_two]
  have hsafe : ENNReal.ofReal (H^5)⁻¹*budget ≤ ENNReal.ofReal (H^3)⁻¹ := by
    calc _ ≤ ENNReal.ofReal (H^5)⁻¹*ENNReal.ofReal (H^2) := mul_le_mul' le_rfl hb
         _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
  let PL := preclassLoss N loss τ κ α m ((H^100)⁻¹) (preclassRefineMesh H J)
    (H^preclassMarkedPower J) (ENNReal.ofReal (H^310)⁻¹)
    (ENNReal.ofReal (H^preclassMarkedPower J)⁻¹)
  have hPL : PL ≤ ENNReal.ofReal (3*(H^6)⁻¹) :=
    preclass_loss_envelope hN hκ hH hmH hκH hαH hloss hτ J
  let fine := (Fintype.card (RefinedMark ((H^100)⁻¹) (preclassRefineMesh H J)) : ENNReal)*
    ENNReal.ofReal (H^preclassMarkedPower J)⁻¹
  have hfine : fine*budget ≤ PL := by
    unfold PL preclassLoss
    exact mul_le_mul' (le_add_of_nonneg_left bot_le) le_rfl
  have hmarked : (Fintype.card (Mark ((H^100)⁻¹) (preclassRefineMesh H J)) : ENNReal)=
      2*(Fintype.card (RefinedMark ((H^100)⁻¹) (preclassRefineMesh H J)) : ENNReal) := by
    rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    ring
  calc
    _ = ENNReal.ofReal (H^5)⁻¹*budget+PL+fine*budget := by
      rw [hmarked]
      unfold PL preclassLoss fine budget
      ring
    _ ≤ ENNReal.ofReal (H^3)⁻¹+ENNReal.ofReal (3*(H^6)⁻¹)+ENNReal.ofReal (3*(H^6)⁻¹) :=
      add_le_add (add_le_add hsafe hPL) (hfine.trans hPL)
    _ = ENNReal.ofReal ((H^3)⁻¹+6*(H^6)⁻¹) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hH3 : 6 ≤ H^3 := (by linarith : 6 ≤ H).trans
        (by simpa only [pow_one] using pow_le_pow_right₀ hH1 (by norm_num : 1 ≤ 3))
      have hpoly : H^3+6 ≤ H^4 := by nlinarith [mul_nonneg (by linarith : 0 ≤ H-2) (pow_nonneg hH0.le 3)]
      apply (mul_le_mul_iff_right₀ (pow_pos hH0 6)).mp
      convert hpoly using 1 <;> field_simp <;> ring

set_option maxRecDepth 16384 in
theorem exception_cost_envelope {d : ProblemData} {S η : ℝ} (hd : d.Valid S η)
    {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    {hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp}
    {a : Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AtlasData p}
    {α loss τ Henv : ℝ} {J : ℕ} {hr : 0 < (Henv^100)⁻¹}
    {ht : 0 < preclassRefineMesh Henv J} {Good : Fin (d.W k) → Set Incidence}
    (cuts : CoreCuts hp a α Good loss τ ((Henv^100)⁻¹) (preclassRefineMesh Henv J) hr ht
      (ENNReal.ofReal (Henv^5)⁻¹) (ENNReal.ofReal (Henv^310)⁻¹)
      (ENNReal.ofReal (Henv^preclassMarkedPower J)⁻¹) (Henv^preclassMarkedPower J) J)
    (hH : 729 ≤ Henv) (hmH : 64*(m : ℝ) ≤ Henv) (hκH : p.κ ≤ Henv)
    (hαH : d.N k ^ α ≤ Henv) (hloss : d.N k ^ loss ≤ Henv) (hτ : d.N k ^ τ ≤ Henv) :
    worldMass d k (OriginalMarkGeometry.exception cuts) ≤
      worldMass d k (fun w => (Good w)ᶜ)+ENNReal.ofReal (Henv^2)⁻¹ := by
  exact (OriginalMarkBudget.exception_cost hd cuts).trans (add_le_add le_rfl
    (total_bill_envelope (by linarith only [hd.1 k]) hp.one_le_slack hH hmH hκH hαH hloss hτ J))

end
end Submission.Obl.k4_profile_adapted_degree_reduction.OriginalEnvelopeBudget
