import Submission.Port.RealIrreducible
import Submission.Obl.root_characteristic_loop_common_access.Components

open Set Filter Topology Function
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.root_characteristic_loop_common_access

/-- The given normalized global Böttcher isomorphism. -/
structure BoettcherData (c : ℂ) (b : OpenPartialHomeomorph ℂ ℂ) : Prop where
  source : b.source = (filledSet c)ᶜ
  target : b.target = {w | 1 < ‖w‖}
  analytic : AnalyticOnNhd ℂ (fun w : ℂ => b w) b.source
  analytic_inv : AnalyticOnNhd ℂ (fun w : ℂ => b.symm w) b.target
  equation : ∀ w ∈ b.source, b (Tantibar c w) = (conj (b w)) ^ 2
  normalized : Tendsto (fun w : ℂ => b w / w) (cocompact ℂ) (𝓝 (1 : ℂ))

lemma BoettcherData.iterate_source_iff {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (h : BoettcherData c b) (w : ℂ) (n : ℕ) :
    (Tantibar c)^[n] w ∈ b.source ↔ w ∈ b.source := by
  rw [h.source]
  exact not_congr (mem_filledSet_iterate_iff c w n)

lemma BoettcherData.norm_gt_one {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (h : BoettcherData c b) {w : ℂ} (hw : w ∈ b.source) : 1 < ‖b w‖ := by
  have ht := b.map_source hw
  simpa only [h.target, mem_ofPred_eq] using ht

lemma BoettcherData.iterate_equation {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (h : BoettcherData c b) {w : ℂ} (hw : w ∈ b.source) (n : ℕ) :
    b ((Tantibar c)^[n] w) = ((conj : ℂ → ℂ)^[n] (b w)) ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', h.equation _ ((h.iterate_source_iff w n).mpr hw),
        ih, map_pow, ← pow_mul, Nat.pow_succ, Function.iterate_succ_apply']

lemma BoettcherData.norm_iterate_equation {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (h : BoettcherData c b) {w : ℂ} (hw : w ∈ b.source) (n : ℕ) :
    ‖b ((Tantibar c)^[n] w)‖ = ‖b w‖ ^ (2 ^ n) := by
  rw [h.iterate_equation hw, norm_pow]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih => simpa only [Function.iterate_succ_apply', Complex.norm_conj] using ih

lemma BoettcherData.return_equation {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (h : BoettcherData c b) {w : ℂ} (hw : w ∈ b.source) :
    b ((Tantibar c)^[10] w) = (b w) ^ 1024 := by
  simpa only [Function.iterate_succ_apply', Function.iterate_zero, id_eq,
    Complex.conj_conj, show (2 : ℕ) ^ 10 = 1024 by norm_num] using h.iterate_equation hw 10

lemma BoettcherData.half_equation {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (h : BoettcherData c b) {w : ℂ} (hw : w ∈ b.source) :
    b ((Tantibar c)^[5] w) = (conj (b w)) ^ 32 := by
  simpa only [Function.iterate_succ_apply', Function.iterate_zero, id_eq,
    Complex.conj_conj, show (2 : ℕ) ^ 5 = 32 by norm_num] using h.iterate_equation hw 5

/-- The Böttcher coordinate pulled back to the entire repelling parameterization. -/
noncomputable def externalCoordinate (c : ℂ) (ψ : ℂ → ℂ) (R : ℝ)
    (b : OpenPartialHomeomorph ℂ ℂ) (w : ℂ) : ℂ := b (repellingExtension c ψ R w)

lemma externalCoordinate_analytic {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    {b : OpenPartialHomeomorph ℂ ℂ} (hψ : RepellingData c ψ R) (hb : BoettcherData c b) :
    AnalyticOnNhd ℂ (externalCoordinate c ψ R b) (escapingCoordinates c ψ R) := by
  intro w hw
  have hs : repellingExtension c ψ R w ∈ b.source := by
    rw [hb.source]
    simpa only [hψ.escapingCoordinates_eq_preimage, mem_preimage] using hw
  exact (hb.analytic _ hs).comp (hψ.extension_differentiable.analyticAt w)

lemma externalCoordinate_norm_gt_one {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    {b : OpenPartialHomeomorph ℂ ℂ} (hψ : RepellingData c ψ R) (hb : BoettcherData c b)
    {w : ℂ} (hw : w ∈ escapingCoordinates c ψ R) : 1 < ‖externalCoordinate c ψ R b w‖ := by
  apply hb.norm_gt_one
  rw [hb.source]
  simpa only [hψ.escapingCoordinates_eq_preimage, mem_preimage] using hw

lemma externalCoordinate_add_one {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    {b : OpenPartialHomeomorph ℂ ℂ} (hψ : RepellingData c ψ R) (hb : BoettcherData c b)
    {w : ℂ} (hw : w ∈ escapingCoordinates c ψ R) :
    externalCoordinate c ψ R b (w + 1) = (externalCoordinate c ψ R b w) ^ 1024 := by
  unfold externalCoordinate
  rw [hψ.extension_add_one]
  apply hb.return_equation
  rw [hb.source]
  simpa only [hψ.escapingCoordinates_eq_preimage, mem_preimage] using hw

lemma externalCoordinate_half {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    {b : OpenPartialHomeomorph ℂ ℂ} (hψ : RepellingData c ψ R) (hb : BoettcherData c b)
    {w : ℂ} (hw : w ∈ escapingCoordinates c ψ R) :
    externalCoordinate c ψ R b (conj w + 1 / 2) =
      (conj (externalCoordinate c ψ R b w)) ^ 32 := by
  unfold externalCoordinate
  rw [hψ.extension_half]
  apply hb.half_equation
  rw [hb.source]
  simpa only [hψ.escapingCoordinates_eq_preimage, mem_preimage] using hw

end Submission.Obl.root_characteristic_loop_common_access
