import Submission.Obl.k4_profile_adapted_degree_reduction.GroupPreparationFloor
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalGroupWidth
import Submission.Obl.k4_profile_adapted_degree_reduction.GroupSourcePartition

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4PotentialStripAtlas
open Submission.Lib.K4PotentialGroupSources

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- Prepare the real native base cells of actual own-intercept groups, at
four times the original fit precision. Every source and cell denominator
comes from the original law; the ambient group catalogue is never charged. -/
theorem AtlasData.Valid.prepared_native_group_floor
    [∀ w, IsFiniteMeasure (originalLaw ν E w)]
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hα : 0 ≤ α) (hB : ∀ w, 0 < B w)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (hH : ∀ w, MeasurableSet (H w))
    (hwindow : r d.i+e*(Real.log ((2 : ℝ)^T d.i)/Real.log Nk) ≤ L)
    (heclock : 0 ≤ e*(Real.log ((2 : ℝ)^T d.i)/Real.log Nk))
    (bad : Fin W → Set Ev) (hbad : ∀ w, MeasurableSet (bad w)) (mesh : ℝ)
    {c : ℝ} (hc : 20*α ≤ c) (hκ : 0 < κ) (hκcap : κ ≤ Nk^α)
    (hlarge : 8 ≤ Nk^α) (hmargin : 512 ≤ Nk^(14*α))
    (htotal : ∑ w, ENNReal.ofReal (ω w)*originalLaw ν E w univ ≤ 1)
    (hbadmass : ∑ w, ENNReal.ofReal (ω w)*originalLaw ν E w (bad w) ≤
      2*ENNReal.ofReal (Nk^(-c))) :
    let width := 4*d.originalFitError Nk r T α e
    ∃ G : Finset ℤ, ∃ U : (Fin d.C₂ × G) → Set Ev,
      (∀ a p, p ∈ d.F₂ a →
        OriginalInterceptGroups.code (d.stripParent T γ j R hj a) (d.P₂ a) width p ∈ G) ∧
      OriginalPreparedFamily (originalLaw ν E)
        (fun a : Fin d.C₂ × G => γ (d.Χ a.1)) (fun w => obs (B w) (δ Nk L))
        (d.groupSource T j R γ hj (fun _ => True) H width G)
        (fun a => d.nativeCell T j γ B (δ Nk L) mesh a.1) bad
        (ENNReal.ofReal (Nk^(-20*α))) (ENNReal.ofReal (Nk^(-20*α))) U ∧
      ENNReal.ofReal (Nk^(-2*α)*κ⁻¹/64) ≤
        d.groupMass G ω ν E γ U := by
  have hwidth := d.original_group_width_budget (α := α) r T hN hwindow heclock
  obtain ⟨G, hG⟩ := hd.exists_group_catalogue hN (fun w => (hB w).le) hj hwidth.1
  have hfloor : ENNReal.ofReal (Nk^(-α)*κ⁻¹/32) ≤
      (d.mask (fun _ => True)).mass ω ν γ H := by
    have hh : Nk^(-α)*κ⁻¹/32 ≤ Nk^(-α)*κ⁻¹/16 := by
      have hx : 0 ≤ Nk^(-α)*κ⁻¹ := by positivity
      linarith
    have hm := (ENNReal.ofReal_le_ofReal hh).trans hd.2.2.2.2.2.2.2.2.2.2
    rw [AtlasData.mass_mask]
    simpa only [ite_true, AtlasData.mass] using hm
  obtain ⟨U, hU, hm⟩ := hd.prepared_group_floor hN hα hB hj (fun _ => True) hH
    hwidth.1 hwidth.2.1 hwidth.2.2 G hG bad hbad
    (fun a => NativeBaseCells.obsCode (d.frameOf T j a) mesh)
    (fun a => NativeBaseCells.measurable_obsCode _ _)
    hc hκ hκcap hlarge hmargin htotal hbadmass hfloor
  exact ⟨G, U, hG, hU, hm⟩

end
end Submission.Obl.k4_profile_adapted_degree_reduction
