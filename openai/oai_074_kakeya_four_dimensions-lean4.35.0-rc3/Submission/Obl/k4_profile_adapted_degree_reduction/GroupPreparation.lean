import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalGroupSources

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4PotentialGroupSources

noncomputable section

/-- Preparation is always relative to the original world law and the full
original cell of the advertised source, even after a group refinement. -/
def OriginalPreparedFamily {I Z : Type*} {W : ℕ}
    (μ : Fin W → Measure Ev) [∀ w, IsFiniteMeasure (μ w)]
    (world : I → Fin W) (O : Fin W → Ev → Ob) (Source : I → Set Ev)
    (cell : I → Ev → Z) (bad : Fin W → Set Ev) (θ η : ENNReal)
    (U : I → Set Ev) : Prop :=
  ∀ a, MeasurableSet (U a) ∧ U a ⊆ Source a ∧ ∀ p ∈ U a,
    θ ≤ Submission.Lib.K4AngularCharge.labelShare (μ (world a)) (O (world a)) (Source a) p ∧
    p ∉ bad (world a) ∧ μ (world a) (Source a ∩ cell a ⁻¹' {cell a p}) ≠ 0 ∧
    η * μ (world a) (Source a ∩ cell a ⁻¹' {cell a p}) ≤
      μ (world a) (U a ∩ cell a ⁻¹' {cell a p})

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- Group preparation imposes all original cuts before choosing countably
many fine cells. The state denominator is the full original group cell. -/
theorem AtlasData.Valid.prepare_original_groups {Z : Type*}
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [Countable Z]
    [∀ w, IsFiniteMeasure (originalLaw ν E w)]
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hB : ∀ w, 0 < B w)
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i)
    (keep : Fin d.C₂ → Prop) (hH : ∀ w, MeasurableSet (H w))
    {width : ℝ} (hw : 0 < width) (hsmall : δ Nk L ≤ δ Nk (r d.i))
    (hbudget : d.originalFitError Nk r T α e + 2 * Nk^α * δ Nk L ≤ width)
    (G : Finset ℤ) (hG : ∀ a p, p ∈ d.F₂ a →
      OriginalInterceptGroups.code (d.stripParent T γ j R hj a) (d.P₂ a) width p ∈ G)
    (bad : Fin W → Set Ev) (hbad : ∀ w, MeasurableSet (bad w))
    (cell : Fin d.C₂ → Ob → Z) (hcell : ∀ a, Measurable (cell a)) (θ η : ENNReal) :
    let S := d.groupSource T j R γ hj keep H width G
    let O := fun w => obs (B w) (δ Nk L)
    let code := fun a : Fin d.C₂ × G => cell a.1 ∘ O (γ (d.Χ a.1))
    ∃ U : (Fin d.C₂ × G) → Set Ev,
      (∀ a, MeasurableSet (U a) ∧ U a ⊆ S a ∧ ∀ p ∈ U a,
        θ ≤ Submission.Lib.K4AngularCharge.labelShare
          (originalLaw ν E (γ (d.Χ a.1))) (O (γ (d.Χ a.1))) (S a) p ∧
        p ∉ bad (γ (d.Χ a.1)) ∧
        originalLaw ν E (γ (d.Χ a.1)) (S a ∩ code a ⁻¹' {code a p}) ≠ 0 ∧
        η * originalLaw ν E (γ (d.Χ a.1)) (S a ∩ code a ⁻¹' {code a p}) ≤
          originalLaw ν E (γ (d.Χ a.1)) (U a ∩ code a ⁻¹' {code a p})) ∧
      (d.mask keep).mass ω ν γ H ≤
        (∑ a, ENNReal.ofReal (ω (γ (d.Χ a.1))) * originalLaw ν E (γ (d.Χ a.1)) (U a)) +
        (3 * (⌈Nk^α⌉₊ : ENNReal)) * θ *
          (∑ w, ENNReal.ofReal (ω w) * originalLaw ν E w univ) +
        (3 * (⌈Nk^α⌉₊ : ENNReal)) *
          (∑ w, ENNReal.ofReal (ω w) * originalLaw ν E w (bad w)) +
        η * (d.mask keep).mass ω ν γ H := by
  classical
  dsimp only
  let S := d.groupSource T j R γ hj keep H width G
  let O := fun w => obs (B w) (δ Nk L)
  let code := fun a : Fin d.C₂ × G => cell a.1 ∘ O (γ (d.Χ a.1))
  have hO : ∀ w, Measurable (O w) := fun _ => Submission.Lib.K4AngularCharge.measurable_gobs _ _
  have hknown (a : Fin d.C₂ × G) (p : Ev) (hp : p ∈ S a) :
      a ∈ d.groupList T j R γ B (δ Nk L) width G (γ (d.Χ a.1)) (O (γ (d.Χ a.1)) p) :=
    hd.groupSource_known hN hB hj keep hw hsmall hbudget G a p hp
  have hcard (w : Fin W) (o : Ob) :
      (d.groupList T j R γ B (δ Nk L) width G w o).card ≤ 3 * ⌈Nk^α⌉₊ := by
    apply (d.groupList_card T j R γ B (δ Nk L) width G w o).trans
    apply Nat.mul_le_mul_left
    exact_mod_cast (hd.2.2.2.2.2.2.2.1 w o).trans (Nat.le_ceil (Nk^α))
  have hp := listed_state_source_preparation
    (originalLaw ν E) (fun w => ENNReal.ofReal (ω w)) O hO (fun a : Fin d.C₂ × G => γ (d.Χ a.1))
    S (hd.groupSource_measurable hj keep hH width G)
    (d.groupList T j R γ B (δ Nk L) width G) hknown (3 * ⌈Nk^α⌉₊) hcard
    bad hbad code (fun a => (hcell a.1).comp (hO _)) θ η
  refine ⟨preparedSource (originalLaw ν E) O (fun a : Fin d.C₂ × G => γ (d.Χ a.1))
    S bad code θ η, hp.1, ?_⟩
  simpa only [S, hd.groupSource_mass hj keep hH width G hG, Nat.cast_mul, Nat.cast_ofNat] using hp.2

end
end Submission.Obl.k4_profile_adapted_degree_reduction
