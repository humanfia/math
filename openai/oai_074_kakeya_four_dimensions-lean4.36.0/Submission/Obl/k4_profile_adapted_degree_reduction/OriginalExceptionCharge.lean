import Submission.Obl.k4_profile_adapted_degree_reduction.AtlasSelection
import Submission.Lib.K4PotentialStripAtlas.OriginalFamilyOverlap

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory Set

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- The actual atlas terminal lists charge an original source exception only
once per listed chart. The bound uses the original incidence law restricted to E. -/
theorem AtlasData.Valid.original_exception_charge
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hH : ∀ w, MeasurableSet (H w)) (X : Fin W → Set Ev)
    (hX : ∀ w, MeasurableSet (X w)) :
    (∑ b, ENNReal.ofReal (ω (γ (d.Χ b))) * ((ν (γ (d.Χ b))).prod volume)
      ((d.F₂ b ∩ H (γ (d.Χ b))) ∩ X (γ (d.Χ b)))) ≤
    (⌈Nk ^ α⌉₊ : ENNReal) * ∑ w, ENNReal.ofReal (ω w) *
      (((ν w).prod volume).restrict (E w)) (X w) := by
  classical
  rcases hd with ⟨_, _, _, _, _, _, _, hlst, hcharts, _, _⟩
  let μ (w : Fin W) : Measure Ev := ((ν w).prod volume).restrict (E w)
  have hF (b : Fin d.C₂) : MeasurableSet (d.F₂ b) :=
    (hcharts b).2.1.2.2.2.2.2.2.2.1
  have hsup (b : Fin d.C₂) : d.F₂ b ⊆ E (γ (d.Χ b)) := by
    intro p hp
    exact ((hcharts b).2.1.2.2.2.2.2.2.2.2.2.2.1 p hp).1
  have hknown (b : Fin d.C₂) (p : Ev) (hp : p ∈ d.F₂ b ∩ H (γ (d.Χ b))) :
      b ∈ d.lst₂ (γ (d.Χ b)) (obs (B (γ (d.Χ b))) (δ Nk L) p) :=
    (hcharts b).2.1.2.2.2.2.2.2.2.2.2.2.2 p hp.1
  have hcard (w : Fin W) (o : Ob) : (d.lst₂ w o).card ≤ ⌈Nk ^ α⌉₊ := by
    exact_mod_cast (hlst w o).trans (Nat.le_ceil (Nk ^ α))
  have hov := Submission.Lib.K4PotentialStripAtlas.original_family_overlap
    μ (fun w => ENNReal.ofReal (ω w)) (fun w => obs (B w) (δ Nk L))
    (fun b => γ (d.Χ b)) (fun b => d.F₂ b ∩ H (γ (d.Χ b)))
    (fun b => (hF b).inter (hH _)) d.lst₂ hknown ⌈Nk ^ α⌉₊ hcard X hX
  have heq (b : Fin d.C₂) : μ (γ (d.Χ b))
        ((d.F₂ b ∩ H (γ (d.Χ b))) ∩ X (γ (d.Χ b))) =
      ((ν (γ (d.Χ b))).prod volume)
        ((d.F₂ b ∩ H (γ (d.Χ b))) ∩ X (γ (d.Χ b))) := by
    dsimp only [μ]
    rw [Measure.restrict_apply (((hF b).inter (hH _)).inter (hX _))]
    rw [inter_eq_left.mpr (show (d.F₂ b ∩ H (γ (d.Χ b))) ∩ X (γ (d.Χ b)) ⊆ E (γ (d.Χ b)) from fun p hp => hsup b hp.1.1)]
  simpa only [heq] using hov

/-- Deleting those exceptions preserves the original mass up to the same
world-wise budget. The retained sets here are sources, so need no sign format. -/
theorem AtlasData.Valid.mass_le_retained_add_exception
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hH : ∀ w, MeasurableSet (H w)) (X : Fin W → Set Ev)
    (hX : ∀ w, MeasurableSet (X w)) :
    d.mass ω ν γ H ≤
      (∑ b, ENNReal.ofReal (ω (γ (d.Χ b))) * ((ν (γ (d.Χ b))).prod volume)
        ((d.F₂ b ∩ H (γ (d.Χ b))) \ X (γ (d.Χ b)))) +
      (⌈Nk ^ α⌉₊ : ENNReal) * ∑ w, ENNReal.ofReal (ω w) *
        (((ν w).prod volume).restrict (E w)) (X w) := by
  have hm (b : Fin d.C₂) : ((ν (γ (d.Χ b))).prod volume) (d.F₂ b ∩ H (γ (d.Χ b))) ≤
      ((ν (γ (d.Χ b))).prod volume) ((d.F₂ b ∩ H (γ (d.Χ b))) \ X (γ (d.Χ b))) +
      ((ν (γ (d.Χ b))).prod volume) ((d.F₂ b ∩ H (γ (d.Χ b))) ∩ X (γ (d.Χ b))) := by
    apply (measure_mono (by intro p hp; by_cases hx : p ∈ X (γ (d.Χ b)); exact Or.inr ⟨hp, hx⟩; exact Or.inl ⟨hp, hx⟩)).trans
      (measure_union_le _ _)
  calc
    d.mass ω ν γ H ≤ ∑ b, ENNReal.ofReal (ω (γ (d.Χ b))) *
        (((ν (γ (d.Χ b))).prod volume) ((d.F₂ b ∩ H (γ (d.Χ b))) \ X (γ (d.Χ b))) +
          ((ν (γ (d.Χ b))).prod volume) ((d.F₂ b ∩ H (γ (d.Χ b))) ∩ X (γ (d.Χ b)))) :=
      Finset.sum_le_sum fun b _ => mul_le_mul' le_rfl (hm b)
    _ = _ := by simp only [mul_add, Finset.sum_add_distrib]
    _ ≤ _ := add_le_add le_rfl (hd.original_exception_charge hH X hX)

end
end Submission.Obl.k4_profile_adapted_degree_reduction
