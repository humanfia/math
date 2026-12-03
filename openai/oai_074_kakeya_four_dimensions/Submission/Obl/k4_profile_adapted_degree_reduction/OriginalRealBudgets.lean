import Submission.Obl.k4_profile_adapted_degree_reduction.SourceMass
import Submission.Obl.k4_profile_adapted_degree_reduction.GroupSourcePartition

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- The real census budget is the SAME original weighted incidence mass,
with the actual terminal list multiplicity. -/
theorem AtlasData.Valid.original_real_source_budget
    [∀ w, IsFiniteMeasure (originalLaw ν E w)]
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hHm : ∀ w, MeasurableSet (H w))
    (htotal : ∑ w, ENNReal.ofReal (ω w)*originalLaw ν E w univ ≤ 1) :
    (∑ a, (ENNReal.ofReal (ω (γ (d.Χ a)))).toReal*
      (originalLaw ν E (γ (d.Χ a))).real (d.F₂ a ∩ H (γ (d.Χ a)))) ≤ (⌈Nk^α⌉₊ : ℝ) := by
  classical
  have hbound : (∑ a, ENNReal.ofReal (ω (γ (d.Χ a)))*
      originalLaw ν E (γ (d.Χ a)) (d.F₂ a ∩ H (γ (d.Χ a)))) ≤ (⌈Nk^α⌉₊ : ENNReal) := by
    calc
      _ = (d.mask (fun _ => True)).mass ω ν γ H := by
        simpa only [AtlasData.selectedEvents,true_and,Set.setOf_mem_eq] using hd.selectedEvents_mass (fun _ => True) hHm
      _ ≤ (⌈Nk^α⌉₊ : ENNReal)*(∑ w, ENNReal.ofReal (ω w)*originalLaw ν E w univ) :=
        hd.mask_mass_le_original (fun _ => True) hHm
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul' (le_refl (⌈Nk^α⌉₊ : ENNReal)) htotal
  have hterm a : ENNReal.ofReal (ω (γ (d.Χ a)))*
      originalLaw ν E (γ (d.Χ a)) (d.F₂ a ∩ H (γ (d.Χ a))) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hh := (ENNReal.toReal_le_toReal (ENNReal.sum_ne_top.mpr (fun a _ => hterm a))
    (by finiteness)).mpr hbound
  simpa only [ENNReal.toReal_sum (fun a _ => hterm a),ENNReal.toReal_mul,
    ENNReal.toReal_natCast,Measure.real] using hh

/-- The real group census reads the actual efficient family's entire
weighted mass; no replacement law or prior is introduced. -/
theorem AtlasData.groupMass_toReal {W C : ℕ} (d : AtlasData W C)
    (ω : Fin W → ℝ) (ν : Fin W → Measure Ln) (E : Fin W → Set Ev)
    [∀ w, IsFiniteMeasure (originalLaw ν E w)]
    (γ : Fin C → Fin W) (G : Finset ℤ) (V : (Fin d.C₂ × G) → Set Ev) :
    (d.groupMass G ω ν E γ V).toReal = ∑ a,
      (ENNReal.ofReal (ω (γ (d.Χ a)))).toReal*∑ g : G,
        (originalLaw ν E (γ (d.Χ a))).real (V (a,g)) := by
  classical
  unfold AtlasData.groupMass
  rw [ENNReal.toReal_sum (fun a _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  simp only [ENNReal.toReal_mul,Measure.real,Fintype.sum_prod_type,← Finset.mul_sum]


end
end Submission.Obl.k4_profile_adapted_degree_reduction
