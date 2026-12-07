import Submission.Obl.k4_profile_adapted_degree_reduction.SourceMass

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory Filter

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- Native source preparation permits any measurable original exceptional
set, including simultaneous pure-density cuts on a finite fixed depth grid. -/
theorem AtlasData.Valid.prepare_original_avoiding
    [∀ w, IsFiniteMeasure (originalLaw ν E w)]
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (keep : Fin d.C₂ → Prop) (hH : ∀ w, MeasurableSet (H w))
    (bad : Fin W → Set Ev) (hbad : ∀ w, MeasurableSet (bad w))
    (baseMesh : ℝ) (θ η : ENNReal) :
    ∃ U : Fin d.C₂ → Set Ev,
      (∀ b, MeasurableSet (U b) ∧ U b ⊆ d.selectedEvents keep γ H b ∧
        ∀ p ∈ U b,
          θ ≤ Submission.Lib.K4AngularCharge.labelShare
            (originalLaw ν E (γ (d.Χ b))) (obs (B (γ (d.Χ b))) (δ Nk L))
            (d.selectedEvents keep γ H b) p ∧ p ∉ bad (γ (d.Χ b)) ∧
          originalLaw ν E (γ (d.Χ b))
            (d.selectedEvents keep γ H b ∩ (d.nativeCell T j γ B (δ Nk L) baseMesh b) ⁻¹'
              {d.nativeCell T j γ B (δ Nk L) baseMesh b p}) ≠ 0 ∧
          η * originalLaw ν E (γ (d.Χ b))
            (d.selectedEvents keep γ H b ∩ (d.nativeCell T j γ B (δ Nk L) baseMesh b) ⁻¹'
              {d.nativeCell T j γ B (δ Nk L) baseMesh b p}) ≤
            originalLaw ν E (γ (d.Χ b))
              (U b ∩ (d.nativeCell T j γ B (δ Nk L) baseMesh b) ⁻¹'
                {d.nativeCell T j γ B (δ Nk L) baseMesh b p})) ∧
      (d.mask keep).mass ω ν γ H ≤
        (∑ b, ENNReal.ofReal (ω (γ (d.Χ b))) * originalLaw ν E (γ (d.Χ b)) (U b)) +
        (⌈Nk ^ α⌉₊ : ENNReal) * θ *
          (∑ w, ENNReal.ofReal (ω w) * originalLaw ν E w univ) +
        (⌈Nk ^ α⌉₊ : ENNReal) *
          (∑ w, ENNReal.ofReal (ω w) * originalLaw ν E w (bad w)) +
        η * (d.mask keep).mass ω ν γ H := by
  classical
  have hknown (b : Fin d.C₂) (p : Ev) (hp : p ∈ d.selectedEvents keep γ H b) :
      b ∈ d.lst₂ (γ (d.Χ b)) (obs (B (γ (d.Χ b))) (δ Nk L) p) :=
    (hd.2.2.2.2.2.2.2.2.1 b).2.1.2.2.2.2.2.2.2.2.2.2.2 p hp.2.1
  have hcard (w : Fin W) (o : Ob) : (d.lst₂ w o).card ≤ ⌈Nk ^ α⌉₊ := by
    exact_mod_cast (hd.2.2.2.2.2.2.2.1 w o).trans (Nat.le_ceil (Nk ^ α))
  let U := Submission.Lib.K4PotentialGroupSources.preparedSource (originalLaw ν E)
    (fun w => obs (B w) (δ Nk L)) (fun b => γ (d.Χ b)) (d.selectedEvents keep γ H)
    bad (d.nativeCell T j γ B (δ Nk L) baseMesh) θ η
  have hp := Submission.Lib.K4PotentialGroupSources.listed_state_source_preparation
    (originalLaw ν E) (fun w => ENNReal.ofReal (ω w)) (fun w => obs (B w) (δ Nk L))
    (fun w => Submission.Lib.K4AngularCharge.measurable_gobs _ _) (fun b => γ (d.Χ b))
    (d.selectedEvents keep γ H) (hd.selectedEvents_measurable keep hH) d.lst₂ hknown
    ⌈Nk ^ α⌉₊ hcard bad hbad (d.nativeCell T j γ B (δ Nk L) baseMesh)
    (d.nativeCell_measurable T j γ B (δ Nk L) baseMesh) θ η
  exact ⟨U, hp.1, by simpa only [hd.selectedEvents_mass keep hH] using hp.2⟩

/-- One explicit power margin pays arbitrary simultaneous original cuts
before any atlas, path, or native cell mesh is selected. -/
theorem AtlasData.Valid.prepared_original_floor
    [∀ w, IsFiniteMeasure (originalLaw ν E w)]
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (keep : Fin d.C₂ → Prop) (hH : ∀ w, MeasurableSet (H w))
    (bad : Fin W → Set Ev) (hbad : ∀ w, MeasurableSet (bad w))
    (baseMesh : ℝ) {c : ℝ} (hN : 1 ≤ Nk) (hα : 0 ≤ α) (hc : 10 * α ≤ c)
    (hκ : 0 < κ) (hκcap : κ ≤ Nk^α) (hlarge : 512 ≤ Nk^(7*α))
    (htotal : ∑ w, ENNReal.ofReal (ω w) * originalLaw ν E w univ ≤ 1)
    (hbadmass : ∑ w, ENNReal.ofReal (ω w) * originalLaw ν E w (bad w) ≤
      2 * ENNReal.ofReal (Nk^(-c)))
    (hmass : ENNReal.ofReal (Nk^(-α) * κ⁻¹ / 32) ≤ (d.mask keep).mass ω ν γ H) :
    ∃ U : Fin d.C₂ → Set Ev,
      (∀ b, MeasurableSet (U b) ∧ U b ⊆ d.selectedEvents keep γ H b ∧
        ∀ p ∈ U b,
          ENNReal.ofReal (Nk^(-10*α)) ≤ Submission.Lib.K4AngularCharge.labelShare
            (originalLaw ν E (γ (d.Χ b))) (obs (B (γ (d.Χ b))) (δ Nk L))
            (d.selectedEvents keep γ H b) p ∧ p ∉ bad (γ (d.Χ b)) ∧
          originalLaw ν E (γ (d.Χ b))
            (d.selectedEvents keep γ H b ∩ (d.nativeCell T j γ B (δ Nk L) baseMesh b) ⁻¹'
              {d.nativeCell T j γ B (δ Nk L) baseMesh b p}) ≠ 0 ∧
          ENNReal.ofReal (Nk^(-10*α)) * originalLaw ν E (γ (d.Χ b))
            (d.selectedEvents keep γ H b ∩ (d.nativeCell T j γ B (δ Nk L) baseMesh b) ⁻¹'
              {d.nativeCell T j γ B (δ Nk L) baseMesh b p}) ≤
            originalLaw ν E (γ (d.Χ b))
              (U b ∩ (d.nativeCell T j γ B (δ Nk L) baseMesh b) ⁻¹'
                {d.nativeCell T j γ B (δ Nk L) baseMesh b p})) ∧
      ENNReal.ofReal (Nk^(-α) * κ⁻¹ / 64) ≤
        ∑ b, ENNReal.ofReal (ω (γ (d.Χ b))) * originalLaw ν E (γ (d.Χ b)) (U b) := by
  obtain ⟨U, hU, hcover⟩ := hd.prepare_original_avoiding keep hH bad hbad baseMesh
    (ENNReal.ofReal (Nk^(-10*α))) (ENNReal.ofReal (Nk^(-10*α)))
  refine ⟨U, hU, ?_⟩
  have hM : (d.mask keep).mass ω ν γ H ≤ (⌈Nk^α⌉₊ : ENNReal) := by
    exact (hd.mask_mass_le_original keep hH).trans
      (by simpa only [mul_one] using mul_le_mul' (le_refl (⌈Nk^α⌉₊ : ENNReal)) htotal)
  have hbudget := preparation_power_budget hN hα hc hκ hκcap hlarge
  have hh := retain_original_prepared_mass (by positivity) hmass hM htotal hbadmass hcover
    (by convert hbudget using 1 <;> congr 1 <;> ring)
  convert hh using 1 <;> congr 1 <;> ring

end
end Submission.Obl.k4_profile_adapted_degree_reduction
