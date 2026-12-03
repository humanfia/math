import Submission.Obl.k4_profile_adapted_degree_reduction.SourceMass

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory Set Filter

noncomputable section

/-- The preparation conditions on unchanged original laws, independent of the
number of native cells and of any later geometric selection. -/
def AtlasData.Prepared {W C : ℕ} (d : AtlasData W C)
    (ν : Fin W → Measure Ln) (E : Fin W → Set Ev)
    [∀ w, IsFiniteMeasure (originalLaw ν E w)]
    (B : Fin W → ℝ) (T : ℕ → ℕ) (j : Fin C → ℕ) (γ : Fin C → Fin W)
    (H : Fin W → Set Ev) (keep : Fin d.C₂ → Prop)
    (g : Fin W → Ob → ENNReal) (G : Fin W → (Ob × (Fin 2 → ℤ)) → ENNReal)
    (aL velocityMesh baseMesh : ℝ) (θ η aG ag : ENNReal)
    (U : Fin d.C₂ → Set Ev) : Prop :=
  (∀ b, MeasurableSet (U b) ∧ U b ⊆ d.selectedEvents keep γ H b ∧
    ∀ p ∈ U b,
      θ ≤ Submission.Lib.K4AngularCharge.labelShare
        (originalLaw ν E (γ (d.Χ b))) (obs (B (γ (d.Χ b))) aL)
        (d.selectedEvents keep γ H b) p ∧
      G (γ (d.Χ b)) (obs (B (γ (d.Χ b))) aL p, fun a => ⌊v p.1 a / velocityMesh⌋) ≤ aG ∧
      ag ≤ g (γ (d.Χ b)) (obs (B (γ (d.Χ b))) aL p)) ∧
  (∀ b p, p ∈ U b →
    originalLaw ν E (γ (d.Χ b))
      (d.selectedEvents keep γ H b ∩ (d.nativeCell T j γ B aL baseMesh b) ⁻¹'
        {d.nativeCell T j γ B aL baseMesh b p}) ≠ 0 ∧
    η * originalLaw ν E (γ (d.Χ b))
      (d.selectedEvents keep γ H b ∩ (d.nativeCell T j γ B aL baseMesh b) ⁻¹'
        {d.nativeCell T j γ B aL baseMesh b p}) ≤
      originalLaw ν E (γ (d.Χ b))
        (U b ∩ (d.nativeCell T j γ B aL baseMesh b) ⁻¹'
          {d.nativeCell T j γ B aL baseMesh b p}))

/-- Simultaneous original preparation of every selected atlas, uniformly in
its format and in the future native base mesh. -/
def OriginalPreparationAt (Nk L fL S u ζ α : ℝ) (W : ℕ) (ω : Fin W → ℝ)
    (ν : Fin W → Measure Ln) (E : Fin W → Set Ev)
    [∀ w, IsFiniteMeasure (originalLaw ν E w)] (B : Fin W → ℝ)
    (g : Fin W → Ob → ENNReal) (G : Fin W → (Ob × (Fin 2 → ℤ)) → ENNReal) : Prop :=
  ∀ (m : ℕ) (s r : ℕ → ℝ) (T : ℕ → ℕ) (nw : ℕ → ℝ) (gain κ : ℝ)
    (Mf Df q : ℕ) (e : ℝ) (C : ℕ) (lev : Fin C → ℕ) (γ : Fin C → Fin W)
    (j : Fin C → ℕ) (R : Fin C → Po) (A : Fin C → Set Ln) (F : Fin C → Set Ev)
    (H : Fin W → Set Ev) (d : AtlasData W C),
    d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H →
    (∀ w, MeasurableSet (H w)) → 0 < κ → κ ≤ Nk ^ α →
    ∀ keep : Fin d.C₂ → Prop,
      ENNReal.ofReal (Nk ^ (-α) * κ⁻¹ / 32) ≤ (d.mask keep).mass ω ν γ H →
      ∀ baseMesh : ℝ, ∃ U : Fin d.C₂ → Set Ev,
        d.Prepared ν E B T j γ H keep g G (δ Nk L) (δ Nk u) baseMesh
          (ENNReal.ofReal (Nk ^ (-10 * α))) (ENNReal.ofReal (Nk ^ (-10 * α)))
          (ENNReal.ofReal (Nk ^ (-fL - S * u + ζ))) (ENNReal.ofReal (Nk ^ (-fL - ζ))) U ∧
        ENNReal.ofReal (Nk ^ (-α) * κ⁻¹ / 64) ≤
          ∑ b, ENNReal.ofReal (ω (γ (d.Χ b))) * originalLaw ν E (γ (d.Χ b)) (U b)

set_option maxHeartbeats 800000 in
/-- Raw pb supplies this preparation at one positive input slack before the
path, the atlas, the residual, or the native state mesh is chosen. -/
theorem problem_eventually_original_preparation
    {N K : ℕ → ℝ} {L d S η : ℝ} {W : ℕ → ℕ}
    {ω : (k : ℕ) → Fin (W k) → ℝ}
    {ν : (k : ℕ) → Fin (W k) → Measure Ln} {E : (k : ℕ) → Fin (W k) → Set Ev}
    {P : (k : ℕ) → Fin (W k) → Po} {B : (k : ℕ) → Fin (W k) → ℝ}
    {f : ℝ → ℝ} {g : (k : ℕ) → Fin (W k) → ℝ → Ob → ENNReal}
    {G : (k : ℕ) → Fin (W k) → ℝ → (Ob × (Fin 2 → ℤ)) → ENNReal}
    (hp : pb N K L d S η W ω ν E P B f g G)
    {u ζ : ℝ} (hu : 0 < u) (hu' : u ≤ η * L) (hζ : 0 < ζ) :
    ∃ c : ℝ, 0 < c ∧ ∀ α : ℝ, 0 < α → 10 * α ≤ c → ∀ᶠ k in atTop,
      letI : ∀ w, IsFiniteMeasure (originalLaw (ν k) (E k) w) :=
        problem_original_law_finite hp k
      OriginalPreparationAt (N k) L (f L) S u ζ α (W k) (ω k) (ν k) (E k) (B k)
        (fun w => g k w L) (fun w => G k w u) := by
  obtain ⟨c, hc, hbad⟩ := problem_eventually_density_angle_cut hp hu hu' hζ
  refine ⟨c, hc, ?_⟩
  intro α hα hαc
  filter_upwards [hbad, eventually_preparation_margin hp.2.1 hα] with k hkbad hklarge
  have : ∀ w, IsFiniteMeasure (originalLaw (ν k) (E k) w) := problem_original_law_finite hp k
  have hg : ∀ w, Measurable (g k w L) := fun w =>
    (hp.2.2.2.2.2.2.2.2.2.1 k w L hp.2.2.2.1.le le_rfl).1
  have hG : ∀ w, Measurable (G k w u) := fun w =>
    (hp.2.2.2.2.2.2.2.2.2.2.1 k w u hu hu').1
  intro m s r T nw gain κ Mf Df q e C lev γ j R A F H data hd hH hκ hκcap keep hmass baseMesh
  let θ := ENNReal.ofReal (N k ^ (-10 * α))
  let aG := ENNReal.ofReal (N k ^ (-f L - S * u + ζ))
  let ag := ENNReal.ofReal (N k ^ (-f L - ζ))
  obtain ⟨U, hU, hstate, hcover⟩ := hd.prepare_original_sources keep hH
    (fun w => g k w L) (fun w => G k w u) hg hG (δ (N k) u) baseMesh θ θ aG ag
  refine ⟨U, ⟨hU, hstate⟩, ?_⟩
  have htotal := problem_original_mass_le_one hp k
  have hM : (data.mask keep).mass (ω k) (ν k) γ H ≤ (⌈N k ^ α⌉₊ : ENNReal) := by
    calc
      _ ≤ (⌈N k ^ α⌉₊ : ENNReal) *
          ∑ w, ENNReal.ofReal (ω k w) * originalLaw (ν k) (E k) w univ :=
        hd.mask_mass_le_original keep hH
      _ ≤ (⌈N k ^ α⌉₊ : ENNReal) * 1 := mul_le_mul' le_rfl htotal
      _ = _ := mul_one _
  have hN : 1 ≤ N k := by linarith [hp.1 k]
  have hbudget := preparation_power_budget hN
    hα.le hαc hκ hκcap hklarge
  have hfloor := retain_original_prepared_mass
    (M := (data.mask keep).mass (ω k) (ν k) γ H)
    (V := ∑ b, ENNReal.ofReal (ω k (γ (data.Χ b))) * originalLaw (ν k) (E k) (γ (data.Χ b)) (U b))
    (a := N k ^ (-α) * κ⁻¹ / 32)
    (by positivity) hmass hM htotal hkbad hcover
    (by convert hbudget using 1 <;> congr 1 <;> ring)
  convert hfloor using 1 <;> congr 1 <;> ring

end
end Submission.Obl.k4_profile_adapted_degree_reduction
