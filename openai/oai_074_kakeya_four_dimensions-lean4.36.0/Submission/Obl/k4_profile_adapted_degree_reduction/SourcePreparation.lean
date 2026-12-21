import Submission.Obl.k4_profile_adapted_degree_reduction.NativeAtlas
import Submission.Obl.k4_profile_adapted_degree_reduction.AtlasSelection
import Submission.Lib.K4PotentialGroupSources.ListedStatePreparation
import Submission.Lib.K4AngularCharge.XAngularCharge

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory Set

noncomputable section

/-- The original law; all source cuts below are measured under this restriction. -/
def originalLaw {W : ℕ} (ν : Fin W → Measure Ln) (E : Fin W → Set Ev)
    (w : Fin W) : Measure Ev := ((ν w).prod volume).restrict (E w)

/-- Select labels and the given residual while keeping the original law. -/
def AtlasData.selectedEvents {W C : ℕ} (d : AtlasData W C)
    (keep : Fin d.C₂ → Prop) (γ : Fin C → Fin W) (H : Fin W → Set Ev)
    (b : Fin d.C₂) : Set Ev := {p | keep b ∧ p ∈ d.F₂ b ∩ H (γ (d.Χ b))}

/-- Native base states are read from the exact original terminal observation. -/
def AtlasData.nativeCell {W C : ℕ} (d : AtlasData W C)
    (T : ℕ → ℕ) (j : Fin C → ℕ) (γ : Fin C → Fin W) (B : Fin W → ℝ)
    (aL mesh : ℝ) (b : Fin d.C₂) (p : Ev) : Fin 3 → ℤ :=
  Submission.Lib.K4PotentialStripAtlas.NativeBaseCells.obsCode (d.frameOf T j b) mesh
    (obs (B (γ (d.Χ b))) aL p)

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

theorem AtlasData.Valid.selectedEvents_measurable
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (keep : Fin d.C₂ → Prop) (hH : ∀ w, MeasurableSet (H w)) (b : Fin d.C₂) :
    MeasurableSet (d.selectedEvents keep γ H b) := by
  classical
  by_cases hb : keep b
  · convert ((hd.2.2.2.2.2.2.2.2.1 b).2.1.2.2.2.2.2.2.2.1).inter (hH (γ (d.Χ b))) using 1
    ext p
    simp only [AtlasData.selectedEvents, mem_ofPred_eq, hb, true_and]
  · simp only [AtlasData.selectedEvents, hb, false_and, ofPred_false, MeasurableSet.empty]

theorem AtlasData.Valid.selectedEvents_subset
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (keep : Fin d.C₂ → Prop) (b : Fin d.C₂) :
    d.selectedEvents keep γ H b ⊆ E (γ (d.Χ b)) := by
  intro p hp
  exact ((hd.2.2.2.2.2.2.2.2.1 b).2.1.2.2.2.2.2.2.2.2.2.2.1 p hp.2.1).1

theorem AtlasData.Valid.selectedEvents_mass
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (keep : Fin d.C₂ → Prop) (hH : ∀ w, MeasurableSet (H w)) :
    (∑ b, ENNReal.ofReal (ω (γ (d.Χ b))) *
      originalLaw ν E (γ (d.Χ b)) (d.selectedEvents keep γ H b)) =
        (d.mask keep).mass ω ν γ H := by
  classical
  rw [AtlasData.mass_mask]
  apply Finset.sum_congr rfl
  intro b _
  rw [originalLaw, Measure.restrict_apply (hd.selectedEvents_measurable keep hH b),
    inter_eq_left.mpr (hd.selectedEvents_subset keep b)]
  by_cases hb : keep b
  · simp only [hb, ite_true]
    congr 2
    ext p
    simp only [AtlasData.selectedEvents, mem_ofPred_eq, hb, true_and]
  · simp only [AtlasData.selectedEvents, hb, false_and, ofPred_false, measure_empty,
      mul_zero, ite_false]

theorem AtlasData.nativeCell_measurable {W C : ℕ} (d : AtlasData W C)
    (T : ℕ → ℕ) (j : Fin C → ℕ) (γ : Fin C → Fin W) (B : Fin W → ℝ)
    (aL mesh : ℝ) (b : Fin d.C₂) :
    Measurable (d.nativeCell T j γ B aL mesh b) :=
  (Submission.Lib.K4PotentialStripAtlas.NativeBaseCells.measurable_obsCode _ _).comp
    (Submission.Lib.K4AngularCharge.measurable_gobs _ _)

/-- The actual selected atlas yields measurable, positive, retained original
base cells with a single share cutoff and the original density/angle cuts. -/
theorem AtlasData.Valid.prepare_original_sources
    [∀ w, IsFiniteMeasure (originalLaw ν E w)]
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (keep : Fin d.C₂ → Prop) (hH : ∀ w, MeasurableSet (H w))
    (g : Fin W → Ob → ENNReal) (G : Fin W → (Ob × (Fin 2 → ℤ)) → ENNReal)
    (hg : ∀ w, Measurable (g w)) (hG : ∀ w, Measurable (G w))
    (velocityMesh baseMesh : ℝ) (θ η densityCeiling densityFloor : ENNReal) :
    let O := fun w => obs (B w) (δ Nk L)
    let cell := fun b => d.nativeCell T j γ B (δ Nk L) baseMesh b
    let bad := fun w => {p : Ev |
      densityCeiling < G w (O w p, fun a => ⌊v p.1 a / velocityMesh⌋) ∨
        g w (O w p) < densityFloor}
    ∃ U : Fin d.C₂ → Set Ev,
      (∀ b, MeasurableSet (U b) ∧ U b ⊆ d.selectedEvents keep γ H b ∧
        ∀ p ∈ U b,
          θ ≤ Submission.Lib.K4AngularCharge.labelShare
            (originalLaw ν E (γ (d.Χ b))) (O (γ (d.Χ b)))
            (d.selectedEvents keep γ H b) p ∧
          G (γ (d.Χ b)) (O (γ (d.Χ b)) p, fun a => ⌊v p.1 a / velocityMesh⌋) ≤
            densityCeiling ∧ densityFloor ≤ g (γ (d.Χ b)) (O (γ (d.Χ b)) p)) ∧
      (∀ b p, p ∈ U b →
        originalLaw ν E (γ (d.Χ b))
          (d.selectedEvents keep γ H b ∩ (cell b) ⁻¹' {cell b p}) ≠ 0 ∧
        η * originalLaw ν E (γ (d.Χ b))
          (d.selectedEvents keep γ H b ∩ (cell b) ⁻¹' {cell b p}) ≤
          originalLaw ν E (γ (d.Χ b)) (U b ∩ (cell b) ⁻¹' {cell b p})) ∧
      (d.mask keep).mass ω ν γ H ≤
        (∑ b, ENNReal.ofReal (ω (γ (d.Χ b))) * originalLaw ν E (γ (d.Χ b)) (U b)) +
        (⌈Nk ^ α⌉₊ : ENNReal) * θ *
          (∑ w, ENNReal.ofReal (ω w) * originalLaw ν E w univ) +
        (⌈Nk ^ α⌉₊ : ENNReal) *
          (∑ w, ENNReal.ofReal (ω w) * originalLaw ν E w (bad w)) +
        η * (d.mask keep).mass ω ν γ H := by
  classical
  dsimp only
  let O := fun w => obs (B w) (δ Nk L)
  let cell := fun b => d.nativeCell T j γ B (δ Nk L) baseMesh b
  let bad := fun w => {p : Ev |
    densityCeiling < G w (O w p, fun a => ⌊v p.1 a / velocityMesh⌋) ∨
      g w (O w p) < densityFloor}
  have hO (w : Fin W) : Measurable (O w) :=
    Submission.Lib.K4AngularCharge.measurable_gobs _ _
  have hbad (w : Fin W) : MeasurableSet (bad w) := by
    dsimp only [bad, Set.ofPred_or]
    apply MeasurableSet.union
    · exact measurableSet_lt measurable_const
        ((hG w).comp ((hO w).prodMk (Submission.Lib.K4AngularCharge.measurable_gcell _)))
    · exact measurableSet_lt ((hg w).comp (hO w)) measurable_const
  have hknown (b : Fin d.C₂) (p : Ev) (hp : p ∈ d.selectedEvents keep γ H b) :
      b ∈ d.lst₂ (γ (d.Χ b)) (O (γ (d.Χ b)) p) :=
    (hd.2.2.2.2.2.2.2.2.1 b).2.1.2.2.2.2.2.2.2.2.2.2.2 p hp.2.1
  have hcard (w : Fin W) (o : Ob) : (d.lst₂ w o).card ≤ ⌈Nk ^ α⌉₊ := by
    exact_mod_cast (hd.2.2.2.2.2.2.2.1 w o).trans (Nat.le_ceil (Nk ^ α))
  let U := Submission.Lib.K4PotentialGroupSources.preparedSource (originalLaw ν E) O
    (fun b => γ (d.Χ b)) (d.selectedEvents keep γ H) bad cell θ η
  have hprep := Submission.Lib.K4PotentialGroupSources.listed_state_source_preparation
    (originalLaw ν E) (fun w => ENNReal.ofReal (ω w)) O hO (fun b => γ (d.Χ b))
    (d.selectedEvents keep γ H) (hd.selectedEvents_measurable keep hH) d.lst₂ hknown
    ⌈Nk ^ α⌉₊ hcard bad hbad cell (d.nativeCell_measurable T j γ B (δ Nk L) baseMesh) θ η
  refine ⟨U, ?_, ?_, ?_⟩
  · intro b
    refine ⟨(hprep.1 b).1, (hprep.1 b).2.1, ?_⟩
    intro p hp
    have hf := (hprep.1 b).2.2 p hp
    exact ⟨hf.1, le_of_not_gt (not_or.mp hf.2.1).1,
      le_of_not_gt (not_or.mp hf.2.1).2⟩
  · intro b p hp
    exact (hprep.1 b).2.2 p hp |>.2.2
  · simpa only [hd.selectedEvents_mass keep hH] using hprep.2

end
end Submission.Obl.k4_profile_adapted_degree_reduction
