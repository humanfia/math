import Submission.Obl.k4_profile_adapted_degree_reduction.BroadSourceJets
import Submission.Obl.k4_profile_adapted_degree_reduction.GroupSourcePartition

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory MvPolynomial
open Submission.Lib.K4PotentialStripAtlas
open Submission.Lib.K4PotentialPlaneMenus

noncomputable section

/-- Seven actual events of one original source, with their true native
cubic jets. The source can be one exact own-intercept group. -/
def AtlasData.SevenJetsAt {W C : ℕ} (d : AtlasData W C)
    (Nk α e : ℝ) (r : ℕ → ℝ) (T : ℕ → ℕ) (j : Fin C → ℕ)
    (γ : Fin C → Fin W) (B : Fin W → ℝ) (aL baseMesh stripWidth : ℝ)
    (q : ℕ) (hq : 2 ≤ q) (b : Fin d.C₂) (U : Set Ev) (p : Ev) : Prop :=
  ∃ event : Fin 7 → Ev,
    (∀ i, event i ∈ U ∧
      d.nativeCell T j γ B aL baseMesh b (event i) = d.nativeCell T j γ B aL baseMesh b p ∧
      (d.nativeDirection T j b (event i)) 0 = 1 ∧
      ‖d.nativeDirection T j b (event i)‖ ≤ 1 + 4 * Nk^α ∧
      (∀ a, |d.nativeBasePoint T j b (event i) a - d.nativeBasePoint T j b p a| ≤ baseMesh) ∧
      |iteratedFDeriv ℝ 3
        (fun x : P3 => eval (fun a => x a)
          (NormalizedPotentialTests.normPotential (d.frameOf T j b) (d.P₂ b)))
        (d.nativeBasePoint T j b (event i)) (fun _ => d.nativeDirection T j b (event i))| ≤
          pureJetConstant q hq 3 * d.originalFitError Nk r T α e) ∧
    (∀ i i' i'' : Fin 7, i ≠ i' → i ≠ i'' → i' ≠ i'' →
      stripWidth^2 ≤ |Matrix.det (Matrix.of fun a a' : Fin 3 =>
        (![d.nativeDirection T j b (event i), d.nativeDirection T j b (event i'),
          d.nativeDirection T j b (event i'')] a) a')|)

/-- Narrowness is tested separately inside each actual original intercept
group, before any group labels are forgotten. -/
def AtlasData.groupNarrowMask {W C : ℕ} (d : AtlasData W C) (G : Finset ℤ)
    (ν : Fin W → Measure Ln) (E : Fin W → Set Ev)
    (T : ℕ → ℕ) (j : Fin C → ℕ) (γ : Fin C → Fin W) (B : Fin W → ℝ)
    (aL baseMesh stripWidth : ℝ) (stripShare : ENNReal)
    (U : (Fin d.C₂ × G) → Set Ev) (a : Fin d.C₂ × G) : Set Ev :=
  (d.nativeCell T j γ B aL baseMesh a.1) ⁻¹'
    originalNarrowStates (originalLaw ν E (γ (d.Χ a.1)))
      (d.nativeCell T j γ B aL baseMesh a.1) (U a)
      (fun p => CoarsePlaneAssignments.nativeVelocity (d.frameOf T j a.1) p.1)
      stripWidth stripShare

theorem AtlasData.groupNarrowMask_measurable {W C : ℕ} (d : AtlasData W C) (G : Finset ℤ)
    (ν : Fin W → Measure Ln) (E : Fin W → Set Ev)
    (T : ℕ → ℕ) (j : Fin C → ℕ) (γ : Fin C → Fin W) (B : Fin W → ℝ)
    (aL baseMesh stripWidth : ℝ) (stripShare : ENNReal)
    (U : (Fin d.C₂ × G) → Set Ev) (a : Fin d.C₂ × G) :
    MeasurableSet (d.groupNarrowMask G ν E T j γ B aL baseMesh stripWidth stripShare U a) :=
  (Set.to_countable _).measurableSet.preimage (d.nativeCell_measurable T j γ B aL baseMesh a.1)

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- All broad group sources supply genuine seven-event tests in the SAME
own-intercept group. Only null cells are removed; original broad mass is exact. -/
theorem AtlasData.Valid.grouped_broad_sources
    [∀ w, IsFiniteMeasure (originalLaw ν E w)]
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hq : 2 ≤ q) (hN : 1 ≤ Nk) (hB : ∀ w, 0 ≤ B w) (hα : 0 ≤ α)
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i) (keep : Fin d.C₂ → Prop)
    (width : ℝ) (G : Finset ℤ) (U : (Fin d.C₂ × G) → Set Ev)
    (hUm : ∀ a, MeasurableSet (U a))
    (hUS : ∀ a, U a ⊆ d.groupSource T j R γ hj keep H width G a)
    {baseMesh stripWidth : ℝ} (hmesh : 0 < baseMesh) (hwidth : 0 < stripWidth)
    (stripShare : ENNReal) (hshare : 686 * stripShare < 1) :
    let mask := d.groupNarrowMask G ν E T j γ B (δ Nk L) baseMesh stripWidth stripShare U
    ∃ V : (Fin d.C₂ × G) → Set Ev,
      (∀ a, MeasurableSet (V a) ∧ V a ⊆ U a \ mask a ∧
        ∀ p ∈ V a, d.SevenJetsAt Nk α e r T j γ B (δ Nk L) baseMesh stripWidth q hq a.1 (U a) p) ∧
      d.sourceMass ω ν E γ (d.groupUnion G V) =
        d.groupMass G ω ν E γ (fun a => U a \ mask a) ∧
      (∀ b, MeasurableSet (d.groupUnion G V b) ∧
        d.groupUnion G V b ⊆ d.selectedEvents keep γ H b) := by
  classical
  dsimp only
  have hsource (a : Fin d.C₂ × G) := hd.original_broad_source_jets hq hN hB hα hj a.1
    (U a) (hUm a) (fun p hp => (hUS a hp).2.1) hmesh hwidth stripShare hshare
  choose V hVm hVU hVe hVjets using hsource
  have hVS (a) : V a ⊆ d.groupSource T j R γ hj keep H width G a :=
    fun p hp => hUS a (hVU a hp).1
  refine ⟨V, ?_, ?_, ?_⟩
  · intro a
    exact ⟨hVm a, hVU a, hVjets a⟩
  · rw [d.groupUnion_mass hj keep width G V hVm hVS]
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    have he := congrArg (fun μ : Measure Ev => μ univ) (hVe a)
    simpa only [Measure.restrict_apply_univ, AtlasData.groupNarrowMask] using he
  · intro b
    exact ⟨d.groupUnion_measurable G V hVm b,
      d.groupUnion_subset_selected hj keep width G V hVS b⟩

end
end Submission.Obl.k4_profile_adapted_degree_reduction
