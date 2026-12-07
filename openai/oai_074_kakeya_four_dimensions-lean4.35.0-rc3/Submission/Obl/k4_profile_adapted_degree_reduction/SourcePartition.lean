import Submission.Obl.k4_profile_adapted_degree_reduction.PreparedSources
import Submission.Lib.K4PotentialStripAtlas.OriginalStripStates

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4PotentialStripAtlas
open Submission.Lib.K4PotentialPlaneMenus

noncomputable section

/-- The original weighted mass of a family of measurable source subsets. -/
def AtlasData.sourceMass {W C : ℕ} (d : AtlasData W C) (ω : Fin W → ℝ)
    (ν : Fin W → Measure Ln) (E : Fin W → Set Ev) (γ : Fin C → Fin W)
    (U : Fin d.C₂ → Set Ev) : ENNReal :=
  ∑ b, ENNReal.ofReal (ω (γ (d.Χ b))) * originalLaw ν E (γ (d.Χ b)) (U b)

/-- Actual original states admitting a heavy velocity strip. -/
def AtlasData.narrowCells {W C : ℕ} (d : AtlasData W C)
    (ν : Fin W → Measure Ln) (E : Fin W → Set Ev)
    (T : ℕ → ℕ) (j : Fin C → ℕ) (γ : Fin C → Fin W) (B : Fin W → ℝ)
    (aL baseMesh stripWidth : ℝ) (stripShare : ENNReal)
    (U : Fin d.C₂ → Set Ev) (b : Fin d.C₂) : Set (Fin 3 → ℤ) :=
  originalNarrowStates (originalLaw ν E (γ (d.Χ b)))
    (d.nativeCell T j γ B aL baseMesh b) (U b)
    (fun p => CoarsePlaneAssignments.nativeVelocity (d.frameOf T j b) p.1)
    stripWidth stripShare

/-- Narrow incidences are defined using the unchanged original source law. -/
def AtlasData.narrowEvents {W C : ℕ} (d : AtlasData W C)
    (ν : Fin W → Measure Ln) (E : Fin W → Set Ev)
    (T : ℕ → ℕ) (j : Fin C → ℕ) (γ : Fin C → Fin W) (B : Fin W → ℝ)
    (aL baseMesh stripWidth : ℝ) (stripShare : ENNReal)
    (U : Fin d.C₂ → Set Ev) (b : Fin d.C₂) : Set Ev :=
  U b ∩ (d.nativeCell T j γ B aL baseMesh b) ⁻¹'
    d.narrowCells ν E T j γ B aL baseMesh stripWidth stripShare U b

/-- The complementary incidences have the original strip ceiling in each cell. -/
def AtlasData.broadEvents {W C : ℕ} (d : AtlasData W C)
    (ν : Fin W → Measure Ln) (E : Fin W → Set Ev)
    (T : ℕ → ℕ) (j : Fin C → ℕ) (γ : Fin C → Fin W) (B : Fin W → ℝ)
    (aL baseMesh stripWidth : ℝ) (stripShare : ENNReal)
    (U : Fin d.C₂ → Set Ev) (b : Fin d.C₂) : Set Ev :=
  U b \ (d.nativeCell T j γ B aL baseMesh b) ⁻¹'
    d.narrowCells ν E T j γ B aL baseMesh stripWidth stripShare U b

variable {W C : ℕ} (d : AtlasData W C) (ω : Fin W → ℝ)
    (ν : Fin W → Measure Ln) (E : Fin W → Set Ev)
    (T : ℕ → ℕ) (j : Fin C → ℕ) (γ : Fin C → Fin W) (B : Fin W → ℝ)
    (aL baseMesh stripWidth : ℝ) (stripShare : ENNReal)
    (U : Fin d.C₂ → Set Ev)

/-- Arbitrary countable native-cell selections remain measurable. -/
theorem AtlasData.native_narrow_preimage_measurable (b : Fin d.C₂) :
    MeasurableSet ((d.nativeCell T j γ B aL baseMesh b) ⁻¹'
      d.narrowCells ν E T j γ B aL baseMesh stripWidth stripShare U b) :=
  (Set.to_countable _).measurableSet.preimage (d.nativeCell_measurable T j γ B aL baseMesh b)

/-- Narrow and broad cells partition all original mass exactly. -/
theorem AtlasData.sourceMass_narrow_add_broad :
    d.sourceMass ω ν E γ (d.narrowEvents ν E T j γ B aL baseMesh stripWidth stripShare U) +
      d.sourceMass ω ν E γ (d.broadEvents ν E T j γ B aL baseMesh stripWidth stripShare U) =
        d.sourceMass ω ν E γ U := by
  unfold AtlasData.sourceMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [← mul_add]
  congr 1
  exact measure_inter_add_sdiff _ (d.native_narrow_preimage_measurable ν E T j γ B
    aL baseMesh stripWidth stripShare U b)

/-- At least half the original retained mass is on narrow or on broad states. -/
theorem AtlasData.narrow_mass_or_broad_mass {density : ℝ} (hdensity : 0 ≤ density)
    (hfloor : ENNReal.ofReal density ≤ d.sourceMass ω ν E γ U) :
    ENNReal.ofReal (density / 2) ≤
      d.sourceMass ω ν E γ (d.narrowEvents ν E T j γ B aL baseMesh stripWidth stripShare U) ∨
    ENNReal.ofReal (density / 2) ≤
      d.sourceMass ω ν E γ (d.broadEvents ν E T j γ B aL baseMesh stripWidth stripShare U) := by
  have hsum := d.sourceMass_narrow_add_broad ω ν E T j γ B aL baseMesh stripWidth stripShare U
  by_cases hn : ENNReal.ofReal (density / 2) ≤
      d.sourceMass ω ν E γ (d.narrowEvents ν E T j γ B aL baseMesh stripWidth stripShare U)
  · exact Or.inl hn
  · right
    by_contra hb
    have hlt := ENNReal.add_lt_add (lt_of_not_ge hn) (lt_of_not_ge hb)
    have heq : ENNReal.ofReal (density / 2) + ENNReal.ofReal (density / 2) =
        ENNReal.ofReal density := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    rw [hsum, heq] at hlt
    exact (not_lt_of_ge hfloor) hlt

/-- Source inclusion preserves the original weighted mass. -/
theorem AtlasData.sourceMass_mono {V : Fin d.C₂ → Set Ev} (hUV : ∀ b, U b ⊆ V b) :
    d.sourceMass ω ν E γ U ≤ d.sourceMass ω ν E γ V := by
  apply Finset.sum_le_sum
  intro b _
  exact mul_le_mul' le_rfl (measure_mono (hUV b))

end
end Submission.Obl.k4_profile_adapted_degree_reduction
