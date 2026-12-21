import Submission.Obl.k4_profile_adapted_degree_reduction.BroadSourceJets
import Submission.Obl.k4_clean_cover_graph_atlas.OriginalCandidateCap
import Submission.Lib.K4NativeNormalProjection

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4PotentialPlaneMenus

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- The physical base marginal of an actual chart source has a ceiling from
one original observation density. The observation depth may be rounded to a
fixed grid; its precise cost is carried by the effective slack. -/
theorem AtlasData.Valid.original_source_base_cap
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 0 < Nk) (b : Fin d.C₂) (hB : 0 < B (γ (d.Χ b)))
    {a slack : ℝ} (ha : 0 < a) (hslack : Nk^α ≤ slack)
    (hfit : Nk^α * δ Nk (r d.i) ≤ slack * a)
    (g : Ob → ENNReal) (hg : Measurable g)
    (hmap : (originalLaw ν E (γ (d.Χ b))).map (obs (B (γ (d.Χ b))) a) =
      (volume.prod Measure.count).withDensity g)
    (U : Set Ev) (hUF : U ⊆ d.F₂ b) (M : ENNReal)
    (hcut : ∀ p ∈ U, g (obs (B (γ (d.Χ b))) a p) ≤ M) :
    ((originalLaw ν E (γ (d.Χ b))).restrict U).map
      Submission.Lib.K4NativeNormalProjection.physicalBase ≤
        (M * ENNReal.ofReal (16 * (1 + slack^2))) • volume := by
  have hκ : 0 < Nk^α := Real.rpow_pos_of_pos hN α
  have hs : 0 < slack := hκ.trans_le hslack
  have hchart := (hd.2.2.2.2.2.2.2.2.1 b).2.1
  obtain ⟨_, _, _, _, hRdeg, _, _, _, _, hAl, hFp, _⟩ := hchart
  have htest (p : Ev) (hp : p ∈ U) :
      |MvPolynomial.eval (x p.1 p.2) (R (d.Χ b))| ≤ slack * a ∧
      B (γ (d.Χ b)) / slack ≤
        |MvPolynomial.eval (x p.1 p.2) (MvPolynomial.pderiv (3 : Fin 4) (R (d.Χ b)))| := by
    have hf := hFp p (hUF hp)
    have hr := (hAl p.1 hf.2.1).2.2 p.2 hf.2.2.1
    exact ⟨hr.2.1.trans hfit,
      (div_le_div_of_nonneg_left hB.le hκ hslack).trans hf.2.2.2⟩
  apply Measure.le_iff.mpr
  intro Z hZ
  rw [Measure.map_apply Submission.Lib.K4NativeNormalProjection.measurable_physicalBase hZ,
    Measure.smul_apply, smul_eq_mul]
  have hh := Submission.Obl.k4_clean_cover_graph_atlas.original_candidate_base_ceiling
    (originalLaw ν E (γ (d.Χ b))) (R (d.Χ b)) hRdeg ha hB hs
    (Submission.Lib.K4AngularCharge.measurable_gobs _ _) g hg hmap U M hcut htest Z hZ
  exact hh

/-- The native base is exactly the observation base transformed by the real
current frame, independently of the original hidden-bin resolution. -/
theorem AtlasData.nativeBasePoint_eq_observed {W C : ℕ} (d : AtlasData W C)
    (T : ℕ → ℕ) (j : Fin C → ℕ) (b : Fin d.C₂) :
    d.nativeBasePoint T j b =
      (d.frameOf T j b).obsBase ∘ Submission.Lib.K4NativeNormalProjection.physicalBase := by
  funext p
  exact TrajectoryPlaneTemplates.nativeBase_observed (d.frameOf T j b)
    (by dsimp [AtlasData.frameOf]; positivity) 1 1 p

/-- The preceding original cap has the literal duration-times-area Jacobian
in the current atlas coordinates. No incoming format exponent is spent. -/
theorem AtlasData.Valid.original_source_native_base_cap
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 0 < Nk) (b : Fin d.C₂) (hB : 0 < B (γ (d.Χ b)))
    {a slack : ℝ} (ha : 0 < a) (hslack : Nk^α ≤ slack)
    (hfit : Nk^α * δ Nk (r d.i) ≤ slack * a)
    (g : Ob → ENNReal) (hg : Measurable g)
    (hmap : (originalLaw ν E (γ (d.Χ b))).map (obs (B (γ (d.Χ b))) a) =
      (volume.prod Measure.count).withDensity g)
    (U : Set Ev) (hUF : U ⊆ d.F₂ b) (M : ENNReal)
    (hcut : ∀ p ∈ U, g (obs (B (γ (d.Χ b))) a p) ≤ M) :
    ((originalLaw ν E (γ (d.Χ b))).restrict U).map (d.nativeBasePoint T j b) ≤
      ((M * ENNReal.ofReal (16 * (1 + slack^2))) *
        ENNReal.ofReal (((2 : ℝ)^T d.i)⁻¹ * |Matrix.det (d.Q₂ b)|)) • volume := by
  have hcap := hd.original_source_base_cap hN b hB ha hslack hfit g hg hmap U hUF M hcut
  have hq : (d.frameOf T j b).q ≠ 0 := by dsimp [AtlasData.frameOf]; positivity
  have hD : IsUnit (d.frameOf T j b).D.det :=
    isUnit_iff_ne_zero.mpr (hd.2.2.2.2.2.2.2.2.1 b).2.1.1
  have hh := Submission.Lib.K4NativeNormalProjection.frame_base_cap
    (((originalLaw ν E (γ (d.Χ b))).restrict U).map
      Submission.Lib.K4NativeNormalProjection.physicalBase)
    (M * ENNReal.ofReal (16 * (1 + slack^2))) hcap (d.frameOf T j b) hq hD
  rw [Measure.map_map (d.frameOf T j b).measurable_obsBase
    Submission.Lib.K4NativeNormalProjection.measurable_physicalBase,
    ← d.nativeBasePoint_eq_observed T j b,
    Submission.Lib.K4NativeNormalProjection.frame_jacobian] at hh
  simpa only [AtlasData.frameOf, abs_of_pos (by positivity : 0 < ((2 : ℝ)^T d.i)⁻¹)] using hh

end
end Submission.Obl.k4_profile_adapted_degree_reduction
