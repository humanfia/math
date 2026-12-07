import Submission.Lemniscate

open Polynomial Set Topology

namespace Submission.EquipotentialCover

open Lemniscate

noncomputable section

/-- The circle of complex values of norm `R`. -/
abbrev LevelValues (R : ℝ) := {w : ℂ | ‖w‖ = R}

/-- The polynomial equipotential of radius `R`, as a subtype. -/
abbrev LevelSpace (p : ℂ[X]) (R : ℝ) :=
  p.eval ⁻¹' {w : ℂ | ‖w‖ = R}

/-- Polynomial evaluation from an equipotential to its value circle. -/
def levelEval (p : ℂ[X]) (R : ℝ) :
    LevelSpace p R → LevelValues R :=
  {w : ℂ | ‖w‖ = R}.restrictPreimage p.eval

theorem continuous_levelEval (p : ℂ[X]) (R : ℝ) :
    Continuous (levelEval p R) :=
  (p.continuous.comp continuous_subtype_val).subtype_mk _

/-- Scaling the radius-`R` value circle to the unit circle. -/
def levelValuesHomeomorph (R : ℝ) (hR : 0 < R) :
    LevelValues R ≃ₜ Circle where
  toFun w :=
    ⟨(w : ℂ) / (R : ℂ), by
      apply mem_sphere_zero_iff_norm.mpr
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, w.2,
        div_self hR.ne']⟩
  invFun z :=
    ⟨(R : ℂ) * (z : ℂ), by
      change ‖(R : ℂ) * (z : ℂ)‖ = R
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
        Circle.norm_coe, mul_one]⟩
  left_inv w := by
    apply Subtype.ext
    change (R : ℂ) * ((w : ℂ) / (R : ℂ)) = w
    field_simp [show (R : ℂ) ≠ 0 by exact_mod_cast hR.ne']
  right_inv z := by
    apply Subtype.ext
    change ((R : ℂ) * (z : ℂ)) / (R : ℂ) = z
    field_simp [show (R : ℂ) ≠ 0 by exact_mod_cast hR.ne']
  continuous_toFun := by
    fun_prop
  continuous_invFun := by
    fun_prop

/-- Polynomial evaluation on an equipotential, normalized to the unit
circle. -/
def normalizedLevelEval (p : ℂ[X]) (R : ℝ) (hR : 0 < R) :
    LevelSpace p R → Circle :=
  levelValuesHomeomorph R hR ∘ levelEval p R

theorem continuous_normalizedLevelEval (p : ℂ[X]) (R : ℝ) (hR : 0 < R) :
    Continuous (normalizedLevelEval p R hR) :=
  (levelValuesHomeomorph R hR).continuous.comp
    (continuous_levelEval p R)

@[simp]
theorem normalizedLevelEval_coe (p : ℂ[X]) (R : ℝ) (hR : 0 < R)
    (z : LevelSpace p R) :
    ((normalizedLevelEval p R hR z : Circle) : ℂ) =
      p.eval (z : ℂ) / (R : ℂ) := rfl

/-- A radius is regular when no critical value has exactly that norm. -/
def IsRegularRadius (p : ℂ[X]) (R : ℝ) : Prop :=
  ∀ z : ℂ, p.derivative.eval z = 0 → ‖p.eval z‖ ≠ R

/-- Evaluation on a regular polynomial equipotential is a covering of the
unit circle. -/
theorem isCoveringMap_normalizedLevelEval
    (p : ℂ[X]) (R : ℝ) (hR : 0 < R)
    (hregular : IsRegularRadius p R) :
    IsCoveringMap (normalizedLevelEval p R hR) := by
  have hrawOn :
      IsCoveringMapOn
        ({w : ℂ | ‖w‖ = R}.restrictPreimage p.eval)
        (Subtype.val ⁻¹' regularValues p) :=
    (isCoveringMapOn_regularValues p).restrictPreimage
      {w : ℂ | ‖w‖ = R}
  have hall :
      Subtype.val ⁻¹' regularValues p =
        (Set.univ : Set (LevelValues R)) := by
    ext w
    simp only [mem_preimage, mem_univ, iff_true]
    rw [regularValues, mem_compl_iff]
    rintro ⟨z, hz, hzeval⟩
    apply hregular z hz
    calc
      ‖p.eval z‖ = ‖(w : ℂ)‖ := congrArg norm hzeval
      _ = R := w.2
  have hraw : IsCoveringMap (levelEval p R) := by
    rw [isCoveringMap_iff_isCoveringMapOn_univ, ← hall]
    simpa only [levelEval, LevelSpace, LevelValues] using hrawOn
  have hcomposed :=
    hraw.homeomorph_comp (levelValuesHomeomorph R hR)
  simpa only [normalizedLevelEval, levelEval, Function.comp_def] using hcomposed

end

end Submission.EquipotentialCover
