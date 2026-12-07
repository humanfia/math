import Submission.Obl.SphereFlow__PoissonSurface__weak_solution.Pairing
import Submission.Obl.SphereFlow__PoissonSurface__weak_solution.Variational

open Bundle MeasureTheory UniformSpace
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__PoissonSurface__weak_solution

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  (μ : Measure M) [IsFiniteMeasure μ]

lemma smooth_integrable {a : M → ℝ} (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a) :
    Integrable a μ :=
  ha.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace a)

/-- Smooth mean-zero test functions. -/
def smoothMeanZero : Submodule ℝ (M → ℝ) where
  carrier := {a | ContMDiff I 𝓘(ℝ, ℝ) ∞ a ∧ ∫ x, a x ∂μ = 0}
  zero_mem' := ⟨contMDiff_const, by simp⟩
  add_mem' := by
    intro a b ha hb
    refine ⟨ha.1.add hb.1, ?_⟩
    change ∫ x, a x + b x ∂μ = 0
    rw [integral_add (smooth_integrable I μ ha.1) (smooth_integrable I μ hb.1),
      ha.2, hb.2, add_zero]
  smul_mem' := by
    intro c a ha
    refine ⟨?_, ?_⟩
    · change ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => c * a x)
      exact contMDiff_const.mul ha.1
    · change ∫ x, c • a x ∂μ = 0
      rw [integral_smul, ha.2, smul_zero]

/-- A type synonym to keep the energy topology separate from the pointwise
function topology on the defining submodule. -/
def EnergyTest : Type _ := smoothMeanZero I μ

scoped instance : AddCommGroup (EnergyTest I μ) :=
  inferInstanceAs (AddCommGroup (smoothMeanZero I μ))

scoped instance : Module ℝ (EnergyTest I μ) :=
  inferInstanceAs (Module ℝ (smoothMeanZero I μ))

/-- The underlying continuous function of a smooth mean-zero function. -/
def energyToContinuous : EnergyTest I μ →ₗ[ℝ] C(M, ℝ) where
  toFun a := ⟨a.1, a.2.1.continuous⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The algebraic inclusion of smooth mean-zero functions into `L²`. -/
noncomputable def energyToL2Linear : EnergyTest I μ →ₗ[ℝ] Lp ℝ 2 μ :=
  (ContinuousMap.toLp 2 μ ℝ).toLinearMap.comp (energyToContinuous I μ)

lemma energyToL2Linear_coe (a : EnergyTest I μ) :
    (energyToL2Linear I μ a : M → ℝ) =ᵐ[μ] a.1 :=
  ContinuousMap.coeFn_toLp μ (energyToContinuous I μ a)

lemma energyToL2Linear_inner (a b : EnergyTest I μ) :
    inner ℝ (energyToL2Linear I μ a) (energyToL2Linear I μ b) =
      ∫ x, a.1 x * b.1 x ∂μ := by
  change inner ℝ (ContinuousMap.toLp 2 μ ℝ (energyToContinuous I μ a))
    (ContinuousMap.toLp 2 μ ℝ (energyToContinuous I μ b)) = _
  rw [ContinuousMap.inner_toLp]
  simp only [starRingEnd_apply, star_trivial]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => mul_comm _ _)

lemma energyToL2Linear_norm_sq (a : EnergyTest I μ) :
    ‖energyToL2Linear I μ a‖ ^ 2 = ∫ x, a.1 x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq]
  change inner ℝ (ContinuousMap.toLp 2 μ ℝ (energyToContinuous I μ a))
    (ContinuousMap.toLp 2 μ ℝ (energyToContinuous I μ a)) = _
  rw [ContinuousMap.inner_toLp]
  simp only [starRingEnd_apply, star_trivial, pow_two]
  rfl

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- The integrated Dirichlet form. -/
noncomputable def energy (a b : M → ℝ) : ℝ := ∫ x, pairing (I := I) a b x ∂μ

lemma energy_symm (a b : M → ℝ) : energy I μ a b = energy I μ b a := by
  unfold energy
  congr 1
  funext x
  exact pairing_symm a b x

lemma energy_nonneg (a : M → ℝ) : 0 ≤ energy I μ a a :=
  integral_nonneg (pairing_self_nonneg a)

lemma energy_add_left {a b : M → ℝ} (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a)
    (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b) {c : M → ℝ}
    (hc : ContMDiff I 𝓘(ℝ, ℝ) ∞ c) :
    energy I μ (a + b) c = energy I μ a c + energy I μ b c := by
  unfold energy
  simp only [pairing_add_left ha hb]
  exact integral_add (smooth_integrable I μ (contMDiff_pairing ha hc))
    (smooth_integrable I μ (contMDiff_pairing hb hc))

lemma energy_smul_left {a : M → ℝ} (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a)
    (b : M → ℝ) (c : ℝ) : energy I μ (c • a) b = c * energy I μ a b := by
  unfold energy
  simp only [pairing_smul_left ha]
  exact integral_const_mul _ _

/-- The energy is only required to be semidefinite; completion will identify
its null space. -/
noncomputable def energyCore : PreInnerProductSpace.Core ℝ (EnergyTest I μ) where
  inner a b := energy I μ a.1 b.1
  conj_inner_symm a b := energy_symm I μ b.1 a.1
  re_inner_nonneg a := energy_nonneg I μ a.1
  add_left a b c := energy_add_left I μ a.2.1 b.2.1 c.2.1
  smul_left a b c := energy_smul_left I μ a.2.1 b.1 c

noncomputable scoped instance energySeminormedAddCommGroup :
    SeminormedAddCommGroup (EnergyTest I μ) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := energyCore I μ)

noncomputable scoped instance energyInnerProductSpace : InnerProductSpace ℝ (EnergyTest I μ) :=
  InnerProductSpace.ofCore (energyCore I μ)

lemma energy_inner (a b : EnergyTest I μ) : inner ℝ a b = energy I μ a.1 b.1 := rfl

lemma energy_norm_sq (a : EnergyTest I μ) : ‖a‖ ^ 2 = energy I μ a.1 a.1 :=
  (real_inner_self_eq_norm_sq a).symm

/-- Poincare gives a bounded inclusion into `L²`. -/
noncomputable def energyToL2 (C : ℝ) (hC : 0 ≤ C)
    (hP : ∀ a : EnergyTest I μ,
      (∫ x, a.1 x ^ 2 ∂μ) ≤ C * energy I μ a.1 a.1) :
    EnergyTest I μ →L[ℝ] Lp ℝ 2 μ :=
  (energyToL2Linear I μ).mkContinuous (Real.sqrt C) (by
    intro a
    have ha := hP a
    rw [← energyToL2Linear_norm_sq, ← energy_norm_sq] at ha
    have hs : (Real.sqrt C * ‖a‖) ^ 2 = C * ‖a‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC]
    have hnonneg : 0 ≤ Real.sqrt C * ‖a‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    nlinarith [norm_nonneg (energyToL2Linear I μ a)])

lemma energyToL2_apply (C : ℝ) (hC : 0 ≤ C)
    (hP : ∀ a : EnergyTest I μ, (∫ x, a.1 x ^ 2 ∂μ) ≤ C * energy I μ a.1 a.1)
    (a : EnergyTest I μ) : energyToL2 I μ C hC hP a = energyToL2Linear I μ a := rfl

end Submission.Obl.SphereFlow__PoissonSurface__weak_solution
