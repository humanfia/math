import Mathlib
import Submission.OrbitUnknottingFourierBadLocus

/-!
# Fixed-obstacle bad loci for Fourier orbit tracks

Besides remaining embedded, the moving circle for one orbit must avoid every
other source and target circle.  At an interior time a collision with a fixed
period-one lift `Q` is the equation

`H(s,u) + s(1-s) • pairCombination (circleLift u) p = Q(v)`.

The coefficient `circleLift u` never vanishes, so the same symmetric
`solvePair` formula used for secants parametrizes every such bad parameter.
The domain still consists of three real variables and one free target vector;
hence adding finitely many fixed obstacles does not change the dimension
inequality.
-/

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Submission
namespace OrbitUnknottingFourier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The third scalar in `BadDomain` is used directly as the phase on a fixed
obstacle circle. -/
def obstaclePhase (q : BadDomain E) : ℝ := q.1.2

/-- Fourier coefficient in a collision with one fixed obstacle. -/
def obstacleCoefficient (q : BadDomain E) : ℝ × ℝ :=
  circleLift (badPhase q)

theorem circleLift_ne_zero (u : ℝ) : circleLift u ≠ 0 := by
  intro hzero
  have hcos := congrArg Prod.fst hzero
  have hsin := congrArg Prod.snd hzero
  simp only [circleLift, Prod.fst_zero, Prod.snd_zero] at hcos hsin
  have htrig := Real.sin_sq_add_cos_sq (2 * Real.pi * u)
  rw [hsin, hcos] at htrig
  norm_num at htrig

theorem obstacleCoefficient_ne_zero (q : BadDomain E) :
    obstacleCoefficient q ≠ 0 :=
  circleLift_ne_zero _

/-- Right-hand side of a collision equation with a fixed obstacle lift. -/
def obstacleRhs (H Q : ℝ → ℝ → E) (q : BadDomain E) : E :=
  (endpointWeight (badTime q))⁻¹ •
    (Q (badTime q) (obstaclePhase q) -
      H (badTime q) (badPhase q))

/-- Smooth parametrization of all parameters for which the moving track `H`
meets the fixed family `Q` at an interior time. -/
def obstacleBadMap (H Q : ℝ → ℝ → E) (q : BadDomain E) : Parameter E :=
  solvePair (obstacleCoefficient q) (obstacleRhs H Q q) (badFree q)

/-- The collision equation before replacing the interior time by a sigmoid
coordinate. -/
def rawObstacleRhs (H Q : ℝ → ℝ → E) (s u v : ℝ) : E :=
  (endpointWeight s)⁻¹ • (Q s v - H s u)

theorem obstacle_equation_of_collision
    (H Q : ℝ → ℝ → E) (p : Parameter E)
    {s u v : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hcoll : perturbedTrack H p s u = Q s v) :
    pairCombination (circleLift u) p = rawObstacleRhs H Q s u v := by
  let c := endpointWeight s
  have hc : c ≠ 0 := by
    apply mul_ne_zero
    · exact hs0.ne'
    · exact (sub_pos.mpr hs1).ne'
  have hrel : c • perturbation p u = Q s v - H s u := by
    dsimp [c]
    unfold perturbedTrack at hcoll
    linear_combination (norm := module) hcoll
  change perturbation p u = rawObstacleRhs H Q s u v
  calc
    perturbation p u = c⁻¹ • (c • perturbation p u) := by
      simp [smul_smul, hc]
    _ = c⁻¹ • (Q s v - H s u) :=
      congrArg (fun z : E => c⁻¹ • z) hrel
    _ = rawObstacleRhs H Q s u v := by
      unfold rawObstacleRhs
      rfl

/-- Every actual interior collision belongs to the explicit obstacle bad
range. -/
theorem mem_range_obstacleBadMap_of_collision
    (H Q : ℝ → ℝ → E) (p : Parameter E)
    {s u v : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hcoll : perturbedTrack H p s u = Q s v) :
    p ∈ Set.range (obstacleBadMap H Q) := by
  obtain ⟨ts, hts⟩ := exists_badTime_eq hs0 hs1
  let coeff := circleLift u
  have hcoeff : coeff ≠ 0 := circleLift_ne_zero u
  have heq : pairCombination coeff p = rawObstacleRhs H Q s u v :=
    obstacle_equation_of_collision H Q p hs0 hs1 hcoll
  let q : BadDomain E := (((ts, u), v), freeCoordinate coeff p)
  have hcoeffq : obstacleCoefficient q = coeff := by rfl
  have hrhs : obstacleRhs H Q q = rawObstacleRhs H Q s u v := by
    simp only [obstacleRhs, rawObstacleRhs, badTime, badPhase,
      obstaclePhase, q, hts]
  refine ⟨q, ?_⟩
  rw [obstacleBadMap, hcoeffq, hrhs]
  exact solvePair_eq_of_pairCombination_eq hcoeff p _ heq

/-- Avoiding the obstacle range rules out every collision at every interior
time. -/
theorem ne_obstacle_of_avoids_range
    (H Q : ℝ → ℝ → E) (p : Parameter E)
    (hp : p ∉ Set.range (obstacleBadMap H Q))
    {s u v : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    perturbedTrack H p s u ≠ Q s v := by
  intro hcoll
  exact hp (mem_range_obstacleBadMap_of_collision
    H Q p hs0 hs1 hcoll)

theorem contDiff_obstaclePhase :
    ContDiff ℝ ∞ (obstaclePhase : BadDomain E → ℝ) := by
  unfold obstaclePhase
  fun_prop

theorem contDiff_obstacleCoefficient :
    ContDiff ℝ ∞ (obstacleCoefficient : BadDomain E → ℝ × ℝ) := by
  exact contDiff_circleLift.comp contDiff_badPhase

theorem contDiff_obstacleRhs (H Q : ℝ → ℝ → E)
    (hH : ContDiff ℝ ∞ (fun z : ℝ × ℝ => H z.1 z.2))
    (hQ : ContDiff ℝ ∞ (fun z : ℝ × ℝ => Q z.1 z.2)) :
    ContDiff ℝ ∞ (obstacleRhs H Q : BadDomain E → E) := by
  have hw : ContDiff ℝ ∞
      (fun q : BadDomain E => endpointWeight (badTime q)) :=
    contDiff_endpointWeight.comp contDiff_badTime
  have hwinv : ContDiff ℝ ∞
      (fun q : BadDomain E => (endpointWeight (badTime q))⁻¹) :=
    hw.inv fun q => endpointWeight_badTime_ne_zero q
  have hfixed : ContDiff ℝ ∞
      (fun q : BadDomain E => Q (badTime q) (obstaclePhase q)) :=
    hQ.comp (contDiff_badTime.prodMk contDiff_obstaclePhase)
  have hmoving : ContDiff ℝ ∞
      (fun q : BadDomain E => H (badTime q) (badPhase q)) :=
    hH.comp (contDiff_badTime.prodMk contDiff_badPhase)
  exact hwinv.smul (hfixed.sub hmoving)

theorem contDiff_obstacleBadMap (H Q : ℝ → ℝ → E)
    (hH : ContDiff ℝ ∞ (fun z : ℝ × ℝ => H z.1 z.2))
    (hQ : ContDiff ℝ ∞ (fun z : ℝ × ℝ => Q z.1 z.2)) :
    ContDiff ℝ ∞ (obstacleBadMap H Q) := by
  exact contDiff_solvePair_comp obstacleCoefficient (obstacleRhs H Q) badFree
    contDiff_obstacleCoefficient (contDiff_obstacleRhs H Q hH hQ)
    (by unfold badFree; fun_prop) obstacleCoefficient_ne_zero

section FiniteDimension

variable [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι] [Countable ι]

/-- One Fourier parameter simultaneously avoids self-secants, tangent
failures, and an arbitrary finite family of fixed obstacle lifts. -/
theorem exists_parameter_avoiding_badRanges_and_obstacles
    (H K : ℝ → ℝ → E) (Q : ι → ℝ → ℝ → E)
    (hH : ContDiff ℝ ∞ (fun z : ℝ × ℝ => H z.1 z.2))
    (hK : ContDiff ℝ ∞ (fun z : ℝ × ℝ => K z.1 z.2))
    (hQ : ∀ i, ContDiff ℝ ∞ (fun z : ℝ × ℝ => Q i z.1 z.2))
    (hE : 4 ≤ Module.finrank ℝ E)
    {U : Set (Parameter E)} (hUopen : IsOpen U) (hUne : U.Nonempty) :
    ∃ p ∈ U,
      p ∉ Set.range (secantBadMap H) ∧
      p ∉ Set.range (tangentBadMap K) ∧
      ∀ i, p ∉ Set.range (obstacleBadMap H (Q i)) := by
  let f : (Fin 2 ⊕ ι) → BadDomain E → Parameter E
    | Sum.inl j => if j = 0 then secantBadMap H else tangentBadMap K
    | Sum.inr i => obstacleBadMap H (Q i)
  have hf : ∀ j, ContDiff ℝ 1 (f j) := by
    intro j
    rcases j with j | i
    · fin_cases j
      · simpa [f] using (contDiff_secantBadMap H hH).of_le (by simp)
      · simpa [f] using (contDiff_tangentBadMap K hK).of_le (by simp)
    · simpa [f] using (contDiff_obstacleBadMap H (Q i) hH (hQ i)).of_le (by simp)
  obtain ⟨p, hpU, hp⟩ := exists_mem_open_avoid_iUnion_range f hf
    (finrank_badDomain_lt_parameter hE) hUopen hUne
  refine ⟨p, hpU, ?_, ?_, ?_⟩
  · simpa [f] using hp (Sum.inl 0)
  · simpa [f] using hp (Sum.inl 1)
  · intro i
    simpa [f] using hp (Sum.inr i)

end FiniteDimension

end OrbitUnknottingFourier
end Submission
