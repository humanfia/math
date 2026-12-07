import Submission.KlainFiniteCosineInversion
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

open LeanEval.ConvexGeometry
open scoped Classical RealInnerProductSpace

namespace Submission

noncomputable section

abbrev SphereCoordinateMvPolynomial (ambient : ℕ) :=
  MvPolynomial (Fin ambient) ℝ

noncomputable def squaredRadiusPolynomial (ambient : ℕ) :
    SphereCoordinateMvPolynomial ambient :=
  ∑ coordinate : Fin ambient, MvPolynomial.X coordinate ^ 2

theorem squaredRadiusPolynomial_isHomogeneous (ambient : ℕ) :
    (squaredRadiusPolynomial ambient).IsHomogeneous 2 := by
  unfold squaredRadiusPolynomial
  apply MvPolynomial.IsHomogeneous.sum Finset.univ _ 2
  intro coordinate _
  exact MvPolynomial.isHomogeneous_X_pow coordinate 2

@[simp] theorem eval_squaredRadiusPolynomial (ambient : ℕ) (vector : E ambient) :
    MvPolynomial.eval vector (squaredRadiusPolynomial ambient) = ‖vector‖ ^ 2 := by
  rw [squaredRadiusPolynomial, map_sum]
  simp only [map_pow, MvPolynomial.eval_X]
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro coordinate _
  rw [Real.norm_eq_abs, sq_abs]

@[simp] theorem eval_squaredRadiusPolynomial_unitSphere (ambient : ℕ)
    (direction : UnitSphere ambient) :
    MvPolynomial.eval direction.1 (squaredRadiusPolynomial ambient) = 1 := by
  rw [eval_squaredRadiusPolynomial,
    mem_sphere_zero_iff_norm.mp direction.2, one_pow]

noncomputable def polynomialLaplacian (ambient : ℕ) :
    SphereCoordinateMvPolynomial ambient →ₗ[ℝ]
      SphereCoordinateMvPolynomial ambient where
  toFun polynomial :=
    ∑ coordinate : Fin ambient,
      MvPolynomial.pderiv coordinate
        (MvPolynomial.pderiv coordinate polynomial)
  map_add' first second := by
    simp only [map_add, Finset.sum_add_distrib]
  map_smul' scalar polynomial := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro coordinate _
    simp only [(MvPolynomial.pderiv coordinate).map_smul, RingHom.id_apply]

@[simp] theorem polynomialLaplacian_apply (ambient : ℕ)
    (polynomial : SphereCoordinateMvPolynomial ambient) :
    polynomialLaplacian ambient polynomial =
      ∑ coordinate : Fin ambient,
        MvPolynomial.pderiv coordinate
          (MvPolynomial.pderiv coordinate polynomial) :=
  rfl

theorem polynomialLaplacian_isHomogeneous {ambient degree : ℕ}
    {polynomial : SphereCoordinateMvPolynomial ambient}
    (hpolynomial : polynomial.IsHomogeneous degree) :
    (polynomialLaplacian ambient polynomial).IsHomogeneous (degree - 2) := by
  rw [polynomialLaplacian_apply]
  apply MvPolynomial.IsHomogeneous.sum Finset.univ _ (degree - 2)
  intro coordinate _
  simpa [Nat.sub_sub] using
    (hpolynomial.pderiv (i := coordinate)).pderiv (i := coordinate)

@[simp] theorem pderiv_squaredRadiusPolynomial {ambient : ℕ}
    (coordinate : Fin ambient) :
    MvPolynomial.pderiv coordinate (squaredRadiusPolynomial ambient) =
      2 * MvPolynomial.X coordinate := by
  classical
  simp [squaredRadiusPolynomial, MvPolynomial.pderiv_X, Pi.single_apply]

@[simp] theorem pderiv_squaredRadiusPolynomial_pow {ambient power : ℕ}
    (coordinate : Fin ambient) :
    MvPolynomial.pderiv coordinate (squaredRadiusPolynomial ambient ^ power) =
      (2 * power : ℕ) •
        (squaredRadiusPolynomial ambient ^ (power - 1) *
          MvPolynomial.X coordinate) := by
  rw [MvPolynomial.pderiv_pow, pderiv_squaredRadiusPolynomial]
  simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem secondPderiv_mul {ambient : ℕ} (coordinate : Fin ambient)
    (first second : SphereCoordinateMvPolynomial ambient) :
    MvPolynomial.pderiv coordinate
        (MvPolynomial.pderiv coordinate (first * second)) =
      MvPolynomial.pderiv coordinate (MvPolynomial.pderiv coordinate first) * second +
        2 * (MvPolynomial.pderiv coordinate first *
          MvPolynomial.pderiv coordinate second) +
        first * MvPolynomial.pderiv coordinate
          (MvPolynomial.pderiv coordinate second) := by
  rw [MvPolynomial.pderiv_mul, map_add,
    MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
  ring

theorem polynomialLaplacian_mul {ambient : ℕ}
    (first second : SphereCoordinateMvPolynomial ambient) :
    polynomialLaplacian ambient (first * second) =
      polynomialLaplacian ambient first * second +
        2 * (∑ coordinate : Fin ambient,
          MvPolynomial.pderiv coordinate first *
            MvPolynomial.pderiv coordinate second) +
        first * polynomialLaplacian ambient second := by
  simp only [polynomialLaplacian_apply, secondPderiv_mul,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]

@[simp] theorem polynomialLaplacian_squaredRadiusPolynomial (ambient : ℕ) :
    polynomialLaplacian ambient (squaredRadiusPolynomial ambient) =
      (2 * ambient : ℕ) • 1 := by
  rw [polynomialLaplacian_apply]
  calc
    (∑ coordinate : Fin ambient,
        MvPolynomial.pderiv coordinate
          (MvPolynomial.pderiv coordinate (squaredRadiusPolynomial ambient))) =
        ∑ _coordinate : Fin ambient,
          (2 : SphereCoordinateMvPolynomial ambient) := by
      apply Finset.sum_congr rfl
      intro coordinate _
      rw [pderiv_squaredRadiusPolynomial]
      change MvPolynomial.pderiv coordinate
        (MvPolynomial.C 2 * MvPolynomial.X coordinate) = 2
      rw [MvPolynomial.pderiv_mul]
      simp
      change MvPolynomial.C 2 = MvPolynomial.C 2
      rfl
    _ = (2 * ambient : ℕ) • 1 := by
      simp [nsmul_eq_mul, mul_comm]

theorem polynomialLaplacian_squaredRadius_mul_of_isHomogeneous
    {ambient degree : ℕ} {polynomial : SphereCoordinateMvPolynomial ambient}
    (hpolynomial : polynomial.IsHomogeneous degree) :
    polynomialLaplacian ambient
        (squaredRadiusPolynomial ambient * polynomial) =
      (2 * ambient + 4 * degree : ℕ) • polynomial +
        squaredRadiusPolynomial ambient *
          polynomialLaplacian ambient polynomial := by
  rw [polynomialLaplacian_mul,
    polynomialLaplacian_squaredRadiusPolynomial]
  simp_rw [pderiv_squaredRadiusPolynomial]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  rw [hpolynomial.sum_X_mul_pderiv]
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem squaredRadiusPolynomial_pow_mul_isHomogeneous
    {ambient degree power : ℕ}
    {polynomial : SphereCoordinateMvPolynomial ambient}
    (hpolynomial : polynomial.IsHomogeneous degree) :
    (squaredRadiusPolynomial ambient ^ power * polynomial).IsHomogeneous
      (2 * power + degree) := by
  have hpower := (squaredRadiusPolynomial_isHomogeneous ambient).pow power
  simpa [mul_comm, add_comm] using hpower.mul hpolynomial

set_option maxHeartbeats 800000 in
theorem polynomialLaplacian_squaredRadius_pow_mul_of_isHomogeneous
    {ambient degree : ℕ} {polynomial : SphereCoordinateMvPolynomial ambient}
    (hpolynomial : polynomial.IsHomogeneous degree) :
    ∀ power : ℕ,
      polynomialLaplacian ambient
          (squaredRadiusPolynomial ambient ^ power * polynomial) =
        (2 * power * (ambient + 2 * degree + 2 * (power - 1)) : ℕ) •
            (squaredRadiusPolynomial ambient ^ (power - 1) * polynomial) +
          squaredRadiusPolynomial ambient ^ power *
            polynomialLaplacian ambient polynomial := by
  intro power
  induction power with
  | zero => simp
  | succ power induction =>
      cases power with
      | zero =>
          simp only [Nat.zero_add, pow_one, Nat.mul_one, Nat.sub_self,
            pow_zero, one_mul]
          change polynomialLaplacian ambient
              (squaredRadiusPolynomial ambient * polynomial) =
            (2 * (ambient + 2 * degree)) • polynomial +
              squaredRadiusPolynomial ambient *
                polynomialLaplacian ambient polynomial
          rw [show 2 * (ambient + 2 * degree) =
            2 * ambient + 4 * degree by omega]
          exact polynomialLaplacian_squaredRadius_mul_of_isHomogeneous hpolynomial
      | succ power =>
          have radial_mul_nsmul (coefficient : ℕ) :
              squaredRadiusPolynomial ambient *
                  (coefficient •
                    (squaredRadiusPolynomial ambient ^ power * polynomial)) =
                coefficient •
                  (squaredRadiusPolynomial ambient ^ (power + 1) * polynomial) := by
            simp only [nsmul_eq_mul]
            rw [pow_succ]
            ring
          have radial_mul_power_laplacian :
              squaredRadiusPolynomial ambient *
                  (squaredRadiusPolynomial ambient ^ (power + 1) *
                    polynomialLaplacian ambient polynomial) =
                squaredRadiusPolynomial ambient ^ (power + 2) *
                  polynomialLaplacian ambient polynomial := by
            rw [show power + 2 = (power + 1) + 1 by omega, pow_succ]
            ring
          rw [pow_succ', mul_assoc,
            polynomialLaplacian_squaredRadius_mul_of_isHomogeneous
              (squaredRadiusPolynomial_pow_mul_isHomogeneous
                (power := power + 1) hpolynomial),
            induction]
          simp only [Nat.succ_sub_one]
          rw [mul_add (squaredRadiusPolynomial ambient),
            radial_mul_nsmul, radial_mul_power_laplacian]
          simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          push_cast
          ring

theorem pderiv_eq_zero_of_isHomogeneous_zero {ambient : ℕ}
    {polynomial : SphereCoordinateMvPolynomial ambient}
    (hpolynomial : polynomial.IsHomogeneous 0) (coordinate : Fin ambient) :
    MvPolynomial.pderiv coordinate polynomial = 0 := by
  have hdegree : polynomial.totalDegree = 0 :=
    (MvPolynomial.totalDegree_zero_iff_isHomogeneous
      (σ := Fin ambient)).mpr hpolynomial
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdegree,
    MvPolynomial.pderiv_C]

theorem polynomialLaplacian_eq_zero_of_isHomogeneous_degree_lt_two
    {ambient degree : ℕ} {polynomial : SphereCoordinateMvPolynomial ambient}
    (hpolynomial : polynomial.IsHomogeneous degree) (hdegree : degree < 2) :
    polynomialLaplacian ambient polynomial = 0 := by
  rw [polynomialLaplacian_apply]
  apply Finset.sum_eq_zero
  intro coordinate _
  have hcases : degree = 0 ∨ degree = 1 := by omega
  rcases hcases with rfl | rfl
  · rw [pderiv_eq_zero_of_isHomogeneous_zero hpolynomial coordinate, map_zero]
  · exact pderiv_eq_zero_of_isHomogeneous_zero
      (hpolynomial.pderiv (i := coordinate)) coordinate

noncomputable def iteratedPolynomialLaplacian (ambient iteration : ℕ)
    (polynomial : SphereCoordinateMvPolynomial ambient) :
    SphereCoordinateMvPolynomial ambient :=
  (polynomialLaplacian ambient)^[iteration] polynomial

@[simp] theorem iteratedPolynomialLaplacian_zero (ambient : ℕ)
    (polynomial : SphereCoordinateMvPolynomial ambient) :
    iteratedPolynomialLaplacian ambient 0 polynomial = polynomial :=
  rfl

theorem iteratedPolynomialLaplacian_succ (ambient iteration : ℕ)
    (polynomial : SphereCoordinateMvPolynomial ambient) :
    iteratedPolynomialLaplacian ambient (iteration + 1) polynomial =
      polynomialLaplacian ambient
        (iteratedPolynomialLaplacian ambient iteration polynomial) := by
  simp only [iteratedPolynomialLaplacian, Function.iterate_succ_apply']

theorem iteratedPolynomialLaplacian_isHomogeneous
    {ambient degree : ℕ} {polynomial : SphereCoordinateMvPolynomial ambient}
    (hpolynomial : polynomial.IsHomogeneous degree) :
    ∀ iteration : ℕ,
      (iteratedPolynomialLaplacian ambient iteration polynomial).IsHomogeneous
        (degree - 2 * iteration) := by
  intro iteration
  induction iteration with
  | zero => simpa using hpolynomial
  | succ iteration induction =>
      rw [iteratedPolynomialLaplacian_succ]
      convert polynomialLaplacian_isHomogeneous induction using 1
      omega

theorem iteratedPolynomialLaplacian_halfDegree_succ_eq_zero
    {ambient degree : ℕ} {polynomial : SphereCoordinateMvPolynomial ambient}
    (hpolynomial : polynomial.IsHomogeneous degree) :
    iteratedPolynomialLaplacian ambient (degree / 2 + 1) polynomial = 0 := by
  rw [iteratedPolynomialLaplacian_succ]
  apply polynomialLaplacian_eq_zero_of_isHomogeneous_degree_lt_two
    (iteratedPolynomialLaplacian_isHomogeneous hpolynomial (degree / 2))
  omega

noncomputable def harmonicHomogeneousPolynomialSpace (ambient degree : ℕ) :
    Submodule ℝ (SphereCoordinateMvPolynomial ambient) :=
  MvPolynomial.homogeneousSubmodule (Fin ambient) ℝ degree ⊓
    LinearMap.ker (polynomialLaplacian ambient)

theorem mem_harmonicHomogeneousPolynomialSpace {ambient degree : ℕ}
    {polynomial : SphereCoordinateMvPolynomial ambient} :
    polynomial ∈ harmonicHomogeneousPolynomialSpace ambient degree ↔
      polynomial.IsHomogeneous degree ∧
        polynomialLaplacian ambient polynomial = 0 :=
  Iff.rfl

noncomputable instance harmonicHomogeneousPolynomialSpace_finiteDimensional
    (ambient degree : ℕ) :
    FiniteDimensional ℝ (harmonicHomogeneousPolynomialSpace ambient degree) := by
  let inclusion : harmonicHomogeneousPolynomialSpace ambient degree →ₗ[ℝ]
      MvPolynomial.restrictTotalDegree (Fin ambient) ℝ degree := {
    toFun := fun polynomial =>
      ⟨polynomial.1, by
        rw [MvPolynomial.mem_restrictTotalDegree]
        exact polynomial.2.1.totalDegree_le⟩
    map_add' := by
      intro first second
      apply Subtype.ext
      rfl
    map_smul' := by
      intro scalar polynomial
      apply Subtype.ext
      simp }
  exact FiniteDimensional.of_injective inclusion (by
    intro first second heq
    apply Subtype.ext
    exact congrArg (fun polynomial :
      MvPolynomial.restrictTotalDegree (Fin ambient) ℝ degree => polynomial.1) heq)

noncomputable def harmonicSphereRestriction (ambient degree : ℕ) :
    harmonicHomogeneousPolynomialSpace ambient degree →ₗ[ℝ]
      C(UnitSphere ambient, ℝ) := by
  let inclusion : harmonicHomogeneousPolynomialSpace ambient degree →ₗ[ℝ]
      MvPolynomial.restrictTotalDegree (Fin ambient) ℝ degree := {
    toFun := fun polynomial =>
      ⟨polynomial.1, by
        rw [MvPolynomial.mem_restrictTotalDegree]
        exact polynomial.2.1.totalDegree_le⟩
    map_add' := by
      intro first second
      apply Subtype.ext
      rfl
    map_smul' := by
      intro scalar polynomial
      apply Subtype.ext
      simp }
  exact (sphereCoordinatePolynomialRestriction ambient degree).comp inclusion

noncomputable def harmonicSphereFunctionSpace (ambient degree : ℕ) :
    Submodule ℝ C(UnitSphere ambient, ℝ) :=
  (harmonicSphereRestriction ambient degree).range

noncomputable instance harmonicSphereFunctionSpace_finiteDimensional
    (ambient degree : ℕ) :
    FiniteDimensional ℝ (harmonicSphereFunctionSpace ambient degree) :=
  LinearMap.finiteDimensional_range (harmonicSphereRestriction ambient degree)

@[simp] theorem eval_squaredRadius_pow_mul_unitSphere {ambient power : ℕ}
    (polynomial : SphereCoordinateMvPolynomial ambient)
    (direction : UnitSphere ambient) :
    MvPolynomial.eval direction.1
        (squaredRadiusPolynomial ambient ^ power * polynomial) =
      MvPolynomial.eval direction.1 polynomial := by
  rw [map_mul, map_pow, eval_squaredRadiusPolynomial_unitSphere,
    one_pow, one_mul]

def fischerRadialCoefficient (ambient degree iteration : ℕ) : ℕ :=
  2 * iteration *
    (ambient + 2 * (degree - 2 * iteration) + 2 * (iteration - 1))

theorem fischerRadialCoefficient_pos {ambient degree iteration : ℕ}
    (hambient : 0 < ambient) (hiteration : 0 < iteration) :
    0 < fischerRadialCoefficient ambient degree iteration := by
  unfold fischerRadialCoefficient
  exact Nat.mul_pos (Nat.mul_pos (by omega) hiteration)
    (by omega)

theorem polynomialLaplacian_radial_iterated_of_isHomogeneous
    {ambient degree : ℕ} {polynomial : SphereCoordinateMvPolynomial ambient}
    (hpolynomial : polynomial.IsHomogeneous degree) (iteration : ℕ) :
    polynomialLaplacian ambient
        (squaredRadiusPolynomial ambient ^ iteration *
          iteratedPolynomialLaplacian ambient iteration polynomial) =
      fischerRadialCoefficient ambient degree iteration •
          (squaredRadiusPolynomial ambient ^ (iteration - 1) *
            iteratedPolynomialLaplacian ambient iteration polynomial) +
        squaredRadiusPolynomial ambient ^ iteration *
          iteratedPolynomialLaplacian ambient (iteration + 1) polynomial := by
  rw [polynomialLaplacian_squaredRadius_pow_mul_of_isHomogeneous
    (iteratedPolynomialLaplacian_isHomogeneous hpolynomial iteration)]
  rw [← iteratedPolynomialLaplacian_succ]
  rfl

def fischerProjectionCoefficient (ambient degree : ℕ) : ℕ → ℝ
  | 0 => 1
  | iteration + 1 =>
      -fischerProjectionCoefficient ambient degree iteration /
        fischerRadialCoefficient ambient degree (iteration + 1)

theorem fischerProjectionCoefficient_cancellation
    {ambient degree iteration : ℕ} (hambient : 0 < ambient) :
    fischerProjectionCoefficient ambient degree iteration +
        fischerProjectionCoefficient ambient degree (iteration + 1) *
          fischerRadialCoefficient ambient degree (iteration + 1) = 0 := by
  have hpositive := fischerRadialCoefficient_pos
    (degree := degree) hambient (show 0 < iteration + 1 by omega)
  have hne : (fischerRadialCoefficient ambient degree (iteration + 1) : ℝ) ≠ 0 := by
    positivity
  rw [fischerProjectionCoefficient]
  field_simp
  ring

def fischerPartialProjection (ambient degree : ℕ)
    (polynomial : SphereCoordinateMvPolynomial ambient) :
    ℕ → SphereCoordinateMvPolynomial ambient
  | 0 => polynomial
  | iteration + 1 =>
      fischerPartialProjection ambient degree polynomial iteration +
        fischerProjectionCoefficient ambient degree (iteration + 1) •
          (squaredRadiusPolynomial ambient ^ (iteration + 1) *
            iteratedPolynomialLaplacian ambient (iteration + 1) polynomial)

theorem fischerPartialProjection_laplacian
    {ambient degree : ℕ} {polynomial : SphereCoordinateMvPolynomial ambient}
    (hambient : 0 < ambient) (hpolynomial : polynomial.IsHomogeneous degree) :
    ∀ iteration : ℕ, iteration ≤ degree / 2 →
      polynomialLaplacian ambient
          (fischerPartialProjection ambient degree polynomial iteration) =
        fischerProjectionCoefficient ambient degree iteration •
          (squaredRadiusPolynomial ambient ^ iteration *
            iteratedPolynomialLaplacian ambient (iteration + 1) polynomial) := by
  intro iteration
  induction iteration with
  | zero =>
      intro
      simp [fischerPartialProjection, fischerProjectionCoefficient,
        iteratedPolynomialLaplacian_succ]
  | succ iteration induction =>
      intro hiteration
      rw [fischerPartialProjection, map_add, map_smul,
        induction (by omega),
        polynomialLaplacian_radial_iterated_of_isHomogeneous
          hpolynomial (iteration + 1),
        ← Nat.cast_smul_eq_nsmul ℝ]
      have hcancellation := fischerProjectionCoefficient_cancellation
        (degree := degree) (iteration := iteration) hambient
      calc
        fischerProjectionCoefficient ambient degree iteration •
              (squaredRadiusPolynomial ambient ^ iteration *
                iteratedPolynomialLaplacian ambient (iteration + 1) polynomial) +
            fischerProjectionCoefficient ambient degree (iteration + 1) •
              ((fischerRadialCoefficient ambient degree (iteration + 1) : ℝ) •
                  (squaredRadiusPolynomial ambient ^ iteration *
                    iteratedPolynomialLaplacian ambient (iteration + 1) polynomial) +
                squaredRadiusPolynomial ambient ^ (iteration + 1) *
                  iteratedPolynomialLaplacian ambient (iteration + 1 + 1) polynomial) =
            (fischerProjectionCoefficient ambient degree iteration +
                fischerProjectionCoefficient ambient degree (iteration + 1) *
                  fischerRadialCoefficient ambient degree (iteration + 1)) •
                (squaredRadiusPolynomial ambient ^ iteration *
                  iteratedPolynomialLaplacian ambient (iteration + 1) polynomial) +
              fischerProjectionCoefficient ambient degree (iteration + 1) •
                (squaredRadiusPolynomial ambient ^ (iteration + 1) *
                  iteratedPolynomialLaplacian ambient (iteration + 1 + 1) polynomial) := by
              module
        _ = fischerProjectionCoefficient ambient degree (iteration + 1) •
              (squaredRadiusPolynomial ambient ^ (iteration + 1) *
                iteratedPolynomialLaplacian ambient (iteration + 1 + 1) polynomial) := by
              rw [hcancellation, zero_smul, zero_add]

theorem fischerPartialProjection_isHomogeneous
    {ambient degree : ℕ} {polynomial : SphereCoordinateMvPolynomial ambient}
    (hpolynomial : polynomial.IsHomogeneous degree) :
    ∀ iteration : ℕ, iteration ≤ degree / 2 →
      (fischerPartialProjection ambient degree polynomial iteration).IsHomogeneous
        degree := by
  intro iteration
  induction iteration with
  | zero => simpa [fischerPartialProjection] using hpolynomial
  | succ iteration induction =>
      intro hiteration
      rw [fischerPartialProjection]
      apply (induction (by omega)).add
      have hterm := squaredRadiusPolynomial_pow_mul_isHomogeneous
        (power := iteration + 1)
        (iteratedPolynomialLaplacian_isHomogeneous hpolynomial (iteration + 1))
      have hdegree :
          2 * (iteration + 1) + (degree - 2 * (iteration + 1)) = degree := by
        omega
      rw [hdegree] at hterm
      exact (MvPolynomial.homogeneousSubmodule (Fin ambient) ℝ degree).smul_mem
        (fischerProjectionCoefficient ambient degree (iteration + 1)) hterm

noncomputable def fischerHarmonicProjection
    (ambient degree : ℕ) (polynomial : SphereCoordinateMvPolynomial ambient) :
    SphereCoordinateMvPolynomial ambient :=
  fischerPartialProjection ambient degree polynomial (degree / 2)

theorem fischerHarmonicProjection_mem
    {ambient degree : ℕ} (hambient : 0 < ambient)
    {polynomial : SphereCoordinateMvPolynomial ambient}
    (hpolynomial : polynomial.IsHomogeneous degree) :
    fischerHarmonicProjection ambient degree polynomial ∈
      harmonicHomogeneousPolynomialSpace ambient degree := by
  rw [mem_harmonicHomogeneousPolynomialSpace]
  constructor
  · exact fischerPartialProjection_isHomogeneous hpolynomial _ (le_refl _)
  · rw [fischerHarmonicProjection,
      fischerPartialProjection_laplacian hambient hpolynomial _ (le_refl _),
      iteratedPolynomialLaplacian_halfDegree_succ_eq_zero hpolynomial,
      mul_zero, smul_zero]

def fischerPartialRemainder (ambient degree : ℕ)
    (polynomial : SphereCoordinateMvPolynomial ambient) :
    ℕ → SphereCoordinateMvPolynomial ambient
  | 0 => 0
  | iteration + 1 =>
      fischerPartialRemainder ambient degree polynomial iteration -
        fischerProjectionCoefficient ambient degree (iteration + 1) •
          (squaredRadiusPolynomial ambient ^ iteration *
            iteratedPolynomialLaplacian ambient (iteration + 1) polynomial)

theorem fischerPartial_decomposition (ambient degree : ℕ)
    (polynomial : SphereCoordinateMvPolynomial ambient) :
    ∀ iteration : ℕ,
      polynomial = fischerPartialProjection ambient degree polynomial iteration +
        squaredRadiusPolynomial ambient *
          fischerPartialRemainder ambient degree polynomial iteration := by
  intro iteration
  induction iteration with
  | zero => simp [fischerPartialProjection, fischerPartialRemainder]
  | succ iteration induction =>
      rw [fischerPartialProjection, fischerPartialRemainder]
      have hradial :
          squaredRadiusPolynomial ambient *
              (fischerProjectionCoefficient ambient degree (iteration + 1) •
                (squaredRadiusPolynomial ambient ^ iteration *
                  iteratedPolynomialLaplacian ambient (iteration + 1) polynomial)) =
            fischerProjectionCoefficient ambient degree (iteration + 1) •
              (squaredRadiusPolynomial ambient ^ (iteration + 1) *
                iteratedPolynomialLaplacian ambient (iteration + 1) polynomial) := by
        simp only [Algebra.smul_def]
        rw [pow_succ']
        ring
      rw [mul_sub, hradial]
      conv_lhs => rw [induction]
      module

theorem fischerPartialRemainder_isHomogeneous
    {ambient degree : ℕ} {polynomial : SphereCoordinateMvPolynomial ambient}
    (hpolynomial : polynomial.IsHomogeneous degree) (hdegree : 2 ≤ degree) :
    ∀ iteration : ℕ, iteration ≤ degree / 2 →
      (fischerPartialRemainder ambient degree polynomial iteration).IsHomogeneous
        (degree - 2) := by
  intro iteration
  induction iteration with
  | zero =>
      intro
      exact MvPolynomial.isHomogeneous_zero (Fin ambient) ℝ (degree - 2)
  | succ iteration induction =>
      intro hiteration
      rw [fischerPartialRemainder]
      apply (induction (by omega)).sub
      have hterm := squaredRadiusPolynomial_pow_mul_isHomogeneous
        (power := iteration)
        (iteratedPolynomialLaplacian_isHomogeneous hpolynomial (iteration + 1))
      have htermDegree :
          2 * iteration + (degree - 2 * (iteration + 1)) = degree - 2 := by
        omega
      rw [htermDegree] at hterm
      exact (MvPolynomial.homogeneousSubmodule (Fin ambient) ℝ (degree - 2)).smul_mem
        (fischerProjectionCoefficient ambient degree (iteration + 1)) hterm

noncomputable def fischerRemainder
    (ambient degree : ℕ) (polynomial : SphereCoordinateMvPolynomial ambient) :
    SphereCoordinateMvPolynomial ambient :=
  fischerPartialRemainder ambient degree polynomial (degree / 2)

theorem fischer_decomposition (ambient degree : ℕ)
    (polynomial : SphereCoordinateMvPolynomial ambient) :
    polynomial = fischerHarmonicProjection ambient degree polynomial +
      squaredRadiusPolynomial ambient *
        fischerRemainder ambient degree polynomial :=
  fischerPartial_decomposition ambient degree polynomial (degree / 2)

theorem fischerRemainder_isHomogeneous
    {ambient degree : ℕ} {polynomial : SphereCoordinateMvPolynomial ambient}
    (hpolynomial : polynomial.IsHomogeneous degree) (hdegree : 2 ≤ degree) :
    (fischerRemainder ambient degree polynomial).IsHomogeneous (degree - 2) :=
  fischerPartialRemainder_isHomogeneous hpolynomial hdegree _ (le_refl _)

theorem eval_fischer_decomposition_unitSphere
    {ambient degree : ℕ} (polynomial : SphereCoordinateMvPolynomial ambient)
    (direction : UnitSphere ambient) :
    MvPolynomial.eval direction.1 polynomial =
      MvPolynomial.eval direction.1
          (fischerHarmonicProjection ambient degree polynomial) +
        MvPolynomial.eval direction.1
          (fischerRemainder ambient degree polynomial) := by
  calc
    MvPolynomial.eval direction.1 polynomial =
        MvPolynomial.eval direction.1
          (fischerHarmonicProjection ambient degree polynomial +
            squaredRadiusPolynomial ambient *
              fischerRemainder ambient degree polynomial) :=
      congrArg (MvPolynomial.eval direction.1)
        (fischer_decomposition ambient degree polynomial)
    _ = MvPolynomial.eval direction.1
          (fischerHarmonicProjection ambient degree polynomial) +
        MvPolynomial.eval direction.1
          (fischerRemainder ambient degree polynomial) := by
      rw [map_add, map_mul, eval_squaredRadiusPolynomial_unitSphere, one_mul]

def EvenHarmonicDegree (cutoff : ℕ) :=
  {degree : ℕ // degree ≤ cutoff ∧ Even degree}

noncomputable def evenHarmonicSphereFunctionSpace (ambient cutoff : ℕ) :
    Submodule ℝ C(UnitSphere ambient, ℝ) :=
  ⨆ degree : EvenHarmonicDegree cutoff,
    harmonicSphereFunctionSpace ambient degree.1

theorem sphereCoordinatePolynomialRestrictionUnbounded_mem_evenHarmonic
    {ambient cutoff degree : ℕ}
    {polynomial : SphereCoordinateMvPolynomial ambient}
    (hpolynomial : polynomial ∈
      harmonicHomogeneousPolynomialSpace ambient degree)
    (hdegree : degree ≤ cutoff) (heven : Even degree) :
    sphereCoordinatePolynomialRestrictionUnbounded ambient polynomial ∈
      evenHarmonicSphereFunctionSpace ambient cutoff := by
  apply Submodule.mem_iSup_of_mem
    (⟨degree, hdegree, heven⟩ : EvenHarmonicDegree cutoff)
  refine ⟨⟨polynomial, hpolynomial⟩, ?_⟩
  rfl

theorem homogeneousSphereRestriction_mem_evenHarmonicSphereFunctionSpace
    {ambient cutoff degree : ℕ} (hambient : 0 < ambient)
    {polynomial : SphereCoordinateMvPolynomial ambient}
    (hpolynomial : polynomial.IsHomogeneous degree)
    (hdegree : degree ≤ cutoff) (heven : Even degree) :
    sphereCoordinatePolynomialRestrictionUnbounded ambient polynomial ∈
      evenHarmonicSphereFunctionSpace ambient cutoff := by
  induction degree using Nat.strong_induction_on generalizing polynomial with
  | h degree induction =>
      by_cases hsmall : degree < 2
      · have hzero : degree = 0 := by
          rcases heven with ⟨half, hhalf⟩
          omega
        apply sphereCoordinatePolynomialRestrictionUnbounded_mem_evenHarmonic
          (degree := degree) ⟨hpolynomial,
            polynomialLaplacian_eq_zero_of_isHomogeneous_degree_lt_two
              hpolynomial hsmall⟩ hdegree heven
      · have htwo : 2 ≤ degree := by omega
        have hharmonic := sphereCoordinatePolynomialRestrictionUnbounded_mem_evenHarmonic
          (cutoff := cutoff)
          (fischerHarmonicProjection_mem hambient hpolynomial) hdegree heven
        have hremainderHomogeneous :=
          fischerRemainder_isHomogeneous hpolynomial htwo
        have hremainderEven : Even (degree - 2) := by
          rcases heven with ⟨half, hhalf⟩
          refine ⟨half - 1, ?_⟩
          omega
        have hremainder := induction (degree - 2) (by omega)
          hremainderHomogeneous (by omega) hremainderEven
        have hevaluation :
            sphereCoordinatePolynomialRestrictionUnbounded ambient polynomial =
              sphereCoordinatePolynomialRestrictionUnbounded ambient
                  (fischerHarmonicProjection ambient degree polynomial) +
                sphereCoordinatePolynomialRestrictionUnbounded ambient
                  (fischerRemainder ambient degree polynomial) := by
          apply ContinuousMap.ext
          intro direction
          exact eval_fischer_decomposition_unitSphere polynomial direction
        rw [hevaluation]
        exact add_mem hharmonic hremainder

theorem eval_smul_of_isHomogeneous {ambient degree : ℕ}
    {polynomial : SphereCoordinateMvPolynomial ambient}
    (hpolynomial : polynomial.IsHomogeneous degree)
    (scalar : ℝ) (vector : E ambient) :
    MvPolynomial.eval (scalar • vector) polynomial =
      scalar ^ degree * MvPolynomial.eval vector polynomial := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro exponent hexponent
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [← hpolynomial.degree_eq_sum_deg_support hexponent]
  ring

theorem eval_neg_of_isHomogeneous {ambient degree : ℕ}
    {polynomial : SphereCoordinateMvPolynomial ambient}
    (hpolynomial : polynomial.IsHomogeneous degree) (vector : E ambient) :
    MvPolynomial.eval (-vector) polynomial =
      (-1 : ℝ) ^ degree * MvPolynomial.eval vector polynomial := by
  simpa using eval_smul_of_isHomogeneous hpolynomial (-1) vector

noncomputable def evenHomogeneousPart {ambient : ℕ}
    (polynomial : SphereCoordinateMvPolynomial ambient) :
    SphereCoordinateMvPolynomial ambient :=
  ∑ degree ∈ Finset.range (polynomial.totalDegree + 1) with Even degree,
    MvPolynomial.homogeneousComponent degree polynomial

theorem eval_evenHomogeneousPart {ambient : ℕ}
    (polynomial : SphereCoordinateMvPolynomial ambient) (vector : E ambient) :
    MvPolynomial.eval vector (evenHomogeneousPart polynomial) =
      (MvPolynomial.eval vector polynomial +
        MvPolynomial.eval (-vector) polynomial) / 2 := by
  classical
  rw [evenHomogeneousPart, map_sum]
  have hsumVector :
      MvPolynomial.eval vector polynomial =
        ∑ degree ∈ Finset.range (polynomial.totalDegree + 1),
          MvPolynomial.eval vector
            (MvPolynomial.homogeneousComponent degree polynomial) := by
    rw [← map_sum, MvPolynomial.sum_homogeneousComponent]
  have hsumNegVector :
      MvPolynomial.eval (-vector) polynomial =
        ∑ degree ∈ Finset.range (polynomial.totalDegree + 1),
          MvPolynomial.eval (-vector)
            (MvPolynomial.homogeneousComponent degree polynomial) := by
    rw [← map_sum, MvPolynomial.sum_homogeneousComponent]
  rw [hsumVector, hsumNegVector]
  rw [Finset.sum_filter]
  have hneg (degree : ℕ) :
      MvPolynomial.eval (-vector)
          (MvPolynomial.homogeneousComponent degree polynomial) =
        (-1 : ℝ) ^ degree * MvPolynomial.eval vector
          (MvPolynomial.homogeneousComponent degree polynomial) :=
    eval_neg_of_isHomogeneous
      (MvPolynomial.homogeneousComponent_isHomogeneous degree polynomial) vector
  simp_rw [hneg]
  rw [← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro degree hdegree
  by_cases heven : Even degree
  · simp [heven, Even.neg_one_pow heven]
    ring
  · have hodd : Odd degree := Nat.not_even_iff_odd.mp heven
    simp [heven, Odd.neg_one_pow hodd]

theorem eval_evenHomogeneousPart_unitSphere_of_even
    {ambient : ℕ} {polynomial : SphereCoordinateMvPolynomial ambient}
    (heven : ∀ direction : UnitSphere ambient,
      MvPolynomial.eval (unitSphereNeg direction).1 polynomial =
        MvPolynomial.eval direction.1 polynomial)
    (direction : UnitSphere ambient) :
    MvPolynomial.eval direction.1 (evenHomogeneousPart polynomial) =
      MvPolynomial.eval direction.1 polynomial := by
  rw [eval_evenHomogeneousPart, ← unitSphereNeg_coe, heven]
  ring

theorem evenHomogeneousPart_restriction_mem_evenHarmonic
    {ambient cutoff : ℕ} (hambient : 0 < ambient)
    {polynomial : SphereCoordinateMvPolynomial ambient}
    (hdegree : polynomial.totalDegree ≤ cutoff) :
    sphereCoordinatePolynomialRestrictionUnbounded ambient
        (evenHomogeneousPart polynomial) ∈
      evenHarmonicSphereFunctionSpace ambient cutoff := by
  classical
  rw [evenHomogeneousPart, map_sum]
  apply Submodule.sum_mem
  intro degree hdegreeMem
  rw [Finset.mem_filter] at hdegreeMem
  exact homogeneousSphereRestriction_mem_evenHarmonicSphereFunctionSpace
    hambient (MvPolynomial.homogeneousComponent_isHomogeneous degree polynomial)
      ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hdegreeMem.1)).trans hdegree)
      hdegreeMem.2

theorem finiteDegreeEvenSphereCoordinatePolynomialSpace_le_evenHarmonic
    (ambient cutoff : ℕ) (hambient : 0 < ambient) :
    finiteDegreeEvenSphereCoordinatePolynomialSpace ambient cutoff ≤
      evenHarmonicSphereFunctionSpace ambient cutoff := by
  rintro function ⟨hcoordinate, heven⟩
  rcases hcoordinate with ⟨polynomial, rfl⟩
  have hdegree : polynomial.1.totalDegree ≤ cutoff :=
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mp polynomial.2
  have hpart := evenHomogeneousPart_restriction_mem_evenHarmonic
    hambient hdegree
  have heq :
      sphereCoordinatePolynomialRestrictionUnbounded ambient
          (evenHomogeneousPart polynomial.1) =
        sphereCoordinatePolynomialRestriction ambient cutoff polynomial := by
    apply ContinuousMap.ext
    intro direction
    apply eval_evenHomogeneousPart_unitSphere_of_even
    intro otherDirection
    exact heven otherDirection
  rw [heq] at hpart
  exact hpart

theorem harmonicSphereFunctionSpace_le_finiteDegreeEven
    {ambient cutoff degree : ℕ} (hdegree : degree ≤ cutoff)
    (heven : Even degree) :
    harmonicSphereFunctionSpace ambient degree ≤
      finiteDegreeEvenSphereCoordinatePolynomialSpace ambient cutoff := by
  rintro function ⟨polynomial, rfl⟩
  constructor
  · refine ⟨⟨polynomial.1, ?_⟩, ?_⟩
    · rw [MvPolynomial.mem_restrictTotalDegree]
      exact polynomial.2.1.totalDegree_le.trans hdegree
    · rfl
  · intro direction
    change MvPolynomial.eval (unitSphereNeg direction).1 polynomial.1 =
      MvPolynomial.eval direction.1 polynomial.1
    rw [unitSphereNeg_coe,
      eval_neg_of_isHomogeneous polynomial.2.1 direction.1,
      Even.neg_one_pow heven, one_mul]

theorem evenHarmonicSphereFunctionSpace_le_finiteDegreeEven
    (ambient cutoff : ℕ) :
    evenHarmonicSphereFunctionSpace ambient cutoff ≤
      finiteDegreeEvenSphereCoordinatePolynomialSpace ambient cutoff := by
  rw [evenHarmonicSphereFunctionSpace]
  apply iSup_le
  intro degree
  exact harmonicSphereFunctionSpace_le_finiteDegreeEven
    degree.2.1 degree.2.2

theorem finiteDegreeEvenSphereCoordinatePolynomialSpace_eq_evenHarmonic
    (ambient cutoff : ℕ) (hambient : 0 < ambient) :
    finiteDegreeEvenSphereCoordinatePolynomialSpace ambient cutoff =
      evenHarmonicSphereFunctionSpace ambient cutoff := by
  apply le_antisymm
  · exact finiteDegreeEvenSphereCoordinatePolynomialSpace_le_evenHarmonic
      ambient cutoff hambient
  · exact evenHarmonicSphereFunctionSpace_le_finiteDegreeEven ambient cutoff

@[simp] theorem pderiv_orthogonalCoordinateLinearPolynomial
    {ambient : ℕ} (rotation : OrthogonalGroup ambient)
    (source target : Fin ambient) :
    MvPolynomial.pderiv source
        (orthogonalCoordinateLinearPolynomial rotation target) =
      MvPolynomial.C (rotation.1 target source) := by
  classical
  simp [orthogonalCoordinateLinearPolynomial, MvPolynomial.pderiv_X,
    Pi.single_apply]

theorem pderiv_orthogonalPolynomialSubstitution
    {ambient : ℕ} (rotation : OrthogonalGroup ambient)
    (polynomial : SphereCoordinateMvPolynomial ambient)
    (source : Fin ambient) :
    MvPolynomial.pderiv source
        (orthogonalPolynomialSubstitution rotation polynomial) =
      ∑ target : Fin ambient,
        MvPolynomial.C (rotation.1 target source) *
          orthogonalPolynomialSubstitution rotation
            (MvPolynomial.pderiv target polynomial) := by
  induction polynomial using MvPolynomial.induction_on with
  | C scalar =>
      simp [orthogonalPolynomialSubstitution]
  | add first second hfirst hsecond =>
      rw [show orthogonalPolynomialSubstitution rotation (first + second) =
        orthogonalPolynomialSubstitution rotation first +
          orthogonalPolynomialSubstitution rotation second by
            simp [orthogonalPolynomialSubstitution]]
      rw [map_add, hfirst, hsecond]
      simp only [map_add, orthogonalPolynomialSubstitution, mul_add,
        Finset.sum_add_distrib]
  | mul_X polynomial coordinate hpolynomial =>
      rw [show orthogonalPolynomialSubstitution rotation
          (polynomial * MvPolynomial.X coordinate) =
        orthogonalPolynomialSubstitution rotation polynomial *
          orthogonalCoordinateLinearPolynomial rotation coordinate by
            simp [orthogonalPolynomialSubstitution]]
      rw [MvPolynomial.pderiv_mul,
        pderiv_orthogonalCoordinateLinearPolynomial, hpolynomial]
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
        Pi.single_apply, map_add, map_mul,
        orthogonalPolynomialSubstitution, MvPolynomial.bind₁_X_right,
        mul_add, Finset.sum_add_distrib]
      have hfirst :
          (∑ target : Fin ambient,
              MvPolynomial.C (rotation.1 target source) *
                ((MvPolynomial.bind₁
                    (orthogonalCoordinateLinearPolynomial rotation))
                      (MvPolynomial.pderiv target polynomial) *
                  orthogonalCoordinateLinearPolynomial rotation coordinate)) =
            (∑ target : Fin ambient,
                MvPolynomial.C (rotation.1 target source) *
                  (MvPolynomial.bind₁
                    (orthogonalCoordinateLinearPolynomial rotation))
                      (MvPolynomial.pderiv target polynomial)) *
              orthogonalCoordinateLinearPolynomial rotation coordinate := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro target _
        ring
      have hdelta :
          (∑ target : Fin ambient,
              MvPolynomial.C (rotation.1 target source) *
                ((MvPolynomial.bind₁
                    (orthogonalCoordinateLinearPolynomial rotation)) polynomial *
                  (MvPolynomial.bind₁
                    (orthogonalCoordinateLinearPolynomial rotation))
                      (if coordinate = target then 1 else 0))) =
            (MvPolynomial.bind₁
                (orthogonalCoordinateLinearPolynomial rotation)) polynomial *
              MvPolynomial.C (rotation.1 coordinate source) := by
        rw [Finset.sum_eq_single coordinate]
        · simp
          ring
        · intro other _ hne
          simp [Ne.symm hne]
        · simp
      rw [hfirst, hdelta]

theorem sum_orthogonal_entries_mul {ambient : ℕ}
    (rotation : OrthogonalGroup ambient) (first second : Fin ambient) :
    (∑ source : Fin ambient,
      rotation.1 first source * rotation.1 second source) =
        if first = second then 1 else 0 := by
  have horthogonal :
      rotation.1 * Matrix.transpose rotation.1 = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin ambient) ℝ).mp rotation.property
  have hentry := congr_fun (congr_fun horthogonal first) second
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    using hentry

theorem polynomialLaplacian_orthogonalPolynomialSubstitution
    {ambient : ℕ} (rotation : OrthogonalGroup ambient)
    (polynomial : SphereCoordinateMvPolynomial ambient) :
    polynomialLaplacian ambient
        (orthogonalPolynomialSubstitution rotation polynomial) =
      orthogonalPolynomialSubstitution rotation
        (polynomialLaplacian ambient polynomial) := by
  rw [polynomialLaplacian_apply, polynomialLaplacian_apply]
  simp_rw [pderiv_orthogonalPolynomialSubstitution, map_sum,
    MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add]
  simp_rw [pderiv_orthogonalPolynomialSubstitution]
  rw [show orthogonalPolynomialSubstitution rotation
      (∑ coordinate : Fin ambient,
        MvPolynomial.pderiv coordinate
          (MvPolynomial.pderiv coordinate polynomial)) =
    ∑ coordinate : Fin ambient,
      orthogonalPolynomialSubstitution rotation
        (MvPolynomial.pderiv coordinate
          (MvPolynomial.pderiv coordinate polynomial)) by
      simp [orthogonalPolynomialSubstitution]]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro first _
  rw [Finset.sum_comm]
  have hinner (target : Fin ambient) :
      (∑ source : Fin ambient,
          MvPolynomial.C (rotation.1 first source) *
            (MvPolynomial.C (rotation.1 target source) *
              orthogonalPolynomialSubstitution rotation
                (MvPolynomial.pderiv target
                  (MvPolynomial.pderiv first polynomial)))) =
        MvPolynomial.C
            (∑ source : Fin ambient,
              rotation.1 first source * rotation.1 target source) *
          orthogonalPolynomialSubstitution rotation
            (MvPolynomial.pderiv target
              (MvPolynomial.pderiv first polynomial)) := by
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro source _
    rw [map_mul]
    ring
  simp_rw [hinner, sum_orthogonal_entries_mul]
  simp

theorem orthogonalCoordinateLinearPolynomial_isHomogeneous
    {ambient : ℕ} (rotation : OrthogonalGroup ambient)
    (coordinate : Fin ambient) :
    (orthogonalCoordinateLinearPolynomial rotation coordinate).IsHomogeneous 1 := by
  unfold orthogonalCoordinateLinearPolynomial
  apply MvPolynomial.IsHomogeneous.sum Finset.univ _ 1
  intro source _
  exact MvPolynomial.isHomogeneous_C_mul_X
    (rotation.1 coordinate source) source

theorem orthogonalPolynomialSubstitution_isHomogeneous
    {ambient degree : ℕ} (rotation : OrthogonalGroup ambient)
    {polynomial : SphereCoordinateMvPolynomial ambient}
    (hpolynomial : polynomial.IsHomogeneous degree) :
    (orthogonalPolynomialSubstitution rotation polynomial).IsHomogeneous degree := by
  unfold orthogonalPolynomialSubstitution MvPolynomial.bind₁
  simpa using hpolynomial.aeval
    (orthogonalCoordinateLinearPolynomial rotation)
    (orthogonalCoordinateLinearPolynomial_isHomogeneous rotation)

theorem orthogonalPolynomialSubstitution_mem_harmonic
    {ambient degree : ℕ} (rotation : OrthogonalGroup ambient)
    {polynomial : SphereCoordinateMvPolynomial ambient}
    (hpolynomial : polynomial ∈
      harmonicHomogeneousPolynomialSpace ambient degree) :
    orthogonalPolynomialSubstitution rotation polynomial ∈
      harmonicHomogeneousPolynomialSpace ambient degree := by
  rw [mem_harmonicHomogeneousPolynomialSpace] at hpolynomial ⊢
  constructor
  · exact orthogonalPolynomialSubstitution_isHomogeneous rotation hpolynomial.1
  · rw [polynomialLaplacian_orthogonalPolynomialSubstitution, hpolynomial.2,
      show orthogonalPolynomialSubstitution rotation 0 = 0 by
        simp [orthogonalPolynomialSubstitution]]

theorem sphereOrthogonalPullback_mem_harmonicSphereFunctionSpace
    {ambient degree : ℕ} (rotation : OrthogonalGroup ambient)
    {function : C(UnitSphere ambient, ℝ)}
    (hfunction : function ∈ harmonicSphereFunctionSpace ambient degree) :
    sphereOrthogonalPullback rotation function ∈
      harmonicSphereFunctionSpace ambient degree := by
  rcases hfunction with ⟨polynomial, rfl⟩
  let substituted : harmonicHomogeneousPolynomialSpace ambient degree :=
    ⟨orthogonalPolynomialSubstitution rotation polynomial.1,
      orthogonalPolynomialSubstitution_mem_harmonic rotation polynomial.2⟩
  refine ⟨substituted, ?_⟩
  apply ContinuousMap.ext
  intro direction
  exact eval_orthogonalPolynomialSubstitution
    rotation polynomial.1 direction.1

end

end Submission
