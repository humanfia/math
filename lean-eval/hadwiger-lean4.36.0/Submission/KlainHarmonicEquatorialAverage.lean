import Submission.KlainSpherePoleIntegration

open LeanEval.ConvexGeometry
open MeasureTheory Set
open scoped Classical RealInnerProductSpace

namespace Submission

noncomputable section

theorem continuous_coeff_orthogonalCoordinateLinearPolynomial
    {ambient : ℕ} (coordinate : Fin ambient)
    (exponent : Fin ambient →₀ ℕ) :
    Continuous (fun rotation : OrthogonalGroup ambient =>
      (orthogonalCoordinateLinearPolynomial rotation coordinate).coeff exponent) := by
  unfold orthogonalCoordinateLinearPolynomial
  simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_mul,
    MvPolynomial.coeff_C, MvPolynomial.coeff_X]
  apply continuous_finsetSum
  intro source _
  have hentry : Continuous (fun rotation : OrthogonalGroup ambient =>
      rotation.1 coordinate source) :=
    (continuous_apply source).comp
      ((continuous_apply coordinate).comp continuous_subtype_val)
  apply continuous_finsetSum
  intro pair _
  split_ifs <;> first | exact hentry.mul continuous_const | exact continuous_const

theorem continuous_coeff_orthogonalPolynomialSubstitution
    {ambient : ℕ} (polynomial : SphereCoordinateMvPolynomial ambient) :
    ∀ exponent : Fin ambient →₀ ℕ,
      Continuous (fun rotation : OrthogonalGroup ambient =>
        (orthogonalPolynomialSubstitution rotation polynomial).coeff exponent) := by
  induction polynomial using MvPolynomial.induction_on with
  | C scalar =>
      intro exponent
      simp [orthogonalPolynomialSubstitution]
      fun_prop
  | add first second hfirst hsecond =>
      intro exponent
      simp only [orthogonalPolynomialSubstitution, map_add,
        MvPolynomial.coeff_add]
      exact (hfirst exponent).add (hsecond exponent)
  | mul_X polynomial coordinate hpolynomial =>
      intro exponent
      simp only [orthogonalPolynomialSubstitution, map_mul,
        MvPolynomial.bind₁_X_right, MvPolynomial.coeff_mul]
      apply continuous_finsetSum
      intro pair _
      exact (hpolynomial pair.1).mul
        (continuous_coeff_orthogonalCoordinateLinearPolynomial
          coordinate pair.2)

noncomputable def orthogonalHaarAveragePolynomial
    (ambient degree : ℕ) (polynomial : SphereCoordinateMvPolynomial ambient) :
    SphereCoordinateMvPolynomial ambient :=
  ∑ exponent : SphereBoundedExponent ambient degree,
    MvPolynomial.monomial exponent.toFinsupp
      (∫ rotation : OrthogonalGroup ambient,
        (orthogonalPolynomialSubstitution rotation polynomial).coeff
          exponent.toFinsupp
        ∂orthogonalProbabilityMeasure ambient)

theorem orthogonalHaarAveragePolynomial_mem_restrictTotalDegree
    (ambient degree : ℕ) (polynomial : SphereCoordinateMvPolynomial ambient) :
    orthogonalHaarAveragePolynomial ambient degree polynomial ∈
      MvPolynomial.restrictTotalDegree (Fin ambient) ℝ degree := by
  apply Submodule.sum_mem
  intro exponent _
  rw [MvPolynomial.mem_restrictTotalDegree]
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by
    change exponent.toFinsupp.sum (fun _ power => power) ≤ degree
    rw [SphereBoundedExponent.toFinsupp_sum]
    exact exponent.2)

theorem coeff_orthogonalHaarAveragePolynomial
    {ambient degree : ℕ} (polynomial : SphereCoordinateMvPolynomial ambient)
    (exponent : Fin ambient →₀ ℕ)
    (hexponent : exponent.sum (fun _ power => power) ≤ degree) :
    (orthogonalHaarAveragePolynomial ambient degree polynomial).coeff exponent =
      ∫ rotation : OrthogonalGroup ambient,
        (orthogonalPolynomialSubstitution rotation polynomial).coeff exponent
          ∂orthogonalProbabilityMeasure ambient := by
  let bounded := SphereBoundedExponent.ofFinsupp exponent hexponent
  rw [orthogonalHaarAveragePolynomial, MvPolynomial.coeff_sum,
    Finset.sum_eq_single bounded]
  · rw [MvPolynomial.coeff_monomial,
      SphereBoundedExponent.toFinsupp_ofFinsupp]
    simp
  · intro other _ hne
    have hconverted : other.toFinsupp ≠ exponent := by
      intro heq
      apply hne
      apply SphereBoundedExponent.toFinsupp_injective
      rw [heq]
      exact (SphereBoundedExponent.toFinsupp_ofFinsupp
        exponent hexponent).symm
    simp [MvPolynomial.coeff_monomial, hconverted]
  · simp

theorem eval_orthogonalHaarAveragePolynomial
    {ambient degree : ℕ} (polynomial : SphereCoordinateMvPolynomial ambient)
    (hdegree : polynomial ∈
      MvPolynomial.restrictTotalDegree (Fin ambient) ℝ degree)
    (vector : E ambient) :
    MvPolynomial.eval vector
        (orthogonalHaarAveragePolynomial ambient degree polynomial) =
      ∫ rotation : OrthogonalGroup ambient,
        MvPolynomial.eval vector
          (orthogonalPolynomialSubstitution rotation polynomial)
          ∂orthogonalProbabilityMeasure ambient := by
  rw [orthogonalHaarAveragePolynomial, map_sum]
  simp_rw [MvPolynomial.eval_monomial]
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum Finset.univ]
  · apply integral_congr_ae
    filter_upwards with rotation
    have hsubstituted : orthogonalPolynomialSubstitution rotation polynomial ∈
        MvPolynomial.restrictTotalDegree (Fin ambient) ℝ degree :=
      by
        rw [MvPolynomial.mem_restrictTotalDegree]
        exact (MvPolynomial.totalDegree_bind₁_le
          (orthogonalCoordinateLinearPolynomial rotation)
          (orthogonalCoordinateLinearPolynomial_totalDegree_le rotation)
          polynomial).trans
            ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp hdegree)
    have hreconstruct := congrArg (MvPolynomial.eval vector)
      (sum_sphereBounded_monomial_coeff_eq
        (orthogonalPolynomialSubstitution rotation polynomial) hsubstituted)
    simpa only [map_sum, MvPolynomial.eval_monomial] using hreconstruct
  · intro exponent _
    apply integrableOn_univ.mp
    exact ((continuous_coeff_orthogonalPolynomialSubstitution polynomial
      exponent.toFinsupp).mul continuous_const).continuousOn
        |>.integrableOn_compact
          (μ := orthogonalProbabilityMeasure ambient) isCompact_univ

theorem orthogonalHaarAveragePolynomial_isHomogeneous
    {ambient degree : ℕ} {polynomial : SphereCoordinateMvPolynomial ambient}
    (hpolynomial : polynomial.IsHomogeneous degree) :
    (orthogonalHaarAveragePolynomial ambient degree polynomial).IsHomogeneous
      degree := by
  intro exponent hexponent
  have hexponentDegree :
      exponent.sum (fun _ power => power) ≤ degree :=
    (MvPolynomial.le_totalDegree
      (MvPolynomial.mem_support_iff.mpr hexponent)).trans
      ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp
        (orthogonalHaarAveragePolynomial_mem_restrictTotalDegree
          ambient degree polynomial))
  by_contra hdegree
  have hdegree' : Finsupp.degree exponent ≠ degree := by
    rw [Finsupp.degree_eq_sum]
    rw [Finsupp.weight_apply] at hdegree
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdegree
    rw [Finsupp.sum_fintype exponent (fun _ power => power)
      (fun _ => rfl)] at hdegree
    simpa using hdegree
  have hcoeff :
      (orthogonalHaarAveragePolynomial ambient degree polynomial).coeff
        exponent = 0 := by
    rw [coeff_orthogonalHaarAveragePolynomial polynomial exponent
      hexponentDegree]
    apply integral_eq_zero_of_ae
    filter_upwards with rotation
    exact (orthogonalPolynomialSubstitution_isHomogeneous rotation hpolynomial)
      |>.coeff_eq_zero hdegree'
  exact hexponent hcoeff

theorem orthogonalPolynomialSubstitution_orthogonalHaarAveragePolynomial
    {ambient degree : ℕ} (rotation : OrthogonalGroup ambient)
    {polynomial : SphereCoordinateMvPolynomial ambient}
    (hpolynomial : polynomial.IsHomogeneous degree) :
    orthogonalPolynomialSubstitution rotation
        (orthogonalHaarAveragePolynomial ambient degree polynomial) =
      orthogonalHaarAveragePolynomial ambient degree polynomial := by
  have havg := orthogonalHaarAveragePolynomial_isHomogeneous hpolynomial
  have hdegree : polynomial ∈
      MvPolynomial.restrictTotalDegree (Fin ambient) ℝ degree := by
    rw [MvPolynomial.mem_restrictTotalDegree]
    exact hpolynomial.totalDegree_le
  apply (orthogonalPolynomialSubstitution_isHomogeneous rotation havg).funext havg
  intro vector
  change MvPolynomial.eval (WithLp.toLp 2 vector)
      (orthogonalPolynomialSubstitution rotation
        (orthogonalHaarAveragePolynomial ambient degree polynomial)) =
    MvPolynomial.eval (WithLp.toLp 2 vector)
      (orthogonalHaarAveragePolynomial ambient degree polynomial)
  rw [eval_orthogonalPolynomialSubstitution,
    eval_orthogonalHaarAveragePolynomial polynomial hdegree,
    eval_orthogonalHaarAveragePolynomial polynomial hdegree]
  simp_rw [eval_orthogonalPolynomialSubstitution]
  let euclidean : E ambient := WithLp.toLp 2 vector
  have hpointwise : (fun other : OrthogonalGroup ambient =>
      MvPolynomial.eval
        (orthogonalAction other (orthogonalAction rotation euclidean))
        polynomial) =
      fun other => MvPolynomial.eval vector
        (orthogonalPolynomialSubstitution (other * rotation) polynomial) := by
    funext other
    have haction :
        orthogonalAction other (orthogonalAction rotation euclidean) =
          orthogonalAction (other * rotation) euclidean := by
      rw [orthogonalAction_mul]
      rfl
    calc
      MvPolynomial.eval
          (orthogonalAction other (orthogonalAction rotation euclidean))
          polynomial =
          MvPolynomial.eval (orthogonalAction (other * rotation) euclidean)
            polynomial := by rw [haction]
      _ = MvPolynomial.eval euclidean
          (orthogonalPolynomialSubstitution (other * rotation) polynomial) :=
        (eval_orthogonalPolynomialSubstitution
          (other * rotation) polynomial euclidean).symm
      _ = MvPolynomial.eval vector
          (orthogonalPolynomialSubstitution (other * rotation) polynomial) := rfl
  rw [hpointwise]
  exact integral_orthogonalProbability_mul_right_eq
    (fun other : OrthogonalGroup ambient =>
      MvPolynomial.eval vector
        (orthogonalPolynomialSubstitution other polynomial)) rotation

theorem polynomialLaplacian_orthogonalHaarAveragePolynomial
    {ambient degree : ℕ} {polynomial : SphereCoordinateMvPolynomial ambient}
    (hpolynomial : polynomial ∈
      harmonicHomogeneousPolynomialSpace ambient degree) :
    polynomialLaplacian ambient
        (orthogonalHaarAveragePolynomial ambient degree polynomial) = 0 := by
  rw [mem_harmonicHomogeneousPolynomialSpace] at hpolynomial
  have havg := orthogonalHaarAveragePolynomial_isHomogeneous hpolynomial.1
  apply MvPolynomial.ext
  intro exponent
  rw [MvPolynomial.coeff_zero]
  unfold polynomialLaplacian
  change (∑ coordinate : Fin ambient,
        MvPolynomial.pderiv coordinate
          (MvPolynomial.pderiv coordinate
            (orthogonalHaarAveragePolynomial ambient degree polynomial))).coeff exponent = 0
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_pderiv]
  by_cases hdegree :
      exponent.sum (fun _ power => power) + 2 ≤ degree
  · have hshift (coordinate : Fin ambient) :
        (exponent + Finsupp.single coordinate 1 +
            Finsupp.single coordinate 1).sum (fun _ power => power) ≤ degree := by
      rw [Finsupp.sum_add_index', Finsupp.sum_add_index'] <;> simp
      omega
    simp_rw [coeff_orthogonalHaarAveragePolynomial polynomial _ (hshift _)]
    simp_rw [← integral_mul_const]
    rw [← integral_finsetSum Finset.univ]
    · apply integral_eq_zero_of_ae
      filter_upwards with rotation
      have hrotation := orthogonalPolynomialSubstitution_mem_harmonic
        rotation hpolynomial
      have hzero := hrotation.2
      change (∑ coordinate : Fin ambient,
        MvPolynomial.pderiv coordinate
          (MvPolynomial.pderiv coordinate
            (orthogonalPolynomialSubstitution rotation polynomial))) = 0 at hzero
      have hcoeff := congrArg (fun p : MvPolynomial _ ℝ => p.coeff exponent) hzero
      simpa only [MvPolynomial.coeff_sum, MvPolynomial.coeff_pderiv,
        AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] using hcoeff
    · intro coordinate _
      apply integrableOn_univ.mp
      exact (((continuous_coeff_orthogonalPolynomialSubstitution polynomial
        (exponent + Finsupp.single coordinate 1 +
          Finsupp.single coordinate 1)).mul continuous_const).mul
            continuous_const).continuousOn
          |>.integrableOn_compact
            (μ := orthogonalProbabilityMeasure ambient) isCompact_univ
  · have hshiftDegree (coordinate : Fin ambient) :
        Finsupp.degree (exponent + Finsupp.single coordinate 1 +
          Finsupp.single coordinate 1) ≠ degree := by
      rw [Finsupp.degree_eq_sum]
      rw [← Finsupp.sum_fintype
        (exponent + Finsupp.single coordinate 1 +
          Finsupp.single coordinate 1) (fun _ power => power) (fun _ => rfl)]
      rw [Finsupp.sum_add_index', Finsupp.sum_add_index'] <;> simp
      omega
    simp_rw [havg.coeff_eq_zero (hshiftDegree _), zero_mul]
    exact Finset.sum_const_zero

theorem orthogonalHaarAveragePolynomial_mem_harmonic
    {ambient degree : ℕ} {polynomial : SphereCoordinateMvPolynomial ambient}
    (hpolynomial : polynomial ∈
      harmonicHomogeneousPolynomialSpace ambient degree) :
    orthogonalHaarAveragePolynomial ambient degree polynomial ∈
      harmonicHomogeneousPolynomialSpace ambient degree := by
  rw [mem_harmonicHomogeneousPolynomialSpace] at hpolynomial ⊢
  exact ⟨orthogonalHaarAveragePolynomial_isHomogeneous hpolynomial.1,
    polynomialLaplacian_orthogonalHaarAveragePolynomial hpolynomial⟩

theorem eval_unitSphere_eq_eval_pole_of_orthogonal_invariant
    {n : ℕ} {polynomial : SphereCoordinateMvPolynomial (n + 1)}
    (hinvariant : ∀ rotation : OrthogonalGroup (n + 1),
      orthogonalPolynomialSubstitution rotation polynomial = polynomial)
    (direction : UnitSphere (n + 1)) :
    MvPolynomial.eval direction.1 polynomial =
      MvPolynomial.eval (unitSpherePole n).1 polynomial := by
  obtain ⟨rotation, rfl⟩ := dualSphereOrbit_surjective n direction
  have hevaluation := congrArg (MvPolynomial.eval (unitSpherePole n).1)
    (hinvariant rotation⁻¹)
  rw [eval_orthogonalPolynomialSubstitution] at hevaluation
  simpa only [dualSphereOrbit_coe, orthogonalAction_symm] using hevaluation

theorem orthogonal_invariant_homogeneous_even_eq_radial
    {n degree half : ℕ} {polynomial : SphereCoordinateMvPolynomial (n + 1)}
    (hpolynomial : polynomial.IsHomogeneous degree)
    (hinvariant : ∀ rotation : OrthogonalGroup (n + 1),
      orthogonalPolynomialSubstitution rotation polynomial = polynomial)
    (hdegree : degree = 2 * half) :
    polynomial = squaredRadiusPolynomial (n + 1) ^ half *
      MvPolynomial.C (MvPolynomial.eval (unitSpherePole n).1 polynomial) := by
  let poleValue := MvPolynomial.eval (unitSpherePole n).1 polynomial
  have hradial :
      (squaredRadiusPolynomial (n + 1) ^ half *
        MvPolynomial.C poleValue).IsHomogeneous degree := by
    have hhomogeneous := squaredRadiusPolynomial_pow_mul_isHomogeneous
      (power := half) (MvPolynomial.isHomogeneous_C (σ := Fin (n + 1)) poleValue)
    simpa [hdegree, add_comm, mul_comm] using hhomogeneous
  apply hpolynomial.funext hradial
  intro vector
  let euclidean : E (n + 1) := WithLp.toLp 2 vector
  change MvPolynomial.eval euclidean polynomial =
    MvPolynomial.eval euclidean
      (squaredRadiusPolynomial (n + 1) ^ half *
        MvPolynomial.C poleValue)
  by_cases hvector : vector = 0
  · subst vector
    have hpole := eval_smul_of_isHomogeneous hpolynomial 0
      (unitSpherePole n).1
    change MvPolynomial.eval (0 : E (n + 1)) polynomial = _
    rw [zero_smul] at hpole
    calc
      MvPolynomial.eval (0 : E (n + 1)) polynomial =
          0 ^ degree * poleValue := by simpa [poleValue] using hpole
      _ = (‖(0 : E (n + 1))‖ ^ 2) ^ half * poleValue := by
        simp only [hdegree, norm_zero]
        rw [pow_mul]
      _ = MvPolynomial.eval (0 : E (n + 1))
          (squaredRadiusPolynomial (n + 1) ^ half *
            MvPolynomial.C poleValue) := by
        rw [map_mul, map_pow, eval_squaredRadiusPolynomial,
          MvPolynomial.eval_C]
  · let direction : UnitSphere (n + 1) :=
      ⟨‖euclidean‖⁻¹ • euclidean, by
        apply mem_sphere_zero_iff_norm.mpr
        apply norm_smul_inv_norm
        intro heq
        apply hvector
        exact (WithLp.toLp_eq_zero 2).mp heq⟩
    have hreconstruct : ‖euclidean‖ • direction.1 = euclidean := by
      change ‖euclidean‖ • (‖euclidean‖⁻¹ • euclidean) = euclidean
      rw [← mul_smul, mul_inv_cancel₀]
      · exact one_smul ℝ euclidean
      · exact norm_ne_zero_iff.mpr (by
          intro heq
          apply hvector
          exact (WithLp.toLp_eq_zero 2).mp heq)
    calc
      MvPolynomial.eval euclidean polynomial =
          MvPolynomial.eval (‖euclidean‖ • direction.1) polynomial := by
            rw [hreconstruct]
      _ = ‖euclidean‖ ^ degree * MvPolynomial.eval direction.1 polynomial :=
        eval_smul_of_isHomogeneous hpolynomial ‖euclidean‖ direction.1
      _ = ‖euclidean‖ ^ degree * poleValue := by
        rw [eval_unitSphere_eq_eval_pole_of_orthogonal_invariant hinvariant]
      _ = MvPolynomial.eval euclidean
          (squaredRadiusPolynomial (n + 1) ^ half *
            MvPolynomial.C poleValue) := by
        rw [map_mul, map_pow, eval_squaredRadiusPolynomial,
          MvPolynomial.eval_C]
        simp only [hdegree]
        rw [pow_mul]

theorem orthogonal_invariant_homogeneous_odd_eq_zero
    {n degree : ℕ} {polynomial : SphereCoordinateMvPolynomial (n + 1)}
    (hpolynomial : polynomial.IsHomogeneous degree)
    (hinvariant : ∀ rotation : OrthogonalGroup (n + 1),
      orthogonalPolynomialSubstitution rotation polynomial = polynomial)
    (hdegree : Odd degree) :
    polynomial = 0 := by
  let poleValue := MvPolynomial.eval (unitSpherePole n).1 polynomial
  have hnegSphere := eval_unitSphere_eq_eval_pole_of_orthogonal_invariant
    hinvariant (unitSphereNeg (unitSpherePole n))
  have hnegHomogeneous := eval_neg_of_isHomogeneous hpolynomial
    (unitSpherePole n).1
  have hpoleZero : poleValue = 0 := by
    rw [unitSphereNeg_coe, hnegHomogeneous, Odd.neg_one_pow hdegree] at hnegSphere
    dsimp only [poleValue]
    linarith
  apply hpolynomial.eq_zero_of_forall_eval_eq_zero
  intro vector
  let euclidean : E (n + 1) := WithLp.toLp 2 vector
  change MvPolynomial.eval euclidean polynomial = 0
  by_cases hvector : vector = 0
  · subst vector
    have hpositive : 0 < degree := Odd.pos hdegree
    have hpole := eval_smul_of_isHomogeneous hpolynomial 0
      (unitSpherePole n).1
    rw [zero_smul, zero_pow (Nat.ne_of_gt hpositive), zero_mul] at hpole
    simpa [euclidean] using hpole
  · let direction : UnitSphere (n + 1) :=
      ⟨‖euclidean‖⁻¹ • euclidean, by
        apply mem_sphere_zero_iff_norm.mpr
        apply norm_smul_inv_norm
        intro heq
        apply hvector
        exact (WithLp.toLp_eq_zero 2).mp heq⟩
    have hreconstruct : ‖euclidean‖ • direction.1 = euclidean := by
      change ‖euclidean‖ • (‖euclidean‖⁻¹ • euclidean) = euclidean
      rw [← mul_smul, mul_inv_cancel₀]
      · exact one_smul ℝ euclidean
      · exact norm_ne_zero_iff.mpr (by
          intro heq
          apply hvector
          exact (WithLp.toLp_eq_zero 2).mp heq)
    calc
      MvPolynomial.eval euclidean polynomial =
          MvPolynomial.eval (‖euclidean‖ • direction.1) polynomial := by
        rw [hreconstruct]
      _ = ‖euclidean‖ ^ degree * MvPolynomial.eval direction.1 polynomial :=
        eval_smul_of_isHomogeneous hpolynomial ‖euclidean‖ direction.1
      _ = ‖euclidean‖ ^ degree * poleValue := by
        rw [eval_unitSphere_eq_eval_pole_of_orthogonal_invariant hinvariant]
      _ = 0 := by rw [hpoleZero, mul_zero]

theorem orthogonal_invariant_harmonic_eq_zero
    {n degree : ℕ} {polynomial : SphereCoordinateMvPolynomial (n + 1)}
    (hpositive : 0 < degree)
    (hpolynomial : polynomial ∈
      harmonicHomogeneousPolynomialSpace (n + 1) degree)
    (hinvariant : ∀ rotation : OrthogonalGroup (n + 1),
      orthogonalPolynomialSubstitution rotation polynomial = polynomial) :
    polynomial = 0 := by
  rw [mem_harmonicHomogeneousPolynomialSpace] at hpolynomial
  rcases Nat.even_or_odd degree with heven | hodd
  · rcases heven with ⟨half, hdegree⟩
    have hdegree' : degree = 2 * half := by omega
    have hhalf : 0 < half := by omega
    have hradial := orthogonal_invariant_homogeneous_even_eq_radial
      hpolynomial.1 hinvariant hdegree'
    let poleValue := MvPolynomial.eval (unitSpherePole n).1 polynomial
    have hlaplacian := congrArg (polynomialLaplacian (n + 1)) hradial
    rw [hpolynomial.2] at hlaplacian
    change 0 = polynomialLaplacian (n + 1)
      (squaredRadiusPolynomial (n + 1) ^ half * MvPolynomial.C poleValue)
      at hlaplacian
    rw [polynomialLaplacian_squaredRadius_pow_mul_of_isHomogeneous
      (MvPolynomial.isHomogeneous_C (σ := Fin (n + 1)) poleValue) half]
      at hlaplacian
    simp only [polynomialLaplacian_apply, MvPolynomial.pderiv_C, map_zero,
      Finset.sum_const_zero, mul_zero, add_zero] at hlaplacian
    have heval := congrArg (MvPolynomial.eval (unitSpherePole n).1) hlaplacian
    simp only [map_zero, map_nsmul, map_mul, map_pow,
      eval_squaredRadiusPolynomial_unitSphere, one_pow, one_mul,
      MvPolynomial.eval_C] at heval
    let coefficient : ℕ := 2 * half * (n + 1 + 2 * (half - 1))
    have hcoefficient : 0 < coefficient := by
      dsimp only [coefficient]
      positivity
    have hpoleValue : poleValue = 0 := by
      rw [nsmul_eq_mul] at heval
      change 0 = (coefficient : ℝ) * poleValue at heval
      have hcast : (coefficient : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcoefficient)
      exact (mul_eq_zero.mp heval.symm).resolve_left hcast
    rw [hradial, show MvPolynomial.eval (unitSpherePole n).1 polynomial = 0
      by exact hpoleValue]
    simp
  · exact orthogonal_invariant_homogeneous_odd_eq_zero
      hpolynomial.1 hinvariant hodd

theorem continuous_eval_orthogonalPolynomialSubstitution
    {ambient : ℕ} (polynomial : SphereCoordinateMvPolynomial ambient) :
    Continuous (fun pair : UnitSphere ambient × OrthogonalGroup ambient =>
      MvPolynomial.eval pair.1.1
        (orthogonalPolynomialSubstitution pair.2 polynomial)) := by
  have haction : Continuous
      (fun pair : UnitSphere ambient × OrthogonalGroup ambient =>
        orthogonalAction pair.2 pair.1.1) := by
    rw [show (fun pair : UnitSphere ambient × OrthogonalGroup ambient =>
        orthogonalAction pair.2 pair.1.1) =
        fun pair => WithLp.toLp 2 (fun coordinate : Fin ambient =>
          ∑ source : Fin ambient,
            pair.2.1 coordinate source * pair.1.1 source) by
      funext pair
      rw [orthogonalAction_apply]
      rfl]
    apply (PiLp.continuous_toLp 2 (fun _ : Fin ambient => ℝ)).comp
    apply continuous_pi
    intro coordinate
    apply continuous_finsetSum
    intro source _
    have hentry : Continuous
        (fun pair : UnitSphere ambient × OrthogonalGroup ambient =>
          pair.2.1 coordinate source) := by
      have hrotation : Continuous
          (fun rotation : OrthogonalGroup ambient =>
            rotation.1 coordinate source) :=
        (continuous_apply source).comp
          ((continuous_apply coordinate).comp continuous_subtype_val)
      exact hrotation.comp continuous_snd
    have hcoordinate : Continuous
        (fun pair : UnitSphere ambient × OrthogonalGroup ambient =>
          pair.1.1 source) := by
      fun_prop
    exact hentry.mul hcoordinate
  have hevaluation : (fun pair : UnitSphere ambient × OrthogonalGroup ambient =>
      MvPolynomial.eval pair.1.1
        (orthogonalPolynomialSubstitution pair.2 polynomial)) =
      fun pair => MvPolynomial.eval (orthogonalAction pair.2 pair.1.1) polynomial := by
    funext pair
    exact eval_orthogonalPolynomialSubstitution pair.2 polynomial pair.1.1
  rw [hevaluation]
  exact (MvPolynomial.continuous_eval polynomial).comp
    ((PiLp.continuous_ofLp 2 (fun _ : Fin ambient => ℝ)).comp haction)

theorem integral_sphereSurfaceMeasure_orthogonalHaarAveragePolynomial
    {ambient degree : ℕ} (polynomial : SphereCoordinateMvPolynomial ambient)
    (hdegree : polynomial ∈
      MvPolynomial.restrictTotalDegree (Fin ambient) ℝ degree) :
    (∫ direction : UnitSphere ambient,
      MvPolynomial.eval direction.1
        (orthogonalHaarAveragePolynomial ambient degree polynomial)
        ∂sphereSurfaceMeasure ambient) =
      ∫ direction : UnitSphere ambient,
        MvPolynomial.eval direction.1 polynomial
        ∂sphereSurfaceMeasure ambient := by
  letI : IsFiniteMeasure (sphereSurfaceMeasure ambient) := by
    unfold sphereSurfaceMeasure
    infer_instance
  let integrand : UnitSphere ambient × OrthogonalGroup ambient → ℝ :=
    fun pair => MvPolynomial.eval pair.1.1
      (orthogonalPolynomialSubstitution pair.2 polynomial)
  have hintegrable : Integrable integrand
      ((sphereSurfaceMeasure ambient).prod
        (orthogonalProbabilityMeasure ambient)) := by
    apply integrableOn_univ.mp
    exact (continuous_eval_orthogonalPolynomialSubstitution polynomial).continuousOn
      |>.integrableOn_compact
        (μ := (sphereSurfaceMeasure ambient).prod
          (orthogonalProbabilityMeasure ambient)) isCompact_univ
  calc
    (∫ direction : UnitSphere ambient,
        MvPolynomial.eval direction.1
          (orthogonalHaarAveragePolynomial ambient degree polynomial)
          ∂sphereSurfaceMeasure ambient) =
        ∫ direction : UnitSphere ambient,
          ∫ rotation : OrthogonalGroup ambient,
            integrand (direction, rotation)
            ∂orthogonalProbabilityMeasure ambient
          ∂sphereSurfaceMeasure ambient := by
      apply integral_congr_ae
      filter_upwards with direction
      exact eval_orthogonalHaarAveragePolynomial polynomial hdegree direction.1
    _ = ∫ pair, integrand pair
        ∂((sphereSurfaceMeasure ambient).prod
          (orthogonalProbabilityMeasure ambient)) :=
      (integral_prod integrand hintegrable).symm
    _ = ∫ rotation : OrthogonalGroup ambient,
        ∫ direction : UnitSphere ambient, integrand (direction, rotation)
          ∂sphereSurfaceMeasure ambient
        ∂orthogonalProbabilityMeasure ambient :=
      integral_prod_symm integrand hintegrable
    _ = ∫ rotation : OrthogonalGroup ambient,
        ∫ direction : UnitSphere ambient,
          MvPolynomial.eval direction.1 polynomial
          ∂sphereSurfaceMeasure ambient
        ∂orthogonalProbabilityMeasure ambient := by
      apply integral_congr_ae
      filter_upwards with rotation
      change (∫ direction : UnitSphere ambient,
          MvPolynomial.eval direction.1
            (orthogonalPolynomialSubstitution rotation polynomial)
            ∂sphereSurfaceMeasure ambient) = _
      simp_rw [eval_orthogonalPolynomialSubstitution]
      exact integral_sphereSurfaceMeasure_comp_orthogonalSphereAction_eq
        (sphereCoordinatePolynomialRestrictionUnbounded ambient polynomial) rotation
    _ = ∫ direction : UnitSphere ambient,
        MvPolynomial.eval direction.1 polynomial
        ∂sphereSurfaceMeasure ambient := by simp

theorem integral_sphereSurfaceMeasure_harmonic_eq_zero
    {n degree : ℕ} (hpositive : 0 < degree)
    {polynomial : SphereCoordinateMvPolynomial (n + 1)}
    (hpolynomial : polynomial ∈
      harmonicHomogeneousPolynomialSpace (n + 1) degree) :
    (∫ direction : UnitSphere (n + 1),
      MvPolynomial.eval direction.1 polynomial
      ∂sphereSurfaceMeasure (n + 1)) = 0 := by
  have havgHarmonic := orthogonalHaarAveragePolynomial_mem_harmonic hpolynomial
  have havgInvariant (rotation : OrthogonalGroup (n + 1)) :=
    orthogonalPolynomialSubstitution_orthogonalHaarAveragePolynomial
      rotation hpolynomial.1
  have havgZero := orthogonal_invariant_harmonic_eq_zero hpositive
    havgHarmonic havgInvariant
  have hdegree : polynomial ∈
      MvPolynomial.restrictTotalDegree (Fin (n + 1)) ℝ degree := by
    rw [MvPolynomial.mem_restrictTotalDegree]
    exact hpolynomial.1.totalDegree_le
  rw [← integral_sphereSurfaceMeasure_orthogonalHaarAveragePolynomial
    polynomial hdegree, havgZero]
  simp

theorem integral_sphereSurfaceMeasure_polynomialLaplacian
    {n degree : ℕ} {polynomial : SphereCoordinateMvPolynomial (n + 1)}
    (hpolynomial : polynomial.IsHomogeneous degree) :
    (∫ direction : UnitSphere (n + 1),
      MvPolynomial.eval direction.1
        (polynomialLaplacian (n + 1) polynomial)
      ∂sphereSurfaceMeasure (n + 1)) =
      (degree * (degree + n - 1) : ℕ) *
        ∫ direction : UnitSphere (n + 1),
          MvPolynomial.eval direction.1 polynomial
          ∂sphereSurfaceMeasure (n + 1) := by
  letI : IsFiniteMeasure (sphereSurfaceMeasure (n + 1)) := by
    unfold sphereSurfaceMeasure
    infer_instance
  have hintegrable (other : SphereCoordinateMvPolynomial (n + 1)) :
      Integrable (fun direction : UnitSphere (n + 1) =>
        MvPolynomial.eval direction.1 other)
        (sphereSurfaceMeasure (n + 1)) := by
    apply integrableOn_univ.mp
    exact (sphereCoordinatePolynomialRestrictionUnbounded (n + 1) other).continuous
      |>.continuousOn.integrableOn_compact
        (μ := sphereSurfaceMeasure (n + 1)) isCompact_univ
  induction degree using Nat.strong_induction_on generalizing polynomial with
  | ind degree induction =>
      by_cases hsmall : degree < 2
      · have hlaplacian :=
          polynomialLaplacian_eq_zero_of_isHomogeneous_degree_lt_two
            hpolynomial hsmall
        rw [hlaplacian]
        simp only [map_zero, integral_zero]
        interval_cases degree
        · norm_num
        · have hharmonic : polynomial ∈
              harmonicHomogeneousPolynomialSpace (n + 1) 1 := by
            rw [mem_harmonicHomogeneousPolynomialSpace]
            exact ⟨hpolynomial, hlaplacian⟩
          rw [integral_sphereSurfaceMeasure_harmonic_eq_zero
            (by omega) hharmonic]
          norm_num
      · have hdegree : 2 ≤ degree := by omega
        let harmonicPart := fischerHarmonicProjection (n + 1) degree polynomial
        let remainder := fischerRemainder (n + 1) degree polynomial
        have hharmonic : harmonicPart ∈
            harmonicHomogeneousPolynomialSpace (n + 1) degree :=
          fischerHarmonicProjection_mem (by omega) hpolynomial
        have hremainder : remainder.IsHomogeneous (degree - 2) :=
          fischerRemainder_isHomogeneous hpolynomial hdegree
        have hharmonicIntegral :
            (∫ direction : UnitSphere (n + 1),
              MvPolynomial.eval direction.1 harmonicPart
              ∂sphereSurfaceMeasure (n + 1)) = 0 :=
          integral_sphereSurfaceMeasure_harmonic_eq_zero
            (by omega) hharmonic
        have hpolynomialIntegral :
            (∫ direction : UnitSphere (n + 1),
              MvPolynomial.eval direction.1 polynomial
              ∂sphereSurfaceMeasure (n + 1)) =
            ∫ direction : UnitSphere (n + 1),
              MvPolynomial.eval direction.1 remainder
              ∂sphereSurfaceMeasure (n + 1) := by
          calc
            (∫ direction : UnitSphere (n + 1),
                MvPolynomial.eval direction.1 polynomial
                ∂sphereSurfaceMeasure (n + 1)) =
                ∫ direction : UnitSphere (n + 1),
                  (MvPolynomial.eval direction.1 harmonicPart +
                    MvPolynomial.eval direction.1 remainder)
                  ∂sphereSurfaceMeasure (n + 1) := by
              apply integral_congr_ae
              filter_upwards with direction
              exact eval_fischer_decomposition_unitSphere polynomial direction
            _ = (∫ direction : UnitSphere (n + 1),
                  MvPolynomial.eval direction.1 harmonicPart
                  ∂sphereSurfaceMeasure (n + 1)) +
                ∫ direction : UnitSphere (n + 1),
                  MvPolynomial.eval direction.1 remainder
                  ∂sphereSurfaceMeasure (n + 1) :=
              integral_add (hintegrable harmonicPart) (hintegrable remainder)
            _ = ∫ direction : UnitSphere (n + 1),
                  MvPolynomial.eval direction.1 remainder
                  ∂sphereSurfaceMeasure (n + 1) := by
              rw [hharmonicIntegral, zero_add]
        have hlaplacianDecomposition :
            polynomialLaplacian (n + 1) polynomial =
              polynomialLaplacian (n + 1)
                (squaredRadiusPolynomial (n + 1) * remainder) := by
          have hdecomposition := congrArg (polynomialLaplacian (n + 1))
            (fischer_decomposition (n + 1) degree polynomial)
          change polynomialLaplacian (n + 1) polynomial = _
          rw [map_add, hharmonic.2, zero_add] at hdecomposition
          exact hdecomposition
        have hinduction := induction (degree - 2) (by omega) hremainder
        have hcoefficient :
            (2 * (n + 1) + 4 * (degree - 2)) +
                (degree - 2) * (degree - 2 + n - 1) =
              degree * (degree + n - 1) := by
          by_cases hzero : degree - 2 + n = 0
          · have hdegreeTwo : degree = 2 := by omega
            have hnZero : n = 0 := by omega
            simp [hdegreeTwo, hnZero]
          · have hdegreeSplit : degree = degree - 2 + 2 := by omega
            have htailSplit : degree - 2 + n - 1 + 1 = degree - 2 + n := by
              omega
            have htargetSplit : degree + n - 1 = degree - 2 + n + 1 := by
              omega
            nlinarith
        rw [hlaplacianDecomposition,
          polynomialLaplacian_squaredRadius_mul_of_isHomogeneous hremainder]
        simp_rw [map_add, map_nsmul, map_mul,
          eval_squaredRadiusPolynomial_unitSphere, one_mul]
        have hfirstIntegrable : Integrable
            (fun direction : UnitSphere (n + 1) =>
              (2 * (n + 1) + 4 * (degree - 2)) •
                MvPolynomial.eval direction.1 remainder)
            (sphereSurfaceMeasure (n + 1)) := by
          simpa only [nsmul_eq_mul] using
            (hintegrable remainder).const_mul
              (2 * (n + 1) + 4 * (degree - 2) : ℕ)
        rw [integral_add hfirstIntegrable
          (hintegrable (polynomialLaplacian (n + 1) remainder))]
        simp only [nsmul_eq_mul]
        rw [integral_const_mul, hinduction, hpolynomialIntegral]
        rw [← add_mul]
        congr 1
        exact_mod_cast hcoefficient

def poleCoordinateCoefficient {n : ℕ}
    (polynomial : SphereCoordinateMvPolynomial (n + 2)) (power : ℕ) :
    SphereCoordinateMvPolynomial (n + 1) :=
  (MvPolynomial.finSuccEquiv ℝ (n + 1) polynomial).coeff power

theorem poleCoordinateCoefficient_isHomogeneous
    {n degree : ℕ} {polynomial : SphereCoordinateMvPolynomial (n + 2)}
    (hpolynomial : polynomial.IsHomogeneous degree) {power : ℕ}
    (hpower : power ≤ degree) :
    (poleCoordinateCoefficient polynomial power).IsHomogeneous (degree - power) := by
  exact hpolynomial.finSuccEquiv_coeff_isHomogeneous power (degree - power)
    (Nat.add_sub_of_le hpower)

theorem eval_eq_sum_poleCoordinateCoefficient
    {n degree : ℕ} {polynomial : SphereCoordinateMvPolynomial (n + 2)}
    (hpolynomial : polynomial.IsHomogeneous degree)
    (pole : ℝ) (tail : E (n + 1)) :
    MvPolynomial.eval (Fin.cons pole tail) polynomial =
      ∑ power ∈ Finset.range (degree + 1),
        pole ^ power *
          MvPolynomial.eval tail (poleCoordinateCoefficient polynomial power) := by
  have hdegree :
      (MvPolynomial.finSuccEquiv ℝ (n + 1) polynomial).natDegree < degree + 1 := by
    by_cases hzero : polynomial = 0
    · simp [hzero]
    · rw [MvPolynomial.natDegree_finSuccEquiv]
      have hdegreeOf := MvPolynomial.degreeOf_le_totalDegree polynomial 0
      rw [hpolynomial.totalDegree hzero] at hdegreeOf
      omega
  rw [MvPolynomial.eval_eq_eval_mv_eval', Polynomial.eval_map,
    Polynomial.eval₂_eq_sum_range' (MvPolynomial.eval tail) hdegree]
  apply Finset.sum_congr rfl
  intro power _
  simp only [poleCoordinateCoefficient]
  ring

theorem polynomialLaplacian_poleCoordinateCoefficient
    {n : ℕ} {polynomial : SphereCoordinateMvPolynomial (n + 2)}
    (hharmonic : polynomialLaplacian (n + 2) polynomial = 0)
    (power : ℕ) :
    polynomialLaplacian (n + 1)
        (poleCoordinateCoefficient polynomial power) +
      ((power + 2) * (power + 1)) •
        poleCoordinateCoefficient polynomial (power + 2) = 0 := by
  apply MvPolynomial.ext
  intro exponent
  have hpoleShift :
      Finsupp.cons power exponent + Finsupp.single 0 1 +
          Finsupp.single 0 1 =
        Finsupp.cons (power + 2) exponent := by
    ext coordinate
    refine Fin.cases ?_ (fun tailCoordinate => ?_) coordinate
    · simp
    · simp
  have htailShift (coordinate : Fin (n + 1)) :
      Finsupp.cons power exponent + Finsupp.single coordinate.succ 1 +
          Finsupp.single coordinate.succ 1 =
        Finsupp.cons power
          (exponent + Finsupp.single coordinate 1 +
            Finsupp.single coordinate 1) := by
    ext fullCoordinate
    refine Fin.cases ?_ (fun tailCoordinate => ?_) fullCoordinate
    · simp
    · by_cases heq : coordinate = tailCoordinate
      · subst tailCoordinate
        simp
      · simp [Ne.symm heq]
  have hcoefficient := congrArg
    (fun p : MvPolynomial _ ℝ => p.coeff (Finsupp.cons power exponent)) hharmonic
  simp only [polynomialLaplacian_apply, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
    Pi.zero_apply] at hcoefficient
  rw [Fin.sum_univ_succ] at hcoefficient
  simp only [hpoleShift, htailShift] at hcoefficient
  simp only [Finsupp.add_apply, Finsupp.cons_zero, Finsupp.cons_succ,
    Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one] at hcoefficient
  simp only [polynomialLaplacian_apply, MvPolynomial.coeff_add,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_pderiv,
    AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  rw [MvPolynomial.coeff_smul]
  simp only [poleCoordinateCoefficient]
  simp_rw [MvPolynomial.finSuccEquiv_coeff_coeff]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add,
    Nat.cast_one]
  simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
    add_comm power 2]
  rw [add_comm power 2] at hcoefficient
  ring_nf at hcoefficient ⊢
  exact hcoefficient

noncomputable def poleCoordinateIntegral {n : ℕ}
    (polynomial : SphereCoordinateMvPolynomial (n + 2)) (power : ℕ) : ℝ :=
  ∫ direction : UnitSphere (n + 1),
    MvPolynomial.eval direction.1
      (poleCoordinateCoefficient polynomial power)
    ∂sphereSurfaceMeasure (n + 1)

theorem poleCoordinateIntegral_recurrence
    {n degree : ℕ} {polynomial : SphereCoordinateMvPolynomial (n + 2)}
    (hpolynomial : polynomial ∈
      harmonicHomogeneousPolynomialSpace (n + 2) degree)
    {power : ℕ} (hpower : power ≤ degree) :
    ((power + 2) * (power + 1) : ℕ) *
        poleCoordinateIntegral polynomial (power + 2) =
      -((degree - power) * (degree - power + n - 1) : ℕ) *
        poleCoordinateIntegral polynomial power := by
  letI : IsFiniteMeasure (sphereSurfaceMeasure (n + 1)) := by
    unfold sphereSurfaceMeasure
    infer_instance
  have hcoefficientHomogeneous := poleCoordinateCoefficient_isHomogeneous
    hpolynomial.1 hpower
  have hlaplacianIntegral :=
    integral_sphereSurfaceMeasure_polynomialLaplacian
      hcoefficientHomogeneous
  have hcoefficientRelation := polynomialLaplacian_poleCoordinateCoefficient
    hpolynomial.2 power
  have hlaplacianEq :
      polynomialLaplacian (n + 1)
          (poleCoordinateCoefficient polynomial power) =
        -(((power + 2) * (power + 1)) •
          poleCoordinateCoefficient polynomial (power + 2)) := by
    linear_combination hcoefficientRelation
  rw [hlaplacianEq] at hlaplacianIntegral
  simp only [map_neg, map_nsmul] at hlaplacianIntegral
  rw [integral_neg] at hlaplacianIntegral
  simp only [nsmul_eq_mul] at hlaplacianIntegral
  rw [integral_const_mul] at hlaplacianIntegral
  change -((((power + 2) * (power + 1) : ℕ) : ℝ) *
      poleCoordinateIntegral polynomial (power + 2)) =
    (((degree - power) * (degree - power + n - 1) : ℕ) : ℝ) *
      poleCoordinateIntegral polynomial power at hlaplacianIntegral
  linarith

theorem eval_zero_poleCoordinateCoefficient_of_lt
    {n degree : ℕ} {polynomial : SphereCoordinateMvPolynomial (n + 2)}
    (hpolynomial : polynomial.IsHomogeneous degree) {power : ℕ}
    (hpower : power < degree) :
    MvPolynomial.eval (0 : E (n + 1))
      (poleCoordinateCoefficient polynomial power) = 0 := by
  have hhomogeneous := poleCoordinateCoefficient_isHomogeneous hpolynomial hpower.le
  have hevaluation := eval_smul_of_isHomogeneous hhomogeneous 0
    (0 : E (n + 1))
  rw [zero_smul, zero_pow (by omega), zero_mul] at hevaluation
  exact hevaluation

theorem eval_poleCoordinateCoefficient_degree
    {n degree : ℕ} {polynomial : SphereCoordinateMvPolynomial (n + 2)}
    (hpolynomial : polynomial.IsHomogeneous degree) (tail : E (n + 1)) :
    MvPolynomial.eval tail (poleCoordinateCoefficient polynomial degree) =
      MvPolynomial.eval (unitSpherePole (n + 1)).1 polynomial := by
  have hdegreeHomogeneous := poleCoordinateCoefficient_isHomogeneous
    hpolynomial (le_refl degree)
  have hconstant := eval_smul_of_isHomogeneous hdegreeHomogeneous 0 tail
  simp only [Nat.sub_self, pow_zero, one_mul, zero_smul] at hconstant
  have hexpansion := eval_eq_sum_poleCoordinateCoefficient
    hpolynomial 1 (0 : E (n + 1))
  rw [Finset.sum_eq_single degree] at hexpansion
  · simp only [one_pow, one_mul] at hexpansion
    rw [← hconstant]
    calc
      MvPolynomial.eval (0 : E (n + 1))
          (poleCoordinateCoefficient polynomial degree) =
          MvPolynomial.eval (Fin.cons 1 (0 : E (n + 1))) polynomial :=
        hexpansion.symm
      _ = MvPolynomial.eval (unitSpherePole (n + 1)).1 polynomial := by
        have hvector : Fin.cons 1 (0 : E (n + 1)) =
            ((unitSpherePole (n + 1)).1 : Fin (n + 2) → ℝ) := by
          funext coordinate
          refine Fin.cases ?_ (fun tailCoordinate => ?_) coordinate
          · simp [unitSpherePole, EuclideanSpace.single]
          · simp [unitSpherePole, EuclideanSpace.single]
        rw [hvector]
  · intro power hpower hne
    rw [Finset.mem_range] at hpower
    have hlt : power < degree := by omega
    rw [eval_zero_poleCoordinateCoefficient_of_lt hpolynomial hlt, mul_zero]
  · simp

theorem poleCoordinateIntegral_degree
    {n degree : ℕ} {polynomial : SphereCoordinateMvPolynomial (n + 2)}
    (hpolynomial : polynomial.IsHomogeneous degree) :
    poleCoordinateIntegral polynomial degree =
      (sphereSurfaceMeasure (n + 1)).real Set.univ *
        MvPolynomial.eval (unitSpherePole (n + 1)).1 polynomial := by
  unfold poleCoordinateIntegral
  simp_rw [eval_poleCoordinateCoefficient_degree hpolynomial]
  rw [integral_const]
  rfl

theorem poleCoordinateIntegral_degree_sub_one
    {n degree : ℕ} (hpositive : 0 < degree)
    {polynomial : SphereCoordinateMvPolynomial (n + 2)}
    (hpolynomial : polynomial.IsHomogeneous degree) :
    poleCoordinateIntegral polynomial (degree - 1) = 0 := by
  have hhomogeneous := poleCoordinateCoefficient_isHomogeneous hpolynomial
    (Nat.sub_le degree 1)
  have hdegreeOne : degree - (degree - 1) = 1 := by omega
  rw [hdegreeOne] at hhomogeneous
  have hharmonic : poleCoordinateCoefficient polynomial (degree - 1) ∈
      harmonicHomogeneousPolynomialSpace (n + 1) 1 := by
    rw [mem_harmonicHomogeneousPolynomialSpace]
    exact ⟨hhomogeneous,
      polynomialLaplacian_eq_zero_of_isHomogeneous_degree_lt_two
        hhomogeneous (by omega)⟩
  exact integral_sphereSurfaceMeasure_harmonic_eq_zero (by omega) hharmonic

def normalizedZonalDropCoefficient (n degree : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | drop + 2 =>
      -(((degree - (drop + 2) + 2) *
          (degree - (drop + 2) + 1) : ℕ) : ℝ) /
        (((drop + 2) * (drop + 2 + n - 1) : ℕ) : ℝ) *
          normalizedZonalDropCoefficient n degree drop

@[simp] theorem normalizedZonalDropCoefficient_zero (n degree : ℕ) :
    normalizedZonalDropCoefficient n degree 0 = 1 := rfl

@[simp] theorem normalizedZonalDropCoefficient_one (n degree : ℕ) :
    normalizedZonalDropCoefficient n degree 1 = 0 := rfl

theorem normalizedZonalDropCoefficient_add_two (n degree drop : ℕ) :
    normalizedZonalDropCoefficient n degree (drop + 2) =
      -(((degree - (drop + 2) + 2) *
          (degree - (drop + 2) + 1) : ℕ) : ℝ) /
        (((drop + 2) * (drop + 2 + n - 1) : ℕ) : ℝ) *
          normalizedZonalDropCoefficient n degree drop := by
  rw [normalizedZonalDropCoefficient]

theorem normalizedZonalDropCoefficient_odd_eq_zero
    (n degree : ℕ) {drop : ℕ} (hdrop : Odd drop) :
    normalizedZonalDropCoefficient n degree drop = 0 := by
  induction drop using Nat.twoStepInduction with
  | zero => simp at hdrop
  | one => simp
  | more drop induction _ =>
      rw [normalizedZonalDropCoefficient_add_two, induction]
      ring
      rcases hdrop with ⟨half, hhalf⟩
      refine ⟨half - 1, ?_⟩
      omega

theorem normalizedZonalDropCoefficient_differential_recurrence
    (n degree drop : ℕ) :
    (((drop + 2) * (drop + 2 + n - 1) : ℕ) : ℝ) *
        normalizedZonalDropCoefficient n degree (drop + 2) =
      -(((degree - (drop + 2) + 2) *
          (degree - (drop + 2) + 1) : ℕ) : ℝ) *
        normalizedZonalDropCoefficient n degree drop := by
  rw [normalizedZonalDropCoefficient_add_two]
  have hdenominator :
      (((drop + 2) * (drop + 2 + n - 1) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (by omega) (by omega)
  field_simp [hdenominator]

noncomputable def normalizedZonalAngularFunction
    (n degree : ℕ) (angle : ℝ) : ℝ :=
  ∑ power ∈ Finset.range (degree + 1),
    normalizedZonalDropCoefficient n degree (degree - power) *
      Real.cos angle ^ power * Real.sin angle ^ (degree - power)

@[simp] theorem normalizedZonalAngularFunction_zero (n degree : ℕ) :
    normalizedZonalAngularFunction n degree 0 = 1 := by
  rw [normalizedZonalAngularFunction, Finset.sum_eq_single degree]
  · simp
  · intro power hpower hne
    rw [Finset.mem_range] at hpower
    have hpositive : 0 < degree - power := by omega
    rw [Real.sin_zero, zero_pow (Nat.ne_of_gt hpositive)]
    ring
  · simp

theorem poleCoordinateIntegral_eq_normalizedZonalDropCoefficient
    {n degree : ℕ} {polynomial : SphereCoordinateMvPolynomial (n + 2)}
    (hpolynomial : polynomial ∈
      harmonicHomogeneousPolynomialSpace (n + 2) degree)
    {drop : ℕ} (hdrop : drop ≤ degree) :
    poleCoordinateIntegral polynomial (degree - drop) =
      (sphereSurfaceMeasure (n + 1)).real Set.univ *
        MvPolynomial.eval (unitSpherePole (n + 1)).1 polynomial *
          normalizedZonalDropCoefficient n degree drop := by
  induction drop using Nat.twoStepInduction with
  | zero =>
      simpa using poleCoordinateIntegral_degree hpolynomial.1
  | one =>
      rw [poleCoordinateIntegral_degree_sub_one (by omega) hpolynomial.1,
        normalizedZonalDropCoefficient_one, mul_zero]
  | more drop induction _ =>
      have hdropLe : drop ≤ degree := by omega
      let power := degree - (drop + 2)
      have hpower : power ≤ degree := Nat.sub_le degree (drop + 2)
      have hrecurrence := poleCoordinateIntegral_recurrence hpolynomial hpower
      have hpowerAddTwo : power + 2 = degree - drop := by
        dsimp only [power]
        omega
      rw [hpowerAddTwo, induction hdropLe] at hrecurrence
      have hdenominator :
          0 < (drop + 2) * (drop + 2 + n - 1) := by
        exact Nat.mul_pos (by omega) (by omega)
      have hdegreeDrop : degree - power = drop + 2 := by
        dsimp only [power]
        omega
      rw [hdegreeDrop] at hrecurrence
      rw [← hpowerAddTwo] at hrecurrence
      change poleCoordinateIntegral polynomial power = _
      rw [normalizedZonalDropCoefficient_add_two]
      have hfirstFactor :
          power + 2 = degree - (drop + 2) + 2 := rfl
      have hsecondFactor :
          power + 1 = degree - (drop + 2) + 1 := rfl
      field_simp [show
        (((drop + 2) * (drop + 2 + n - 1) : ℕ) : ℝ) ≠ 0 by
          exact_mod_cast Nat.ne_of_gt hdenominator]
      rw [← hfirstFactor, ← hsecondFactor]
      nlinarith [hrecurrence]

theorem integral_equator_harmonic_poleAngularSpherePoint
    {n degree : ℕ} {polynomial : SphereCoordinateMvPolynomial (n + 2)}
    (hpolynomial : polynomial ∈
      harmonicHomogeneousPolynomialSpace (n + 2) degree)
    (angle : ℝ) :
    (∫ direction : UnitSphere (n + 1),
      MvPolynomial.eval
        (poleAngularSpherePoint (n + 1) angle direction).1 polynomial
      ∂sphereSurfaceMeasure (n + 1)) =
      (sphereSurfaceMeasure (n + 1)).real Set.univ *
        MvPolynomial.eval (unitSpherePole (n + 1)).1 polynomial *
          ∑ power ∈ Finset.range (degree + 1),
            normalizedZonalDropCoefficient n degree (degree - power) *
              Real.cos angle ^ power * Real.sin angle ^ (degree - power) := by
  letI : IsFiniteMeasure (sphereSurfaceMeasure (n + 1)) := by
    unfold sphereSurfaceMeasure
    infer_instance
  have hintegrable (other : SphereCoordinateMvPolynomial (n + 1)) :
      Integrable (fun direction : UnitSphere (n + 1) =>
        MvPolynomial.eval direction.1 other)
        (sphereSurfaceMeasure (n + 1)) := by
    apply integrableOn_univ.mp
    exact (sphereCoordinatePolynomialRestrictionUnbounded (n + 1) other).continuous
      |>.continuousOn.integrableOn_compact
        (μ := sphereSurfaceMeasure (n + 1)) isCompact_univ
  have hevaluation (direction : UnitSphere (n + 1)) :
      MvPolynomial.eval
          (poleAngularSpherePoint (n + 1) angle direction).1 polynomial =
        ∑ power ∈ Finset.range (degree + 1),
          Real.cos angle ^ power * Real.sin angle ^ (degree - power) *
            MvPolynomial.eval direction.1
              (poleCoordinateCoefficient polynomial power) := by
    change MvPolynomial.eval
      (WithLp.toLp 2 (Fin.cons (Real.cos angle)
        (fun coordinate => Real.sin angle * direction.1 coordinate))) polynomial = _
    have hexpansion := eval_eq_sum_poleCoordinateCoefficient hpolynomial.1
      (Real.cos angle) (Real.sin angle • direction.1)
    change MvPolynomial.eval
      (Fin.cons (Real.cos angle)
        (fun coordinate => Real.sin angle * direction.1 coordinate)) polynomial = _
    have htail :
        (fun coordinate => Real.sin angle * direction.1 coordinate) =
          ((Real.sin angle • direction.1 : E (n + 1)) : Fin (n + 1) → ℝ) := rfl
    rw [htail, hexpansion]
    apply Finset.sum_congr rfl
    intro power hpower
    have hpowerLe : power ≤ degree := by
      rw [Finset.mem_range] at hpower
      omega
    rw [eval_smul_of_isHomogeneous
      (poleCoordinateCoefficient_isHomogeneous hpolynomial.1 hpowerLe)]
    ring
  calc
    (∫ direction : UnitSphere (n + 1),
        MvPolynomial.eval
          (poleAngularSpherePoint (n + 1) angle direction).1 polynomial
        ∂sphereSurfaceMeasure (n + 1)) =
        ∫ direction : UnitSphere (n + 1),
          ∑ power ∈ Finset.range (degree + 1),
            Real.cos angle ^ power * Real.sin angle ^ (degree - power) *
              MvPolynomial.eval direction.1
                (poleCoordinateCoefficient polynomial power)
          ∂sphereSurfaceMeasure (n + 1) := by
      apply integral_congr_ae
      filter_upwards with direction
      exact hevaluation direction
    _ = ∑ power ∈ Finset.range (degree + 1),
          ∫ direction : UnitSphere (n + 1),
            Real.cos angle ^ power * Real.sin angle ^ (degree - power) *
              MvPolynomial.eval direction.1
                (poleCoordinateCoefficient polynomial power)
            ∂sphereSurfaceMeasure (n + 1) := by
      apply integral_finsetSum
      intro power _
      exact (hintegrable (poleCoordinateCoefficient polynomial power)).const_mul _
    _ = ∑ power ∈ Finset.range (degree + 1),
          Real.cos angle ^ power * Real.sin angle ^ (degree - power) *
            poleCoordinateIntegral polynomial power := by
      apply Finset.sum_congr rfl
      intro power _
      rw [integral_const_mul]
      rfl
    _ = (sphereSurfaceMeasure (n + 1)).real Set.univ *
          MvPolynomial.eval (unitSpherePole (n + 1)).1 polynomial *
            ∑ power ∈ Finset.range (degree + 1),
              normalizedZonalDropCoefficient n degree (degree - power) *
                Real.cos angle ^ power * Real.sin angle ^ (degree - power) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro power hpower
      have hpowerLe : power ≤ degree := by
        rw [Finset.mem_range] at hpower
        omega
      have hrecover : degree - (degree - power) = power := by omega
      have hintegral := poleCoordinateIntegral_eq_normalizedZonalDropCoefficient
        hpolynomial (Nat.sub_le degree power)
      rw [hrecover] at hintegral
      rw [hintegral]
      ring

theorem integral_equator_harmonic_eq_normalizedZonalAngularFunction
    {n degree : ℕ} {polynomial : SphereCoordinateMvPolynomial (n + 2)}
    (hpolynomial : polynomial ∈
      harmonicHomogeneousPolynomialSpace (n + 2) degree)
    (angle : ℝ) :
    (∫ direction : UnitSphere (n + 1),
      MvPolynomial.eval
        (poleAngularSpherePoint (n + 1) angle direction).1 polynomial
      ∂sphereSurfaceMeasure (n + 1)) =
      (sphereSurfaceMeasure (n + 1)).real Set.univ *
        MvPolynomial.eval (unitSpherePole (n + 1)).1 polynomial *
          normalizedZonalAngularFunction n degree angle := by
  exact integral_equator_harmonic_poleAngularSpherePoint hpolynomial angle

end

end Submission
