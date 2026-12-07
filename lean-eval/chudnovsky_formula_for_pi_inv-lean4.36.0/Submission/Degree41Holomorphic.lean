import Submission.Degree41RootPolynomial
import Mathlib.Analysis.Analytic.IsolatedZeros

set_option warningAsError false

noncomputable section

open Complex Filter Function Manifold MatrixGroups ModularForm UpperHalfPlane
open scoped BigOperators ModularForm

namespace Degree41Analytic

open Degree41Certificate
open WeberSystemCertificate

theorem kindValue_mdifferentiable (kind : WeberKind) : MDiff (kindValue kind) := by
  cases kind with
  | f => exact WeberSystemCertificate.weberF_mdifferentiable
  | f1 => exact WeberSystemCertificate.weberF1_mdifferentiable
  | f2 => exact WeberSystemCertificate.weberF2_mdifferentiable

theorem stateValue_mdifferentiable (s : WeberState) : MDiff (stateValue s) := by
  unfold stateValue
  exact mdifferentiable_const.mul (kindValue_mdifferentiable s.1)

theorem repArg_mdifferentiable (r : RootRep) : MDiff (repArg r) := by
  cases r with
  | none =>
      unfold repArg
      exact mdifferentiable_const.mul UpperHalfPlane.mdifferentiable_coe
  | some nu =>
      unfold repArg
      exact (UpperHalfPlane.mdifferentiable_coe.add mdifferentiable_const).div
        mdifferentiable_const (fun _ => by norm_num)

theorem repPoint_eq_ofComplex (r : RootRep) :
    repPoint r = fun z => UpperHalfPlane.ofComplex (repArg r z) := by
  funext z
  simpa [repPoint] using
    (UpperHalfPlane.ofComplex_apply_of_im_pos (repArg_mem r z)).symm

theorem repPoint_mdifferentiable (r : RootRep) : MDiff (repPoint r) := by
  rw [repPoint_eq_ofComplex]
  intro z
  simpa [Function.comp_def] using
    (UpperHalfPlane.mdifferentiableAt_ofComplex (repArg_mem r z)).comp z
      (repArg_mdifferentiable r z)

theorem rootValue_mdifferentiable (s : WeberState) (r : RootRep) :
    MDiff (rootValue s r) := by
  change MDiff (fun z => stateValue (scaledState s) (repPoint r z))
  exact (stateValue_mdifferentiable (scaledState s)).comp (repPoint_mdifferentiable r)

theorem recordPolynomialCoefficient_mdifferentiable
    (rs : List WeberRecord) (j : Nat) (s : WeberState) :
    MDiff (fun z => (recordPolynomialOfRecords rs (stateValue s z)).coeff j) := by
  induction rs with
  | nil =>
      simp only [recordPolynomialOfRecords, Polynomial.coeff_zero]
      exact mdifferentiable_const
  | cons r rs ih =>
      simp only [recordPolynomialOfRecords, Polynomial.coeff_add,
        recordPolynomialTerm, Polynomial.coeff_C_mul]
      exact (((mdifferentiable_const.mul
        ((stateValue_mdifferentiable s).pow r.1)).mul mdifferentiable_const).add ih)

theorem candidateCoefficient_mdifferentiable (j : Nat) (s : WeberState) :
    MDiff (fun z => (candidatePolynomial s z).coeff j) := by
  simpa only [candidatePolynomial_eq_records] using
    recordPolynomialCoefficient_mdifferentiable phi41ExpandedRecords j s

theorem rootFinsetCoefficient_mdifferentiable
    (u : Finset RootRep) (j : Nat) (s : WeberState) :
    MDiff (fun z : ℍ =>
      AddMonoidAlgebra.coeff
        (u.prod (fun r => (Polynomial.X : Polynomial ℂ) -
          Polynomial.C (rootValue s r z))) j) := by
  induction u using Finset.induction_on generalizing j with
  | empty =>
      simp only [Finset.prod_empty, Polynomial.coeff_one]
      exact mdifferentiable_const
  | @insert a u ha ih =>
      cases j with
      | zero =>
          have heq :
              (fun z : ℍ =>
                AddMonoidAlgebra.coeff ((insert a u).prod (fun r =>
                  (Polynomial.X : Polynomial ℂ) - Polynomial.C (rootValue s r z))) 0) =
              (fun z : ℍ => -rootValue s a z *
                AddMonoidAlgebra.coeff (u.prod (fun r =>
                  (Polynomial.X : Polynomial ℂ) - Polynomial.C (rootValue s r z))) 0) := by
            funext z
            rw [Finset.prod_insert ha, Polynomial.mul_coeff_zero]
            simp
          rw [heq]
          exact (rootValue_mdifferentiable s a).neg.mul (ih 0)
      | succ j =>
          have heq :
              (fun z : ℍ =>
                AddMonoidAlgebra.coeff ((insert a u).prod (fun r =>
                  (Polynomial.X : Polynomial ℂ) - Polynomial.C (rootValue s r z))) (j + 1)) =
              (fun z : ℍ =>
                AddMonoidAlgebra.coeff (u.prod (fun r =>
                  (Polynomial.X : Polynomial ℂ) - Polynomial.C (rootValue s r z))) j -
                rootValue s a z *
                  AddMonoidAlgebra.coeff (u.prod (fun r =>
                    (Polynomial.X : Polynomial ℂ) - Polynomial.C (rootValue s r z))) (j + 1)) := by
            funext z
            rw [Finset.prod_insert ha, Polynomial.coeff_X_sub_C_mul]
          rw [heq]
          exact (ih j).sub ((rootValue_mdifferentiable s a).mul (ih (j + 1)))

theorem rootCoefficient_mdifferentiable (j : Nat) (s : WeberState) :
    MDiff (fun z => (rootPolynomial s z).coeff j) := by
  simpa only [rootPolynomial] using
    rootFinsetCoefficient_mdifferentiable Finset.univ j s

theorem differenceCoefficient_mdifferentiable (j : Nat) (s : WeberState) :
    MDiff (differenceCoefficient j s) := by
  change MDiff (fun z =>
    (candidatePolynomial s z).coeff j - (rootPolynomial s z).coeff j)
  exact (candidateCoefficient_mdifferentiable j s).sub
    (rootCoefficient_mdifferentiable j s)

def orbitNorm (j : Nat) (z : ℍ) : ℂ :=
  ∏ s : WeberState, differenceCoefficient j s z

theorem finsetProduct_mdifferentiable {ι : Type*} [DecidableEq ι]
    (u : Finset ι) (f : ι → ℍ → ℂ) (hf : ∀ i ∈ u, MDiff (f i)) :
    MDiff (fun z : ℍ => u.prod fun i => f i z) := by
  induction u using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty]
      exact mdifferentiable_const
  | @insert a u ha ih =>
      rw [Finset.forall_mem_insert] at hf
      have h := hf.1.mul (ih hf.2)
      change MDiff (fun z => f a z * u.prod (fun i => f i z)) at h
      simpa only [Finset.prod_insert ha] using h

theorem orbitNorm_mdifferentiable (j : Nat) : MDiff (orbitNorm j) := by
  change MDiff (fun z => (Finset.univ : Finset WeberState).prod
    (fun s => differenceCoefficient j s z))
  exact finsetProduct_mdifferentiable (Finset.univ : Finset WeberState)
    (fun s => differenceCoefficient j s)
    (fun s _ => differenceCoefficient_mdifferentiable j s)

theorem orbitNorm_T (j : Nat) (z : ℍ) :
    orbitNorm j (ModularGroup.T • z) = orbitNorm j z := by
  unfold orbitNorm
  simp_rw [differenceCoefficient_T]
  exact Fintype.prod_bijective tNext tNext_bijective
    (fun s => differenceCoefficient j (tNext s) z)
    (fun s => differenceCoefficient j s z) (fun _ => rfl)

theorem orbitNorm_S (j : Nat) (z : ℍ) :
    orbitNorm j (ModularGroup.S • z) = orbitNorm j z := by
  unfold orbitNorm
  simp_rw [differenceCoefficient_S]
  exact Fintype.prod_bijective sNext sNext_bijective
    (fun s => differenceCoefficient j (sNext s) z)
    (fun s => differenceCoefficient j s z) (fun _ => rfl)

theorem orbitNorm_slash_S (j : Nat) :
    orbitNorm j ∣[(0 : ℤ)] ModularGroup.S = orbitNorm j := by
  ext z
  rw [SL_slash_apply, orbitNorm_S]
  norm_num

theorem orbitNorm_slash_T (j : Nat) :
    orbitNorm j ∣[(0 : ℤ)] ModularGroup.T = orbitNorm j := by
  ext z
  rw [SL_slash_apply, orbitNorm_T]
  norm_num

theorem orbitNorm_slash (j : Nat) (g : SL(2, ℤ)) :
    orbitNorm j ∣[(0 : ℤ)] g = orbitNorm j :=
  SlashInvariantForm.slash_action_generators_SL2Z
    (orbitNorm_slash_S j) (orbitNorm_slash_T j) g

def orbitNormForm (j : Nat)
    (hlim : Tendsto (orbitNorm j) atImInfty (nhds 0)) : ModularForm 𝒮ℒ 0 where
  toFun := orbitNorm j
  slash_action_eq' A hA := by
    obtain ⟨g, rfl⟩ := hA
    exact orbitNorm_slash j g
  holo' := orbitNorm_mdifferentiable j
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro g _
    exact (orbitNorm_slash j g).symm ▸ hlim.isBigO_one ℝ

theorem orbitNorm_eq_zero_of_tendsto (j : Nat)
    (hlim : Tendsto (orbitNorm j) atImInfty (nhds 0)) : orbitNorm j = 0 := by
  obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const (orbitNormForm j hlim)
  have hc' : orbitNorm j = Function.const ℍ c := hc
  have hconst : Tendsto (orbitNorm j) atImInfty (nhds c) := by
    rw [hc']
    exact tendsto_const_nhds
  have hceq : c = 0 := tendsto_nhds_unique hconst hlim
  rw [hc', hceq]
  rfl

theorem mdifferentiable_mul_eq_zero_or {f g : ℍ → ℂ}
    (hf : MDiff f) (hg : MDiff g) (hfg : ∀ z, f z * g z = 0) :
    f = 0 ∨ g = 0 := by
  have hf' : DifferentiableOn ℂ (f ∘ UpperHalfPlane.ofComplex) upperHalfPlaneSet :=
    UpperHalfPlane.mdifferentiable_iff.mp hf
  have hg' : DifferentiableOn ℂ (g ∘ UpperHalfPlane.ofComplex) upperHalfPlaneSet :=
    UpperHalfPlane.mdifferentiable_iff.mp hg
  have hmul : ∀ z ∈ upperHalfPlaneSet,
      (f ∘ UpperHalfPlane.ofComplex) z * (g ∘ UpperHalfPlane.ofComplex) z = 0 := by
    intro z hz
    exact hfg (UpperHalfPlane.ofComplex z)
  have hpre : IsPreconnected upperHalfPlaneSet :=
    (Complex.isConnected_of_upperHalfPlane subset_rfl (by grind)).isPreconnected
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero
      (hf'.analyticOnNhd isOpen_upperHalfPlaneSet)
      (hg'.analyticOnNhd isOpen_upperHalfPlaneSet) hmul hpre with hzero | hzero
  · left
    funext z
    simpa [Function.comp_apply, UpperHalfPlane.ofComplex_apply] using hzero (z : ℂ) z.im_pos
  · right
    funext z
    simpa [Function.comp_apply, UpperHalfPlane.ofComplex_apply] using hzero (z : ℂ) z.im_pos

theorem finsetProduct_eq_zero_exists {ι : Type*} [DecidableEq ι]
    (u : Finset ι) (f : ι → ℍ → ℂ)
    (hf : ∀ i ∈ u, MDiff (f i))
    (hzero : ∀ z, u.prod (fun i => f i z) = 0) :
    ∃ i ∈ u, f i = 0 := by
  revert hf hzero
  induction u using Finset.induction_on with
  | empty =>
      intro _ hzero
      have hfalse := hzero UpperHalfPlane.I
      simp at hfalse
  | @insert a u ha ih =>
      intro hf hzero
      rw [Finset.forall_mem_insert] at hf
      have htail : MDiff (fun z => u.prod (fun i => f i z)) :=
        finsetProduct_mdifferentiable u f hf.2
      have hmul : ∀ z, f a z * u.prod (fun i => f i z) = 0 := by
        intro z
        simpa only [Finset.prod_insert ha] using hzero z
      rcases mdifferentiable_mul_eq_zero_or hf.1 htail hmul with hhead | htailzero
      · exact ⟨a, Finset.mem_insert_self a u, hhead⟩
      · obtain ⟨i, hi, hizero⟩ := ih hf.2 (fun z => congrFun htailzero z)
        exact ⟨i, Finset.mem_insert_of_mem hi, hizero⟩

theorem differenceCoefficient_T_iter (j n : Nat) (s : WeberState) (z : ℍ) :
    differenceCoefficient j s ((ModularGroup.T ^ n) • z) =
      differenceCoefficient j ((tNext^[n]) s) z := by
  induction n generalizing s z with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, mul_smul, ih, differenceCoefficient_T]
      rw [Function.iterate_succ_apply']

def reachMatrix : WeberState → SL(2, ℤ)
  | (.f, m) => ModularGroup.T ^ (2 * (m : Nat))
  | (.f1, m) => ModularGroup.T ^ (2 * (m : Nat) + 1)
  | (.f2, m) => ModularGroup.T ^ (2 * (m : Nat) + 1) * ModularGroup.S

theorem differenceCoefficient_reachable (j : Nat) (s : WeberState) (z : ℍ) :
    differenceCoefficient j baseState (reachMatrix s • z) =
      differenceCoefficient j s z := by
  rcases s with ⟨kind, m⟩
  cases kind with
  | f =>
      rw [reachMatrix, differenceCoefficient_T_iter]
      have h := reachedState_eq (.f, m)
      simpa [reachedState, reachSteps] using
        congrArg (fun s => differenceCoefficient j s z) h
  | f1 =>
      rw [reachMatrix, differenceCoefficient_T_iter]
      have h := reachedState_eq (.f1, m)
      simpa [reachedState, reachSteps] using
        congrArg (fun s => differenceCoefficient j s z) h
  | f2 =>
      rw [reachMatrix, mul_smul, differenceCoefficient_T_iter,
        differenceCoefficient_S]
      have h := reachedState_eq (.f2, m)
      simpa [reachedState, reachSteps] using
        congrArg (fun s => differenceCoefficient j s z) h

theorem all_differenceCoefficients_eq_zero_of_one (j : Nat)
    (s₀ : WeberState) (hs₀ : differenceCoefficient j s₀ = 0) :
    ∀ s, differenceCoefficient j s = 0 := by
  have hbase : differenceCoefficient j baseState = 0 := by
    funext z
    have hreach := differenceCoefficient_reachable j s₀ ((reachMatrix s₀)⁻¹ • z)
    have hz : differenceCoefficient j s₀ ((reachMatrix s₀)⁻¹ • z) = 0 := by
      rw [hs₀]
      rfl
    rw [← hreach] at hz
    simpa [← mul_smul] using hz
  intro s
  funext z
  rw [← differenceCoefficient_reachable j s z, hbase]
  rfl

theorem all_differenceCoefficients_eq_zero_of_tendsto (j : Nat)
    (hlim : Tendsto (orbitNorm j) atImInfty (nhds 0)) :
    ∀ s, differenceCoefficient j s = 0 := by
  have hnorm := orbitNorm_eq_zero_of_tendsto j hlim
  have hpoint : ∀ z,
      (Finset.univ : Finset WeberState).prod
        (fun s => differenceCoefficient j s z) = 0 := by
    intro z
    exact congrFun hnorm z
  obtain ⟨s₀, _, hs₀⟩ := finsetProduct_eq_zero_exists
    (Finset.univ : Finset WeberState) (fun s => differenceCoefficient j s)
    (fun s _ => differenceCoefficient_mdifferentiable j s) hpoint
  exact all_differenceCoefficients_eq_zero_of_one j s₀ hs₀

theorem candidatePolynomial_eq_rootPolynomial_of_tendsto
    (hlim : ∀ j : Nat, Tendsto (orbitNorm j) atImInfty (nhds 0))
    (s : WeberState) (z : ℍ) :
    candidatePolynomial s z = rootPolynomial s z := by
  apply sub_eq_zero.mp
  apply Polynomial.ext
  intro j
  have hcoeff := all_differenceCoefficients_eq_zero_of_tendsto j (hlim j) s
  exact congrFun hcoeff z

theorem phi41Value_root_of_tendsto
    (hlim : ∀ j : Nat, Tendsto (orbitNorm j) atImInfty (nhds 0))
    (s : WeberState) (r : RootRep) (z : ℍ) :
    phi41Value (stateValue s z) (rootValue s r z) = 0 :=
  phi41Value_root_of_polynomial_eq s r z
    (candidatePolynomial_eq_rootPolynomial_of_tendsto hlim s z)

theorem orbitNorm_eq_zero_of_42_lt (j : Nat) (hj : 42 < j) : orbitNorm j = 0 := by
  funext z
  unfold orbitNorm
  exact Finset.prod_eq_zero (Finset.mem_univ baseState)
    (differenceCoefficient_eq_zero_of_42_lt j hj baseState z)

theorem orbitNorm_tendsto_zero_of_42_lt (j : Nat) (hj : 42 < j) :
    Tendsto (orbitNorm j) atImInfty (nhds 0) := by
  rw [orbitNorm_eq_zero_of_42_lt j hj]
  exact tendsto_const_nhds

theorem all_orbitNorm_limits_of_finite
    (hlim : ∀ j : Nat, j ≤ 42 → Tendsto (orbitNorm j) atImInfty (nhds 0)) :
    ∀ j : Nat, Tendsto (orbitNorm j) atImInfty (nhds 0) := by
  intro j
  by_cases hj : j ≤ 42
  · exact hlim j hj
  · exact orbitNorm_tendsto_zero_of_42_lt j (Nat.lt_of_not_ge hj)

theorem candidatePolynomial_eq_rootPolynomial_of_finite_limits
    (hlim : ∀ j : Nat, j ≤ 42 → Tendsto (orbitNorm j) atImInfty (nhds 0))
    (s : WeberState) (z : ℍ) :
    candidatePolynomial s z = rootPolynomial s z :=
  candidatePolynomial_eq_rootPolynomial_of_tendsto
    (all_orbitNorm_limits_of_finite hlim) s z

theorem scaledState_baseState : scaledState baseState = baseState := by
  rfl

theorem rootValue_baseState_some_zero (z : ℍ) :
    rootValue baseState (some 0) z = weberF (repPoint (some 0) z) := by
  change stateValue (scaledState baseState) (repPoint (some 0) z) = _
  rw [scaledState_baseState, baseState_value]

def divide41Point (z : ℍ) : ℍ :=
  ⟨(z : ℂ) / 41, by simp; positivity⟩

theorem repPoint_some_zero_eq_divide41Point (z : ℍ) :
    repPoint (some 0) z = divide41Point z := by
  apply UpperHalfPlane.ext
  simp [repPoint, repArg, divide41Point]

theorem phi41Value_weber_degree41_of_finite_limits
    (hlim : ∀ j : Nat, j ≤ 42 → Tendsto (orbitNorm j) atImInfty (nhds 0))
    (z : ℍ) :
    phi41Value (weberF z) (weberF (divide41Point z)) = 0 := by
  have h := phi41Value_root_of_tendsto (all_orbitNorm_limits_of_finite hlim)
    baseState (some 0) z
  rw [baseState_value, rootValue_baseState_some_zero,
    repPoint_some_zero_eq_divide41Point] at h
  exact h

def q41Value (x y : ℂ) : ℂ :=
  MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y) Q41

def r41Value (x y : ℂ) : ℂ :=
  MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y) R41

def p41Value (x y : ℂ) : ℂ :=
  MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y) P41

theorem phi41Value_eq_q41Value_sub (x y : ℂ) :
    phi41Value x y = q41Value x y - x * y * r41Value x y := by
  have h := congrArg
    (MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y))
    Phi41_even_odd_split
  simpa [phi41Value, q41Value, r41Value, complexVariable, x41, y41] using h

theorem p41Value_squares (x y : ℂ) :
    p41Value (x ^ 2) (y ^ 2) =
      q41Value x y ^ 2 - x ^ 2 * y ^ 2 * r41Value x y ^ 2 := by
  have h := congrArg
    (MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y))
    P41_square_substitution
  have hvars : (complexVariable x y) ^ 2 =
      complexVariable (x ^ 2) (y ^ 2) := by
    funext i
    fin_cases i <;> simp [complexVariable]
  have h' :
      MvPolynomial.eval₂ (Int.castRingHom ℂ) ((complexVariable x y) ^ 2) P41 =
        q41Value x y ^ 2 - x ^ 2 * y ^ 2 * r41Value x y ^ 2 := by
    simpa [q41Value, r41Value, complexVariable, x41, y41] using h
  rw [hvars] at h'
  exact h'

theorem p41Value_squares_eq_zero_of_phi41Value_eq_zero {x y : ℂ}
    (hphi : phi41Value x y = 0) :
    p41Value (x ^ 2) (y ^ 2) = 0 := by
  have hq : q41Value x y = x * y * r41Value x y := by
    rw [phi41Value_eq_q41Value_sub] at hphi
    exact sub_eq_zero.mp hphi
  rw [p41Value_squares, hq]
  ring

theorem p41Value_weber_degree41_of_finite_limits
    (hlim : ∀ j : Nat, j ≤ 42 → Tendsto (orbitNorm j) atImInfty (nhds 0))
    (z : ℍ) :
    p41Value (weberF z ^ 2) (weberF (divide41Point z) ^ 2) = 0 :=
  p41Value_squares_eq_zero_of_phi41Value_eq_zero
    (phi41Value_weber_degree41_of_finite_limits hlim z)

end Degree41Analytic
