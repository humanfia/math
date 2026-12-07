import Submission.Approximation
import Submission.EquipotentialMonodromy
import Submission.LemniscateContinuation

namespace Submission.RegularApproximation

open Function Polynomial Set Topology
open EquipotentialCover EquipotentialMonodromy
open Helpers OrbitPolynomial

noncomputable section

/-- Norms of critical values of a polynomial. -/
def criticalRadii (p : ℂ[X]) : Set ℝ :=
  (fun z : ℂ ↦ ‖p.eval z‖) '' p.derivative.rootSet ℂ

theorem criticalRadii_finite (p : ℂ[X]) :
    (criticalRadii p).Finite :=
  (Polynomial.rootSet_finite p.derivative ℂ).image _

/-- A nonconstant polynomial has a regular radius in every nonempty open
interval above radius two. -/
theorem exists_regularRadius_between
    (p : ℂ[X]) (hp : p.natDegree ≠ 0) (U : ℝ) (hU : 2 < U) :
    ∃ R : ℝ, 2 < R ∧ R < U ∧ IsRegularRadius p R := by
  obtain ⟨R, hR, hRcritical⟩ :=
    (Set.Ioo_infinite hU).exists_notMem_finite
      (criticalRadii_finite p)
  refine ⟨R, hR.1, hR.2, ?_⟩
  intro z hz hvalue
  apply hRcritical
  change R ∈ (fun w : ℂ ↦ ‖p.eval w‖) '' p.derivative.rootSet ℂ
  refine ⟨z, ?_, hvalue⟩
  rw [mem_rootSet, coe_aeval_eq_eval]
  exact ⟨Polynomial.derivative_ne_zero.mpr hp, hz⟩

/-- A regular radius strictly above two, bundled with its two properties. -/
abbrev RegularAboveTwo (p : ℂ[X]) :=
  {R : ℝ // 2 < R ∧ IsRegularRadius p R}

/-- Choose a regular radius below a prescribed upper bound. -/
def chooseRegularBelow
    (p : ℂ[X]) (hp : p.natDegree ≠ 0) (U : ℝ) (hU : 2 < U) :
    RegularAboveTwo p :=
  ⟨Classical.choose (exists_regularRadius_between p hp U hU),
    (Classical.choose_spec
      (exists_regularRadius_between p hp U hU)).1,
    (Classical.choose_spec
      (exists_regularRadius_between p hp U hU)).2.2⟩

theorem chooseRegularBelow_lt
    (p : ℂ[X]) (hp : p.natDegree ≠ 0) (U : ℝ) (hU : 2 < U) :
    (chooseRegularBelow p hp U hU : ℝ) < U :=
  (Classical.choose_spec
    (exists_regularRadius_between p hp U hU)).2.1

/-- A strictly decreasing sequence of regular radii converging to two. -/
def regularRadii (p : ℂ[X]) (hp : p.natDegree ≠ 0) :
    ℕ → RegularAboveTwo p
  | 0 => chooseRegularBelow p hp 3 (by norm_num)
  | n + 1 =>
      chooseRegularBelow p hp
        (min (regularRadii p hp n : ℝ)
          (2 + 1 / (n + 1 : ℝ)))
        (lt_min (regularRadii p hp n).2.1 (by
          have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hinv : 0 < 1 / ((n : ℝ) + 1) :=
            one_div_pos.mpr hden
          linarith))

theorem regularRadii_succ_lt (p : ℂ[X]) (hp : p.natDegree ≠ 0)
    (n : ℕ) :
    (regularRadii p hp (n + 1) : ℝ) <
      regularRadii p hp n := by
  exact
    (chooseRegularBelow_lt p hp _ _).trans_le
      (min_le_left _ _)

theorem regularRadii_succ_lt_bound
    (p : ℂ[X]) (hp : p.natDegree ≠ 0) (n : ℕ) :
    (regularRadii p hp (n + 1) : ℝ) <
      2 + 1 / (n + 1 : ℝ) := by
  exact
    (chooseRegularBelow_lt p hp _ _).trans_le
      (min_le_right _ _)

/-- A polynomial disk preimage at radius two is the decreasing intersection
of connected disk preimages at regular radii. -/
theorem isConnected_radius_two_lemniscate
    (p : ℂ[X]) (hp : p.natDegree ≠ 0)
    (hlevels :
      ∀ R : ℝ, 2 < R → IsRegularRadius p R →
        IsConnected {z : ℂ | ‖p.eval z‖ = R}) :
    IsConnected {z : ℂ | ‖p.eval z‖ ≤ 2} := by
  let K : ℕ → Set ℂ :=
    fun n ↦ {z : ℂ | ‖p.eval z‖ ≤ regularRadii p hp n}
  have hdegree : 0 < p.degree :=
    natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hp)
  have hKconnected (n : ℕ) : IsConnected (K n) := by
    apply LemniscateContinuation.isConnected_lemniscate_of_boundary
      p (regularRadii p hp n) (by
        exact (by linarith [(regularRadii p hp n).2.1] : 0 <
          (regularRadii p hp n : ℝ))) hp
    exact hlevels _ (regularRadii p hp n).2.1
      (regularRadii p hp n).2.2
  have hKdecreasing (n : ℕ) : K (n + 1) ⊆ K n := by
    intro z hz
    exact hz.trans (regularRadii_succ_lt p hp n).le
  have hKcompact : IsCompact (K 0) := by
    simpa only [K] using
      Lemniscate.isCompact_lemniscate p
        (regularRadii p hp 0) hdegree
  have hKclosed (n : ℕ) : IsClosed (K n) := by
    exact isClosed_le p.continuous.norm continuous_const
  have hinterConnected : IsConnected (⋂ n : ℕ, K n) :=
    Submission.Topology.isConnected_iInter_of_sequence K hKdecreasing
      hKconnected hKcompact hKclosed
  have hinter :
      {z : ℂ | ‖p.eval z‖ ≤ 2} = ⋂ n : ℕ, K n := by
    ext z
    simp only [mem_setOf_eq, mem_iInter, K]
    constructor
    · intro hz n
      exact hz.trans (regularRadii p hp n).2.1.le
    · intro hz
      apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have hz' := hz (n + 1)
      have hr :=
        regularRadii_succ_lt_bound p hp n
      linarith
  rw [hinter]
  exact hinterConnected

theorem isConnected_escapeSet_succ (m : ℕ) :
    IsConnected (escapeSet (m + 1)) := by
  rw [escapeSet_eq_polynomial_lemniscate]
  apply isConnected_radius_two_lemniscate
      (orbitPolynomial (m + 1))
      (by rw [natDegree_orbitPolynomial_succ]; positivity)
  intro R hR hregular
  exact isConnected_orbitPolynomial_level m R hR hregular

/-- Connectedness of all regular finite equipotentials yields the exact
Mandelbrot connectedness theorem by two nested compact-intersection
arguments. -/
theorem mandelbrot_connected :
    IsConnected
      LeanEval.ComplexAnalysis.MandelbrotProblem.Mandelbrot := by
  exact Submission.Approximation.mandelbrot_connected_of_escapeSet_connected
    isConnected_escapeSet_succ

end

end Submission.RegularApproximation
