/- Adapted from: here:o267
   Session x0945, commit 0ec669f1, Submission/Obl/k4_original_potential_reference_completion/AllOrderPlaneMenus.lean.
   General library export; earlier provenance comments are retained below. -/
import Submission.Lib.K4PotentialPlaneMenus.Basic
import Submission.Lib.K4PotentialPlaneMenus.AllOrderJets
import Submission.Lib.K4PotentialPlaneMenus.TrajectoryPlaneTemplates
import Submission.Lib.K4PotentialPlaneMenus.QuantizedFactorMenus

namespace Submission.Lib.K4PotentialPlaneMenus.AllOrderPlaneMenus

open MvPolynomial Set
open Submission.Lib.K4ChartLifting

noncomputable section

/-- The SAME midpoint certificate supplies a line-factor test for EVERY
higher directional polynomial, including at cubic zeroes. -/
theorem midpoint_plane_velocity_jet_fit (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Frame) (P : MvPolynomial (Fin 3) ℝ), P.totalDegree ≤ q →
      ∀ (a ε B : ℝ), 0 ≤ ε → 0 ≤ B →
      ∀ l ∈ TrajectoryPlaneTemplates.midpointPlaneGood F P q ![1, a] ε,
      |(F.normTraj l).2 3| ≤ B → ∀ τ ∈ Icc (0 : ℝ) 1,
      ∀ k : ℕ, 3 ≤ k → k ≤ q → ∀ x ∈ Icc (-1 : ℝ) 1,
        |eval ![x, a * x + ((F.normTraj l).2 4 - a * (F.normTraj l).2 3)]
          (AllOrderJets.velocityJet P (TrajectoryPlaneTemplates.nativeBase F l τ) k)| ≤
            C * (1 + B) ^ q * ε := by
  obtain ⟨Ct, hCt, htail⟩ := TrajectoryPlaneTemplates.midpointPlaneGood_row_tail q hq
  refine ⟨((q : ℝ) + 1) ^ 2 * Ct, by positivity, ?_⟩
  intro F P hP a ε B hε hB l hl hv τ hτ k hk hkq x hx
  have hs : |x - (F.normTraj l).2 3| ≤ 1 + B :=
    (abs_sub _ _).trans (add_le_add (abs_le.mpr hx) hv)
  have hh := AllOrderJets.jet_pencil_bound q P hP (TrajectoryPlaneTemplates.nativeBase F l τ)
    (TrajectoryPlaneTemplates.nativeDirection F l) ![0, 1, a]
    (1 + B) (Ct * ε) (x - (F.normTraj l).2 3) (by linarith) (by positivity) hs
    (htail F P hP ![1, a] ε hε l hl τ hτ) k hk hkq
  rw [AllOrderJets.eval_velocityJet, ← AllOrderJets.eval_jet]
  have heq : (![1, x, a * x + ((F.normTraj l).2 4 - a * (F.normTraj l).2 3)] : Fin 3 → ℝ) =
      fun i => TrajectoryPlaneTemplates.nativeDirection F l i +
        (x - (F.normTraj l).2 3) * (![0, 1, a] : Fin 3 → ℝ) i := by
    funext i
    fin_cases i <;> simp [TrajectoryPlaneTemplates.nativeDirection, PolynomialOwnRows.lineDirection] <;> ring
  change |eval ![1, x, a * x + ((F.normTraj l).2 4 - a * (F.normTraj l).2 3)] _| ≤ _
  rw [heq]
  exact hh.trans_eq (by ring)

/-- Any one sufficiently large higher directional polynomial gives a short
actual observed code menu. Its order can be chosen at the observation. -/
theorem observed_plane_template_codes_card (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [Fintype ι]
      (F : Frame) (P : MvPolynomial (Fin 3) ℝ), P.totalDegree ≤ q → 0 < F.q →
      ∀ (K ε B Bh ah x y : ℝ) (o : Observation) (code : ι → ℤ × ℤ),
      1 ≤ K → 0 ≤ ε → 0 ≤ B → 2 * B ≤ K → |x| ≤ 1 → |y| ≤ 1 →
      (∃ k : ℕ, 3 ≤ k ∧ k ≤ q ∧
        C * K ^ (2 * q) * (1 + B) ^ q * ε <
          |eval ![x, y] (AllOrderJets.velocityJet P (fun k => F.obsBase o.1 k) k)|) →
      Function.Injective code →
      (∀ i, ∃ (s : ℝ) (l : Line) (t : ℝ), |s| ≤ 1 ∧
        l ∈ TrajectoryPlaneTemplates.midpointPlaneGood F P q ![1, s] ε ∧
        |(F.normTraj l).2 3| ≤ B ∧ |(F.normTraj l).2 4| ≤ B ∧
        t ∈ Icc F.t₀ (F.t₀ + F.q) ∧ observe Bh ah (l, t) = o ∧
        code i = (⌊K * s⌋, ⌊K * ((F.normTraj l).2 4 - s * (F.normTraj l).2 3)⌋)) →
      Fintype.card ι ≤ 9 * q := by
  obtain ⟨Cf, hCf, hfactor⟩ := quantized_polynomial_factors_card q
  obtain ⟨Cl, hCl, hline⟩ := midpoint_plane_velocity_jet_fit q hq
  refine ⟨Cf * Cl, by positivity, ?_⟩
  intro ι inst F P hP hFq K ε B Bh ah x y o code hK hε hB hBK hx hy hlarge hcode hwitness
  classical
  obtain ⟨k, hk, hkq, hlarge⟩ := hlarge
  choose slope line time hslope hgood hv0 hv1 htime hobs hcodeeq using hwitness
  let intercept (i : ι) := (F.normTraj (line i)).2 4 - slope i * (F.normTraj (line i)).2 3
  let Q := AllOrderJets.velocityJet P (fun j => F.obsBase o.1 j) k
  let E := Cl * (1 + B) ^ q * ε
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hcoord (i : ι) : |slope i| ≤ K ∧ |intercept i| ≤ K := by
    refine ⟨(hslope i).trans hK, ?_⟩
    calc
      _ ≤ |(F.normTraj (line i)).2 4| +
          |slope i| * |(F.normTraj (line i)).2 3| := by
        simpa only [abs_mul] using abs_sub ((F.normTraj (line i)).2 4)
          (slope i * (F.normTraj (line i)).2 3)
      _ ≤ B + 1 * B := add_le_add (hv1 i)
        (mul_le_mul (hslope i) (hv0 i) (abs_nonneg _) zero_le_one)
      _ ≤ K := by linarith
  have hfit (i : ι) (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) :
      |eval ![z, slope i * z + intercept i] Q| ≤ E := by
    let τ := (time i - F.t₀) / F.q
    have hτ : τ ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (by linarith [(htime i).1]) hFq.le, ?_⟩
      exact (div_le_one hFq).mpr (by linarith [(htime i).2])
    have hbase := TrajectoryPlaneTemplates.nativeBase_observed F hFq.ne' Bh ah (line i, time i)
    rw [hobs i] at hbase
    have hbase' : TrajectoryPlaneTemplates.nativeBase F (line i) τ =
        fun j => F.obsBase o.1 j := by
      funext j
      simpa only [WithLp.ofLp_toLp] using congrArg
        (fun z : EuclideanSpace ℝ (Fin 3) => z j) hbase
    have hh := hline F P hP (slope i) ε B hε hB (line i) (hgood i) (hv0 i) τ hτ k hk hkq z hz
    rw [hbase'] at hh
    exact hh
  have hlarge' : Cf * K ^ (2 * q) * E < |eval ![x, y] Q| := by
    convert hlarge using 1 <;> dsimp only [E, Q] <;> ring
  have hcode' : Function.Injective
      (fun i => (⌊K * slope i⌋, ⌊K * intercept i⌋)) := by
    intro i j hij
    apply hcode
    rw [hcodeeq i, hcodeeq j]
    exact hij
  exact hfactor Q ((AllOrderJets.velocityJet_degree P _ k).trans hkq) slope intercept K E x y
    hK hE hx hy hlarge' hcoord hfit hcode'

end

end Submission.Lib.K4PotentialPlaneMenus.AllOrderPlaneMenus
