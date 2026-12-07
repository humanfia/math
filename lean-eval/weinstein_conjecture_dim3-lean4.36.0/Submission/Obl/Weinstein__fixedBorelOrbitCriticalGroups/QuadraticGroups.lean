-- Adapted from this LOT tree, o064/x0160 at 021555a, QuadraticGroups.lean.
import Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.FixedCone
import Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.FixedQuadraticModel
import Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.NormalComponents
import Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.FixedBorelChart
import Submission.Lib.FiniteBorelFiltration

/-! The critical group of the signed Hessian in the finite Borel quotient. -/

noncomputable section
namespace Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.FixedCone

open Submission.Obl.Weinstein__stoppedBorelMorseFiltration
open FixedNormal

open Set Module ProjectiveCell BorelLift CellHomology MorseFiltration
open Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FixedBlocks
open Submission.Lib.FiniteMorseApproximation Submission.Lib.FiniteBorelFiltration
open scoped ContDiff Classical

abbrev Model (b c N : ℕ) := Space (Fin b → ℝ) (Coord c) (Coord N)

def standard (b c N : ℕ) : Presentation b c N (Model b c N) where
  project := BorelLift.project _ _ _
  quotient := project_open
  fiber _ _ := project_eq

def quad {b c : ℕ} (f : State b c → ℝ) (x v : State b c) := Hess f x v v

private theorem origin_orbit (b c : ℕ) : orbit (0 : State b c) = {0} := by
  ext x
  constructor
  · rintro ⟨z,_,rfl⟩
    simp [Submission.Lib.FiniteMorseApproximation.rotate]
  · rintro rfl
    exact ⟨1,norm_one,by simp [Submission.Lib.FiniteMorseApproximation.rotate]⟩

theorem quadratic_groups (b c N k : ℕ) (f : State b c → ℝ) (u : Fin b → ℝ)
    (hf : ContDiff ℝ ∞ f) (hinv : ∀ z : ℂ, ‖z‖ = 1 → ∀ x,
      f (Submission.Lib.FiniteMorseApproximation.rotate z x) = f x)
    (reg : regularOrbit f (u,0)) :
    (¬ (standard b c N).localExact (quad f (u,0)) 0 (k+1) ↔
      BorelDegree.FixedDegree (index f (u,0)) (k+1) N) ∧
      (standard b c N).localRankAtMostOne (quad f (u,0)) 0 (k+1) := by
  obtain ⟨D,S,r,s,form,idx⟩ := FixedDiagonal.fixed_model f hf hinv u reg
  let E := EuclideanSpace ℝ D
  have hd : finrank ℂ (EuclideanSpace ℂ S) = finrank ℂ (Coord S.ncard) := by
    rw [finrank_euclideanSpace,finrank_fin_fun,Set.fintypeCard_eq_ncard]
  let e := (LinearEquiv.ofFinrankEq _ _ hd).toContinuousLinearEquiv
  let W := Coord N
  let U := block W (cone r s)
  let O := block W ({0} : Set (State b c))
  let B := standard b c N
  let q := quad f (u,0)
  have hU : B.criticalSublevel q 0 = U := by
    apply congrArg (block W)
    ext v
    change Hess f (u,0) v v ≤ Hess f (u,0) 0 0 ↔ _
    rw [form v,map_zero,sub_nonpos]
    rfl
  have hO : B.liftSet (orbit (0 : State b c)) = O := by
    rw [origin_orbit]; rfl
  change (¬ ExactPair (B.criticalSublevel q 0) (B.punctured q 0) (k+1) ↔ _) ∧
    RankPair (B.criticalSublevel q 0) (B.punctured q 0) (k+1)
  rw [Presentation.punctured,hU,hO]
  have h := quadratic_pair r s e N k
  change OrbitExcision.Same U (U \ O) univ (normalExit (Coord S.ncard) W E) (k+1) at h
  have hex : ExactPair univ (normalExit (Coord S.ncard) W E) (k+1) ↔
      ExactMod (normalExit (Coord S.ncard) W E) k := (exactMod_pair _ _).symm
  rw [h.exactness,h.rank,hex]
  have tests := normal_tests E S.ncard N k
  have hidx : (finrank ℝ E : ℤ) + 2*S.ncard = index f (u,0) := by
    rw [idx,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    simp only [E,finrank_euclideanSpace,Set.fintypeCard_eq_ncard]
  rwa [hidx] at tests

/-- Fixed-orbit critical groups in the original nonlinear sublevel. -/
theorem fixed_groups {b c N : ℕ} {Y : Type*} [TopologicalSpace Y]
    (B : Presentation b c N Y) (f : State b c → ℝ) (x : State b c) (n : ℕ) (hn : 0 < n)
    (hf : ContDiff ℝ ∞ f) (inv : ∀ z : ℂ, ‖z‖ = 1 → ∀ v,
      f (Submission.Lib.FiniteMorseApproximation.rotate z v) = f v)
    (hc : critical f x) (hr : regularOrbit f x) (hx : x.2 = 0) :
    (¬ B.localExact f x n ↔ BorelDegree.FixedDegree (index f x) n N) ∧
      B.localRankAtMostOne f x n := by
  obtain ⟨u,v⟩ := x
  change v = 0 at hx
  subst v
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have cmp := FixedBorelChart.fixed_to_quadratic B (standard b c N) f hf inv u hc hr k
  have test := quadratic_groups b c N k f u hf inv hr
  exact ⟨(not_congr cmp.1).trans test.1,cmp.2.mpr test.2⟩

end Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.FixedCone
