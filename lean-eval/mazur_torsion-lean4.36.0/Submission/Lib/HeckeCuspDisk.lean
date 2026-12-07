import Submission.Lib.HeckeCuspDisk.DiskTrace
/-! The formal branches of the integral weight-two Hecke correspondence.
Adapted from: here:o059
-/
namespace Submission.Lib.HeckeCuspDisk
open AlgebraicGeometry CategoryTheory MonObj PowerSeries
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese
open Submission.Lib.PrimeModularPolynomial
open scoped PowerSeries
noncomputable section
abbrev complexEmbedding : BaseRing →+* ℂ := (Rat.castHom ℂ).comp (algebraMap BaseRing ℚ)
/-- The allowed upper-left entries of the triangular representatives of Tₙ. -/
abbrev Divisor (p n : ℕ) := ↥(n.divisors.filter fun r => r.Coprime p)
/-- A triangular representative with diagonal entries r,d and 0 ≤ b < d. -/
abbrev Index (p n : ℕ) := (r : Divisor p n) × Fin (n / r.val)
theorem divisor_dvd {p n : ℕ} (r : Divisor p n) : r.val ∣ n :=
  Nat.dvd_of_mem_divisors (Finset.mem_filter.mp r.property).1
theorem divisor_pos {p n : ℕ} (r : Divisor p n) : 0 < r.val :=
  Nat.pos_of_mem_divisors (Finset.mem_filter.mp r.property).1
abbrev ramification {p n : ℕ} (i : Index p n) := i.1.val ^ 2
abbrev phase {p n : ℕ} (i : Index p n) : ℂ := zetaM (n / i.1.val) ^ i.2.val
abbrev sourceArc (p n : ℕ) (hn : 0 < n) := branchArc complexEmbedding p n hn.ne' 1
abbrev targetArc {p n : ℕ} (i : Index p n) :=
  branchArc complexEmbedding p (ramification i) (pow_ne_zero _ (divisor_pos i.1).ne') (phase i)
/-- The trace identity as an equality of ordinary points on the common disk
with coordinate z, where the source has q=zⁿ and each target has q=ζᵇz^(r²). -/
def TraceIdentity {p : ℕ} {J : AbelianScheme base} (a f : chart p ⟶ J.group.X)
    (n : ℕ) (hn : 0 < n) : Prop :=
  letI := J.commutative
  sourceArc p n hn ≫ f = ∏ i : Index p n, targetArc i ≫ a
end
end Submission.Lib.HeckeCuspDisk
