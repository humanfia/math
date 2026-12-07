import Submission.Lib.LevelThirteenChartPairs
import Submission.Lib.TwoChartSections
namespace Submission.Obl.Mazur__x13_affine_two_separation
open Submission.Lib.LevelThirteenChartPairs Submission.Lib.LevelThirteenDescent
open Polynomial LaurentPolynomial
noncomputable section
abbrev Laurent := LaurentPolynomial ℤ
abbrev Overlap := Laurent × Laurent
/-- The two polynomial coefficients viewed on the overlap, where X is invertible. -/
def onOverlap : Chart ℤ →ₗ[ℤ] Overlap where
  toFun z := (toLaurent z.re, toLaurent z.im)
  map_add' z w := by simp
  map_smul' k z := by ext1 <;> simp [Algebra.smul_def]
theorem onOverlap_injective : Function.Injective onOverlap := by
  intro a b h
  exact QuadraticAlgebra.ext (toLaurent_injective (congrArg Prod.fst h))
    (toLaurent_injective (congrArg Prod.snd h))
theorem onOverlap_scalar_mul (p : ℤ[X]) (u : Chart ℤ) :
    onOverlap (algebraMap ℤ[X] (Chart ℤ) p * u) = toLaurent p • onOverlap u := by
  ext1 <;> simp [onOverlap]
theorem onOverlap_x_pow_mul (n : ℕ) (u : Chart ℤ) :
    onOverlap (x ^ n * u) = (T (n : ℤ) : Laurent) • onOverlap u := by
  change onOverlap ((algebraMap ℤ[X] (Chart ℤ) X)^n * u) = _
  rw [← map_pow, onOverlap_scalar_mul, toLaurent_X_pow]
def affineLattice (I : Ideal AffineRing) : Submodule ℤ Overlap :=
  ((I.comap toAffine).restrictScalars ℤ).map onOverlap
private theorem poly_smul_affine {I : Ideal AffineRing} (p : ℤ[X]) {z : Overlap}
    (hz : z ∈ affineLattice I) : toLaurent p • z ∈ affineLattice I := by
  obtain ⟨u,hu,rfl⟩ := hz
  exact ⟨_, (I.comap toAffine).mul_mem_left (algebraMap _ _ p) hu, onOverlap_scalar_mul p u⟩
private theorem shift_affine {I : Ideal AffineRing} {z : Overlap}
    (hz : z ∈ affineLattice I) {i : ℤ} (hi : 0 ≤ i) :
    (T i : Laurent) • z ∈ affineLattice I := by
  simpa [Int.toNat_of_nonneg hi] using poly_smul_affine (X^i.toNat) hz
private theorem shift_up {I : Ideal AffineRing} {z : Overlap} {a b : ℤ}
    (ha : (T a : Laurent) • z ∈ affineLattice I) (hab : a ≤ b) :
    (T b : Laurent) • z ∈ affineLattice I := by
  obtain h := shift_affine ha (sub_nonneg.mpr hab)
  rwa [smul_smul, ← T_add, sub_add_cancel] at h
/-- Integral overlap sections of an ideal, allowing powers of X in the denominator. -/
def overlapLattice (I : Ideal AffineRing) : Submodule Laurent Overlap where
  carrier := {z | ∃ n : ℤ, (T n : Laurent) • z ∈ affineLattice I}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro z w ⟨n,hn⟩ ⟨m,hm⟩
    refine ⟨max n m, ?_⟩
    rw [smul_add]
    exact (affineLattice I).add_mem (shift_up hn (le_max_left ..)) (shift_up hm (le_max_right ..))
  smul_mem' := by
    rintro c z ⟨n,hn⟩
    obtain ⟨m,p,hp⟩ := exists_T_pow c
    refine ⟨m+n,?_⟩
    rw [T_add, smul_smul, mul_right_comm, mul_comm (T (m : ℤ)) c, ← hp, mul_smul]
    exact poly_smul_affine p hn
theorem affine_mem_overlap {I : Ideal AffineRing} {z : Overlap} (hz : z ∈ affineLattice I) :
    z ∈ overlapLattice I := ⟨0, by simpa using hz⟩
def affineSections (I : Ideal AffineRing) : Submodule ℤ (overlapLattice I) :=
  (affineLattice I).comap ((overlapLattice I).subtype.restrictScalars ℤ)
theorem positive_tail (I : Ideal AffineRing) (z : overlapLattice I) :
    ∃ n : ℤ, ∀ i ≥ n, (T i : Laurent) • z ∈ affineSections I := by
  obtain ⟨n,hn⟩ := z.property
  exact ⟨n,fun _ hi => shift_up hn hi⟩
end
end Submission.Obl.Mazur__x13_affine_two_separation
