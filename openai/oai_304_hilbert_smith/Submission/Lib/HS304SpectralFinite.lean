-- Adapted from: here:o061
import Mathlib.Algebra.Homology.SpectralSequence.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Finiteness.Finsupp

/-!
# Finite generation backwards through a spectral-sequence page

At the bottom row of a first-quadrant homological spectral sequence,
there is no incoming differential. Finite generation of the next page
and of the outgoing target therefore implies finite generation of the
current entry. This is the algebra needed for the base direction of a
path-loop Serre spectral sequence.
-/

namespace Submission.Lib.HS304SpectralFinite

open CategoryTheory

universe u v
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- Homology of a short complex is a finite module when its middle
module is finite over a Noetherian ring. -/
theorem short_homology_finite (S : ShortComplex (ModuleCat.{v} R))
    [Module.Finite R S.X₂] : Module.Finite R S.homology := by
  have : Module.Finite R (LinearMap.ker S.g.hom) := inferInstance
  have : Module.Finite R S.moduleCatLeftHomologyData.H := by
    change Module.Finite R (S.g.hom.ker ⧸ S.moduleCatToCycles.range)
    infer_instance
  exact Module.Finite.equiv S.moduleCatHomologyIso.toLinearEquiv.symm

/-- With zero incoming differential, a finite homology module and finite
outgoing target force the middle module to be finite. -/
theorem short_middle_finite_of_zero_incoming (S : ShortComplex (ModuleCat.{v} R))
    (hf : S.f = 0) [Module.Finite R S.homology] [Module.Finite R S.X₃] :
    Module.Finite R S.X₂ := by
  have : Module.Finite R S.cycles :=
    Module.Finite.equiv (S.asIsoHomologyπ hf).toLinearEquiv.symm
  have : Module.Finite R (LinearMap.ker S.g.hom) :=
    Module.Finite.equiv S.moduleCatCyclesIso.toLinearEquiv
  have : Module.Finite R (LinearMap.range S.g.hom) := inferInstance
  have : Module.Finite R (S.X₂ ⧸ LinearMap.ker S.g.hom) :=
    Module.Finite.equiv S.g.hom.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker S.g.hom)

/-- Finite generation of one entry of the initial page persists on all
subsequent pages of a spectral sequence over a Noetherian ring. -/
theorem spectral_entry_finite {κ : Type*} {c : ℤ → ComplexShape κ}
    (E : SpectralSequence (ModuleCat.{v} R) c 2) (pq : κ)
    (h : Module.Finite R ((E.page 2).X pq)) (r : ℕ) :
    Module.Finite R ((E.page ((r : ℤ) + 2) (le_add_of_nonneg_left (Int.natCast_nonneg r))).X pq) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    have : Module.Finite R (((E.page ((r : ℤ) + 2) (le_add_of_nonneg_left (Int.natCast_nonneg r))).sc pq).X₂) := ih
    have : Module.Finite R ((E.page ((r : ℤ) + 2) (le_add_of_nonneg_left (Int.natCast_nonneg r))).homology pq) :=
      short_homology_finite ((E.page ((r : ℤ) + 2) (le_add_of_nonneg_left (Int.natCast_nonneg r))).sc pq)
    exact Module.Finite.equiv
      (E.iso ((r : ℤ) + 2) ((r : ℤ) + 3) pq (by omega) (by omega)).toLinearEquiv

/-- The same persistence statement with an arbitrary integer page index. -/
theorem spectral_entry_finite_of_le {κ : Type*} {c : ℤ → ComplexShape κ}
    (E : SpectralSequence (ModuleCat.{v} R) c 2) (pq : κ)
    (h : Module.Finite R ((E.page 2).X pq)) (r : ℤ) (hr : 2 ≤ r) :
    Module.Finite R ((E.page r hr).X pq) := by
  obtain ⟨s, hs⟩ : ∃ s : ℕ, (s : ℤ) + 2 = r :=
    ⟨(r - 2).toNat, by omega⟩
  subst r
  exact spectral_entry_finite E pq h s

/-- First-quadrant homological spectral sequences, with differential
of bidegree `(-r,r-1)` on page `r`. -/
abbrev FirstQuadrantHomological (R : Type u) [CommRing R] :=
  SpectralSequence (ModuleCat.{v} R)
    (fun r => ComplexShape.spectralSequenceNat (-r, r - 1)) 2

/-- No differential enters the bottom row from page two onwards. -/
theorem bottom_incoming_zero (r : ℤ) (hr : 2 ≤ r)
    (K : HomologicalComplex (ModuleCat.{v} R)
      (ComplexShape.spectralSequenceNat (-r, r - 1))) (p : ℕ) :
    (K.sc (p, 0)).f = 0 := by
  apply K.dTo_eq_zero
  intro hrel
  simp only [ComplexShape.spectralSequenceNat_rel_iff] at hrel
  omega

/-- Recover finite generation of a bottom-row entry from the next page
and entries strictly to its left. -/
theorem reverse_bottom_step (E : FirstQuadrantHomological.{u, v} R)
    (p r : ℕ) (hr : 2 ≤ r)
    (hnext : Module.Finite R ((E.page ((r : ℤ) + 1) (by omega)).X (p, 0)))
    (hleft : ∀ (a q : ℕ), a < p →
      Module.Finite R ((E.page (r : ℤ) (by omega)).X (a, q))) :
    Module.Finite R ((E.page (r : ℤ) (by omega)).X (p, 0)) := by
  let K := E.page (r : ℤ) (by omega)
  have hzero : (K.sc (p, 0)).f = 0 := bottom_incoming_zero (r : ℤ) (by omega) K p
  have hH : Module.Finite R (K.sc (p, 0)).homology :=
    Module.Finite.equiv
      (E.iso (r : ℤ) ((r : ℤ) + 1) (p, 0) rfl (by omega)).toLinearEquiv.symm
  by_cases hrp : r ≤ p
  · have hrel : (ComplexShape.spectralSequenceNat (-(r : ℤ), (r : ℤ) - 1)).Rel
        (p, 0) (p - r, r - 1) := by
      constructor <;> dsimp <;> omega
    have hidx := (ComplexShape.spectralSequenceNat (-(r : ℤ), (r : ℤ) - 1)).next_eq' hrel
    have : Module.Finite R (K.sc (p, 0)).X₃ := by
      change Module.Finite R (K.X ((ComplexShape.spectralSequenceNat
        (-(r : ℤ), (r : ℤ) - 1)).next (p, 0)))
      rw [hidx]
      exact hleft (p - r) (r - 1) (by omega)
    exact short_middle_finite_of_zero_incoming (K.sc (p, 0)) hzero
  · have hout : (K.sc (p, 0)).g = 0 := by
      apply K.dFrom_eq_zero
      intro hrel
      simp only [ComplexShape.spectralSequenceNat_rel_iff] at hrel
      omega
    have : Module.Finite R (K.sc (p, 0)).cycles :=
      Module.Finite.equiv ((K.sc (p, 0)).asIsoHomologyπ hzero).toLinearEquiv.symm
    exact Module.Finite.equiv ((K.sc (p, 0)).cyclesIsoX₂ hout).toLinearEquiv

/-- The base-direction finite-generation induction. Assume the stable
bottom-row terms are finite, and that lower finite bottom-row terms make
the corresponding initial-page columns finite. Then the whole initial
bottom row is finite. -/
theorem bottom_initial_finite (E : FirstQuadrantHomological.{u, v} R)
    (hstable : ∀ p : ℕ, Module.Finite R
      ((E.page ((p : ℤ) + 2) (le_add_of_nonneg_left (Int.natCast_nonneg p))).X (p, 0)))
    (hcoeff : ∀ p : ℕ,
      (∀ a : ℕ, a < p → Module.Finite R ((E.page 2).X (a, 0))) →
      ∀ (a q : ℕ), a < p → Module.Finite R ((E.page 2).X (a, q))) :
    ∀ p : ℕ, Module.Finite R ((E.page 2).X (p, 0)) := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have hleft := hcoeff p ih
    have hback : ∀ (k : ℕ) (hk : k ≤ p), Module.Finite R
        ((E.page ((p + 2 - k : ℕ) : ℤ) (by omega)).X (p, 0)) := by
      intro k
      induction k with
      | zero =>
        intro hk
        have : Module.Finite R
            ((E.page ((p : ℤ) + 2) (le_add_of_nonneg_left (Int.natCast_nonneg p))).X (p, 0)) :=
          hstable p
        exact Module.Finite.equiv
          (E.pageXIsoOfEq (p, 0) ((p : ℤ) + 2)
            ((p + 2 - 0 : ℕ) : ℤ) (by omega)
              (le_add_of_nonneg_left (Int.natCast_nonneg p))).toLinearEquiv
      | succ k ihk =>
        intro hk
        let s : ℕ := p + 2 - (k + 1)
        have hs : 2 ≤ s := by dsimp [s]; omega
        have hidx : (s : ℤ) + 1 = ((p + 2 - k : ℕ) : ℤ) := by dsimp [s]; omega
        have hnext : Module.Finite R ((E.page ((s : ℤ) + 1) (by omega)).X (p, 0)) := by
          have : Module.Finite R
              ((E.page ((p + 2 - k : ℕ) : ℤ) (by omega)).X (p, 0)) := ihk (by omega)
          exact Module.Finite.equiv
            (E.pageXIsoOfEq (p, 0) ((s : ℤ) + 1)
              ((p + 2 - k : ℕ) : ℤ) hidx (by omega)).toLinearEquiv.symm
        exact reverse_bottom_step E p s hs hnext (fun a q ha =>
          spectral_entry_finite_of_le E (a, q) (hleft a q ha) (s : ℤ) (by omega))
    have : Module.Finite R ((E.page ((p + 2 - p : ℕ) : ℤ) (by omega)).X (p, 0)) :=
      hback p le_rfl
    exact Module.Finite.equiv
      (E.pageXIsoOfEq (p, 0) ((p + 2 - p : ℕ) : ℤ) 2 (by omega) (by omega)).toLinearEquiv

end Submission.Lib.HS304SpectralFinite
