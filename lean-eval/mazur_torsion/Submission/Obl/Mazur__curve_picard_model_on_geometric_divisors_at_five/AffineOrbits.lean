import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.DeckBaseChange
import Mathlib.AlgebraicGeometry.QuasiAffine
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace DeckAction
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
universe u
noncomputable section
theorem exists_basicOpen {R : CommRingCat.{u}} {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : ι → PrimeSpectrum R) (U : (Spec R).Opens) (h : ∀ i, p i ∈ U) :
    ∃ r : R, (∀ i, p i ∈ PrimeSpectrum.basicOpen r) ∧ PrimeSpectrum.basicOpen r ≤ U := by
  classical
  obtain ⟨I,hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp U.isOpen.isClosed_compl
  have non (i : ι) : ¬ I ≤ (p i).asIdeal := by
    intro le
    have hx : p i ∈ PrimeSpectrum.zeroLocus (I : Set R) := le
    rw [← hI] at hx
    exact hx (h i)
  let j : ι := Classical.choice ‹Nonempty ι›
  obtain ⟨r,hr,hn⟩ := Set.not_subset.mp <| (Ideal.subset_union_prime (s := Finset.univ)
    (f := fun i => (p i).asIdeal) j j fun i _ _ _ => (p i).isPrime).not.mpr
      (show ¬ ∃ i ∈ Finset.univ, I ≤ (p i).asIdeal from fun ⟨i,_,hi⟩ => non i hi)
  refine ⟨r,fun i hi => hn (Set.mem_iUnion₂.mpr ⟨i,Finset.mem_univ i,hi⟩), ?_⟩
  intro x hx
  by_contra he
  have hc : x ∈ PrimeSpectrum.zeroLocus (I : Set R) := by rw [← hI]; exact he
  exact hx (hc hr)
variable {X Y Z : Scheme.{u}} {q : Y ⟶ X} {G : Type*} [Group G] (A : DeckAction q G)
theorem isIso_hom (g : G) : IsIso (A.hom g) :=
  ⟨A.hom g⁻¹, by rw [← A.mul, mul_inv_cancel, A.one], by rw [← A.mul, inv_mul_cancel, A.one]⟩
variable [Fintype G]
/-- The intersection of the finitely many translates of an open. -/
def stableOpen (U : Y.Opens) : Y.Opens := ⨅ g : G, A.hom g ⁻¹ᵁ U
theorem mem_stableOpen {U : Y.Opens} {y : Y} :
    y ∈ A.stableOpen U ↔ ∀ g, A.hom g y ∈ U := by
  change y ∈ (↑(⨅ g : G, A.hom g ⁻¹ᵁ U) : Set Y) ↔ _
  rw [Opens.coe_iInf, Set.mem_iInter]
  rfl
theorem stableOpen_fixed (g : G) (U : Y.Opens) : A.hom g ⁻¹ᵁ A.stableOpen U = A.stableOpen U := by
  ext y
  change A.hom g y ∈ A.stableOpen U ↔ y ∈ A.stableOpen U
  rw [mem_stableOpen, mem_stableOpen]
  have eq (k : G) : A.hom k (A.hom g y) = A.hom (g * k) y := by rw [A.mul]; rfl
  simp only [eq]
  constructor
  · intro h k
    simpa using h (g⁻¹ * k)
  · exact fun h k => h (g * k)
theorem exists_stable_affine (j : Y ⟶ Z) [IsOpenImmersion j] [IsAffine Z] (y : Y) :
    ∃ U : Y.Opens, y ∈ U ∧ IsAffineOpen U ∧ ∀ g, A.hom g ⁻¹ᵁ U = U := by
  let i := j ≫ Z.isoSpec.hom
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (j ≫ Z.isoSpec.hom))
  obtain ⟨r,hr,hrU⟩ := exists_basicOpen (fun g => i (A.hom g y)) i.opensRange
    (fun g => ⟨A.hom g y,rfl⟩)
  let V := i ⁻¹ᵁ PrimeSpectrum.basicOpen r
  have aff : IsAffineOpen V := (IsAffineOpen.Spec_basicOpen r).preimage_of_isOpenImmersion i hrU
  have : IsSeparated (terminal.from Y) := by rw [← terminal.comp_from j]; infer_instance
  refine ⟨A.stableOpen V, A.mem_stableOpen.mpr hr, ?_,fun g => A.stableOpen_fixed g V⟩
  have (g : G) : IsIso (A.hom g) := A.isIso_hom g
  exact IsAffineOpen.iInf (fun g => aff.preimage_of_isIso (A.hom g))
end
end DeckAction
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
