import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.IsogenyGoodModel
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.RationalCyclotomicKernel
import Submission.Lib.EisensteinWeakDescent.RationalKummer
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
open AlgebraicGeometry CategoryTheory MonObj GrpObj Submission.Lib.PointedAlbanese
open Submission.Lib.EisensteinWeakDescent.RationalKummer
noncomputable section
attribute [local instance] AbelianScheme.commutative
/-- Good reduction of a rational abelian variety at the rational localization at q. -/
def HasGoodReductionAt (A : AbelianScheme (Spec (.of ℚ))) (q : ℕ) [Fact q.Prime] : Prop :=
  ∃ J : AbelianScheme (Spec (.of (primeLocalRing q))), Nonempty ((generic ℚ).mapGrp.obj J.group ≅ A.group)
/-- An abelian variety has a good model at every prime different from the level p. -/
def GoodAway (A : AbelianScheme (Spec (.of ℚ))) (p : ℕ) : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], q ≠ p → HasGoodReductionAt A q
variable (A B : AbelianScheme (Spec (.of ℚ))) (h : A.group ⟶ B.group) [Surjective h.hom.hom.left]
include h in
/-- Good reduction away from the level passes to abelian quotients. -/
theorem GoodAway.quotient {p : ℕ} (hg : GoodAway A p) : GoodAway B p := by
  intro q hq ne
  have := primeLocalRing_dvr q
  obtain ⟨J, ⟨e⟩⟩ := hg q ne
  exact good_reduction_of_good_source A B h J e
variable [AlgebraicGeometry.IsFinite h.hom.hom.left] {n : ℕ} [NeZero n]
  {L : Type} [Field L] [Algebra ℚ L] [IsAlgClosed L] [IsGalois ℚ L]
  (χ : (geometricMap h.hom.hom L).ker ≃* rootsOfUnity n L) (hc : IsCyclotomic h.hom.hom χ)
include hc in
/-- All representatives of a global point have the specified valuations away from p. -/
theorem admissible_of_represents {p : ℕ} (hg : GoodAway A p)
    {b : Over.mk (𝟙 (Spec (.of ℚ))) ⟶ B.group.X} {a : ℚˣ} (ha : Represents h.hom.hom χ b a) :
    a ∈ admissibleUnits n p := by
  intro q hq ne
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨J, ⟨e⟩⟩ := hg q ne
  exact valuation_dvd_at_good_source A B h χ hc q J e b a ha
include hc in
/-- The global Kummer class is unramified outside the level prime. -/
theorem cokernel_embeds_unramified {p : ℕ} (hg : GoodAway A p) :
    ∃ δ : ((Over.mk (𝟙 (Spec (.of ℚ))) ⟶ B.group.X) ⧸ (rationalMap h.hom.hom).range) →*
        unramifiedOutside n p, Function.Injective δ ∧
      ∀ b a, Represents h.hom.hom χ b a →
        (δ (QuotientGroup.mk b)).val = classOf n a := by
  have := A.smooth
  obtain ⟨d, hd, hrep⟩ := isogeny_cokernel_embeds h.hom.hom χ hc
  have hrange (x) : d x ∈ unramifiedOutside n p := by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨a, ha⟩ := exists_representative h.hom.hom χ hc b
      (Submission.Lib.AbelianTorsionPoints.lift_geometric_points_of_surjective h.hom.hom
        (pointDomain ℚ L).hom (extend L b))
    exact ⟨a, admissible_of_represents A B h χ hc hg ha, (hrep b a ha).symm⟩
  exact ⟨d.codRestrict _ hrange, fun _ _ e ↦ hd (congrArg Subtype.val e), hrep⟩
include hc in
/-- A cyclotomic layer of order n contributes at most n to the rational
cokernel-to-kernel ratio, including the sign in even degree. The divisibility
retains all prime-to-n information. -/
theorem single_prime_isogeny_index {p : ℕ} (hp : p.Prime) (hg : GoodAway A p) :
    Finite (rationalMap h.hom.hom).ker ∧ (rationalMap h.hom.hom).range.FiniteIndex ∧
    (rationalMap h.hom.hom).range.index ∣ n * Nat.card (rationalMap h.hom.hom).ker := by
  obtain ⟨e⟩ := rational_kernel_equiv h.hom.hom χ hc
  have hker := (Nat.card_congr e.toEquiv).trans (card_rootsOfUnity_rat n)
  have hcard : Nat.card (unramifiedOutside n p) = n * Nat.card (rationalMap h.hom.hom).ker := by
    rw [hker]
    by_cases he : Even n
    · simp only [he, ↓reduceIte, card_unramifiedOutside_even (NeZero.pos n) he hp, Nat.mul_comm 2]
    · simp only [he, ↓reduceIte, card_unramifiedOutside (Nat.not_even_iff_odd.mp he) hp, Nat.mul_one]
  have hk : Finite (rationalMap h.hom.hom).ker := by
    apply Nat.finite_of_card_ne_zero
    rw [hker]
    split <;> decide
  obtain ⟨d, hd, _⟩ := cokernel_embeds_unramified A B h χ hc hg
  have hdiv := Subgroup.card_dvd_of_injective d hd
  rw [hcard, ← Subgroup.index_eq_card] at hdiv
  exact ⟨hk, ⟨fun e ↦ (mul_ne_zero (NeZero.ne n) Nat.card_pos.ne')
    (zero_dvd_iff.mp (e ▸ hdiv))⟩, hdiv⟩
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
