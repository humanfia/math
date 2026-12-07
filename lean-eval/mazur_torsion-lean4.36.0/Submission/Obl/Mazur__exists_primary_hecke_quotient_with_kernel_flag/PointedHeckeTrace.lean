import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.HeckeCommuting
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ChartFunctionField
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.RationalPrimeTrace
import Submission.Lib.CuspDivisorFiber
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open AlgebraicGeometry CategoryTheory Limits MonObj PowerSeries
open Submission.Lib.ModularCuspChart Submission.Lib.HeckeCuspDisk
open Submission.Lib.PrimeChartGenericFiber Submission.Lib.PrimeEisensteinQuotient
open Submission.Lib.PointedAlbanese
noncomputable section
private def center : fieldQ ℂ ⟶ complexDiskQ :=
  testMap constantCoeff (RingHom.ext_rat _ _)
private abbrev fromComplex : fieldQ ℂ ⟶ Over.mk (𝟙 baseQ) :=
  Over.homMk (fieldQ ℂ).hom (Category.comp_id _)
/-- Every branch in a prime correspondence meets the width-one cusp at
the center of the complex disk. -/
theorem center_arcQ (p : ℕ) (k : ℕ+) (z : ℂ) :
    center ≫ arcQ p k z = fromComplex ≫ infinityQ p := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · rw [Over.comp_left, Over.comp_left, Category.assoc, genericArc_fst, Category.assoc,
      Submission.Lib.CuspDivisorFiber.pullSection_fst]
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change constantCoeff (branch complexEmbedding k k.pos.ne' z x.val) = complexEmbedding (constantCoeff x.val)
    have h := coeff_branch_mul complexEmbedding k k.pos.ne' z x.val 0
    simpa only [Nat.mul_zero, pow_zero, _root_.one_mul, coeff_zero_eq_constantCoeff_apply] using h
  · exact (Over.w (center ≫ arcQ p k z)).trans (Over.w _).symm
/-- On the generic chart this is the ordinary-point trace before
invoking the universal property of the Albanese. -/
def RationalPrimeTrace {p : ℕ} {J : AbelianScheme baseQ} (a f : chartQ p ⟶ J.group.X)
    (r : ℕ) (hr : r.Prime) : Prop :=
  letI := J.commutative
  genericArc (sourceArc p r hr.pos) ≫ f = ∏ i : Index p r, genericArc (targetArc i) ≫ a
theorem rationalPrimeTrace_pointed {p r : ℕ} {hr : r.Prime} {J : AbelianScheme baseQ}
    {a f : chartQ p ⟶ J.group.X} (ha : infinityQ p ≫ a = η[J.group.X])
    (hf : RationalPrimeTrace a f r hr) : infinityQ p ≫ f = η[J.group.X] := by
  let := J.commutative
  have hflat := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap ℚ ℂ))).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr (inferInstance : Module.FaithfullyFlat ℚ ℂ))
  have := hflat.1
  have := hflat.2
  have : Epi fromComplex.left := Flat.epi_of_flat_of_surjective (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℂ)))
  have := Over.epi_of_epi_left fromComplex
  have hone : fromComplex ≫ η[J.group.X] = 1 := rfl
  have hbranch (k : ℕ+) (z : ℂ) : center ≫ arcQ p k z ≫ a = 1 := by
    rw [← Category.assoc, center_arcQ, Category.assoc, ha, hone]
  have h (i : Index p r) : center ≫ genericArc (targetArc i) ≫ a = 1 :=
    hbranch ⟨ramification i, pow_pos (divisor_pos i.1) _⟩ (phase i)
  apply (cancel_epi fromComplex).mp
  rw [← Category.assoc, ← center_arcQ p ⟨r, hr.pos⟩ 1, Category.assoc]
  change center ≫ genericArc (sourceArc p r hr.pos) ≫ f = _
  rw [hf, comp_prod_points, hone]
  exact Finset.prod_eq_one fun i _ ↦ h i
/-- Construct the actual prime Hecke algebra of the rational Jacobian
from the chart-valued traces, with all commutation relations deduced on
the common ramified disk. -/
theorem nonempty_heckeModel_of_chart_traces {p : ℕ} (hp : p.Prime) (J : AbelianScheme baseQ)
    (a : chartQ p ⟶ J.group.X) (ha : IsAlbanese (infinityQ p) J a)
    (htrace : ∀ r (hr : r.Prime), ∃ f : chartQ p ⟶ J.group.X, RationalPrimeTrace a f r hr) :
    Nonempty (Model p) := by
  apply nonempty_heckeModel_of_prime_traces hp J a ha
  intro r hr
  obtain ⟨f, hf⟩ := htrace r hr
  obtain ⟨h, ⟨hh, he⟩, _⟩ := ha.2 J f (rationalPrimeTrace_pointed ha.1 hf)
  refine ⟨Grp.homMk h, ?_⟩
  change genericArc (sourceArc p r hr.pos) ≫ (a ≫ h) = _
  rw [he]
  exact hf
/-- The rational chart Albanese carries its faithful commutative algebra
of prime Hecke operators, including the operator at the level. -/
theorem nonempty_heckeModel_of_chartAlbanese {p : ℕ} (hp : p.Prime)
    (J : AbelianScheme baseQ) (a : chartQ p ⟶ J.group.X) (ha : IsAlbanese (infinityQ p) J a) :
    Nonempty (Model p) :=
  nonempty_heckeModel_of_chart_traces hp J a ha (exists_rational_prime_trace p hp a)
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
