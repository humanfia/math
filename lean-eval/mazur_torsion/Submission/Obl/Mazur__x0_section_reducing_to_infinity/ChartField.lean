import Submission.Lib.PrimeChartNormalization
import Submission.Obl.Mazur__x0_section_reducing_to_infinity.Section
import Submission.Obl.Mazur__x0_section_reducing_to_infinity.Normalization
namespace Submission.Obl.Mazur__x0_section_reducing_to_infinity
open Polynomial Submission.Lib.ModularCuspChart
open Submission.Lib.ModularPolynomialChart Submission.Lib.PrimeModularPolynomial
open IsLocalRing
noncomputable section
private abbrev S := PowerSeries BaseRing
private abbrev ι := algebraMap S (FractionRing S)
private abbrev B := Polynomial BaseRing
private abbrev K := FractionRing B
private abbrev lineEquiv := Submission.Lib.PrimeChartNormalization.reciprocalLineEquiv
private abbrev chartToField := Submission.Lib.PrimeChartNormalization.chartToFunction
private theorem chartToField_inj (p : ℕ) : Function.Injective (chartToField p) :=
  fun _ _ h => Subtype.ext (IsFractionRing.injective _ _ (congrArg Subtype.val h))
private abbrev lineMap (p : ℕ) := (aeval (R := BaseRing) (parameter p)).toRingHom
local instance (p : ℕ) : Algebra B (chartAlgebra p) := (lineMap p).toAlgebra
local instance (p : ℕ) : Algebra B (functionField p) := ((chartToField p).comp (lineMap p)).toAlgebra
private def chartEmbedding (p : ℕ) : chartAlgebra p →ₐ[B] functionField p :=
  { chartToField p with commutes' := fun _ => rfl }
private theorem coe_lineMap (p : ℕ) (P : B) : ((lineMap p P : chartAlgebra p) : S) =
    (lineEquiv P : S) :=
  (aeval_algHom_apply (chartAlgebra p).val (parameter p) P).symm.trans
    (aeval_algHom_apply reciprocalLine.val (⟨invJ, Algebra.subset_adjoin rfl⟩ : reciprocalLine) P)
private theorem fieldMap_injective (p : ℕ) : Function.Injective (algebraMap B (functionField p)) := by
  intro a b hab
  apply lineEquiv.injective
  apply Subtype.ext
  rw [← coe_lineMap p, ← coe_lineMap p]
  exact congrArg Subtype.val (chartToField_inj p hab)
private theorem chartIntegral (p : ℕ) (b : chartAlgebra p) : IsIntegral B (chartEmbedding p b) := by
  apply IsIntegral.map (chartEmbedding p)
  obtain ⟨f, hf, hfb⟩ := b.property.1
  refine ⟨f.map lineEquiv.symm.toRingHom, hf.map _, Subtype.ext ?_⟩
  change (chartAlgebra p).val.toRingHom ((f.map _).eval₂ (lineMap p) b) = 0
  rw [hom_eval₂, eval₂_map]
  convert hfb using 2 <;> try rfl
  apply RingHom.ext
  intro a
  exact (coe_lineMap p (lineEquiv.symm a)).trans (congrArg Subtype.val (lineEquiv.apply_symm_apply a))
local instance (p : ℕ) : FaithfulSMul B (functionField p) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr (fieldMap_injective p)
local instance (p : ℕ) : Algebra K (functionField p) := FractionRing.liftAlgebra _ _
local instance (p : ℕ) : IsScalarTower B K (functionField p) := FractionRing.isScalarTower_liftAlgebra _ _
/-- Over the rational function field, the other reciprocal invariant is
recovered by dividing t^p by z. -/
private theorem chartField_generated (p : ℕ) (z : chartAlgebra p)
    (hz : (z : S) * PowerSeries.subst (PowerSeries.X ^ p) invJ = invJ ^ p) :
    IntermediateField.adjoin K {chartEmbedding p z} = ⊤ := by
  let L := functionField p
  let E := IntermediateField.adjoin K {chartEmbedding p z}
  let M := E.toSubfield.map L.subtype
  have hline (a : reciprocalLine) : ι (a : S) ∈ M := by
    let P := lineEquiv.symm a
    refine Subfield.mem_map.mpr ⟨algebraMap K L (algebraMap B K P), E.algebraMap_mem _, ?_⟩
    rw [← IsScalarTower.algebraMap_apply]
    change ι ((lineMap p P : chartAlgebra p) : S) = _
    rw [coe_lineMap, lineEquiv.apply_symm_apply]
  have ht : ι invJ ∈ M := hline ⟨_, Algebra.subset_adjoin rfl⟩
  have hmz : ι (z : S) ∈ M :=
    Subfield.mem_map.mpr ⟨chartEmbedding p z, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _), rfl⟩
  have hnz : (z : S) ≠ 0 := fun h => (pow_ne_zero p invJ_ne) (by simpa [h] using hz.symm)
  have hdiv : ι (PowerSeries.subst (PowerSeries.X ^ p) invJ) = (ι invJ)^p / ι (z : S) := by
    apply (eq_div_iff ((map_ne_zero_iff ι (IsFractionRing.injective _ _)).mpr hnz)).mpr
    rw [← map_mul, mul_comm, hz, map_pow]
  have hle : L ≤ M := by
    apply Subfield.closure_le.mpr
    rintro a (⟨u, hu, rfl⟩ | rfl)
    · exact hline ⟨u, hu⟩
    · exact hdiv ▸ M.div_mem (M.pow_mem ht _) hmz
  apply top_unique
  intro x _
  exact (Subfield.map_mem_map L.subtype).mp (hle x.property)
/-- A plane point with the two width-one cusp residues gives a character of
the full integral chart, with the same closed point as constant evaluation. -/
theorem lift_oriented_chart (p : ℕ) [Fact p.Prime] (a b : BaseRing)
    (ha : a ∈ maximalIdeal BaseRing) (hb : residue BaseRing b = 1)
    (hroot : (cuspEquation p a).eval b = 0) :
    ∃ y : chartAlgebra p →ₐ[BaseRing] BaseRing, y (parameter p) = a ∧
      ∀ d, residue BaseRing (y d) = residue BaseRing (PowerSeries.constantCoeff (d : S)) := by
  let z := cuspCoordinate p
  let L := functionField p
  let F := cuspEquation p (X : B)
  let g := eval₂RingHom (evalRingHom a) b
  let c := PowerSeries.constantCoeff.comp (chartAlgebra p).val.toRingHom
  let r := residue BaseRing
  have hgen := chartField_generated p z (cuspCoordinate_mul p)
  have hz : IsIntegral K (chartEmbedding p z) := (chartIntegral p z).tower_top
  have htop : Algebra.adjoin K {chartEmbedding p z} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hz.isAlgebraic, hgen]
    rfl
  have : FiniteDimensional K (⊤ : IntermediateField K L) :=
    hgen ▸ IntermediateField.adjoin.finiteDimensional hz
  have : FiniteDimensional K L := Module.Finite.equiv IntermediateField.topEquiv.toLinearEquiv
  have : Module.IsTorsionFree B L :=
    Module.isTorsionFree_iff_faithfulSMul.mpr inferInstance
  have hF : aeval (R := B) z F = 0 := by
    change F.eval₂ (lineMap p) z = 0
    rw [eval₂_eq_eval_map, map_cuspEquation]
    simpa [lineMap] using cuspCoordinate_root p
  have hg : g F = 0 := by
    change F.eval₂ _ b = 0
    rwa [eval₂_eq_eval_map, map_cuspEquation, coe_evalRingHom, eval_X]
  have ha₀ := (residue_eq_zero_iff a).mpr ha
  have hu : IsUnit (g F.derivative) := by
    change IsUnit (F.derivative.eval₂ (evalRingHom a) b)
    rw [eval₂_eq_eval_map, ← derivative_map, map_cuspEquation, coe_evalRingHom, eval_X]
    exact cuspEquation_derivative_unit p ha hb
  have hline : (r.comp c).comp (lineMap p) = r.comp (evalRingHom a) := by
    apply Polynomial.ringHom_ext
    · intro u
      change r (PowerSeries.constantCoeff (((aeval (parameter p) (C u) : chartAlgebra p) : S))) = r ((C u).eval a)
      simp
    · change r (PowerSeries.constantCoeff (((aeval (parameter p) (X : B) : chartAlgebra p) : S))) = r (X.eval a)
      rw [aeval_X, eval_X]
      change r (PowerSeries.constantCoeff invJ) = r a
      rw [invJ_const, map_zero, ha₀]
  have hred (P : B[X]) : r (g P) = r (c (aeval z P)) := by
    change r (P.eval₂ _ b) = (r.comp c) (P.eval₂ (lineMap p) z)
    rw [hom_eval₂, hom_eval₂, hline]
    congr 1
    change r b = r (PowerSeries.constantCoeff (cuspCoordinate p : S))
    rw [cuspCoordinate_const, map_one, hb]
  obtain ⟨y, hy, hyd⟩ := lift_simple_root (K := K) (chartEmbedding p) (chartToField_inj p)
    (chartIntegral p) z htop F hF c g hg hu hred
  have hyline (Q : B) : y (lineMap p Q) = Q.eval a := by
    change y (algebraMap B (chartAlgebra p) Q) = Q.eval a
    simpa only [aeval_C, g, coe_eval₂RingHom, eval₂_C, coe_evalRingHom] using hy (C Q)
  let Y : chartAlgebra p →ₐ[BaseRing] BaseRing := { y with
    commutes' u := by
      change y (algebraMap BaseRing (chartAlgebra p) u) = u
      simpa only [lineMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        aeval_C, eval_C] using hyline (C u) }
  refine ⟨Y, ?_, hyd⟩
  change y (parameter p) = a
  simpa only [lineMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, eval_X] using hyline X
end
end Submission.Obl.Mazur__x0_section_reducing_to_infinity
