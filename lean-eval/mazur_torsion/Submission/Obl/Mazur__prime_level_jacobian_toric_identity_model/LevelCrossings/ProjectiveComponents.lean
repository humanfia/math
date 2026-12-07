import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.ProjectiveExtension
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.PolynomialComponents
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.ChartSupport
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticFibers
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open AlgebraicGeometry CategoryTheory Limits Polynomial
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open Submission.Obl.Mazur__prime_level_chart_compactification
open scoped TensorProduct
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2000] Ring.toIntAlgebra AddCommGroup.toIntModule
attribute [local instance 2100] Algebra.toModule
variable (p : ℕ) [hp : Fact p.Prime] (k : Type) [Field k]
/-- The generic point of each reciprocal branch lies on the finite chart. -/
theorem finite_chart_dense [CharP k p] [Algebra (ZMod p) k] :
    Dense (chartOpen p k 0 : Set (fiber p k).left) := by
  obtain ⟨Q,hQ,e,he⟩ := reciprocal_chart_presentation p k
  intro x
  by_cases hx : x ∈ chartOpen p k 0
  · exact subset_closure hx
  obtain ⟨z,rfl⟩ := reciprocal_covers_boundary p k x hx
  obtain ⟨s,w,rfl⟩ := chartComponents_cover p 1 e (reciprocal_fixed_dvd hp.out hQ) z
  let g := (chartComponents p 1 e s).left ≫ chartIn p k 1
  let η : PrimeSpectrum k[X] := ⊥
  have ha : g η ∈ chartOpen p k 0 := by
    apply (chart_overlap p k _).mpr
    change (componentMap p Q s) (e (tensorParameter p k)) ∉ (⊥ : Ideal k[X])
    rw [Ideal.mem_bot]
    cases s
    · exact (congrArg Prod.fst he).trans_ne X_ne_zero
    · exact (congrArg Prod.snd he).trans_ne (pow_ne_zero p X_ne_zero)
  have h := ((PrimeSpectrum.le_iff_specializes η w).mp bot_le).map g.continuous
  exact h.mem_closed isClosed_closure (subset_closure ha)
/-- A projective branch with the specified affine parametrization and no
extra points above the finite chart. -/
theorem projective_component (c : Fin 2) {Q : k[X]}
    (e : k ⊗[ℤ] chartOrder p c ≃ₐ[k] polynomialGluing p Q) (hQ : Q ∣ X-X^(p*p)) (s : Bool) :
    ∃ b : projectiveLine k ⟶ fiber p k,
      lineInclusion k ≫ b = chartComponents p c e s ≫ specialMark ℤ k (inclusion p c) ∧
      IsProper b.left ∧ ∀ x : (projectiveLine k).left,
        b.left x ∈ chartOpen p k c ↔ x ∈ Set.range (lineInclusion k).left := by
  have := proper_fiber p k
  let j := specialMark ℤ k (inclusion p c)
  let m := chartComponents p c e s
  obtain ⟨b,hb⟩ := (extend_line k (fiber p k)).surjective (m ≫ j)
  have : IsProper (projectiveLine k).hom := proper_structureMap k
  have : IsProper (b.left ≫ (fiber p k).hom) := b.w.symm ▸ ‹IsProper (projectiveLine k).hom›
  have hbP := IsProper.of_comp b.left (fiber p k).hom
  have : IsOpenImmersion (lineInclusion k).left := openImmersion_affineChart k
  have : IsIntegral (projectiveLine k).left := Submission.Lib.RationalCurveConstancy.projectiveLine_integral k
  have : Nonempty (polynomialLine k).left := ⟨(⊥ : PrimeSpectrum k[X])⟩
  have : IsDominant (lineInclusion k).left :=
    ⟨(lineInclusion k).left.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace _⟩
  have : IsClosedImmersion m.left := chartComponents_closed p c e hQ s
  have := MorphismProperty.overPullbackMap (P := @IsOpenImmersion) (scalarMap ℤ k) _ (open_inclusion p c)
  have : IsOpenImmersion j.left := inferInstanceAs
    (IsOpenImmersion ((affineFiberIso ℤ k (chartOrder p c)).inv.left ≫ (chartMorphism p k c).left))
  have hw : (lineInclusion k).left ≫ b.left = m.left ≫ j.left := congrArg CommaMorphism.left hb
  refine ⟨b,hb,hbP,fun x ↦ ⟨fun hx ↦ mem_range_of_proper_chart _ _ _ _ hw x
    ((chartIn_range p k c _).mpr hx),?_⟩⟩
  rintro ⟨y,rfl⟩
  apply (chartIn_range p k c _).mp
  exact ⟨m.left y,congrArg (fun f : (polynomialLine k).left ⟶ (fiber p k).left ↦ f y) hw.symm⟩
/-- Two projective lines cover the complete geometric fiber. Over the
finite chart their restrictions are the two explicit polynomial branches. -/
theorem projective_component_cover [CharP k p] [Algebra (ZMod p) k] :
    ∃ Q : (ZMod p)[X], Q.Separable ∧ 0 < Q.natDegree ∧ Q ∣ X-X^(p*p) ∧
      ∃ (e : k ⊗[ℤ] chartOrder p 0 ≃ₐ[k] polynomialGluing p (Q.map (algebraMap (ZMod p) k)))
        (b : Bool → (projectiveLine k ⟶ fiber p k)),
        (e (tensorFiniteParameter p k)).val = (X,X^p) ∧
        (∀ s, lineInclusion k ≫ b s = chartComponents p 0 e s ≫ specialMark ℤ k (inclusion p 0)) ∧
        (∀ s, IsProper (b s).left) ∧
        (∀ s x, (b s).left x ∈ chartOpen p k 0 ↔ x ∈ Set.range (lineInclusion k).left) ∧
        ∀ x, ∃ s, x ∈ Set.range (b s).left := by
  obtain ⟨Q,hs,hn,hd,e,he⟩ := finite_chart_presentation p k
  have hQ : Q.map (algebraMap (ZMod p) k) ∣ X-X^(p*p) := by
    simpa only [Polynomial.map_sub,Polynomial.map_pow,map_X] using
      Polynomial.map_dvd (algebraMap (ZMod p) k) hd
  choose b hw hproper hpre using projective_component p k 0 e hQ
  let Z := Set.range (b false).left ∪ Set.range (b true).left
  have closed : IsClosed Z := (b false).left.isClosedMap.isClosed_range.union
    (b true).left.isClosedMap.isClosed_range
  have sub : (chartOpen p k 0 : Set (fiber p k).left) ⊆ Z := by
    intro x hx
    obtain ⟨y,rfl⟩ := (chartIn_range p k 0 x).mpr hx
    obtain ⟨s,z,rfl⟩ := chartComponents_cover p 0 e hQ y
    have hz : (b s).left ((lineInclusion k).left z) =
        chartIn p k 0 ((chartComponents p 0 e s).left z) :=
      congrArg (fun f : polynomialLine k ⟶ fiber p k ↦ f.left z) (hw s)
    cases s
    · exact Or.inl ⟨_,hz⟩
    · exact Or.inr ⟨_,hz⟩
  refine ⟨Q,hs,hn,hd,e,b,he,hw,hproper,hpre,fun x ↦ ?_⟩
  rcases closure_minimal sub closed (finite_chart_dense p k x) with h | h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
