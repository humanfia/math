import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.EffectivePoint
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.LevelSectionBound
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.ComponentClosure
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.SmoothBranchPoint
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalCurve.ModularPencil
-- Adapted from this tree, o097/x0223, SemistablePicard/LevelPointDivisor.lean at e3ce46c.
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory Limits Polynomial TopologicalSpace
open Submission.Lib.CurvePicard CurveDivisors Submission.Lib.CurvePicardDiagonal Submission.Lib.AbelFiberDegree
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open FrameSections LevelCrossings NodalCurve
open scoped TensorProduct Pointwise
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] Ring.toIntAlgebra AddCommGroup.toIntModule
attribute [local instance 2100] Algebra.toModule
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k]
local instance : IsIntegral (projectiveLine k).left := Submission.Lib.RationalCurveConstancy.projectiveLine_integral k
local instance : SmoothOfRelativeDimension 1 (projectiveLine k).hom := projective_line_smooth k
local instance : AlgebraicGeometry.IsNoetherian (projectiveLine k).left := projective_line_noetherian k
private abbrev finiteMark := (specialMark ℤ k (inclusion p 0)).left
local instance : IsOpenImmersion (finiteMark p k) := by
  have := MorphismProperty.overPullbackMap (P := @IsOpenImmersion) (scalarMap ℤ k) _ (open_inclusion p 0)
  exact inferInstanceAs (IsOpenImmersion ((affineFiberIso ℤ k (chartOrder p 0)).inv.left ≫ (chartMorphism p k 0).left))
omit [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k] in
private theorem value_on_finite {Q : k[X]} (e : k ⊗[ℤ] chartOrder p 0 ≃ₐ[k] polynomialGluing p Q)
    (b : Bool → (projectiveLine k ⟶ fiber p k))
    (hb : ∀ s, lineInclusion k ≫ b s = chartComponents p 0 e s ≫ specialMark ℤ k (inclusion p 0))
    (t : k) :
    ((valueMap k t ≫ lineInclusion k).left ≫ (b false).left) =
      Spec.map (CommRingCat.ofHom (branchValue p e t)) ≫ finiteMark p k := by
  change (valueMap k t).left ≫ (lineInclusion k).left ≫ (b false).left = _
  rw [show (lineInclusion k).left ≫ (b false).left = _ from congrArg Over.Hom.left (hb false)]
  change Spec.map _ ≫ Spec.map _ ≫ _ = _
  rw [← Category.assoc,← Spec.map_comp]
  rfl
omit [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k] in
private theorem misses_other {Q : k[X]} (e : k ⊗[ℤ] chartOrder p 0 ≃ₐ[k] polynomialGluing p Q)
    (b : Bool → (projectiveLine k ⟶ fiber p k))
    (hb : ∀ s, lineInclusion k ≫ b s = chartComponents p 0 e s ≫ specialMark ℤ k (inclusion p 0))
    (hpre : ∀ s x, (b s).left x ∈ chartOpen p k 0 ↔ x ∈ Set.range (lineInclusion k).left)
    (t : k) (r : k ⊗[ℤ] chartOrder p 0) (h₁ : branchValue p e t r = 1) (h₂ : (e r).val.2 = 0) :
    let i := (valueMap k t ≫ lineInclusion k).left ≫ (b false).left
    i (IsLocalRing.closedPoint k) ∉ Set.range (b true).left := by
  let j := finiteMark p k
  let z := (Spec.map (CommRingCat.ofHom (branchValue p e t))) (IsLocalRing.closedPoint k)
  let i := (valueMap k t ≫ lineInclusion k).left ≫ (b false).left
  have he : i (IsLocalRing.closedPoint k) = j z := congrArg
    (fun f : Spec (.of k) ⟶ (fiber p k).left => f (IsLocalRing.closedPoint k)) (value_on_finite p k e b hb t)
  change i (IsLocalRing.closedPoint k) ∉ Set.range (b true).left
  rintro ⟨y,hy⟩
  have hV : (b true).left y ∈ chartOpen p k 0 := by
    rw [hy,he]
    exact (chartIn_range p k 0 _).mp ⟨z,rfl⟩
  obtain ⟨w,rfl⟩ := (hpre true y).mp hV
  have he' : (b true).left ((lineInclusion k).left w) = j ((chartComponents p 0 e true).left w) :=
    congrArg (fun v : polynomialLine k ⟶ fiber p k => v.left w) (hb true)
  have eq := j.isOpenEmbedding.injective (he'.symm.trans (hy.trans he))
  have hm : r ∈ ((chartComponents p 0 e true).left w).asIdeal := by
    change (e r).val.2 ∈ w.asIdeal
    rw [h₂]
    exact Ideal.zero_mem _
  rw [eq] at hm
  change branchValue p e t r ∈ (IsLocalRing.closedPoint k).asIdeal at hm
  rw [h₁] at hm
  exact (IsLocalRing.closedPoint k).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm isUnit_one)
private theorem sub_one_ker {A K : Type*} [CommRing A] [CommRing K] (v : A →+* K) {r : A}
    (h : v r = 1) : r-1 ∈ RingHom.ker v := by
  change v (r-1) = 0
  rw [map_sub,map_one,h,sub_self]
/-- On the geometric modular level fiber, all pole divisors of multiplicity
below the conductor degree at this one marked smooth point have exactly one
independent section. The degree-zero case is included. -/
theorem level_point_divisors_with_presentation :
    ∃ (Q : (ZMod p)[X]), Q.Separable ∧ 0 < Q.natDegree ∧ Q ∣ X-X^(p*p) ∧
      ∃ (e : k ⊗[ℤ] chartOrder p 0 ≃ₐ[k] polynomialGluing p (Q.map (algebraMap (ZMod p) k)))
        (b : Bool → (projectiveLine k ⟶ fiber p k)) (t : k)
        (I : (fiber p k).left.IdealSheafData) (hI : CartierIdeal.IsCartier I),
        (e (tensorFiniteParameter p k)).val = (X,X^p) ∧
        (∃ r, branchValue p e t r = 1 ∧ (e r).val.2 = 0) ∧
        I = (Spec.map (CommRingCat.ofHom (branchValue p e t)) ≫ (specialMark ℤ k (inclusion p 0)).left).ker ∧
        I = ((valueMap k t ≫ lineInclusion k ≫ b false).left).ker ∧
        Picard.pull (b false).left (CartierIdeal.lineClass I hI) =
          lineClass (dvr_curve_point (projectiveLine k).hom) (.ofAdd (Finsupp.single (linePoint k t) 1)) ∧
        Picard.pull (b true).left (CartierIdeal.lineClass I hI) = 1 ∧
        ∀ n : ℕ, n < Q.natDegree →
          Module.finrank k (overSections (fiber p k).hom ((CartierIdeal.presentation I hI).frames⁻¹^n) ⊤) = 1 := by
  classical
  obtain ⟨Q,hs,hn,hd,e,b,he,hb,hclosed,hpre,hcover⟩ := projective_lines_at_level p k
  obtain ⟨t,g,r,hg,h₁,hr,h₂,hle⟩ := first_branch_point p hs.map e
  let v := branchValue p e t
  let f := (valueMap k t ≫ lineInclusion k).left
  let i := f ≫ (b false).left
  let I := i.ker
  have : IsProper (projectiveLine k).hom := proper_structureMap k
  have hf : IsClosedImmersion f := isClosedImmersion_of_comp_eq_id (projectiveLine k).hom f
    (valueMap k t ≫ lineInclusion k).w
  have : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (f ≫ (b false).left))
  have hi : i = Spec.map (CommRingCat.ofHom v) ≫ finiteMark p k := value_on_finite p k e b hb t
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom v) ≫ finiteMark p k) := hi ▸ ‹IsClosedImmersion i›
  have hI : CartierIdeal.IsCartier I := by
    change CartierIdeal.IsCartier i.ker
    rw [hi]
    exact cartier_of_evaluation _ v (branch_value_surjective p e t) h₁ hg (sub_one_ker v hr) hle
  have hIb : I.comap (b false).left = f.ker := ker_comap_of_isPullback
    (IsPullback.of_vert_isIso_mono (show CommSq f (𝟙 _) (b false).left i from ⟨(Category.id_comp _).symm⟩))
  let a := linePoint k t
  let hD := dvr_curve_point (projectiveLine k).hom
  have hc₁ : Picard.pull (b false).left (CartierIdeal.lineClass I hI) = lineClass hD (.ofAdd (Finsupp.single a 1)) :=
    pull_point_class (b false).left I hI f hIb a rfl hD
  have hc₂ : Picard.pull (b true).left (CartierIdeal.lineClass I hI) = 1 := by
    apply SectionIdeal.pull_lineClass_off_support
    intro y
    change (b true).left y ∉ (i.ker.support : Set _)
    rw [support_point_ker]
    exact fun h => misses_other p k e b hb hpre t r hr h₂ ⟨y,h⟩
  refine ⟨Q,hs,hn,hd,e,b,t,I,hI,he,⟨r,hr,h₂⟩,congrArg Scheme.Hom.ker hi,?_,hc₁,hc₂,?_⟩
  · change _ = (f ≫ (b false).left).ker
    rfl
  intro n hlt
  let E := CartierIdeal.presentation I hI
  let F := E.frames⁻¹^n
  let D : Point (projectiveLine k).left →₀ ℤ := n • (-Finsupp.single a 1)
  have hm : (QuotientGroup.mk F : Picard.Group (fiber p k).left) = (CartierIdeal.lineClass I hI)⁻¹^n := rfl
  obtain ⟨S,hsS,_,bound⟩ := marked_section_bound p k hs e b hb hcover
  have hub : Module.finrank k (overSections (fiber p k).hom F ⊤) ≤ 1 := by
    apply bound F D
    · rw [hm,map_pow,map_inv,hc₁,← map_inv,← map_pow]
      rfl
    · rw [hm,map_pow,map_inv,hc₂,inv_one,one_pow]
    · rw [show OrderedDivisor.degree D = n • (-OrderedDivisor.degree (Finsupp.single a 1)) from
          (map_nsmul ..).trans (congrArg (n • ·) (map_neg ..))]
      simp only [OrderedDivisor.degree,Finsupp.liftAddHom_apply_single,AddMonoidHom.id_apply,
        nsmul_eq_mul,mul_neg,mul_one,neg_neg]
      exact_mod_cast hlt
  have : Nonempty (fiber p k).left := ⟨i (IsLocalRing.closedPoint k)⟩
  have hlow := positive_sections (modular_pencil p k) E n
  change 0 < Module.finrank k (overSections (fiber p k).hom F ⊤) at hlow
  exact le_antisymm hub hlow
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
