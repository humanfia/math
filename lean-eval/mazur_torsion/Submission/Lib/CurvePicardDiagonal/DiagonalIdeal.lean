import Submission.Lib.CurvePicardDiagonal.Generators
namespace Submission.Lib.CurvePicardDiagonal
open AlgebraicGeometry CategoryTheory Limits Scheme.IdealSheafData
open scoped TensorProduct Pointwise
open Algebra
noncomputable section
universe u
private theorem diagonal_chart_square {V U X S : Scheme.{u}} (p : V ⟶ U) (f : X ⟶ S)
    (j : V ⟶ X) (i : U ⟶ S) [Mono j] (h : p ≫ i = j ≫ f) :
    IsPullback (pullback.diagonal p) j (pullback.map p p f f j j i h h) (pullback.diagonal f) := by
  let m := pullback.map p p f f j j i h h
  have hf : m ≫ pullback.fst f f = pullback.fst p p ≫ j := pullback.lift_fst ..
  have hs : m ≫ pullback.snd f f = pullback.snd p p ≫ j := pullback.lift_snd ..
  refine ⟨⟨pullback.hom_ext ?_ ?_⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
  · simp [pullback.map]
  · simp [pullback.map]
  · exact fun t => t.fst ≫ pullback.fst p p
  · intro t
    have h1 : t.fst ≫ pullback.fst p p ≫ j = t.snd := by
      rw [← hf, ← Category.assoc, t.condition]; simp
    have h2 : t.fst ≫ pullback.snd p p ≫ j = t.snd := by
      rw [← hs, ← Category.assoc, t.condition]; simp
    apply pullback.hom_ext
    · simp
    · simpa only [Category.assoc, pullback.diagonal_snd, Category.comp_id] using
        (cancel_mono j).mp (by simpa only [Category.assoc] using h1.trans h2.symm)
  · intro t
    rw [Category.assoc, ← hf, ← Category.assoc, t.condition]; simp
  · intro t l h₁ _
    rw [← h₁]
    simp
private theorem hasGeneratorAt_chart {S X : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
    {A B : CommRingCat.{u}} (p : A ⟶ B) (j : Spec B ⟶ X) (i : Spec A ⟶ S)
    [IsOpenImmersion j] [IsOpenImmersion i] (h : Spec.map p ≫ i = j ≫ f)
    (hsm : RingHom.IsStandardSmoothOfRelativeDimension 1 p.hom) (x : Spec B) :
    HasGeneratorAt (pullback.diagonal f).ker (pullback.diagonal f (j x)) := by
  let := p.hom.toAlgebra
  have : IsStandardSmoothOfRelativeDimension 1 A B := hsm
  have : Nontrivial B := nontrivial_of_ne (0 : B) 1 (fun e => x.isPrime.ne_top
    ((Ideal.eq_top_iff_one _).mpr (e ▸ x.asIdeal.zero_mem)))
  let μ : CommRingCat.of (B ⊗[A] B) ⟶ B := CommRingCat.ofHom (TensorProduct.lmul' A : _ →ₐ[A] B).toRingHom
  let m := pullback.map (Spec.map p) (Spec.map p) f f j j i h h
  let e := pullbackSpecIso A B B
  let w := e.inv ≫ m
  have hw : Spec.map μ ≫ w = j ≫ pullback.diagonal f := by
    rw [show Spec.map μ ≫ w = (Spec.map μ ≫ e.inv) ≫ m from (Category.assoc ..).symm,
      ← diagonal_SpecMap A B]
    exact (diagonal_chart_square (Spec.map p) f j i h).w
  let I := (pullback.diagonal f).ker
  have hi : I.comap m = (pullback.diagonal (Spec.map p)).ker :=
    ker_comap_of_isPullback (diagonal_chart_square (Spec.map p) f j i h)
  have hμ : I.comap w = (Spec.map μ).ker := by
    rw [comap_comp, hi]
    apply ker_comap_of_isPullback (g := 𝟙 _)
    apply IsPullback.of_vert_isIso
    exact ⟨(diagonal_SpecMap A B).symm.trans (Category.id_comp _).symm⟩
  obtain ⟨g, r, _, hr, hrg⟩ := diagonal_ideal_generator A B
  have hI : specIdeal _ (I.comap w) = KaehlerDifferential.ideal A B := by rw [hμ, specIdeal_ker]; rfl
  have hx : r ∉ ((Spec.map μ) x).asIdeal := by
    have hmr : μ r = 1 := by
      change μ (r - 1) = 0 at hr
      rwa [map_sub, map_one, sub_eq_zero] at hr
    exact fun hmem => x.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (hmr ▸ (show μ r ∈ x.asIdeal from hmem)))
  have hv := hasGeneratorAt_spec (I.comap w) (g := g.val) (r := r) (hI.symm ▸ g.property)
    (hI.symm ▸ hrg) ((Spec.map μ) x) hx
  have ht := hasGeneratorAt_of_openImmersion w I ((Spec.map μ) x) hv
  rwa [← Scheme.Hom.comp_apply, hw, Scheme.Hom.comp_apply] at ht
theorem diagonal_hasGeneratorAt {X S : Scheme.{u}} (f : X ⟶ S) [SmoothOfRelativeDimension 1 f]
    [IsSeparated f] (z : ↥(pullback f f)) : HasGeneratorAt (pullback.diagonal f).ker z := by
  by_cases hz : z ∈ Set.range (pullback.diagonal f)
  · obtain ⟨x, rfl⟩ := hz
    obtain ⟨U, hU, V, hV, hx, e, hsm⟩ :=
      SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := f) x
    obtain ⟨x', hx'⟩ : x ∈ Set.range hV.fromSpec := by
      change x ∈ hV.fromSpec.opensRange
      rwa [hV.opensRange_fromSpec]
    rw [← hx']
    exact hasGeneratorAt_chart f _ _ _ (hU.SpecMap_appLE_fromSpec f hV e) hsm x'
  · apply hasGeneratorAt_of_notMem
    change z ∉ ((pullback.diagonal f).ker.support : Set _)
    rwa [Scheme.Hom.support_ker, (pullback.diagonal f).isClosedEmbedding.isClosed_range.closure_eq]
end
end Submission.Lib.CurvePicardDiagonal
