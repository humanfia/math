import Submission.Obl.Mazur__pointed_curve_smooth_abel_sum.Powers
import Submission.Obl.Mazur__pointed_curve_smooth_abel_sum.Subgroup
import Submission.Obl.Mazur__proper_generic_graph_model_at_five
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.Reduced
import Submission.Lib.PrimeChartGenericFiber
import Submission.Lib.DominantDivisorFamily
namespace Submission.Obl.Mazur__pointed_curve_smooth_abel_sum
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Submission.Lib.PointedAlbanese Submission.Lib.AbelSum
universe u
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] {X : Over (Spec (.of K))}
    {J : AbelianScheme (Spec (.of K))} {b : X ⟶ J.group.X}
    {c : 𝟙_ (Over (Spec (.of K))) ⟶ X}
attribute [local instance] smooth_power proper_power geometricallyIrreducible_power
theorem proper_sumMap [IsProper X.hom] (n : ℕ) : IsProper (sumMap J b n).left := by
  have := J.proper
  have : IsProper ((sumMap J b n).left ≫ J.group.X.hom) := by rw [Over.w]; infer_instance
  exact IsProper.of_comp _ J.group.X.hom
attribute [local instance] proper_sumMap
/-- Since the images of sums form a directed family of irreducible closed sets,
one of them contains all the others. Codimensions are finite. -/
theorem exists_maximal_sum [Smooth X.hom] [GeometricallyIrreducible X.hom] [IsProper X.hom]
    (hc : c ≫ b = η[J.group.X]) :
    ∃ n, ∀ m, Set.range (sumMap J b m).left ⊆ Set.range (sumMap J b n).left := by
  have hI (n : ℕ) := GeometricallyIrreducible.irreducibleSpace_of_subsingleton (Power X n).hom
  let y (n : ℕ) := (sumMap J b n).left (genericPoint (Power X n).left)
  have factor {n m : ℕ} (e : Power X n ⟶ Power X m) (he : e ≫ sumMap J b m = sumMap J b n) :
      y n ≤ y m := by
    change y m ⤳ (sumMap J b n).left (genericPoint (Power X n).left)
    rw [← he]
    exact (genericPoint_specializes _).map (sumMap J b m).left.continuous
  have hpair (m n : ℕ) : y m ≤ y (m+n) ∧ y n ≤ y (m+n) := by
    constructor
    · obtain ⟨e, he⟩ := exists_sumMap_mul J b (𝟙 (Power X m)) (Pi.lift fun _ : Fin n => toUnit _ ≫ c)
      exact factor e (by simpa only [Category.id_comp, base_sumMap hc, _root_.mul_one] using he)
    · obtain ⟨e, he⟩ := exists_sumMap_mul J b (Pi.lift fun _ : Fin m => toUnit _ ≫ c) (𝟙 (Power X n))
      exact factor e (by simpa only [Category.id_comp, base_sumMap hc, _root_.one_mul] using he)
  let codim (n : ℕ) := Order.coheight (y n)
  let n := Function.argmin codim
  have := J.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian J.group.X.hom
  refine ⟨n, fun m => ?_⟩
  obtain ⟨hn, hm⟩ := hpair n m
  have hle : y (n+m) ≤ y n := by
    by_contra hn'
    have hfin := ringKrullDim_lt_top (R := J.group.X.left.presheaf.stalk (y (n+m)))
    rw [ringKrullDim_stalk_eq_coheight, ← WithBot.coe_top] at hfin
    exact Function.not_lt_argmin codim (n+m)
      (Order.coheight_strictAnti (lt_of_le_not_ge hn hn') (WithBot.coe_lt_coe.mp hfin))
  rintro _ ⟨w, rfl⟩
  exact (Specializes.trans (hm.trans hle : y n ⤳ y m)
    ((genericPoint_specializes w).map (sumMap J b m).left.continuous)).mem_closed
    (sumMap J b n).left.isClosedMap.isClosed_range ⟨_, rfl⟩
/-- Every ordered sum factors through its schematic image with a proper
surjection. Its image is geometrically integral. -/
theorem image_factor [Smooth X.hom] [GeometricallyIrreducible X.hom] [IsProper X.hom]
    (n : ℕ) :
    ∃ (H : Over (Spec (.of K))) (q : Power X n ⟶ H) (j : H ⟶ J.group.X),
      IsClosedImmersion j.left ∧ Surjective q.left ∧ GeometricallyIntegral H.hom ∧
        q ≫ j = sumMap J b n := by
  let f := (sumMap J b n).left
  let H := Over.mk (f.imageι ≫ J.group.X.hom)
  let q : Power X n ⟶ H := Over.homMk f.toImage (by change _ ≫ f.imageι ≫ _ = _; simp [f])
  let j : H ⟶ J.group.X := Over.homMk f.imageι
  have : IsProper f := proper_sumMap n
  have : IsProper (f.toImage ≫ f.imageι) := by simpa
  have := IsProper.of_comp f.toImage f.imageι
  have : IsSchemeTheoreticallyDominant q.left :=
    Submission.Obl.Mazur__proper_generic_graph_model_at_five.schematicallyDominant_toImage _
  have : GeometricallyReduced (Power X n).hom :=
    Submission.Obl.Mazur__abelian_hom_connected_finite_factor.geometricallyReduced_of_smooth _
  have := GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible (Power X n).hom
  have : QuasiCompact q.left := inferInstanceAs (QuasiCompact f.toImage)
  refine ⟨H, q, j, inferInstanceAs (IsClosedImmersion f.imageι), ?_,
    Submission.Lib.PrimeChartGenericFiber.geometricallyIntegral_of_dense q, Over.OverMorphism.ext f.toImage_imageι⟩
  exact ⟨Set.range_eq_univ.mp (f.toImage.isClosedMap.isClosed_range.closure_eq.symm.trans
    f.toImage.denseRange.closure_range)⟩
/-- Over an arbitrary field a single ordered sum of a pointed Albanese map on
a smooth proper geometrically integral variety is surjective. -/
theorem exists_surjective_sum [Smooth X.hom] [GeometricallyIntegral X.hom] [IsProper X.hom]
    (hb : IsAlbanese c J b) : ∃ n, Surjective (sumMap J b n).left := by
  obtain ⟨n, hn⟩ := exists_maximal_sum hb.1
  obtain ⟨H, q, j, hj, hq, hH, hqj⟩ := image_factor (b := b) n
  have := J.proper
  have := J.smooth
  have : IsProper H.hom := by rw [← j.w]; infer_instance
  have := LocallyOfFiniteType.isLocallyNoetherian H.hom
  have := GeometricallyIntegral.isIntegral_of_subsingleton H.hom
  have : IsIntegral (H ⊗ H).left := inferInstanceAs (IsIntegral (pullback H.hom H.hom))
  have hmax (m : ℕ) : Set.range (sumMap J b m).left ⊆ Set.range j.left :=
    (hn m).trans (by rw [← hqj]; exact Set.range_comp_subset_range q.left j.left)
  have := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  obtain ⟨a, ha⟩ : ∃ a : X ⟶ H, a ≫ j = b := by
    apply lift_of_range
    let t : X ⟶ Power X 1 := Pi.lift fun _ => 𝟙 X
    have ht : t ≫ sumMap J b 1 = b := by
      have := J.commutative
      simp [comp_sumMap, t]
    rintro _ ⟨x, rfl⟩
    exact hmax 1 ⟨t.left x, congrArg (fun f : X ⟶ J.group.X => f.left x) ht⟩
  let e := c ≫ a
  have he : e ≫ j = η[J.group.X] := by rw [show e = c ≫ a from rfl, Category.assoc, ha, hb.1]
  obtain ⟨m, hm⟩ : ∃ m : H ⊗ H ⟶ H, m ≫ j = (j ⊗ₘ j) ≫ μ[J.group.X] := by
    apply lift_of_range
    have : MorphismProperty.IsStableUnderComposition (@AlgebraicGeometry.Surjective.{u}) :=
      ⟨fun f g hf hg => ⟨hg.1.comp hf.1⟩⟩
    have hsur : Surjective (q ⊗ₘ q).left := by
      rw [Over.tensorHom_left]
      exact MorphismProperty.pullbackMap (P := @AlgebraicGeometry.Surjective.{u}) hq hq q.w.symm q.w.symm
    obtain ⟨w, hw⟩ := exists_sumMap_mul J b (fst (Power X n) (Power X n)) (snd (Power X n) (Power X n))
    rintro _ ⟨x, rfl⟩
    obtain ⟨v, rfl⟩ := hsur.surj x
    apply hmax (n+n)
    refine ⟨w.left v, ?_⟩
    change (w ≫ sumMap J b (n+n)).left v = ((q ⊗ₘ q) ≫ (j ⊗ₘ j) ≫ μ[J.group.X]).left v
    rw [hw, tensorHom_comp_tensorHom_assoc, hqj]
    simp only [mul_eq_mul, comp_mul, tensorHom_fst, tensorHom_snd]
  obtain ⟨B, i, hi, he'⟩ := abelianSubvariety j e he m hm
  have hz : c ≫ a ≫ i.inv = η[B.group.X] := (Category.assoc ..).symm.trans he'
  obtain ⟨s, ⟨hs, hbs⟩, -⟩ := hb.2 B (a ≫ i.inv) hz
  have hfac : b ≫ s ≫ i.hom ≫ j = b := by
    rw [← Category.assoc b s, hbs, Category.assoc, i.inv_hom_id_assoc, ha]
  have hcomp : IsMonHom (s ≫ i.hom ≫ j) := inferInstance
  have hid := (hb.2 J b hb.1).unique (y₁ := s ≫ i.hom ≫ j) (y₂ := 𝟙 J.group.X)
    ⟨hcomp, hfac⟩ ⟨inferInstance, Category.comp_id _⟩
  refine ⟨n, ⟨fun z => ?_⟩⟩
  obtain ⟨v, hv⟩ := q.left.surjective ((s ≫ i.hom).left z)
  refine ⟨v, ?_⟩
  rw [← hqj, Over.comp_left, Scheme.Hom.comp_apply, hv]
  exact congrArg (fun f : J.group.X ⟶ J.group.X => f.left z) hid
end Submission.Obl.Mazur__pointed_curve_smooth_abel_sum
