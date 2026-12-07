-- Adapted from: here:o035
import Submission.Lib.GroupHomExtension.Descent
namespace Submission.Lib.GroupHomExtension
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
universe u
variable {S : Scheme.{u}} {G A U : Over S}
private noncomputable def shear (G : Over S) [GrpObj G] : G ⊗ G ≅ G ⊗ G where
  hom := lift (fst G G * snd G G) (snd G G)
  inv := lift (fst G G * (snd G G)⁻¹) (snd G G)
  hom_inv_id := by ext1 <;> simp [comp_mul, GrpObj.comp_inv]
  inv_hom_id := by ext1 <;> simp [comp_mul]
/-- The product of two points in a smooth group is smooth as a map from the product scheme,
also after restricting each input to an open subscheme. -/
theorem smooth_product_on_open [GrpObj G] [Smooth G.hom] (j : U ⟶ G) [IsOpenImmersion j.left] :
    Smooth (((j ⊗ₘ j) ≫ μ[G]).left) := by
  have hj : IsOpenImmersion (j ⊗ₘ j).left := by rw [Over.tensorHom_left]; infer_instance
  have hG : (shear G).hom ≫ fst G G = μ[G] := by simp [shear, mul_eq_mul]
  rw [← hG, Over.comp_left, Over.comp_left]
  have : Smooth (fst G G).left := inferInstanceAs (Smooth (Limits.pullback.fst G.hom G.hom))
  infer_instance
/-- Each rational point is a product of two points of a dense open after extending its field
of definition. Translation and inversion send the dense open to another open meeting it. -/
private theorem section_in_product_range [GrpObj G] [Subsingleton S] (j : U ⟶ G)
    [IsOpenImmersion j.left] [IsDominant j.left] (z : 𝟙_ (Over S) ⟶ G) (s : S) :
    z.left s ∈ Set.range (((j ⊗ₘ j) ≫ μ[G]).left) := by
  have : Nonempty G.left := ⟨z.left s⟩
  have := j.left.denseRange.nonempty
  let d := asIso ι[G] ≪≫ GrpObj.mulRight z
  have hD : (d.hom.left ⁻¹' Set.range j.left).Nonempty :=
    (Set.range_nonempty _).preimage d.hom.left.surjective
  obtain ⟨v, hv⟩ := j.left.denseRange.exists_mem_open
    (j.left.isOpenEmbedding.isOpen_range.preimage d.hom.left.continuous) hD
  let k := lift (𝟙 G) d.hom
  have hprod : k ≫ μ[G] = toUnit G ≫ z := by
    simp [k, d, mul_eq_mul, comp_mul, GrpObj.inv_eq_inv, GrpObj.mulRight]
  have h : k.left (j.left v) ∈ Set.range ((j ⊗ₘ j).left) := by
    rw [Over.tensorHom_left, Scheme.Pullback.range_map]
    constructor
    · change (fst G G).left (k.left (j.left v)) ∈ Set.range j.left
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, show k ≫ fst G G = 𝟙 G from lift_fst ..]
      exact ⟨v, rfl⟩
    · change (snd G G).left (k.left (j.left v)) ∈ Set.range j.left
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, show k ≫ snd G G = d.hom from lift_snd ..]
      exact hv
  obtain ⟨w, hw⟩ := h
  refine ⟨w, ?_⟩
  change μ[G].left ((j ⊗ₘ j).left w) = z.left s
  rw [hw, ← Scheme.Hom.comp_apply, ← Over.comp_left, hprod]
  exact congrArg (fun t : S => z.left t) (Subsingleton.elim _ _)
private theorem dominant_map_of_universallyOpen {S T : Scheme.{u}} (i : T ⟶ S) [UniversallyOpen i]
    {U G : Over S} (j : U ⟶ G) [IsDominant j.left] : IsDominant ((Over.pullback i).map j).left := by
  have heq := Scheme.image_preimage_eq_of_isPullback (base_change_square i j).flip Set.univ
  simp only [Set.preimage_univ, Set.image_univ] at heq
  constructor
  change Dense (Set.range _)
  rw [heq]
  exact j.left.denseRange.preimage (Limits.pullback.fst G.hom i).isOpenMap
private theorem dominant_map_of_dense_fibers (j : U ⟶ G)
    (hd : ∀ s, IsDominant ((Over.pullback (S.fromSpecResidueField s)).map j).left)
    (K : Type u) [Field K] (i : Spec (.of K) ⟶ S) : IsDominant ((Over.pullback i).map j).left := by
  obtain ⟨⟨s, φ⟩, rfl⟩ := (Scheme.SpecToEquivOfField K S).symm.surjective i
  let v := Spec.map φ
  let w := S.fromSpecResidueField s
  let e := Over.pullbackComp v w
  have := hd s
  have := dominant_map_of_universallyOpen v ((Over.pullback w).map j)
  change IsDominant ((Over.pullback (v ≫ w)).map j).left
  rw [← NatIso.naturality_2 e j, Over.comp_left, Over.comp_left,
    MorphismProperty.cancel_left_of_respectsIso (P := @IsDominant) _ _,
    MorphismProperty.cancel_right_of_respectsIso (P := @IsDominant) _ _]
  exact ‹IsDominant ((Over.pullback v).map ((Over.pullback w).map j)).left›
/-- A fiberwise dense open of a group scheme covers the group by products of pairs of
its points. Density is tested after field-valued base changes. -/
theorem surjective_product_of_fiberwise_dense [GrpObj G] (j : U ⟶ G) [IsOpenImmersion j.left]
    (hd : ∀ s, IsDominant ((Over.pullback (S.fromSpecResidueField s)).map j).left) :
    Surjective (((j ⊗ₘ j) ≫ μ[G]).left) := by
  constructor
  intro x
  let K := G.left.residueField x
  let t := G.left.fromSpecResidueField x
  let i := t ≫ G.hom
  let F := Over.pullback i
  let z : 𝟙_ (Over (Spec K)) ⟶ F.obj G :=
    Over.homMk (Limits.pullback.lift t (𝟙 _) (by simp [i])) (by simp [F])
  have : IsOpenImmersion (F.map j).left :=
    MorphismProperty.of_isPullback (base_change_square i j).flip (inferInstance : IsOpenImmersion j.left)
  have := dominant_map_of_dense_fibers j hd K i
  obtain ⟨w, hw⟩ := section_in_product_range (F.map j) z (IsLocalRing.closedPoint K)
  let p := (j ⊗ₘ j) ≫ μ[G]
  let m := Functor.LaxMonoidal.μ F U U
  have cmp : m ≫ F.map p = (F.map j ⊗ₘ F.map j) ≫ μ[F.obj G] := by
    rw [Functor.obj.μ_def, Functor.LaxMonoidal.μ_natural_assoc, ← Functor.map_comp]
  refine ⟨Limits.pullback.fst (U ⊗ U).hom i (m.left w), ?_⟩
  have hf := (base_change_square i p).w
  change p.left (Limits.pullback.fst (U ⊗ U).hom i (m.left w)) = x
  rw [← Scheme.Hom.comp_apply, ← hf]
  change Limits.pullback.fst G.hom i ((m ≫ F.map p).left w) = x
  rw [cmp, hw]
  change (z.left ≫ Limits.pullback.fst G.hom i) (IsLocalRing.closedPoint K) = x
  rw [show z.left ≫ Limits.pullback.fst G.hom i = t from Limits.pullback.lift_fst ..]
  exact G.left.fromSpecResidueField_apply x _
/-- Once a generic homomorphism is defined on an open whose pairwise products cover the group,
the products provide the integral extension by faithfully flat descent. -/
theorem extend_hom_of_product_cover {T : Scheme.{u}} (i : T ⟶ S) [QuasiCompact i]
    [IsSchemeTheoreticallyDominant i] [GrpObj G] [Smooth G.hom] [GrpObj A] [IsSeparated A.hom]
    (q : (Over.pullback i).obj G ⟶ (Over.pullback i).obj A) [IsMonHom q]
    (j : U ⟶ G) [IsOpenImmersion j.left] [Surjective (((j ⊗ₘ j) ≫ μ[G]).left)]
    (r : U ⟶ A) (hr : (Over.pullback i).map j ≫ q = (Over.pullback i).map r) :
    ∃ f : G ⟶ A, IsMonHom f ∧ (Over.pullback i).map f = q := by
  have := smooth_product_on_open j
  obtain ⟨f, hf⟩ := extend_of_cover i ((j ⊗ₘ j) ≫ μ[G]) q ((r ⊗ₘ r) ≫ μ[A]) (by
    simp only [mul_eq_mul, comp_mul, tensorHom_fst, tensorHom_snd, Functor.map_mul,
      Functor.map_comp, mul_comp, Category.assoc, hr])
  have hmap : IsMonHom ((Over.pullback i).map f) := hf ▸ inferInstanceAs (IsMonHom q)
  exact ⟨f, isMonHom_of_base_change i f, hf⟩
/-- An extension across an open dense in each fiber suffices to extend a homomorphism of
generic fibers of smooth groups. -/
theorem extend_hom_of_fiberwise_dense {T : Scheme.{u}} (i : T ⟶ S) [QuasiCompact i]
    [IsSchemeTheoreticallyDominant i] [GrpObj G] [Smooth G.hom] [GrpObj A] [IsSeparated A.hom]
    (q : (Over.pullback i).obj G ⟶ (Over.pullback i).obj A) [IsMonHom q]
    (j : U ⟶ G) [IsOpenImmersion j.left]
    (hd : ∀ s, IsDominant ((Over.pullback (S.fromSpecResidueField s)).map j).left)
    (r : U ⟶ A) (hr : (Over.pullback i).map j ≫ q = (Over.pullback i).map r) :
    ∃ f : G ⟶ A, IsMonHom f ∧ (Over.pullback i).map f = q := by
  have := surjective_product_of_fiberwise_dense j hd
  exact extend_hom_of_product_cover i q j r hr
end Submission.Lib.GroupHomExtension
