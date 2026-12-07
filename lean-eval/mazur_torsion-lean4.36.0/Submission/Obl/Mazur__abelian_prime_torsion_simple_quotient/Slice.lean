import Mathlib
import Submission.Lib.PointedAlbanese
import Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five.OpenMaps
namespace Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open TopologicalSpace
open Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five (overOpen openIncl)
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {S : Scheme.{u}}
/-- The addition map restricted in its two coordinates. -/
abbrev sliceSum {A D Z : Over S} [MonObj A] (m : D ⟶ A) (i : Z ⟶ A) :
    D ⊗ Z ⟶ A := (fst D Z ≫ m) * (snd D Z ≫ i)
private def shearRight (A : Over S) [GrpObj A] : A ⊗ A ≅ A ⊗ A where
  hom := lift (fst A A * snd A A) (snd A A)
  inv := lift (fst A A / snd A A) (snd A A)
  hom_inv_id := by ext1 <;> simp [GrpObj.comp_div]
  inv_hom_id := by ext1 <;> simp [comp_mul]
private theorem finite_slice_graph {A D Z : Over S} [GrpObj A] (m : D ⟶ A) (i : Z ⟶ A)
    [IsFinite m.left] [IsFinite i.left] : IsFinite (lift (sliceSum m i) (snd D Z ≫ i)).left := by
  have : IsFinite (m ⊗ₘ i).left := MorphismProperty.pullbackMap (P := @IsFinite)
    ‹IsFinite m.left› ‹IsFinite i.left› m.w.symm i.w.symm
  have e : (m ⊗ₘ i) ≫ (shearRight A).hom = lift (sliceSum m i) (snd D Z ≫ i) := by
    ext1 <;> simp [shearRight, comp_mul]
  rw [← e, Over.comp_left]
  exact inferInstanceAs (IsFinite ((m ⊗ₘ i).left ≫ (Over.forget S).map (shearRight A).hom))
private theorem tensor_range {X Y A B : Over S} (f : X ⟶ A) (g : Y ⟶ B) :
    Set.range (f ⊗ₘ g).left = (fst A B).left ⁻¹' Set.range f.left ∩ (snd A B).left ⁻¹' Set.range g.left := by
  rw [Over.tensorHom_left]
  exact Scheme.Pullback.range_map _ _ _ _ _ _ _ _ _
private theorem affine_product_open [IsAffine S] {A B : Over S}
    {U : A.left.Opens} {V : B.left.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsAffineOpen ((fst A B).left ⁻¹ᵁ U ⊓ (snd A B).left ⁻¹ᵁ V) := by
  let f := openIncl A U
  let g := openIncl B V
  have : IsAffine (overOpen A U).left := hU
  have : IsAffine (overOpen B V).left := hV
  have : IsAffine ((overOpen A U) ⊗ (overOpen B V)).left :=
    inferInstanceAs (IsAffine (Limits.pullback (overOpen A U).hom (overOpen B V).hom))
  have : IsOpenImmersion f.left := inferInstanceAs (IsOpenImmersion U.ι)
  have : IsOpenImmersion g.left := inferInstanceAs (IsOpenImmersion V.ι)
  have : IsOpenImmersion (f ⊗ₘ g).left := by rw [Over.tensorHom_left]; infer_instance
  convert isAffineOpen_opensRange (f ⊗ₘ g).left using 1
  ext x
  change _ ↔ x ∈ Set.range (f ⊗ₘ g).left
  rw [tensor_range]
  change _ ↔ _ ∈ Set.range U.ι ∧ _ ∈ Set.range V.ι
  rw [U.range_ι, V.range_ι]
  rfl
/-- Select a point of a set whose closure is minimal among closures of its points. -/
private theorem minimal_contact {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    (s : Set X) (hs : s.Nonempty) : ∃ z ∈ s, ∀ w ∈ s, w ∈ closure {z} → w ⤳ z := by
  let C (z : X) := Closeds.closure ({z} : Set X)
  obtain ⟨z, hz, hmin⟩ := exists_minimalFor_of_wellFoundedLT (· ∈ s) C hs
  refine ⟨z, hz, fun w hw h ↦ ?_⟩
  have le : C w ≤ C z := Closeds.closure_le.mpr (Set.singleton_subset_iff.mpr h)
  have eq := le_antisymm le (hmin hw le)
  exact specializes_iff_mem_closure.mpr (show z ∈ C w from eq ▸ subset_closure (Set.mem_singleton z))
/-- A finite homomorphism admits a slice for addition with a nonempty finite
fiber near any prescribed point of the target. -/
theorem exists_finite_slice [IsAffine S] {A D : Over S} [GrpObj A] [GrpObj D]
    [IsProper A.hom] [IsProper D.hom] [NoetherianSpace A.left] (m : D ⟶ A) [IsMonHom m]
    [IsFinite m.left] (x : A.left) :
    ∃ (Z : Over S) (i : Z ⟶ A) (U : A.left.Opens), x ∈ U ∧
      x ∈ Set.range (sliceSum m i).left ∧ IsFinite ((sliceSum m i).left ∣_ U) := by
  let f := sliceSum m (𝟙 A)
  let t := snd D A
  let s := t.left '' (f.left ⁻¹' {x})
  have ef : lift (1 : A ⟶ D) (𝟙 A) ≫ f = 𝟙 A := by
    simp [f, sliceSum, comp_mul]
  have hs : s.Nonempty := by
    let y := (lift (1 : A ⟶ D) (𝟙 A)).left x
    exact ⟨_, y, congrArg (fun k : A ⟶ A => k.left x) ef, rfl⟩
  obtain ⟨z, ⟨y, hy, hz⟩, hmin⟩ := minimal_contact s hs
  let C := Closeds.closure ({z} : Set A.left)
  let I := Scheme.IdealSheafData.vanishingIdeal C
  let Z := Over.mk (I.subschemeι ≫ A.hom)
  let i : Z ⟶ A := Over.homMk I.subschemeι
  have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  have : IsProper Z.hom := inferInstanceAs (IsProper (I.subschemeι ≫ A.hom))
  let l := 𝟙 D ⊗ₘ i
  let q := sliceSum m i
  let g := snd D Z ≫ i
  have hq : l ≫ f = q := by simp [l,f,q,sliceSum,comp_mul]
  have hg : l ≫ t = g := by simp [l,t,g]
  have hr : Set.range i.left = C := I.range_subschemeι
  obtain ⟨v, hv⟩ : y ∈ Set.range l.left := by
    dsimp only [l]; rw [tensor_range]
    refine ⟨⟨_, rfl⟩, ?_⟩
    change t.left y ∈ Set.range i.left
    rw [hz, hr]
    exact subset_closure (Set.mem_singleton z)
  have hxq : x ∈ Set.range q.left := ⟨v, by
    rw [← hq, Over.comp_left, Scheme.Hom.comp_apply, hv]; exact hy⟩
  let V := (A.left.affineCover.f (A.left.affineCover.idx z)).opensRange
  have hzV : z ∈ V := A.left.affineCover.covers z
  have hV : IsAffineOpen V := isAffineOpen_opensRange _
  have fiber (v : (D ⊗ Z).left) (e : q.left v = x) : g.left v ∈ V := by
    apply (hmin (g.left v) _ _).mem_open V.isOpen hzV
    · refine ⟨l.left v, ?_, ?_⟩
      · exact (congrArg (fun k : D ⊗ Z ⟶ A => k.left v) hq).trans e
      · exact congrArg (fun k : D ⊗ Z ⟶ A => k.left v) hg
    · apply hr.le
      exact ⟨(snd D Z).left v, rfl⟩
  have : IsProper (D ⊗ Z).hom := by rw [Over.tensorObj_hom]; infer_instance
  have : IsProper (q.left ≫ A.hom) := q.w.symm ▸ inferInstance
  have := IsProper.of_comp q.left A.hom
  let bad := q.left '' ((g.left ⁻¹ᵁ V : (D ⊗ Z).left.Opens) : Set _)ᶜ
  have hbad : IsClosed bad := q.left.isClosedMap _ (g.left ⁻¹ᵁ V).isOpen.isClosed_compl
  have hxb : x ∉ bad := by rintro ⟨v,hv,e⟩; exact hv (fiber v e)
  obtain ⟨_, ⟨U,hU,rfl⟩, hxU, hUb⟩ :=
    A.left.isBasis_affineOpens.exists_subset_of_mem_open hxb hbad.isOpen_compl
  refine ⟨Z,i,U,hxU,hxq,IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, ?_⟩⟩
  have := finite_slice_graph m i
  let graph := lift q g
  have he : q.left ⁻¹ᵁ U = graph.left ⁻¹ᵁ ((fst A A).left ⁻¹ᵁ U ⊓ (snd A A).left ⁻¹ᵁ V) := by
    ext v
    have eq₁ : (fst A A).left (graph.left v) = q.left v :=
      congrArg (fun k : D ⊗ Z ⟶ A => k.left v) (lift_fst q g)
    have eq₂ : (snd A A).left (graph.left v) = g.left v :=
      congrArg (fun k : D ⊗ Z ⟶ A => k.left v) (lift_snd q g)
    change q.left v ∈ U ↔ _ ∈ U ∧ _ ∈ V
    rw [eq₁, eq₂]
    exact ⟨fun h ↦ ⟨h, by_contra fun hn ↦ hUb h ⟨v, hn, rfl⟩⟩, And.left⟩
  have : IsAffine (q.left ⁻¹ᵁ U).toScheme := by
    rw [he]; exact (affine_product_open hU hV).preimage graph.left
  have : IsAffine (Scheme.Opens.toScheme (X := A.left) U) := hU
  infer_instance
end
end Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient
