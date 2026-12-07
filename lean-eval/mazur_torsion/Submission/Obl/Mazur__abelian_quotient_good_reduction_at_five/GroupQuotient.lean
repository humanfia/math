import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.QuotientComparison
namespace Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
universe u
private abbrev Cover {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) :=
  Flat f.left ∧ Surjective f.left ∧ QuasiCompact f.left
set_option backward.isDefEq.respectTransparency false in
private theorem cover_tensor {S : Scheme.{u}} {X Y X' Y' : Over S}
    {f : X ⟶ Y} {g : X' ⟶ Y'} (hf : Cover f) (hg : Cover g) : Cover (f ⊗ₘ g) :=
  ⟨MorphismProperty.pullbackMap (P := @Flat) hf.1 hg.1 f.w.symm g.w.symm,
   MorphismProperty.pullbackMap (P := @Surjective) hf.2.1 hg.2.1 f.w.symm g.w.symm,
   MorphismProperty.pullbackMap (P := @QuasiCompact) hf.2.2 hg.2.2 f.w.symm g.w.symm⟩
private theorem cover_epi {S : Scheme.{u}} {X Y : Over S} {f : X ⟶ Y} (hf : Cover f) :
    Epi f := by
  obtain ⟨hflat, hsurj, _⟩ := hf
  have := Flat.epi_of_flat_of_surjective f.left
  exact Over.epi_of_epi_left f
/-- The product and inverse on a commutative group scheme descend along a
faithfully flat quasi-compact map whose scheme-valued fibers are the cosets of a subgroup. -/
theorem quotient_group_of_cosets {S : Scheme.{u}} {H J : Grp (Over S)}
    [IsCommMonObj J.X] (h : H ⟶ J) [Mono h.hom.hom] {Q : Over S} (π : J.X ⟶ Q)
    [Flat π.left] [Surjective π.left] [QuasiCompact π.left]
    (hc : ∀ (W : Over S) (x y : W ⟶ J.X), x ≫ π = y ≫ π ↔
      ∃ z : W ⟶ H.X, z ≫ h.hom.hom = x / y) :
    ∃ _ : GrpObj Q, IsMonHom π ∧ IsPullback h.hom.hom (toUnit H.X) π η[Q] := by
  have hcπ : Cover π := ⟨inferInstance, inferInstance, inferInstance⟩
  have hc₂ := cover_tensor hcπ hcπ
  have ⟨hflat₂, hsurj₂, hqc₂⟩ := hc₂
  have hmul {W : Over S} (a b c d : W ⟶ J.X) (hab : a ≫ π = b ≫ π)
      (hcd : c ≫ π = d ≫ π) : (a * c) ≫ π = (b * d) ≫ π := by
    obtain ⟨u, hu⟩ := (hc W a b).mp hab
    obtain ⟨v, hv⟩ := (hc W c d).mp hcd
    exact (hc W _ _).mpr ⟨u * v, by rw [mul_comp, hu, hv, div_mul_div_comm]⟩
  obtain ⟨m, hm⟩ := desc_of_kernel_pairs (π ⊗ₘ π) (μ[J.X] ≫ π) (by
    intro W a b hab
    have hf := congrArg (· ≫ fst Q Q) hab
    have hs := congrArg (· ≫ snd Q Q) hab
    simp only [Category.assoc, tensorHom_fst, tensorHom_snd] at hf hs
    rw [← Category.assoc, ← Category.assoc, MonObj.mul_eq_mul J.X, comp_mul, comp_mul]
    exact
      hmul (a ≫ fst _ _) (b ≫ fst _ _) (a ≫ snd _ _) (b ≫ snd _ _)
        (by simpa only [Category.assoc] using hf) (by simpa only [Category.assoc] using hs))
  obtain ⟨v, hv⟩ := desc_of_kernel_pairs π (ι[J.X] ≫ π) (by
    intro W a b hab
    obtain ⟨u, hu⟩ := (hc W a b).mp hab
    rw [← Category.assoc, ← Category.assoc, ← Hom.inv_def, ← Hom.inv_def]
    apply (hc W _ _).mpr
    exact ⟨u⁻¹, by rw [GrpObj.inv_comp, hu]; simp [div_eq_mul_inv, mul_comm]⟩)
  have hπ := cover_epi hcπ
  have hcid : Cover (𝟙 (𝟙_ (Over S))) := ⟨inferInstance, inferInstance, inferInstance⟩
  have h₁π := cover_epi (cover_tensor hcid hcπ)
  have hπ₁ := cover_epi (cover_tensor hcπ hcid)
  have h₃ := cover_epi (cover_tensor hc₂ hcπ)
  have mul_point {W : Over S} (a b : W ⟶ J.X) :
      lift (a ≫ π) (b ≫ π) ≫ m = (a * b) ≫ π := by
    rw [← lift_map_assoc, hm, Hom.mul_def, Category.assoc]
  let : GrpObj Q := {
    one := η[J.X] ≫ π
    mul := m
    inv := v
    one_mul := by
      rw [← cancel_epi (𝟙 (𝟙_ (Over S)) ⊗ₘ π)]
      have e : (𝟙 _ ⊗ₘ π) ≫ (η[J.X] ≫ π) ▷ Q = η[J.X] ▷ J.X ≫ (π ⊗ₘ π) := by
        simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
      rw [← Category.assoc, e, Category.assoc, hm, MonObj.one_mul_assoc]
      simp
    mul_one := by
      rw [← cancel_epi (π ⊗ₘ 𝟙 (𝟙_ (Over S)))]
      have e : (π ⊗ₘ 𝟙 _) ≫ Q ◁ (η[J.X] ≫ π) = J.X ◁ η[J.X] ≫ (π ⊗ₘ π) := by
        simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
      rw [← Category.assoc, e, Category.assoc, hm, MonObj.mul_one_assoc]
      simp
    mul_assoc := by
      rw [← cancel_epi ((π ⊗ₘ π) ⊗ₘ π)]
      have e : ((π ⊗ₘ π) ⊗ₘ π) ≫ m ▷ Q = μ[J.X] ▷ J.X ≫ (π ⊗ₘ π) := by
        simp only [← tensorHom_id, tensorHom_comp_tensorHom, hm, Category.id_comp, Category.comp_id]
      have e' : (π ⊗ₘ (π ⊗ₘ π)) ≫ Q ◁ m = J.X ◁ μ[J.X] ≫ (π ⊗ₘ π) := by
        simp only [← id_tensorHom, tensorHom_comp_tensorHom, hm, Category.id_comp, Category.comp_id]
      rw [← Category.assoc, e, Category.assoc, hm, MonObj.mul_assoc_assoc,
        associator_naturality_assoc, ← Category.assoc (π ⊗ₘ (π ⊗ₘ π)), e', Category.assoc, hm]
    left_inv := by
      rw [← cancel_epi π, comp_lift_assoc, hv, Category.comp_id]
      simpa [GrpObj.inv_eq_inv, Hom.one_def] using mul_point ι[J.X] (𝟙 J.X)
    right_inv := by
      rw [← cancel_epi π, comp_lift_assoc, hv, Category.comp_id]
      simpa [GrpObj.inv_eq_inv, Hom.one_def] using mul_point (𝟙 J.X) ι[J.X] }
  have : IsMonHom π := ⟨rfl, hm.symm⟩
  refine ⟨inferInstance, inferInstance, IsPullback.mk' ?_ ?_ ?_⟩
  · change h.hom.hom ≫ π = 1
    rw [← one_comp π]
    exact (hc H.X _ _).mpr ⟨𝟙 _, by simp⟩
  · intro W a b e _
    exact (cancel_mono _).mp e
  · intro W a b e
    have e' : a ≫ π = (1 : W ⟶ J.X) ≫ π := by
      simpa only [one_comp, one_eq_one, comp_one] using e
    obtain ⟨z, hz⟩ := (hc W _ _).mp e'
    exact ⟨z, by simpa only [div_one] using hz, toUnit_unique _ _⟩
end Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
