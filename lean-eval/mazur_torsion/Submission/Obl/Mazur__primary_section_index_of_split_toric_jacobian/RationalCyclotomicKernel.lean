import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.IsogenyDescent
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
open AlgebraicGeometry CategoryTheory MonObj
universe u
noncomputable section
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [IsGalois K L]
variable {A B : Over (Spec (.of K))} [GrpObj A] [GrpObj B] (h : A ⟶ B) [IsMonHom h]
private def extendKernel : (rationalMap h).ker →* (geometricMap h L).ker where
  toFun z := ⟨extend L z.val, by
    change (_ ≫ z.val) ≫ h = 1
    rw [Category.assoc, show z.val ≫ h = 1 from z.prop, comp_one]⟩
  map_one' := Subtype.ext (comp_one _)
  map_mul' _ _ := Subtype.ext (MonObj.comp_mul ..)
private theorem kernel_descends (z : (geometricMap h L).ker)
    (hz : ∀ g : Gal(L/K), onKernel h g z = z) :
    ∃ y : (rationalMap h).ker, extendKernel h y = z := by
  obtain ⟨y, hy⟩ := exists_of_fixed z.val (fun g ↦ congrArg Subtype.val (hz g))
  have eq : extend L (y ≫ h) = (1 : pointDomain K L ⟶ B) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ h) hy).trans z.prop)
  have hk : y ≫ h = 1 := extend_injective L (eq.trans (comp_one _).symm)
  exact ⟨⟨y, hk⟩, Subtype.ext hy⟩
variable {n : ℕ} (χ : (geometricMap h L).ker ≃* rootsOfUnity n L)
variable (hc : IsCyclotomic h χ)
private abbrev rootsIn : rootsOfUnity n K →* rootsOfUnity n L :=
  restrictRootsOfUnity (algebraMap K L) n
omit [IsGalois K L] in
private theorem rootsIn_injective : Function.Injective (rootsIn (K := K) (L := L) (n := n)) :=
  fun _ _ e ↦ Subtype.ext (Units.ext ((algebraMap K L).injective
    (congrArg (fun z : rootsOfUnity n L ↦ z.val.val) e)))
include hc in
/-- A Galois-equivariant geometric identification induces an identification
of the rational kernel with the rational roots of unity. -/
theorem rational_kernel_equiv :
    Nonempty ((rationalMap h).ker ≃* rootsOfUnity n K) := by
  let F := χ.toMonoidHom.comp (extendKernel h)
  have hf : Function.Injective F := χ.injective.comp (fun x y e ↦
    Subtype.ext (extend_injective L (congrArg Subtype.val e)))
  have hr : F.range = (rootsIn (K := K) (L := L)).range := by
    apply le_antisymm
    · rintro _ ⟨z,rfl⟩
      let t := F z
      have hfix (g : Gal(L/K)) : onKernel h g (extendKernel h z) = extendKernel h z :=
        Subtype.ext (conj_extend g z.val)
      obtain ⟨u, hu⟩ := unit_descends t.val (fun g ↦ (hc g _).symm.trans
        (congrArg (fun k ↦ (χ k).val) (hfix g)))
      have hi : Function.Injective (extUnit (K := K) (L := L)) := fun a b e ↦
        Units.ext ((algebraMap K L).injective (congrArg Units.val e))
      have hp : u^n = 1 := by
        apply hi
        rw [map_pow, show extUnit u = t.val from hu, t.prop, map_one]
      exact ⟨⟨u, hp⟩, Subtype.ext hu⟩
    · rintro _ ⟨u,rfl⟩
      let t := rootsIn (K := K) (L := L) u
      let z := χ.symm t
      have hz (g : Gal(L/K)) : onKernel h g z = z := by
        apply χ.injective
        apply Subtype.ext
        rw [hc]
        change g • (χ (χ.symm t)).val = (χ (χ.symm t)).val
        rw [MulEquiv.apply_symm_apply]
        exact Units.ext (g.commutes u.val.val)
      obtain ⟨x, hx⟩ := kernel_descends h z hz
      exact ⟨x, (congrArg χ hx).trans (χ.apply_symm_apply t)⟩
  exact ⟨(MonoidHom.ofInjective hf).trans
    ((MulEquiv.subgroupCongr hr).trans (MonoidHom.ofInjective (rootsIn_injective (L := L))).symm)⟩
private theorem rational_root_order {n : ℕ} [NeZero n] (z : rootsOfUnity n ℚ) :
    z.val.val = 1 ∨ z.val.val = -1 := by
  have e : z.val.val ^ n = 1 := congrArg Units.val z.prop
  have ha := (abs_pow_eq_one z.val.val (NeZero.ne n)).mp (by rw [e, abs_one])
  exact abs_eq (by norm_num : (0:ℚ) ≤ 1) |>.mp ha
/-- The rational kernel contributes one point at odd exponent and two at even exponent. -/
theorem card_rootsOfUnity_rat (n : ℕ) [NeZero n] :
    Nat.card (rootsOfUnity n ℚ) = if Even n then 2 else 1 := by
  classical
  by_cases he : Even n
  · simp only [he, ↓reduceIte]
    let t : rootsOfUnity n ℚ := ⟨-1, he.neg_one_pow⟩
    have ht : t ≠ 1 := fun e ↦ (by norm_num : (-1 : ℚ) ≠ 1) (congrArg (fun z : rootsOfUnity n ℚ ↦ z.val.val) e)
    let f : Bool → rootsOfUnity n ℚ := fun b ↦ if b then t else 1
    have hf : Function.Injective f := by
      rintro (_ | _) (_ | _) h
      all_goals simp_all [f]
    have hs : Function.Surjective f := by
      intro z
      rcases rational_root_order z with h | h
      · exact ⟨false, (Subtype.ext (Units.ext h)).symm⟩
      · exact ⟨true, (Subtype.ext (Units.ext h)).symm⟩
    exact (Nat.card_congr (Equiv.ofBijective f ⟨hf,hs⟩).symm).trans (by simp)
  · have hz' (z : rootsOfUnity n ℚ) : z = 1 := by
      apply Subtype.ext
      apply Units.ext
      rcases rational_root_order z with hz | hz
      · exact hz
      · have hp : z.val.val^n = 1 := congrArg Units.val z.prop
        rw [hz, (Nat.not_even_iff_odd.mp he).neg_one_pow] at hp
        norm_num at hp
    have : Subsingleton (rootsOfUnity n ℚ) := ⟨fun x y ↦ (hz' x).trans (hz' y).symm⟩
    simp only [he, ↓reduceIte, Nat.card_eq_one_iff_unique]
    exact ⟨inferInstance, inferInstance⟩
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
