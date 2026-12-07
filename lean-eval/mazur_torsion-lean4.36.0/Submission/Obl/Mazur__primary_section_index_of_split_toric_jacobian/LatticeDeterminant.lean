import Mathlib
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.LatticeDeterminant
open Module Submodule
noncomputable section
variable {R M : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Infinite R]
  [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
/-- The index of multiplication by a nonzero scalar is multiplicative, including at a DVR. -/
private def scalarIndex : R →* ℕ where
  toFun r := (Ideal.span {r}).cardQuot
  map_one' := by rw [Ideal.span_singleton_one, cardQuot_top]
  map_mul' x y := by rw [← Ideal.span_singleton_mul_span_singleton, cardQuot_mul]
/-- Smith diagonalization computes the index of an injective endomorphism over a PID
by the cardinal of the quotient by its determinant. -/
theorem cardQuot_range (f : M →ₗ[R] M) (hf : Function.Injective f) :
    f.range.cardQuot = (Ideal.span {LinearMap.det f}).cardQuot := by
  classical
  let b := Module.Free.chooseBasis R M
  let e := LinearEquiv.ofInjective f hf
  let h := e.symm.finrank_eq
  let a := smithNormalFormCoeffs b h
  let b₁ := smithNormalFormTopBasis b h
  let b₂ := smithNormalFormBotBasis b h
  let g := f.range.subtype ∘ₗ (b₁.equiv b₂ (Equiv.refl _) : M →ₗ[R] f.range)
  have hg (i) : g (b₁ i) = a i • b₁ i := by
    change ((b₁.equiv b₂ (Equiv.refl _) (b₁ i) : f.range) : M) = _
    rw [b₁.equiv_apply, Equiv.refl_apply]
    exact smithNormalFormBotBasis_def b h i
  have hm : LinearMap.toMatrix b₁ b₁ g = Matrix.diagonal a := by
    ext i j
    rw [LinearMap.toMatrix_apply, hg, map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
    by_cases he : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq, Finsupp.single_eq_same]
    · rw [Matrix.diagonal_apply_ne _ he, Finsupp.single_eq_of_ne he]
  have hd : LinearMap.det g = ∏ i, a i := by
    rw [← LinearMap.det_toMatrix b₁, hm, Matrix.det_diagonal]
  have eq : Ideal.span {LinearMap.det f} = Ideal.span {LinearMap.det g} :=
    Ideal.span_singleton_eq_span_singleton.mpr (LinearMap.associated_det_comp_equiv f.range.subtype e _)
  rw [eq, hd, cardQuot_apply, Nat.card_congr (f.range.quotientEquivPiSpan b h).toEquiv, Nat.card_pi]
  exact (map_prod (scalarIndex (R := R)) a Finset.univ).symm
/-- Localization of a finite integer quotient is a quotient of the original additive group. -/
theorem localized_cardQuot_dvd (S : Type*) [CommRing S] (D : Submonoid ℤ) [IsLocalization D S]
    (z : ℤ) (hz : z ≠ 0) : (Ideal.span {(z : S)}).cardQuot ∣ z.natAbs := by
  let I := Ideal.span {z}
  let J := I.map (algebraMap ℤ S)
  have he : J = Ideal.span {(z : S)} := by simp [J, I, Ideal.map_span]
  have : NeZero z.natAbs := ⟨Int.natAbs_ne_zero.mpr hz⟩
  let e := Int.quotientSpanEquivZMod z
  have : Finite (ℤ ⧸ I) := Finite.of_injective e e.injective
  let m := algebraMap (ℤ ⧸ I) (S ⧸ J)
  have hm : Function.Surjective m :=
    IsArtinianRing.localization_surjective (Algebra.algebraMapSubmonoid (ℤ ⧸ I) D) (S ⧸ J)
  rw [← he, cardQuot_apply, ← Nat.card_zmod z.natAbs, ← Nat.card_congr e.toEquiv]
  exact AddSubgroup.card_dvd_of_surjective (f := m.toAddMonoidHom) hm
variable {L : Type*} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
/-- Equal rational determinants on a local and an integral lattice imply divisibility of indices. -/
theorem index_dvd_of_det (D : Submonoid ℤ) [IsLocalization D R] [Algebra R ℚ] [IsFractionRing R ℚ]
    (f : M →ₗ[R] M) (hf : Function.Injective f) (g : L →ₗ[ℤ] L) (hg : Function.Injective g)
    (he : LinearMap.det (f.baseChange ℚ) = LinearMap.det (g.baseChange ℚ)) :
    f.range.cardQuot ∣ g.range.cardQuot := by
  let z := LinearMap.det g
  have ht : LinearMap.det f = (z : R) := by
    apply IsFractionRing.injective R ℚ
    rw [map_intCast, ← LinearMap.det_baseChange]
    exact he.trans (LinearMap.det_baseChange g)
  rw [cardQuot_range f hf, cardQuot_range g hg, ht, cardQuot_apply (Ideal.span {z}),
    Nat.card_congr (Int.quotientSpanEquivZMod z).toEquiv, Nat.card_zmod]
  by_cases hz : z = 0
  · simp [hz]
  exact localized_cardQuot_dvd R D z hz
open scoped TensorProduct
variable {F : Type*} [Field F] [Algebra ℚ F] [Module.Finite ℚ F]
private theorem rational_scalar_det {V : Type*} [AddCommGroup V] [Module ℚ V]
    [Module F V] [IsScalarTower ℚ F V] (a : F) (v : V →ₗ[ℚ] V) (h : ∀ x, v x = a • x) :
    LinearMap.det v = Algebra.norm ℚ a ^ Module.finrank F V := by
  let t := a • (LinearMap.id : V →ₗ[F] V)
  have eq : v = t.restrictScalars ℚ := LinearMap.ext h
  rw [eq, LinearMap.det_restrictScalars, show LinearMap.det t = _ from LinearMap.det_smul a _,
    LinearMap.det_id, mul_one, map_pow]
/-- Two equal-dimensional rational representations of the same number-field scalar
give the required comparison on any stable local and integral lattices. -/
theorem index_dvd_of_field_action (D : Submonoid ℤ) [IsLocalization D R] [Algebra R ℚ]
    [IsFractionRing R ℚ] [Module F (ℚ ⊗[R] M)] [IsScalarTower ℚ F (ℚ ⊗[R] M)]
    [Module F (ℚ ⊗[ℤ] L)] [IsScalarTower ℚ F (ℚ ⊗[ℤ] L)]
    (hd : Module.finrank R M = Module.finrank ℤ L)
    (a : F) (f : M →ₗ[R] M) (hf : Function.Injective f) (g : L →ₗ[ℤ] L) (hg : Function.Injective g)
    (ha : ∀ x, f.baseChange ℚ x = a • x) (hb : ∀ x, g.baseChange ℚ x = a • x) :
    f.range.cardQuot ∣ g.range.cardQuot := by
  apply index_dvd_of_det D f hf g hg
  rw [rational_scalar_det a _ ha, rational_scalar_det a _ hb]
  congr 1
  apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := ℚ) (M := F))
  rwa [Module.finrank_mul_finrank, Module.finrank_mul_finrank, Module.finrank_baseChange,
    Module.finrank_baseChange]
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.LatticeDeterminant
