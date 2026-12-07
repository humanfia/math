-- Adapted from: here:o087
import Submission.Lib.AbelianQuotientPoints.TraceLift
import Submission.Lib.AbelianQuotientPoints.PointFiniteness
import Submission.Lib.EtaleGroupPower
import Submission.Lib.PointedAlbanese
namespace Submission.Lib.AbelianQuotientPoints
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MonObj
open Submission.Lib.PointedAlbanese
universe u
private theorem uniform_multiple {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    (P : ℕ → Set X) (hm : ∀ i j, i ∣ j → P i ⊆ P j)
    (hloc : ∀ Z : Closeds X, IsIrreducible (Z : Set X) →
      ∃ (W : Closeds X) (n : ℕ), W < Z ∧ 0 < n ∧ (Z : Set X) \ W ⊆ P n)
    (Z : Closeds X) : ∃ n : ℕ, 0 < n ∧ (Z : Set X) ⊆ P n := by
  apply wellFounded_lt.induction Z
  clear Z
  intro Z ih
  rcases eq_or_ne Z ⊥ with rfl | hne
  · exact ⟨1, by decide, Set.empty_subset _⟩
  by_cases hZ : IsPreirreducible (Z : Set X)
  · obtain ⟨W, n, hW, hn, h⟩ := hloc Z ⟨Closeds.coe_nonempty.mpr hne, hZ⟩
    obtain ⟨m, hm₀, h'⟩ := ih W hW
    refine ⟨n*m, Nat.mul_pos hn hm₀, fun x hx ↦ ?_⟩
    by_cases hw : x ∈ W
    · exact hm _ _ (dvd_mul_left _ _) (h' hw)
    · exact hm _ _ (dvd_mul_right _ _) (h ⟨hx, hw⟩)
  · simp only [isPreirreducible_iff_isClosed_union_isClosed, not_forall, not_or] at hZ
    obtain ⟨V, W, hV, hW, h, hV', hW'⟩ := hZ
    let V' : Closeds X := ⟨V, hV⟩
    let W' : Closeds X := ⟨W, hW⟩
    obtain ⟨n, hn, hnV⟩ := ih (Z ⊓ V') (inf_lt_left.mpr (show ¬ Z ≤ V' from hV'))
    obtain ⟨m, hm₀, hmW⟩ := ih (Z ⊓ W') (inf_lt_left.mpr (show ¬ Z ≤ W' from hW'))
    refine ⟨n*m, Nat.mul_pos hn hm₀, fun x hx ↦ ?_⟩
    exact (h hx).elim (fun hv ↦ hm _ _ (dvd_mul_right _ _) (hnV ⟨hx, hv⟩))
      (fun hw ↦ hm _ _ (dvd_mul_left _ _) (hmW ⟨hx, hw⟩))
private theorem integral_closed_subscheme {X : Scheme.{u}} (Z : Closeds X)
    (hZ : IsIrreducible (Z : Set X)) : IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  have : IrreducibleSpace I.subscheme := Subtype.irreducibleSpace hZ
  have : IsReduced I.subscheme := by
    rw [IsReduced.iff_of_openCover _ I.subschemeCover.openCover]
    intro U
    change X.affineOpens at U
    change IsReduced (Spec (.of (Γ(X, U.1) ⧸ I.ideal U)))
    have : _root_.IsReduced (Γ(X, U.1) ⧸ I.ideal U) :=
      (Ideal.isRadical_iff_quotient_reduced _).mp (PrimeSpectrum.isRadical_vanishingIdeal _)
    infer_instance
  exact isIntegral_of_irreducibleSpace_of_isReduced _
/-- A field-valued point supported on an immersed subscheme lifts to it. -/
private theorem lift_field_point {F : Type u} [Field F] {V X : Scheme.{u}}
    (i : V ⟶ X) [IsImmersion i] (y : Spec (.of F) ⟶ X)
    (hy : y (IsLocalRing.closedPoint F) ∈ Set.range i) :
    ∃ v : Spec (.of F) ⟶ V, v ≫ i = y := by
  obtain ⟨w, hw⟩ := hy
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback _ _ hw.symm
  let π := pullback.fst y i
  have : Surjective π := ⟨fun x ↦ ⟨z, Subsingleton.elim _ x⟩⟩
  have : IsClosedImmersion π := .of_isPreimmersion π (π.surjective.range_eq ▸ isClosed_univ)
  have : IsIso π := isIso_of_isClosedImmersion_of_surjective π
  exact ⟨inv π ≫ pullback.snd y i, by rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩
variable {k : Type u} [Field k] [CharZero k]
variable {A B : Over (Spec (.of k))} [GrpObj A] [IsCommMonObj A] [GrpObj B] [IsCommMonObj B]
/-- On a dense open of an integral subvariety, a multiple of its inclusion
lifts through the group homomorphism. -/
private theorem lift_on_open (h : A ⟶ B) [IsMonHom h] [Surjective h.left]
    [LocallyOfFiniteType h.left] {C : Scheme.{u}} [IsIntegral C] (j : C ⟶ B.left) :
    ∃ (U : C.Opens) (n : ℕ) (g : U.toScheme ⟶ A.left),
      genericPoint C ∈ U ∧ 0 < n ∧ g ≫ h.left = U.ι ≫ j ≫ ((𝟙 B : B ⟶ B)^n).left := by
  let ηC := C.fromSpecStalk (genericPoint C)
  let b := ηC ≫ j
  let s := b ≫ B.hom
  have : CharZero C.functionField :=
    RingHom.charZero_iff (Spec.preimage s).hom.injective |>.mp inferInstance
  let b' : Over.mk s ⟶ B := Over.homMk b rfl
  obtain ⟨n, hn, a, ha⟩ := exists_pow_lift h s b'
  have he : a.left ≫ h.left = ηC ≫ j ≫ ((𝟙 B : B ⟶ B)^n).left := by
    have e : b' ^ n = b' ≫ (𝟙 B : B ⟶ B)^n := by rw [comp_pow, Category.comp_id]
    exact (congrArg Over.Hom.left (ha.trans e)).trans (Category.assoc ..)
  obtain ⟨U, hU, g, _, hg⟩ := spread_out_of_isGermInjective'
    (j ≫ ((𝟙 B : B ⟶ B)^n).left) h.left a.left he
  exact ⟨U, n, g, hU, hn, hg⟩
/-- The cokernel of a surjective commutative group-scheme homomorphism
locally of finite type has bounded exponent on rational points when the
target is Noetherian and the ground field has characteristic zero. -/
theorem bounded_cokernel_on_points (h : A ⟶ B) [IsMonHom h] [Surjective h.left]
    [LocallyOfFiniteType h.left] [NoetherianSpace B.left] :
    ∃ n : ℕ, 0 < n ∧ ∀ b : Over.mk (𝟙 (Spec (.of k))) ⟶ B,
      ∃ a : Over.mk (𝟙 (Spec (.of k))) ⟶ A, a ≫ h = b ^ n := by
  let pt := IsLocalRing.closedPoint k
  let P (n : ℕ) : Set B.left := {x | ∀ b : Over.mk (𝟙 (Spec (.of k))) ⟶ B, b.left pt = x →
    ∃ a : Over.mk (𝟙 (Spec (.of k))) ⟶ A, a ≫ h = b ^ n}
  have hm (i j : ℕ) (hij : i ∣ j) : P i ⊆ P j := by
    obtain ⟨d, rfl⟩ := hij
    intro x hx b hb
    obtain ⟨a, ha⟩ := hx b hb
    exact ⟨a^d, by rw [pow_comp, ha, pow_mul]⟩
  suffices loc : ∀ Z : Closeds B.left, IsIrreducible (Z : Set B.left) →
      ∃ (W : Closeds B.left) (n : ℕ), W < Z ∧ 0 < n ∧ (Z : Set B.left) \ W ⊆ P n by
    obtain ⟨n, hn, hu⟩ := uniform_multiple P hm loc ⊤
    exact ⟨n, hn, fun b ↦ hu (Set.mem_univ (b.left pt)) b rfl⟩
  intro Z hZ
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  let j := I.subschemeι
  have hj : Set.range j = Z := I.range_subschemeι
  have := integral_closed_subscheme Z hZ
  obtain ⟨U, n, g, hU, hn, hg⟩ := lift_on_open h j
  let W : Closeds B.left := ⟨j '' (U : Set I.subscheme)ᶜ, j.isClosedMap _ U.isOpen.isClosed_compl⟩
  refine ⟨W, n, lt_of_le_of_ne ?_ ?_, hn, ?_⟩
  · exact Set.image_subset_range .. |>.trans hj.le
  · intro heq
    have hx : j (genericPoint I.subscheme) ∈ W := heq ▸ hj.le (Set.mem_range_self _)
    obtain ⟨z, hz, hz'⟩ := hx
    exact hz (j.isClosedEmbedding.injective hz' ▸ hU)
  · rintro x ⟨hx, hw⟩ b rfl
    obtain ⟨z, hz⟩ := hj.ge hx
    have hzU : z ∈ U := by
      by_contra hzu
      exact hw ⟨z, hzu, hz⟩
    obtain ⟨v, hv⟩ := lift_field_point (U.ι ≫ j) b.left ⟨⟨z, hzU⟩, hz⟩
    have eq : (v ≫ g) ≫ h.left = b.left ≫ ((𝟙 B : B ⟶ B)^n).left := by
      rw [Category.assoc, hg, ← Category.assoc U.ι, ← Category.assoc, hv]
    refine ⟨Over.homMk (v ≫ g) ?_, Over.OverMorphism.ext ?_⟩
    · rw [← h.w, ← Category.assoc, eq, Category.assoc, Over.w, b.w]
    · have e : b ≫ (𝟙 B : B ⟶ B)^n = b^n := by rw [comp_pow, Category.comp_id]
      exact eq.trans (congrArg Over.Hom.left e)
/-- A quotient of an abelian variety with finitely many rational points
again has finitely many rational points. A uniform multiple lands in the
finite image, and multiplication by that integer has finite fibers. -/
theorem finite_points_of_surjective_hom (D E : AbelianScheme (Spec (.of k)))
    (h : D.group ⟶ E.group) [Surjective h.hom.hom.left]
    [Finite (Over.mk (𝟙 (Spec (.of k))) ⟶ D.group.X)] :
    Finite (Over.mk (𝟙 (Spec (.of k))) ⟶ E.group.X) := by
  have := D.smooth
  have := E.smooth
  have := E.proper
  have := D.commutative
  have := E.commutative
  let f := h.hom.hom
  have : LocallyOfFiniteType (f.left ≫ E.group.X.hom) := f.w.symm ▸ inferInstance
  have := locallyOfFiniteType_of_comp f.left E.group.X.hom
  have := LocallyOfFiniteType.isLocallyNoetherian E.group.X.hom
  have := QuasiCompact.compactSpace_of_compactSpace E.group.X.hom
  have : IsNoetherian E.group.X.left := ⟨⟩
  have : NoetherianSpace E.group.X.left := inferInstance
  obtain ⟨n, hn, lift⟩ := bounded_cokernel_on_points f
  let m := (𝟙 E.group.X : E.group.X ⟶ E.group.X)^n
  have : Etale m.left := Submission.Lib.EtaleGroupPower.etale_power_of_invertible _ n
    (Nat.cast_ne_zero.mpr hn.ne')
  have : LocallyQuasiFinite m.left := by
    constructor
    intro U hU V hV e
    let := (m.left.appLE U V e).hom.toAlgebra
    have : Algebra.Etale Γ(E.group.X.left, U) Γ(E.group.X.left, V) := m.left.etale_appLE hU hV e
    exact inferInstanceAs (Algebra.QuasiFinite Γ(E.group.X.left, U) Γ(E.group.X.left, V))
  let pt := IsLocalRing.closedPoint k
  let images := Set.range (fun a : Over.mk (𝟙 (Spec (.of k))) ⟶ D.group.X ↦ (a ≫ f).left pt)
  have hf : (m.left ⁻¹' images).Finite := m.left.finite_preimage (Set.finite_range _)
  have := hf.to_subtype
  have mem (b : Over.mk (𝟙 (Spec (.of k))) ⟶ E.group.X) : b.left pt ∈ m.left ⁻¹' images := by
    obtain ⟨a, ha⟩ := lift b
    have eq : a ≫ f = b ≫ m := by simpa only [m, comp_pow, Category.comp_id] using ha
    exact ⟨a, congrArg (fun v : Over.mk (𝟙 (Spec (.of k))) ⟶ E.group.X ↦ v.left pt) eq⟩
  apply Finite.of_injective (fun b ↦ (⟨b.left pt, mem b⟩ : ↥(m.left ⁻¹' images)))
  exact fun _ _ e ↦ rationalPoint_injective _ (congrArg Subtype.val e)
end Submission.Lib.AbelianQuotientPoints
