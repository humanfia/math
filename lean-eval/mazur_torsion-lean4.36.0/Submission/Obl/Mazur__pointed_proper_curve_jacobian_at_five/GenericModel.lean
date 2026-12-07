import Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.FiberDominance
import Submission.Obl.Mazur__abelian_five_torsion_finite_flat.Valuation
import Submission.Lib.PrimeChartGenericFiber
namespace Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five
open AlgebraicGeometry CategoryTheory Limits
universe u
set_option backward.isDefEq.respectTransparency false
variable {P X Y S T : Scheme.{u}}
/-- On an open where the given map is already integral, its source is the pullback
of the normalization, provided the entire source lies over that open. -/
theorem isPullback_toNormalization (b : Y ⟶ X) [IsOpenImmersion b] (m : P ⟶ Y)
    [IsIntegralHom m] [QuasiCompact (m ≫ b)] [QuasiSeparated (m ≫ b)] :
    IsPullback (m ≫ b).toNormalization m (m ≫ b).fromNormalization b := by
  let f := m ≫ b
  let t := pullback.fst f b
  let v := pullback.snd f b
  let l := pullback.lift (𝟙 P) m (show 𝟙 _ ≫ f = m ≫ b by simp [f])
  have h₁ : l ≫ t = 𝟙 _ := pullback.lift_fst ..
  have h₂ : l ≫ v = m := pullback.lift_snd ..
  have ht : IsIso t := ⟨l, (cancel_mono t).mp (by simp [Category.assoc, h₁]), h₁⟩
  have ht' : inv t = l := (IsIso.eq_inv_of_hom_inv_id (f := t) (by simp [← cancel_mono t, h₁])).symm
  have hv : v = t ≫ m := (cancel_mono b).mp (by simpa [v, t, f] using (pullback.condition (f := m ≫ b) (g := b)).symm)
  have : IsIntegralHom v := hv ▸ inferInstanceAs (IsIntegralHom (t ≫ m))
  let e := (asIso t).symm ≪≫ asIso v.toNormalization ≪≫ asIso (f.normalizationPullback b)
  refine IsPullback.of_iso_pullback ⟨by simp⟩ e ?_ ?_
  · change inv t ≫ v.toNormalization ≫ f.normalizationPullback b ≫ pullback.fst _ _ = _
    rw [f.toNormalization_normalizationPullback_fst]
    exact IsIso.inv_hom_id_assoc t _
  · change inv t ≫ v.toNormalization ≫ f.normalizationPullback b ≫ pullback.snd _ _ = _
    rw [f.normalizationPullback_snd, v.toNormalization_fromNormalization, ht', h₂]
/-- Dominant integral schemes over a valuation ring are flat. -/
theorem flat_integral_over_valuation {R : CommRingCat.{u}} [IsDomain R] [ValuationRing R]
    [IsIntegral X] (g : X ⟶ Spec R) [IsDominant g] : Flat g := by
  classical
  choose V hV hx hsub using fun x : X ↦ exists_isAffineOpen_mem_and_subset
    (x := x) (U := ⊤) (by simp)
  have hcov : iSup V = ⊤ := top_unique fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @Flat) V hcov
  intro x
  have : Nonempty (V x) := ⟨⟨x, hx x⟩⟩
  have : IsDominant (V x).ι := AlgebraicGeometry.Opens.isDominant_ι ((V x).isOpen.dense ⟨x, hx x⟩)
  have : IsAffine (V x) := hV x
  exact Mazur__abelian_five_torsion_finite_flat.flat_over_valuation _
/-- Isomorphic sources have the same triviality property for relative normalization. -/
theorem normalization_iso_of_iso_source (j : X ⟶ Y) [QuasiCompact j] [QuasiSeparated j]
    (t : P ⟶ X) [IsIso t] (k : P ⟶ Y) [QuasiCompact k] [QuasiSeparated k]
    (w : t ≫ j = k) [IsIso k.fromNormalization] : IsIso j.fromNormalization := by
  let a := j.normalizationDesc (inv t ≫ k.toNormalization) k.fromNormalization
    (by simp [← w])
  let v := t ≫ j.toNormalization
  let d := k.normalizationDesc v j.fromNormalization (by simp [v, w])
  have had : a ≫ d = 𝟙 _ := by
    apply Scheme.Hom.normalization.hom_ext j _ _ j.fromNormalization
    · simp [a, d, v]
    · simp [a, d]
    · simp
  have hda : d ≫ a = 𝟙 _ := by
    apply Scheme.Hom.normalization.hom_ext k _ _ k.fromNormalization
    · simp [a, d, v]
    · simp [a, d]
    · simp
  have : IsIso a := ⟨d, had, hda⟩
  rw [← j.normalizationDesc_comp (inv t ≫ k.toNormalization) k.fromNormalization
    (show j = _ from by simp [← w])]
  exact inferInstanceAs (IsIso (a ≫ k.fromNormalization))
/-- The fraction field of a DVR is the localization obtained by inverting any uniformizer. -/
theorem fraction_away_uniformizer {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {r : R} (hr : Irreducible r) : IsLocalization.Away r K := by
  apply (IsLocalization.iff_of_le_of_exists_dvd (.powers r) (nonZeroDivisors R)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hr.ne_zero)) ?_).mpr
    (inferInstanceAs (IsFractionRing R K))
  intro a ha
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (mem_nonZeroDivisors_iff_ne_zero.mp ha) hr
  exact ⟨_, ⟨n, rfl⟩, hn.dvd⟩
/-- A finite model whose generic fiber and relative normalization are specified. -/
structure FiniteModel (i : T ⟶ S) [QuasiCompact i] [QuasiSeparated i] {A : Over S} {P : Over T} (m : P ⟶ (Over.pullback i).obj A) where
  N : Over S
  inclusion : N ⟶ A
  generic : P ≅ (Over.pullback i).obj N
  generic_comp : generic.hom ≫ (Over.pullback i).map inclusion = m
  finite : IsFinite inclusion.left
  integral : IsIntegral N.left
  flat : Flat N.hom
  normalized : IsIso (pullback.fst N.hom i).fromNormalization
/-- Normalize in the generic source to obtain a finite integral model over the DVR. -/
theorem exists_finiteModel {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CharZero R] [Field K] [Algebra R K] [IsFractionRing R K]
    (A : Over (Spec (.of R))) [LocallyOfFiniteType A.hom] (P : Over (Spec (.of K)))
    [IsIntegral P.left] [IsDominant P.hom]
    (m : P ⟶ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj A)
    [IsFinite m.left] :
    Nonempty (FiniteModel (Spec.map (CommRingCat.ofHom (algebraMap R K))) m) := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap R K))
  obtain ⟨r, hr⟩ := IsDiscreteValuationRing.exists_irreducible R
  have := fraction_away_uniformizer (K := K) hr
  have : IsOpenImmersion i := IsOpenImmersion.of_isLocalization r
  have : IsSchemeTheoreticallyDominant i :=
    Submission.Lib.GroupHomExtension.generic_point_schematically_dense R K
  let b := pullback.fst A.hom i
  let f := m.left ≫ b
  have hw : f ≫ A.hom = P.hom ≫ i := by
    simp only [f, b, Category.assoc, pullback.condition]
    exact (reassoc_of% m.w) i
  have : Flat (f ≫ A.hom) := hw ▸ inferInstanceAs (Flat (P.hom ≫ i))
  have hfin : IsFinite f.fromNormalization := finite_fromNormalization f A.hom
  let N : Over (Spec (.of R)) := Over.mk (f.fromNormalization ≫ A.hom)
  let j : N ⟶ A := Over.homMk f.fromNormalization
  have h := (isPullback_toNormalization b m.left).paste_vert (.of_hasPullback A.hom i)
  have h' : IsPullback f.toNormalization P.hom N.hom i := by
    convert h using 1
    · exact m.w.symm
    · rfl
  let e : P ≅ (Over.pullback i).obj N := Over.isoMk h'.isoPullback h'.isoPullback_hom_snd
  have hdom : IsDominant (f.toNormalization ≫ N.hom) := h'.w ▸ inferInstanceAs (IsDominant (P.hom ≫ i))
  have := IsDominant.of_comp f.toNormalization N.hom
  have : IsIntegral N.left := inferInstanceAs (IsIntegral f.normalization)
  have := Mazur__abelian_hom_connected_finite_factor.isIso_fromNormalization_toNormalization f
  refine ⟨⟨N, j, e, ?_, hfin, inferInstanceAs (IsIntegral f.normalization),
    flat_integral_over_valuation N.hom, normalization_iso_of_iso_source _ h'.isoPullback.hom
      f.toNormalization h'.isoPullback_hom_fst⟩⟩
  apply Over.OverMorphism.ext
  apply (cancel_mono b).mp
  change (h'.isoPullback.hom ≫ ((Over.pullback i).map j).left) ≫ b = _
  simp only [Category.assoc, Over.pullback_map_left, b, pullback.lift_fst]
  rw [← Category.assoc, h'.isoPullback_hom_fst]
  exact f.toNormalization_fromNormalization
/-- To test geometric integrality over a principal divisor and its complement it suffices
to test it separately on these two base changes. -/
theorem geometricallyIntegral_of_away_closed {R K : Type u} [CommRing R] [CommRing K]
    [Algebra R K] (r : R) [IsLocalization.Away r K] (g : X ⟶ Spec (.of R))
    [GeometricallyIntegral (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R K))))]
    [GeometricallyIntegral (pullback.snd g
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {r})))))] :
    GeometricallyIntegral g := by
  constructor
  intro L _ z Z a b h
  have aux {V : Scheme} (i : V ⟶ Spec (.of R)) [GeometricallyIntegral (pullback.snd g i)]
      (k : Spec (.of L) ⟶ V) (w : z = k ≫ i) : IsIntegral Z := by
    let v := pullback.lift a (b ≫ k) (by rw [h.w, w, Category.assoc])
    have H : IsPullback v b (pullback.snd g i) k := by
      apply IsPullback.of_right _ (pullback.lift_snd ..) (.of_hasPullback g i)
      simpa [v, ← w] using h
    exact GeometricallyIntegral.geometrically_isIntegral _ _ _ H
  obtain ⟨φ, rfl⟩ := Spec.map_surjective z
  by_cases hφ : φ r = 0
  · let I := Ideal.span {r}
    let q := Ideal.Quotient.mk I
    have hi : I ≤ RingHom.ker φ.hom := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hφ)
    let t := Ideal.Quotient.lift I φ.hom hi
    apply aux (Spec.map (CommRingCat.ofHom q)) (Spec.map (CommRingCat.ofHom t))
    rw [← Spec.map_comp]
    rfl
  · let t := IsLocalization.Away.lift (S := K) (g := φ.hom) r (isUnit_iff_ne_zero.mpr hφ)
    apply aux (Spec.map (CommRingCat.ofHom (algebraMap R K))) (Spec.map (CommRingCat.ofHom t))
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact (IsLocalization.Away.lift_eq (S := K) (g := φ.hom) r (isUnit_iff_ne_zero.mpr hφ) x).symm
end Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five
