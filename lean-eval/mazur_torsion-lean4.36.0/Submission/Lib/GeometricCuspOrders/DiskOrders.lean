import Submission.Lib.CuspidalDivisorCriterion
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
namespace Submission.Lib.GeometricCuspOrders
open AlgebraicGeometry PowerSeries
open scoped PowerSeries
noncomputable section
variable {K : Type*} [Field K]
private abbrev diskField (K : Type*) [Field K] := FractionRing K⟦X⟧
private abbrev toDisk (K : Type*) [Field K] := algebraMap K⟦X⟧ (diskField K)
/-- The signed q-order, with value zero at the zero fraction as in Scheme.ord. -/
def diskOrd (f : diskField K) : ℤ := (Ring.ordFrac K⟦X⟧ f).log
private theorem diskOrd_mul {f g : diskField K} (hf : f ≠ 0) (hg : g ≠ 0) :
    diskOrd (f*g) = diskOrd f + diskOrd g := by
  simp only [diskOrd, map_mul]
  apply WithZero.log_mul <;> exact (map_ne_zero (Ring.ordFrac K⟦X⟧ (K := diskField K))).mpr (by assumption)
private theorem diskOrd_unit {a : K⟦X⟧} (ha : IsUnit a) : diskOrd (toDisk K a) = 0 := by
  rw [diskOrd, Ring.ordFrac_of_isUnit ha, WithZero.log_one]
theorem diskOrd_series (a : K⟦X⟧) : diskOrd (toDisk K a) = a.order.toNat := by
  by_cases h : a = 0
  · simp [h, diskOrd]
  let u := Unit_of_divided_by_X_pow_order a
  have hu : X^a.order.toNat * (u : K⟦X⟧) = a := by
    rw [show (u : K⟦X⟧) = a.divXPowOrder from Unit_of_divided_by_X_pow_order_nonzero h,
      X_pow_order_mul_divXPowOrder]
  conv_lhs => rw [← hu, map_mul, map_pow]
  rw [diskOrd_mul (pow_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr X_ne_zero))
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr u.isUnit.ne_zero), diskOrd_unit u.isUnit, add_zero]
  simp [diskOrd, Ring.ordFrac_irreducible (R := K⟦X⟧) (K := diskField K) irreducible_X]
open Lib.CuspidalRootObstruction in
theorem diskOrd_discrRatio (p : ℕ) [NeZero p] [CharZero K] :
    diskOrd (mapIntFraction K (discrRatio p)) = (p-1 : ℕ) := by
  rw [discrRatio_eq, map_mul, map_pow, intFraction_apply, intFraction_apply]
  have h1 : IsUnit (PowerSeries.map (Int.castRingHom K) (ratioUnit p)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, ratioUnit_const, map_one]
    exact isUnit_one
  rw [PowerSeries.map_X, diskOrd_mul _ (h1.map (toDisk K)).ne_zero, diskOrd_unit h1, add_zero]
  · simp [diskOrd, Ring.ordFrac_irreducible (R := K⟦X⟧) (K := diskField K) irreducible_X]
  · exact pow_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr X_ne_zero)
theorem diskOrd_scaled_inv {u : diskField K} (hu : u ≠ 0) (c : K) (hc : c ≠ 0) :
    diskOrd (toDisk K (PowerSeries.C c) / u) = -diskOrd u := by
  have hun : IsUnit (PowerSeries.C c) := (isUnit_iff_ne_zero.mpr hc).map PowerSeries.C
  rw [div_eq_mul_inv, diskOrd_mul (hun.map (toDisk K)).ne_zero (inv_ne_zero hu),
    diskOrd_unit hun, zero_add]
  simp [diskOrd]
variable {Y : Scheme} [IsIntegral Y] [IsLocallyNoetherian Y] (x : Y) [ValuationRing (Y.presheaf.stalk x)]
/-- A formal disk centered on a valuative curve stalk reads off the scheme order
of every rational function if some rational function has formal order one. -/
theorem ord_eq_diskOrd (e : Y.functionField →+* diskField K) (g : Y.presheaf.stalk x →+* K⟦X⟧)
    (hcomm : ∀ a, e (algebraMap (Y.presheaf.stalk x) Y.functionField a) = toDisk K (g a))
    (t : Y.functionField) (ht : diskOrd (e t) = 1) (f : Y.functionField) :
    Y.ord f x = diskOrd (e f) := by
  have ht0 : t ≠ 0 := fun hz => by simp [hz, diskOrd] at ht
  have hnot : ¬ IsField (Y.presheaf.stalk x) := by
    intro h
    obtain ⟨b, hb⟩ := IsFractionRing.surjective_iff_isField.mpr h t
    have hb0 : b ≠ 0 := fun hz => ht0 (hb.symm.trans (by simp [hz]))
    let := h.toField
    rw [← hb, hcomm, diskOrd_unit ((isUnit_iff_ne_zero.mpr hb0).map g)] at ht
    norm_num at ht
  have : IsDiscreteValuationRing (Y.presheaf.stalk x) :=
    ((IsDiscreteValuationRing.TFAE (Y.presheaf.stalk x) hnot).out 2 1).mp (inferInstance : ValuationRing (Y.presheaf.stalk x))
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (Y.presheaf.stalk x)
  let j := algebraMap (Y.presheaf.stalk x) Y.functionField
  let r := diskOrd (toDisk K (g π))
  have hr : 0 ≤ r := by rw [show r = _ from diskOrd_series (g π)]; positivity
  have hπ0 : j π ≠ 0 := Scheme.algebraMap_functionField_ne_zero hπ.ne_zero
  have hmul (z : Y.functionField) (hz : z ≠ 0) : diskOrd (e z) = Y.ord z x * r := by
    obtain ⟨n, u, he⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ hz
    change z = j u * (j π)^n at he
    rw [he, map_mul, map_zpow₀, Scheme.ord_mul (Scheme.algebraMap_functionField_ne_zero u.isUnit.ne_zero)
      (zpow_ne_zero _ hπ0), Scheme.ord_zpow, Scheme.ord_algebraMap_irreducible hπ,
      Scheme.ord_algebraMap_eq_zero_of_isUnit u.isUnit, zero_add, mul_one]
    rw [diskOrd_mul ((map_ne_zero e).mpr (Scheme.algebraMap_functionField_ne_zero u.isUnit.ne_zero))
      (zpow_ne_zero _ ((map_ne_zero e).mpr hπ0)), hcomm, hcomm, diskOrd_unit (u.isUnit.map g), zero_add]
    simp [diskOrd, r, WithZero.log_zpow]
  have ht' : Y.ord t x * r = 1 := (hmul t ht0).symm.trans ht
  have hr1 : r = 1 := by
    have : r ∣ 1 := ⟨Y.ord t x, by rw [← ht', mul_comm]⟩
    have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 1) this
    have hne : r ≠ 0 := fun h => by simp [h] at ht'
    omega
  by_cases hf : f = 0
  · simp [hf, diskOrd]
  simpa [hr1] using (hmul f hf).symm
open CategoryTheory
universe u
/-- A generic expansion and a morphism from the formal disk that agree on the
generic point induce the same map out of the local ring of the center. -/
theorem disk_stalk_commutes {S : Scheme.{u}} [IsIntegral S] {k : Type u} [Field k]
    (γ : Spec (.of k⟦X⟧) ⟶ S) (e : S.functionField →+* diskField k)
    (he : Spec.map (CommRingCat.ofHom e) ≫ S.fromSpecStalk (genericPoint S) =
      Spec.map (CommRingCat.ofHom (toDisk k)) ≫ γ)
    (a : S.presheaf.stalk (γ (IsLocalRing.closedPoint k⟦X⟧))) :
    e (algebraMap _ S.functionField a) = toDisk k (S.stalkClosedPointTo γ a) := by
  let x := γ (IsLocalRing.closedPoint k⟦X⟧)
  have h : S.presheaf.stalkSpecializes (genericPoint_specializes x) ≫ CommRingCat.ofHom e =
      S.stalkClosedPointTo γ ≫ CommRingCat.ofHom (toDisk k) := by
    apply Spec.map_injective
    apply (cancel_mono (S.fromSpecStalk x)).mp
    let l : S.presheaf.stalk x ⟶ S.functionField := S.presheaf.stalkSpecializes (genericPoint_specializes x)
    let φ : S.functionField ⟶ CommRingCat.of (diskField k) := CommRingCat.ofHom e
    let d : CommRingCat.of k⟦X⟧ ⟶ CommRingCat.of (diskField k) := CommRingCat.ofHom (toDisk k)
    change Spec.map (l ≫ φ) ≫ S.fromSpecStalk x = Spec.map (S.stalkClosedPointTo γ ≫ d) ≫ S.fromSpecStalk x
    rw [Spec.map_comp l φ, Spec.map_comp (S.stalkClosedPointTo γ) d, Category.assoc, Category.assoc]
    have hl : Spec.map l ≫ S.fromSpecStalk x = S.fromSpecStalk (genericPoint S) :=
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x)
    rw [hl, Scheme.Spec_stalkClosedPointTo_fromSpecStalk γ]
    exact he
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) a
/-- A formal disk containing an expansion of order one computes the normalized
order at its center on the curve. -/
theorem ord_at_disk_center {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S]
    {k : Type u} [Field k] (γ : Spec (.of k⟦X⟧) ⟶ S)
    [ValuationRing (S.presheaf.stalk (γ (IsLocalRing.closedPoint k⟦X⟧)))]
    (e : S.functionField →+* diskField k)
    (he : Spec.map (CommRingCat.ofHom e) ≫ S.fromSpecStalk (genericPoint S) =
      Spec.map (CommRingCat.ofHom (toDisk k)) ≫ γ)
    (t : S.functionField) (ht : diskOrd (e t) = 1) (f : S.functionField) :
    S.ord f (γ (IsLocalRing.closedPoint k⟦X⟧)) = diskOrd (e f) :=
  ord_eq_diskOrd _ e (S.stalkClosedPointTo γ).hom (disk_stalk_commutes γ e he) t ht f
private theorem spec_stalk_of_eq {S : Scheme} {x y : S} (h : x = y) :
    Spec.map (eqToHom (congrArg S.presheaf.stalk h.symm)) ≫ S.fromSpecStalk y = S.fromSpecStalk x := by
  subst y
  simp
/-- Restriction on the function field is the map of generic points. -/
theorem spec_restrictFunctionField {S T : Scheme} [IsIntegral S] [IsIntegral T]
    (i : S ⟶ T) [IsOpenImmersion i] :
    Spec.map (CommRingCat.ofHom (Lib.CuspidalRootObstruction.restrictFunctionField i).toRingHom) ≫
      T.fromSpecStalk (genericPoint T) = S.fromSpecStalk (genericPoint S) ≫ i := by
  let h := genericPoint_eq_of_isOpenImmersion i
  change Spec.map (eqToHom (congrArg T.presheaf.stalk h.symm) ≫ i.stalkMap (genericPoint S)) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, spec_stalk_of_eq h, Scheme.SpecMap_stalkMap_fromSpecStalk]
/-- The formal expansion on an affine open sends the generic point of the disk
to the generic point of its target via the induced map on fraction fields. -/
theorem affine_disk_generic {k : Type u} [Field k] (A : CommRingCat.{u}) [IsDomain A]
    (g : A →+* k⟦X⟧) (e : (Spec A).functionField →+* diskField k)
    (h : ∀ a, e (algebraMap A (Spec A).functionField a) = toDisk k (g a))
    {T : Scheme.{u}} [IsIntegral T] (i : Spec A ⟶ T) [IsOpenImmersion i] :
    Spec.map (CommRingCat.ofHom (e.comp (Lib.CuspidalRootObstruction.restrictFunctionField i).toRingHom)) ≫
      T.fromSpecStalk (genericPoint T) =
      Spec.map (CommRingCat.ofHom (toDisk k)) ≫ Spec.map (CommRingCat.ofHom g) ≫ i := by
  let F := (Spec A).functionField
  have hr := spec_restrictFunctionField i
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hr, ← Category.assoc,
    ← Category.assoc (Spec.map (CommRingCat.ofHom (toDisk k)))]
  apply congrArg (· ≫ i)
  change Spec.map (CommRingCat.ofHom e) ≫ (Spec A).fromSpecStalk (genericPoint _) = _
  let aF : A ⟶ F := CommRingCat.ofHom (algebraMap A F)
  have haF : (Spec A).fromSpecStalk (genericPoint (Spec A)) = Spec.map aF := Spec.fromSpecStalk_eq' A _
  let φ : F ⟶ CommRingCat.of (diskField k) := CommRingCat.ofHom e
  let β : A ⟶ CommRingCat.of k⟦X⟧ := CommRingCat.ofHom g
  let δ : CommRingCat.of k⟦X⟧ ⟶ CommRingCat.of (diskField k) := CommRingCat.ofHom (toDisk k)
  rw [haF]
  exact (Spec.map_comp aF φ).symm.trans ((congrArg Spec.map
    (show aF ≫ φ = β ≫ δ from CommRingCat.hom_ext (RingHom.ext h))).trans (Spec.map_comp β δ))
end
end Submission.Lib.GeometricCuspOrders
