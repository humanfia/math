import Submission.Lib.CuspidalDivisorCriterion
namespace Submission.Lib.CuspDivisorFiber
open AlgebraicGeometry CategoryTheory Limits
open ModularCuspChart PrimeChartGenericFiber CuspidalTorsion GeometricDivisors
open CuspidalDivisorCriterion CuspidalRootObstruction
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
noncomputable section
abbrev Qbar := AlgebraicClosure ℚ
/-- Original chart coordinates as functions on the geometric affine chart. -/
abbrev chartCoordinates (p : ℕ) : chartAlgebra p →+* geometricChartRing p Qbar :=
  Algebra.TensorProduct.includeRight.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
/-- Projecting the affine base change back to the original affine scheme
amounts to including its coordinate ring into the tensor product. -/
private theorem affinePullbackIso_inv_fst (R A K : Type) [CommRing R] [CommRing A] [CommRing K]
    [Algebra R A] [Algebra R K] :
    (affinePullbackIso R A K).inv.left ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := K) (B := A)).toRingHom) := by
  change ((pullbackSpecIso R K A).inv ≫ (pullbackSymmetry _ _).inv) ≫ _ = _
  dsimp only [Over.mk_hom]
  rw [Category.assoc, pullbackSymmetry_inv_comp_fst, pullbackSpecIso_inv_snd]
  rfl
private theorem geometricChartIso_inv_fst_fst (p : ℕ) :
    (geometricChartIso p Qbar).inv.left ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (chartCoordinates p)) := by
  change ((affinePullbackIso ℚ (ℚ ⊗[BaseRing] chartAlgebra p) Qbar).inv.left ≫
    ((Over.pullback (baseExtension Qbar)).map (affinePullbackIso BaseRing (chartAlgebra p) ℚ).inv).left) ≫ _ = _
  dsimp only [chart, genericInclusion, baseExtension]
  simp only [Category.assoc, Over.pullback_map_left, pullback.lift_fst_assoc]
  rw [affinePullbackIso_inv_fst BaseRing (chartAlgebra p) ℚ, ← Category.assoc,
    affinePullbackIso_inv_fst ℚ (ℚ ⊗[BaseRing] chartAlgebra p) Qbar]
  exact (Spec.map_comp _ _).symm
/-- First projection of the base change of a section. -/
theorem pullSection_fst {S T : Scheme} (j : T ⟶ S) {X : Over S} (c : Over.mk (𝟙 S) ⟶ X) :
    (pullSection j c).left ≫ pullback.fst X.hom j = j ≫ c.left := by
  have h : pullback.fst (𝟙 S) j = pullback.snd (𝟙 S) j ≫ j := by
    simpa only [Category.comp_id] using (pullback.condition (f := 𝟙 S) (g := j))
  simp [pullSection, h]
variable {p : ℕ} {C : Over (Spec (.of ℚ))}
variable (i : (Over.pullback genericInclusion).obj (chart p) ⟶ C)
/-- The geometric point of the curve associated to an original cusp section. -/
abbrev cuspPoint (s : Section (chart p)) : Points C :=
  geometric (pullSection genericInclusion s ≫ i)
abbrev constants : BaseRing →+* Qbar := (algebraMap ℚ Qbar).comp (algebraMap BaseRing ℚ)
private abbrev toChart := (geometricChartIso p Qbar).inv.left ≫ pullback.fst _ _
private theorem point_eq_of_character
    (v : geometricChartRing p Qbar →+* Qbar)
    (x : Points C)
    (hx : Spec.map (CommRingCat.ofHom v) ≫ geometricInclusion Qbar i =
      pullback.lift x.left (𝟙 _) (x.w.trans (Category.id_comp _).symm))
    (e : chartAlgebra p →+* BaseRing) (s : Section (chart p))
    (hs : s.left = Spec.map (CommRingCat.ofHom e))
    (hv : v.comp (chartCoordinates p) = constants.comp e) : x = cuspPoint i s := by
  let a := Spec.map (CommRingCat.ofHom v) ≫ toChart (p := p)
  have ha : a ≫ i.left = x.left := by
    have h := congrArg (· ≫ pullback.fst C.hom (geometricPoint ℚ)) hx
    simpa [a, toChart, geometricInclusion, Over.pullback_map_left] using h
  have hb : a ≫ pullback.snd (chart p).hom genericInclusion = geometricPoint ℚ := by
    change a ≫ ((Over.pullback genericInclusion).obj (chart p)).hom = _
    rw [← i.w, ← Category.assoc, ha, x.w]
    rfl
  have hc : a = geometricPoint ℚ ≫ (pullSection genericInclusion s).left := by
    apply pullback.hom_ext
    · simp only [a, toChart, Category.assoc, geometricChartIso_inv_fst_fst, pullSection_fst, hs]
      simp only [← Spec.map_comp]
      exact congrArg (fun z : chartAlgebra p →+* Qbar => Spec.map (CommRingCat.ofHom z)) hv
    · rw [hb, Category.assoc]
      have h := (pullSection genericInclusion s).w
      change _ ≫ pullback.snd _ _ = 𝟙 _ at h
      rw [h]
      exact (Category.comp_id _).symm
  apply Over.OverMorphism.ext
  simpa [cuspPoint, geometric, hc] using ha.symm
abbrev infChar (p : ℕ) := PowerSeries.constantCoeff.comp (chartAlgebra p).val.toRingHom
/-- If the only chart characters over the zero of the reciprocal parameter
are the two cusps, a geometric chart evaluation there gives exactly one of
the two points in the cuspidal divisor. -/
theorem cusp_of_evaluation [NeZero p]
    (classify : ∀ e : chartAlgebra p →+* Qbar, e (parameter p) = 0 →
      e = constants.comp (infChar p) ∨ e = constants.comp (PrimeChartCusps.zeroCuspChar p).toRingHom)
    (x : Points C) (v : geometricChartRing p Qbar →+* Qbar)
    (hx : Spec.map (CommRingCat.ofHom v) ≫ geometricInclusion Qbar i =
      pullback.lift x.left (𝟙 _) (x.w.trans (Category.id_comp _).symm))
    (ht : v (chartCoordinates p (parameter p)) = 0) :
    x = cuspPoint i (infinity p) ∨ x = cuspPoint i (PrimeChartCusps.zeroCusp p) := by
  rcases classify (v.comp (chartCoordinates p)) ht with h | h
  · exact Or.inl (point_eq_of_character i v x hx _ _ rfl h)
  · exact Or.inr (point_eq_of_character i v x hx _ _ rfl h)
/-- Two opposite nonzero cusp orders and vanishing away from those cusps
determine the coefficients of the cuspidal divisor. -/
theorem orders_of_support [Fact p.Prime] (v : Points C → ℤ)
    (hi : v (cuspPoint i (infinity p)) = (p - 1 : ℕ))
    (hz : v (cuspPoint i (PrimeChartCusps.zeroCusp p)) = -(p - 1 : ℕ))
    (hs : ∀ x : Points C, v x ≠ 0 →
      x = cuspPoint i (infinity p) ∨ x = cuspPoint i (PrimeChartCusps.zeroCusp p)) (x : Points C) :
    v x = (p - 1 : ℕ) * (cuspDifference p i).val x := by
  classical
  let a := cuspPoint i (infinity p)
  let b := cuspPoint i (PrimeChartCusps.zeroCusp p)
  have hab : a ≠ b := by
    intro h
    have hp := (Fact.out : p.Prime).one_lt
    have he := (hi.symm.trans (congrArg v h)).trans hz
    omega
  change v x = (p - 1 : ℕ) * (Finsupp.single a (1 : ℤ) - Finsupp.single b 1 : Points C →₀ ℤ) x
  by_cases ha : a = x
  · subst x
    simpa [hab.symm] using hi
  by_cases hb : b = x
  · subst x
    simpa [hab] using hz
  have hx : v x = 0 := by
    by_contra hn
    exact (hs x hn).elim (fun h => ha h.symm) (fun h => hb h.symm)
  simp [ha, hb, hx]
end
end Submission.Lib.CuspDivisorFiber
