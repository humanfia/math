import Submission.Lib.AbelDegreeSpecialization.GenericDegree
import Submission.Lib.CurvePicard.Cartier
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.RegularFamilies
import Submission.Obl.Mazur__pointed_curve_smooth_abel_sum.NormalSchemes
import Mathlib.RingTheory.Norm.Transitivity
namespace Submission.Obl.Mazur__hecke_field_factor_rational_point_height.PicardNorm
open AlgebraicGeometry CategoryTheory Filter Topology TopologicalSpace
open Submission.Lib.CurvePicard Submission.Lib.AbelDegreeSpecialization
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
private theorem unit_over_open {X : Scheme.{u}} [IsIntegral X] (U : X.Opens) [Nonempty U]
    (t : X.functionFieldˣ) (h : ∀ x ∈ U, t ∈ (rationalUnit x).range) :
    ∃ a : Γ(X,U)ˣ, Units.map (X.germToFunctionField U).hom.toMonoidHom a = t := by
  classical
  let v : Picard.Families X := fun x ↦ if hx : x ∈ U then (h x hx).choose else 1
  have hv (x : X) (hx : x ∈ U) : rationalUnit x (v x) = t := by
    simpa only [v,dite_eq_left hx] using (h x hx).choose_spec
  obtain ⟨a,ha⟩ := RegularFamilies.exists_section v (U := U) fun x hx ↦ regularAt_iff.mpr (by
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    exact (hv y hy).trans (hv x hx).symm)
  obtain ⟨x,hx⟩ := (inferInstance : Nonempty U)
  exact ⟨a,(rationalUnit_germ x hx a).symm.trans ((congrArg (rationalUnit x) (ha x hx)).trans (hv x hx))⟩
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]
abbrev fieldUnits := Units.map (genericPullback f).hom.toMonoidHom
theorem unit_stalk (x : X) (a : (Y.presheaf.stalk (f x))ˣ) :
    fieldUnits f (rationalUnit (f x) a) = rationalUnit x (Units.map (f.stalkMap x).hom.toMonoidHom a) :=
  Units.ext (RingHom.congr_fun (genericPullback_stalk f x) a.val)
theorem pull_generic (a : Picard.Families Y) :
    fieldUnits f (Cartier.genericValue Y a) = Cartier.genericValue X (Picard.pullFamilies f a) := by
  have h (z : Y) (hz : z = genericPoint Y) : rationalUnit z (a z) = Cartier.genericValue Y a := by
    subst z
    rfl
  exact (congrArg (fieldUnits f) (h (f (genericPoint X)) (map_generic f)).symm).trans
    (unit_stalk f (genericPoint X) _)
private theorem chart_units
    (d : LocalEquations.equations (fun y : Y ↦ (rationalUnit y).range)) (w : X.functionFieldˣ)
    (hw : ∀ x, fieldUnits f (d.val (f x)) / w ∈ (rationalUnit x).range) (y : Y) :
    ∃ (U : Y.Opens) (_ : IsAffineOpen U) (_ : y ∈ U), ∀ x ∈ f ⁻¹ᵁ U,
      fieldUnits f (d.val y) / w ∈ (rationalUnit x).range := by
  obtain ⟨V,hd,hV,hy⟩ := mem_nhds_iff.mp (d.property y)
  obtain ⟨U,hU,hyU,hUV⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨V,hV⟩) hy
  refine ⟨U,hU,hyU,fun x hx ↦ ?_⟩
  obtain ⟨b,hb⟩ := hd (hUV hx : f x ∈ V)
  have he := unit_stalk f x b
  rw [hb,map_div] at he
  have hu : fieldUnits f (d.val (f x)) / fieldUnits f (d.val y) ∈ (rationalUnit x).range :=
    ⟨_,he.symm⟩
  simpa only [div_div_div_cancel_left] using (rationalUnit x).range.div_mem (hw x) hu
private abbrev chartScalars (U : Y.Opens) [Nonempty U] : Algebra Γ(Y,U) X.functionField :=
  ((genericPullback f).hom.comp (Y.germToFunctionField U).hom).toAlgebra
private theorem chart_germs (U : Y.Opens) [Nonempty U] [Nonempty (f ⁻¹ᵁ U)] :
    (f.app U ≫ X.germToFunctionField (f ⁻¹ᵁ U)).hom =
      (genericPullback f).hom.comp (Y.germToFunctionField U).hom := by
  obtain ⟨⟨x,hx⟩⟩ := (inferInstance : Nonempty (f ⁻¹ᵁ U))
  ext a
  have h := RingHom.congr_fun (genericPullback_stalk f x) (Y.presheaf.germ U (f x) hx a)
  change _ = genericPullback f (Y.germToFunctionField U a)
  rw [← Y.algebraMap_germ_eq_germToFunctionField hx]
  rw [RingHom.comp_apply,RingHom.comp_apply] at h
  rw [h,f.germ_stalkMap_apply,X.algebraMap_germ_eq_germToFunctionField]
  rfl
private theorem chart_integral [UniversallyClosed f] (U : Y.Opens) (hU : IsAffineOpen U)
    [Nonempty U] (t : X.functionFieldˣ) (h : ∀ x ∈ f ⁻¹ᵁ U, t ∈ (rationalUnit x).range) :
    letI := chartScalars f U
    _root_.IsIntegral Γ(Y,U) t.val ∧ _root_.IsIntegral Γ(Y,U) (↑t⁻¹ : X.functionField) := by
  let := chartScalars f U
  have := Mazur__pointed_curve_smooth_abel_sum.preimage_nonempty f U
  let := (f.app U).hom.toAlgebra
  have : IsScalarTower Γ(Y,U) Γ(X,f ⁻¹ᵁ U) X.functionField :=
    IsScalarTower.of_algebraMap_eq' (chart_germs f U).symm
  have : Algebra.IsIntegral Γ(Y,U) Γ(X,f ⁻¹ᵁ U) :=
    ⟨Mazur__abelian_hom_connected_finite_factor.integral_app_of_universallyClosed f hU⟩
  obtain ⟨v,rfl⟩ := unit_over_open (f ⁻¹ᵁ U) t h
  exact ⟨(Algebra.IsIntegral.isIntegral (R := Γ(Y,U)) v.val).algebraMap,
    (Algebra.IsIntegral.isIntegral (R := Γ(Y,U)) (↑v⁻¹ : Γ(X,f ⁻¹ᵁ U))).algebraMap⟩
private theorem recover {G : Type*} [CommGroup G] (t w : G) : w = t * (t / w)⁻¹ := by
  simp [div_eq_mul_inv]
private theorem norm_unit {R K E : Type u} [CommRing R] [Field K] [Field E]
    [Algebra R K] [Algebra K E] [Algebra R E] [IsScalarTower R K E] [IsIntegrallyClosedIn R K]
    (a : Eˣ) (ha : _root_.IsIntegral R a.val) (hInv : _root_.IsIntegral R (↑a⁻¹ : E)) :
    Units.map (Algebra.norm K) a ∈ (Units.map (algebraMap R K).toMonoidHom).range := by
  obtain ⟨inj,closed⟩ := isIntegrallyClosedIn_iff.mp (inferInstance : IsIntegrallyClosedIn R K)
  obtain ⟨r,hr⟩ := closed (Algebra.isIntegral_norm K ha)
  obtain ⟨s,hs⟩ := closed (Algebra.isIntegral_norm K hInv)
  have hrs : r*s = 1 := inj (by rw [map_mul,hr,hs,← map_mul,Units.mul_inv,map_one,map_one])
  exact ⟨⟨r,s,hrs,mul_comm r s ▸ hrs⟩,Units.ext hr⟩
open IntermediateField in
private theorem norm_equations {K E : Type u} [Field K] [Field E] [Algebra K E]
    (w : Eˣ) (hw : _root_.IsIntegral K w.val) :
    ∃ (n : ℕ) (_ : 0 < n) (c : Kˣ),
      ∀ (R : Type u) [CommRing R] [Algebra R K] [Algebra R E] [IsScalarTower R K E]
        [IsIntegrallyClosedIn R K] (r : Kˣ), let a := Units.map (algebraMap K E).toMonoidHom r / w
        _root_.IsIntegral R a.val → _root_.IsIntegral R (↑a⁻¹ : E) →
        r^n / c ∈ (Units.map (algebraMap R K).toMonoidHom).range := by
  let F := K⟮w.val⟯
  have : FiniteDimensional K F := adjoin.finiteDimensional hw
  let g : F := AdjoinSimple.gen K w.val
  have hg : g ≠ 0 := fun he ↦ w.ne_zero (congrArg (fun z : F ↦ (z : E)) he)
  let v : Fˣ := Units.mk0 g hg
  refine ⟨Module.finrank K F,Module.finrank_pos,Units.map (Algebra.norm K) v,?_⟩
  intro R _ _ _ _ _ r a ha hInv
  let : Algebra R F := ((algebraMap K F).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K F := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R F E := IsScalarTower.of_algebraMap_eq fun t ↦ by
    rw [IsScalarTower.algebraMap_apply R K E, IsScalarTower.algebraMap_apply R K F]
    rfl
  let b := Units.map (algebraMap K F).toMonoidHom r / v
  have eq : Units.map (algebraMap F E).toMonoidHom b = a := by
    dsimp only [b,a]
    rw [map_div]
    exact congrArg₂ (· / ·) (Units.ext rfl) (Units.ext rfl)
  have h₁ : _root_.IsIntegral R b.val := by
    apply _root_.IsIntegral.tower_bot (algebraMap F E).injective
    change _root_.IsIntegral R (Units.map (algebraMap F E).toMonoidHom b).val
    rwa [eq]
  have h₂ : _root_.IsIntegral R (↑b⁻¹ : F) := by
    apply _root_.IsIntegral.tower_bot (algebraMap F E).injective
    change _root_.IsIntegral R (Units.map (algebraMap F E).toMonoidHom b⁻¹).val
    rwa [map_inv,eq]
  have hn : Units.map (Algebra.norm K) (Units.map (algebraMap K F).toMonoidHom r) =
      r ^ Module.finrank K F := Units.ext (Algebra.norm_algebraMap ..)
  simpa only [b,map_div,hn] using norm_unit (K := K) (R := R) b h₁ h₂
/-- A positive tensor power of every class in the kernel of pullback is
trivial. Only the rational trivialization upstairs has to be algebraic. -/
theorem torsion_kernel [UniversallyClosed f]
    (normal : ∀ (U : Y.Opens) [Nonempty U], IsAffineOpen U → IsIntegrallyClosedIn Γ(Y,U) Y.functionField)
    (L : Picard.Group Y) (hL : Picard.pull f L = 1) : ∃ n : ℕ, 0 < n ∧ L^n = 1 := by
  induction L using QuotientGroup.induction_on with
  | H e =>
    let d := LocalEquations.pullEquations (H := fun y : Y ↦ (rationalUnit y).range)
      (J := Picard.regularAt Y) id continuous_id (Cartier.genericValue Y)
      (fun y _ hy ↦ ⟨_,(Cartier.genericValue_eq (x := y) hy).symm⟩) e
    have he := congrArg (Cartier.ofPicard X) hL
    rw [map_one] at he
    obtain ⟨w,hw⟩ := (QuotientGroup.eq_one_iff _).mp he
    have hw' (x : X) : fieldUnits f (d.val (f x)) / w ∈ (rationalUnit x).range := by
      change fieldUnits f (Cartier.genericValue Y (e.val (f x))) / w ∈ _
      rw [pull_generic]
      exact hw x
    let K := Y.functionField
    let E := X.functionField
    let : Algebra K E := (genericPullback f).hom.toAlgebra
    have alg : _root_.IsIntegral K w.val := by
      let y := genericPoint Y
      obtain ⟨U,hU,hy,ht⟩ := chart_units f d w hw' y
      have : Nonempty U := ⟨_,hy⟩
      let := chartScalars f U
      have : IsScalarTower Γ(Y,U) K E := IsScalarTower.of_algebraMap_eq' rfl
      let r := d.val y
      let t := fieldUnits f r
      obtain ⟨_,h⟩ := chart_integral f U hU (t/w) ht
      have hh : _root_.IsIntegral K (↑(t/w)⁻¹ : E) := h.tower_top
      have eq := recover t w
      rw [eq,Units.val_mul]
      exact (isIntegral_algebraMap (R := K) (x := r.val)).mul hh
    obtain ⟨n,hn,c,hc⟩ := norm_equations (K := K) w alg
    refine ⟨n,hn,Cartier.ofPicard_injective ?_⟩
    rw [map_one,map_pow]
    change (QuotientGroup.mk (d^n) : Cartier.ClassGroup Y) = 1
    refine (QuotientGroup.eq_one_iff _).mpr ⟨c,fun y ↦ ?_⟩
    obtain ⟨U,hU,hy,ht⟩ := chart_units f d w hw' y
    have : Nonempty U := ⟨_,hy⟩
    have := normal U hU
    let := chartScalars f U
    have : IsScalarTower Γ(Y,U) K E := IsScalarTower.of_algebraMap_eq' rfl
    let t := fieldUnits f (d.val y) / w
    obtain ⟨h₁,h₂⟩ := chart_integral f U hU t ht
    obtain ⟨v,hv⟩ := hc Γ(Y,U) (d.val y) h₁ h₂
    exact ⟨Picard.unitGerm U y hy v,(rationalUnit_germ y hy v).trans hv⟩
theorem torsion_kernel_smooth [UniversallyClosed f] {k : Type u} [Field k]
    (p : Y ⟶ Spec (.of k)) [Smooth p] (L : Picard.Group Y) (hL : Picard.pull f L = 1) :
    ∃ n : ℕ, 0 < n ∧ L^n = 1 :=
  torsion_kernel f (fun U _ _ ↦ Mazur__pointed_curve_smooth_abel_sum.smooth_sections_normal_in p U) L hL
end
end Submission.Obl.Mazur__hecke_field_factor_rational_point_height.PicardNorm
