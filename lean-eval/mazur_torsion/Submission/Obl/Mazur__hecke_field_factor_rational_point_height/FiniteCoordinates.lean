import Submission.Obl.Mazur__hecke_field_factor_rational_point_height.TranslatedSections
namespace Submission.Obl.Mazur__hecke_field_factor_rational_point_height.FiniteCoordinates
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Submission.Lib.CurvePicard Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient
open Submission.Lib.PrimaryHeckeDescent
open Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open Mazur__pointed_curve_smooth_abel_sum
open LinearSystems SectionExpansion SectionEvaluation GenericTranslations TranslatedSections
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {A : AbelianScheme baseQ} {I : Type} {f : I → A.group.X.left.functionField}
local notation "G" => A.group.X
local notation "F" => A.group.X.left.functionField
local notation "Pt" => Over.mk (𝟙 baseQ) ⟶ A.group.X
variable {e : Frames A.group.X.left} (d : Coefficients A e (Option I)) (r : Ratios f)
abbrev tuple : ((i : Option I) × d.J i) → Global e := fun k ↦ d.sections k.1 k.2
theorem generates (h : d.Represents (translated r)) : GeneratesAtStalks (tuple d) := by
  intro x
  obtain ⟨K,_,P,hx,hp,hm⟩ := above A x
  obtain ⟨u,hu⟩ := h P
  have hn : d.value P none ≠ 0 := by
    rw [hu,eval_translated]
    exact mul_ne_zero (mul_ne_zero (eval_generic_ne r.nonzero _ hp) (eval_generic_ne r.nonzero _ hm)) u.ne_zero
  by_contra! hc
  apply hn
  apply Finset.sum_eq_zero
  intro j _
  have hz : evalPoint (d.sections none j) (P ≫ (first A).left) = 0 := by
    by_contra ne
    have hi := isUnit_of_map_unit (Scheme.stalkClosedPointTo (P ≫ (first A).left)).hom _
      (isUnit_iff_ne_zero.mpr ne)
    change IsUnit (atStalk (d.sections none j) ((P ≫ (first A).left) (IsLocalRing.closedPoint K))) at hi
    rw [hx] at hi
    exact hc ⟨none,j⟩ hi
  rw [hz,mul_zero]
private theorem value_at_test (x : Pt) (i : Option I) :
    d.value (test A x).left i = ∑ j, d.scalar i j *
      (Spec.preimage (parameter A).hom) (evalPoint (d.sections i j) x.left) := by
  have h₁ : (test A x).left ≫ (first A).left = (parameter A).hom ≫ x.left :=
    congrArg (fun g : parameter A ⟶ G ↦ g.left) (lift_fst (toUnit (parameter A) ≫ x) (𝟙 _))
  have h₂ : (test A x).left ≫ projection A = 𝟙 _ :=
    congrArg (fun g : parameter A ⟶ parameter A ↦ g.left) (lift_snd (toUnit (parameter A) ≫ x) (𝟙 _))
  unfold Coefficients.value
  apply Finset.sum_congr rfl
  intro j _
  rw [h₁,h₂]
  have hid : Spec.preimage (𝟙 (parameter A).left) = 𝟙 F := Spec.preimage_id
  rw [hid]
  congr 1
  convert eval_pre (d.sections i j) x.left (Spec.preimage (parameter A).hom) using 1
  rw [Spec.map_preimage]
private theorem proportional {x y : Pt} {a : ℚ}
    (h : ∀ k, a * evalPoint (tuple d k) y.left = evalPoint (tuple d k) x.left) (i : Option I) :
    d.value (test A x).left i = Spec.preimage (parameter A).hom a * d.value (test A y).left i := by
  rw [value_at_test,value_at_test,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change _ * (Spec.preimage (parameter A).hom).hom (evalPoint (tuple d ⟨i,j⟩) x.left) = _
  rw [← h,map_mul]
  ring
private theorem test_ratios (h : d.Represents (translated r)) (x : Pt) :
    ∃ (φ : F ⟶ F) (v : F), v ≠ 0 ∧
      Spec.map φ ≫ A.group.X.left.fromSpecStalk (genericPoint A.group.X.left) = (test A x ≫ plus A).left ∧
      d.value (test A x).left none = v ∧ ∀ i, d.value (test A x).left (some i) = v * φ (f i) := by
  let P := (test A x).left
  let p := P ≫ (plus A).left
  let m := P ≫ (minus A).left
  obtain ⟨hp,hm⟩ := test_generic A x
  obtain ⟨φ,hφ⟩ := factor_generic p hp
  obtain ⟨u,hu⟩ := h P
  let v := evalPoint r.denominator p * evalPoint r.denominator m * u.val
  refine ⟨φ,v,mul_ne_zero (mul_ne_zero (eval_generic_ne r.nonzero p hp) (eval_generic_ne r.nonzero m hm))
    u.ne_zero,hφ,?_,fun i ↦ ?_⟩
  · rw [hu,eval_translated]
    rfl
  · have hn : evalPoint (r.numerator i) p = evalPoint r.denominator p * φ (f i) := by
      rw [← hφ,eval_pre (k := (F : Type)) _ _ φ,eval_pre (k := (F : Type)) _ _ φ,eval_generic,eval_generic,r.ratio]
      exact φ.hom.map_mul _ _
    rw [hu,eval_translated]
    change (evalPoint (r.numerator i) p * evalPoint r.denominator m) * u.val = v * φ (f i)
    rw [hn]
    dsimp only [v]
    ring
theorem separates (h : d.Represents (translated r))
    (hsep : ∀ φ ψ : F ⟶ F, (∀ i, φ (f i) = ψ (f i)) → φ = ψ)
    {x y : Pt} {a : ℚ} (hxy : ∀ k, a * evalPoint (tuple d k) y.left = evalPoint (tuple d k) x.left) :
    x = y := by
  obtain ⟨φ,v,hv,hφ,hv₀,hv₁⟩ := test_ratios d r h x
  obtain ⟨ψ,w,_,hψ,hw₀,hw₁⟩ := test_ratios d r h y
  have h₀ := proportional d hxy none
  rw [hv₀,hw₀] at h₀
  have eq := hsep φ ψ fun i ↦ by
    apply mul_left_cancel₀ hv
    have he := proportional d hxy (some i)
    rw [hv₁,hw₁] at he
    exact he.trans (by rw [h₀,_root_.mul_assoc])
  exact test_plus_injective A (hφ.symm.trans (eq ▸ hψ))
theorem height {p : ℕ} (hp : p.Prime) (M : Model p) (D : FieldFactor M) :
    HasHeight (Over.mk (𝟙 baseQ) ⟶ D.A.group.X) := by
  classical
  obtain ⟨J,r,hs,hsep⟩ := Ratios.exists_separating hp M D
  obtain ⟨d,hd⟩ := TranslatedSections.expand (translated r) (product_class D.A r.frame hs)
  let s : System D.A.group.X.left := ⟨r.frame * r.frame,(i : Option J) × d.J i,tuple d,generates d r hd⟩
  apply System.height_of_square D.A s (square_product D.A r.cls hs)
  have hi : Function.Injective (fun x : Over.mk (𝟙 baseQ) ⟶ D.A.group.X ↦ s.coordinates x.left) := by
    intro x y hxy
    obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' ℚ _ _ _ _).mp hxy
    exact separates d r hd hsep (fun k ↦ congrFun ha k)
  exact fun v ↦ (Set.finite_singleton v).preimage hi.injOn
end
end Submission.Obl.Mazur__hecke_field_factor_rational_point_height.FiniteCoordinates
