import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler.CartierSections
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler.ChartIndex
import Submission.Lib.CurvePicardDiagonal.PointIdeal
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal Submission.Lib.FiniteProjectiveLineFiber
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open FrameSections ChartComplex Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} (q : X ⟶ Spec (.of k)) (i : Spec (.of k) ⟶ X)
  (hi : i ≫ q = 𝟙 _) [IsClosedImmersion i]
omit [IsClosedImmersion i] in
include hi in
private theorem residual_scalar (U : X.Opens) (hx : i (IsLocalRing.closedPoint k) ∈ U) (a : k) :
    letI := openScalars q U
    (Scheme.stalkClosedPointTo i) (germs U (algebraMap k Γ(X,U) a) ⟨_,hx⟩) = a := by
  let x := i (IsLocalRing.closedPoint k)
  let A := (Scheme.ΓSpecIso (.of k)).inv ≫ q.appTop
  have eq : A ≫ X.presheaf.germ ⊤ x trivial ≫ Scheme.stalkClosedPointTo i = 𝟙 _ := by
    dsimp only [A]
    rw [Category.assoc,Scheme.germ_stalkClosedPointTo]
    change (Scheme.ΓSpecIso _).inv ≫ q.appTop ≫ i.appTop ≫ (Scheme.ΓSpecIso _).hom = _
    rw [← Scheme.Hom.comp_appTop_assoc,hi]
    simp
  change (Scheme.stalkClosedPointTo i) (X.presheaf.germ U x hx
    (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (A a))) = a
  rw [X.presheaf.germ_res_apply]
  exact congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of k ↦ f a) eq
private def atPoint (F : Frames X) (U : X.Opens) (hx : i (IsLocalRing.closedPoint k) ∈ U) :
    overSections q F U →ₗ[k] k where
  toFun s := (Scheme.stalkClosedPointTo i) (s.val ⟨_,hx⟩)
  map_add' s t := map_add (Scheme.stalkClosedPointTo i).hom _ _
  map_smul' a s := by
    let := openScalars q U
    change (Scheme.stalkClosedPointTo i).hom (germs U (algebraMap k Γ(X,U) a) ⟨_,hx⟩ * _) = a * _
    rw [map_mul]
    exact congrArg (· * _) (residual_scalar q i hi U hx a)
private theorem generator_unit (hI : CartierIdeal.IsCartier i.ker) {x : X}
    (hx : x ≠ i (IsLocalRing.closedPoint k)) : IsUnit ((CartierIdeal.presentation i.ker hI).generator x) := by
  apply Ideal.span_singleton_eq_top.mp
  rw [← CartierIdeal.stalk_span]
  apply stalkIdeal_eq_top
  change x ∉ (i.ker.support : Set X)
  rwa [support_point_ker]
include hi in
theorem addPole_index (hI : CartierIdeal.IsCartier i.ker) (F : Frames X) (U : X.Opens)
    (hU : IsAffineOpen U) :
    IndexData (addPole q (CartierIdeal.presentation i.ker hI) F U)
      (-(if i (IsLocalRing.closedPoint k) ∈ U then 1 else 0 : ℤ)) := by
  classical
  let x := i (IsLocalRing.closedPoint k)
  let E := CartierIdeal.presentation i.ker hI
  let j := addPole q E F U
  change IndexData j (-(if x ∈ U then 1 else 0 : ℤ))
  by_cases hx : x ∈ U
  · let ρ := (Scheme.stalkClosedPointTo i).hom
    have hsρ : Function.Surjective ρ := fun a ↦
      ⟨_,residual_scalar q i hi (⊤ : X.Opens) trivial a⟩
    have hker : RingHom.ker ρ = Ideal.span {E.generator x} :=
      (IsLocalRing.ker_eq_maximalIdeal _ hsρ).trans ((stalkIdeal_ker_point i).symm.trans (CartierIdeal.stalk_span ..))
    let v := atPoint q i hi (F*E.frames⁻¹) U hx
    have hr : j.range = v.ker := by
      ext s
      rw [mem_addPole,LinearMap.mem_ker]
      change (∀ y : U, E.generator y.val ∣ s.val y) ↔ s.val ⟨x,hx⟩ ∈ RingHom.ker ρ
      rw [hker,Ideal.mem_span_singleton]
      refine ⟨fun h ↦ h ⟨x,hx⟩,fun h y ↦ ?_⟩
      by_cases hy : y.val = x
      · obtain rfl : y = ⟨x,hx⟩ := Subtype.ext hy
        exact h
      · exact (generator_unit i hI hy).dvd
    obtain ⟨a,ha⟩ := exists_section_unit_affine (F*E.frames⁻¹) hU ⟨x,hx⟩
    let b : overSections q (F*E.frames⁻¹) U := a
    have hn : v b ≠ 0 := (ha.map ρ).ne_zero
    have sur : Function.Surjective v := fun z ↦ ⟨(z / v b) • b,by simp [hn]⟩
    simpa only [ite_eq_left hx,Module.finrank_self,Nat.cast_one] using
      (index_of_defect j v (addPole_injective q E F U) sur hr)
  · have hs : Function.Surjective j := fun t ↦ (mem_addPole q E F U t).mpr (fun y ↦ by
        have hy : y.val ≠ x := fun e ↦ hx (e ▸ y.prop)
        exact (generator_unit i hI hy).dvd)
    let e := LinearEquiv.ofBijective j ⟨addPole_injective q E F U,hs⟩
    have he : e.toLinearMap = j := LinearMap.ext fun z ↦ rfl
    rw [ite_eq_right hx,neg_zero,← he]
    exact indexData_equiv e
variable {q} (P : PencilCover q)
include hi in
theorem add_point_euler (hI : CartierIdeal.IsCartier i.ker) (F : Frames X) :
    (differential P (F * (CartierIdeal.presentation i.ker hI).frames⁻¹)).index =
      (differential P F).index + 1 := by
  classical
  let E := CartierIdeal.presentation i.ker hI
  let U := P.l.U
  let V := P.r.U
  let Z := U ⊓ V
  let j := addPole q E F
  let d := differential P F
  let d' := differential P (F*E.frames⁻¹)
  have sq : d'.comp ((j U).prodMap (j V)) = (j Z).comp d := by
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    funext y
    let a := s.1.val ⟨y.val,y.prop.1⟩
    let b := s.2.val ⟨y.val,y.prop.2⟩
    change a * E.generator y.val + -(b * E.generator y.val) = (a + -b) * E.generator y.val
    rw [add_mul,neg_mul]
  have h := index_square (differential_finiteModel P F).indexData (differential_finiteModel P _).indexData
    ((addPole_index q i hi hI F U P.l.affine).prodMap (addPole_index q i hi hI F V P.r.affine))
    (addPole_index q i hi hI F Z (show IsAffineOpen (P.l.U ⊓ P.r.U) from P.left_basic ▸ P.l.affine.basicOpen P.l.a)) sq
  let x := i (IsLocalRing.closedPoint k)
  have hcov : x ∈ U ∨ x ∈ V := by
    change x ∈ P.l.U ⊔ P.r.U
    rw [P.cover]; trivial
  change d'.index = d.index + 1
  change d.index = d'.index + (-(if x ∈ U then 1 else 0) + -(if x ∈ V then 1 else 0)) -
    -(if x ∈ Z then 1 else 0) at h
  rcases hcov with hu | hv
  · by_cases hv : x ∈ V <;> simp [Z,hu,hv] at h <;> omega
  · by_cases hu : x ∈ U <;> simp [Z,hu,hv] at h <;> omega
include hi in
theorem multiple_point_euler (hI : CartierIdeal.IsCartier i.ker) (n : ℕ) :
    (differential P ((CartierIdeal.presentation i.ker hI).frames⁻¹^n)).index =
      (differential P 1).index + n := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,add_zero]
  | succ n hn =>
    rw [pow_succ,add_point_euler i hi P hI,hn,Nat.cast_succ]
    omega
theorem good_of_index (F : Frames X) (n : ℕ) (h : Module.finrank k (overSections q F ⊤) = n)
    (he : (differential P F).index = n) : Good P F n := by
  let d := differential P F
  have := (differential_finiteModel P F).cokernel_finite
  refine ⟨?_,h⟩
  rw [ChartComplex.surjective_iff_cokernel,← Module.finrank_zero_iff (R := k)]
  rw [LinearMap.index_eq_finrank_sub,← (kernelEquiv P F).finrank_eq,h] at he
  omega
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler
