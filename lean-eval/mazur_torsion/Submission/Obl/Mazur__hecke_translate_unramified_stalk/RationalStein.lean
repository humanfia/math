import Submission.Obl.Mazur__pointed_curve_smooth_abel_sum.SteinSum
import Submission.Obl.Mazur__hecke_translate_unramified_stalk.GenericPrimitivity
import Submission.Obl.Mazur__hecke_translate_unramified_stalk.GenericSum
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk.PrimitiveSum
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Submission.Lib.PointedAlbanese Submission.Lib.AbelSum
open Submission.Obl.Mazur__abelian_hom_connected_finite_factor
open Submission.Obl.Mazur__pointed_curve_smooth_abel_sum
universe u
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] {X : Over (Spec (.of K))}
    {J : AbelianScheme (Spec (.of K))} {b : X ⟶ J.group.X}
    {c : 𝟙_ (Over (Spec (.of K))) ⟶ X} {n : ℕ}
attribute [local instance] smooth_power geometricallyIrreducible_power proper_power proper_sumMap geometricallyIntegral_power
private theorem exists_of_surj [Smooth X.hom] [GeometricallyIntegral X.hom] [IsProper X.hom]
    (hn : Surjective (sumMap J b n).left) : Nonempty (SumFactor J b n) := by
  let f := (sumMap J b n).left
  let H := Over.mk (f.fromNormalization ≫ J.group.X.hom)
  let q : Power X n ⟶ H := Over.homMk f.toNormalization (by
    change _ ≫ f.fromNormalization ≫ _ = _
    rw [← Category.assoc, f.toNormalization_fromNormalization]
    exact (sumMap J b n).w)
  let j : H ⟶ J.group.X := Over.homMk f.fromNormalization
  have := J.smooth
  have := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme J
  have := GeometricallyIntegral.isIntegral_of_subsingleton J.group.X.hom
  have : GeometricallyIntegral (f ≫ J.group.X.hom) := by
    change GeometricallyIntegral ((sumMap J b n).left ≫ _)
    rw [Over.w]
    infer_instance
  have : IsProper f := proper_sumMap n
  have : Surjective f := hn
  have : Surjective (f.toNormalization ≫ f.fromNormalization) := by simpa
  exact ⟨⟨H, q, j, Over.OverMorphism.ext f.toNormalization_fromNormalization,
    steinMap_toNormalization f, finite_fromNormalization f J.group.X.hom,
    Surjective.of_comp f.toNormalization f.fromNormalization⟩⟩
variable [Smooth X.hom] [GeometricallyIntegral X.hom]
private theorem integral (D : SumFactor J b n) : IsIntegral D.obj.left :=
  have := geometricallyIntegral_of_stein D.q D.stein
  GeometricallyIntegral.isIntegral_of_subsingleton D.obj.hom
attribute [local instance] integral SumFactor.surj SumFactor.finite
omit [Smooth X.hom] [GeometricallyIntegral X.hom] in
private theorem surj_sum (D : SumFactor J b n) : Surjective (sumMap J b n).left := by
  have := D.stein.surj
  rw [← D.fac, Over.comp_left]
  infer_instance
/-- A padding map between two factors of the minimal degree is an isomorphism. -/
private theorem isIso_transition {m : ℕ} (D : SumFactor J b n) (E : SumFactor J b m)
    (t : D.obj ⟶ E.obj) (ht : t ≫ E.j = D.j) (hmin : D.degree ≤ E.degree) : IsIso t := by
  have := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme J
  have := GeometricallyIntegral.isIntegral_of_subsingleton J.group.X.hom
  have h : t.left ≫ E.j.left = D.j.left := congrArg Over.Hom.left ht
  have : IsFinite (t.left ≫ E.j.left) := by rw [h]; infer_instance
  have : IsDominant (t.left ≫ E.j.left) := by rw [h]; infer_instance
  have := IsFinite.of_comp t.left E.j.left
  have := dominant_of_comp_quasiFinite t.left E.j.left
  have hd := genericDegree_congr h
  rw [genericDegree_comp] at hd
  have hpos := genericDegree_pos E.j.left
  have htpos := genericDegree_pos t.left
  change genericDegree D.j.left ≤ genericDegree E.j.left at hmin
  have h1 : genericDegree t.left = 1 := by
    have := Nat.le_of_mul_le_mul_left
      (show genericDegree E.j.left * genericDegree t.left ≤ genericDegree E.j.left * 1 by
        simpa only [hd, Nat.mul_one] using hmin) hpos
    omega
  have := GeometricallyIntegral.isIntegral_of_subsingleton (Power X m).hom
  have := isIso_of_genericDegree_one t.left h1
    (fun U _ _ => normal_sections_of_stein E.q E.stein U)
  have : IsIso ((Over.forget _).map t) := inferInstanceAs (IsIso t.left)
  exact isIso_of_reflects_iso _ (Over.forget _)
private theorem exists_minimal [IsProper X.hom] (hb : c ≫ b = η[J.group.X])
    (hsur : ∃ n, Surjective (sumMap J b n).left) :
    ∃ (n : ℕ) (D : SumFactor J b (n+1)),
      ∀ (m : ℕ) (E : SumFactor J b (m+1)), D.degree ≤ E.degree := by
  classical
  obtain ⟨n, hn⟩ := hsur
  obtain ⟨t, ht⟩ := exists_sumMap_mul J b (𝟙 (Power X n))
    (Pi.lift fun _ : Fin 1 => toUnit _ ≫ c)
  have ht' : t ≫ sumMap J b (n+1) = sumMap J b n := by
    simpa only [Category.id_comp, base_sumMap hb, _root_.mul_one] using ht
  have : Surjective (t.left ≫ (sumMap J b (n+1)).left) := by rw [← Over.comp_left, ht']; exact hn
  obtain ⟨D⟩ := exists_of_surj (Surjective.of_comp t.left (sumMap J b (n+1)).left)
  let P := Σ i, SumFactor J b (i+1)
  have : Nonempty P := ⟨⟨n, D⟩⟩
  let d (z : P) := z.2.degree
  let z := Function.argmin d
  exact ⟨z.1, z.2, fun m E => not_lt.mp (Function.not_lt_argmin d (⟨m, E⟩ : P))⟩
set_option maxHeartbeats 800000 in
private theorem exists_cover_operation [IsProper X.hom] (hb : c ≫ b = η[J.group.X])
    (hsur : ∃ n, Surjective (sumMap J b n).left) :
    ∃ (n : ℕ) (D : SumFactor J b (n+1)) (a : X ⟶ D.obj) (e : 𝟙_ _ ⟶ D.obj)
      (m : D.obj ⊗ D.obj ⟶ D.obj), a ≫ D.j = b ∧ c ≫ a = e ∧ e ≫ D.j = η[J.group.X] ∧
      m ≫ D.j = (D.j ⊗ₘ D.j) ≫ μ[J.group.X] ∧ lift (𝟙 D.obj) (toUnit D.obj ≫ e) ≫ m = 𝟙 D.obj := by
  obtain ⟨n, D, hmin⟩ := exists_minimal hb hsur
  let N := n+1
  let P := Power X N
  let s := sumMap J b N
  let d : 𝟙_ _ ⟶ P := Pi.lift fun _ => c
  let e := d ≫ D.q
  let i : X ⟶ P := Pi.lift (Fin.cases (𝟙 X) (fun _ => toUnit X ≫ c))
  have := J.commutative
  have hi : i ≫ s = b := by
    rw [show s = _ from rfl, comp_sumMap, Fin.prod_univ_succ]
    simp only [i, Pi.lift_comp_π_assoc, Fin.cases_zero, Category.id_comp, Fin.cases_succ,
      Category.assoc, hb, MonObj.one_eq_one, comp_one, Finset.prod_const_one, _root_.mul_one]
  have hci : c ≫ i = d := by
    apply Pi.hom_ext
    intro j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [i, d]
  have hds : d ≫ s = η[J.group.X] := by rw [← hci, Category.assoc, hi, hb]
  obtain ⟨w, hw⟩ := exists_sumMap_mul J b (fst P P) (snd P P)
  let t := lift (𝟙 P) (toUnit P ≫ d) ≫ w
  have ht : t ≫ sumMap J b (N+N) = s := by
    change (_ ≫ w) ≫ _ = s
    rw [Category.assoc, hw, comp_mul]
    simp only [lift_fst_assoc, lift_snd_assoc]
    change s * ((toUnit P ≫ d) ≫ s) = s
    rw [Category.assoc, hds, MonObj.one_eq_one, comp_one, _root_.mul_one]
  have : Surjective s.left := surj_sum D
  have : Surjective (t.left ≫ (sumMap J b (N+N)).left) := by rw [← Over.comp_left, ht]; infer_instance
  obtain ⟨E⟩ := exists_of_surj (Surjective.of_comp t.left (sumMap J b (N+N)).left)
  obtain ⟨v, hv, hvj⟩ := D.stein.lift_over (t ≫ E.q) D.j E.j
    (by rw [Category.assoc, E.fac, ht, D.fac])
  have := isIso_transition D E v hvj (hmin (N+n) E)
  have hvj' : inv v ≫ D.j = E.j := (IsIso.inv_comp_eq v).mpr hvj.symm
  let u := w ≫ E.q ≫ inv v
  obtain ⟨m, hm, hmj⟩ := (D.stein.tensor D.stein).lift_over u ((D.j ⊗ₘ D.j) ≫ μ[J.group.X]) D.j
    (by
      rw [show u = _ from rfl, Category.assoc, Category.assoc, hvj', E.fac, hw,
        tensorHom_comp_tensorHom_assoc, D.fac]
      simp only [mul_eq_mul, comp_mul, tensorHom_fst, tensorHom_snd]
      rfl)
  have := D.stein.epi_over
  refine ⟨n, D, i ≫ D.q, e, m, ?_, ?_, ?_, hmj, (cancel_epi D.q).mp ?_⟩
  · rw [Category.assoc, D.fac]; exact hi
  · rw [← Category.assoc, hci]
  · change (d ≫ D.q) ≫ D.j = _
    rw [Category.assoc, D.fac]; exact hds
  · rw [Category.comp_id]
    calc
      D.q ≫ lift (𝟙 D.obj) (toUnit D.obj ≫ e) ≫ m =
          lift (𝟙 P) (toUnit P ≫ d) ≫ (D.q ⊗ₘ D.q) ≫ m := by
            simp [comp_lift_assoc, e]
            rfl
      _ = (t ≫ E.q) ≫ inv v := by rw [hm]; simp only [u, t, Category.assoc]
      _ = D.q := by rw [← hv]; simp
/-- A surjective sum with no nontrivial finite isogeny cover admitting a
pointed lift has a Stein sum. Absolute universality is only needed against
such covers. -/
theorem exists_stein_sum_of_isogenies [IsProper X.hom]
    (hb : c ≫ b = η[J.group.X]) (hsur : ∃ n, Surjective (sumMap J b n).left)
    (hprimitive : ∀ (B : AbelianScheme (Spec (.of K))) (m : B.group ⟶ J.group)
      [IsFinite m.hom.hom.left] [Surjective m.hom.hom.left] (a : X ⟶ B.group.X),
        c ≫ a = η[B.group.X] → a ≫ m.hom.hom = b → IsIso m.hom.hom) :
    ∃ n, SteinMap (sumMap J b n).left := by
  obtain ⟨n, D, a, e, mul, hf, hca, he, hm, hur⟩ := exists_cover_operation hb hsur
  have := D.finite
  have := D.surj
  have := J.proper
  have := J.smooth
  have := integral D
  have := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme J
  have := GeometricallyIntegral.isIntegral_of_subsingleton J.group.X.hom
  have : IsProper D.obj.hom := by rw [← D.j.w]; infer_instance
  obtain ⟨B, i, hmono, hei⟩ := abelianCover D.q D.j D.stein e he mul hm hur
  let m : B.group ⟶ J.group := Grp.homMk (i.hom ≫ D.j)
  have : IsFinite m.hom.hom.left := inferInstanceAs (IsFinite (i.hom.left ≫ D.j.left))
  have : Surjective m.hom.hom.left := inferInstanceAs (Surjective (i.hom.left ≫ D.j.left))
  have hpt : c ≫ a ≫ i.inv = η[B.group.X] := by rw [← Category.assoc, hca, hei]
  have hfac : (a ≫ i.inv) ≫ m.hom.hom = b := by
    change (a ≫ i.inv) ≫ i.hom ≫ D.j = b
    rw [Category.assoc, i.inv_hom_id_assoc, hf]
  have : IsIso (i.hom ≫ D.j) := hprimitive B m _ hpt hfac
  have := IsIso.of_isIso_comp_left i.hom D.j
  have : IsIso D.j.left := inferInstanceAs (IsIso ((Over.forget _).map D.j))
  refine ⟨n+1, ?_⟩
  rw [← D.fac, Over.comp_left]
  exact D.stein.comp ⟨inferInstance, inferInstance, fun _ => inferInstance⟩
end Submission.Obl.Mazur__hecke_translate_unramified_stalk.PrimitiveSum
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk
open AlgebraicGeometry CategoryTheory MonObj Limits
open Submission.Lib.PointedAlbanese Submission.Lib.ModularCuspChart Submission.Lib.GeometricDivisors
open Submission.Lib.PrimeChartGenericFiber Submission.Lib.AbelSum
open Submission.Obl.Mazur__abelian_hom_connected_finite_factor
set_option backward.isDefEq.respectTransparency false in
/-- A Stein ordered sum exists on the generic fiber of the given integral Albanese. -/
theorem rational_stein_sum (C : Over base) [SmoothOfRelativeDimension 1 C.hom]
    [GeometricallyIntegral C.hom] [IsProper C.hom] (c : Section C) (J : AbelianScheme base)
    (a : C ⟶ J.group.X) (ha : IsAlbanese c J a) :
    ∃ n, SteinMap (sumMap (baseChange genericInclusion J) ((Over.pullback genericInclusion).map a) n).left := by
  let F := Over.pullback genericInclusion
  let X := F.obj C
  have := SmoothOfRelativeDimension.smooth 1 C.hom
  have : Smooth X.hom := inferInstanceAs (Smooth (pullback.snd C.hom genericInclusion))
  have : GeometricallyIntegral X.hom := inferInstanceAs (GeometricallyIntegral (pullback.snd C.hom genericInclusion))
  have : IsProper X.hom := inferInstanceAs (IsProper (pullback.snd C.hom genericInclusion))
  have hp : pullSection genericInclusion c ≫ F.map a = η[(baseChange genericInclusion J).group.X] := by
    change (Functor.LaxMonoidal.ε F ≫ F.map c) ≫ F.map a = _
    rw [Category.assoc, ← F.map_comp, ha.1]
    rfl
  exact PrimitiveSum.exists_stein_sum_of_isogenies hp (exists_surjective_rational_sum C c J a ha)
    (isIso_of_generic_abel_lift C c J a ha)
end Submission.Obl.Mazur__hecke_translate_unramified_stalk
