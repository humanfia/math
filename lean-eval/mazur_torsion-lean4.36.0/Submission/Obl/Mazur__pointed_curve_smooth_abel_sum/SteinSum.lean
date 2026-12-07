import Submission.Obl.Mazur__pointed_curve_smooth_abel_sum.Dominance
import Submission.Obl.Mazur__pointed_curve_smooth_abel_sum.CoverGroup
import Submission.Obl.Mazur__pointed_curve_smooth_abel_sum.FiniteStein
namespace Submission.Obl.Mazur__pointed_curve_smooth_abel_sum
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Submission.Lib.PointedAlbanese Submission.Lib.AbelSum
open Submission.Obl.Mazur__abelian_hom_connected_finite_factor
universe u
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] {X : Over (Spec (.of K))}
    {J : AbelianScheme (Spec (.of K))} {b : X ⟶ J.group.X}
    {c : 𝟙_ (Over (Spec (.of K))) ⟶ X}
attribute [local instance] smooth_power geometricallyIrreducible_power proper_power proper_sumMap
theorem geometricallyIntegral_power [Smooth X.hom] [GeometricallyIntegral X.hom] (n : ℕ) :
    GeometricallyIntegral (Power X n).hom := by
  have := geometricallyReduced_of_smooth (Power X n).hom
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _
attribute [local instance] geometricallyIntegral_power
/-- A finite Stein factorization of a surjective ordered sum. -/
structure SumFactor (J : AbelianScheme (Spec (.of K))) (b : X ⟶ J.group.X) (n : ℕ) where
  obj : Over (Spec (.of K))
  q : Power X n ⟶ obj
  j : obj ⟶ J.group.X
  fac : q ≫ j = sumMap J b n
  stein : SteinMap q.left
  finite : IsFinite j.left
  surj : Surjective j.left
namespace SumFactor
variable {n : ℕ}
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
attribute [local instance] SumFactor.integral SumFactor.surj SumFactor.finite
noncomputable def degree (D : SumFactor J b n) : ℕ :=
  have := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme J
  have := GeometricallyIntegral.isIntegral_of_subsingleton J.group.X.hom
  genericDegree D.j.left
omit [Smooth X.hom] [GeometricallyIntegral X.hom] in
private theorem surj_sum (D : SumFactor J b n) : Surjective (sumMap J b n).left := by
  have := D.stein.surj
  rw [← D.fac, Over.comp_left]
  infer_instance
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
private theorem exists_minimal [IsProper X.hom] (hb : IsAlbanese c J b) :
    ∃ (n : ℕ) (D : SumFactor J b (n+1)),
      ∀ (m : ℕ) (E : SumFactor J b (m+1)), D.degree ≤ E.degree := by
  classical
  obtain ⟨n, hn⟩ := exists_surjective_sum hb
  obtain ⟨t, ht⟩ := exists_sumMap_mul J b (𝟙 (Power X n))
    (Pi.lift fun _ : Fin 1 => toUnit _ ≫ c)
  have ht' : t ≫ sumMap J b (n+1) = sumMap J b n := by
    simpa only [Category.id_comp, base_sumMap hb.1, _root_.mul_one] using ht
  have : Surjective (t.left ≫ (sumMap J b (n+1)).left) := by rw [← Over.comp_left, ht']; exact hn
  obtain ⟨D⟩ := exists_of_surj (Surjective.of_comp t.left (sumMap J b (n+1)).left)
  let P := Σ i, SumFactor J b (i+1)
  have : Nonempty P := ⟨⟨n, D⟩⟩
  let d (z : P) := z.2.degree
  let z := Function.argmin d
  exact ⟨z.1, z.2, fun m E => not_lt.mp (Function.not_lt_argmin d (⟨m, E⟩ : P))⟩
set_option maxHeartbeats 800000 in
private theorem exists_cover_operation [IsProper X.hom] (hb : IsAlbanese c J b) :
    ∃ (n : ℕ) (D : SumFactor J b (n+1)) (a : X ⟶ D.obj) (e : 𝟙_ _ ⟶ D.obj)
      (m : D.obj ⊗ D.obj ⟶ D.obj), a ≫ D.j = b ∧ c ≫ a = e ∧ e ≫ D.j = η[J.group.X] ∧
      m ≫ D.j = (D.j ⊗ₘ D.j) ≫ μ[J.group.X] ∧ lift (𝟙 D.obj) (toUnit D.obj ≫ e) ≫ m = 𝟙 D.obj := by
  obtain ⟨n, D, hmin⟩ := exists_minimal hb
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
      Category.assoc, hb.1, MonObj.one_eq_one, comp_one, Finset.prod_const_one, _root_.mul_one]
  have hci : c ≫ i = d := by
    apply Pi.hom_ext
    intro j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [i, d]
  have hds : d ≫ s = η[J.group.X] := by rw [← hci, Category.assoc, hi, hb.1]
  obtain ⟨w, hw⟩ := exists_sumMap_mul J b (fst P P) (snd P P)
  let t := lift (𝟙 P) (toUnit P ≫ d) ≫ w
  have ht : t ≫ sumMap J b (N+N) = s := by
    change (_ ≫ w) ≫ _ = s
    rw [Category.assoc, hw, comp_mul]
    simp only [lift_fst_assoc, lift_snd_assoc]
    change s * ((toUnit P ≫ d) ≫ s) = s
    rw [Category.assoc, hds, MonObj.one_eq_one, comp_one, _root_.mul_one]
  have : Surjective s.left := D.surj_sum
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
end SumFactor
end Submission.Obl.Mazur__pointed_curve_smooth_abel_sum
