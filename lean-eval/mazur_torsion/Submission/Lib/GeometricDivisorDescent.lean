import Submission.Lib.GeometricDivisors
import Submission.Lib.AbelianRigidity
import Submission.Lib.AbelianTorsionPoints
import Mathlib.AlgebraicGeometry.Sites.Fpqc
/-! Descent of the value of a degree-zero divisor to the geometric Jacobian.
Adapted from: here:o051
-/
namespace Submission.Lib.GeometricDivisorDescent
open AlgebraicGeometry CategoryTheory Limits MonObj
open Submission.Lib.GeometricDivisors Submission.Lib.PointedAlbanese
universe u
variable {K : Type u} [Field K] {X : Over (Spec (.of K))}
/-- The divisor sum as a homomorphism from the group of degree-zero divisors. -/
noncomputable def valueHom (A : AbelianScheme (Spec (.of K))) (f : X ⟶ A.group.X) :
    Multiplicative (DivisorZero X) →* Points A.group.X := by
  letI := A.commutative
  exact {
    toFun := fun D => value A f D.toAdd
    map_one' := by change (0 : Points X →₀ ℤ).prod _ = 1; simp
    map_mul' := fun D E => by
      change (D.toAdd.val + E.toAdd.val).prod _ = _ * _
      apply Finsupp.prod_add_index' <;> simp [zpow_add] }
/-- Two divisors equivalent under the Abel map have the same image under any
evaluation that kills the Abel relations. -/
theorem value_eq_of_relations {P B : AbelianScheme (Spec (.of K))}
    {a : X ⟶ P.group.X} {f : X ⟶ B.group.X}
    (hrel : relations P a ⊆ relations B f) {D E : DivisorZero X}
    (h : value P a D = value P a E) : value B f D = value B f E := by
  let d := Multiplicative.ofAdd D
  let e := Multiplicative.ofAdd E
  have hm : d / e ∈ (valueHom P a).ker := by
    rw [MonoidHom.mem_ker, map_div, div_eq_one]
    exact h
  have hn : d / e ∈ (valueHom B f).ker := hrel (a := (d / e).toAdd) hm
  rw [MonoidHom.mem_ker, map_div, div_eq_one] at hn
  exact hn
/-- Subtract the marked point to obtain a degree-zero divisor. -/
noncomputable def pointDifference (x y : Points X) : DivisorZero X :=
  ⟨Finsupp.single x 1 - Finsupp.single y 1, by
    change (Finsupp.liftAddHom (fun _ : Points X => AddMonoidHom.id ℤ)) (_ - _) = 0
    rw [map_sub, Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single]
    exact sub_self _⟩
theorem value_pointDifference (A : AbelianScheme (Spec (.of K))) (f : X ⟶ A.group.X)
    (x y : Points X) : value A f (pointDifference x y) = (x ≫ f) / (y ≫ f) := by
  have := A.commutative
  change (Finsupp.single x (1 : ℤ) - Finsupp.single y 1).prod _ = _
  rw [sub_eq_add_neg, ← Finsupp.single_neg, Finsupp.prod_add_index' (by simp) (by simp [zpow_add])]
  rw [Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
  simp [div_eq_mul_inv]
/-- Geometric points detect morphisms from a geometrically reduced scheme locally
of finite type to a separated scheme locally of finite type. -/
theorem hom_ext_on_points {X Y : Over (Spec (.of K))}
    [GeometricallyReduced X.hom] [LocallyOfFiniteType X.hom]
    [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom]
    {f g : X ⟶ Y} (h : ∀ x : Points X, x ≫ f = x ≫ g) : f = g := by
  let s := geometricPoint K
  let F := Over.pullback s
  have : IsReduced (F.obj X).left := GeometricallyReduced.geometrically_isReduced s _ _
    (IsPullback.of_hasPullback X.hom s)
  have : LocallyOfFiniteType (F.obj X).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom s))
  have : IsSeparated (F.obj Y).hom :=
    inferInstanceAs (IsSeparated (pullback.snd Y.hom s))
  have : LocallyOfFiniteType (F.obj Y).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd Y.hom s))
  have : LocallyOfFiniteType ((F.map f).left ≫ (F.obj Y).hom) := by rwa [Over.w]
  apply (Over.pullback (geometricPoint K)).map_injective
  apply Over.OverMorphism.ext
  apply ext_of_apply_eq (K := AlgebraicClosure K) (f := (F.map f).left) (g := (F.map g).left)
      (F.obj Y).hom Set.univ isOpen_univ.isLocallyClosed dense_univ
  · intro x _ hx
    let v := pointOfClosedPoint (F.obj X).hom x hx
    let t : Points X := Over.homMk (v ≫ pullback.fst X.hom s) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      change (pointOfClosedPoint (F.obj X).hom x hx ≫ (F.obj X).hom) ≫ s = s
      rw [pointOfClosedPoint_comp, Category.id_comp])
    have ht : v ≫ (F.map f).left = v ≫ (F.map g).left := by
      apply pullback.hom_ext
      · simp only [F, Category.assoc, Over.pullback_map_left, pullback.lift_fst]
        exact (Category.assoc ..).symm.trans <|
          (congrArg Over.Hom.left (h t)).trans (Category.assoc ..)
      · simp only [F, Category.assoc, Over.pullback_map_left, pullback.lift_snd]
    let pt := IsLocalRing.closedPoint (AlgebraicClosure K)
    have e := congrArg (fun k : Spec (.of (AlgebraicClosure K)) ⟶ (F.obj Y).left => k pt) ht
    change (F.map f).left (v pt) = (F.map g).left (v pt) at e
    rwa [show v pt = x from pointOfClosedPoint_apply (F.obj X).hom x hx pt] at e
  · simp
/-- A morphism on a smooth cover of a smooth variety descends if its values are
constant on the geometric fibers. Smoothness makes the kernel pair geometrically
reduced, so equality on geometric points suffices for faithfully flat descent. -/
theorem descend_from_smooth_cover {P B V : Over (Spec (.of K))} [Smooth P.hom]
    [IsSeparated B.hom] [LocallyOfFiniteType B.hom]
    (q : V ⟶ P) [Smooth q.left] [QuasiCompact q.left] [Surjective q.left] (r : V ⟶ B)
    (hr : ∀ v w : Points V, v ≫ q = w ≫ q → v ≫ r = w ≫ r) :
    ∃! h : P ⟶ B, q ≫ h = r := by
  have : Smooth V.hom := by rw [← q.w]; infer_instance
  let D := Over.mk (pullback.fst q.left q.left ≫ V.hom)
  let l : D ⟶ V := Over.homMk (pullback.fst q.left q.left)
  let m : D ⟶ V := Over.homMk (pullback.snd q.left q.left) (by
    change _ = _ ≫ V.hom
    rw [← q.w, pullback.condition_assoc])
  have hlm : l ≫ q = m ≫ q := Over.OverMorphism.ext pullback.condition
  have : Smooth D.hom := inferInstanceAs (Smooth (pullback.fst q.left q.left ≫ V.hom))
  have : GeometricallyReduced D.hom := by
    constructor
    intro L _ y Z fst snd hp
    have : Smooth snd := MorphismProperty.of_isPullback hp (inferInstance : Smooth D.hom)
    exact Lib.AbelianHomExtension.reduced_smooth_over_domain L snd
  have he : l ≫ r = m ≫ r := by
    apply hom_ext_on_points
    intro d
    simpa only [Category.assoc] using hr (d ≫ l) (d ≫ m) (by simp only [Category.assoc, hlm])
  obtain ⟨h, hh⟩ := IsRegularEpi.exists_of_isKernelPair q.left (.of_hasPullback _) r.left
    (congrArg Over.Hom.left he)
  let h' : P ⟶ B := Over.homMk h (by rw [← cancel_epi q.left, ← Category.assoc, hh, r.w, q.w])
  have hh' : q ≫ h' = r := Over.OverMorphism.ext hh
  have := Over.epi_of_epi_left q
  exact ⟨h', hh', fun k hk => (cancel_epi q).mp (hk.trans hh'.symm)⟩
theorem value_comp {P B : AbelianScheme (Spec (.of K))} (a : X ⟶ P.group.X)
    (h : P.group.X ⟶ B.group.X) [IsMonHom h] (D : DivisorZero X) :
    value P a D ≫ h = value B (a ≫ h) D := by
  have := P.commutative
  have := B.commutative
  let H : Points P.group.X →* Points B.group.X :=
    ((yonedaGrp.map (Grp.homMk (A := P.group) (B := B.group) h)).app
      (.op (Over.mk (geometricPoint K)))).hom
  change H (∏ x ∈ D.val.support, (x ≫ a) ^ D.val x) = ∏ x ∈ D.val.support, (x ≫ a ≫ h) ^ D.val x
  rw [map_prod]
  exact Finset.prod_congr rfl fun x _ => H.map_zpow .. |>.trans
    (congrArg (· ^ D.val x) (Category.assoc x a h))
/-- If a family of divisors covers the Jacobian smoothly, its divisor sums descend
for every pointed morphism preserving the relations. -/
theorem existsUnique_factor_of_divisor_cover
    [GeometricallyReduced X.hom] [LocallyOfFiniteType X.hom]
    {P B : AbelianScheme (Spec (.of K))}
    {c : Over.mk (𝟙 _) ⟶ X} {a : X ⟶ P.group.X} (ha : c ≫ a = η[P.group.X])
    {f : X ⟶ B.group.X} (hf : c ≫ f = η[B.group.X])
    (hrel : relations P a ⊆ relations B f) {V : Over (Spec (.of K))}
    (q : V ⟶ P.group.X) [Smooth q.left] [Surjective q.left] [QuasiCompact q.left]
    (E : Points V → DivisorZero X) (hq : ∀ v, v ≫ q = value P a (E v))
    (r : V ⟶ B.group.X) (hr : ∀ v, v ≫ r = value B f (E v)) :
    ∃! h : P.group.X ⟶ B.group.X, IsMonHom h ∧ a ≫ h = f := by
  have := P.smooth
  have := B.proper
  have : Smooth V.hom := by rw [← q.w]; infer_instance
  obtain ⟨h, hh, huniq⟩ := descend_from_smooth_cover q r fun v w e =>
    (hr v).trans <| (value_eq_of_relations hrel ((hq v).symm.trans (e.trans (hq w)))).trans (hr w).symm
  let basepoint : Points X := CartesianMonoidalCategory.toUnit _ ≫ c
  have evalDiff {A : AbelianScheme (Spec (.of K))} (b : X ⟶ A.group.X)
      (hb : c ≫ b = η[A.group.X]) (x : Points X) :
      value A b (pointDifference x basepoint) = x ≫ b := by
    rw [value_pointDifference, show basepoint ≫ b = 1 by
      change (CartesianMonoidalCategory.toUnit _ ≫ c) ≫ b = _
      rw [Category.assoc, hb]
      rfl, div_one]
  have hfac : a ≫ h = f := by
    apply hom_ext_on_points
    intro x
    obtain ⟨v, hv⟩ := Lib.AbelianTorsionPoints.lift_geometric_points_of_surjective q
      (geometricPoint K) (x ≫ a)
    have ev : value P a (E v) = value P a (pointDifference x basepoint) :=
      ((hq v).symm.trans hv).trans (evalDiff a ha x).symm
    calc
      x ≫ a ≫ h = (x ≫ a) ≫ h := (Category.assoc ..).symm
      _ = v ≫ r := by rw [← hv, Category.assoc, hh]
      _ = x ≫ f := (hr v).trans ((value_eq_of_relations hrel ev).trans (evalDiff f hf x))
  have hmon : IsMonHom h := Lib.AbelianRigidity.isMonHom_of_pointed_abelianScheme
    (A := P) (B := B) h (by rw [← ha, Category.assoc, hfac, hf])
  refine ⟨h, ⟨hmon, hfac⟩, ?_⟩
  rintro g ⟨hg, hag⟩
  apply huniq
  have : GeometricallyReduced V.hom := by
    constructor
    intro L _ y Z fst snd hp
    have : Smooth snd := MorphismProperty.of_isPullback hp (inferInstance : Smooth V.hom)
    exact Lib.AbelianHomExtension.reduced_smooth_over_domain L snd
  apply hom_ext_on_points
  intro v
  rw [← Category.assoc, hq, value_comp, hag, hr]
end Submission.Lib.GeometricDivisorDescent
