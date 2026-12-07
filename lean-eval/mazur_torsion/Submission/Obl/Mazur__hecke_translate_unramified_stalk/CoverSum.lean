import Submission.Obl.Mazur__hecke_translate_unramified_stalk.CoverSheets
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.Connected
import Submission.Lib.HeckeCuspDisk.JetProduct
import Submission.Lib.AbelianRigidity
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk
namespace CoverSheets
open AlgebraicGeometry CategoryTheory Limits MonObj CartesianMonoidalCategory MonoidalCategory IsLocalRing
open Submission.Lib.AbelDegreeSpecialization Submission.Lib.AbelSum Submission.Lib.PointedAlbanese
open Submission.Obl.Mazur__abelian_hom_connected_finite_factor
open scoped CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
private theorem map_power_property {Z : Scheme} (P : MorphismProperty Scheme) [P.IsMultiplicative]
    [P.IsStableUnderBaseChange] {X Y : Over Z} (f : X ⟶ Y) (hf : P f.left) (n : ℕ) :
    P (tupleMap f n).left := by
  induction n with
  | zero =>
    have h : tupleMap f 0 = (tupleZero X).hom ≫ (tupleZero Y).inv := by
      apply Pi.hom_ext
      exact fun i ↦ i.elim0
    rw [h, Over.comp_left]
    exact P.comp_mem _ _ (P.of_isIso _) (P.of_isIso _)
  | succ n ih =>
    have h : tupleMap f (n+1) ≫ (tupleSucc Y n).hom =
        (tupleSucc X n).hom ≫ (f ⊗ₘ tupleMap f n) := by
      apply hom_ext
      · simp [tupleMap, tupleSucc, coordinate]
      · apply Pi.hom_ext
        intro i
        simp [tupleMap, tupleSucc, coordinate]
    have ht : P (f ⊗ₘ tupleMap f n).left := by
      rw [Over.tensorHom_left]
      exact P.pullbackMap hf ih f.w.symm (tupleMap f n).w.symm
    rw [(Iso.eq_comp_inv _).2 h, Over.comp_left, Over.comp_left]
    exact P.comp_mem _ _ (P.comp_mem _ _ (P.of_isIso _) ht) (P.of_isIso _)
variable {k : Type} [Field k] {A B : AbelianScheme (S (k := k))}
attribute [local instance] AbelianScheme.commutative
private theorem sum_post {D : Over S} (w : D ⟶ B.group.X) (m : B.group.X ⟶ A.group.X)
    [IsMonHom m] (n : ℕ) : sumMap B w n ≫ m = sumMap A (w ≫ m) n := by
  let v : (tuple D n ⟶ B.group.X) →* (tuple D n ⟶ A.group.X) := ((yonedaGrp.map (Grp.homMk (A := B.group) (B := A.group) m)).app
    (Opposite.op (tuple D n))).hom
  change v (∏ i : Fin n, coordinate D i ≫ w) = ∏ i : Fin n, coordinate D i ≫ w ≫ m
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact Category.assoc (coordinate D i) w m
private theorem eval_sum {D V : Over S} (w : D ⟶ B.group.X) {n : ℕ} (z : V ⟶ tuple D n) :
    z ≫ sumMap B w n = ∏ i : Fin n, (z ≫ coordinate D i) ≫ w := by
  change z ≫ (∏ i : Fin n, coordinate D i ≫ w) = _
  rw [Submission.Lib.HeckeCuspDisk.comp_prod_points]
  simp only [Category.assoc]
/-- Connectedness of the finite étale pullback of an ordered Abel sum descends
to the pullback of its one-coordinate curve map. -/
theorem connected_of_sum [IsAlgClosed k] {C : Over S} [ConnectedSpace C.left]
    (a : C ⟶ A.group.X) (m : B.group.X ⟶ A.group.X) [IsMonHom m]
    [Etale m.left] [IsFinite m.left] (c : Pt C) (ha : c ≫ a = 1) (n : ℕ)
    (hs : ConnectedSpace (T (sumMap A a n) m).left) : ConnectedSpace (T a m).left := by
  classical
  have hp (D : Over S) (g : D ⟶ A.group.X) : Etale (pr g m).left ∧ IsFinite (pr g m).left := by
    have h := ((IsPullback.of_hasPullback g m).map (Over.forget _)).flip
    exact ⟨MorphismProperty.of_isPullback (P := @Etale) h (inferInstanceAs (Etale m.left)),
      MorphismProperty.of_isPullback (P := @IsFinite) h (inferInstanceAs (IsFinite m.left))⟩
  obtain ⟨het, hfin⟩ := hp C a
  let o := origin a m c ha
  let x := point o
  have hcl := component_clopen (pr a m).left x
  let V : (T a m).left.Opens := ⟨connectedComponent x, hcl.2⟩
  let D : Over (S (k := k)) := Over.mk (V.ι ≫ (T a m).hom)
  let j : D ⟶ T a m := Over.homMk V.ι
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion V.ι)
  have : IsClosedImmersion j.left := IsClosedImmersion.of_isPreimmersion _ (by
    change IsClosed (Set.range V.ι)
    rw [Scheme.Opens.range_ι]
    exact hcl.1)
  let l := j ≫ pr a m
  let w := j ≫ val a m
  have : Etale l.left := inferInstanceAs (Etale (j.left ≫ (pr a m).left))
  have : IsFinite l.left := inferInstanceAs (IsFinite (j.left ≫ (pr a m).left))
  let q := sumMap A a n
  let f := tupleMap l n
  let z := sumMap B w n
  have hw : w ≫ m = l ≫ a := by simp only [w, l, Category.assoc, val, pr, pullback.condition]
  let t : tuple D n ⟶ T q m := pullback.lift f z (by rw [sum_post, hw, ← tupleMap_sum])
  have ht : t.left ≫ (pr q m).left = f.left := congrArg Over.Hom.left (pullback.lift_fst _ _ _)
  obtain ⟨het', hfin'⟩ := hp _ q
  have : Etale (t.left ≫ (pr q m).left) := ht ▸ map_power_property (@Etale) l inferInstance n
  have : IsFinite (t.left ≫ (pr q m).left) := ht ▸ map_power_property (@IsFinite) l inferInstance n
  have := Etale.of_comp t.left (pr q m).left
  have := IsFinite.of_comp t.left (pr q m).left
  have hne : Nonempty D.left := ⟨⟨x, mem_connectedComponent⟩⟩
  have hDs : Surjective D.hom := ⟨fun y ↦ ⟨hne.some, Subsingleton.elim _ _⟩⟩
  have : Nonempty (tuple D n).left := ⟨((tuple_property D (@Surjective) hDs n).1 (closedPoint k)).choose⟩
  have : Surjective t.left := ⟨Set.range_eq_univ.mp (IsClopen.eq_univ
    ⟨t.left.isClosedMap.isClosed_range, t.left.isOpenMap.isOpen_range⟩ (Set.range_nonempty _))⟩
  apply connected_of_all_sheets a m c ha
  intro u hu
  let cN : Pt (tuple C n) := Pi.lift (fun _ ↦ c)
  have hcN : cN ≫ q = 1 := by
    rw [show q = _ from rfl, eval_sum]
    simp [cN, coordinate, ha]
  let s : Pt (T q m) := pullback.lift cN u (hcN.trans hu.symm)
  obtain ⟨y, hy⟩ := Submission.Lib.AbelianTorsionPoints.lift_geometric_points_of_surjective t (𝟙 S) s
  have hyl : y ≫ f = cN := by
    simpa only [Category.assoc, t, s, pullback.lift_fst] using congrArg (· ≫ pr q m) hy
  have hyz : y ≫ z = u := by
    simpa only [Category.assoc, t, s, pullback.lift_snd] using congrArg (· ≫ val q m) hy
  rw [← hyz, show z = _ from rfl, eval_sum]
  apply Submonoid.prod_mem
  intro i _
  let d := y ≫ coordinate D i
  have hd : d ≫ l = c := by
    simpa only [d, cN, f, tupleMap, coordinate, Category.assoc, Pi.map_π, limit.lift_π, Fan.mk_π_app] using
      congrArg (· ≫ coordinate C i) hyl
  have hm : (d ≫ w) ≫ m = 1 := by rw [Category.assoc, hw, ← Category.assoc, hd, ha]
  refine ⟨hm, ?_⟩
  have eq : d ≫ j = sheet a m c ha (d ≫ w) hm := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, sheet, pullback.lift_fst] using hd
    · simp [sheet, w]
  rw [← eq]
  exact (point d).property
/-- A proper Stein ordered sum has connected pullback along any finite
étale isogeny whose source is an abelian variety. -/
theorem connected_of_stein_sum [IsAlgClosed k] {C : Over S} [ConnectedSpace C.left]
    (a : C ⟶ A.group.X) (m : B.group.X ⟶ A.group.X) [IsMonHom m]
    [Etale m.left] [IsFinite m.left] (c : Pt C) (ha : c ≫ a = 1) (n : ℕ)
    [IsProper (sumMap A a n).left] (hs : IsoOnSections (sumMap A a n).left) :
    ConnectedSpace (T a m).left := by
  apply connected_of_sum a m c ha n
  let q := sumMap A a n
  have := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme B
  have := GeometricallyIntegral.isIntegral_of_subsingleton B.group.X.hom
  have sq : IsPullback (pr q m).left (val q m).left q.left m.left :=
    (IsPullback.of_hasPullback q m).map (Over.forget _)
  have h := hs.of_isPullback sq
  have : IsIso ((val q m).left.appTop) := h ⊤
  let e := asIso ((val q m).left.appTop)
  have : IsDomain Γ((T q m).left, ⊤) := e.symm.commRingCatIsoToRingEquiv.toMulEquiv.isDomain _
  have := preconnected_of_globalSections_domain (T q m).left
  let cN : Pt (tuple C n) := Pi.lift (fun _ ↦ c)
  have hq : cN ≫ q = 1 := by rw [show q = _ from rfl, eval_sum]; simp [cN, coordinate, ha]
  exact { toNonempty := ⟨point (origin q m cN hq)⟩ }
end
end CoverSheets
end Submission.Obl.Mazur__hecke_translate_unramified_stalk
