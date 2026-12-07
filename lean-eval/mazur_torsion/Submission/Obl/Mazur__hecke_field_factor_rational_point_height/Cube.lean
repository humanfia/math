import Submission.Obl.Mazur__hecke_field_factor_rational_point_height.CurveEuler
import Submission.Lib.AbelianRigidity
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.Reduced
import Submission.Obl.Mazur__pointed_curve_smooth_abel_sum.Powers
namespace Submission.Obl.Mazur__hecke_field_factor_rational_point_height.Cube
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open Submission.Lib.CurvePicard Submission.Lib.PointedAlbanese
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open FrameSections HilbertChart
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
variable (k : Type u) [Field k]
structure Variety where
  X : Over (Spec (.of k))
  point : 𝟙_ _ ⟶ X
  proper : IsProper X.hom
  smooth : Smooth X.hom
  integral : GeometricallyIntegral X.hom
variable {k}
abbrev Variety.const (V : Variety k) (T : Over (Spec (.of k))) := toUnit T ≫ V.point
abbrev Variety.prod (V W : Variety k) : Variety k := by
  let X := V.X ⊗ W.X
  have := V.proper
  have := W.proper
  have := V.smooth
  have := W.smooth
  have := V.integral
  have := W.integral
  have sm : Smooth X.hom := by rw [show X = _ from rfl, Over.tensorObj_hom]; infer_instance
  have pr : IsProper X.hom := by rw [show X = _ from rfl, Over.tensorObj_hom]; infer_instance
  have : GeometricallyIrreducible X.hom := by
    change GeometricallyIrreducible (V.X ⊗ W.X).hom
    rw [Over.tensorObj_hom]
    exact GeometricallyIrreducible.comp _ _
  have := Mazur__abelian_hom_connected_finite_factor.geometricallyReduced_of_smooth X.hom
  exact ⟨X,lift V.point W.point,pr,sm,GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _⟩
theorem prod_integral (V W : Variety k) : IsIntegral (V.X ⊗ W.X).left :=
  letI := (V.prod W).integral
  GeometricallyIntegral.isIntegral_of_subsingleton (V.prod W).X.hom
/-- A family of Picard classes on triples, natural under pullback and
trivial on the three faces through the specified points. -/
structure Family (X Y Z : Variety k) where
  val {T : Over (Spec (.of k))} : (T ⟶ X.X) → (T ⟶ Y.X) → (T ⟶ Z.X) → Picard.Group T.left
  pull {T U : Over (Spec (.of k))} (v : U ⟶ T) (x : T ⟶ X.X) (y : T ⟶ Y.X) (z : T ⟶ Z.X) :
    Picard.pull v.left (val x y z) = val (v ≫ x) (v ≫ y) (v ≫ z)
  face₁ {T : Over (Spec (.of k))} (y : T ⟶ Y.X) (z : T ⟶ Z.X) : val (X.const T) y z = 1
  face₂ {T : Over (Spec (.of k))} (x : T ⟶ X.X) (z : T ⟶ Z.X) : val x (Y.const T) z = 1
  face₃ {T : Over (Spec (.of k))} (x : T ⟶ X.X) (y : T ⟶ Y.X) : val x y (Z.const T) = 1
def Property (X : Variety k) : Prop := ∀ (Y Z : Variety k) (L : Family X Y Z)
  {T : Over (Spec (.of k))} (x : T ⟶ X.X) (y : T ⟶ Y.X) (z : T ⟶ Z.X), L.val x y z = 1
/-- Rigidity for the representing Jacobian gives the cube theorem on
the curve times two arbitrary pointed smooth proper geometrically integral varieties. -/
theorem curve (X : Variety k) [SmoothOfRelativeDimension 1 X.X.hom]
    (P : PencilCover X.X.hom) (J : AbelianScheme (Spec (.of k)))
    (e : letI := X.proper; letI := X.integral
         yonedaGrp.obj J.group ≅ RelativePicard.functor X.point) : Property X := by
  let := X.proper
  let := X.integral
  intro Y Z L T x y z
  let B := Y.X ⊗ Z.X
  let π := fst X.X B
  let q := snd X.X B
  let prY := fst Y.X Z.X
  let prZ := snd Y.X Z.X
  let D := L.val π (q ≫ prY) (q ≫ prZ)
  have hrest {S : Over (Spec (.of k))} (j : S ⟶ B) :
      Picard.pull (X.X ◁ j).left D = L.val (fst X.X S)
        (snd X.X S ≫ j ≫ prY) (snd X.X S ≫ j ≫ prZ) := by
    simp only [D, L.pull,π,q,whiskerLeft_fst,whiskerLeft_snd_assoc]
  have hm : Picard.pull (RelativePicard.mark X.point B).left D = 1 := by
    simp only [D,L.pull,RelativePicard.mark,π,q,lift_fst,lift_snd_assoc]
    exact L.face₁ _ _
  let b : affineTest k k ⟶ B := lift (Y.const _) (Z.const _)
  have hb : Picard.pull (X.X ◁ b).left D = 1 := by
    rw [hrest]
    simpa only [b,prY,lift_fst, Variety.const,comp_toUnit_assoc] using
      L.face₂ (fst X.X (affineTest k k)) (snd X.X (affineTest k k) ≫ b ≫ prZ)
  have : IsIntegral B.left := prod_integral Y Z
  let d : RelativePicard.classes X.point B := ⟨D,CurveEuler.relative_of_trivial_fiber P X.point D hm b hb⟩
  let f : B ⟶ J.group.X := (e.inv.app (op B)) d
  have test {S : Over (Spec (.of k))} (j : S ⟶ B) (h : Picard.pull (X.X ◁ j).left D = 1) :
      j ≫ f = 1 := by
    have hn := congr($(e.inv.naturality j.op) d)
    have hd : (RelativePicard.functor X.point).map j.op d = 1 := Subtype.ext h
    change (e.inv.app (op S)) ((RelativePicard.functor X.point).map j.op d) = j ≫ f at hn
    rw [← hn,hd,map_one]
  have := J.proper
  have : J.group.X.left.IsSeparated := by
    rw [Scheme.isSeparated_iff,← terminal.comp_from J.group.X.hom]
    infer_instance
  have := Z.proper
  have := Z.integral
  have f₁ : (Y.point ▷ Z.X) ≫ f = 1 := by
    apply test
    rw [hrest]
    have hy : (Y.point ▷ Z.X) ≫ prY = Y.const _ := by
      change _ ≫ fst _ _ = _
      rw [whiskerRight_fst]
      rfl
    rw [hy, Variety.const,comp_toUnit_assoc]
    exact L.face₂ _ _
  have f₂ : lift (𝟙 Y.X) (Z.const _) ≫ f = 1 := by
    apply test
    rw [hrest,show lift (𝟙 Y.X) (Z.const _) ≫ prZ = Z.const _ from lift_snd ..,
      Variety.const,comp_toUnit_assoc]
    exact L.face₃ _ _
  have hf : f = 1 := Submission.Lib.AbelianRigidity.rigidity_on_product Y.point Z.point
    η[J.group.X] f f₁ f₂
  have hd : D = 1 := by
    have h : (e.hom.app (op B)) f = d := congr($(e.inv_hom_id_app (op B)) d)
    rw [hf,map_one] at h
    exact congrArg Subtype.val h.symm
  let a := lift x (lift y z)
  have h := L.pull a π (q ≫ prY) (q ≫ prZ)
  change Picard.pull a.left D = _ at h
  rw [hd,map_one] at h
  have ax : a ≫ π = x := lift_fst .. 
  have ayz : a ≫ q = lift y z := lift_snd ..
  have ay : lift y z ≫ prY = y := lift_fst ..
  have az : lift y z ≫ prZ = z := lift_snd ..
  rwa [ax,← Category.assoc a q prY,← Category.assoc a q prZ,ayz,ay,az,eq_comm] at h
theorem prod (X Y : Variety k) (hX : Property X) (hY : Property Y) : Property (X.prod Y) := by
  intro Z W L T xy z w
  have hz {S : Over (Spec (.of k))} (a : S ⟶ Y.X) (b : S ⟶ Z.X) (c : S ⟶ W.X) :
      L.val (lift (X.const S) a) b c = 1 := by
    apply hY Z W (L := {
      val := fun y z w ↦ L.val (lift (X.const _) y) z w
      pull := fun v y z w ↦ by rw [L.pull,comp_lift,Variety.const,comp_toUnit_assoc]
      face₁ := fun {S} z w ↦ by
        have eq : lift (X.const S) (Y.const S) = (X.prod Y).const S := by
          change _ = toUnit _ ≫ lift X.point Y.point
          rw [comp_lift]
        rw [eq]
        exact L.face₁ z w
      face₂ := fun y w ↦ L.face₂ _ _
      face₃ := fun y z ↦ L.face₃ _ _ }) a b c
  let D : Family X (Y.prod Z) W := {
    val := fun x yz w ↦ L.val (lift x (yz ≫ fst Y.X Z.X)) (yz ≫ snd Y.X Z.X) w
    pull := fun v x yz w ↦ by simp only [L.pull,comp_lift,Category.assoc]
    face₁ := fun yz w ↦ hz (yz ≫ fst _ _) _ _
    face₂ := fun x w ↦ by
      change L.val _ ((toUnit _ ≫ lift Y.point Z.point) ≫ snd _ _) w = 1
      simp only [Category.assoc,lift_snd]
      exact L.face₂ _ _
    face₃ := fun x yz ↦ L.face₃ _ _ }
  have h := hX (Y.prod Z) W D (xy ≫ fst X.X Y.X) (lift (xy ≫ snd X.X Y.X) z) w
  change L.val (lift _ (_ ≫ fst Y.X Z.X)) (_ ≫ snd Y.X Z.X) w = 1 at h
  rwa [lift_fst,lift_snd,← comp_lift, lift_fst_snd, Category.comp_id] at h
def Family.mapFirst {X Y Z U : Variety k} (F : Family X Y Z) (i : U.X ⟶ X.X)
    (hi : U.point ≫ i = X.point) : Family U Y Z where
  val a b c := F.val (a ≫ i) b c
  pull v a b c := by rw [F.pull,Category.assoc]
  face₁ b c := by rw [Variety.const,Category.assoc,hi]; exact F.face₁ _ _
  face₂ _ _ := F.face₂ _ _
  face₃ _ _ := F.face₃ _ _
theorem of_retract {X U : Variety k} (hU : Property U)
    (i : U.X ⟶ X.X) (hi : U.point ≫ i = X.point) (s : X.X ⟶ U.X) (hs : s ≫ i = 𝟙 _) :
    Property X := by
  intro Y Z F T a b c
  have h := hU Y Z (F.mapFirst i hi) (a ≫ s) b c
  change F.val ((a ≫ s) ≫ i) b c = 1 at h
  rwa [Category.assoc,hs,Category.comp_id] at h
open Mazur__pointed_curve_smooth_abel_sum
abbrev Variety.power (X : Variety k) (n : ℕ) : Variety k := by
  have := X.smooth
  have := X.proper
  have := X.integral
  have := smooth_power X.X n
  have := geometricallyIrreducible_power X.X n
  have := Mazur__abelian_hom_connected_finite_factor.geometricallyReduced_of_smooth (Power X.X n).hom
  exact ⟨Power X.X n, Pi.lift (fun _ ↦ X.point), proper_power X.X n, inferInstance,
    GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _⟩
theorem power (X : Variety k) (hX : Property X) (n : ℕ) : Property (X.power n) := by
  induction n with
  | zero =>
    intro Y Z L T a b c
    have ha : a = (X.power 0).const T := by apply Pi.hom_ext; intro j; exact j.elim0
    rw [ha,L.face₁]
  | succ n ih =>
    let e := powerSucc X.X n
    apply of_retract (prod X (X.power n) hX ih) e.inv _ e.hom e.hom_inv_id
    apply Pi.hom_ext
    intro i
    change lift X.point (Pi.lift fun _ ↦ X.point) ≫ e.inv ≫ Pi.π _ i = _
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [e,powerSucc]
end
end Submission.Obl.Mazur__hecke_field_factor_rational_point_height.Cube
