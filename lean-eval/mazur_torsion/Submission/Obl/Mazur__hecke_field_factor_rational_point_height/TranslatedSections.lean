import Submission.Obl.Mazur__hecke_field_factor_rational_point_height.GenericTranslations
import Submission.Obl.Mazur__hecke_field_factor_rational_point_height.RatioSystems
namespace Submission.Obl.Mazur__hecke_field_factor_rational_point_height.TranslatedSections
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Submission.Lib.CurvePicard Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient
open Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open Mazur__pointed_curve_smooth_abel_sum
open LinearSystems SectionExpansion SectionEvaluation GenericTranslations
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable (A : AbelianScheme baseQ) {I : Type} {f : I → A.group.X.left.functionField}
local notation "G" => A.group.X
local notation "F" => A.group.X.left.functionField
abbrev projection := (snd G (parameter A)).left
abbrev productFrame (e : Frames A.group.X.left) :=
  pullFrames (plus A).left e * pullFrames (minus A).left e
private theorem double_square {B : Type*} [CommGroup B] {a b x y : B}
    (h : a*b = (x*y)^2) : (a*a)*(b*b) = ((x*x)*(y*y))^2 := by
  rw [mul_mul_mul_comm a a b b,h]
  simp only [pow_two]
  ac_rfl
theorem square_product (L : Picard.Group A.group.X.left) (h : System.SquareLaw A L) :
    System.SquareLaw A (L * L) := by
  unfold System.SquareLaw at *
  simp only [map_mul]
  exact double_square (B := Picard.Group (G ⊗ G).left) h
theorem product_class (e : Frames A.group.X.left)
    (h : System.SquareLaw A (QuotientGroup.mk e)) :
    (QuotientGroup.mk (productFrame A e) : Picard.Group _) = QuotientGroup.mk (pullFrames (first A).left (e*e)) := by
  let L : Picard.Group A.group.X.left := QuotientGroup.mk e
  let u := lift (first A) (second A)
  have h₁ : u ≫ fst G G = first A := lift_fst ..
  have h₂ : u ≫ snd G G = second A := lift_snd ..
  have H := congrArg (Picard.pull u.left) h
  change Picard.pull u.left (Picard.pull (fst G G * snd G G).left L *
      Picard.pull (fst G G / snd G G).left L) = Picard.pull u.left
      ((Picard.pull (fst G G).left L * Picard.pull (snd G G).left L)^2) at H
  simp only [map_mul,map_pow,← Picard.pull_comp_apply,← Over.comp_left,comp_mul,GrpObj.comp_div,h₁,h₂] at H
  have : Subsingleton (parameter A).left := inferInstanceAs (Subsingleton (Spec (.of (F : Type))))
  have hz : Picard.pull (second A).left L = 1 := by
    change Picard.pull ((projection A) ≫ (fieldInclusion G).left) L = _
    rw [Picard.pull_comp_apply,Picard.eq_one_of_subsingleton (Picard.pull (fieldInclusion G).left L),map_one]
  change Picard.pull (plus A).left L * Picard.pull (minus A).left L = Picard.pull (first A).left (L*L)
  rw [map_mul]
  simpa only [hz,_root_.mul_one (Picard.pull (first A).left L),pow_two] using H
structure Coefficients (e : Frames A.group.X.left) (I : Type) where
  J : I → Type
  finite (i : I) : Fintype (J i)
  scalar (i : I) : J i → F
  sections (i : I) : J i → Global e
attribute [scoped instance] Coefficients.finite
variable {A} {e : Frames A.group.X.left} {e' : Frames (family A).left}
def Coefficients.value (d : Coefficients A e I) {K : Type} [Field K]
    (P : Spec (.of K) ⟶ (family A).left) (i : I) : K :=
  ∑ j, Spec.preimage (P ≫ projection A) (d.scalar i j) * evalPoint (d.sections i j) (P ≫ (first A).left)
def Coefficients.Represents (d : Coefficients A e I) (w : I → Global e') : Prop :=
  ∀ {K : Type} [Field K] (P : Spec (.of K) ⟶ (family A).left), ∃ u : Kˣ,
    ∀ i, d.value P i = evalPoint (w i) P * u.val
private theorem exists_change {X : Scheme} {v v' : Frames X}
    (h : (QuotientGroup.mk v : Picard.Group X) = QuotientGroup.mk v') :
    ∃ c, ChangeOn v v' c ⊤ := by
  obtain ⟨c,hc⟩ := QuotientGroup.eq_iff_div_mem.mp h
  refine ⟨c⁻¹,fun x ↦ ?_⟩
  convert hc x.val using 1
  change v.val x.val * c⁻¹ / v'.val x.val = (v.val x.val / v'.val x.val) / c
  exact _root_.mul_right_comm (v.val x.val) c⁻¹ (v'.val x.val)⁻¹
theorem expand (w : I → Global e') (he : (QuotientGroup.mk e' : Picard.Group _) =
    QuotientGroup.mk (pullFrames (first A).left e)) :
    ∃ d : Coefficients A e I, d.Represents w := by
  classical
  let p := (first A).left
  let q := projection A
  let e₁ := pullFrames p e
  let := functionAlgebra G
  have H : IsPullback p q A.group.X.hom (baseMap ℚ F) := IsPullback.of_hasPullback _ _
  obtain ⟨c,ht⟩ := exists_change he
  let z (i : I) : Global e₁ := ⟨(w i).val * unitValues ⊤ c,ht.mem (w i)⟩
  have := A.proper
  have : CompactSpace A.group.X.left := QuasiCompact.compactSpace_of_compactSpace A.group.X.hom
  have : Module.Free ℚ F := Module.Free.of_divisionRing ..
  let b := Module.Free.chooseBasis ℚ F
  let := sectionScalars q e₁ ⊤
  choose J s hs using fun i ↦ SectionExpansion.expand H e b (z i)
  let d : Coefficients A e I := ⟨fun i ↦ ↥(J i),fun _ ↦ inferInstance,
    fun _ j ↦ b j.val,fun i j ↦ s i j.val⟩
  refine ⟨d,fun {K} _ P ↦ ?_⟩
  let u := Units.map (Scheme.stalkClosedPointTo P).hom.toMonoidHom (c (P (IsLocalRing.closedPoint K)))
  refine ⟨u,fun i ↦ ?_⟩
  have hv := congrArg (evalAdd P) (hs i)
  rw [map_sum] at hv
  change ∑ j ∈ J i, evalPoint (b j • globalPull p (s i j)) P = evalPoint (z i) P at hv
  simp_rw [eval_smul q,eval_pull] at hv
  change (∑ j : J i, _) = _
  rw [← Finset.sum_attach (J i) (fun j ↦ Spec.preimage (P ≫ q) (b j) * evalPoint (s i j) (P ≫ p))] at hv
  exact hv.trans ((Scheme.stalkClosedPointTo P).hom.map_mul _ _)
variable (r : Ratios f)
def entry : Option I → Global r.frame
  | none => r.denominator
  | some i => r.numerator i
def translated (i : Option I) : Global (productFrame A r.frame) :=
  System.mulSection (globalPull (plus A).left (entry r i)) (globalPull (minus A).left r.denominator)
theorem eval_translated {K : Type} [Field K] (P : Spec (.of K) ⟶ (family A).left) (i : Option I) :
    evalPoint (translated r i) P = evalPoint (entry r i) (P ≫ (plus A).left) *
      evalPoint r.denominator (P ≫ (minus A).left) := by
  change (Scheme.stalkClosedPointTo P).hom (_ * _) = _
  rw [map_mul,← eval_pull,← eval_pull r.denominator]
end
end Submission.Obl.Mazur__hecke_field_factor_rational_point_height.TranslatedSections
