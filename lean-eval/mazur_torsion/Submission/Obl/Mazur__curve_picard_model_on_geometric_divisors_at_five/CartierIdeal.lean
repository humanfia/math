import Submission.Lib.CurvePicardDiagonal.Generators
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.CartierIdeal
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Topology
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
variable {X Y : Scheme.{u}}
private theorem exists_unit_of_span_eq {A : Type*} [CommRing A] {a b : A}
    (ha : IsLeftRegular a) (h : Ideal.span {a} = Ideal.span {b}) :
    ∃ v : Aˣ, a * v.val = b := by
  obtain ⟨v,hv⟩ : a ∣ b := Ideal.mem_span_singleton.mp (h.symm ▸ Ideal.subset_span rfl)
  obtain ⟨w,hw⟩ : b ∣ a := Ideal.mem_span_singleton.mp (h ▸ Ideal.subset_span rfl)
  have hvw : v * w = 1 := ha (by dsimp only; rw [← mul_assoc, ← hv, ← hw, mul_one])
  exact ⟨⟨v,w,hvw,(mul_comm w v).trans hvw⟩, hv.symm⟩
private theorem regular_ratio {U V : X.Opens} (s : Γ(X,U)) (t : Γ(X,V))
    (c : Picard.Families X) {x : X} (hx : x ∈ U) (hx' : x ∈ V)
    (h : ∀ y (hy : y ∈ U) (hy' : y ∈ V),
      X.presheaf.germ U y hy s * (c y).val = X.presheaf.germ V y hy' t)
    (hr : ∀ y (hy : y ∈ U), IsLeftRegular (X.presheaf.germ U y hy s)) :
    c ∈ Picard.regularAt X x := by
  obtain ⟨W, hw, v, hv⟩ := exists_unitGerm (c x)
  let O := U ⊓ W
  let hs : O ≤ U := inf_le_left
  let hw' : O ≤ W := inf_le_right
  let b : Γ(X,O) := X.presheaf.map hs.hom.op s * (Picard.unitRes hw' v).val
  have hb (y : X) (hy : y ∈ O) : X.presheaf.germ O y hy b =
      X.presheaf.germ U y (hs hy) s * (Picard.unitGerm W y (hw' hy) v).val := by
    change (X.presheaf.germ O y hy).hom (_ * _) = _
    rw [map_mul, X.presheaf.germ_res_apply]
    exact congrArg (X.presheaf.germ U y (hs hy) s * ·)
      (congrArg Units.val (Picard.unitGerm_res hw' y hy v))
  have hO : x ∈ O := ⟨hx,hw⟩
  have e : X.presheaf.germ O x hO b = X.presheaf.germ V x hx' t := by
    rw [hb x hO,hv,h x hx hx']
  obtain ⟨P,hp,i,j,he⟩ := X.presheaf.germ_eq x hO hx' b t e
  refine ⟨P,hp,Picard.unitRes (i.le.trans hw') v, fun y hy => Units.ext ?_⟩
  rw [Picard.unitGerm_res]
  apply hr y (hs (i.le hy))
  dsimp only
  rw [h y (hs (i.le hy)) (j.le hy), ← hb y (i.le hy)]
  exact (X.presheaf.germ_ext P hy i j he).symm
/-- Local regular generators expressed in stalkwise trivializations of an ideal. -/
structure Presentation (X : Scheme.{u}) where
  generator (x : X) : X.presheaf.stalk x
  regular (x : X) : IsLeftRegular (generator x)
  U (x : X) : X.Opens
  mem (x : X) : x ∈ U x
  sectionAt (x : X) : Γ(X,U x)
  frame (x : X) : Picard.Families X
  equation (x y : X) (hy : y ∈ U x) :
    generator y * (frame x y).val = X.presheaf.germ (U x) y hy (sectionAt x)
namespace Presentation
variable (E : Presentation X)
theorem regular_germ (x y : X) (hy : y ∈ E.U x) :
    IsLeftRegular (X.presheaf.germ (E.U x) y hy (E.sectionAt x)) :=
  E.equation x y hy ▸ (E.regular y).mul (E.frame x y).isRegular.left
def frames : LocalEquations.equations (Picard.regularAt X) := by
  refine ⟨E.frame, fun x => ?_⟩
  filter_upwards [(E.U x).isOpen.mem_nhds (E.mem x)] with y hy
  refine regular_ratio (E.sectionAt x) (E.sectionAt y) _ hy (E.mem y) ?_ (E.regular_germ x)
  intro z hz hz'
  rw [← E.equation x z hz, ← E.equation y z hz', mul_assoc]
  congr 1
  exact congrArg Units.val (show E.frame x z * (E.frame y z / E.frame x z) = E.frame y z by simp)
def lineClass : Picard.Group X := QuotientGroup.mk E.frames
/-- The class depends only on the ideals in the stalks. -/
theorem lineClass_eq (F : Presentation X) (h : ∀ x : X,
    Ideal.span {E.generator x} = Ideal.span {F.generator x}) :
    E.lineClass = F.lineClass := by
  choose d hd using fun x => exists_unit_of_span_eq (E.regular x) (h x)
  apply QuotientGroup.eq_iff_div_mem.mpr
  refine ⟨d, fun x => ?_⟩
  change (E.frame x / F.frame x) / d ∈ Picard.regularAt X x
  refine regular_ratio (F.sectionAt x) (E.sectionAt x) _ (F.mem x) (E.mem x) ?_ (F.regular_germ x)
  intro y hy hy'
  rw [← F.equation x y hy, ← E.equation x y hy', ← hd y, mul_assoc, mul_assoc]
  congr 1
  exact congrArg Units.val (show d y * (F.frame x y * (E.frame x y / F.frame x y / d y)) = E.frame x y by
    simp [div_eq_mul_inv, mul_left_comm, mul_comm])
/-- Pull back an effective ideal along a morphism where its local equation
remains regular. -/
def pull (f : Y ⟶ X) (h : ∀ y, IsLeftRegular (f.stalkMap y (E.generator (f y)))) :
    Presentation Y where
  generator y := f.stalkMap y (E.generator (f y))
  regular := h
  U y := f ⁻¹ᵁ E.U (f y)
  mem y := E.mem (f y)
  sectionAt y := f.app _ (E.sectionAt (f y))
  frame y := Picard.pullFamilies f (E.frame (f y))
  equation y z hz := by
    change (f.stalkMap z).hom _ * (f.stalkMap z).hom _ = _
    rw [← map_mul, E.equation (f y) (f z) hz]
    exact f.germ_stalkMap_apply _ z hz _
theorem pull_lineClass (f : Y ⟶ X) (h : ∀ y, IsLeftRegular (f.stalkMap y (E.generator (f y)))) :
    (E.pull f h).lineClass = Picard.pull f E.lineClass := rfl
variable [IsIntegral X]
private def rationalGenerator (x : X) : X.functionFieldˣ :=
  Units.mk0 (algebraMap (X.presheaf.stalk x) X.functionField (E.generator x))
    (Scheme.algebraMap_functionField_ne_zero (E.regular x).ne_zero)
private theorem rational_frame (x : X) :
    E.rationalGenerator (genericPoint X) * Cartier.genericValue X (E.frame x) =
      E.rationalGenerator x * rationalUnit x (E.frame x x) := by
  let η := genericPoint X
  let hη : η ∈ E.U x := generic_of_eventually ((E.U x).isOpen.mem_nhds (E.mem x))
  have : Nonempty (E.U x) := ⟨_, E.mem x⟩
  have he (z : X) (hz : z ∈ E.U x) :
      (E.rationalGenerator z * rationalUnit z (E.frame x z)).val = X.germToFunctionField (E.U x) (E.sectionAt x) := by
    change algebraMap (X.presheaf.stalk z) X.functionField (E.generator z) *
        algebraMap (X.presheaf.stalk z) X.functionField (E.frame x z).val = _
    rw [← map_mul, E.equation x z hz, X.algebraMap_germ_eq_germToFunctionField hz]
  exact Units.ext ((he η hη).trans (he x (E.mem x)).symm)
/-- On a regular curve the class is the Weil class whose multiplicities
are the orders of the local generators. -/
theorem eq_divisorClass [IsLocallyNoetherian X] [NoetherianSpace X]
    (hd : ∀ p : CurveDivisors.Point X, IsDiscreteValuationRing (X.presheaf.stalk p.val))
    (D : CurveDivisors.Point X →₀ ℤ)
    (h : ∀ p : CurveDivisors.Point X,
      X.ord (algebraMap (X.presheaf.stalk p.val) X.functionField (E.generator p.val)) p.val = D p) :
    E.lineClass = CurveDivisors.lineClass hd (.ofAdd D) := by
  apply (Cartier.picardEquiv X).injective
  change QuotientGroup.mk (LocalEquations.pullEquations id continuous_id (Cartier.genericValue X) _ E.frames) =
    (Cartier.picardEquiv X) ((Cartier.picardEquiv X).symm _)
  rw [MulEquiv.apply_symm_apply, CurveDivisors.mk_eq_iff hd]
  refine ⟨(E.rationalGenerator (genericPoint X))⁻¹, fun p => ?_⟩
  have hf : X.ord (E.rationalGenerator (genericPoint X) * Cartier.genericValue X (E.frame p.val)).val p.val =
      X.ord (E.rationalGenerator p.val * rationalUnit p.val (E.frame p.val p.val)).val p.val :=
    congrArg (fun a : X.functionFieldˣ => X.ord a.val p.val) (E.rational_frame p.val)
  have ord_prod (a b : X.functionFieldˣ) : X.ord (a * b).val p.val = X.ord a.val p.val + X.ord b.val p.val :=
    Scheme.ord_mul a.ne_zero b.ne_zero
  rw [ord_prod, ord_prod] at hf
  have hu : X.ord (rationalUnit p.val (E.frame p.val p.val)).val p.val = 0 :=
    Scheme.ord_algebraMap_eq_zero_of_isUnit (E.frame p.val p.val).isUnit
  change X.ord (Cartier.genericValue X (E.frame p.val)).val p.val -
    X.ord _ p.val = X.ord (E.rationalGenerator (genericPoint X)).val⁻¹ p.val
  rw [CurveDivisors.ord_equationsOfDivisor, Scheme.ord_inv]
  change X.ord (Cartier.genericValue X (E.frame p.val)).val p.val - D p = _
  have hp : X.ord (E.rationalGenerator p.val).val p.val = D p := h p
  omega
end Presentation
/-- The stalk ideals of a Cartier ideal have regular principal generators. -/
def IsCartier (I : X.IdealSheafData) : Prop :=
  (∀ x, HasGeneratorAt I x) ∧ ∀ x, ∃ d : X.presheaf.stalk x,
    IsLeftRegular d ∧ stalkIdeal I x = Ideal.span {d}
variable (I : X.IdealSheafData) (hI : IsCartier I)
include hI in
private theorem exists_presentation : ∃ E : Presentation X, ∀ x,
    stalkIdeal I x = Ideal.span {E.generator x} := by
  classical
  choose U hU s hs using hI.1
  choose d hr hd using hI.2
  have associated (x y : X) (hy : y ∈ U x) :=
    exists_unit_of_span_eq (hr y) ((hd y).symm.trans (hs x y hy))
  let frame (x y : X) := if hy : y ∈ U x then (associated x y hy).choose else 1
  exact ⟨⟨d,hr,U,hU,s,frame,fun x y hy => by
    simpa only [frame, dite_eq_left hy] using (associated x y hy).choose_spec⟩,hd⟩
def presentation : Presentation X := (exists_presentation I hI).choose
theorem stalk_span (x : X) : stalkIdeal I x = Ideal.span {(presentation I hI).generator x} :=
  (exists_presentation I hI).choose_spec x
def lineClass : Picard.Group X := (presentation I hI).lineClass
theorem pull_lineClass (f : Y ⟶ X) (h : IsCartier (I.comap f)) :
    Picard.pull f (lineClass I hI) = lineClass (I.comap f) h := by
  let E := presentation I hI
  let F := presentation (I.comap f) h
  have he (y : Y) : Ideal.span {F.generator y} = Ideal.span {f.stalkMap y (E.generator (f y))} := by
    rw [← stalk_span, stalkIdeal_comap, stalk_span I hI (f y), Ideal.map_span, Set.image_singleton]
  have hr (y : Y) : IsLeftRegular (f.stalkMap y (E.generator (f y))) := by
    obtain ⟨v,hv⟩ := exists_unit_of_span_eq (F.regular y) (he y)
    exact hv ▸ (F.regular y).mul v.isRegular.left
  exact (E.pull_lineClass f hr).symm.trans ((E.pull f hr).lineClass_eq F fun y => (he y).symm)
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.CartierIdeal
