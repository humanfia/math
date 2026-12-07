-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/MarkedFraming.lean.
import Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.Characters
import Submission.Obl.Piccirillo__concordanceOfTorusHomotopy.CyclicLift

/-! The two winding numbers of a punctured open tube, computed using its
meridian circle and the marked core. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally

open Set Function Topology Metric
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary
open Submission.Obl.Piccirillo__concordanceOfTorusHomotopy.CyclicLift
  (direction direction_eq continuousAt_direction direction_exp)

abbrev TubeTorus := Circle × Circle
abbrev PuncturedTube := {p : Circle × ℂ // p.2 ≠ 0}
abbrev TubeCylinder := ℝ × TubeTorus

private def pairNonzero : (Circle × ↥({0}ᶜ : Set ℂ)) ≃ₜ PuncturedTube where
  toFun p := ⟨(p.1,p.2.val),p.2.property⟩
  invFun p := (p.val.1,⟨p.val.2,p.property⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_invFun := continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.subtype_mk _)

/-- Normal polar coordinates, with unit complex circles in both torus coordinates. -/
def polarTube : TubeCylinder ≃ₜ PuncturedTube :=
  let polar := ((Homeomorph.refl Circle).prodCongr Real.expOrderIso.toHomeomorph).trans
    (homeomorphUnitSphereProd ℂ).symm
  (((Homeomorph.prodComm ℝ TubeTorus).trans (Homeomorph.prodAssoc Circle Circle ℝ)).trans
    ((Homeomorph.refl Circle).prodCongr polar)).trans pairNonzero

theorem polarTube_val (p : TubeCylinder) :
    (polarTube p).val = (p.2.1,Real.exp p.1 • (p.2.2 : ℂ)) := by
  exact Prod.ext rfl (homeomorphUnitSphereProd_symm_apply_coe ℂ _)

theorem polarTube_norm (p : TubeCylinder) : ‖(polarTube p).val.2‖ = Real.exp p.1 := by
  rw [polarTube_val]
  simp

theorem polarTube_direction (p : TubeCylinder) : direction (polarTube p).val.2 = p.2.2 := by
  apply Circle.ext
  rw [direction_eq (polarTube p).property,polarTube_norm,polarTube_val]
  change (Real.exp p.1 : ℂ) * (p.2.2 : ℂ) / (Real.exp p.1 : ℂ) = (p.2.2 : ℂ)
  field_simp [Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)]

private theorem offAxis (h : Circle × ℂ ≃ₜ Circle × ℂ) (axis : ∀ a, h (a,0) = (a,0))
    (x : Circle × ℂ) : x.2 ≠ 0 ↔ (h x).2 ≠ 0 := by
  apply not_congr
  constructor
  · intro e
    rw [show x = (x.1,0) from Prod.ext rfl e,axis]
  · intro e
    have ey : h x = ((h x).1,0) := Prod.ext rfl e
    have hx : x = ((h x).1,0) := h.injective (ey.trans (axis _).symm)
    exact congrArg Prod.snd hx

/-- The action away from the core in log-radius and angular coordinates. -/
def cylinderOfMarked (h : Circle × ℂ ≃ₜ Circle × ℂ) (axis : ∀ a, h (a,0) = (a,0)) :
    TubeCylinder ≃ₜ TubeCylinder :=
  (polarTube.trans (h.subtype (offAxis h axis))).trans polarTube.symm

theorem cylinderOfMarked_val (h : Circle × ℂ ≃ₜ Circle × ℂ) (axis : ∀ a, h (a,0) = (a,0))
    (p : TubeCylinder) :
    (polarTube (cylinderOfMarked h axis p)).val = h (polarTube p).val := by
  change (polarTube (polarTube.symm _)).val = _
  rw [polarTube.apply_symm_apply]
  rfl

private def levelZero : C(TubeTorus,TubeCylinder) := (ContinuousMap.const _ 0).prodMk (.id _)

def torusAction (f : TubeCylinder ≃ₜ TubeCylinder) : C(TubeTorus,TubeTorus) :=
  ContinuousMap.snd.comp ((f : C(TubeCylinder,TubeCylinder)).comp levelZero)

private theorem section_homotopy :
    (levelZero.comp ContinuousMap.snd).Homotopic (ContinuousMap.id TubeCylinder) := by
  refine ⟨{ toFun := fun q => ((q.1 : ℝ)*q.2.1,q.2.2)
            continuous_toFun := by fun_prop
            map_zero_left := fun p => ?_
            map_one_left := fun p => ?_ }⟩ <;> simp [levelZero]

private theorem torusAction_inverse (f : TubeCylinder ≃ₜ TubeCylinder) :
    ((torusAction f).comp (torusAction f.symm)).Homotopic (.id _) := by
  let g : C(TubeTorus,TubeCylinder) := (f.symm : C(TubeCylinder,TubeCylinder)).comp levelZero
  have e := ((ContinuousMap.Homotopic.refl
    (ContinuousMap.snd.comp (f : C(TubeCylinder,TubeCylinder)))).comp section_homotopy).comp
    (.refl g)
  have he : ((ContinuousMap.snd.comp (f : C(TubeCylinder,TubeCylinder))).comp
      (ContinuousMap.id TubeCylinder)).comp g = ContinuousMap.id TubeTorus := by
    ext1 p
    exact congrArg Prod.snd (f.apply_symm_apply (levelZero p))
  rw [he] at e
  exact e

private theorem first_marked (h : Circle × ℂ ≃ₜ Circle × ℂ) (axis : ∀ a, h (a,0) = (a,0)) :
    (character 1 0).Homotopic (ContinuousMap.fst.comp (torusAction (cylinderOfMarked h axis))) := by
  refine ⟨{ toFun := fun q => (h (q.2.1,(q.1 : ℝ) • (q.2.2 : ℂ))).1
            continuous_toFun := by fun_prop
            map_zero_left := fun p => ?_
            map_one_left := fun p => ?_ }⟩
  · simp [axis,character]
  · have e := congrArg Prod.fst (cylinderOfMarked_val h axis (levelZero p))
    simp only [polarTube_val] at e
    change (h (p.1,(1 : unitInterval).val • (p.2 : ℂ))).1 = _
    simpa [levelZero,torusAction] using e.symm

/-- The longitude row of a marked chart is the identity, and its meridian
coefficient is a unit. The integral twist is allowed to depend on the chart. -/
theorem marked_winding (h : Circle × ℂ ≃ₜ Circle × ℂ) (axis : ∀ a, h (a,0) = (a,0)) :
    ∃ (k : ℤ) (d : ℤˣ), (linearMap 1 0 k d).Homotopic (torusAction (cylinderOfMarked h axis)) := by
  let f := cylinderOfMarked h axis
  have hi (a : Circle) : h.symm (a,0) = (a,0) := h.symm_apply_eq.mpr (axis a).symm
  have inv : f.symm = cylinderOfMarked h.symm hi := by
    apply Homeomorph.ext
    intro x
    apply polarTube.injective
    apply Subtype.ext
    rw [cylinderOfMarked_val]
    apply h.injective
    rw [h.apply_symm_apply,← cylinderOfMarked_val h axis]
    change (polarTube (f (f.symm x))).val = _
    rw [f.apply_symm_apply]
  obtain ⟨k,d,hd⟩ := exists_character_homotopic (ContinuousMap.snd.comp (torusAction f))
  obtain ⟨l,j,hj⟩ := exists_character_homotopic (ContinuousMap.snd.comp (torusAction f.symm))
  have hf : (linearMap 1 0 k d).Homotopic (torusAction f) := (first_marked h axis).prodMk hd
  have h₁ : (character 1 0).Homotopic (ContinuousMap.fst.comp (torusAction f.symm)) :=
    inv ▸ first_marked h.symm hi
  have hg : (linearMap 1 0 l j).Homotopic (torusAction f.symm) := h₁.prodMk hj
  have can := (hf.comp hg).trans (torusAction_inverse f)
  rw [linearMap_comp] at can
  have h₂ := (ContinuousMap.Homotopic.refl ContinuousMap.snd).comp can
  have e : (ContinuousMap.snd : C(TubeTorus,Circle)).comp (.id _) = character 0 1 := by
    ext1 x
    simp [character]
  rw [e] at h₂
  obtain ⟨_,hj'⟩ := character_homotopic_injective h₂
  simp only [zero_mul,zero_add] at hj'
  exact ⟨k,Units.mkOfMulEqOne d j ((mul_comm j d) ▸ hj'),hf⟩

private def normalTwist (k : ℤ) : Circle × ℂ ≃ₜ Circle × ℂ where
  toFun x := (x.1,(↑(x.1 ^ k) : ℂ) * x.2)
  invFun x := (x.1,(↑((x.1 ^ k)⁻¹) : ℂ) * x.2)
  left_inv x := by rcases x with ⟨a,z⟩; simp [zpow_ne_zero _ a.coe_ne_zero]
  right_inv x := by rcases x with ⟨a,z⟩; simp [zpow_ne_zero _ a.coe_ne_zero]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def normalConjugation : Circle × ℂ ≃ₜ Circle × ℂ :=
  (Homeomorph.refl Circle).prodCongr Complex.conjLIE.toHomeomorph

/-- The radius-preserving change of model with angular action
`(a,m) ↦ (a,a^k*m^d)`. -/
def normalFrame (k : ℤ) (d : ℤˣ) : Circle × ℂ ≃ₜ Circle × ℂ :=
  (if d = 1 then Homeomorph.refl _ else normalConjugation).trans (normalTwist k)

theorem normalFrame_axis (k : ℤ) (d : ℤˣ) (a : Circle) : normalFrame k d (a,0) = (a,0) := by
  rcases Int.units_eq_one_or d with rfl | rfl <;> simp [normalFrame,normalConjugation,normalTwist]

theorem normalFrame_norm (k : ℤ) (d : ℤˣ) (p : Circle × ℂ) :
    ‖(normalFrame k d p).2‖ = ‖p.2‖ := by
  rcases Int.units_eq_one_or d with rfl | rfl <;> simp [normalFrame,normalConjugation,normalTwist]

private theorem normalFrame_polar (k : ℤ) (d : ℤˣ) (p : TubeCylinder) :
    normalFrame k d (polarTube p).val = (polarTube (p.1,linearMap 1 0 k d p.2)).val := by
  rw [polarTube_val,polarTube_val]
  rcases Int.units_eq_one_or d with rfl | rfl
  · apply Prod.ext
    · simp [linearMap,character,normalFrame,normalTwist]
    · simp [normalFrame,normalTwist,linearMap,character,Algebra.smul_def,mul_left_comm]
  · apply Prod.ext
    · simp [linearMap,character,normalFrame,normalTwist,normalConjugation]
    · simp [normalFrame,normalTwist,normalConjugation,linearMap,character,Algebra.smul_def,
        ← Circle.coe_inv_eq_conj,-Complex.ofReal_exp,mul_left_comm]

private theorem cylindrical_angle_log (F B G : TubeCylinder ≃ₜ TubeCylinder) (L : C(TubeTorus,TubeTorus))
    (wind : L.Homotopic (torusAction F)) (bform : ∀ p : TubeCylinder, B p = (p.1,L p.2))
    (gform : ∀ p, G p = F (B.symm p)) :
    ∃ a : C(TubeCylinder,ℝ), ∀ p : TubeCylinder, (G p).2.2 = p.2.2 * Circle.exp (a p) := by
  let q : C(TubeCylinder,TubeTorus) := ContinuousMap.snd
  have ht : (L.comp q).Homotopic (q.comp (F : C(TubeCylinder,TubeCylinder))) :=
    (wind.comp (.refl q)).trans ((ContinuousMap.Homotopic.refl
      (q.comp (F : C(TubeCylinder,TubeCylinder)))).comp section_homotopy)
  have hc := ht.comp (ContinuousMap.Homotopic.refl (B.symm : C(TubeCylinder,TubeCylinder)))
  have e₁ : (L.comp q).comp (B.symm : C(TubeCylinder,TubeCylinder)) = q := by
    ext1 p
    exact (congrArg Prod.snd (bform (B.symm p))).symm.trans (congrArg Prod.snd (B.apply_symm_apply p))
  have e₂ : (q.comp (F : C(TubeCylinder,TubeCylinder))).comp (B.symm : C(TubeCylinder,TubeCylinder)) =
      q.comp (G : C(TubeCylinder,TubeCylinder)) := by
    ext1 p
    exact congrArg Prod.snd (gform p).symm
  rw [e₁,e₂] at hc
  obtain ⟨J⟩ := ((ContinuousMap.Homotopic.refl ContinuousMap.snd).comp hc)
  let m : C(TubeCylinder,Circle) := ⟨fun p => (G p).2.2 / p.2.2,G.continuous.snd.snd.div' continuous_snd.snd⟩
  have hm : (ContinuousMap.const _ 1).Homotopic m := by
    refine ⟨{ toFun := fun v => J v / v.2.2.2
              continuous_toFun := by fun_prop
              map_zero_left := fun p => ?_
              map_one_left := fun p => ?_ }⟩
    · rw [J.apply_zero]
      exact div_self' _
    · rw [J.apply_one]
      rfl
  obtain ⟨a,ha⟩ := exists_log_of_nullhomotopic m hm
  refine ⟨a,fun p => ?_⟩
  rw [ha]
  change (G p).2.2 = p.2.2 * ((G p).2.2 / p.2.2)
  simp [div_eq_mul_inv]

/-- After changing the normal framing, the angular displacement from the
original meridian has a continuous real logarithm over the entire cylinder. -/
theorem normalize_marked_angle (h : Circle × ℂ ≃ₜ Circle × ℂ) (axis : ∀ a, h (a,0) = (a,0)) :
    ∃ (k : ℤ) (d : ℤˣ) (logAngle : C(TubeCylinder,ℝ)),
      let g := (normalFrame k d).symm.trans h
      ∃ fixed : ∀ a, g (a,0) = (a,0), ∀ p : TubeCylinder,
        (cylinderOfMarked g fixed p).2.2 = p.2.2 * Circle.exp (logAngle p) := by
  obtain ⟨k,d,wind⟩ := marked_winding h axis
  let b := normalFrame k d
  let g := b.symm.trans h
  have bf := normalFrame_axis k d
  have fixed (a : Circle) : g (a,0) = (a,0) := by
    change h (b.symm (a,0)) = _
    rw [b.symm_apply_eq.mpr (bf a).symm,axis]
  let F := cylinderOfMarked h axis
  let B := cylinderOfMarked b bf
  let G := cylinderOfMarked g fixed
  have bform (p : TubeCylinder) : B p = (p.1,linearMap 1 0 k d p.2) := by
    apply polarTube.injective
    apply Subtype.ext
    exact (cylinderOfMarked_val ..).trans (normalFrame_polar k d p)
  have gform (p : TubeCylinder) : G p = F (B.symm p) := by
    apply polarTube.injective
    apply Subtype.ext
    rw [show (polarTube (G p)).val = g (polarTube p).val from cylinderOfMarked_val ..,
      show (polarTube (F (B.symm p))).val = h (polarTube (B.symm p)).val from cylinderOfMarked_val ..]
    apply congrArg h
    apply b.injective
    change b (b.symm (polarTube p).val) = b (polarTube (B.symm p)).val
    rw [b.apply_symm_apply,← cylinderOfMarked_val b bf]
    change _ = (polarTube (B (B.symm p))).val
    rw [B.apply_symm_apply]
  obtain ⟨a,ha⟩ := cylindrical_angle_log F B G (linearMap 1 0 k d) wind bform gform
  exact ⟨k,d,a,fixed,ha⟩

end Submission.Obl.Piccirillo__matchProductTubesLocally
