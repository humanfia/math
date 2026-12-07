import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard.FrameBaseChange
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard.NodeFrames
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard
open CommRing Polynomial
noncomputable section
variable {S T D S' T' D' : Type*} [CommRing S] [CommRing T] [CommRing D]
  [CommRing S'] [CommRing T'] [CommRing D']
  {f : S →+* D} {g : T →+* D} {f' : S' →+* D'} {g' : T' →+* D'}
  {l : S →+* S'} {r : T →+* T'} {d : D →+* D'}
  (hl : f'.comp l = d.comp f) (hr : g'.comp r = d.comp g)
/-- A map on the glued rings induced by compatible maps of both branches and the nodes. -/
def pairMap : gluedPair f g →+* gluedPair f' g' :=
  ((l.prodMap r).comp (gluedPair f g).subtype).codRestrict (gluedPair f' g') fun x ↦ by
    change f' (l x.val.1) = g' (r x.val.2)
    exact (RingHom.congr_fun hl _).trans ((congrArg d x.property).trans (RingHom.congr_fun hr _).symm)
/-- A framed line bundle pulls back to the frame with the image transition unit. -/
theorem transition_natural (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hf' : Function.Surjective f') (hg' : Function.Surjective g') (u : Dˣ) :
    Pic.mapRingHom (pairMap hl hr) (Submodule.unitsToPic _ _ (frameUnits f g hf hg u)) =
      Submodule.unitsToPic _ _ (frameUnits f' g' hf' hg' (Units.map d.toMonoidHom u)) := by
  let A := gluedPair f g
  let B := gluedPair f' g'
  let := (pairMap hl hr).toAlgebra
  let := (B.subtype.comp (pairMap hl hr)).toAlgebra
  have : IsScalarTower A B (S' × T') := .of_algebraMap_eq' rfl
  let m : S×T →ₐ[A] S'×T' := { l.prodMap r with commutes' := fun _ ↦ rfl }
  have carry (v : Dˣ) (x : S×T) (hx : x ∈ frameModule f g v) :
      m x ∈ frameModule f' g' (Units.map d.toMonoidHom v) := by
    change g' (r x.2) = d v.val * f' (l x.1)
    rw [show g' (r x.2) = d (g x.2) from RingHom.congr_fun hr _,
      show f' (l x.1) = d (f x.1) from RingHom.congr_fun hl _,hx,map_mul]
  apply frame_baseChange m (frameUnits f g hf hg u) (frameUnits f' g' hf' hg' _)
  · exact carry u
  · exact carry u⁻¹
/-- The relative gluing equivalence sends the coset of a transition to its
concrete invertible module. -/
theorem gluingPicardEquiv_mk (hf : Function.Surjective f) (hg : Function.Surjective g)
    (u : Dˣ) : (gluingPicardEquiv f g hf hg (QuotientGroup.mk u)).val =
    Submodule.unitsToPic _ _ (frameUnits f g hf hg u) := rfl
/-- Base change on the relative Picard group of a conductor square. -/
def relativePull (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hf' : Function.Surjective f') (hg' : Function.Surjective g') :
    relPic (gluedPair f g) (S × T) →* relPic (gluedPair f' g') (S' × T') :=
  ((Pic.mapRingHom (pairMap hl hr)).comp (relPic (gluedPair f g) (S × T)).subtype).codRestrict _ fun x ↦ by
    obtain ⟨q,rfl⟩ := (gluingPicardEquiv f g hf hg).surjective x
    induction q using QuotientGroup.induction_on with
    | H u =>
      change Pic.mapRingHom (pairMap hl hr) ((gluingPicardEquiv f g hf hg) (QuotientGroup.mk u)).val ∈ _
      rw [gluingPicardEquiv_mk,transition_natural hl hr hf hg hf' hg']
      exact (gluingPicardEquiv f' g' hf' hg' (QuotientGroup.mk _)).property
theorem relativePull_mk (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hf' : Function.Surjective f') (hg' : Function.Surjective g') (u : Dˣ) :
    relativePull hl hr hf hg hf' hg' ((gluingPicardEquiv f g hf hg) (QuotientGroup.mk u)) =
      (gluingPicardEquiv f' g' hf' hg') (QuotientGroup.mk (Units.map d.toMonoidHom u)) := by
  apply Subtype.ext
  exact transition_natural hl hr hf hg hf' hg' u
section Points
variable {A B ι : Type*} [CommRing A] [CommRing B]
/-- Base change on the family of node values. -/
def mapNodes (h : A →+* B) : (ι → A) →+* (ι → B) :=
  RingHom.pi fun i => h.comp (Pi.evalRingHom (fun _ : ι ↦ A) i)
theorem evaluation_square (h : A →+* B) (a : ι → A) :
    (nodeEvaluation (h ∘ a)).comp (mapRingHom h) = (mapNodes h).comp (nodeEvaluation a) := by
  apply RingHom.ext
  intro P
  funext i
  change ((P.map h).eval (h (a i))) = h (P.eval (a i))
  rw [eval_map,eval₂_at_apply]
theorem ratios_of_transition [IsReduced A] (a b : ι → A)
    (ha : Function.Surjective (nodeEvaluation a)) (hb : Function.Surjective (nodeEvaluation b))
    (o : ι) (u : (ι → A)ˣ) :
    reducedGluingTorus a b ha hb o (gluingPicardEquiv _ _ ha hb (QuotientGroup.mk u)) =
      frameRatios o u := by
  simp only [reducedGluingTorus,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]
  rfl
/-- The torus coordinates of a family commute with every map between reduced
coefficient algebras, using actual extension of scalars on Picard classes. -/
theorem torus_natural [IsReduced A] [IsReduced B] (h : A →+* B) (a b : ι → A)
    (ha : Function.Surjective (nodeEvaluation a)) (hb : Function.Surjective (nodeEvaluation b))
    (ha' : Function.Surjective (nodeEvaluation (h ∘ a))) (hb' : Function.Surjective (nodeEvaluation (h ∘ b)))
    (o : ι) (x : relPic (gluedPair (nodeEvaluation a) (nodeEvaluation b)) (A[X] × A[X])) :
    reducedGluingTorus _ _ ha' hb' o
      (relativePull (evaluation_square h a) (evaluation_square h b) ha hb ha' hb' x) =
      fun i ↦ Units.map h.toMonoidHom (reducedGluingTorus a b ha hb o x i) := by
  obtain ⟨q,rfl⟩ := (gluingPicardEquiv _ _ ha hb).surjective x
  induction q using QuotientGroup.induction_on with
  | H u =>
    rw [relativePull_mk,ratios_of_transition,ratios_of_transition]
    funext i
    change unitAt i.val _ / unitAt o _ = Units.map h.toMonoidHom (unitAt i.val u / unitAt o u)
    rw [_root_.map_div]
    rfl
end Points
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard
