-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/PeripheralTwist.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.PeripheralDisk
import Submission.Obl.Piccirillo__realizeTorusWindingPL

/-! Realize the compressing longitude by a finite piecewise affine twist of
the entire standard square tube. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Metric Function LeanEval.KnotTheory
open Submission.Lib.PolyhedralTorus Submission.Lib.PolyhedralPairs
open Submission.Lib.SolidTorusSlopes (Angle Torus squareParam slope boundaryPoint)
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary

private theorem character_value (a b : ℤ) (z : Circle × Circle) :
    Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.character a b z = z.1 ^ a * z.2 ^ b := rfl

private def multiples (k : ℤ) : C(Angle,Angle) := ⟨fun x => k • x,by fun_prop⟩

private theorem angle_degree (f : C(Angle,Angle)) : ∃ k : ℤ, (multiples k).Homotopic f := by
  let q : Angle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let F := (q : C(Angle,Circle)).comp (f.comp (q.symm : C(Circle,Angle)))
  let s : C(Angle,Circle × Circle) := (q : C(Angle,Circle)).prodMk (.const Angle 1)
  obtain ⟨k,b,h⟩ := exists_character_homotopic (F.comp ContinuousMap.fst)
  have H := (ContinuousMap.Homotopic.refl (q.symm : C(Circle,Angle))).comp (h.comp (.refl s))
  have left : (q.symm : C(Circle,Angle)).comp ((character k b).comp s) = multiples k := by
    ext x : 1
    apply q.injective
    change q (q.symm (character k b (q x,1))) = q (k • x)
    rw [q.apply_symm_apply]
    simp [character_value,q,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_zsmul]
  have right : (q.symm : C(Circle,Angle)).comp ((F.comp ContinuousMap.fst).comp s) = f := by
    ext x : 1
    change q.symm (q (f (q.symm (q x)))) = f x
    rw [q.symm_apply_apply,q.symm_apply_apply]
  exact ⟨k,left ▸ right ▸ H⟩

private def parallel (b : Angle) : C(Angle,Torus) :=
  (ContinuousMap.id Angle).prodMk (.const _ b)

private theorem graph_slope (f : C(Angle,Angle)) (b : Angle) :
    ∃ k : ℤ, ((slope 1 1 k).comp (parallel b)).Homotopic ((ContinuousMap.id Angle).prodMk f) := by
  let offset : C(Angle,Angle) := ⟨fun x => f x - b, f.continuous.sub continuous_const⟩
  let shift : C(Angle,Angle) := ⟨fun x => x + b, continuous_id.add continuous_const⟩
  obtain ⟨k,hk⟩ := angle_degree offset
  have H := (ContinuousMap.Homotopic.refl (ContinuousMap.id Angle)).prodMk
    ((ContinuousMap.Homotopic.refl shift).comp hk)
  have hL : (ContinuousMap.id Angle).prodMk (shift.comp (multiples k)) =
      (slope 1 1 k).comp (parallel b) := by
    ext x : 1
    change (x,k • x + b) = (((1 : ℤˣ) : ℤ) • x, k • x + ((1 : ℤˣ) : ℤ) • b)
    simp
  have hR : shift.comp offset = f := by
    ext x : 1
    exact sub_add_cancel _ _
  exact ⟨k,hL ▸ hR ▸ H⟩

/-- The vertical direction keeps the horizontal square at radius two throughout
the collar. Its two ends are parallel squares at heights zero and one. -/
def verticalNormal : Square := ⟨(0,1), by norm_num [mem_sphere_zero_iff_norm,Prod.norm_def]⟩

/-- The upper horizontal square of the model tube. -/
def modelParallel (z : Square) : tube := rimPoint (z,verticalNormal)

private theorem carries_chart_mark {D : Set R3} (e : Chart D) (x : tube) :
    x.val ∈ core ↔ (e.param x).val ∈ e.mark := by
  constructor
  · exact fun hx => ⟨x.val,hx,rfl⟩
  · rintro ⟨w,hw,he⟩
    have wt : w ∈ tube := (show depth w = 0 from hw).le.trans zero_le_one
    exact e.coord.injOn (e.definedOn wt) (e.definedOn x.property) he ▸ hw

/-- A finite piecewise affine parametrization of the tube takes the parallel
in any chosen normal direction to a compressible boundary curve. -/
theorem polyhedral_compressing_direction {D U : Set R3} (e : Chart D) (bdir : Square)
    (ha : e.HasAffineFormulas) (he : e.carrier ⊆ U) (d : C(Disk,R3))
    (hu : range d ⊆ U) (hd : Injective d)
    (hm : range (fun z : Square => d (includeSquare z)) = e.mark) :
    ∃ (c : tube ≃ₜ e.carrier) (γ : C(Square, ↥(U \ interior e.carrier)))
      (y : ↥(U \ interior e.carrier)),
      HasAffineFormulas c tube ∧ (∀ x : tube, x.val ∈ core ↔ (c x).val ∈ e.mark) ∧
      (∀ x : tube, x.val ∈ frontier tube ↔ (c x).val ∈ frontier e.carrier) ∧
      (∀ z, (γ z).val = (c (rimPoint (z,bdir))).val) ∧ γ.Homotopic (.const _ y) := by
  classical
  obtain ⟨μ,y,hy⟩ := compressing_longitude e d he hu hd hm
  let q := squareParam.prodCongr squareParam
  let read : C(Square,Angle) := squareParam.symm
  let put : C(Angle,Square) := squareParam
  let f := read.comp (μ.comp put)
  let b := squareParam.symm bdir
  obtain ⟨k,hk⟩ := graph_slope f b
  obtain ⟨p,B,hact,hB,hcore,hp⟩ := Piccirillo.realizeTorusWindingPL 1 1 k
  let c := p.trans e.param
  let phys := (relativeRim e he).comp (q : C(Torus,Rim))
  let γ := (phys.comp ((B : C(Torus,Torus)).comp (parallel b))).comp read
  have H := ((ContinuousMap.Homotopic.refl phys).comp ((hB.comp (.refl (parallel b))).trans hk)).comp
    (ContinuousMap.Homotopic.refl read)
  have H' : (phys.comp ((ContinuousMap.id Angle).prodMk f)).comp read =
      (relativeRim e he).comp ((ContinuousMap.id Square).prodMk μ) := by
    ext z : 1
    apply congrArg (relativeRim e he)
    change (squareParam (squareParam.symm z),
      squareParam (squareParam.symm (μ (squareParam (squareParam.symm z))))) = _
    rw [squareParam.apply_symm_apply,squareParam.apply_symm_apply]
    rfl
  refine ⟨c,γ,y,?_,fun x => (hcore x).trans (carries_chart_mark e (p x)),?_,?_,(H' ▸ H).trans hy⟩
  · obtain ⟨A,hA⟩ := hp
    obtain ⟨F,hF⟩ := ha.1
    let op (s : (R3 →ᵃ[ℝ] R3) × (R3 →ᵃ[ℝ] R3)) := s.2.comp s.1
    refine ⟨(A ×ˢ F).image op,fun x hx => ?_⟩
    obtain ⟨L,hL,h₁⟩ := hA x hx
    obtain ⟨M,hM,h₂⟩ := hF (p x) (p x).property
    exact ⟨_,Finset.mem_image_of_mem op (Finset.mk_mem_product hL hM),h₂.trans (congrArg M h₁)⟩
  · intro x
    have him : e.coord.IsImage tube e.carrier := fun {_} hx => e.coord.injOn.mem_image_iff e.definedOn hx
    exact (frontier_iff p x).trans (him.frontier (e.definedOn (p x).property)).symm
  · intro z
    let t := (squareParam.symm z,b)
    have ht : boundaryPoint t = rimPoint (z,bdir) := by
      rw [boundaryPoint_rimPoint]
      change rimPoint (squareParam (squareParam.symm z),squareParam (squareParam.symm bdir)) = _
      rw [squareParam.apply_symm_apply,squareParam.apply_symm_apply]
    change (e.param (rimPoint (q (B t)))).val = (e.param (p (rimPoint (z,bdir)))).val
    rw [← ht,hact,boundaryPoint_rimPoint]
    rfl

/-- A finite piecewise affine parametrization of the whole tube carries its
vertical collar from the marked polygon to a compressible polygonal parallel
on its boundary. The nullhomotopy stays inside the prescribed set. -/
theorem polyhedral_compressing_parallel {D U : Set R3} (e : Chart D)
    (ha : e.HasAffineFormulas) (he : e.carrier ⊆ U) (d : C(Disk,R3))
    (hu : range d ⊆ U) (hd : Injective d)
    (hm : range (fun z : Square => d (includeSquare z)) = e.mark) :
    ∃ (c : tube ≃ₜ e.carrier) (γ : C(Square, ↥(U \ interior e.carrier)))
      (y : ↥(U \ interior e.carrier)),
      HasAffineFormulas c tube ∧ (∀ x : tube, x.val ∈ core ↔ (c x).val ∈ e.mark) ∧
      (∀ x : tube, x.val ∈ frontier tube ↔ (c x).val ∈ frontier e.carrier) ∧
      (∀ z, (γ z).val = (c (modelParallel z)).val) ∧ γ.Homotopic (.const _ y) :=
  polyhedral_compressing_direction e verticalNormal ha he d hu hd hm

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
