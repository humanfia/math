-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/SpatialPrism.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/SpatialPrism.lean.
-- Adapted from LOT o011, branch x0254, d94b553, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/SpatialPrism.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.TwoSheetPrism

/-! Physical cells on a polygonal double curve and their exact common faces. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function
open Piccirillo__collarTriangulatedRegion (Formulas)

noncomputable section

abbrev PrismCoordinates := (ℝ × ℝ) × ℝ

namespace EdgeFrame

def lastFace (F : EdgeFrame) (uv : ℝ × ℝ) : PrismCoordinates :=
  ((F.a*uv.1,F.b*uv.2),1+F.l*uv.1+F.m*uv.2)

/-- Every affine functional vanishing on the marked terminal plane is a
scalar multiple of its normalized height. -/
theorem affine_zero_last (F : EdgeFrame) (H : PrismCoordinates →ᵃ[ℝ] ℝ)
    (zero : ∀ uv, H (F.lastFace uv) = 0) (p : PrismCoordinates) :
    H p = (-H 0) * (F.terminalLevel p-1) := by
  let z : PrismCoordinates := ((0,0),1)
  have step (t : ℝ) (q : PrismCoordinates) : H (t • z + q) = t*H.linear z + H q := by
    simpa only [vadd_eq_add,map_smul,smul_eq_mul] using H.map_vadd q (t • z)
  have slope : H.linear z = -H 0 := by
    have e := step 1 0
    have hz : H z = 0 := by simpa [lastFace,z] using zero (0,0)
    rw [one_smul,add_zero,hz,one_mul] at e
    linarith
  let uv := (p.1.1/F.a,p.1.2/F.b)
  have reconstruct : (F.terminalLevel p-1) • z + F.lastFace uv = p := by
    ext <;> simp [lastFace,uv,z,terminalLevel] <;> field_simp [F.posA.ne',F.posB.ne']
    ring
  calc
    H p = H ((F.terminalLevel p-1) • z+F.lastFace uv) := congrArg H reconstruct.symm
    _ = _ := by rw [step,zero,slope,add_zero,mul_comm]

end EdgeFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure SpatialPrism (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  base : E
  axes : PrismCoordinates ≃L[ℝ] E
  frame : EdgeFrame

namespace SpatialPrism

variable (C D : SpatialPrism E)

def place : PrismCoordinates →ᵃ[ℝ] E :=
  AffineMap.const ℝ PrismCoordinates C.base + C.axes.toLinearEquiv.toAffineEquiv.toAffineMap

def height : E →ᵃ[ℝ] ℝ :=
  let L := (LinearMap.snd ℝ (ℝ × ℝ) ℝ).comp C.axes.symm.toLinearEquiv.toLinearMap
  L.toAffineMap - AffineMap.const ℝ E (L C.base)

theorem place_apply (p : PrismCoordinates) : C.place p = C.base + C.axes p := rfl

theorem height_place (p : PrismCoordinates) : C.height (C.place p) = p.2 := by
  change (C.axes.symm (C.base+C.axes p)).2 - (C.axes.symm C.base).2 = p.2
  rw [map_add,C.axes.symm_apply_apply]
  change (C.axes.symm C.base).2 + p.2 - (C.axes.symm C.base).2 = p.2
  ring

theorem place_injective : Injective C.place := fun _ _ eq => C.axes.injective (add_left_cancel eq)

def cell (ε : ℝ) (p : PrismCoordinates) : E := C.place (C.frame.prism ε p)

theorem continuous_cell : Continuous (fun p : ℝ × PrismCoordinates => C.cell p.1 p.2) :=
  C.place.continuous_of_finiteDimensional.comp C.frame.continuous_prism

theorem formulas_cell (ε : ℝ) : Formulas (C.cell ε) :=
  (Formulas.affine C.place).comp (C.frame.prism_formulas ε)

theorem cell_injective {ε : ℝ} (pos : 0 ≤ ε) (sm : (|C.frame.l|+|C.frame.m|)*ε < 1) :
    InjOn (C.cell ε) {p | 0 ≤ p.2} :=
  (C.place_injective.injOn (s := univ)).comp (C.frame.prism_injective pos sm) (mapsTo_univ _ _)

def start (uv : ℝ × ℝ) : E := C.place (uv,0)

def finish (uv : ℝ × ℝ) : E := C.place (C.frame.lastFace uv)

/-- Two consecutive prisms use exactly the same two labelled axes on their
common end plane. The preceding core approaches this plane from below. -/
structure Follows : Prop where
  face : ∀ uv, C.finish uv = D.start uv
  direction : D.height C.base < 0

theorem following_height (h : C.Follows D) (p : PrismCoordinates) :
    D.height (C.place p) = (-D.height C.base)*(C.frame.terminalLevel p-1) := by
  have eq := C.frame.affine_zero_last (D.height.comp C.place) (fun uv => by
    change D.height (C.finish uv) = 0
    rw [h.face uv]
    exact D.height_place (uv,0)) p
  simpa [place_apply] using eq

def inBox (ε : ℝ) (p : PrismCoordinates) : Prop :=
  p.2 ∈ Icc (0:ℝ) 1 ∧ |p.1.1| ≤ ε ∧ |p.1.2| ≤ ε

/-- Equality across adjoining product cells forces both points onto their
common labelled section, with equal transverse coordinates. -/
theorem adjacent_cells (glue : C.Follows D) {ε : ℝ} (pos : 0 ≤ ε)
    (endSmall : (|C.frame.l/C.frame.a|+|C.frame.m/C.frame.b|)*ε < 1)
    (startSmall : (|D.frame.l|+|D.frame.m|)*ε < 1)
    {p q : PrismCoordinates} (hp : inBox ε p) (hq : inBox ε q)
    (eq : C.cell ε p = D.cell ε q) : p.2 = 1 ∧ q.2 = 0 ∧ p.1 = q.1 := by
  have measured := congrArg D.height eq
  change D.height (C.place (C.frame.prism ε p)) = D.height (D.place (D.frame.prism ε q)) at measured
  rw [following_height C D glue,D.height_place] at measured
  have nonneg : 0 ≤ (D.frame.prism ε q).2 := by
    rcases eq_or_lt_of_le hq.1.1 with z | h
    · rcases q with ⟨⟨u,v⟩,s⟩
      change 0 = s at z
      subst s
      rw [D.frame.prism_start]
    · exact (D.frame.prism_after_start pos h startSmall _ _).le
  have tend : p.2 = 1 := by
    apply le_antisymm hp.1.2
    by_contra! less
    have neg := C.frame.prism_before_end pos ⟨hp.1.1,less⟩ hp.2.1 hp.2.2 endSmall
    exact (not_lt_of_ge nonneg) (measured ▸ mul_neg_of_pos_of_neg (neg_pos.mpr glue.direction) (sub_neg.mpr neg))
  rcases p with ⟨⟨u,v⟩,t⟩
  change t = 1 at tend
  subst t
  have edgeEq : D.start (u,v) = D.cell ε q := by
    change C.place (C.frame.prism ε ((u,v),1)) = D.cell ε q at eq
    rw [C.frame.prism_end hp.2.1 hp.2.2] at eq
    exact (glue.face (u,v)).symm.trans eq
  have start_mem : ((u,v),(0:ℝ)) ∈ {z : PrismCoordinates | 0 ≤ z.2} := by
    change (0:ℝ) ≤ 0
    exact le_rfl
  have both : ((u,v),0) = q := D.cell_injective pos startSmall start_mem hq.1.1 (by
    change D.place (D.frame.prism ε ((u,v),0)) = D.cell ε q
    rwa [D.frame.prism_start])
  have same_width : (u,v) = q.1 := congrArg Prod.fst both
  exact ⟨rfl,(congrArg Prod.snd both).symm,same_width⟩

end SpatialPrism
end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
