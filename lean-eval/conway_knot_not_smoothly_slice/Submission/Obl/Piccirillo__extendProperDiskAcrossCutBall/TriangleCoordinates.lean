-- From this LOT tree, o157/x0400 at aaf2016, Submission/Obl/Piccirillo__extendProperDiskAcrossCutBall/TriangleCoordinates.lean.
-- Adapted from o150, session x0355, commit 4210663, Submission/Obl/Piccirillo__straightenTriangleRelativeToRim/TriangleCoordinates.lean.
import Submission.Obl.Piccirillo__collarTriangulatedRegion.OpenDisk

open Set Function LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion (Plane Coordinates)

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall

/-- The fixed domain triangle in horizontal coordinates. -/
def unitTriangle : Set Plane := {w | 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w.1 + w.2 ≤ 1}

def triangleVertex : Fin 3 → Plane := ![0,(1,0),(0,1)]

private theorem barycentric_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : Fin 3 → E) (w : Plane) (hw : w ∈ unitTriangle) :
    (1-w.1-w.2) • b 0 + w.1 • b 1 + w.2 • b 2 ∈ convexHull ℝ (range b) := by
  let k : Fin 3 → ℝ := ![1-w.1-w.2,w.1,w.2]
  have hk (i : Fin 3) (_ : i ∈ (Finset.univ : Finset (Fin 3))) : 0 ≤ k i := by
    fin_cases i
    · change 0 ≤ 1-w.1-w.2
      linarith [hw.2.2]
    · exact hw.1
    · exact hw.2.1
  have sum : ∑ i, k i = 1 := by simp [k,Fin.sum_univ_three]; ring
  simpa [Finset.centerMass_eq_of_sum_1 _ _ sum,Fin.sum_univ_three,k] using
    (Finset.univ.centerMass_mem_convexHull hk (sum.symm ▸ zero_lt_one) (fun i _ => mem_range_self i) :
      Finset.univ.centerMass k b ∈ convexHull ℝ (range b))

theorem unitTriangle_hull : unitTriangle = convexHull ℝ (range triangleVertex) := by
  apply Subset.antisymm
  · rintro ⟨x,y⟩ h
    simpa [triangleVertex,Prod.smul_mk,Prod.mk_add_mk] using barycentric_mem triangleVertex (x,y) h
  · have conv : Convex ℝ unitTriangle := by
      intro p hp q hq a b ha hb hab
      change 0 ≤ a*p.1+b*q.1 ∧ 0 ≤ a*p.2+b*q.2 ∧ a*p.1+b*q.1+(a*p.2+b*q.2) ≤ 1
      refine ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1),
        add_nonneg (mul_nonneg ha hp.2.1) (mul_nonneg hb hq.2.1),?_⟩
      nlinarith [mul_le_mul_of_nonneg_left hp.2.2 ha,mul_le_mul_of_nonneg_left hq.2.2 hb]
    apply convexHull_min _ conv
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> norm_num [triangleVertex,unitTriangle]

/-- An ambient affine coordinate system taking the three horizontal standard
vertices to a specified nondegenerate triangle, in the indicated order. -/
theorem triangle_frame (p : Fin 3 → R3) (hi : AffineIndependent ℝ p) :
    ∃ a : Coordinates ≃ᵃ[ℝ] R3, ∀ i, a (triangleVertex i,0) = p i := by
  let L := (LinearMap.fst ℝ ℝ ℝ).smulRight (p 1 - p 0) + (LinearMap.snd ℝ ℝ ℝ).smulRight (p 2 - p 0)
  have iL : Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    let b : Fin 3 → ℝ := ![-(w.1+w.2),w.1,w.2]
    have hz : ∑ i, b i • p i = 0 := by
      rw [Fin.sum_univ_three]
      change -(w.1+w.2) • p 0 + w.1 • p 1 + w.2 • p 2 = 0
      change w.1 • (p 1-p 0) + w.2 • (p 2-p 0) = 0 at hw
      rw [← hw]
      module
    have zero := hi.eq_zero_of_sum_eq_zero (by simp [b,Fin.sum_univ_three]) hz
    exact Prod.ext (zero 1 (Finset.mem_univ _)) (zero 2 (Finset.mem_univ _))
  let l := LinearEquiv.ofInjective L iL
  obtain ⟨N,hN⟩ := L.range.exists_isCompl
  have hdim := Submodule.finrank_add_eq_of_isCompl hN
  rw [← l.finrank_eq] at hdim
  change Module.finrank ℝ (ℝ × ℝ) + Module.finrank ℝ N = Module.finrank ℝ R3 at hdim
  simp [R3,Module.finrank_prod] at hdim
  have dz : 1 = Module.finrank ℝ N := Nat.add_left_cancel (show 2+1 = 2+Module.finrank ℝ N from hdim.symm)
  let z := LinearEquiv.ofFinrankEq (R := ℝ) ℝ N (by simpa only [Module.finrank_self] using dz)
  let e := (l.prodCongr z).trans (L.range.prodEquivOfIsCompl N hN)
  let a := e.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ R3 (p 0))
  refine ⟨a,fun i => ?_⟩
  change p 0 + (L (triangleVertex i) + (z 0 : N).val) = _
  have eq : (z 0 : N).val = 0 := by rw [map_zero]; rfl
  rw [eq,add_zero]
  fin_cases i <;> simp [L,triangleVertex]

/-- The least of the three barycentric coordinates. -/
def depth (w : Plane) : ℝ := min w.1 (min w.2 (1-w.1-w.2))

theorem continuous_depth : Continuous depth :=
  continuous_fst.min (continuous_snd.min ((continuous_const.sub continuous_fst).sub continuous_snd))

private noncomputable def verts : Finset Plane := {0,(1,0),(0,1)}

private theorem verts_coe : (verts : Set Plane) = range triangleVertex := by
  ext x
  simp [verts,triangleVertex,Matrix.range_cons,or_comm,or_left_comm]

/-- On the standard triangle, vanishing of a barycentric coordinate describes precisely
the union of the three opposite edges. -/
private theorem standard_rim {w : Plane} (hw : w ∈ unitTriangle) :
    w ∈ (⋃ v ∈ verts, convexHull ℝ (verts.erase v : Set Plane)) ↔ ¬ 0 < depth w := by
  have face0 : convexHull ℝ (verts.erase 0 : Set Plane) = segment ℝ (1,0) (0,1) := by
    rw [← convexHull_pair]
    congr 1
    ext ⟨x,y⟩
    simp [verts,Prod.ext_iff]
  have face1 : convexHull ℝ (verts.erase (1,0) : Set Plane) = segment ℝ 0 (0,1) := by
    rw [← convexHull_pair]
    congr 1
    ext ⟨x,y⟩
    simp [verts,Prod.ext_iff]
    grind
  have face2 : convexHull ℝ (verts.erase (0,1) : Set Plane) = segment ℝ 0 (1,0) := by
    rw [← convexHull_pair]
    congr 1
    ext ⟨x,y⟩
    simp [verts,Prod.ext_iff]
    grind
  have edges : w ∈ (⋃ v ∈ verts, convexHull ℝ (verts.erase v : Set Plane)) ↔
      w ∈ segment ℝ (1,0) (0,1) ∨ w ∈ segment ℝ 0 (0,1) ∨ w ∈ segment ℝ 0 (1,0) := by
    simp [verts,← face0,← face1,← face2]
  rw [edges,depth,lt_min_iff,lt_min_iff]
  rcases w with ⟨x,y⟩
  change 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1 at hw
  constructor
  · rintro (⟨a,b,_,_,hs,he⟩ | ⟨a,b,_,_,hs,he⟩ | ⟨a,b,_,_,hs,he⟩) hh <;>
      simp [Prod.ext_iff] at he hh <;> grind
  · intro hh
    by_cases hx : x = 0
    · exact Or.inr (Or.inl ⟨1-y,y,by linarith,hw.2.1,by ring,by simp [hx]⟩)
    by_cases hy : y = 0
    · exact Or.inr (Or.inr ⟨1-x,x,by linarith,hw.1,by ring,by simp [hy]⟩)
    exact Or.inl ⟨x,y,hw.1,hw.2.1,by dsimp at hh; grind,by simp⟩

/-- Transport the filled triangle and its three erased-vertex faces in one affine chart. -/
theorem coordinates_for_triangle (s : Finset R3) (hc : s.card = 3)
    (hi : AffineIndependent ℝ ((↑) : s → R3)) :
    ∃ a : Coordinates ≃ᵃ[ℝ] R3,
      (fun w : Plane => a (w,0)) '' unitTriangle = convexHull ℝ (s : Set R3) ∧
      ∀ w ∈ unitTriangle, a (w,0) ∈ (⋃ v ∈ s, convexHull ℝ (s.erase v : Set R3)) ↔ ¬ 0 < depth w := by
  classical
  let e := (Finset.equivFinOfCardEq hc).symm
  let p (i : Fin 3) : R3 := e i
  obtain ⟨a,ha⟩ := triangle_frame p (hi.comp_embedding e.toEmbedding)
  let m := a.toAffineMap.comp ((AffineMap.id ℝ Plane).prod (AffineMap.const ℝ Plane (0:ℝ)))
  have inj : Injective m := fun x y eq => congrArg Prod.fst (a.injective eq)
  have sv : verts.image m = s := by
    apply Finset.coe_injective
    rw [Finset.coe_image,verts_coe,← Set.range_comp]
    have eq : m ∘ triangleVertex = p := funext ha
    rw [eq]
    exact (Set.range_comp _ _).trans (by simp [e])
  refine ⟨a,?_,?_⟩
  · change m '' unitTriangle = _
    rw [unitTriangle_hull,← verts_coe,m.image_convexHull,← Finset.coe_image,sv]
  intro w hw
  rw [← standard_rim hw,← sv]
  constructor
  · intro hx
    obtain ⟨_,hv,hm⟩ := mem_iUnion₂.mp hx
    obtain ⟨v,hv₀,rfl⟩ := Finset.mem_image.mp hv
    rw [← Finset.image_erase inj,Finset.coe_image,← m.image_convexHull] at hm
    exact mem_iUnion₂.mpr ⟨v,hv₀,inj.mem_set_image.mp hm⟩
  · intro hx
    obtain ⟨v,hv,hm⟩ := mem_iUnion₂.mp hx
    refine mem_iUnion₂.mpr ⟨m v,Finset.mem_image_of_mem _ hv,?_⟩
    rw [← Finset.image_erase inj,Finset.coe_image,← m.image_convexHull]
    exact mem_image_of_mem _ hm

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall
