-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/ChordOrientation.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/ChordOrientation.lean.
-- Adapted from LOT o011, branch x0328, 712cc4e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/ChordOrientation.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.TriangleSegments
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.IntersectionOrientation

/-! Orienting actual triangle intersections by the two oriented sheet normals. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets

open Set Function LeanEval.KnotTheory Matrix
open scoped Matrix

noncomputable section

abbrev Vec := Fin 3 → ℝ
abbrev physicalCoordinates : R3 ≃ₗ[ℝ] Vec := (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv

def orientedNormal (p : Fin 3 → R3) : Vec :=
  (physicalCoordinates (p 1) - physicalCoordinates (p 0)) ⨯₃
    (physicalCoordinates (p 2) - physicalCoordinates (p 0))

def orientedSide (p : Fin 3 → R3) (i : Fin 3) : Vec :=
  physicalCoordinates (p (i+2)) - physicalCoordinates (p (i+1))

def oppositeRay (p : Fin 3 → R3) (i : Fin 3) : Vec :=
  physicalCoordinates (p i) - physicalCoordinates (p (i+1))

theorem side_cross_ray (p : Fin 3 → R3) (i : Fin 3) :
    orientedSide p i ⨯₃ oppositeRay p i = orientedNormal p := by
  fin_cases i <;> ext k <;> fin_cases k <;>
    simp [orientedSide,oppositeRay,orientedNormal,cross_apply] <;> ring

theorem GeneralPosition.small_family {A B J : Type*} [Fintype A] [Fintype B] [Fintype J]
    {p : A → R3} {q : B → R3} (gen : GeneralPosition p q)
    (e : J ↪ A ⊕ B) (c : Fintype.card J ≤ 4) :
    AffineIndependent ℝ (fun k => Sum.elim p q (e k)) := by
  classical
  let S := Finset.univ.map e
  let f : J ↪ S := ⟨fun j => ⟨e j,Finset.mem_map.mpr ⟨j,Finset.mem_univ j,rfl⟩⟩,
    fun a b eq => e.injective (congrArg Subtype.val eq)⟩
  exact (gen S (by simpa [S] using c)).comp_embedding f

private theorem det_nonzero {P : Fin 4 → Vec} (hi : AffineIndependent ℝ P) :
    (P 1 - P 0) ⬝ᵥ ((P 2 - P 0) ⨯₃ (P 3 - P 0)) ≠ 0 := by
  let rest (k : Fin 3) : {j : Fin 4 // j ≠ 0} := ⟨k.succ,Fin.succ_ne_zero _⟩
  have inj : Injective rest := fun a b h => Fin.succ_injective _ (congrArg Subtype.val h)
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![P 1-P 0,P 2-P 0,P 3-P 0]
  have rows := ((affineIndependent_iff_linearIndependent_vsub ℝ P 0).mp hi).comp rest inj
  have eq : M.row = (fun i : {j : Fin 4 // j ≠ 0} => (P i.val -ᵥ P 0 : Vec)) ∘ rest := by
    funext i
    fin_cases i <;> rfl
  have indep : LinearIndependent ℝ M.row := eq ▸ rows
  rw [triple_product_eq_det]
  exact (M.isUnit_iff_isUnit_det.mp (linearIndependent_row_iff_isUnit.mp indep)).ne_zero

/-- No vertex of one sheet belongs to the plane of the other. -/
theorem vertex_off_plane {p q : Fin 3 → R3} (gen : GeneralPosition p q) (i : Fin 3) :
    (physicalCoordinates (p i) - physicalCoordinates (q 0)) ⬝ᵥ orientedNormal q ≠ 0 := by
  let e : Fin 4 ↪ Fin 3 ⊕ Fin 3 := ⟨![.inr 0,.inl i,.inr 1,.inr 2],by
    intro a b eq
    fin_cases a <;> fin_cases b <;> simp_all⟩
  let X (j : Fin 4) := Sum.elim p q (e j)
  have hi := (gen.small_family e (by decide)).map' physicalCoordinates.toAffineEquiv.toAffineMap
    physicalCoordinates.injective
  exact det_nonzero (P := fun j => physicalCoordinates (X j)) hi

private theorem diff_coefficients (p : Fin 3 → R3) (i : Fin 3) {w v : Fin 3 → ℝ}
    (sw : ∑ k, w k = 1) (sv : ∑ k, v k = 1) :
    physicalCoordinates (∑ k, v k • p k) - physicalCoordinates (∑ k, w k • p k) =
      (v (i+2) - w (i+2)) • orientedSide p i + (v i-w i) • oppositeRay p i := by
  have zero : v 0 - w 0 = -(v 1 - w 1) - (v 2 - w 2) := by
    simp only [Fin.sum_univ_three] at sw sv
    linarith
  have sub : physicalCoordinates (∑ k, v k • p k) - physicalCoordinates (∑ k, w k • p k) =
      ∑ k, (v k - w k) • physicalCoordinates (p k) := by
    simp only [map_sum,map_smul,sub_smul,Finset.sum_sub_distrib]
  rw [sub]
  fin_cases i <;> simp [Fin.sum_univ_three,orientedSide,oppositeRay,zero] <;> module

private theorem edge_shift (p : Fin 3 → R3) (i : Fin 3) (w : Fin 3 → ℝ) (sw : ∑ k, w k = 1)
    (zero : w i = 0) :
    physicalCoordinates (∑ k, w k • p k) - physicalCoordinates (p (i+1)) =
      w (i+2) • orientedSide p i := by
  let u : Fin 3 → ℝ := fun k => if k = i+1 then 1 else 0
  have su : ∑ k, u k = 1 := by simp [u]
  have h := diff_coefficients p i su sw
  have sum : ∑ k, u k • p k = p (i+1) := by simp [u,ite_smul]
  have adj : i ≠ i+1 ∧ i+2 ≠ i+1 := by fin_cases i <;> decide
  simpa [sum,u,adj.1,adj.2,zero] using h

private theorem on_plane (q : Fin 3 → R3) (v : Fin 3 → ℝ) (sv : ∑ k, v k = 1) :
    (physicalCoordinates (∑ k, v k • q k) - physicalCoordinates (q 0)) ⬝ᵥ orientedNormal q = 0 := by
  let u : Fin 3 → ℝ := ![1,0,0]
  have su : ∑ k, u k = 1 := by simp [u,Fin.sum_univ_three]
  have h := diff_coefficients q 2 su sv
  have dir : physicalCoordinates (∑ k, v k • q k) - physicalCoordinates (q 0) =
      v 1 • (physicalCoordinates (q 1)-physicalCoordinates (q 0)) +
        v 2 • (physicalCoordinates (q 2)-physicalCoordinates (q 0)) := by
    simpa [u,orientedSide,oppositeRay,Fin.sum_univ_three] using h
  rw [dir,add_dotProduct,smul_dotProduct,smul_dotProduct]
  simp only [orientedNormal,dot_self_cross,dot_cross_self,smul_zero,zero_add]

def chordSign (p q : Fin 3 → R3) (x y : R3) : ℝ :=
  (physicalCoordinates y - physicalCoordinates x) ⬝ᵥ (orientedNormal p ⨯₃ orientedNormal q)

/-- If the chord leaves the edge of the first oriented triangle opposite
vertex `i`, its orientation is given by the crossing of that edge through
the second triangle's plane. All quantities use the actual vertex positions. -/
theorem chord_sign_left {p q : Fin 3 → R3} (gen : GeneralPosition p q)
    {w v : (Fin 3 ⊕ Fin 3) → ℝ} (hw : w ∈ meetingWeights p q) (hv : v ∈ meetingWeights p q)
    (i : Fin 3) (zero : w (.inl i) = 0) (enters : 0 < v (.inl i)) :
    let x := positionRow Sum.inl p w
    let y := positionRow Sum.inl p v
    chordSign p q x y ≠ 0 ∧ orientedSide p i ⬝ᵥ orientedNormal q ≠ 0 ∧ (0 < chordSign p q x y ↔ 0 < orientedSide p i ⬝ᵥ orientedNormal q) := by
  let x := positionRow Sum.inl p w
  let y := positionRow Sum.inl p v
  let d := physicalCoordinates y - physicalCoordinates x
  let u := orientedSide p i
  let n := orientedNormal q
  let a := v (.inl (i+2)) - w (.inl (i+2))
  let b := v (.inl i)
  obtain ⟨sw,tw,ew,_⟩ := meeting_iff.mp hw
  obtain ⟨sv,tv,ev,_⟩ := meeting_iff.mp hv
  have dx : d = a • u + b • oppositeRay p i := by
    simpa only [d,x,y,a,b,u,positionRow_apply,zero,sub_zero] using diff_coefficients p i sw sv
  have edge : physicalCoordinates x - physicalCoordinates (p (i+1)) = w (.inl (i+2)) • u := by
    simpa only [x,positionRow_apply,u] using edge_shift p i _ sw zero
  have px : (physicalCoordinates x - physicalCoordinates (q 0)) ⬝ᵥ n = 0 := by
    simpa only [x,ew,positionRow_apply,n] using on_plane q _ tw
  have py : (physicalCoordinates y - physicalCoordinates (q 0)) ⬝ᵥ n = 0 := by
    simpa only [y,ev,positionRow_apply,n] using on_plane q _ tv
  have transverse : u ⬝ᵥ n ≠ 0 := by
    intro parallel
    have z : (physicalCoordinates x - physicalCoordinates (p (i+1))) ⬝ᵥ n = 0 := by
      rw [edge,smul_dotProduct,parallel,smul_zero]
    have off := vertex_off_plane gen (i+1)
    change (physicalCoordinates (p (i+1)) - physicalCoordinates (q 0)) ⬝ᵥ n ≠ 0 at off
    simp only [sub_dotProduct] at px z off
    exact off (by linarith)
  have level : d ⬝ᵥ n = 0 := by
    dsimp only [d]
    simp only [sub_dotProduct] at px py ⊢
    linarith
  have dne : d ≠ 0 := by
    intro dz
    have eq := physicalCoordinates.injective (sub_eq_zero.mp dz)
    obtain ⟨ip,iq⟩ := independent_sheets gen (by decide) (by decide)
    have same := meeting_injective ip iq hv hw eq
    exact enters.ne' ((congrFun same (.inl i)).trans zero)
  have normal : u ⨯₃ oppositeRay p i = orientedNormal p := side_cross_ray p i
  have tangent := PolygonClocks.Meridian.triangle_cut_tangent _ _ _ _ dx level transverse
  rw [normal] at tangent
  have nz : orientedNormal p ⨯₃ n ≠ 0 := fun z => dne (by simp [tangent,z])
  change d ⬝ᵥ (orientedNormal p ⨯₃ n) ≠ 0 ∧ u ⬝ᵥ n ≠ 0 ∧ (0 < d ⬝ᵥ (orientedNormal p ⨯₃ n) ↔ _)
  refine ⟨?_,transverse,?_⟩
  · rw [tangent,smul_dotProduct]
    exact mul_ne_zero (div_ne_zero enters.ne' transverse) (mt dotProduct_self_eq_zero.mp nz)
  · rw [← normal]
    exact PolygonClocks.Meridian.triangle_cut_direction _ _ _ _ dx enters dne level transverse

abbrev triangleHull (p : Fin 3 → R3) := convexHull ℝ (range p)

def oppositeEdge (p : Fin 3 → R3) (i : Fin 3) :=
  convexHull ℝ (p '' ((Finset.univ.erase i : Finset (Fin 3)) : Set (Fin 3)))

private theorem mem_oppositeEdge {p : Fin 3 → R3} (ip : AffineIndependent ℝ p)
    (w : Fin 3 → ℝ) (sw : ∑ j, w j = 1) (pos : ∀ j, 0 ≤ w j) (i : Fin 3) :
    ∑ j, w j • p j ∈ oppositeEdge p i ↔ w i = 0 := by
  unfold oppositeEdge
  rw [subface_iff p ip _ pos sw]
  simp

/-- Orientation of a physical chord entering the first sheet through a specified
edge, expressed without auxiliary weights. -/
theorem physical_chord_sign {p q : Fin 3 → R3} (gen : GeneralPosition p q)
    {x y : R3} (hx : x ∈ triangleHull p ∩ triangleHull q)
    (hy : y ∈ triangleHull p ∩ triangleHull q) (i : Fin 3)
    (edge : x ∈ oppositeEdge p i) (inside : y ∉ oppositeEdge p i) :
    chordSign p q x y ≠ 0 ∧ orientedSide p i ⬝ᵥ orientedNormal q ≠ 0 ∧
      (0 < chordSign p q x y ↔ 0 < orientedSide p i ⬝ᵥ orientedNormal q) := by
  obtain ⟨ip,_⟩ := independent_sheets gen (by decide) (by decide)
  obtain ⟨w,hw,rfl⟩ := (physical_meeting p q).symm ▸ hx
  obtain ⟨v,hv,rfl⟩ := (physical_meeting p q).symm ▸ hy
  obtain ⟨sw,_,_,pw⟩ := meeting_iff.mp hw
  obtain ⟨sv,_,_,pv⟩ := meeting_iff.mp hv
  rw [positionRow_apply,mem_oppositeEdge ip _ sw (fun j => pw (.inl j)) i] at edge
  rw [positionRow_apply,mem_oppositeEdge ip _ sv (fun j => pv (.inl j)) i] at inside
  exact chord_sign_left gen hw hv i edge (lt_of_le_of_ne (pv _) (Ne.symm inside))

theorem GeneralPosition.swap {A B : Type*} [Fintype A] [Fintype B] {p : A → R3} {q : B → R3}
    (gen : GeneralPosition p q) : GeneralPosition q p := by
  intro s card
  let e : s ↪ A ⊕ B := (Embedding.subtype _).trans (Equiv.sumComm B A).toEmbedding
  have h := gen.small_family e (by simpa using card)
  convert h using 1
  funext k
  rcases k with ⟨(a|b),hk⟩ <;> rfl

theorem chordSign_swap (p q : Fin 3 → R3) (x y : R3) : chordSign q p x y = -chordSign p q x y :=
  PolygonClocks.Meridian.exchange_intersection_sign _ _ _

theorem chordSign_reverse (p q : Fin 3 → R3) (x y : R3) : chordSign p q y x = -chordSign p q x y := by
  unfold chordSign
  rw [← neg_dotProduct,neg_sub]

/-- At a common edge of two coherently oriented incident triangles the two
physical intersection segments have opposite signs, even if the surface
folds along that edge. -/
theorem opposite_chord_signs {p p' q : Fin 3 → R3}
    (g : GeneralPosition p q) (g' : GeneralPosition p' q) {x y y' : R3}
    (hx : x ∈ triangleHull p ∩ triangleHull q) (hy : y ∈ triangleHull p ∩ triangleHull q)
    (hx' : x ∈ triangleHull p' ∩ triangleHull q) (hy' : y' ∈ triangleHull p' ∩ triangleHull q)
    (i i' : Fin 3) (edge : x ∈ oppositeEdge p i) (inside : y ∉ oppositeEdge p i)
    (edge' : x ∈ oppositeEdge p' i') (inside' : y' ∉ oppositeEdge p' i')
    (start : p' (i'+1) = p (i+2)) (finish : p' (i'+2) = p (i+1)) :
    (0 < chordSign p q x y ∧ chordSign p' q x y' < 0) ∨
      (chordSign p q x y < 0 ∧ 0 < chordSign p' q x y') := by
  obtain ⟨h,r,e⟩ := physical_chord_sign g hx hy i edge inside
  obtain ⟨h',_,e'⟩ := physical_chord_sign g' hx' hy' i' edge' inside'
  have same : orientedSide p' i' = -orientedSide p i := by
    simp only [orientedSide,start,finish,neg_sub]
  rw [same,neg_dotProduct,neg_pos] at e'
  rcases lt_or_gt_of_ne r with hn | hp
  · exact Or.inr ⟨lt_of_le_of_ne (not_lt.mp (fun s => hn.not_gt (e.mp s))) h,e'.mpr hn⟩
  · exact Or.inl ⟨e.mpr hp,lt_of_le_of_ne (not_lt.mp (fun s => hp.not_gt (e'.mp s))) h'⟩

theorem displacement_in_plane (p : Fin 3 → R3) {x y : R3} (hx : x ∈ triangleHull p)
    (hy : y ∈ triangleHull p) :
    (physicalCoordinates y - physicalCoordinates x) ⬝ᵥ orientedNormal p = 0 := by
  obtain ⟨u,_,su,rfl⟩ := (finite_hull_weights _ _).mp hx
  obtain ⟨v,_,sv,rfl⟩ := (finite_hull_weights _ _).mp hy
  have h := on_plane p u su
  have h' := on_plane p v sv
  simp only [sub_dotProduct] at h h' ⊢
  linarith

/-- A positive directed physical chord follows the cross product of the two
oriented sheet normals by a strictly positive scalar. -/
theorem positive_chord_direction {p q : Fin 3 → R3} {x y : R3}
    (hx : x ∈ triangleHull p ∩ triangleHull q) (hy : y ∈ triangleHull p ∩ triangleHull q)
    (pos : 0 < chordSign p q x y) :
    ∃ m : ℝ, 0 < m ∧ physicalCoordinates y - physicalCoordinates x =
      m • (orientedNormal p ⨯₃ orientedNormal q) := by
  let u := orientedNormal p
  let v := orientedNormal q
  let d := physicalCoordinates y - physicalCoordinates x
  let k := u ⨯₃ v
  change 0 < d ⬝ᵥ k at pos
  have du : d ⬝ᵥ u = 0 := displacement_in_plane _ hx.1 hy.1
  have dv : d ⬝ᵥ v = 0 := displacement_in_plane _ hx.2 hy.2
  have parallel : d ⨯₃ k = 0 := by
    rw [show k = u ⨯₃ v from rfl,cross_cross_eq_smul_sub_smul',dv,dotProduct_comm u d,du]
    simp
  have norm : 0 < k ⬝ᵥ k := by
    apply lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg (k i)))
    intro zero
    have eq := dotProduct_self_eq_zero.mp zero.symm
    simp [eq] at pos
  have eq : (k ⬝ᵥ k) • d = (d ⬝ᵥ k) • k := by
    apply sub_eq_zero.mp
    rw [← cross_cross_eq_smul_sub_smul' k d k,parallel,map_zero]
  refine ⟨(d ⬝ᵥ k)/(k ⬝ᵥ k),div_pos pos norm,?_⟩
  change d = ((d ⬝ᵥ k)/(k ⬝ᵥ k)) • k
  calc
    d = (k ⬝ᵥ k)⁻¹ • ((k ⬝ᵥ k) • d) := by rw [inv_smul_smul₀ norm.ne']
    _ = ((d ⬝ᵥ k)/(k ⬝ᵥ k)) • k := by rw [eq,smul_smul,div_eq_inv_mul]

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets
