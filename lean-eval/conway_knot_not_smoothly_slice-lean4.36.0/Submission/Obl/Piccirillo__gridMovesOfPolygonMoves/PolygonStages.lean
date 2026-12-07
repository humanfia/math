import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.TriangleMovie
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SlicedCycle

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory Set AffineMap
open Submission.Lib.OrientedPolygonMoves Submission.Lib.PolygonMotion
open Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap

/-- A continuously varying finite-arity presentation of each oriented component
in a spatial movie. All labeled vertices remain in their own height planes. -/
structure PolygonStages (I : Type*) where
  arity : I → ℕ
  poly : unitInterval → I → PLKnot
  length : ∀ t i, (poly t i).vertices.length = arity i
  continuous_pos : ∀ i (k : Fin (arity i)), Continuous (fun t => (poly t i).vertices.getD k.val 0)
  simple : ∀ t i, (poly t i).IsSimple
  disjoint : ∀ t i j, i ≠ j → Disjoint (poly t i).image (poly t j).image
  height : R3 →L[ℝ] ℝ
  transverse : height depthAxis ≠ 0
  stationary : ∀ t i (k : Fin (arity i)),
    height ((poly t i).vertices.getD k.val 0) = height ((poly 1 i).vertices.getD k.val 0)
  separates : InjOn height (vertexSet (range (poly 1)))

namespace PolygonStages

variable {I : Type*} (M : PolygonStages I)

abbrev Vertex := (i : I) × Fin (M.arity i)

def point (t : unitInterval) (v : M.Vertex) : R3 := (M.poly t v.1).vertices.getD v.2.val 0

def next : Equiv.Perm M.Vertex := Equiv.sigmaCongrRight (fun i => finRotate (M.arity i))

private theorem three_le (i : I) : 3 ≤ M.arity i := M.length 1 i ▸ (M.poly 1 i).three_le

private theorem rotate_index {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (finRotate n i).val = (i.val+1)%n := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
  rw [finRotate_apply,Fin.val_add,Fin.val_one]

theorem next_long (v : M.Vertex) : M.next (M.next v) ≠ v := by
  rintro e
  rcases v with ⟨i,k⟩
  have h := congrArg (fun p : M.Vertex => p.2.val) e
  change (finRotate _ (finRotate _ k)).val = k.val at h
  have hn := M.three_le i
  rw [rotate_index hn,rotate_index hn] at h
  have hk := k.isLt
  by_cases a : k.val+1 < M.arity i
  · rw [Nat.mod_eq_of_lt a] at h
    by_cases b : k.val+1+1 < M.arity i
    · rw [Nat.mod_eq_of_lt b] at h; omega
    · rw [show k.val+1+1 = M.arity i by omega,Nat.mod_self] at h; omega
  · rw [show k.val+1 = M.arity i by omega,Nat.mod_self,zero_add,
      Nat.mod_eq_of_lt (by omega)] at h
    omega

/-- Parameterize an oriented half-open edge in the fixed component indices. -/
noncomputable def edge (t : unitInterval) (v : M.Vertex) (s : ℝ) : R3 :=
  lineMap (M.point t v) (M.point t (M.next v)) s

theorem time_mem (t : unitInterval) (v : M.Vertex) {s : ℝ} (hs : s ∈ Ico 0 1) :
    (v.2.val : ℝ)+s ∈ Ico 0 ((M.poly t v.1).vertices.length:ℝ) := by
  have hi : (v.2.val:ℝ)+1 ≤ M.arity v.1 := by exact_mod_cast (show v.2.val+1 ≤ M.arity v.1 from v.2.isLt)
  rw [M.length]
  exact ⟨add_nonneg (Nat.cast_nonneg _) hs.1,by linarith [hs.2]⟩

theorem edge_poly (t : unitInterval) (v : M.Vertex) {s : ℝ} (hs : s ∈ Icc 0 1) :
    M.edge t v s = plCurve (M.poly t v.1).vertices (v.2.val+s) := by
  rcases v with ⟨i,k⟩
  let P := M.poly t i
  have vn (j : ℕ) : vertex P j = P.vertices.getD (j%M.arity i) 0 := by
    simp only [vertex, ← Int.natCast_emod,Int.toNat_natCast,P,M.length]
  have v0 := vn k.val
  rw [Nat.mod_eq_of_lt k.isLt] at v0
  have v1 := vn (k.val+1)
  rw [Nat.cast_add_one,← rotate_index (M.three_le i) k] at v1
  change lineMap (P.vertices.getD k.val 0) (P.vertices.getD (finRotate _ k).val 0) s =
    plCurve P.vertices (k.val+s)
  rw [pl_edge P (k.val:ℤ) _ (by push_cast; constructor <;> linarith [hs.1,hs.2])]
  simp only [edgeVelocity,v0,v1,Int.cast_natCast,add_sub_cancel_left,lineMap_apply_module]
  module

theorem edge_injective (t : unitInterval) :
    Function.Injective (fun u : M.Vertex × Ico (0:ℝ) 1 => M.edge t u.1 u.2.val) := by
  rintro ⟨⟨i,k⟩,⟨u,hu⟩⟩ ⟨⟨j,m⟩,⟨v,hv⟩⟩ e
  have h := (M.edge_poly t ⟨i,k⟩ (Ico_subset_Icc_self hu)).symm.trans
    (e.trans (M.edge_poly t ⟨j,m⟩ (Ico_subset_Icc_self hv)))
  have ku := M.time_mem t ⟨i,k⟩ hu
  have mv := M.time_mem t ⟨j,m⟩ hv
  by_cases eq : i = j
  · subst j
    have tm := M.simple t i _ _ ku mv h
    change (k.val:ℝ)+u = m.val+v at tm
    have floor := congrArg Int.floor tm
    simp only [Int.floor_natCast_add,Int.floor_eq_zero_iff.mpr hu,Int.floor_eq_zero_iff.mpr hv,add_zero] at floor
    have km : k=m := Fin.ext (by exact_mod_cast floor)
    subst m
    obtain rfl : u=v := add_left_cancel tm
    rfl
  · exact (disjoint_left.mp (M.disjoint t i j eq) ⟨_,ku,rfl⟩ ⟨_,mv,h.symm⟩).elim

theorem point_injective (t : unitInterval) : Function.Injective (M.point t) := by
  intro a b eq
  let u : Ico (0:ℝ) 1 := ⟨0,by norm_num⟩
  have e := M.edge_injective t (a₁ := (a,u)) (a₂ := (b,u)) (by simpa [edge,u] using eq)
  exact congrArg Prod.fst e

theorem height_injective : Function.Injective (fun v => M.height (M.point 1 v)) := by
  intro a b e
  have mem (v : M.Vertex) : M.point 1 v ∈ vertexSet (range (M.poly 1)) := by
    apply Set.mem_iUnion₂.mpr
    refine ⟨M.poly 1 v.1,⟨v.1,rfl⟩,?_⟩
    have hv : v.2.val < (M.poly 1 v.1).vertices.length := by rw [M.length]; exact v.2.isLt
    change (M.poly 1 v.1).vertices.getD v.2.val 0 ∈ _
    rw [List.getD_eq_getElem _ _ hv]
    exact List.getElem_mem hv
  exact M.point_injective 1 (M.separates (mem a) (mem b) e)

end PolygonStages

/-- For a single-vertex sweep, the moving component and every fixed component
give a fixed finite indexing by their original directed vertex lists. -/
theorem stages_of_sweep {A B : Set PLKnot} (h : LevelSweep A B) :
    ∃ (I : Type) (M : PolygonStages I), Finite I ∧ range (M.poly 0) = A ∧ range (M.poly 1) = B := by
  cases h with
  | slide S a b d c l height ordered level depth hd distinct regular =>
    let I := Option S
    let moving (t : unitInterval) := expandedPolygon a b (lineMap d c t.val) l
    let poly (t : unitInterval) : I → PLKnot
      | none => moving t
      | some R => R.val
    let arity : I → ℕ
      | none => l.length+3
      | some R => R.val.vertices.length
    have points (t : unitInterval) : range (poly t) = insert (moving t) S := by
      ext R
      constructor
      · rintro ⟨i,rfl⟩
        cases i with
        | none => exact mem_insert ..
        | some K => exact mem_insert_of_mem _ K.property
      · rintro (rfl | hR)
        · exact ⟨none,rfl⟩
        · exact ⟨some ⟨R,hR⟩,rfl⟩
    have end₀ : moving 0 = expandedPolygon a b d l := by simp [moving]
    have end₁ : moving 1 = expandedPolygon a b c l := by simp [moving]
    have fixed : ∀ (t : unitInterval), height (lineMap d c t.val) = height c := fun t => by
      simp only [lineMap_apply_module,map_add,map_smul,smul_eq_mul,level]
      ring
    let M : PolygonStages I := {
      poly := poly, arity := arity
      length := by intro t i; cases i <;> rfl
      continuous_pos := by
        intro i k
        cases i with
        | some R => exact continuous_const (y := R.val.vertices.getD k.val 0)
        | none =>
          rcases k with ⟨k,hk⟩
          match k with
          | 0 => exact continuous_const
          | 1 => exact (lineMap d c : ℝ →ᵃ[ℝ] R3).continuous_of_finiteDimensional.comp continuous_subtype_val
          | n+2 => exact continuous_const (y := (b::l).getD n 0)
      simple := by
        intro t i
        cases i with
        | none => exact (regular t).simple
        | some R => exact (regular t).rest.2.1 R R.property
      disjoint := by
        intro t i j ne
        cases i with
        | none =>
          cases j with
          | none => exact (ne rfl).elim
          | some R => exact (regular t).clear _ R.property
        | some R =>
          cases j with
          | none => exact ((regular t).clear _ R.property).symm
          | some Q =>
            apply (regular t).rest.2.2 R.property Q.property
            exact fun e => ne (congrArg some (Subtype.ext e))
      height := height
      transverse := depth
      stationary := by
        intro t i k
        cases i with
        | some R => rfl
        | none =>
          rcases k with ⟨k,hk⟩
          match k with
          | 0 => rfl
          | 1 => exact (fixed t).trans (fixed 1).symm
          | _+2 => rfl
      separates := by rwa [points,end₁] }
    let : Finite S := (regular 0).rest.1.to_subtype
    exact ⟨I,M,inferInstance,(points 0).trans (congrArg (fun x => insert x S) end₀),
      (points 1).trans (congrArg (fun x => insert x S) end₁)⟩

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
