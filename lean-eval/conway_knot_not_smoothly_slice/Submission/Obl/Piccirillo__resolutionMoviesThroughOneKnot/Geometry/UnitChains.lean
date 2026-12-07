-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Geometry/UnitChains.lean.
-- Adapted from this LOT tree, o030 at 529bb73, Submission/Obl/Piccirillo__bandsOfPlanarRibbon/UnitChains.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Geometry.ArcGraphs

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.PolygonalArcs

open Set Function LeanEval.KnotTheory

noncomputable section

variable {a b : ℝ} {f g : ℝ → R3}

/-- Rescale the whole chain to the unit interval, keeping the same directed vertices. -/
def Chain.unit (C : Chain a b f) (hab : a < b) : Chain 0 1 (fun u => f (a+u*(b-a))) := by
  let w := b-a
  have hw : 0 < w := sub_pos.mpr hab
  let map := fun j : Fin (C.size+1) => (C.cut j-a)/w
  let c := OrderEmbedding.ofStrictMono map (fun _ _ lt =>
    div_lt_div_of_pos_right (sub_lt_sub_right (C.cut.strictMono lt) a) hw)
  refine ⟨C.size,C.positive,c,?_,?_,?_⟩
  · change (C.cut 0-a)/w = 0
    rw [C.first,sub_self,zero_div]
  · change (C.cut (Fin.last C.size)-a)/w = 1
    rw [C.last]
    exact div_self hw.ne'
  · intro i
    obtain ⟨p,aff⟩ := C.affine i
    refine ⟨(p.1+a • p.2,w • p.2),?_⟩
    intro u hu
    change (C.cut i.castSucc-a)/w ≤ u ∧ u ≤ (C.cut i.succ-a)/w at hu
    have inC : a+u*w ∈ Icc (C.cut i.castSucc) (C.cut i.succ) :=
      ⟨by linarith [(div_le_iff₀ hw).mp hu.1], by linarith [(le_div_iff₀ hw).mp hu.2]⟩
    change f (a+u*w) = _
    rw [aff inC]
    dsimp [formula]
    module

def Chain.congr (C : Chain a b f) (eq : EqOn f g (Icc a b)) : Chain a b g where
  size := C.size
  positive := C.positive
  cut := C.cut
  first := C.first
  last := C.last
  affine i := by
    obtain ⟨p,aff⟩ := C.affine i
    exact ⟨p,fun _ hx => (eq (C.inside i hx)).symm.trans (aff hx)⟩

theorem Chain.covers (C : Chain a b f) :
    (⋃ i : Fin C.size, Icc (C.lo i) (C.hi i)) = Icc a b := by
  classical
  refine subset_antisymm (iUnion_subset (C.inside)) ?_
  intro x hx
  let S := Finset.univ.filter (fun i : Fin (C.size+1) => x ≤ C.cut i)
  have mem : Fin.last C.size ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx.2.trans_eq C.last.symm⟩
  let j := S.min' ⟨_,mem⟩
  have atJ := (Finset.mem_filter.mp (S.min'_mem ⟨_,mem⟩)).2
  change x ≤ C.cut j at atJ
  by_cases zero : j.val = 0
  · let i : Fin C.size := ⟨0,C.positive⟩
    have eq : j = i.castSucc := Fin.ext zero
    refine mem_iUnion_of_mem i ⟨?_,?_⟩
    · change C.cut 0 ≤ x
      exact C.first.le.trans hx.1
    · exact atJ.trans (C.cut.monotone (eq ▸ i.castSucc_lt_succ.le))
  · let i : Fin C.size := ⟨j.val-1,by have := j.isLt; omega⟩
    have eq : i.succ = j := Fin.ext (by dsimp [i]; omega)
    refine mem_iUnion_of_mem i ⟨?_,?_⟩
    · by_contra! h
      have mem' : i.castSucc ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.le⟩
      have le := S.min'_le i.castSucc mem'
      change j ≤ i.castSucc at le
      exact (i.castSucc_lt_succ.trans_eq eq).not_ge le
    · exact atJ.trans_eq (congrArg C.cut eq.symm)

theorem Chain.carrier (C : Chain a b f) :
    f '' Icc a b = ⋃ i : Fin C.size, segment ℝ (f (C.lo i)) (f (C.hi i)) := by
  calc
    _ = f '' (⋃ i : Fin C.size, Icc (C.lo i) (C.hi i)) := congrArg (f '' ·) C.covers.symm
    _ = _ := by rw [image_iUnion]; simp_rw [C.image_cell]

theorem Chain.pieces (C : Chain a b f) : Pieces a b f := by
  classical
  choose p h using C.affine
  refine ⟨Finset.univ.image p,fun t ht => ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (C.covers.symm ▸ ht)
  exact ⟨p i,Finset.mem_image_of_mem _ (Finset.mem_univ _),h i hi⟩

/-- A single directed segment, with both endpoint vertices explicit. -/
def single (p q : R3) : Chain 0 1 (AffineMap.lineMap p q) where
  size := 1
  positive := zero_lt_one
  cut := OrderEmbedding.ofStrictMono (fun i : Fin 2 => (i.val:ℝ)) (fun _ _ h => Nat.cast_lt.mpr h)
  first := rfl
  last := by change ((1:ℕ):ℝ)=1; norm_num
  affine _ := ⟨(p,q-p),fun _ _ => by simp only [formula,AffineMap.lineMap_apply_module',add_comm]⟩

def singleOfLine (f : ℝ → R3)
    (straight : ∀ t ∈ Icc (0:ℝ) 1, f t = AffineMap.lineMap (f 0) (f 1) t) :
    Chain 0 1 f := (single (f 0) (f 1)).congr (fun t ht => (straight t ht).symm)

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.PolygonalArcs
