import Submission.Obl.Mazur__pointed_curve_smooth_abel_sum.RationalFunctions
import Submission.Obl.Mazur__pointed_curve_smooth_abel_sum.Subgroup
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
namespace Submission.Obl.Mazur__pointed_curve_smooth_abel_sum
open AlgebraicGeometry CategoryTheory Limits
open scoped Topology
universe u
set_option backward.isDefEq.respectTransparency false
variable {W X Y Z : Scheme.{u}}
/-- If a composite dominates the base of a quasi-finite cover, its first
factor dominates the cover. The fiber over the generic point is discrete. -/
theorem dominant_of_comp_quasiFinite (a : X ⟶ Y) (q : Y ⟶ Z) [IrreducibleSpace X]
    [IrreducibleSpace Y] [IrreducibleSpace Z] [LocallyQuasiFinite q]
    [IsDominant (a ≫ q)] : IsDominant a := by
  have := IsDominant.of_comp a q
  have he : genericPoint Y = a (genericPoint X) :=
    (q.isDiscrete_preimage_singleton (genericPoint Z)).eq_of_specializes
      (genericPoint_specializes _) (map_generic q) (map_generic (a ≫ q))
  constructor
  rw [DenseRange, dense_iff_closure_eq, ← Set.univ_subset_iff]
  have hy : {genericPoint Y} ⊆ Set.range a := Set.singleton_subset_iff.mpr ⟨_, he.symm⟩
  simpa only [(genericPoint_spec Y).def] using closure_mono hy
/-- Two lifts to a finite cover agree everywhere if they agree on a
subfamily which still dominates the base. -/
theorem finiteLift_ext (u v : X ⟶ Y) (q : Y ⟶ Z) [IsFinite q] [IsIntegral X]
    [IrreducibleSpace W] [IrreducibleSpace Z] (h : u ≫ q = v ≫ q) (t : W ⟶ X)
    [IsDominant (t ≫ u ≫ q)] (ht : t ≫ u = t ≫ v) : u = v := by
  let a := pullback.lift u v h
  let d := pullback.diagonal q
  let p := pullback.fst q q ≫ q
  have hp : a ≫ p = u ≫ q := by simp [a, p]
  have := IsDominant.of_comp t (u ≫ q)
  have : IsDominant (a ≫ p) := hp ▸ inferInstanceAs (IsDominant (u ≫ q))
  have : IsDominant (t ≫ a ≫ p) := by rw [hp]; infer_instance
  have hp0 : a (genericPoint X) = a (t (genericPoint W)) :=
    (p.isDiscrete_preimage_singleton (genericPoint Z)).eq_of_specializes
      ((genericPoint_specializes _).map a.continuous) (map_generic (a ≫ p))
      (map_generic (t ≫ a ≫ p))
  have hta : t ≫ a = (t ≫ u) ≫ d := by
    ext1 <;> simp [a, d, ht]
  have hgen : a (genericPoint X) ∈ Set.range d :=
    ⟨_, hp0.symm ▸ congrArg (fun f : W ⟶ _ => f (genericPoint W)) hta.symm⟩
  have hr : Set.range a ⊆ Set.range d := by
    rintro _ ⟨x, rfl⟩
    exact ((genericPoint_specializes x).map a.continuous).mem_closed d.isClosedMap.isClosed_range hgen
  let a' : Over.mk (u ≫ q) ⟶ Over.mk p := Over.homMk a hp
  let d' : Over.mk q ⟶ Over.mk p := Over.homMk d (by simp [d, p])
  have : IsClosedImmersion d'.left := inferInstanceAs (IsClosedImmersion (pullback.diagonal q))
  have : IsReduced (Over.mk (u ≫ q)).left := inferInstanceAs (IsReduced X)
  obtain ⟨l, hl⟩ := lift_of_range d' a' hr
  have w : l.left ≫ d = a := congrArg Over.Hom.left hl
  calc
    u = a ≫ pullback.fst q q := (pullback.lift_fst ..).symm
    _ = l.left := by rw [← w]; simp [d]
    _ = a ≫ pullback.snd q q := by rw [← w]; simp [d]
    _ = v := pullback.lift_snd ..
end Submission.Obl.Mazur__pointed_curve_smooth_abel_sum
