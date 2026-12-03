-- Adapted from o123 `hs304_cw_integral_em_homotopy_equiv` (this tree), branch x0445,
-- file Submission/Obl/hs304_cw_integral_em_homotopy_equiv/ClassicalGluing.lean at commit d39704d
-- (session x0445's adaptation; where it adapts LeanPool.WhiteheadTheorem, its own comments say so).
import Submission.Obl.hs304_simply_connected_cw_whitehead.ClassicalSkeleton

namespace Submission.Obl.hs304_simply_connected_cw_whitehead
namespace ClassicalCW

open Set Metric Topology

universe u v w

/-- Descent of a continuous map constant on the fibers of a quotient map. -/
noncomputable def quotientDesc {A : Type u} {B : Type v} {Y : Type w}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Y]
    (q : A → B) (hq : IsQuotientMap q) (g : C(A, Y))
    (hg : ∀ a b, q a = q b → g a = g b) : C(B, Y) where
  toFun b := g (Function.surjInv hq.surjective b)
  continuous_toFun := hq.continuous_iff.mpr <| by
    convert g.continuous using 1
    funext a
    exact hg _ a (Function.surjInv_eq hq.surjective (q a))

@[simp] theorem quotientDesc_apply {A : Type u} {B : Type v} {Y : Type w}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Y]
    (q : A → B) (hq : IsQuotientMap q) (g : C(A, Y))
    (hg : ∀ a b, q a = q b → g a = g b) (a : A) :
    quotientDesc q hq g hg (q a) = g a :=
  hg _ a (Function.surjInv_eq hq.surjective (q a))

variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable (C : Set X) [Topology.CWComplex C]

/-- Only the boundary of an attaching disk can meet the preceding skeleton. -/
theorem boundary_of_map_mem_sk (n : ℕ) (j : Topology.CWComplex.cell C n)
    (x : closedBall (0 : Fin n → ℝ) 1)
    (hx : Topology.CWComplex.map n j x ∈ Sk C n) : (x : Fin n → ℝ) ∈ sphere 0 1 := by
  have hb : (x : Fin n → ℝ) ∉ ball 0 1 := by
    intro hb
    exact (Topology.CWComplex.disjoint_skeletonLT_openCell (C := C)
      (j := j) (le_refl (n : ℕ∞))).notMem_of_mem_left hx ⟨x, hb, rfl⟩
  simpa only [Metric.closedBall_sdiff_ball] using (show (x : Fin n → ℝ) ∈
    closedBall (0 : Fin n → ℝ) 1 \ ball 0 1 from ⟨x.property, hb⟩)

/-- Continuous maps on the old skeleton and the new disks agree on every quotient fiber
once they agree on attaching boundaries. -/
theorem skGlue_fiber {Y : Type v} [TopologicalSpace Y] (n : ℕ)
    (f : C(Sk C n, Y))
    (g : Topology.CWComplex.cell C n → C(closedBall (0 : Fin n → ℝ) 1, Y))
    (hg : ∀ j (x : sphere (0 : Fin n → ℝ) 1),
      g j ⟨x, sphere_subset_closedBall x.property⟩ = f (skAttach C n j x)) :
    ∀ a b : Sk C n ⊕ DimDisks C n,
      skQuotient C n a = skQuotient C n b →
        Sum.elim f (fun z => g z.1 z.2) a = Sum.elim f (fun z => g z.1 z.2) b := by
  have hleft (a : Sk C n) (j : Topology.CWComplex.cell C n)
      (x : closedBall (0 : Fin n → ℝ) 1)
      (h : (a : X) = Topology.CWComplex.map n j x) : f a = g j x := by
    have hx : (x : Fin n → ℝ) ∈ sphere 0 1 :=
      boundary_of_map_mem_sk C n j x (h ▸ a.property)
    exact (congrArg f (show a = skAttach C n j ⟨x, hx⟩ from Subtype.ext h)).trans
      (hg j ⟨x, hx⟩).symm
  rintro (a | ⟨j, x⟩) (b | ⟨k, y⟩) h
  · exact congrArg f (Subtype.ext (congrArg (fun z : Sk C (n + 1) => (z : X)) h))
  · exact hleft a k y (congrArg Subtype.val h)
  · exact (hleft b j x (congrArg Subtype.val h).symm).symm
  · have hxy : Topology.CWComplex.map n j x = Topology.CWComplex.map n k y :=
      congrArg Subtype.val h
    by_cases hx : (x : Fin n → ℝ) ∈ sphere 0 1
    · have hs : Topology.CWComplex.map n j x ∈ Sk C n :=
        Topology.CWComplex.cellFrontier_subset_skeletonLT n j ⟨x, hx, rfl⟩
      let a : Sk C n := ⟨Topology.CWComplex.map n j x, hs⟩
      exact (hleft a j x rfl).symm.trans (hleft a k y hxy)
    · have hxb : (x : Fin n → ℝ) ∈ ball 0 1 := by
        have hle := mem_closedBall_zero_iff.mp x.property
        have hne : ‖(x : Fin n → ℝ)‖ ≠ 1 := by
          simpa only [mem_sphere_zero_iff_norm] using hx
        exact mem_ball_zero_iff.mpr (lt_of_le_of_ne hle hne)
      have hyb : (y : Fin n → ℝ) ∈ ball 0 1 := by
        by_contra hyb
        have hys : (y : Fin n → ℝ) ∈ sphere 0 1 := by
          simpa only [Metric.closedBall_sdiff_ball] using (show (y : Fin n → ℝ) ∈
            closedBall (0 : Fin n → ℝ) 1 \ ball 0 1 from ⟨y.property, hyb⟩)
        have hs : Topology.CWComplex.map n j x ∈ Sk C n := hxy ▸
          Topology.CWComplex.cellFrontier_subset_skeletonLT n k ⟨y, hys, rfl⟩
        exact (Topology.CWComplex.disjoint_skeletonLT_openCell (C := C)
          (j := j) (le_refl (n : ℕ∞))).notMem_of_mem_left hs ⟨x, hxb, rfl⟩
      have hjk : j = k := by
        have hs := Topology.CWComplex.eq_of_not_disjoint_openCell (C := C)
          (n := n) (m := n) (j := j) (i := k)
          (Set.not_disjoint_iff.mpr ⟨Topology.CWComplex.map n j x,
            ⟨x, hxb, rfl⟩, ⟨y, hyb, hxy.symm⟩⟩)
        exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2
      subst k
      have he : x = y := Subtype.ext ((Topology.CWComplex.map n j).injOn
        (by simpa only [Topology.CWComplex.source_eq] using hxb)
        (by simpa only [Topology.CWComplex.source_eq] using hyb) hxy)
      subst y
      rfl

/-- Extend compatible continuous maps over all cells of one dimension. -/
noncomputable def skGlue {Y : Type v} [TopologicalSpace Y] (n : ℕ)
    (f : C(Sk C n, Y))
    (g : Topology.CWComplex.cell C n → C(closedBall (0 : Fin n → ℝ) 1, Y))
    (hg : ∀ j (x : sphere (0 : Fin n → ℝ) 1),
      g j ⟨x, sphere_subset_closedBall x.property⟩ = f (skAttach C n j x)) :
    C(Sk C (n + 1), Y) :=
  quotientDesc (skQuotient C n) (isQuotientMap_skQuotient C n)
    ⟨Sum.elim f (fun z => g z.1 z.2), continuous_sum_dom.mpr
      ⟨f.continuous, continuous_sigma (fun j => (g j).continuous)⟩⟩
    (skGlue_fiber C n f g hg)

@[simp] theorem skGlue_skSucc {Y : Type v} [TopologicalSpace Y] (n : ℕ)
    (f : C(Sk C n, Y))
    (g : Topology.CWComplex.cell C n → C(closedBall (0 : Fin n → ℝ) 1, Y))
    (hg : ∀ j (x : sphere (0 : Fin n → ℝ) 1),
      g j ⟨x, sphere_subset_closedBall x.property⟩ = f (skAttach C n j x))
    (x : Sk C n) : skGlue C n f g hg (skSucc C n x) = f x :=
  quotientDesc_apply _ _ _ _ (Sum.inl x)

@[simp] theorem skGlue_skCharacteristic {Y : Type v} [TopologicalSpace Y] (n : ℕ)
    (f : C(Sk C n, Y))
    (g : Topology.CWComplex.cell C n → C(closedBall (0 : Fin n → ℝ) 1, Y))
    (hg : ∀ j (x : sphere (0 : Fin n → ℝ) 1),
      g j ⟨x, sphere_subset_closedBall x.property⟩ = f (skAttach C n j x))
    (j : Topology.CWComplex.cell C n) (x : closedBall (0 : Fin n → ℝ) 1) :
    skGlue C n f g hg (skCharacteristic C (n + 1) n j (by omega) x) = g j x :=
  quotientDesc_apply _ _ _ _ (Sum.inr (⟨j, x⟩ : DimDisks C n))

end ClassicalCW
end Submission.Obl.hs304_simply_connected_cw_whitehead
