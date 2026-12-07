import Submission.Lib.HS304Averaging

open Set Topology TopologicalSpace
open scoped unitInterval

namespace Submission.Obl.hs304_local_toolkit

/-- A sphere-valued homotopy on a closed subset of a compact metrizable space
extends while retaining the prescribed initial map. -/
theorem sphere_homotopy_extension (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y]
    (F : Set Y) (hF : IsClosed F) (d : ℕ)
    (f : C(Y, Metric.sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1))
    (H : C(I × F, Metric.sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1))
    (H0 : ∀ y : F, H (0,y) = f y) :
    ∃ H' : C(I × Y, Metric.sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1),
      (∀ y : Y, H' (0,y) = f y) ∧
      ∀ (t : I) (y : F), H' (t,(y : Y)) = H (t,y) := by
  let E := EuclideanSpace ℝ (Fin (d+1))
  have : TietzeExtension E :=
    TietzeExtension.of_homeo (PiLp.homeomorph 2 (fun _ : Fin (d+1) => ℝ))
  let e : I × F → I × Y := fun q => (q.1, (q.2 : Y))
  have he : IsClosedEmbedding e :=
    IsClosedEmbedding.id.prodMap hF.isClosedEmbedding_subtypeVal
  let Hv : C(I × F, E) := ⟨fun q => (H q : E), by fun_prop⟩
  obtain ⟨V, hV⟩ := Hv.exists_extension' he
  have hVeq (t : I) (y : F) : V (t, (y : Y)) = (H (t, y) : E) :=
    congrFun hV (t, y)
  let G : C(I × Y, E) :=
    ⟨fun q => V q - V (0,q.2) + (f q.2 : E), by fun_prop⟩
  have G0 (y : Y) : G (0,y) = (f y : E) := by simp [G]
  have GF (t : I) (y : F) : G (t,(y : Y)) = (H (t,y) : E) := by
    change V (t,y) - V (0,y) + (f y : E) = _
    rw [hVeq, hVeq, H0]
    abel
  let U : Set Y := {y | ∀ t : I, G (t,y) ≠ 0}
  have hU : IsOpen U := by
    have hc : IsClosed (Prod.snd '' {q : I × Y | G q = 0}) :=
      isClosedMap_snd_of_compactSpace _ (isClosed_eq G.continuous continuous_const)
    have heq : U = (Prod.snd '' {q : I × Y | G q = 0})ᶜ := by
      ext y
      simp [U]
    rw [heq]
    exact hc.isOpen_compl
  have hFU : F ⊆ U := by
    intro y hy t
    rw [GF t ⟨y, hy⟩]
    have hh := (H (t, ⟨y, hy⟩)).property
    simp only [Metric.mem_sphere, dist_zero_right] at hh
    exact norm_ne_zero_iff.mp (by rw [hh]; norm_num)
  obtain ⟨a, ha0, ha1, har⟩ := exists_continuous_zero_one_of_isClosed
    hU.isClosed_compl hF (Set.disjoint_left.mpr (fun y hy hfy => hy (hFU hfy)))
  let A : C(Y, I) := ⟨fun y => ⟨a y, har y⟩, a.continuous.subtype_mk _⟩
  let L : C(I × Y, E) :=
    ⟨fun q => G (A q.2 * q.1, q.2), by fun_prop⟩
  have hL (q : I × Y) : L q ≠ 0 := by
    by_cases hy : q.2 ∈ U
    · exact hy _
    · have ha : A q.2 = 0 := Subtype.ext (ha0 hy)
      change G (A q.2 * q.1, q.2) ≠ 0
      rw [ha, zero_mul, G0]
      exact norm_ne_zero_iff.mp (by simp)
  let H' := Submission.Lib.HS304Averaging.normalizeMap L hL
  refine ⟨H', ?_, ?_⟩
  · intro y
    apply Subtype.ext
    change ‖L (0,y)‖⁻¹ • L (0,y) = (f y : E)
    have heq : L (0,y) = (f y : E) := by simp [L, G0]
    rw [heq]
    have hn : ‖(f y : E)‖ = 1 := by simp
    simp [hn]
  · intro t y
    apply Subtype.ext
    change ‖L (t,(y : Y))‖⁻¹ • L (t,(y : Y)) = (H (t,y) : E)
    have ha : A y = 1 := Subtype.ext (ha1 y.property)
    have heq : L (t,(y : Y)) = (H (t,y) : E) := by simp [L, ha, GF]
    rw [heq]
    have hn : ‖(H (t,y) : E)‖ = 1 := by simp
    simp [hn]

end Submission.Obl.hs304_local_toolkit
