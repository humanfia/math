import Submission.Obl.Piccirillo__zeroLinkOfBalancedCone.Geometry
import Submission.Lib.KirbyRealization.RationalEdges

/-! Rational separating planes and convex neighborhoods for finitely many disjoint segments. -/

namespace Submission.Obl.Piccirillo__zeroLinkOfBalancedCone
open Set Submission.Lib.KirbyBands
open Submission.Lib.KirbyRealization
noncomputable section

private def coordinateCast : Point →ₗ[ℚ] (Fin 3 → ℝ) :=
  LinearMap.pi fun i => (Rat.castHom ℝ).toAddMonoidHom.toRatLinearMap.comp (LinearMap.proj i)

theorem separate_segments {a b c d : Point}
    (h : Disjoint (segment ℚ a b) (segment ℚ c d)) :
    ∃ (L : Point →ₗ[ℚ] ℚ) (t : ℚ), L a < t ∧ L b < t ∧ t < L c ∧ t < L d := by
  classical
  have hr := (disjoint_cast_convexHulls_iff ({a,b} : Set Point) ({c,d} : Set Point)).mpr
    (by simpa only [convexHull_pair] using h)
  simp only [image_insert_eq,image_singleton,convexHull_pair] at hr
  have compact (x y : Fin 3 → ℝ) : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨f,u,v,h₁,h₂,h₃⟩ := geometric_hahn_banach_compact_closed (convex_segment ..)
    (compact ..) (convex_segment ..) (compact ..).isClosed hr
  let K := (f.toLinearMap.restrictScalars ℚ).comp coordinateCast
  have ha : K a < u := h₁ _ (left_mem_segment ..)
  have hb : K b < u := h₁ _ (right_mem_segment ..)
  have hc : u < K c := h₂.trans (h₃ _ (left_mem_segment ..))
  have hd : u < K d := h₂.trans (h₃ _ (right_mem_segment ..))
  let F : Finset ℝ := {K a,K b,K c,K d,u}
  obtain ⟨g,_,hg⟩ := rationalFunctional_on F
  refine ⟨g.comp K,g u,hg (by simp [F]) (by simp [F]) ha,hg (by simp [F]) (by simp [F]) hb,
    hg (by simp [F]) (by simp [F]) hc,hg (by simp [F]) (by simp [F]) hd⟩

private theorem linear_coord (L : Point →ₗ[ℚ] ℚ) (x : Point) :
    L x = ∑ i, x i * L (Pi.single i 1) := by
  have h : ∑ i, x i • (Pi.single i 1 : Point) = x := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← h]
  simp

theorem open_avoid_segments {ι : Type*} (bad : Finset ι) (E : ι → Edge) {a b : Point}
    (h : ∀ i ∈ bad, Disjoint (segment ℚ a b) (segment ℚ (E i).1 (E i).2)) :
    ∃ U : Set Point, Convex ℚ U ∧ IsOpen U ∧ a ∈ U ∧ b ∈ U ∧
      ∀ i ∈ bad, Disjoint U (segment ℚ (E i).1 (E i).2) := by
  classical
  choose L t H using fun i : {i // i ∈ bad} => separate_segments (h i i.2)
  let U := ⋂ i, L i ⁻¹' Iio (t i)
  refine ⟨U,convex_iInter fun i => (convex_Iio (t i)).linear_preimage (L i),?_,
    mem_iInter.mpr (fun i => (H i).1),mem_iInter.mpr (fun i => (H i).2.1),?_⟩
  · apply isOpen_iInter_of_finite
    intro i
    apply isOpen_Iio.preimage
    rw [show (⇑(L i)) = fun x => ∑ j, x j * L i (Pi.single j 1) from funext (linear_coord _)]
    fun_prop
  · intro i hi
    let j : {i // i ∈ bad} := ⟨i,hi⟩
    apply disjoint_left.mpr
    intro z hz he
    have lt : L j z < t j := mem_iInter.mp hz j
    have gt : z ∈ L j ⁻¹' Ioi (t j) :=
      ((convex_Ioi (t j)).linear_preimage (L j)).segment_subset (H j).2.2.1 (H j).2.2.2 he
    exact (not_lt_of_gt gt) lt

/-- A rational plane with a prescribed nonzero rational normal functional.
The order of its spanning vectors fixes the orientation. -/
theorem frame_of_linear {L : Point →ₗ[ℚ] ℚ} (h : L ≠ 0) :
    ∃ u v : Point, L u = 0 ∧ L v = 0 ∧ ∀ d, area d u v = L d := by
  let A := L (Pi.single 0 1)
  let B := L (Pi.single 1 1)
  let C := L (Pi.single 2 1)
  have eqn (x : Point) : L x = x 0 * A + x 1 * B + x 2 * C := by
    rw [linear_coord,Fin.sum_univ_three]
  by_cases hA : A ≠ 0
  · refine ⟨![-B/A,1,0],![-C,0,A],?_,?_,fun d => ?_⟩ <;>
      rw [eqn] <;> simp [area_eq,Submission.Lib.KirbyPictures.triple] <;> field_simp <;> ring
  by_cases hB : B ≠ 0
  · refine ⟨![0,-C/B,1],![B,-A,0],?_,?_,fun d => ?_⟩ <;>
      rw [eqn] <;> simp [area_eq,Submission.Lib.KirbyPictures.triple] <;> field_simp <;> ring
  have hC : C ≠ 0 := by
    intro hz
    apply h
    ext x
    simp [eqn,not_ne_iff.mp hA,not_ne_iff.mp hB,hz]
  refine ⟨![1,0,-A/C],![0,C,-B],?_,?_,fun d => ?_⟩ <;>
    rw [eqn] <;> simp [area_eq,Submission.Lib.KirbyPictures.triple] <;> field_simp <;> ring

end
end Submission.Obl.Piccirillo__zeroLinkOfBalancedCone
