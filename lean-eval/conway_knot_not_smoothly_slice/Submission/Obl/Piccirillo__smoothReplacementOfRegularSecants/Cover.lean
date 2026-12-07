import Submission.Obl.Piccirillo__smoothReplacementOfRegularSecants.Bounds

namespace Submission.Obl.Piccirillo__smoothReplacementOfRegularSecants

open Function Set Metric Filter
open LeanEval.KnotTheory Submission.Lib.KirbyPants Submission.Lib.PantsSmoothing
open scoped Topology ContDiff NNReal

noncomputable section

/-- On a compact set we can use a single positive lower chord bound and a single
sampling radius. The map can be given a global Lipschitz extension without
changing any of the chords used at this radius. -/
theorem compact_secants {K : Set RealPlane} {f : RealPlane → R3} (hK : IsCompact K)
    (hne : K.Nonempty) (hreg : ∀ p ∈ K, RegularSecantsAt f p) :
    ∃ (F : RealPlane → R3) (k : ℝ≥0) (r m : ℝ), LipschitzWith k F ∧ EqOn F f K ∧
      0 < r ∧ 0 < m ∧ ∀ p ∈ K, ∃ A B : RealPlane →L[ℝ] R3,
        (∀ d : RealPlane, ∀ u ∈ segment ℝ (A d) (B d), m * ‖d‖ ≤ ‖u‖) ∧
        ∀ x ∈ ball p r, ∀ y ∈ ball p r, F y - F x ∈ segment ℝ (A (y-x)) (B (y-x)) := by
  classical
  choose rad A B hrad hinj chord using fun p : K => hreg p.val p.2
  choose m M hm hM bounds using fun p : K => slope_bounds (hinj p)
  let W (p : K) := ball p.val (rad p)
  have covers : K ⊆ ⋃ p, W p := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hrad ⟨x,hx⟩)⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover W (fun _ => isOpen_ball) covers
  have inside (x) (hx : x ∈ K) : ∃ i ∈ s, x ∈ W i := by
    obtain ⟨i,hx'⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hi,hxi⟩ := mem_iUnion.mp hx'
    exact ⟨i,hi,hxi⟩
  obtain ⟨x₀,hx₀⟩ := hne
  obtain ⟨i₀,hi₀,_⟩ := inside x₀ hx₀
  have hns : s.Nonempty := ⟨i₀,hi₀⟩
  obtain ⟨J,hJ,hKJ,hJW⟩ := exists_compact_between hK (isOpen_iUnion fun _ => isOpen_ball) covers
  have hlocal : LocallyLipschitzOn J f := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hJW hx)
    refine ⟨⟨M i,hM i⟩, W i, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hi),?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    simp only [dist_eq_norm]
    exact (bounds i (a-b) _ (chord i b hb a ha)).2
  obtain ⟨k,hk⟩ := hlocal.exists_lipschitzOnWith_of_compact hJ
  obtain ⟨F,hF,hEq⟩ := hk.extend_finite_dimension
  let V (i : (s : Set K)) := W i.val ∩ interior J
  have sub : K ⊆ ⋃ i, V i := by
    intro x hx
    obtain ⟨i,hi,hw⟩ := inside x hx
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hw,hKJ hx⟩
  obtain ⟨r,hr,hr'⟩ := lebesgue_number_lemma_of_metric hK
    (fun i : (s : Set K) => isOpen_ball.inter isOpen_interior : ∀ i, IsOpen (V i)) sub
  refine ⟨F,_,r,s.inf' hns m,hF,fun x hx => (hEq (interior_subset (hKJ hx))).symm,hr,
    (Finset.lt_inf'_iff hns).mpr (fun i _ => hm i),?_⟩
  intro p hp
  obtain ⟨i,hi⟩ := hr' p hp
  refine ⟨A i.val,B i.val,?_,?_⟩
  · intro d u hu
    exact (mul_le_mul_of_nonneg_right (s.inf'_le m i.2) (norm_nonneg _)).trans
      (bounds i.val d u hu).1
  · intro a ha b hb
    have ha' := hi ha
    have hb' := hi hb
    rw [← hEq (interior_subset ha'.2),← hEq (interior_subset hb'.2)]
    exact chord i.val a ha'.1 b hb'.1

end
end Submission.Obl.Piccirillo__smoothReplacementOfRegularSecants
