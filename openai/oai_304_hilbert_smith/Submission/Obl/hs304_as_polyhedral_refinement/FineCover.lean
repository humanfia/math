import Submission.Obl.hs304_as_polyhedral_refinement.NerveMaps
import Submission.Obl.hs304_as_polyhedral_refinement.LocalCochains

namespace Submission.Obl.hs304_as_polyhedral_refinement

open Set Function Geometry

noncomputable section

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Simultaneously refine the primitive neighborhoods, open stars, and image balls. -/
theorem exists_fine_cover (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (a : C(X, K.space)) {n : ℕ} (c : Cochain K.space (n + 1)) (u : Cochain X n)
    (hu : LocallyZero ((fun v => c (a ∘ v)) - cob u)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (U : Fin m → Set X) (z : Fin m → E),
      (∀ i, IsOpen (U i)) ∧ (univ ⊆ ⋃ i, U i) ∧
      (∀ i, ∀ x ∈ U i, a x ∈ star K (z i)) ∧
      (∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist (a x) (a y) < ε) ∧
      (∀ i, ∀ v : Fin (n + 1) → X, (∀ j, v j ∈ U i) →
        c (a ∘ v) - cob u v = 0) := by
  classical
  choose W hWo hxW hW using hu
  choose z hzv hzs using fun x => exists_star K hK (a x)
  let V : X → Set X := fun x =>
    (W x ∩ a ⁻¹' star K (z x)) ∩ a ⁻¹' Metric.ball (a x) (ε / 2)
  have hVo (x : X) : IsOpen (V x) :=
    ((hWo x).inter ((star_isOpen K hK (z x)).preimage a.continuous)).inter
      (Metric.isOpen_ball.preimage a.continuous)
  have hxV (x : X) : x ∈ V x :=
    ⟨⟨hxW x, hzs x⟩, by simp only [mem_preimage, Metric.mem_ball, dist_self]; positivity⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hVo
    (fun x _ => mem_iUnion.mpr ⟨x, hxV x⟩)
  let e := (Fintype.equivFin s).symm
  refine ⟨Fintype.card s, (fun i => V (e i).val), (fun i => z (e i).val),
    (fun i => hVo _), ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hs hx)
    refine mem_iUnion.mpr ⟨e.symm ⟨j, hj⟩, ?_⟩
    simpa using hxj
  · intro i x hx
    exact hx.1.2
  · intro i x hx y hy
    calc
      dist (a x) (a y) ≤ dist (a x) (a (e i).val) + dist (a (e i).val) (a y) :=
        dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hx.2
        (by simpa only [mem_preimage, Metric.mem_ball, dist_comm] using hy.2)
      _ = ε := by ring
  · intro i v hv
    exact hW (e i).val v (fun j => (hv j).1.1)

variable {m : ℕ} {U : Fin m → Set X}

omit [TopologicalSpace X] [CompactSpace X] in
theorem sample_exact {Y : Type*} (a : X → Y) {n : ℕ}
    (c : Cochain Y (n + 1)) (u : Cochain X n)
    (hu : ∀ i, ∀ v : Fin (n + 1) → X, (∀ j, v j ∈ U i) →
      c (a ∘ v) - cob u v = 0) :
    IsExact (fun v => c ((a ∘ sample (U := U)) ∘ v)) := by
  refine ⟨fun v => u (sample ∘ v), fun y => ?_⟩
  obtain ⟨i, hi⟩ := nerve_exists_pos y
  let W : Set (nerve U).space := {z | 0 < (z : Fin m → ℝ) i}
  have hWo : IsOpen W := isOpen_lt continuous_const
    ((continuous_apply i).comp continuous_subtype_val)
  refine ⟨W, hWo, hi, fun v hv => ?_⟩
  change c (a ∘ (sample ∘ v)) - cob u (sample ∘ v) = 0
  exact hu i _ (fun j => sample_mem (v j) i (ne_of_gt (hv j)))

omit [TopologicalSpace X] [CompactSpace X] in
theorem sample_small {Y : Type*} [PseudoMetricSpace Y] (a : X → Y) (ε : ℝ)
    (hsmall : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist (a x) (a y) < ε) :
    ∀ y : (nerve U).space, ∃ W : Set (nerve U).space, IsOpen W ∧ y ∈ W ∧
      ∀ z ∈ W, ∀ w ∈ W, dist (a (sample z)) (a (sample w)) < ε := by
  intro y
  obtain ⟨i, hi⟩ := nerve_exists_pos y
  let W : Set (nerve U).space := {z | 0 < (z : Fin m → ℝ) i}
  have hWo : IsOpen W := isOpen_lt continuous_const
    ((continuous_apply i).comp continuous_subtype_val)
  refine ⟨W, hWo, hi, fun z hz w hw => ?_⟩
  exact hsmall i _ (sample_mem z i (ne_of_gt hz)) _ (sample_mem w i (ne_of_gt hw))

end

end Submission.Obl.hs304_as_polyhedral_refinement
