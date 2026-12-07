-- From this obligation, o022 session x0272, commit b265d97.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SelectorCells
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.FormulaAlgebra
import Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL.Geometry
import Submission.Lib.PolygonSubdivision

open LeanEval.KnotTheory Set Function AffineMap Submission.Lib.PolygonSubdivision

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

abbrev HalfSpaceCut := R3 →ᵃ[ℝ] ℝ

theorem oneSide_segment (L : HalfSpaceCut) (a b : R3) :
    OnOneSide L (segment ℝ a b) ↔ (0 ≤ L a ∧ 0 ≤ L b) ∨ (L a ≤ 0 ∧ L b ≤ 0) := by
  constructor
  · intro h
    exact h.imp (fun k => ⟨k a (left_mem_segment ..),k b (right_mem_segment ..)⟩)
      (fun k => ⟨k a (left_mem_segment ..),k b (right_mem_segment ..)⟩)
  · intro h
    rw [← convexHull_pair]
    exact OnOneSide.hull (h.imp (fun ⟨u,v⟩ x hx => (hx.elim (fun e => e ▸ u) (fun e => e ▸ v)))
      (fun ⟨u,v⟩ x hx => hx.elim (fun e => e ▸ u) (fun e => e ▸ v)))

private theorem zero_on_open_segment {L : HalfSpaceCut} {a b x : R3}
    (side : OnOneSide L (segment ℝ a b)) (hx : x ∈ openSegment ℝ a b) :
    L x = 0 ↔ L a = 0 ∧ L b = 0 := by
  obtain ⟨s,hs,rfl⟩ := (openSegment_eq_image_lineMap ℝ a b) ▸ hx
  rw [apply_lineMap,lineMap_apply_module,smul_eq_mul,smul_eq_mul]
  have h := (oneSide_segment ..).mp side
  have hp : 0 < 1 - s := sub_pos.mpr hs.2
  constructor
  · intro e
    rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · have hz := (add_eq_zero_iff_of_nonneg (mul_nonneg hp.le ha) (mul_nonneg hs.1.le hb)).mp e
      exact ⟨(mul_eq_zero.mp hz.1).resolve_left hp.ne', (mul_eq_zero.mp hz.2).resolve_left hs.1.ne'⟩
    · have hz : (1-s)*L a = 0 ∧ s*L b = 0 := by
        have h₀ := mul_nonpos_of_nonneg_of_nonpos hp.le ha
        have h₁ := mul_nonpos_of_nonneg_of_nonpos hs.1.le hb
        constructor <;> linarith
      exact ⟨(mul_eq_zero.mp hz.1).resolve_left hp.ne', (mul_eq_zero.mp hz.2).resolve_left hs.1.ne'⟩
  · rintro ⟨ha,hb⟩
    rw [ha,hb,mul_zero,mul_zero,zero_add]

noncomputable def traceCuts (F : Finset (R3 →ᵃ[ℝ] R3)) : Finset HalfSpaceCut := by
  classical
  exact Finset.univ.image (fun p : F × F × Fin 3 => comparison p.1.val p.2.1.val p.2.2)

/-- One affine formula works on a whole closed segment when the planes of
coordinatewise coincidence do not cut its relative interior. -/
theorem formula_on_uncut_segment {a b : R3} {f : R3 → R3}
    (cf : ContinuousOn f (segment ℝ a b)) (F : Finset (R3 →ᵃ[ℝ] R3))
    (sel : ∀ x ∈ segment ℝ a b, ∃ A ∈ F, f x = A x)
    (cuts : ∀ L ∈ traceCuts F, OnOneSide L (segment ℝ a b)) :
    ∃ A : R3 →ᵃ[ℝ] R3, EqOn f A (segment ℝ a b) := by
  classical
  let o := midpoint ℝ a b
  have ho : o ∈ openSegment ℝ a b := midpoint_mem_openSegment ..
  have inc := openSegment_subset_segment ℝ a b
  obtain ⟨A,_,hA⟩ := fixed_formula_on_cell F (convex_openSegment (𝕜 := ℝ) a b).isPreconnected
    f (cf.mono inc) (fun x hx => sel x (inc hx)) ho (fun A hA B hB y hy => by
      apply equality_of_comparisons
      intro i
      have h := cuts (comparison A B i) (Finset.mem_image_of_mem _ (Finset.mem_univ
        ((⟨A,hA⟩,⟨B,hB⟩,i) : F × F × Fin 3)))
      exact (zero_on_open_segment h ho).trans (zero_on_open_segment h hy).symm)
  exact ⟨A,hA.of_subset_closure cf A.continuous_of_finiteDimensional.continuousOn inc
    segment_subset_closure_openSegment⟩

theorem split_segment_at_cut (L : HalfSpaceCut) (a b : R3) :
    ∃ z ∈ segment ℝ a b, OnOneSide L (segment ℝ a z) ∧ OnOneSide L (segment ℝ z b) := by
  by_cases h : OnOneSide L (segment ℝ a b)
  · exact ⟨a,left_mem_segment ..,h.mono ((convex_segment ..).segment_subset
      (left_mem_segment ..) (left_mem_segment ..)),h⟩
  have ns := mt (oneSide_segment L a b).mpr h
  have cross : 0 ∈ uIcc (L a) (L b) := by
    rw [mem_uIcc]
    rcases lt_or_ge (L a) 0 with ha|ha <;> rcases lt_or_ge (L b) 0 with hb|hb <;> grind
  obtain ⟨t,ht,hz⟩ := intermediate_value_uIcc (f := L.comp (lineMap a b))
    (L.comp (lineMap a b)).continuous_of_finiteDimensional.continuousOn
    (show 0 ∈ uIcc ((L.comp (lineMap a b)) 0) ((L.comp (lineMap a b)) 1) by simpa using cross)
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa using ht
  let z := lineMap a b t
  have zero : L z = 0 := hz
  refine ⟨z,lineMap_mem_segment _ _ _ ht',(oneSide_segment ..).mpr ?_,(oneSide_segment ..).mpr ?_⟩
  · rcases le_total 0 (L a) with u|u
    exacts [Or.inl ⟨u,zero.ge⟩, Or.inr ⟨u,zero.le⟩]
  · rcases le_total 0 (L b) with u|u
    exacts [Or.inl ⟨zero.ge,u⟩, Or.inr ⟨zero.le,u⟩]

/-- Cut a closed segment at its intersections with finitely many planes. -/
theorem segment_pieces (D : Finset HalfSpaceCut) (a b : R3) :
    ∃ J : Finset (R3 × R3), (⋃ e ∈ J, segment ℝ e.1 e.2) = segment ℝ a b ∧
      ∀ e ∈ J, ∀ L ∈ D, OnOneSide L (segment ℝ e.1 e.2) := by
  classical
  induction D using Finset.induction_on generalizing a b with
  | empty => exact ⟨{(a,b)},by simp,by simp⟩
  | insert L D _ ih =>
    obtain ⟨z,hz,hl,hr⟩ := split_segment_at_cut L a b
    obtain ⟨A,ha,hA⟩ := ih a z
    obtain ⟨B,hb,hB⟩ := ih z b
    refine ⟨A ∪ B,?_,?_⟩
    · rw [Finset.set_biUnion_union,ha,hb]
      exact Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL.split_side hz
    · intro e he M hM
      rcases Finset.mem_union.mp he with he|he
      · rcases Finset.mem_insert.mp hM with rfl|hM
        · exact hl.mono (ha ▸ fun _ hx => mem_iUnion₂.mpr ⟨e,he,hx⟩)
        · exact hA _ he _ hM
      · rcases Finset.mem_insert.mp hM with rfl|hM
        · exact hr.mono (hb ▸ fun _ hx => mem_iUnion₂.mpr ⟨e,he,hx⟩)
        · exact hB _ he _ hM

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
