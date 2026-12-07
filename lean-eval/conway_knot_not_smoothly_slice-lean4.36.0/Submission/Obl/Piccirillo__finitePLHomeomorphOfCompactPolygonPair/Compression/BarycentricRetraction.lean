-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/BarycentricRetraction.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.RelativeApproximation

/-! Barycentric projection onto a full subcomplex. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Metric Geometry LeanEval.KnotTheory

private theorem space_compact_of_faces {K : SimplicialComplex ℝ R3} (fin : K.faces.Finite) :
    IsCompact K.space :=
  fin.isCompact_biUnion (fun s _ => s.finite_toSet.isCompact_convexHull ℝ)

private theorem continuous_interpolation (K : SimplicialComplex ℝ R3) (fin : K.faces.Finite)
    (v : R3 → R3) : ∃ g : C(R3,R3), ∀ s ∈ K.faces, ∃ L : R3 →ᵃ[ℝ] R3,
      EqOn g L (convexHull ℝ (s : Set R3)) ∧ EqOn L v (s : Set R3) := by
  obtain ⟨f,hf⟩ := interpolate_complex K v
  have aff := affineOnPolytopes_of_faces fin (fun s hs => (hf s hs).imp (fun _ h => h.1))
  obtain ⟨g,hg⟩ := extend_continuous_R3 (space_compact_of_faces fin).isClosed aff.continuousOn
  exact ⟨g,fun s hs => (hf s hs).imp (fun L h =>
    ⟨(hg.mono (K.convexHull_subset_space hs)).trans h.1,h.2⟩)⟩

/-- Normalized sums of the barycentric coordinates on selected vertices.
Before normalization, both data are affine on each simplex. -/
structure MarkedWeights (K : SimplicialComplex ℝ R3) (S : Set R3) where
  weight : C(R3,ℝ)
  numerator : C(R3,R3)
  formulas : ∀ s ∈ K.faces, ∃ (W : R3 →ᵃ[ℝ] ℝ) (N : R3 →ᵃ[ℝ] R3),
    EqOn weight W (convexHull ℝ (s : Set R3)) ∧ EqOn numerator N (convexHull ℝ (s : Set R3)) ∧
    (∀ v ∈ s, v ∈ S → W v = 1 ∧ N v = v) ∧ (∀ v ∈ s, v ∉ S → W v = 0 ∧ N v = 0)

theorem markedWeights_nonempty (K : SimplicialComplex ℝ R3) (fin : K.faces.Finite) (S : Set R3) :
    Nonempty (MarkedWeights K S) := by
  classical
  let unit : R3 := WithLp.toLp 2 ![1,0,0]
  let A (x : R3) := if x ∈ S then unit else 0
  let B (x : R3) := if x ∈ S then x else 0
  obtain ⟨w,hw⟩ := continuous_interpolation K fin A
  obtain ⟨n,hn⟩ := continuous_interpolation K fin B
  let π := (EuclideanSpace.proj (0 : Fin 3) (𝕜 := ℝ)).toLinearMap.toAffineMap
  refine ⟨⟨⟨fun x => w x 0,(EuclideanSpace.proj 0).continuous.comp w.continuous⟩,n,?_⟩⟩
  intro s hs
  obtain ⟨L,wL,La⟩ := hw s hs
  obtain ⟨M,nM,Mb⟩ := hn s hs
  refine ⟨π.comp L,M,fun _ hx => congrArg (fun z : R3 => z 0) (wL hx),nM,?_,?_⟩
  · intro v hv hm
    have hu : L v = unit := (La hv).trans (ite_eq_left hm)
    exact ⟨congrArg (fun z : R3 => z 0) hu,(Mb hv).trans (ite_eq_left hm)⟩
  · intro v hv hm
    have hz : L v = 0 := (La hv).trans (ite_eq_right hm)
    exact ⟨congrArg (fun z : R3 => z 0) hz,(Mb hv).trans (ite_eq_right hm)⟩

namespace MarkedWeights

variable {K : SimplicialComplex ℝ R3} {S : Set R3} (B : MarkedWeights K S)

theorem marked_face {s : Finset R3} (hs : s ∈ K.faces) (sub : (s : Set R3) ⊆ S)
    {x : R3} (hx : x ∈ convexHull ℝ (s : Set R3)) : B.weight x = 1 ∧ B.numerator x = x := by
  obtain ⟨W,N,hW,hN,m,_⟩ := B.formulas s hs
  have a : EqOn W (AffineMap.const ℝ R3 (1 : ℝ)) (s : Set R3) := fun v hv => (m v hv (sub hv)).1
  have b : EqOn N (AffineMap.id ℝ R3) (s : Set R3) := fun v hv => (m v hv (sub hv)).2
  exact ⟨(hW hx).trans (AffineMap.eqOn_affineSpan a (convexHull_subset_affineSpan _ hx)),
    (hN hx).trans (AffineMap.eqOn_affineSpan b (convexHull_subset_affineSpan _ hx))⟩

theorem unmarked_face {s : Finset R3} (hs : s ∈ K.faces) (dis : Disjoint (s : Set R3) S)
    {x : R3} (hx : x ∈ convexHull ℝ (s : Set R3)) : B.weight x = 0 := by
  obtain ⟨W,_,hW,_,_,m⟩ := B.formulas s hs
  have a : EqOn W (AffineMap.const ℝ R3 (0 : ℝ)) (s : Set R3) := fun v hv =>
    (m v hv (fun hh => Set.disjoint_left.mp dis hv hh)).1
  exact (hW hx).trans (AffineMap.eqOn_affineSpan a (convexHull_subset_affineSpan _ hx))

theorem bounds {x : R3} (hx : x ∈ K.space) : B.weight x ∈ Icc 0 1 := by
  obtain ⟨s,hs,hm⟩ := K.mem_space_iff.mp hx
  obtain ⟨W,_,hW,_,m,n⟩ := B.formulas s hs
  rw [hW hm]
  apply (convexHull_min (t := W ⁻¹' Icc (0:ℝ) 1) _ ((convex_Icc ..).affine_preimage W)) hm
  intro v hv
  by_cases hh : v ∈ S
  · change W v ∈ Icc 0 1
    rw [(m v hv hh).1]
    exact ⟨zero_le_one,le_rfl⟩
  · change W v ∈ Icc 0 1
    rw [(n v hv hh).1]
    exact ⟨le_rfl,zero_le_one⟩

private theorem affine_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : R3 →ᵃ[ℝ] E) (s : Finset R3) (w : R3 → ℝ) (hw : ∑ p ∈ s, w p = 1)
    {x : R3} (hx : s.centerMass w id = x) : L x = ∑ p ∈ s, w p • L p := by
  have eq : s.affineCombination ℝ id w = x := by
    simpa only [s.affineCombination_eq_linear_combination id w hw,s.centerMass_eq_of_sum_1 id hw] using hx
  rw [← eq,s.map_affineCombination _ _ hw L,s.affineCombination_eq_linear_combination _ _ hw]
  rfl

/-- At a point of positive marked weight the normalized numerator belongs
to the face spanned by the marked vertices of each simplex containing it. -/
theorem normalized_in_face {s : Finset R3} (hs : s ∈ K.faces) {x : R3}
    (hx : x ∈ convexHull ℝ (s : Set R3)) (pos : 0 < B.weight x) :
    (B.weight x)⁻¹ • B.numerator x ∈ convexHull ℝ ((s : Set R3) ∩ S) := by
  classical
  obtain ⟨W,N,hW,hN,m,n⟩ := B.formulas s hs
  obtain ⟨w,wn,wo,wx⟩ := Finset.mem_convexHull.mp hx
  let t := s.filter (· ∈ S)
  have mass : B.weight x = ∑ p ∈ t, w p := by
    rw [hW hx,affine_sum W s w wo wx,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases mem : p ∈ S
    · simp [mem,(m p hp mem).1]
    · simp [mem,(n p hp mem).1]
  have sum : B.numerator x = ∑ p ∈ t, w p • p := by
    rw [hN hx,affine_sum N s w wo wx,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases mem : p ∈ S
    · simp [mem,(m p hp mem).2]
    · simp [mem,(n p hp mem).2]
  have center := t.centerMass_mem_convexHull (fun p hp => wn p (Finset.mem_filter.mp hp).1)
    (mass ▸ pos) (fun p hp => show id p ∈ (s : Set R3) ∩ S from Finset.mem_filter.mp hp)
  exact mass.symm ▸ sum.symm ▸ center

/-- Project to the selected face by dividing by its total barycentric weight. -/
def project (x : R3) : R3 := (B.weight x)⁻¹ • B.numerator x

theorem project_mem {s : Finset R3} (hs : s ∈ K.faces) {x : R3}
    (hx : x ∈ convexHull ℝ (s : Set R3)) (pos : 0 < B.weight x) :
    B.project x ∈ convexHull ℝ (s : Set R3) :=
  convexHull_mono inter_subset_left (B.normalized_in_face hs hx pos)

theorem project_selected
    (full : ∀ s ∈ K.faces, (s : Set R3) ⊆ S → convexHull ℝ (s : Set R3) ⊆ S)
    {x : R3} (hx : x ∈ K.space) (pos : 0 < B.weight x) : B.project x ∈ S := by
  classical
  obtain ⟨s,hs,hxs⟩ := K.mem_space_iff.mp hx
  let t := s.filter (· ∈ S)
  have eq : (t : Set R3) = (s : Set R3) ∩ S := by ext; simp [t]
  have hp := B.normalized_in_face hs hxs pos
  rw [← eq] at hp
  have ne : t.Nonempty := by
    by_contra! he
    simp [he] at hp
  have sub : (t : Set R3) ⊆ S := eq.symm ▸ inter_subset_right
  exact full t (K.down_closed hs (Finset.filter_subset ..) ne) sub hp

theorem weight_project_on {x : R3}
    (hit : ∃ s ∈ K.faces, (s : Set R3) ⊆ S ∧ x ∈ convexHull ℝ (s : Set R3)) :
    B.weight x = 1 ∧ B.project x = x := by
  obtain ⟨s,hs,hsub,hx⟩ := hit
  obtain ⟨w,n⟩ := B.marked_face hs hsub hx
  exact ⟨w,by simp [project,w,n]⟩

/-- On any positive superlevel below one the straight-line homotopy to the
marked barycenter stays in that superlevel and fixes the selected subspace. -/
theorem superlevel_retract
    (full : ∀ s ∈ K.faces, (s : Set R3) ⊆ S → convexHull ℝ (s : Set R3) ⊆ S)
    (marked : ∀ x ∈ S, ∃ s ∈ K.faces, (s : Set R3) ⊆ S ∧ x ∈ convexHull ℝ (s : Set R3))
    {a : ℝ} (ha : 0 ≤ a) (h1 : a < 1) :
    ∃ (inc : S ⊆ K.space ∩ {x | a < B.weight x})
      (r : C(↥(K.space ∩ {x | a < B.weight x}), S)),
      r.comp (ContinuousMap.inclusion inc) = .id S ∧
      ((ContinuousMap.inclusion inc).comp r).HomotopicRel (.id _) (Subtype.val ⁻¹' S) := by
  let V := K.space ∩ {x | a < B.weight x}
  have sel {x : R3} (hx : x ∈ S) := B.weight_project_on (marked x hx)
  have inc : S ⊆ V := by
    intro x hx
    obtain ⟨s,hs,_,hxs⟩ := marked x hx
    exact ⟨K.convexHull_subset_space hs hxs,show a < B.weight x by rw [(sel hx).1]; exact h1⟩
  let r : C(V,S) := ⟨fun x => ⟨B.project x.val,B.project_selected full x.property.1 (ha.trans_lt x.property.2)⟩,
    (((B.weight.continuous.comp continuous_subtype_val).inv₀ (fun x : V =>
      (ha.trans_lt x.property.2).ne')).smul (B.numerator.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  let h (p : unitInterval × V) := AffineMap.lineMap (k := ℝ) (r p.2).val p.2.val (p.1 : ℝ)
  have inside (p : unitInterval × V) : h p ∈ V := by
    obtain ⟨s,hs,hxs⟩ := K.mem_space_iff.mp p.2.property.1
    have proj := B.project_mem hs hxs (ha.trans_lt p.2.property.2)
    have mem := (convex_convexHull ℝ (s : Set R3)).segment_subset proj hxs
      (lineMap_mem_segment ℝ (B.project p.2.val) p.2.val p.1.property)
    refine ⟨K.convexHull_subset_space hs mem,?_⟩
    obtain ⟨W,_,w,_,_,_⟩ := B.formulas s hs
    change a < B.weight (AffineMap.lineMap (B.project p.2.val) p.2.val (p.1 : ℝ))
    have wone : B.weight (B.project p.2.val) = 1 := (sel (r p.2).property).1
    rw [w mem,W.apply_lineMap,← w proj,← w hxs,wone]
    exact (convex_Ioi a).segment_subset h1 p.2.property.2
      (lineMap_mem_segment ℝ (1:ℝ) (B.weight p.2.val) p.1.property)
  refine ⟨inc,r,ContinuousMap.ext (fun x => Subtype.ext (sel x.property).2),⟨?_⟩⟩
  exact {
    toFun := fun p => ⟨h p,inside p⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      dsimp [h,AffineMap.lineMap_apply_module]
      fun_prop
    map_zero_left := fun x => Subtype.ext (AffineMap.lineMap_apply_zero ..)
    map_one_left := fun x => Subtype.ext (AffineMap.lineMap_apply_one ..)
    prop' := by
      intro t x hx
      apply Subtype.ext
      change AffineMap.lineMap (B.project x.val) x.val (t : ℝ) = B.project x.val
      rw [(sel hx).2,AffineMap.lineMap_same_apply] }

end MarkedWeights
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
