-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/WeightTransversality.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.BarycentricRetraction
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.SimplicialCarriers

/-! Transversality of intermediate marked barycentric levels on a smooth
simplexwise coordinate image. A single direction works for all incident
smooth branches, including after restriction to a marked boundary face. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Metric Filter Topology Geometry LeanEval.KnotTheory

/-- Derivatives of two functions agreeing on a convex set agree along every
chord of that set, even at its boundary. -/
theorem derivative_on_chord_of_germ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {x a b : E}
    {D : Set E} (conv : Convex ℝ D) (hx : x ∈ D) (ha : a ∈ D) (hb : b ∈ D)
    {A B : E →L[ℝ] F} (df : HasFDerivAt f A x) (dg : HasFDerivAt g B x)
    (eq : f =ᶠ[𝓝[D] x] g) : A (a-b) = B (a-b) := by
  have radial (v : E) (hv : v ∈ D) : A (v-x) = B (v-x) := by
    let l := AffineMap.lineMap (k := ℝ) x v
    have dl : HasDerivAt l (v-x) 0 := AffineMap.hasDerivAt_lineMap
    have fl := (show HasFDerivAt f A (l 0) from (AffineMap.lineMap_apply_zero (k := ℝ) x v).symm ▸ df).comp_hasDerivAt 0 dl
    have gl := (show HasFDerivAt g B (l 0) from (AffineMap.lineMap_apply_zero (k := ℝ) x v).symm ▸ dg).comp_hasDerivAt 0 dl
    have atZero : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
    have into : MapsTo l (Icc (0:ℝ) 1) D :=
      fun t ht => conv.segment_subset hx hv (lineMap_mem_segment ℝ x v ht)
    have tends : Tendsto l (𝓝[Icc 0 1] 0) (𝓝[D] x) := by
      rw [← AffineMap.lineMap_apply_zero (k := ℝ) x v]
      exact dl.continuousAt.continuousWithinAt.tendsto_nhdsWithin into
    have e : f ∘ l =ᶠ[𝓝[Icc (0:ℝ) 1] 0] g ∘ l := tends.eventually eq
    have u := uniqueDiffOn_Icc (zero_lt_one' ℝ) 0 atZero
    exact (fl.hasDerivWithinAt.derivWithin u).symm.trans
      ((gl.hasDerivWithinAt.congr_of_eventuallyEq_of_mem e atZero).derivWithin u)
  rw [show a-b = (a-x)-(b-x) by abel,A.map_sub,B.map_sub,radial a ha,radial b hb]

theorem derivative_on_chord {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {x a b : E}
    {D : Set E} (conv : Convex ℝ D) (hx : x ∈ D) (ha : a ∈ D) (hb : b ∈ D)
    {A B : E →L[ℝ] F} (df : HasFDerivAt f A x) (dg : HasFDerivAt g B x)
    (eq : EqOn f g D) : A (a-b) = B (a-b) :=
  derivative_on_chord_of_germ conv hx ha hb df dg (Filter.mem_of_superset self_mem_nhdsWithin
    (fun _ hy => eq hy))

namespace MarkedWeights
variable {K : SimplicialComplex ℝ R3} {S : Set R3} (B : MarkedWeights K S)

/-- At an intermediate level the least carrier has both sorts of vertices. -/
theorem mixed_carrier {x : R3} (hx : x ∈ K.space) (h0 : 0 < B.weight x) (h1 : B.weight x < 1) :
    ∃ m ∈ K.faces, x ∈ convexHull ℝ (m : Set R3) ∧
      (∀ t ∈ K.faces, x ∈ convexHull ℝ (t : Set R3) → m ⊆ t) ∧
      (∃ a ∈ m, a ∈ S) ∧ (∃ b ∈ m, b ∉ S) := by
  classical
  obtain ⟨m,hm,inside,least⟩ := exists_minimal_carrier K hx
  refine ⟨m,hm,inside,least,?_,?_⟩
  · by_contra! none
    exact h0.ne' (B.unmarked_face hm (Set.disjoint_left.mpr (fun _ h => none _ h)) inside)
  · by_contra! all
    exact h1.ne (B.marked_face hm (fun p h => all p h) inside).1

/-- Smooth branches of a marked weight in the new coordinates share a
strict transverse direction. Every differentiable function constant on an
incident face annihilates the same direction. -/
theorem direction_in_coordinates (χ : R3 → R3) {x : R3} (hx : x ∈ K.space)
    (h0 : 0 < B.weight x) (h1 : B.weight x < 1)
    (coordinate : ∀ m ∈ K.faces, x ∈ convexHull ℝ (m : Set R3) →
      ∃ v : R3 → R3, EqOn χ v (convexHull ℝ (m : Set R3)) ∧ DifferentiableAt ℝ v x) :
    ∃ u : R3,
      (∀ (H : R3 → ℝ) (t : Finset R3), t ∈ K.faces → x ∈ convexHull ℝ (t : Set R3) →
        DifferentiableAt ℝ H (χ x) → EqOn (H ∘ χ) B.weight (convexHull ℝ (t : Set R3)) →
          fderiv ℝ H (χ x) u = 1) ∧
      ∀ (ρ : R3 → ℝ) (c : ℝ) (t : Finset R3), t ∈ K.faces → x ∈ convexHull ℝ (t : Set R3) →
        DifferentiableAt ℝ ρ (χ x) → (∀ y ∈ convexHull ℝ (t : Set R3), ρ (χ y) = c) →
          fderiv ℝ ρ (χ x) u = 0 := by
  obtain ⟨m,hm,xm,least,⟨a,am,aS⟩,⟨b,bm,bS⟩⟩ := B.mixed_carrier hx h0 h1
  obtain ⟨v,agree,dv⟩ := coordinate m hm xm
  have ax := subset_convexHull ℝ (m : Set R3) (show a ∈ (m : Set R3) from am)
  have bx := subset_convexHull ℝ (m : Set R3) (show b ∈ (m : Set R3) from bm)
  obtain ⟨W,_,form,_,wa,wb⟩ := B.formulas m hm
  let Wc : R3 →ᴬ[ℝ] ℝ := ⟨W,W.continuous_of_finiteDimensional⟩
  refine ⟨fderiv ℝ v x (a-b),?_,?_⟩
  · intro H t ht xt dH agreesH
    have sub : convexHull ℝ (m : Set R3) ⊆ convexHull ℝ (t : Set R3) := convexHull_mono (Finset.coe_subset.mpr (least t ht xt))
    have d := (show HasFDerivAt H (fderiv ℝ H (χ x)) (v x) from agree xm ▸ dH.hasFDerivAt).comp x dv.hasFDerivAt
    have same : EqOn (H ∘ v) Wc (convexHull ℝ (m : Set R3)) := by
      intro y hy
      exact (congrArg H (agree hy).symm).trans ((agreesH (sub hy)).trans (form hy))
    have chord := derivative_on_chord (convex_convexHull ℝ _) xm ax bx d Wc.hasFDerivAt same
    change fderiv ℝ H (χ x) (fderiv ℝ v x (a-b)) = W.linear (a-b) at chord
    have diff : W.linear (a-b) = W a - W b := W.linear_apply_vsub a b
    rw [chord,diff,(wa a am aS).1,(wb b bm bS).1,sub_zero]
  · intro ρ c t ht xt dρ flat
    have sub : convexHull ℝ (m : Set R3) ⊆ convexHull ℝ (t : Set R3) := convexHull_mono (Finset.coe_subset.mpr (least t ht xt))
    have d := (show HasFDerivAt ρ (fderiv ℝ ρ (χ x)) (v x) from agree xm ▸ dρ.hasFDerivAt).comp x dv.hasFDerivAt
    have same : EqOn (ρ ∘ v) (fun _ => c) (convexHull ℝ (m : Set R3)) := by
      intro y hy
      exact (congrArg ρ (agree hy).symm).trans (flat y (sub hy))
    exact derivative_on_chord (convex_convexHull ℝ _) xm ax bx d (hasFDerivAt_const c x) same

end MarkedWeights
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
