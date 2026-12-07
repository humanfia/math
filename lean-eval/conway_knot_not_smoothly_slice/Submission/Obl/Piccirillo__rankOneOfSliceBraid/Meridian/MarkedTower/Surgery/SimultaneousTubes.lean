-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/SimultaneousTubes.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/SimultaneousTubes.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/SimultaneousTubes.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.ResolveSeams

/-! Independent corner shifts in disjoint neighborhoods of every physical double curve. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function Topology
open ProjectedTube (sideOf)

noncomputable section

structure DisjointTubes (I Y E : Type*) [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : Y → E) where
  core : I → Set Y
  support : I → Set Y
  width : I → ℝ
  radius : I → ℝ
  small : ∀ i, radius i ≤ width i
  positive : ∀ i, 0 < radius i
  chart : ∀ i, ProjectedTube q (core i) (support i) (width i)
  closed : ∀ i, IsClosed (support i)
  disjoint : Pairwise (fun i j => Disjoint (support i) (support j))
  wall : ∀ i (x : support i), x.val ∈ frontier (support i) → radius i ≤ radial ((chart i).chart.symm x).val.2

namespace DisjointTubes

variable {I X X' Y E : Type*} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E] {q : Y → E}
    (T : DisjointTubes I Y E q)

def move (s : I → X → Bool) (f : X → Y) (x : X) : Y := by
  classical
  exact if h : ∃ i, f x ∈ T.support i then
    (T.chart h.choose).shift (T.small h.choose) (s h.choose x) (f x) else f x

theorem move_in (s : I → X → Bool) (f : X → Y) {x : X} (i : I) (hx : f x ∈ T.support i) :
    T.move s f x = (T.chart i).shift (T.small i) (s i x) (f x) := by
  let h : ∃ j, f x ∈ T.support j := ⟨i,hx⟩
  rw [move,dite_eq_left h]
  have eq : h.choose = i := by_contra fun ne => disjoint_left.mp (T.disjoint ne) h.choose_spec hx
  exact congrArg (fun j => (T.chart j).shift (T.small j) (s j x) (f x)) eq

theorem move_out (s : I → X → Bool) (f : X → Y) {x : X} (hx : ∀ i, f x ∉ T.support i) :
    T.move s f x = f x := dite_eq_right (by simpa using hx)

theorem move_mem_iff (s : I → X → Bool) (f : X → Y) (i : I) (x : X) :
    T.move s f x ∈ T.support i ↔ f x ∈ T.support i := by
  by_cases hx : ∃ j, f x ∈ T.support j
  · obtain ⟨j,hj⟩ := hx
    rw [T.move_in s f j hj]
    have mem := ((T.chart j).shift_mem_iff (T.small j) (s j x) (f x)).mpr hj
    by_cases eq : i = j
    · subst j
      exact iff_of_true mem hj
    · exact iff_of_false (fun h => disjoint_left.mp (T.disjoint eq) h mem)
        (fun h => disjoint_left.mp (T.disjoint eq) h hj)
  · rw [T.move_out s f (not_exists.mp hx)]

/-- All coincidences of already marked regions can be read before beveling,
together with their quadrant labels in the unique tube that contains them. -/
theorem move_fibers (s : I → X → Bool) (t : I → X' → Bool) (f : X → Y) (g : X' → Y) (x : X) (y : X')
    (first : ∀ i (h : f x ∈ T.support i), ∃ u, ((T.chart i).chart.symm ⟨f x,h⟩).val.2 = crossingBranch 0 (s i x) u)
    (second : ∀ i (h : g y ∈ T.support i), ∃ u, ((T.chart i).chart.symm ⟨g y,h⟩).val.2 = crossingBranch 0 (t i y) u) :
    T.move s f x = T.move t g y ↔ f x = g y ∧ ∀ i, f x ∈ T.support i → s i x = t i y := by
  constructor
  · intro eq
    have labels (i : I) (hi : f x ∈ T.support i) : f x = g y ∧ s i x = t i y := by
      have hy := (T.move_mem_iff t g i y).mp (eq ▸ (T.move_mem_iff s f i x).mpr hi)
      obtain ⟨u,hu⟩ := first i hi
      obtain ⟨v,hv⟩ := second i hy
      obtain ⟨same,which⟩ := (T.chart i).shift_fiber_on_rays (T.small i) (T.positive i) (s i x) (t i y)
        ⟨f x,hi⟩ ⟨g y,hy⟩ hu hv ((T.move_in s f i hi).symm.trans (eq.trans (T.move_in t g i hy)))
      exact ⟨congrArg Subtype.val same,which⟩
    refine ⟨?_,fun i hi => (labels i hi).2⟩
    by_cases hx : ∃ i, f x ∈ T.support i
    · obtain ⟨i,hi⟩ := hx
      exact (labels i hi).1
    · have other : ∀ i, g y ∉ T.support i := fun i hi => hx ⟨i,(T.move_mem_iff s f i x).mp
          (eq ▸ (T.move_mem_iff t g i y).mpr hi)⟩
      exact (T.move_out s f (not_exists.mp hx)).symm.trans (eq.trans (T.move_out t g other))
  · rintro ⟨eq,label⟩
    by_cases hx : ∃ i, f x ∈ T.support i
    · obtain ⟨i,hi⟩ := hx
      rw [T.move_in s f i hi,T.move_in t g i (eq ▸ hi),label i hi,eq]
    · rw [T.move_out s f (not_exists.mp hx),T.move_out t g (fun i hy => hx ⟨i,eq ▸ hy⟩),eq]

theorem move_continuous [Finite I] [TopologicalSpace X] (s : I → X → Bool) (f : X → Y) (cf : Continuous f)
    (piece : ∀ i, Continuous (fun x => (T.chart i).shift (T.small i) (s i x) (f x))) : Continuous (T.move s f) := by
  let S : Option I → Set X
    | none => f ⁻¹' (⋃ i, interior (T.support i))ᶜ
    | some i => f ⁻¹' T.support i
  have closed (i : Option I) : IsClosed (S i) := by
    cases i with
    | none => exact (isOpen_iUnion fun _ => isOpen_interior).isClosed_compl.preimage cf
    | some i => exact (T.closed i).preimage cf
  have cover (x : X) : ∃ i, x ∈ S i := by
    by_cases h : ∃ i, f x ∈ interior (T.support i)
    · obtain ⟨i,hi⟩ := h
      exact ⟨some i,show f x ∈ T.support i from interior_subset hi⟩
    · exact ⟨none,fun hit => h (mem_iUnion.mp hit)⟩
  apply (locallyFinite_of_finite S).continuous (iUnion_eq_univ_iff.mpr cover) closed
  intro i
  cases i with
  | none =>
    apply cf.continuousOn.congr
    intro x hx
    by_cases hit : ∃ i, f x ∈ T.support i
    · obtain ⟨i,hi⟩ := hit
      apply (T.move_in s f i hi).trans
      exact (T.chart i).shift_fixed_at (T.small i) (s i x) ⟨f x,hi⟩ (T.wall i _
        ⟨subset_closure hi,fun inside => hx (mem_iUnion.mpr ⟨i,inside⟩)⟩)
    · exact T.move_out s f (not_exists.mp hit)
  | some i => exact (piece i).continuousOn.congr (fun _ hx => T.move_in s f i hx)

theorem move_formulas [Finite I] {V : Type*} [AddCommGroup V] [Module ℝ V] (s : I → X → Bool) (f : X → Y)
    (parameter : X → V) (old : ∃ F : Finset (V →ᵃ[ℝ] E), ∀ x, ∃ L ∈ F, q (f x) = L (parameter x)) :
    ∃ F : Finset (V →ᵃ[ℝ] E), ∀ x, ∃ L ∈ F, q (T.move s f x) = L (parameter x) := by
  classical
  let := Fintype.ofFinite I
  choose G hG using fun i => (T.chart i).shift_physical_formulas (T.small i)
  obtain ⟨F,hF⟩ := old
  let all := Finset.univ.biUnion (fun i => Finset.univ.biUnion (G i))
  refine ⟨F ∪ Finset.image₂ AffineMap.comp all F,fun x => ?_⟩
  obtain ⟨M,hM,base⟩ := hF x
  by_cases h : ∃ i, f x ∈ T.support i
  · obtain ⟨i,hi⟩ := h
    obtain ⟨L,hL,localEq⟩ := hG i (s i x) (f x)
    have member : L ∈ all := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,hL⟩⟩
    refine ⟨_,Finset.mem_union_right _ (Finset.mem_image₂.mpr ⟨L,member,M,hM,rfl⟩),?_⟩
    rw [T.move_in s f i hi]
    exact localEq.trans (congrArg L base)
  · exact ⟨M,Finset.mem_union_left _ hM,(congrArg q (T.move_out s f (not_exists.mp h))).trans base⟩

end DisjointTubes
end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
