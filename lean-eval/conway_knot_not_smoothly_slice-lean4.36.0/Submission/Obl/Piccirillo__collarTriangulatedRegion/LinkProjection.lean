-- Adapted from this LOT tree, o061/x0253, Submission/Obl/Piccirillo__fillPolyhedralExterior/LinkProjection.lean at 9aeef6f.
import Mathlib
import ChallengeDeps

/-! A plane section of the cones on a cyclic family of triangular faces. -/

noncomputable section
open Set Geometry LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__collarTriangulatedRegion

abbrev LinkPlane := EuclideanSpace ℝ (Fin 2)

/-- Place a point of the plane at height one. -/
def linkLift (q : LinkPlane) : R3 := WithLp.toLp 2 ![q 0, q 1, 1]

/-- The planar coordinates where the ray through a vertex meets height one. -/
def linkProject (v : R3) : LinkPlane := WithLp.toLp 2 ![v 0 / v 2, v 1 / v 2]

private theorem lift_project (v : R3) (hv : v 2 ≠ 0) :
    linkLift (linkProject v) = (v 2)⁻¹ • v := by
  ext i
  fin_cases i <;> simp [linkLift, linkProject, div_eq_inv_mul, hv]

private theorem project_scaled_lift (q : LinkPlane) {r : ℝ} (hr : r ≠ 0) :
    linkProject (r • linkLift q) = q := by
  ext i
  fin_cases i <;> simp [linkProject, linkLift, hr]

private theorem scaled_lift_ne_zero (q : LinkPlane) {r : ℝ} (hr : r ≠ 0) :
    r • linkLift q ≠ 0 := by
  intro he
  have hh := congrArg (fun x : R3 => x 2) he
  simp [linkLift, hr] at hh

private theorem lift_mem_spoke {v : R3} (hv : 0 < v 2) {r : ℝ} (hr : 0 ≤ r) (hle : r ≤ v 2) :
    r • linkLift (linkProject v) ∈ segment ℝ 0 v := by
  rw [lift_project v hv.ne', smul_smul]
  refine ⟨1 - r * (v 2)⁻¹, r * (v 2)⁻¹, ?_, by positivity, by ring, by simp⟩
  rw [← div_eq_mul_inv, sub_nonneg, div_le_one hv]
  exact hle

private theorem project_of_mem_spoke {v : R3} {q : LinkPlane} {r : ℝ}
    (hr : 0 < r) (h : r • linkLift q ∈ segment ℝ 0 v) : q = linkProject v := by
  obtain ⟨a,b,_,_,_,he⟩ := h
  rw [smul_zero, zero_add] at he
  have hheight : b * v 2 = r := by
    simpa [linkLift] using congrArg (fun x : R3 => x 2) he
  have hb : b ≠ 0 := fun hz => hr.ne' (by simpa [hz] using hheight.symm)
  rw [← project_scaled_lift q hr.ne', ← he]
  ext i
  fin_cases i <;> simp [linkProject, mul_div_mul_left _ _ hb]

private theorem lift_mem_triangle {v w : R3} (hv : 0 < v 2) (hw : 0 < w 2)
    {r : ℝ} (hr : 0 ≤ r) (hrv : r ≤ v 2) (hrw : r ≤ w 2) {q : LinkPlane}
    (hq : q ∈ segment ℝ (linkProject v) (linkProject w)) :
    r • linkLift q ∈ convexHull ℝ ({0,v,w} : Set R3) := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hq
  have hmem (z : R3) (hz : 0 < z 2) (hrz : r ≤ z 2) (h : z ∈ ({0,v,w} : Set R3)) :
      r • linkLift (linkProject z) ∈ convexHull ℝ ({0,v,w} : Set R3) :=
    (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ h) (lift_mem_spoke hz hr hrz)
  have hlift : linkLift (a • linkProject v + b • linkProject w) =
      a • linkLift (linkProject v) + b • linkLift (linkProject w) := by
    ext i
    fin_cases i <;> simp [linkLift, hab]
  rw [hlift, smul_add, smul_comm r a, smul_comm r b]
  exact convex_convexHull ℝ _ (hmem v hv hrv (by simp)) (hmem w hw hrw (by simp)) ha hb hab

private theorem spoke_inter {α : Type*} (o a b : α) (h : a ≠ b) :
    ({o,a} : Set α) ∩ {o,b} ⊆ {o} := by
  simp only [subset_def, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
  grind only

private theorem adjacent_inter {α : Type*} (o a b c : α) (h : a ≠ c) :
    ({o,a,b} : Set α) ∩ {o,b,c} ⊆ {o,b} := by
  simp only [subset_def, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
  grind only

private theorem separated_inter {α : Type*} (o a b c d : α)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ({o,a,b} : Set α) ∩ {o,c,d} ⊆ {o} := by
  simp only [subset_def, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
  grind only

/-- Radial projection of a cyclic fan is a simple plane polygon. The three
intersection conditions are the fields of a planar polygonal circle. The
height bound is uniform over its whole carrier, including every edge. -/
theorem projected_link_polygon {m : ℕ} (J : SimplicialComplex ℝ R3)
    (v : ZMod (m+3) → R3) (hi : Function.Injective v) (hz : ∀ i, 0 < v i 2)
    (hJ : ∀ i, ({0, v i, v (i+1)} : Finset R3) ∈ J.faces) :
    let p := linkProject ∘ v
    Function.Injective p ∧
      (∀ i, p i ≠ p (i+1)) ∧
      (∀ i, segment ℝ (p i) (p (i+1)) ∩ segment ℝ (p (i+1)) (p (i+2)) = {p (i+1)}) ∧
      (∀ i j, i ≠ j → i ≠ j+1 → j ≠ i+1 →
        segment ℝ (p i) (p (i+1)) ∩ segment ℝ (p j) (p (j+1)) = ∅) ∧
      ∃ ε > (0 : ℝ), ∀ q ∈ ⋃ i, segment ℝ (p i) (p (i+1)),
        ∀ t ∈ Icc (0 : ℝ) ε, t • linkLift q ∈ J.space := by
  classical
  let I := ZMod (m+3)
  let p := linkProject ∘ v
  change Function.Injective p ∧ _
  let T (i : I) : Finset R3 := {0,v i,v (i+1)}
  let E (i : I) : Finset R3 := {0,v i}
  have hE (i) : E i ∈ J.faces := J.down_closed (hJ i) (by simp [E]) (by simp [E])
  obtain ⟨k, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun i : I => v i 2)
    Finset.univ_nonempty
  let ε := v k 2
  have hε : 0 < ε := hz k
  have hle (i : I) : ε ≤ v i 2 := hmin i (Finset.mem_univ _)
  have hspoke (i : I) : ε • linkLift (p i) ∈ convexHull ℝ (E i : Set R3) := by
    simpa [p,E,convexHull_pair] using lift_mem_spoke (hz i) hε.le (hle i)
  have htri (i : I) {q : LinkPlane} (hq : q ∈ segment ℝ (p i) (p (i+1)))
      {t : ℝ} (ht : t ∈ Icc 0 ε) : t • linkLift q ∈ convexHull ℝ (T i : Set R3) := by
    simpa [T] using lift_mem_triangle (hz i) (hz (i+1)) ht.1 (ht.2.trans (hle _))
      (ht.2.trans (hle _)) hq
  have hpi : Function.Injective p := by
    intro i j he
    by_contra hn
    have hh := J.inter_subset_convexHull (hE i) (hE j)
      ⟨hspoke i, he.symm ▸ hspoke j⟩
    have hass : ((E i : Set R3) ∩ (E j : Set R3)) ⊆ {0} := by
      simpa only [E,Finset.coe_insert,Finset.coe_singleton] using spoke_inter 0 _ _ (hi.ne hn)
    exact scaled_lift_ne_zero (p i) hε.ne' (by simpa using convexHull_mono hass hh)
  have hnz {d : ℕ} (hd : 0 < d) (hd' : d < m+3) : (d : ZMod (m+3)) ≠ 0 :=
    fun he => Nat.not_dvd_of_pos_of_lt hd hd' ((ZMod.natCast_eq_zero_iff d (m+3)).mp he)
  have hone : (1 : I) ≠ 0 := hnz (d := 1) (by decide) (by omega)
  have htwo : (2 : I) ≠ 0 := hnz (d := 2) (by decide) (by omega)
  have hstep (i : I) : i ≠ i+1 := by simpa using hone
  have hskip (i : I) : i ≠ i+2 := by simpa using htwo
  refine ⟨hpi, fun i => hpi.ne (hstep i), ?_, ?_, ε, hε, ?_⟩
  · intro i
    have hnext : (i+1)+1 = i+2 := by ring
    apply Subset.antisymm
    swap
    · apply singleton_subset_iff.mpr
      exact ⟨right_mem_segment .., left_mem_segment ..⟩
    rintro q ⟨h₁,h₂⟩
    have hh := J.inter_subset_convexHull (hJ i) (hJ (i+1))
      ⟨htri i h₁ ⟨hε.le,le_rfl⟩, htri (i+1) (hnext.symm ▸ h₂) ⟨hε.le,le_rfl⟩⟩
    have hass : ((T i : Set R3) ∩ (T (i+1) : Set R3)) ⊆ {0,v (i+1)} := by
      simpa only [T,Finset.coe_insert,Finset.coe_singleton,hnext] using
        adjacent_inter 0 (v i) (v (i+1)) (v (i+2)) (hi.ne (hskip i))
    apply project_of_mem_spoke hε
    simpa [convexHull_pair] using convexHull_mono hass hh
  · intro i j hij hip hjp
    apply eq_empty_iff_forall_notMem.mpr
    rintro q ⟨h₁,h₂⟩
    have hh := J.inter_subset_convexHull (hJ i) (hJ j)
      ⟨htri i h₁ ⟨hε.le,le_rfl⟩,htri j h₂ ⟨hε.le,le_rfl⟩⟩
    have hass : ((T i : Set R3) ∩ (T j : Set R3)) ⊆ {0} := by
      simpa only [T,Finset.coe_insert,Finset.coe_singleton] using
        separated_inter 0 _ _ _ _ (hi.ne hij) (hi.ne hip) (hi.ne hjp.symm)
          (hi.ne (show i+1 ≠ j+1 from fun he => hij (add_right_cancel he)))
    exact scaled_lift_ne_zero q hε.ne' (by simpa using convexHull_mono hass hh)
  · intro q hq t ht
    obtain ⟨i,hi⟩ := mem_iUnion.mp hq
    exact J.convexHull_subset_space (hJ i) (htri i hi ht)

/-- The same section in the cyclic vertex indexing supplied by a graph cycle. -/
theorem polygon_of_triangle_cycle (J : SimplicialComplex ℝ R3) {n : ℕ} (hn : 3 ≤ n)
    (v : Fin n → R3) (hi : Function.Injective v) (hz : ∀ i, 0 < v i 2)
    (hJ : ∀ i, ({0, v i, v ⟨(i.val+1)%n, Nat.mod_lt _ (by omega)⟩} : Finset R3) ∈ J.faces) :
    ∃ p : ZMod n → LinkPlane, Function.Injective p ∧
      (∀ i, p i ≠ p (i+1)) ∧
      (∀ i, segment ℝ (p i) (p (i+1)) ∩ segment ℝ (p (i+1)) (p (i+2)) = {p (i+1)}) ∧
      (∀ i j, i ≠ j → i ≠ j+1 → j ≠ i+1 →
        segment ℝ (p i) (p (i+1)) ∩ segment ℝ (p j) (p (j+1)) = ∅) ∧
      ∃ ε > (0 : ℝ), ∀ q ∈ ⋃ i, segment ℝ (p i) (p (i+1)),
        ∀ t ∈ Icc (0 : ℝ) ε, t • linkLift q ∈ J.space := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  let u : ZMod (m+3) → R3 := v
  refine ⟨linkProject ∘ u, projected_link_polygon J u hi hz (fun i => ?_)⟩
  convert hJ i using 1
  rfl

end Submission.Obl.Piccirillo__collarTriangulatedRegion
