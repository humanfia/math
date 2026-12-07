-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Convex/SegmentGerm.lean, DifferentialGeometry/Topology/Planar/PolygonCorners.lean, DifferentialGeometry/Topology/Planar/CornerReanchoring.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Submission.DG.Topology.Planar.VertexRoundingProfile
import Submission.DG.Topology.Planar.CornerNormalization

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Convex/SegmentGerm.lean ======
section


open Set Metric

private theorem exists_pos_smul_sub_of_mem_segment_ne_left
    {E : Type*} [AddCommGroup E] [Module ℝ E] {a b x : E}
    (hx : x ∈ segment ℝ a b) (hxa : x ≠ a) :
    ∃ t : ℝ, 0 < t ∧ x - a = t • (b - a) := by
  obtain ⟨u, v, _, hv, huv, h⟩ := hx
  have hu : u = 1 - v := by linarith only [huv]
  have hsub : x - a = v • (b - a) := by
    rw [← h, hu]
    module
  have hvne : v ≠ 0 := by
    intro he
    rw [he, zero_smul] at hsub
    exact hxa (sub_eq_zero.mp hsub)
  exact ⟨v, lt_of_le_of_ne hv (Ne.symm hvne), hsub⟩

theorem sameRay_or_of_local_segment_subset
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    {a b c d : E} {U : Set E} (hU : IsOpen U) (haU : a ∈ U)
    (hlocal : ∀ x ∈ U, x ∈ segment ℝ a b →
      x ∈ segment ℝ a c ∪ segment ℝ a d) :
    SameRay ℝ (b - a) (c - a) ∨ SameRay ℝ (b - a) (d - a) := by
  by_cases hba : b = a
  · exact Or.inl (by rw [hba, sub_self]; exact SameRay.zero_left _)
  have hcont : Continuous (fun t : ℝ => a + t • (b - a)) := by fun_prop
  have hzero : (0 : ℝ) ∈ (fun t : ℝ => a + t • (b - a)) ⁻¹' U := by
    simpa only [mem_preimage, zero_smul, add_zero] using haU
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp (hU.preimage hcont) 0 hzero
  let t : ℝ := min δ 1 / 2
  have ht : 0 < t := half_pos (lt_min hδ zero_lt_one)
  have htδ : t < δ := (half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_left _ _)
  have ht1 : t < 1 := (half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_right _ _)
  let x : E := a + t • (b - a)
  have hxU : x ∈ U := hδU (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact htδ)
  have hxab : x ∈ segment ℝ a b := by
    refine ⟨1 - t, t, sub_nonneg.mpr ht1.le, ht.le, by ring, ?_⟩
    dsimp [x]
    module
  have hxsub : x - a = t • (b - a) := add_sub_cancel_left _ _
  have hxa : x ≠ a := by
    intro he
    have hz : t • (b - a) = 0 := by rw [← hxsub, he, sub_self]
    exact (smul_ne_zero ht.ne' (sub_ne_zero.mpr hba)) hz
  rcases hlocal x hxU hxab with hxc | hxd
  · obtain ⟨v, hv, hxv⟩ := exists_pos_smul_sub_of_mem_segment_ne_left hxc hxa
    exact Or.inl (Or.inr (Or.inr ⟨t, v, ht, hv, hxsub.symm.trans hxv⟩))
  · obtain ⟨v, hv, hxv⟩ := exists_pos_smul_sub_of_mem_segment_ne_left hxd hxa
    exact Or.inr (Or.inr (Or.inr ⟨t, v, ht, hv, hxsub.symm.trans hxv⟩))
end
-- ====== end DifferentialGeometry/Analysis/Convex/SegmentGerm.lean ======

-- ====== begin DifferentialGeometry/Topology/Planar/PolygonCorners.lean ======
section


open Set Metric

namespace Schoenflies

theorem PrePolygon.exists_vertex_eq_of_isCornerAt
    {m : ℕ} (P : PrePolygon m) {p : Plane} (hp : IsCornerAt P.carrier p) :
    ∃ i : ZMod (m + 3), P.vertex i = p := by
  obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hp.1
  by_cases hend : p = P.vertex i ∨ p = P.vertex (i + 1)
  · rcases hend with rfl | rfl
    exacts [⟨i, rfl⟩, ⟨i + 1, rfl⟩]
  · exfalso
    push Not at hend
    have hopen : p ∈ openSegment ℝ (P.vertex i) (P.vertex (i + 1)) :=
      mem_openSegment_of_ne_left_right (Ne.symm hend.1) (Ne.symm hend.2) hpi
    obtain ⟨r, hr, hball⟩ := exists_pos_forall_of_finite
      (S := {j : ZMod (m + 3) | j ≠ i}) (Set.toFinite _)
      (P := fun j ε => ∀ y ∈ ball p ε, y ∉ P.edge j)
      (fun _ _ _ _ hδε hQ y hy => hQ y (ball_subset_ball hδε hy))
      (fun j hj => by
        obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp
          (isCompact_segment (P.vertex j) (P.vertex (j + 1))).isClosed.isOpen_compl p
          (PrePolygon.notMem_edge_of_mem_openSegment hj hopen)
        exact ⟨ρ, hρ, fun y hy => hsub hy⟩)
    refine hp.2 ⟨P.vertex i, P.vertex (i + 1), hopen, r, hr, ?_⟩
    rintro z ⟨hzb, hzC⟩
    obtain ⟨j, hzj⟩ := Set.mem_iUnion.mp hzC
    by_cases hji : j = i
    · exact hji ▸ hzj
    · exact absurd hzj (hball j hji z hzb)

theorem IsCornerAt.of_local_subset
    {C D U : Set Plane} {p : Plane} (hp : IsCornerAt C p)
    (hU : IsOpen U) (hpU : p ∈ U) (hCD : ∀ x ∈ U, x ∈ C → x ∈ D) :
    IsCornerAt D p := by
  refine ⟨hCD p hpU hp.1, ?_⟩
  rintro ⟨a, b, hpab, r, hr, hsub⟩
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.mp hU p hpU
  apply hp.2
  refine ⟨a, b, hpab, min r ρ, lt_min hr hρ, ?_⟩
  rintro x ⟨hxb, hxC⟩
  exact hsub ⟨ball_subset_ball (min_le_left _ _) hxb,
    hCD x (hρU (ball_subset_ball (min_le_right _ _) hxb)) hxC⟩

theorem isCornerAt_of_local_segments {C U : Set Plane} {p a b : Plane}
    (hU : IsOpen U) (hpU : p ∈ U) (hcorner : Plane.det (a - p) (b - p) ≠ 0)
    (hlocal : ∀ x ∈ U, x ∈ segment ℝ p a ∪ segment ℝ p b → x ∈ C) :
    IsCornerAt C p := by
  refine ⟨hlocal p hpU (Or.inl (left_mem_segment ℝ p a)), ?_⟩
  rintro ⟨c, d, hpcd, r, hr, hsub⟩
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.mp hU p hpU
  let u := b - p
  let w := a - p
  let t := min 1 (min r ρ / (2 * (‖u‖ + ‖w‖ + 1)))
  have hM : (0 : ℝ) < ‖u‖ + ‖w‖ + 1 := by positivity
  have htpos : 0 < t := lt_min one_pos (by positivity)
  have htle : t ≤ 1 := min_le_left _ _
  have key (v : Plane) (hv : ‖v‖ ≤ ‖u‖ + ‖w‖ + 1) : t * ‖v‖ < min r ρ := by
    calc
      t * ‖v‖ ≤ (min r ρ / (2 * (‖u‖ + ‖w‖ + 1))) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg v)
      _ < min r ρ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg v, lt_min hr hρ]
  have hstep (v : Plane) (hv : ‖v‖ ≤ ‖u‖ + ‖w‖ + 1) :
      p + t • v ∈ ball p (min r ρ) := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos htpos]
    exact key v hv
  have hxmem : p + t • u ∈ segment ℝ c d := by
    have hx := hstep u (by linarith [norm_nonneg w])
    refine hsub ⟨ball_subset_ball (min_le_left _ _) hx,
      hlocal _ (hρU (ball_subset_ball (min_le_right _ _) hx)) (Or.inr ?_)⟩
    refine ⟨1 - t, t, sub_nonneg.mpr htle, htpos.le, by ring, ?_⟩
    dsimp [u]
    module
  have hymem : p + t • w ∈ segment ℝ c d := by
    have hy := hstep w (by linarith [norm_nonneg u])
    refine hsub ⟨ball_subset_ball (min_le_left _ _) hy,
      hlocal _ (hρU (ball_subset_ball (min_le_right _ _) hy)) (Or.inl ?_)⟩
    refine ⟨1 - t, t, sub_nonneg.mpr htle, htpos.le, by ring, ?_⟩
    dsimp [w]
    module
  have hvmem : p ∈ segment ℝ c d := openSegment_subset_segment ℝ _ _ hpcd
  have hdet := det_eq_zero_of_mem_segment hymem hxmem hvmem
  rw [add_sub_cancel_left, add_sub_cancel_left, Plane.det_smul_left,
    Plane.det_smul_right] at hdet
  exact hcorner ((mul_eq_zero.mp ((mul_eq_zero.mp hdet).resolve_left htpos.ne')).resolve_left
    htpos.ne')

theorem PrePolygon.isCornerAt_vertex_of_det_ne_zero
    {m : ℕ} (P : PrePolygon m) (i : ZMod (m + 3))
    (hcorner : Plane.det (P.vertex (i - 1) - P.vertex i)
      (P.vertex (i + 1) - P.vertex i) ≠ 0) :
    IsCornerAt P.carrier (P.vertex i) := by
  apply isCornerAt_of_local_segments isOpen_univ (mem_univ _) hcorner
  rintro x _ (hprev | hnext)
  · apply P.edge_subset_carrier (i - 1)
    change x ∈ segment ℝ (P.vertex (i - 1)) (P.vertex (i - 1 + 1))
    rw [sub_add_cancel, segment_symm]
    exact hprev
  · exact P.edge_subset_carrier i hnext

theorem PrePolygon.isCornerAt_vertex_iff_det_ne_zero
    {m : ℕ} (P : PrePolygon m) (i : ZMod (m + 3)) :
    IsCornerAt P.carrier (P.vertex i) ↔
      Plane.det (P.vertex (i - 1) - P.vertex i) (P.vertex (i + 1) - P.vertex i) ≠ 0 := by
  refine ⟨?_, P.isCornerAt_vertex_of_det_ne_zero i⟩
  intro hcorner hdet
  have hbetween := P.mem_openSegment_of_det_eq_zero i hdet
  obtain ⟨r, hr, hlocal⟩ := P.exists_ball_carrier_eq_incident_edges i
  apply hcorner.2
  refine ⟨P.vertex (i - 1), P.vertex (i + 1), hbetween, r, hr, ?_⟩
  intro x hx
  have he := (hlocal ▸ hx).2
  have hc := openSegment_subset_segment ℝ _ _ hbetween
  rcases he with hprev | hnext
  · change x ∈ segment ℝ (P.vertex (i - 1)) (P.vertex (i - 1 + 1)) at hprev
    rw [sub_add_cancel] at hprev
    exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hc hprev
  · exact (convex_segment _ _).segment_subset hc (right_mem_segment ℝ _ _) hnext

theorem isCornerAt_of_local_affine_graph
    {C U : Set Plane} {p : Plane} (e : Plane ≃ᵃ[ℝ] Plane) {d : ℝ}
    (hd : d ≠ 0) (hU : IsOpen U) (hpU : p ∈ U) (hep : e p = 0)
    (hgraph : ∀ x ∈ U, (e x) 1 = d * max ((e x) 0) 0 → x ∈ C) :
    IsCornerAt C p := by
  let a := e.symm (Plane.mk (-1) 0)
  let b := e.symm (Plane.mk 1 d)
  have hmap (x : Plane) : e.linear (x - p) = e x := by
    have h : e.linear (x - p) = e x - e p := e.toAffineMap.linearMap_vsub x p
    simpa only [hep, sub_zero] using h
  have haneq : a - p ≠ 0 := by
    intro h
    have hx := congrArg (fun q => (e q) 0) (sub_eq_zero.mp h)
    change (e (e.symm (Plane.mk (-1) 0))) 0 = (e p) 0 at hx
    rw [e.apply_symm_apply, hep] at hx
    norm_num [Plane.mk] at hx
  have hdet : Plane.det (a - p) (b - p) ≠ 0 := by
    intro h
    obtain ⟨r, hr⟩ := (Plane.det_eq_zero_iff_smul _ _ haneq).mp h
    have heq : Plane.mk 1 d = r • Plane.mk (-1) 0 := by
      have he := congrArg e.linear hr
      rw [map_smul, hmap, hmap] at he
      change e (e.symm (Plane.mk 1 d)) = r • e (e.symm (Plane.mk (-1) 0)) at he
      simpa only [e.apply_symm_apply] using he
    have hy := congrArg (fun q : Plane => q 1) heq
    exact hd (by simpa [Plane.mk] using hy)
  apply isCornerAt_of_local_segments hU hpU hdet
  intro x hx hseg
  apply hgraph x hx
  have himage : e x ∈ segment ℝ (Plane.mk (-1) 0) (Plane.mk 0 0) ∪
      segment ℝ (Plane.mk 0 0) (Plane.mk 1 d) := by
    have hpzero : e p = Plane.mk 0 0 := by
      rw [hep]
      ext j
      fin_cases j <;> rfl
    rcases hseg with hseg | hseg
    · have he := mem_image_of_mem e.toAffineMap hseg
      rw [image_segment] at he
      change e x ∈ segment ℝ (e p) (e (e.symm (Plane.mk (-1) 0))) at he
      rw [hpzero, e.apply_symm_apply, segment_symm] at he
      exact Or.inl he
    · have he := mem_image_of_mem e.toAffineMap hseg
      rw [image_segment] at he
      change e x ∈ segment ℝ (e p) (e (e.symm (Plane.mk 1 d))) at he
      rw [hpzero, e.apply_symm_apply] at he
      exact Or.inr he
  apply ((mem_union_segments_iff_max (d := d) zero_lt_one zero_lt_one).mp ?_).2
  simpa only [mul_one] using himage


theorem PrePolygon.exists_corner_equiv_of_local_affine_graphs
    {m : ℕ} (P : PrePolygon m) {ι : Type*} (p : ι → Plane) (hp : Function.Injective p)
    (U : ι → Set Plane) (e : ι → Plane ≃ᵃ[ℝ] Plane) (d : ι → ℝ) {S : Set Plane}
    (hU : ∀ j, IsOpen (U j)) (hpU : ∀ j, p j ∈ U j) (hep : ∀ j, e j (p j) = 0)
    (hgraph : ∀ j, ∀ x ∈ U j, (e j x) 1 = d j * max ((e j x) 0) 0 → x ∈ P.carrier)
    (hpS : ∀ j, d j ≠ 0 → p j ∈ S)
    (hcover : ∀ i, P.vertex i ∈ S →
      Plane.det (P.vertex (i - 1) - P.vertex i) (P.vertex (i + 1) - P.vertex i) ≠ 0 →
      ∃ j, P.vertex i = p j ∧ d j ≠ 0) :
    ∃ f : {j : ι // d j ≠ 0} ≃ {i : ZMod (m + 3) // P.vertex i ∈ S ∧
      Plane.det (P.vertex (i - 1) - P.vertex i) (P.vertex (i + 1) - P.vertex i) ≠ 0},
      ∀ j, P.vertex (f j) = p j := by
  classical
  let I := {j : ι // d j ≠ 0}
  let J := {i : ZMod (m + 3) // P.vertex i ∈ S ∧
    Plane.det (P.vertex (i - 1) - P.vertex i) (P.vertex (i + 1) - P.vertex i) ≠ 0}
  have hcorner (j : I) : IsCornerAt P.carrier (p j) :=
    isCornerAt_of_local_affine_graph (e j) j.property (hU j) (hpU j) (hep j) (hgraph j)
  have hi (j : I) : ∃ i : J, P.vertex i = p j := by
    obtain ⟨i, hi⟩ := P.exists_vertex_eq_of_isCornerAt (hcorner j)
    refine ⟨⟨i, hi.symm ▸ hpS j j.property, ?_⟩, hi⟩
    exact (P.isCornerAt_vertex_iff_det_ne_zero i).mp (hi.symm ▸ hcorner j)
  choose f hf using hi
  have hinj : Function.Injective f := by
    intro j k hjk
    apply Subtype.ext
    exact hp ((hf j).symm.trans ((congrArg (fun i : J => P.vertex i) hjk).trans (hf k)))
  have hsurj : Function.Surjective f := by
    intro i
    obtain ⟨j, hij, hdj⟩ := hcover i i.property.1 i.property.2
    refine ⟨⟨j, hdj⟩, Subtype.ext (P.vertex_inj ?_)⟩
    exact (hf ⟨j, hdj⟩).trans hij.symm
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩


end Schoenflies
end
-- ====== end DifferentialGeometry/Topology/Planar/PolygonCorners.lean ======

-- ====== begin DifferentialGeometry/Topology/Planar/CornerReanchoring.lean ======
section


open Set

namespace Schoenflies

theorem exists_pos_smul_pair_of_sameRay_or
    {u v x y : Plane} (huv : Plane.det u v ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hu : SameRay ℝ u x ∨ SameRay ℝ u y)
    (hv : SameRay ℝ v x ∨ SameRay ℝ v y) :
    Plane.det x y ≠ 0 ∧ ∃ r s : ℝ, 0 < r ∧ 0 < s ∧
      ((u = r • x ∧ v = s • y) ∨ (u = r • y ∧ v = s • x)) := by
  have hune : u ≠ 0 := by intro he; apply huv; simp [he, Plane.det]
  have hvne : v ≠ 0 := by intro he; apply huv; simp [he, Plane.det]
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · obtain ⟨r, _, hur⟩ := hu.exists_pos_right hune hx
    obtain ⟨s, _, hvs⟩ := hv.exists_pos_right hvne hx
    exact False.elim (huv (by simp [hur, hvs]))
  · obtain ⟨r, hr, hur⟩ := hu.exists_pos_right hune hx
    obtain ⟨s, hs, hvs⟩ := hv.exists_pos_right hvne hy
    refine ⟨?_, r, s, hr, hs, Or.inl ⟨hur, hvs⟩⟩
    intro he
    exact huv (by simp [hur, hvs, he])
  · obtain ⟨r, hr, hur⟩ := hu.exists_pos_right hune hy
    obtain ⟨s, hs, hvs⟩ := hv.exists_pos_right hvne hx
    refine ⟨?_, r, s, hr, hs, Or.inr ⟨hur, hvs⟩⟩
    intro he
    have hyx : Plane.det y x = 0 := by rw [Plane.det_comm, he, neg_zero]
    exact huv (by simp [hur, hvs, hyx])
  · obtain ⟨r, _, hur⟩ := hu.exists_pos_right hune hy
    obtain ⟨s, _, hvs⟩ := hv.exists_pos_right hvne hy
    exact False.elim (huv (by simp [hur, hvs]))

def cornerSwap : Plane ≃ₗ[ℝ] Plane := by
  let L : Plane →ₗ[ℝ] Plane :=
    { toFun := fun p => Plane.mk (-p 0) (p 1 - p 0)
      map_add' := by
        intro p q
        ext i
        fin_cases i <;> simp [Plane.mk] <;> ring
      map_smul' := by
        intro r p
        ext i
        fin_cases i <;> simp [Plane.mk]
        ring }
  exact LinearEquiv.ofInvolutive L (by
    intro p
    ext i
    fin_cases i <;> simp [L, Plane.mk])

private theorem cornerSwap_profiles (p : Plane) :
    (cornerSwap p) 1 - max ((cornerSwap p) 0) 0 = p 1 - max (p 0) 0 ∧
    ∀ ε : ℝ, ε ≠ 0 → (cornerSwap p) 1 - Real.smoothMax ε ((cornerSwap p) 0) 0 =
      p 1 - Real.smoothMax ε (p 0) 0 := by
  change (p 1 - p 0) - max (-p 0) 0 = p 1 - max (p 0) 0 ∧ _
  constructor
  · rcases le_total (p 0) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      ring
  · intro ε hε
    change (p 1 - p 0) - Real.smoothMax ε (-p 0) 0 = _
    have h := Real.smoothMax.add_right ε 0 (p 0) (-p 0)
    simp only [zero_add, add_neg_cancel] at h
    rw [h, Real.smoothMax.comm hε 0 (p 0)]
    ring

private theorem corner_profiles_smul {a : ℝ} (ha : 0 < a) (p : Plane) :
    (a • p) 1 - max ((a • p) 0) 0 = a * (p 1 - max (p 0) 0) ∧
    ∀ ε : ℝ, (a • p) 1 - Real.smoothMax (a * ε) ((a • p) 0) 0 =
      a * (p 1 - Real.smoothMax ε (p 0) 0) := by
  have hmax := mul_max_of_nonneg (p 0) (0 : ℝ) ha.le
  simp only [mul_zero] at hmax
  constructor
  · change a * p 1 - max (a * p 0) 0 = _
    rw [← hmax]
    ring
  · intro ε
    have h := Real.smoothMax.mul_left a ε (p 0) 0
    simp only [mul_zero] at h
    change a * p 1 - Real.smoothMax (a * ε) (a * p 0) 0 = _
    rw [h]
    ring

private theorem exists_scaled_affine_corner_chart
    (e : Plane ≃ᵃ[ℝ] Plane) {a b c : Plane} {A B : ℝ} (hA : A ≠ 0)
    (ha : e a = Plane.mk (-A) 0) (hb : e b = Plane.mk B B) (hc : e c = 0) :
    ∃ f : Plane ≃ᵃ[ℝ] Plane, f c = 0 ∧ f a = Plane.mk (-1) 0 ∧
      f b = Plane.mk (B / A) (B / A) ∧ ∀ p, f p = A⁻¹ • e p := by
  let f := e.trans (LinearEquiv.smulOfNeZero ℝ Plane A⁻¹ (inv_ne_zero hA)).toAffineEquiv
  have hf (p : Plane) : f p = A⁻¹ • e p := rfl
  refine ⟨f, ?_, ?_, ?_, hf⟩
  · rw [hf, hc, smul_zero]
  · rw [hf, ha]
    ext i
    fin_cases i
    · change A⁻¹ * (-A) = -1
      rw [mul_neg, inv_mul_cancel₀ hA]
    · change A⁻¹ * 0 = 0
      exact mul_zero _
  · rw [hf, hb]
    ext i
    fin_cases i <;> change A⁻¹ * B = B / A <;> ring

theorem exists_reanchored_affine_corner_chart
    (e : Plane ≃ᵃ[ℝ] Plane) {a b c a' b' : Plane} {r α β : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β)
    (ha' : e a' = Plane.mk (-1) 0) (hb' : e b' = Plane.mk r r) (hc : e c = 0)
    (hmatch : (a - c = α • (a' - c) ∧ b - c = β • (b' - c)) ∨
      (a - c = α • (b' - c) ∧ b - c = β • (a' - c))) :
    ∃ (f : Plane ≃ᵃ[ℝ] Plane) (ρ ℓ : ℝ), 0 < ρ ∧ 0 < ℓ ∧
      f c = 0 ∧ f a = Plane.mk (-1) 0 ∧ f b = Plane.mk ρ ρ ∧
      ((∀ p, f p = ℓ • e p) ∨ (∀ p, f p = ℓ • cornerSwap (e p))) ∧
      (∀ p, (f p) 1 - max ((f p) 0) 0 = ℓ * ((e p) 1 - max ((e p) 0) 0)) ∧
      ∀ ε : ℝ, ε ≠ 0 → ∀ p,
        (f p) 1 - Real.smoothMax (ℓ * ε) ((f p) 0) 0 =
          ℓ * ((e p) 1 - Real.smoothMax ε ((e p) 0) 0) := by
  have hmap (x y : Plane) (s : ℝ) (h : x - c = s • (y - c)) : e x = s • e y := by
    have hv (q : Plane) : e.linear (q - c) = e q := by
      have hv' : e.linear (q - c) = e q - e c := e.toAffineMap.linearMap_vsub q c
      simpa only [hc, sub_zero] using hv'
    rw [← hv, h, map_smul, hv]
  obtain ⟨f, ρ, ℓ, hρ, hℓ, hfc, hfa, hfb, hform⟩ :
      ∃ (f : Plane ≃ᵃ[ℝ] Plane) (ρ ℓ : ℝ), 0 < ρ ∧ 0 < ℓ ∧
        f c = 0 ∧ f a = Plane.mk (-1) 0 ∧ f b = Plane.mk ρ ρ ∧
        ((∀ p, f p = ℓ • e p) ∨ (∀ p, f p = ℓ • cornerSwap (e p))) := by
    rcases hmatch with h | h
    · have hea : e a = Plane.mk (-α) 0 := by
        rw [hmap a a' α h.1, ha']
        ext i
        fin_cases i <;> simp [Plane.mk]
      have heb : e b = Plane.mk (β * r) (β * r) := by
        rw [hmap b b' β h.2, hb']
        ext i
        fin_cases i <;> rfl
      obtain ⟨f, hfc, hfa, hfb, hf⟩ :=
        exists_scaled_affine_corner_chart e hα.ne' hea heb hc
      exact ⟨f, β * r / α, α⁻¹, div_pos (mul_pos hβ hr) hα, inv_pos.mpr hα,
        hfc, hfa, hfb, Or.inl hf⟩
    · let E := e.trans cornerSwap.toAffineEquiv
      have hEc : E c = 0 := by change cornerSwap (e c) = 0; rw [hc, map_zero]
      have hEa : E a = Plane.mk (-(α * r)) 0 := by
        change cornerSwap (e a) = _
        rw [hmap a b' α h.1, hb']
        change Plane.mk (-(α * r)) (α * r - α * r) = Plane.mk (-(α * r)) 0
        rw [sub_self]
      have hEb : E b = Plane.mk β β := by
        change cornerSwap (e b) = _
        rw [hmap b a' β h.2, ha']
        change Plane.mk (-(β * (-1))) (β * 0 - β * (-1)) = Plane.mk β β
        simp only [mul_neg_one, neg_neg, mul_zero, zero_sub]
      obtain ⟨f, hfc, hfa, hfb, hf⟩ :=
        exists_scaled_affine_corner_chart E (mul_pos hα hr).ne' hEa hEb hEc
      exact ⟨f, β / (α * r), (α * r)⁻¹, div_pos hβ (mul_pos hα hr),
        inv_pos.mpr (mul_pos hα hr), hfc, hfa, hfb, Or.inr hf⟩
  refine ⟨f, ρ, ℓ, hρ, hℓ, hfc, hfa, hfb, hform, ?_, ?_⟩
  · intro p
    rcases hform with h | h
    · rw [h p]
      exact (corner_profiles_smul hℓ (e p)).1
    · rw [h p, (corner_profiles_smul hℓ (cornerSwap (e p))).1,
        (cornerSwap_profiles (e p)).1]
  · intro ε hε p
    rcases hform with h | h
    · rw [h p]
      exact (corner_profiles_smul hℓ (e p)).2 ε
    · rw [h p, (corner_profiles_smul hℓ (cornerSwap (e p))).2 ε,
        (cornerSwap_profiles (e p)).2 ε hε]


theorem PrePolygon.sameRay_incident_edges_of_local_graph
    {m : ℕ} (P : PrePolygon m) (i : ZMod (m + 3)) (e : Plane ≃ᵃ[ℝ] Plane)
    {U : Set Plane} {d : ℝ} (hU : IsOpen U) (hiU : P.vertex i ∈ U)
    (hec : e (P.vertex i) = 0)
    (hgraph : ∀ p ∈ U, p ∈ P.carrier → (e p) 1 = d * max ((e p) 0) 0) :
    (SameRay ℝ (P.vertex (i - 1) - P.vertex i)
        (e.symm (Plane.mk (-1) 0) - P.vertex i) ∨
      SameRay ℝ (P.vertex (i - 1) - P.vertex i)
        (e.symm (Plane.mk 1 d) - P.vertex i)) ∧
    (SameRay ℝ (P.vertex (i + 1) - P.vertex i)
        (e.symm (Plane.mk (-1) 0) - P.vertex i) ∨
      SameRay ℝ (P.vertex (i + 1) - P.vertex i)
        (e.symm (Plane.mk 1 d) - P.vertex i)) := by
  let a := e.symm (Plane.mk (-1) 0)
  let b := e.symm (Plane.mk 1 d)
  have heca : e.symm (Plane.mk 0 0) = P.vertex i := by
    apply e.injective
    rw [e.apply_symm_apply, hec]
    ext j
    fin_cases j <;> rfl
  let V := U ∩ e ⁻¹' {q : Plane | q 0 ∈ Ioo (-1 : ℝ) 1}
  have hcoordinate : Continuous (fun q : Plane => q 0) := by fun_prop
  have hV : IsOpen V := hU.inter
    ((isOpen_Ioo.preimage hcoordinate).preimage e.toAffineMap.continuous_of_finiteDimensional)
  have hiV : P.vertex i ∈ V := by
    refine ⟨hiU, ?_⟩
    change (e (P.vertex i)) 0 ∈ Ioo (-1 : ℝ) 1
    rw [hec]
    norm_num
  have hlocal (p : Plane) (hp : p ∈ V) (hpP : p ∈ P.carrier) :
      p ∈ segment ℝ (P.vertex i) a ∪ segment ℝ (P.vertex i) b := by
    have hpgraph : e p ∈ segment ℝ (Plane.mk (-1) 0) (Plane.mk 0 0) ∪
        segment ℝ (Plane.mk 0 0) (Plane.mk 1 d) := by
      simpa only [mul_one] using
        (mem_union_segments_iff_max (d := d) zero_lt_one zero_lt_one).mpr
          ⟨⟨hp.2.1.le, hp.2.2.le⟩, hgraph p hp.1 hpP⟩
    rcases hpgraph with hpgraph | hpgraph
    · have himage := mem_image_of_mem e.symm.toAffineMap hpgraph
      rw [image_segment] at himage
      change e.symm (e p) ∈ segment ℝ a (e.symm (Plane.mk 0 0)) at himage
      rw [heca, e.symm_apply_apply, segment_symm] at himage
      exact Or.inl himage
    · have himage := mem_image_of_mem e.symm.toAffineMap hpgraph
      rw [image_segment] at himage
      change e.symm (e p) ∈ segment ℝ (e.symm (Plane.mk 0 0)) b at himage
      rw [heca, e.symm_apply_apply] at himage
      exact Or.inr himage
  have hprev := sameRay_or_of_local_segment_subset hV hiV (fun p hp hseg =>
    hlocal p hp (P.edge_subset_carrier (i - 1) (by
      change p ∈ segment ℝ (P.vertex (i - 1)) (P.vertex (i - 1 + 1))
      rw [sub_add_cancel, segment_symm]
      exact hseg)))
  have hnext := sameRay_or_of_local_segment_subset hV hiV (fun p hp hseg =>
    hlocal p hp (P.edge_subset_carrier i hseg))
  exact ⟨hprev, hnext⟩

theorem PrePolygon.exists_affine_corner_chart_of_local_graph
    {m : ℕ} (P : PrePolygon m) (i : ZMod (m + 3)) (e : Plane ≃ᵃ[ℝ] Plane)
    {U : Set Plane} (hU : IsOpen U) (hiU : P.vertex i ∈ U) (hec : e (P.vertex i) = 0)
    (hgraph : ∀ p ∈ U, p ∈ P.carrier → (e p) 1 = max ((e p) 0) 0) :
    ∃ (f : Plane ≃ᵃ[ℝ] Plane) (r l : ℝ), 0 < r ∧ 0 < l ∧
      f (P.vertex i) = 0 ∧ f (P.vertex (i - 1)) = Plane.mk (-1) 0 ∧
      f (P.vertex (i + 1)) = Plane.mk r r ∧
      (∀ p, (f p) 1 - max ((f p) 0) 0 = l * ((e p) 1 - max ((e p) 0) 0)) ∧
      ∀ ε : ℝ, ε ≠ 0 → ∀ p,
        (f p) 1 - Real.smoothMax (l * ε) ((f p) 0) 0 =
          l * ((e p) 1 - Real.smoothMax ε ((e p) 0) 0) := by
  let a := e.symm (Plane.mk (-1) 0)
  let b := e.symm (Plane.mk 1 1)
  have hca : a - P.vertex i ≠ 0 := by
    intro h
    have he := congrArg (fun p => (e p) 0) (sub_eq_zero.mp h)
    change (e (e.symm (Plane.mk (-1) 0))) 0 = (e (P.vertex i)) 0 at he
    rw [e.apply_symm_apply, hec] at he
    norm_num [Plane.mk] at he
  have hcb : b - P.vertex i ≠ 0 := by
    intro h
    have he := congrArg (fun p => (e p) 0) (sub_eq_zero.mp h)
    change (e (e.symm (Plane.mk 1 1))) 0 = (e (P.vertex i)) 0 at he
    rw [e.apply_symm_apply, hec] at he
    norm_num [Plane.mk] at he
  obtain ⟨hprev, hnext⟩ := P.sameRay_incident_edges_of_local_graph i e hU hiU hec
    (d := 1) (fun p hp hpP => by simpa only [one_mul] using hgraph p hp hpP)
  have hmap (x : Plane) : e.linear (x - P.vertex i) = e x := by
    have h : e.linear (x - P.vertex i) = e x - e (P.vertex i) :=
      e.toAffineMap.linearMap_vsub x (P.vertex i)
    simpa only [hec, sub_zero] using h
  have hpositive (x : Plane) (hx : x ≠ P.vertex i)
      (hray : SameRay ℝ (x - P.vertex i) (a - P.vertex i) ∨
        SameRay ℝ (x - P.vertex i) (b - P.vertex i)) :
      0 < (e x) 1 - (e x) 0 / 2 := by
    rcases hray with h | h
    · obtain ⟨t, ht, he⟩ := h.exists_pos_right (sub_ne_zero.mpr hx) hca
      have heq : e x = t • Plane.mk (-1) 0 := by
        rw [← hmap, he, map_smul, hmap]
        change t • e (e.symm (Plane.mk (-1) 0)) = _
        rw [e.apply_symm_apply]
      rw [heq]
      change 0 < t * 0 - t * (-1) / 2
      linarith
    · obtain ⟨t, ht, he⟩ := h.exists_pos_right (sub_ne_zero.mpr hx) hcb
      have heq : e x = t • Plane.mk 1 1 := by
        rw [← hmap, he, map_smul, hmap]
        change t • e (e.symm (Plane.mk 1 1)) = _
        rw [e.apply_symm_apply]
      rw [heq]
      change 0 < t * 1 - t * 1 / 2
      linarith
  have hprevne : P.vertex (i - 1) ≠ P.vertex i := by
    intro h
    exact ClosedPolygon.succ_ne_self (i - 1)
      (by simpa only [sub_add_cancel] using (P.vertex_inj h).symm)
  have hnextne : P.vertex (i + 1) ≠ P.vertex i :=
    fun h => ClosedPolygon.succ_ne_self i (P.vertex_inj h)
  have hdet : Plane.det (P.vertex (i - 1) - P.vertex i)
      (P.vertex (i + 1) - P.vertex i) ≠ 0 := by
    intro h
    have hseg : e (P.vertex i) ∈ openSegment ℝ
        (e (P.vertex (i - 1))) (e (P.vertex (i + 1))) := by
      change e.toAffineMap (P.vertex i) ∈ openSegment ℝ
        (e.toAffineMap (P.vertex (i - 1))) (e.toAffineMap (P.vertex (i + 1)))
      rw [← image_openSegment ℝ e.toAffineMap]
      exact mem_image_of_mem e.toAffineMap (P.mem_openSegment_of_det_eq_zero i h)
    rw [hec] at hseg
    obtain ⟨s, t, hs, ht, _, he⟩ := hseg
    have hx := congrArg (fun q : Plane => q 0) he
    have hy := congrArg (fun q : Plane => q 1) he
    change s * (e (P.vertex (i - 1))) 0 + t * (e (P.vertex (i + 1))) 0 = 0 at hx
    change s * (e (P.vertex (i - 1))) 1 + t * (e (P.vertex (i + 1))) 1 = 0 at hy
    have hp := add_pos (mul_pos hs (hpositive _ hprevne hprev))
      (mul_pos ht (hpositive _ hnextne hnext))
    nlinarith only [hp, hx, hy]
  obtain ⟨_, α, β, hα, hβ, hmatch⟩ :=
    exists_pos_smul_pair_of_sameRay_or hdet hca hcb hprev hnext
  obtain ⟨f, r, l, hr, hl, hfc, hfa, hfb, _, hraw, hsmooth⟩ :=
    exists_reanchored_affine_corner_chart e zero_lt_one hα hβ
      (e.apply_symm_apply _) (e.apply_symm_apply _) hec hmatch
  exact ⟨f, r, l, hr, hl, hfc, hfa, hfb, hraw, hsmooth⟩

private theorem PrePolygon.det_eq_zero_of_centered_local_line
    {m : ℕ} (P : PrePolygon m) (i : ZMod (m + 3)) (e : Plane ≃ᵃ[ℝ] Plane)
    {U : Set Plane} (hU : IsOpen U) (hiU : P.vertex i ∈ U) (hec : e (P.vertex i) = 0)
    (hline : ∀ p ∈ U, p ∈ P.carrier → (e p) 1 = 0) :
    Plane.det (P.vertex (i - 1) - P.vertex i) (P.vertex (i + 1) - P.vertex i) = 0 := by
  by_contra hdet
  obtain ⟨hprev, hnext⟩ := P.sameRay_incident_edges_of_local_graph i e hU hiU hec
    (d := 0) (fun p hp hpP => by simpa only [zero_mul] using hline p hp hpP)
  have hne {q : Plane} (hq : q ≠ 0) : e.symm q - P.vertex i ≠ 0 := by
    intro h
    apply hq
    calc
      q = e (e.symm q) := (e.apply_symm_apply q).symm
      _ = e (P.vertex i) := congrArg e (sub_eq_zero.mp h)
      _ = 0 := hec
  have ha : e.symm (Plane.mk (-1) 0) - P.vertex i ≠ 0 := hne (by
    intro h
    have hx := congrArg (fun p : Plane => p 0) h
    norm_num [Plane.mk] at hx)
  have hb : e.symm (Plane.mk 1 0) - P.vertex i ≠ 0 := hne (by
    intro h
    have hx := congrArg (fun p : Plane => p 0) h
    norm_num [Plane.mk] at hx)
  have h := (exists_pos_smul_pair_of_sameRay_or hdet ha hb hprev hnext).1
  apply h
  have hmap (x : Plane) : e.linear (x - P.vertex i) = e x := by
    have hh : e.linear (x - P.vertex i) = e x - e (P.vertex i) :=
      e.toAffineMap.linearMap_vsub x (P.vertex i)
    simpa only [hec, sub_zero] using hh
  have hneg : e.symm (Plane.mk 1 0) - P.vertex i =
      (-1 : ℝ) • (e.symm (Plane.mk (-1) 0) - P.vertex i) := by
    apply e.linear.injective
    rw [map_smul, hmap, hmap, e.apply_symm_apply, e.apply_symm_apply]
    ext j
    fin_cases j <;> norm_num [Plane.mk]
  rw [hneg, Plane.det_smul_right, Plane.det_self, mul_zero]

theorem PrePolygon.exists_vertex_affine_corner_chart_of_local_graph
    {m : ℕ} (P : PrePolygon m) (e : Plane ≃ᵃ[ℝ] Plane) {U : Set Plane} {p : Plane}
    (hU : IsOpen U) (hpU : p ∈ U) (hep : e p = 0)
    (hgraph : ∀ x ∈ U, x ∈ P.carrier ↔ (e x) 1 = max ((e x) 0) 0) :
    ∃ (i : ZMod (m + 3)) (f : Plane ≃ᵃ[ℝ] Plane) (r l : ℝ),
      P.vertex i = p ∧ 0 < r ∧ 0 < l ∧
      f (P.vertex i) = 0 ∧ f (P.vertex (i - 1)) = Plane.mk (-1) 0 ∧
      f (P.vertex (i + 1)) = Plane.mk r r ∧
      (∀ x, (f x) 1 - max ((f x) 0) 0 = l * ((e x) 1 - max ((e x) 0) 0)) ∧
      ∀ ε : ℝ, ε ≠ 0 → ∀ x,
        (f x) 1 - Real.smoothMax (l * ε) ((f x) 0) 0 =
          l * ((e x) 1 - Real.smoothMax ε ((e x) 0) 0) := by
  have hcorner : IsCornerAt P.carrier p :=
    isCornerAt_of_local_affine_graph e one_ne_zero hU hpU hep
      (fun x hx he => (hgraph x hx).mpr (by simpa only [one_mul] using he))
  obtain ⟨i, hi⟩ := P.exists_vertex_eq_of_isCornerAt hcorner
  obtain ⟨f, r, l, hr, hl, hfc, hfa, hfb, hraw, hsmooth⟩ :=
    P.exists_affine_corner_chart_of_local_graph i e hU (hi.symm ▸ hpU)
      (by simpa only [hi] using hep) (fun x hx => (hgraph x hx).mp)
  exact ⟨i, f, r, l, hi, hr, hl, hfc, hfa, hfb, hraw, hsmooth⟩

theorem PrePolygon.exists_normalized_smooth_corner_of_local_graph
    {m : ℕ} (P : PrePolygon m) (e₀ : Plane ≃ᵃ[ℝ] Plane)
    {p : Plane} {U : Set Plane} {u v : ℝ}
    (hU : IsOpen U) (hpU : p ∈ U) (he₀p : e₀ p = 0)
    (hgraph : ∀ x ∈ U, x ∈ P.carrier ↔
      (e₀ x) 1 = u * (e₀ x) 0 + (v - u) * max ((e₀ x) 0) 0) :
    ∃ (e : Plane ≃ᵃ[ℝ] Plane) (d κ L : ℝ),
      (d = 0 ∨ d = 1) ∧ (d = 0 ↔ u = v) ∧ 0 < κ ∧ L ≠ 0 ∧ e p = 0 ∧
      (∀ x, (e₀ x) 1 - u * (e₀ x) 0 - (v - u) * max ((e₀ x) 0) 0 =
        L * ((e x) 1 - d * max ((e x) 0) 0)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ x,
        (e₀ x) 1 - u * (e₀ x) 0 - (v - u) * Real.smoothMax ε ((e₀ x) 0) 0 =
          L * ((e x) 1 - d * Real.smoothMax (κ * ε) ((e x) 0) 0)) ∧
      (d = 1 → ∃ (i : ZMod (m + 3)) (r : ℝ),
        P.vertex i = p ∧ 0 < r ∧ e (P.vertex (i - 1)) = Plane.mk (-1) 0 ∧
          e (P.vertex (i + 1)) = Plane.mk r r) := by
  obtain ⟨e, r, d, l, hr, hd, hl, _, hep, _, hsmooth, hraw, hstraight⟩ :=
    exists_affine_smooth_corner_normalization e₀
      (a := e₀.symm (Plane.mk (-1) (-u))) (b := e₀.symm (Plane.mk 1 v))
      (u := u) (v := v) zero_lt_one zero_lt_one
      (by simpa only [mul_one] using e₀.apply_symm_apply (Plane.mk (-1) (-u)))
      he₀p (by simpa only [mul_one] using e₀.apply_symm_apply (Plane.mk 1 v))
  rcases hd with rfl | rfl
  · refine ⟨e, 0, 1, l, Or.inl rfl, hstraight, one_pos, hl, hep, hraw, ?_, ?_⟩
    · intro ε _ x
      simpa only [div_one, one_mul] using hsmooth ε x
    · norm_num
  · have hnormalized : ∀ x ∈ U, x ∈ P.carrier ↔ (e x) 1 = max ((e x) 0) 0 := by
      intro x hx
      have heq := hraw x
      simp only [one_mul] at heq
      constructor
      · intro hxc
        have hz : (e₀ x) 1 - u * (e₀ x) 0 - (v - u) * max ((e₀ x) 0) 0 = 0 := by
          linarith only [(hgraph x hx).mp hxc]
        exact sub_eq_zero.mp ((mul_eq_zero.mp (heq.symm.trans hz)).resolve_left hl)
      · intro hxe
        apply (hgraph x hx).mpr
        rw [hxe, sub_self, mul_zero] at heq
        linarith only [heq]
    obtain ⟨i, f, ρ, κ, hi, hρ, hκ, hfp, hfa, hfb, hrawf, hsmoothf⟩ :=
      P.exists_vertex_affine_corner_chart_of_local_graph e hU hpU hep hnormalized
    refine ⟨f, 1, κ, l / κ, Or.inr rfl, hstraight, hκ,
      div_ne_zero hl hκ.ne', ?_, ?_, ?_, ?_⟩
    · simpa only [hi] using hfp
    · intro x
      rw [one_mul, hrawf]
      have heq := hraw x
      simp only [one_mul] at heq
      rw [heq]
      field_simp
    · intro ε hε x
      rw [one_mul, hsmoothf ε hε.ne']
      have heq := hsmooth ε x
      simp only [one_mul, div_one] at heq
      rw [heq]
      field_simp
    · exact fun _ => ⟨i, ρ, hi, hρ, hfa, hfb⟩

theorem PrePolygon.det_eq_zero_of_local_line
    {m : ℕ} (P : PrePolygon m) (i : ZMod (m + 3)) (e : Plane ≃ᵃ[ℝ] Plane)
    {U : Set Plane} {c : ℝ} (hU : IsOpen U) (hiU : P.vertex i ∈ U)
    (hline : ∀ x ∈ U, x ∈ P.carrier → (e x) 1 = c) :
    Plane.det (P.vertex (i - 1) - P.vertex i) (P.vertex (i + 1) - P.vertex i) = 0 := by
  let f := e.trans (AffineEquiv.constVAdd ℝ Plane (-e (P.vertex i)))
  have hf (x : Plane) : f x = -e (P.vertex i) + e x := rfl
  have hfc : f (P.vertex i) = 0 := by rw [hf, neg_add_cancel]
  apply P.det_eq_zero_of_centered_local_line i f hU hiU hfc
  intro x hx hxC
  rw [hf]
  change -(e (P.vertex i)) 1 + (e x) 1 = 0
  rw [hline _ hiU (P.vertex_mem_carrier i), hline x hx hxC]
  exact neg_add_cancel c

theorem PrePolygon.vertex_eq_of_local_corner_graph
    {m : ℕ} (P : PrePolygon m) (e : Plane ≃ᵃ[ℝ] Plane) {U : Set Plane} {p : Plane}
    (hU : IsOpen U) (hep : e p = 0)
    (hgraph : ∀ x ∈ U, x ∈ P.carrier → (e x) 1 = max ((e x) 0) 0)
    (i : ZMod (m + 3)) (hiU : P.vertex i ∈ U)
    (hdet : Plane.det (P.vertex (i - 1) - P.vertex i)
      (P.vertex (i + 1) - P.vertex i) ≠ 0) : P.vertex i = p := by
  have hnot_line (f : Plane ≃ᵃ[ℝ] Plane) {V : Set Plane}
      (hV : IsOpen V) (hiV : P.vertex i ∈ V)
      (hline : ∀ x ∈ V, x ∈ P.carrier → (f x) 1 = 0) : False :=
    hdet (P.det_eq_zero_of_local_line i f hV hiV hline)
  have hcont : Continuous (fun x : Plane => (e x) 0) := by
    exact (by fun_prop : Continuous (fun x : Plane => x 0)).comp
      e.toAffineMap.continuous_of_finiteDimensional
  have hxzero : (e (P.vertex i)) 0 = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · apply hnot_line e (hU.inter (isOpen_lt hcont continuous_const)) ⟨hiU, hneg⟩
      intro x hx hxC
      rw [hgraph x hx.1 hxC, max_eq_right hx.2.le]
    · let f := e.trans cornerSwap.toAffineEquiv
      apply hnot_line f (hU.inter (isOpen_lt continuous_const hcont)) ⟨hiU, Set.mem_ofPred.mpr hpos⟩
      intro x hx hxC
      change (e x) 1 - (e x) 0 = 0
      rw [hgraph x hx.1 hxC, max_eq_left hx.2.le, sub_self]
  apply e.injective
  rw [hep]
  ext j
  fin_cases j
  · exact hxzero
  · change (e (P.vertex i)) 1 = 0
    have hy := hgraph _ hiU (P.vertex_mem_carrier i)
    simpa only [hxzero, max_self] using hy

theorem PrePolygon.vertex_eq_of_local_piecewise_affine_graph
    {m : ℕ} (P : PrePolygon m) (e₀ : Plane ≃ᵃ[ℝ] Plane)
    {U : Set Plane} {p : Plane} {u v : ℝ}
    (hU : IsOpen U) (he₀p : e₀ p = 0)
    (hgraph : ∀ x ∈ U, x ∈ P.carrier →
      (e₀ x) 1 = u * (e₀ x) 0 + (v - u) * max ((e₀ x) 0) 0)
    (i : ZMod (m + 3)) (hiU : P.vertex i ∈ U)
    (hdet : Plane.det (P.vertex (i - 1) - P.vertex i)
      (P.vertex (i + 1) - P.vertex i) ≠ 0) : P.vertex i = p := by
  obtain ⟨e, r, d, l, _, hd, hl, _, hep, _, _, hraw, _⟩ :=
    exists_affine_smooth_corner_normalization e₀
      (a := e₀.symm (Plane.mk (-1) (-u))) (b := e₀.symm (Plane.mk 1 v))
      (u := u) (v := v) zero_lt_one zero_lt_one
      (by simpa only [mul_one] using e₀.apply_symm_apply (Plane.mk (-1) (-u)))
      he₀p (by simpa only [mul_one] using e₀.apply_symm_apply (Plane.mk 1 v))
  have hegraph (x : Plane) (hx : x ∈ U) (hxP : x ∈ P.carrier) :
      (e x) 1 = d * max ((e x) 0) 0 := by
    have hzero : (e₀ x) 1 - u * (e₀ x) 0 - (v - u) * max ((e₀ x) 0) 0 = 0 := by
      linarith only [hgraph x hx hxP]
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((hraw x).symm.trans hzero)).resolve_left hl)
  rcases hd with rfl | rfl
  · exact False.elim (hdet (P.det_eq_zero_of_local_line i e hU hiU
      (fun x hx hxP => by simpa only [zero_mul] using hegraph x hx hxP)))
  · exact P.vertex_eq_of_local_corner_graph e hU hep
      (fun x hx hxP => by simpa only [one_mul] using hegraph x hx hxP) i hiU hdet

end Schoenflies
end
-- ====== end DifferentialGeometry/Topology/Planar/CornerReanchoring.lean ======
