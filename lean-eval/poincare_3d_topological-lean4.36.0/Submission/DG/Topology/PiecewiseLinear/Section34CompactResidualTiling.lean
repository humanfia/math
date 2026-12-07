-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactPatchEnumeration.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactResidualPatchCells.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactResidualPairs.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactResidualTiling.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34CompactResidualPatch
import Submission.DG.Topology.PiecewiseLinear.CircleClosedCover
import Submission.DG.Topology.PiecewiseLinear.Section34CompactBoundaryIncidence

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactPatchEnumeration.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3}

theorem section34Incident_iff_mem_of_subset_segment {e s : Finset E3} (hs : s ∈ K.faces)
    {u v : E3} (huv : ({u, v} : Finset E3) ∈ K.faces) (he2 : 1 < e.card)
    (he : convexHull ℝ (e : Set E3) ⊆ segment ℝ u v) (hus : u ∈ s) :
    Section34Incident e s ↔ v ∈ s := by
  refine ⟨fun h => ?_, fun hvs => section34Incident_of_subset_segment he hus hvs⟩
  by_contra hvs
  obtain ⟨x, hx, hxu⟩ := Finset.exists_mem_ne he2 u
  exact not_section34Incident_of_notMem_right hs huv hx (he (subset_convexHull ℝ _ hx)) hxu hvs h

theorem Section34CompactCutFrame.exists_patchEnum_of_vertex
    (hcut : Section34CompactCutFrame C K K' src srcBd) {t : Section34CompactSimplexIndex K 4}
    {a b c d : E3} (htabcd : t.1 = {a, b, c, d}) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {w : Section34CompactVertexIndex K K'}
    (hwa : w.1 = {a}) :
    ∃ (sK : Fin 3 → Section34CompactSimplexIndex K 3)
      (eK : Fin 3 → Section34CompactEdgeIndex K K'),
      (∀ k, Section34Incident (sK k).1 t.1) ∧ (∀ k, Section34Incident w.1 (sK k).1) ∧
      (∀ k, w.1 ⊆ (eK k).1) ∧ Function.Injective sK ∧ Function.Injective eK ∧
      (∀ k l, Section34Incident (eK l).1 (sK k).1 ↔ l = k ∨ l + 1 = k) ∧
      (∀ s : Section34CompactSimplexIndex K 3, Section34Incident s.1 t.1 →
        Section34Incident w.1 s.1 → ∃ k, s = sK k) ∧
      ∀ e : Section34CompactEdgeIndex K K', Section34Incident e.1 t.1 → w.1 ⊆ e.1 →
        ∃ k, e = eK k := by
  classical
  obtain ⟨-, -, -, -, hsub, -⟩ := id hcut
  have ht := t.2.1
  have hmem : ∀ x, x ∈ ({a, b, c, d} : Finset E3) → x ∈ t.1 := fun x hx => by
    rw [htabcd]
    exact hx
  have ha : a ∈ t.1 := hmem a (by simp)
  have hb : b ∈ t.1 := hmem b (by simp)
  have hc : c ∈ t.1 := hmem c (by simp)
  have hd : d ∈ t.1 := hmem d (by simp)
  have hpair : ∀ {x y : E3}, x ∈ t.1 → y ∈ t.1 → ({x, y} : Finset E3) ∈ K.faces :=
    fun hx hy => K.down_closed ht (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
      (Finset.insert_nonempty _ _)
  have hvert : ({a} : Finset E3) ∈ K.faces :=
    K.down_closed ht (Finset.singleton_subset_iff.mpr ha) (Finset.singleton_nonempty a)
  have hface : ∀ {x y z : E3}, x ∈ t.1 → y ∈ t.1 → z ∈ t.1 → x ≠ y → x ≠ z → y ≠ z →
      ({x, y, z} : Finset E3) ∈ K.faces ∧ ({x, y, z} : Finset E3).card = 3 :=
    fun hx hy hz hxy hxz hyz =>
      ⟨K.down_closed ht (Finset.insert_subset hx (Finset.insert_subset hy
        (Finset.singleton_subset_iff.mpr hz))) (Finset.insert_nonempty _ _),
        Finset.card_eq_three.mpr ⟨_, _, _, hxy, hxz, hyz, rfl⟩⟩
  have hsub3 : ∀ {x y z : E3}, x ∈ t.1 → y ∈ t.1 → z ∈ t.1 →
      Section34Incident ({x, y, z} : Finset E3) t.1 := fun hx hy hz q hq =>
    subset_convexHull ℝ _ ((Finset.insert_subset hx (Finset.insert_subset hy
      (Finset.singleton_subset_iff.mpr hz))) hq)
  have hwinc : ∀ s : Finset E3, a ∈ s → Section34Incident w.1 s := fun s has q hq => by
    rw [hwa, Finset.coe_singleton, mem_singleton_iff] at hq
    rw [hq]
    exact subset_convexHull ℝ _ has
  obtain ⟨eb, haeb, hebseg, hebu⟩ := hcut.exists_edgeIndex_mem_subset_segment hab (hpair ha hb)
  obtain ⟨ec, haec, hecseg, hecu⟩ := hcut.exists_edgeIndex_mem_subset_segment hac (hpair ha hc)
  obtain ⟨ed, haed, hedseg, hedu⟩ := hcut.exists_edgeIndex_mem_subset_segment had (hpair ha hd)
  have hcard2 : ∀ e : Section34CompactEdgeIndex K K', 1 < e.1.card := fun e => by
    rw [e.2.2.1]
    norm_num
  have hedge_ne : ∀ {e e' : Section34CompactEdgeIndex K K'} {x y : E3}, x ∈ t.1 → y ∈ t.1 →
      x ≠ y → convexHull ℝ (e.1 : Set E3) ⊆ segment ℝ a x →
      convexHull ℝ (e'.1 : Set E3) ⊆ segment ℝ a y → e ≠ e' := by
    intro e e' x y hx hy hxy he he' hee
    obtain ⟨z, hz, hza⟩ := Finset.exists_mem_ne (hcard2 e) a
    have hz1 := he (subset_convexHull ℝ _ hz)
    have hz2 : z ∈ segment ℝ a y := he' (by rw [← hee]; exact subset_convexHull ℝ _ hz)
    exact hza (segment_inter_segment_subset_singleton_of_mem_faces ht ha hx hy hxy ⟨hz1, hz2⟩)
  let sabd : Section34CompactSimplexIndex K 3 := ⟨{a, b, d}, hface ha hb hd hab had hbd⟩
  let sabc : Section34CompactSimplexIndex K 3 := ⟨{a, b, c}, hface ha hb hc hab hac hbc⟩
  let sacd : Section34CompactSimplexIndex K 3 := ⟨{a, c, d}, hface ha hc hd hac had hcd⟩
  have hsne : ∀ {s s' : Section34CompactSimplexIndex K 3} {x : E3}, x ∈ s'.1 → x ∉ s.1 →
      s ≠ s' := fun hx hxs h => hxs (by rw [h]; exact hx)
  have h01 : sabd ≠ sabc := hsne (x := c) (by simp [sabc]) (by
    simp only [sabd, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hac.symm, hbc.symm, hcd⟩)
  have h02 : sabd ≠ sacd := hsne (x := c) (by simp [sacd]) (by
    simp only [sabd, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hac.symm, hbc.symm, hcd⟩)
  have h12 : sabc ≠ sacd := hsne (x := d) (by simp [sacd]) (by
    simp only [sabc, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨had.symm, hbd.symm, hcd.symm⟩)
  have hbc' := hedge_ne hb hc hbc hebseg hecseg
  have hbd' := hedge_ne hb hd hbd hebseg hedseg
  have hcd' := hedge_ne hc hd hcd hecseg hedseg
  have hib : ∀ s : Finset E3, s ∈ K.faces → a ∈ s → (Section34Incident eb.1 s ↔ b ∈ s) :=
    fun s hs has => section34Incident_iff_mem_of_subset_segment hs (hpair ha hb) (hcard2 eb)
      hebseg has
  have hic : ∀ s : Finset E3, s ∈ K.faces → a ∈ s → (Section34Incident ec.1 s ↔ c ∈ s) :=
    fun s hs has => section34Incident_iff_mem_of_subset_segment hs (hpair ha hc) (hcard2 ec)
      hecseg has
  have hid : ∀ s : Finset E3, s ∈ K.faces → a ∈ s → (Section34Incident ed.1 s ↔ d ∈ s) :=
    fun s hs has => section34Incident_iff_mem_of_subset_segment hs (hpair ha hd) (hcard2 ed)
      hedseg has
  have i00 : Section34Incident eb.1 sabd.1 := (hib _ sabd.2.1 (by simp [sabd])).mpr (by simp [sabd])
  have i01 : ¬ Section34Incident ec.1 sabd.1 := fun h => by
    have h' := (hic _ sabd.2.1 (by simp [sabd])).mp h
    simp only [sabd, Finset.mem_insert, Finset.mem_singleton] at h'
    rcases h' with h' | h' | h'
    · exact hac h'.symm
    · exact hbc h'.symm
    · exact hcd h'
  have i02 : Section34Incident ed.1 sabd.1 := (hid _ sabd.2.1 (by simp [sabd])).mpr (by simp [sabd])
  have i10 : Section34Incident eb.1 sabc.1 := (hib _ sabc.2.1 (by simp [sabc])).mpr (by simp [sabc])
  have i11 : Section34Incident ec.1 sabc.1 := (hic _ sabc.2.1 (by simp [sabc])).mpr (by simp [sabc])
  have i12 : ¬ Section34Incident ed.1 sabc.1 := fun h => by
    have h' := (hid _ sabc.2.1 (by simp [sabc])).mp h
    simp only [sabc, Finset.mem_insert, Finset.mem_singleton] at h'
    rcases h' with h' | h' | h'
    · exact had h'.symm
    · exact hbd h'.symm
    · exact hcd h'.symm
  have i20 : ¬ Section34Incident eb.1 sacd.1 := fun h => by
    have h' := (hib _ sacd.2.1 (by simp [sacd])).mp h
    simp only [sacd, Finset.mem_insert, Finset.mem_singleton] at h'
    rcases h' with h' | h' | h'
    · exact hab h'.symm
    · exact hbc h'
    · exact hbd h'
  have i21 : Section34Incident ec.1 sacd.1 := (hic _ sacd.2.1 (by simp [sacd])).mpr (by simp [sacd])
  have i22 : Section34Incident ed.1 sacd.1 := (hid _ sacd.2.1 (by simp [sacd])).mpr (by simp [sacd])
  refine ⟨![sabd, sabc, sacd], ![eb, ec, ed], fun k => ?_, fun k => ?_, fun k => ?_,
    fun i j hij => ?_, fun i j hij => ?_, fun k l => ?_, fun s hs hws => ?_,
    fun e he hwe => ?_⟩
  · fin_cases k
    · exact hsub3 ha hb hd
    · exact hsub3 ha hb hc
    · exact hsub3 ha hc hd
  · fin_cases k
    · exact hwinc _ (by simp [sabd])
    · exact hwinc _ (by simp [sabc])
    · exact hwinc _ (by simp [sacd])
  · rw [hwa]
    fin_cases k
    · exact Finset.singleton_subset_iff.mpr haeb
    · exact Finset.singleton_subset_iff.mpr haec
    · exact Finset.singleton_subset_iff.mpr haed
  · fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exact absurd hij h01
      | exact absurd hij h01.symm
      | exact absurd hij h02
      | exact absurd hij h02.symm
      | exact absurd hij h12
      | exact absurd hij h12.symm
  · fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exact absurd hij hbc'
      | exact absurd hij hbc'.symm
      | exact absurd hij hbd'
      | exact absurd hij hbd'.symm
      | exact absurd hij hcd'
      | exact absurd hij hcd'.symm
  · fin_cases k <;> fin_cases l
    · exact iff_of_true i00 (by decide)
    · exact iff_of_false i01 (by decide)
    · exact iff_of_true i02 (by decide)
    · exact iff_of_true i10 (by decide)
    · exact iff_of_true i11 (by decide)
    · exact iff_of_false i12 (by decide)
    · exact iff_of_false i20 (by decide)
    · exact iff_of_true i21 (by decide)
    · exact iff_of_true i22 (by decide)
  · rcases section34CompactSimplexIndex_eq_of_incident ht htabcd hab hac had hbc hbd hcd s hs with
      h | h | h | h
    · exact ⟨2, Subtype.ext h⟩
    · exact ⟨1, Subtype.ext h⟩
    · refine absurd hws (not_section34Incident_of_notMem_left s.2.1 hvert
        (by rw [hwa]; exact Finset.mem_singleton_self a) ?_)
      rw [h]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hab, hac, had⟩
    · exact ⟨0, Subtype.ext h⟩
  · have hae : a ∈ e.1 := hwe (by rw [hwa]; exact Finset.mem_singleton_self a)
    obtain ⟨x, hx, y, hy, hxy, hexy⟩ :=
      exists_segment_of_incident_section34CompactEdgeIndex hsub ht e he
    have hax : a ∈ segment ℝ x y := hexy (subset_convexHull ℝ _ hae)
    have ha' := mem_convexHull_inter_of_mem_segment hvert (hpair hx hy) hax
      (by rw [Finset.coe_singleton, convexHull_singleton]; exact mem_singleton a)
    have hay : a = x ∨ a = y := by
      by_contra hne
      rw [not_or] at hne
      have hnot : a ∉ ({x, y} : Finset E3) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact hne
      rw [Finset.inter_singleton_of_notMem hnot, Finset.coe_empty, convexHull_empty] at ha'
      exact ha'
    obtain ⟨z, hz, hza, hez⟩ : ∃ z ∈ t.1, z ≠ a ∧
        convexHull ℝ (e.1 : Set E3) ⊆ segment ℝ a z := by
      rcases hay with h | h
      · rw [← h] at hexy
        exact ⟨y, hy, by rw [← h] at hxy; exact hxy.symm, hexy⟩
      · rw [← h, segment_symm] at hexy
        exact ⟨x, hx, by rw [← h] at hxy; exact hxy, hexy⟩
    rw [htabcd] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz | hz | hz
    · exact absurd hz hza
    · rw [hz] at hez
      exact ⟨0, hebu e hae hez⟩
    · rw [hz] at hez
      exact ⟨1, hecu e hae hez⟩
    · rw [hz] at hez
      exact ⟨2, hedu e hae hez⟩

theorem eq_or_eq_of_mem_convexHull_inter_pair {x y a b p : E3}
    (hp : p ∈ convexHull ℝ (({x, y} : Set E3) ∩ {a, b})) (hpb : p ≠ b) : a = x ∨ a = y := by
  by_contra hne
  rw [not_or] at hne
  have hsub : ({x, y} : Set E3) ∩ {a, b} ⊆ {b} := by
    rintro z ⟨hz1, hz2⟩
    rcases hz2 with hz2 | hz2
    · exfalso
      rw [hz2] at hz1
      rcases hz1 with h | h
      · exact hne.1 h
      · exact hne.2 h
    · exact hz2
  have h := convexHull_mono hsub hp
  rw [convexHull_singleton] at h
  exact hpb h

theorem Section34CompactCutFrame.exists_patchEnum_of_edge
    (hcut : Section34CompactCutFrame C K K' src srcBd) {t : Section34CompactSimplexIndex K 4}
    {a b c d : E3} (htabcd : t.1 = {a, b, c, d}) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {w : Section34CompactVertexIndex K K'} {p : E3}
    (hwp : w.1 = {p}) (hp : p ∈ segment ℝ a b) (hpa : p ≠ a) (hpb : p ≠ b) :
    ∃ (sK : Fin 2 → Section34CompactSimplexIndex K 3)
      (eK : Fin 2 → Section34CompactEdgeIndex K K'),
      (∀ k, Section34Incident (sK k).1 t.1) ∧ (∀ k, Section34Incident w.1 (sK k).1) ∧
      (∀ k, w.1 ⊆ (eK k).1) ∧ Function.Injective sK ∧ Function.Injective eK ∧
      (∀ k l, Section34Incident (eK l).1 (sK k).1 ↔ l = k ∨ l + 1 = k) ∧
      (∀ s : Section34CompactSimplexIndex K 3, Section34Incident s.1 t.1 →
        Section34Incident w.1 s.1 → ∃ k, s = sK k) ∧
      ∀ e : Section34CompactEdgeIndex K K', Section34Incident e.1 t.1 → w.1 ⊆ e.1 →
        ∃ k, e = eK k := by
  classical
  obtain ⟨-, -, -, -, hsub, -⟩ := id hcut
  have ht := t.2.1
  have hmem : ∀ x, x ∈ ({a, b, c, d} : Finset E3) → x ∈ t.1 := fun x hx => by
    rw [htabcd]
    exact hx
  have ha : a ∈ t.1 := hmem a (by simp)
  have hb : b ∈ t.1 := hmem b (by simp)
  have hc : c ∈ t.1 := hmem c (by simp)
  have hd : d ∈ t.1 := hmem d (by simp)
  have hpair : ∀ {x y : E3}, x ∈ t.1 → y ∈ t.1 → ({x, y} : Finset E3) ∈ K.faces :=
    fun hx hy => K.down_closed ht (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
      (Finset.insert_nonempty _ _)
  have hface : ∀ {x y z : E3}, x ∈ t.1 → y ∈ t.1 → z ∈ t.1 → x ≠ y → x ≠ z → y ≠ z →
      ({x, y, z} : Finset E3) ∈ K.faces ∧ ({x, y, z} : Finset E3).card = 3 :=
    fun hx hy hz hxy hxz hyz =>
      ⟨K.down_closed ht (Finset.insert_subset hx (Finset.insert_subset hy
        (Finset.singleton_subset_iff.mpr hz))) (Finset.insert_nonempty _ _),
        Finset.card_eq_three.mpr ⟨_, _, _, hxy, hxz, hyz, rfl⟩⟩
  have hsub3 : ∀ {x y z : E3}, x ∈ t.1 → y ∈ t.1 → z ∈ t.1 →
      Section34Incident ({x, y, z} : Finset E3) t.1 := fun hx hy hz q hq =>
    subset_convexHull ℝ _ ((Finset.insert_subset hx (Finset.insert_subset hy
      (Finset.singleton_subset_iff.mpr hz))) hq)
  have hpw : p ∈ w.1 := by
    rw [hwp]
    exact Finset.mem_singleton_self p
  have hwinc : ∀ s : Finset E3, a ∈ s → b ∈ s → Section34Incident w.1 s := fun s has hbs q hq => by
    rw [hwp, Finset.coe_singleton, mem_singleton_iff] at hq
    rw [hq]
    exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ has)
      (subset_convexHull ℝ _ hbs) hp
  have hcard2 : ∀ e : Section34CompactEdgeIndex K K', 1 < e.1.card := fun e => by
    rw [e.2.2.1]
    norm_num
  have hedge_eq : ∀ e e' : Section34CompactEdgeIndex K K', e.1 ⊆ e'.1 → e = e' := fun e e' h =>
    Subtype.ext (Finset.eq_of_subset_of_card_le h (by rw [e.2.2.1, e'.2.2.1]))
  obtain ⟨n, wv, ev, -, hw0, hwn, hwpt, hev, -, hsurj, hfar⟩ :=
    hcut.exists_vertexIndex_path hab (hpair ha hb)
  obtain ⟨i, hi, hwi⟩ := hsurj w ⟨p, hp, hwp⟩
  have hi0 : i ≠ 0 := by
    rintro rfl
    rw [← hwi, hwp] at hw0
    exact hpa (Finset.singleton_injective hw0)
  have hin : i ≠ n := by
    intro h
    rw [h] at hwi
    rw [← hwi, hwp] at hwn
    exact hpb (Finset.singleton_injective hwn)
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hj2 : j + 2 ≤ n := by omega
  have hevseg : ∀ i < n, convexHull ℝ ((ev i).1 : Set E3) ⊆ segment ℝ a b := by
    intro i hi
    refine convexHull_min (fun z hz => ?_) (convex_segment a b)
    rw [Finset.mem_coe, hev i hi, Finset.mem_union] at hz
    rcases hz with hz | hz
    · obtain ⟨q, hq, hwq, -⟩ := hwpt i hi.le
      rw [hwq, Finset.mem_singleton] at hz
      rw [hz]
      exact hq
    · obtain ⟨q, hq, hwq, -⟩ := hwpt (i + 1) hi
      rw [hwq, Finset.mem_singleton] at hz
      rw [hz]
      exact hq
  have hwe0 : w.1 ⊆ (ev j).1 := by
    rw [hwi, hev j (by omega)]
    exact Finset.subset_union_right
  have hwe1 : w.1 ⊆ (ev (j + 1)).1 := by
    rw [hwi, hev (j + 1) (by omega)]
    exact Finset.subset_union_left
  have hne_e : ev j ≠ ev (j + 1) := by
    intro h
    have h1 : (wv j).1 ⊆ (ev (j + 1)).1 := by
      rw [← h, hev j (by omega)]
      exact Finset.subset_union_left
    have h2 : (wv (j + 2)).1 ⊆ (ev (j + 1)).1 := by
      rw [hev (j + 1) (by omega)]
      exact Finset.subset_union_right
    exact hfar j (by omega) (j + 2) hj2 (by omega) (ev (j + 1)) h1 h2
  let sabc : Section34CompactSimplexIndex K 3 := ⟨{a, b, c}, hface ha hb hc hab hac hbc⟩
  let sabd : Section34CompactSimplexIndex K 3 := ⟨{a, b, d}, hface ha hb hd hab had hbd⟩
  have hne_s : sabc ≠ sabd := fun h => by
    have hc' : c ∈ ({a, b, d} : Finset E3) := by
      have h' : ({a, b, c} : Finset E3) = {a, b, d} := congrArg Subtype.val h
      rw [← h']
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
    rcases hc' with h' | h' | h'
    · exact hac h'.symm
    · exact hbc h'.symm
    · exact hcd h'
  have hinc_all : ∀ i < n, ∀ s : Finset E3, a ∈ s → b ∈ s → Section34Incident (ev i).1 s :=
    fun i hi s has hbs => section34Incident_of_subset_segment (hevseg i hi) has hbs
  refine ⟨![sabc, sabd], ![ev j, ev (j + 1)], fun k => ?_, fun k => ?_, fun k => ?_,
    fun i' j' hij => ?_, fun i' j' hij => ?_, fun k l => ?_, fun s hs hws => ?_,
    fun e he hwe => ?_⟩
  · fin_cases k
    · exact hsub3 ha hb hc
    · exact hsub3 ha hb hd
  · fin_cases k
    · exact hwinc _ (by simp [sabc]) (by simp [sabc])
    · exact hwinc _ (by simp [sabd]) (by simp [sabd])
  · fin_cases k
    · exact hwe0
    · exact hwe1
  · fin_cases i' <;> fin_cases j'
    all_goals first
      | rfl
      | exact absurd hij hne_s
      | exact absurd hij hne_s.symm
  · fin_cases i' <;> fin_cases j'
    all_goals first
      | rfl
      | exact absurd hij hne_e
      | exact absurd hij hne_e.symm
  · fin_cases k <;> fin_cases l
    · exact iff_of_true (hinc_all j (by omega) _ (by simp [sabc]) (by simp [sabc])) (by decide)
    · exact iff_of_true (hinc_all (j + 1) (by omega) _ (by simp [sabc]) (by simp [sabc]))
        (by decide)
    · exact iff_of_true (hinc_all j (by omega) _ (by simp [sabd]) (by simp [sabd])) (by decide)
    · exact iff_of_true (hinc_all (j + 1) (by omega) _ (by simp [sabd]) (by simp [sabd]))
        (by decide)
  · rcases section34CompactSimplexIndex_eq_of_incident ht htabcd hab hac had hbc hbd hcd s hs with
      h | h | h | h
    · refine absurd hws (not_section34Incident_of_notMem_right s.2.1 (hpair ha hb) hpw hp hpa ?_)
      rw [h]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hab.symm, hbc, hbd⟩
    · exact ⟨0, Subtype.ext h⟩
    · refine absurd hws (not_section34Incident_of_notMem_right s.2.1 (hpair hb ha) hpw
        (by rw [segment_symm]; exact hp) hpb ?_)
      rw [h]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hab, hac, had⟩
    · exact ⟨1, Subtype.ext h⟩
  · have hpe : p ∈ e.1 := hwe hpw
    obtain ⟨x, hx, y, hy, hxy, hexy⟩ :=
      exists_segment_of_incident_section34CompactEdgeIndex hsub ht e he
    have hpxy : p ∈ segment ℝ x y := hexy (subset_convexHull ℝ _ hpe)
    have hpc := segment_inter_segment_subset_of_mem_faces (hpair hx hy) (hpair ha hb) ⟨hpxy, hp⟩
    have hax := eq_or_eq_of_mem_convexHull_inter_pair hpc hpb
    rw [Set.pair_comm a b] at hpc
    have hbx := eq_or_eq_of_mem_convexHull_inter_pair hpc hpa
    have hseg : segment ℝ x y = segment ℝ a b := by
      rcases hax with h1 | h1 <;> rcases hbx with h2 | h2
      · exact absurd (h1.trans h2.symm) hab
      · rw [← h1, ← h2]
      · rw [← h1, ← h2, segment_symm]
      · exact absurd (h1.trans h2.symm) hab
    have hes : convexHull ℝ (e.1 : Set E3) ⊆ segment ℝ a b := by
      rw [← hseg]
      exact hexy
    obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne (hcard2 e) p
    have hqK : ({q} : Finset E3) ∈ K'.faces :=
      K'.down_closed e.2.1 (Finset.singleton_subset_iff.mpr hq) (Finset.singleton_nonempty q)
    obtain ⟨wq, hwq⟩ := exists_section34CompactVertexIndex_eq_singleton hqK
      (e.2.2.2 (subset_convexHull ℝ _ hq))
    obtain ⟨i', hi', rfl⟩ := hsurj wq ⟨q, hes (subset_convexHull ℝ _ hq), hwq⟩
    have hqe : (wv i').1 ⊆ e.1 := by
      rw [hwq]
      exact Finset.singleton_subset_iff.mpr hq
    have hpe' : (wv (j + 1)).1 ⊆ e.1 := by
      rw [← hwi]
      exact hwe
    have hi'ne : i' ≠ j + 1 := by
      intro h
      rw [h, ← hwi, hwp] at hwq
      exact hqp (Finset.singleton_injective hwq).symm
    have hcase : i' = j ∨ i' = j + 2 := by
      by_contra hne
      rw [not_or] at hne
      rcases Nat.lt_or_gt_of_ne hi'ne with h | h
      · exact hfar i' hi' (j + 1) (by omega) (by omega) e hqe hpe'
      · exact hfar (j + 1) (by omega) i' hi' (by omega) e hpe' hqe
    rcases hcase with h | h
    · refine ⟨0, (hedge_eq (ev j) e ?_).symm⟩
      rw [hev j (by omega)]
      rw [h] at hqe
      exact Finset.union_subset hqe hpe'
    · refine ⟨1, (hedge_eq (ev (j + 1)) e ?_).symm⟩
      rw [hev (j + 1) (by omega)]
      rw [h] at hqe
      exact Finset.union_subset hpe' hqe

theorem Section34CompactCutFrame.exists_patchEnum
    (hcut : Section34CompactCutFrame C K K' src srcBd) (t : Section34CompactSimplexIndex K 4)
    {w : Section34CompactVertexIndex K K'} (hw : Section34Incident w.1 t.1) :
    ∃ (m : ℕ) (sK : Fin (m + 2) → Section34CompactSimplexIndex K 3)
      (eK : Fin (m + 2) → Section34CompactEdgeIndex K K'),
      (∀ k, Section34Incident (sK k).1 t.1) ∧ (∀ k, Section34Incident w.1 (sK k).1) ∧
      (∀ k, w.1 ⊆ (eK k).1) ∧ Function.Injective sK ∧ Function.Injective eK ∧
      (∀ k l, Section34Incident (eK l).1 (sK k).1 ↔ l = k ∨ l + 1 = k) ∧
      (∀ s : Section34CompactSimplexIndex K 3, Section34Incident s.1 t.1 →
        Section34Incident w.1 s.1 → ∃ k, s = sK k) ∧
      ∀ e : Section34CompactEdgeIndex K K', Section34Incident e.1 t.1 → w.1 ⊆ e.1 →
        ∃ k, e = eK k := by
  classical
  obtain ⟨p, hwp⟩ := Finset.card_eq_one.mp w.2.2.1
  have hpw : p ∈ (w.1 : Set E3) := by
    rw [hwp]
    exact Finset.mem_coe.mpr (Finset.mem_singleton_self p)
  obtain ⟨x, hx, y, hy, hpxy⟩ := exists_mem_segment_of_mem_convexHull_graphSkeleton t.2.1
    (hw hpw) (w.2.2.2 (subset_convexHull ℝ _ hpw))
  have hvertex : ∀ v ∈ t.1, p = v → ∃ (sK : Fin 3 → Section34CompactSimplexIndex K 3)
      (eK : Fin 3 → Section34CompactEdgeIndex K K'),
      (∀ k, Section34Incident (sK k).1 t.1) ∧ (∀ k, Section34Incident w.1 (sK k).1) ∧
      (∀ k, w.1 ⊆ (eK k).1) ∧ Function.Injective sK ∧ Function.Injective eK ∧
      (∀ k l, Section34Incident (eK l).1 (sK k).1 ↔ l = k ∨ l + 1 = k) ∧
      (∀ s : Section34CompactSimplexIndex K 3, Section34Incident s.1 t.1 →
        Section34Incident w.1 s.1 → ∃ k, s = sK k) ∧
      ∀ e : Section34CompactEdgeIndex K K', Section34Incident e.1 t.1 → w.1 ⊆ e.1 →
        ∃ k, e = eK k := by
    intro v hv hpv
    have hcard : (t.1.erase v).card = 3 := by
      rw [Finset.card_erase_of_mem hv, t.2.2]
    obtain ⟨b, c, d, hbc, hbd, hcd, hbcd⟩ := Finset.card_eq_three.mp hcard
    have hmem : ∀ z, z ∈ ({b, c, d} : Finset E3) → z ≠ v := fun z hz => by
      rw [← hbcd] at hz
      exact Finset.ne_of_mem_erase hz
    have htv : t.1 = {v, b, c, d} := by
      rw [← Finset.insert_erase hv, hbcd]
    exact hcut.exists_patchEnum_of_vertex htv (hmem b (by simp)).symm (hmem c (by simp)).symm
      (hmem d (by simp)).symm hbc hbd hcd (by rw [hwp, hpv])
  by_cases hpx : p = x
  · obtain ⟨sK, eK, h⟩ := hvertex x hx hpx
    exact ⟨1, sK, eK, h⟩
  by_cases hpy : p = y
  · obtain ⟨sK, eK, h⟩ := hvertex y hy hpy
    exact ⟨1, sK, eK, h⟩
  have hxy : x ≠ y := by
    intro h
    rw [h, segment_same, mem_singleton_iff] at hpxy
    exact hpy hpxy
  have hy' : y ∈ t.1.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩
  have hcard : ((t.1.erase x).erase y).card = 2 := by
    rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx, t.2.2]
  obtain ⟨c, d, hcd, hcdeq⟩ := Finset.card_eq_two.mp hcard
  have hmem : ∀ z, z ∈ ({c, d} : Finset E3) → z ≠ y ∧ z ≠ x := fun z hz => by
    rw [← hcdeq] at hz
    exact ⟨Finset.ne_of_mem_erase hz, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz)⟩
  have htxy : t.1 = {x, y, c, d} := by
    rw [← Finset.insert_erase hx, ← Finset.insert_erase hy', hcdeq]
  obtain ⟨sK, eK, h⟩ := hcut.exists_patchEnum_of_edge htxy hxy (hmem c (by simp)).2.symm
    (hmem d (by simp)).2.symm (hmem c (by simp)).1.symm (hmem d (by simp)).1.symm hcd hwp hpxy
    hpx hpy
  exact ⟨0, sK, eK, h⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactPatchEnumeration.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactResidualPatchCells.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {f₁ : E3 → E3}
  {fblBd tgtD tgtDBd : Section34CompactSimplexIndex K 3 → Set E3}
  {tgtA tgtABd : Section34CompactArcIndex K K' → Set E3}
  {tgtP : Section34CompactMarkIndex K K' → Set E3}

theorem Section34CompactCutFrame.exists_residualPatch_boundary
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (hdisk : Section34CompactFaceDiskFamily K K' (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {t : Section34CompactSimplexIndex K 4} {R : Set E3} (hR : IsPLBall 3 R)
    (hDR : ∀ s : Section34CompactSimplexIndex K 3, Section34Incident s.1 t.1 →
      tgtD s ⊆ frontier R)
    (hfr : frontier R ⊆ (⋃ (w : Section34CompactVertexIndex K K') (_ : Section34Incident w.1 t.1),
        section34CompactVertexBallImage src f₁ w) ∪
      ⋃ (s : Section34CompactSimplexIndex K 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : Disjoint (interior R) (⋃ (w : Section34CompactVertexIndex K K')
      (_ : Section34Incident w.1 t.1), section34CompactVertexBallImage src f₁ w))
    (hio : ∀ a : Section34CompactArcIndex K K', Section34Incident a.1.1.1 t.1 → ∀ y ∈ tgtA a,
      (∀ e : Section34CompactEdgeIndex K K', y ∉ section34CompactSplitDiskImage src f₁ e) →
      ∀ U ∈ 𝓝 y,
        (∃ z ∈ U, z ∈ frontier (section34CompactVertexBallImage src f₁ a.1.2) ∧ z ∈ R ∧
          z ∉ tgtD a.1.1) ∧
        ∃ z ∈ U, z ∈ frontier (section34CompactVertexBallImage src f₁ a.1.2) ∧ z ∉ R)
    (h7 : ∀ w : Section34CompactVertexIndex K K', ¬ Section34Incident w.1 t.1 →
      R ∩ section34CompactVertexBallImage src f₁ w = ∅)
    {w : Section34CompactVertexIndex K K'} (hw : Section34Incident w.1 t.1) :
    ∃ q : (Fin 3 → ℝ) → E3, IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
        (R ∩ section34CompactVertexBallImage src f₁ w) ∧
      q '' stdSimplexBoundary 2 =
        (⋃ (a : Section34CompactArcIndex K K')
          (_ : a.1.2 = w ∧ Section34Incident a.1.1.1 t.1), tgtA a) ∪
        ⋃ (i : Section34CompactEdgeArcIndex K K') (_ : i.1.1 = t ∧ w.1 ⊆ i.1.2.1),
          R ∩ section34CompactSplitDiskImage src f₁ i.1.2 := by
  obtain ⟨m, sK, eK, hsK, hwsK, hweK, hsinj, heinj, hinc, hscomp, hecomp⟩ :=
    hcut.exists_patchEnum t hw
  obtain ⟨⟨q, hq, hqb⟩, -⟩ := hcut.exists_residualPatch hf₁ hdisk hR hDR hfr hint hio h7 hsK hwsK
    hweK hsinj heinj hinc hscomp hecomp
  have heKt : ∀ k, Section34Incident (eK k).1 t.1 := fun k z hz =>
    convexHull_min (hsK k) (convex_convexHull ℝ _) (((hinc k k).mpr (Or.inl rfl)) hz)
  refine ⟨q, hq, ?_⟩
  rw [hqb]
  congr 1
  · ext y
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨k, hy⟩
      exact ⟨⟨(sK k, w), hwsK k⟩, ⟨rfl, hsK k⟩, hy⟩
    · rintro ⟨a, ⟨haw, hat⟩, hy⟩
      have hwa : Section34Incident w.1 a.1.1.1 := by
        rw [← haw]
        exact a.2
      obtain ⟨k, hk⟩ := hscomp a.1.1 hat hwa
      have ha : a = ⟨(sK k, w), hwsK k⟩ := Subtype.ext (Prod.ext hk haw)
      rw [ha] at hy
      exact ⟨k, hy⟩
  · ext y
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨k, hy⟩
      exact ⟨⟨(t, eK k), heKt k⟩, ⟨rfl, hweK k⟩, hy⟩
    · rintro ⟨i, ⟨hit, hwi⟩, hy⟩
      have hie : Section34Incident i.1.2.1 t.1 := by
        rw [← hit]
        exact i.2
      obtain ⟨k, hk⟩ := hecomp i.1.2 hie hwi
      rw [hk] at hy
      exact ⟨k, hy⟩

theorem Section34CompactCutFrame.exists_residualEdgeArc
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (hdisk : Section34CompactFaceDiskFamily K K' (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {t : Section34CompactSimplexIndex K 4} {R : Set E3} (hR : IsPLBall 3 R)
    (hDR : ∀ s : Section34CompactSimplexIndex K 3, Section34Incident s.1 t.1 →
      tgtD s ⊆ frontier R)
    (hfr : frontier R ⊆ (⋃ (w : Section34CompactVertexIndex K K') (_ : Section34Incident w.1 t.1),
        section34CompactVertexBallImage src f₁ w) ∪
      ⋃ (s : Section34CompactSimplexIndex K 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : Disjoint (interior R) (⋃ (w : Section34CompactVertexIndex K K')
      (_ : Section34Incident w.1 t.1), section34CompactVertexBallImage src f₁ w))
    (hio : ∀ a : Section34CompactArcIndex K K', Section34Incident a.1.1.1 t.1 → ∀ y ∈ tgtA a,
      (∀ e : Section34CompactEdgeIndex K K', y ∉ section34CompactSplitDiskImage src f₁ e) →
      ∀ U ∈ 𝓝 y,
        (∃ z ∈ U, z ∈ frontier (section34CompactVertexBallImage src f₁ a.1.2) ∧ z ∈ R ∧
          z ∉ tgtD a.1.1) ∧
        ∃ z ∈ U, z ∈ frontier (section34CompactVertexBallImage src f₁ a.1.2) ∧ z ∉ R)
    (h7 : ∀ w : Section34CompactVertexIndex K K', ¬ Section34Incident w.1 t.1 →
      R ∩ section34CompactVertexBallImage src f₁ w = ∅)
    {e : Section34CompactEdgeIndex K K'} (he : Section34Incident e.1 t.1) :
    ∃ γ : ℝ → E3,
      IsPLHomeomorphOn γ (Icc 0 1) (R ∩ section34CompactSplitDiskImage src f₁ e) ∧
      ({γ 0, γ 1} : Set E3) = ⋃ (p : Section34CompactMarkIndex K K')
        (_ : p.1.2 = e ∧ Section34Incident p.1.1.1 t.1), tgtP p := by
  obtain ⟨w, w', -, hew, -⟩ := hcut.splitDiskImage_eq_inter hf₁ e
  have hwe : w.1 ⊆ e.1 := by
    have h : (w.1 : Set E3) ⊆ e.1 := by
      rw [hew]
      exact subset_union_left
    exact Finset.coe_subset.mp h
  have hw : Section34Incident w.1 t.1 := fun z hz => he (hwe hz)
  obtain ⟨m, sK, eK, hsK, hwsK, hweK, hsinj, heinj, hinc, hscomp, hecomp⟩ :=
    hcut.exists_patchEnum t hw
  obtain ⟨-, hI⟩ := hcut.exists_residualPatch hf₁ hdisk hR hDR hfr hint hio h7 hsK hwsK
    hweK hsinj heinj hinc hscomp hecomp
  obtain ⟨k, rfl⟩ := hecomp e he hwe
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := hI k
  refine ⟨γ, hγ, ?_⟩
  have hmark := hdisk.faceDisk_inter_splitDiskImage_eq hcut hf₁
  apply Subset.antisymm
  · rintro y (hy | hy)
    · refine mem_iUnion₂.mpr ⟨⟨(sK k, eK k), (hinc k k).mpr (Or.inl rfl)⟩, ⟨rfl, hsK k⟩,
        (hmark _).subset ?_⟩
      change y ∈ tgtD (sK k) ∩ section34CompactSplitDiskImage src f₁ (eK k)
      rw [hγ0, hy]
      exact mem_singleton _
    · refine mem_iUnion₂.mpr ⟨⟨(sK (k + 1), eK k), (hinc (k + 1) k).mpr (Or.inr rfl)⟩,
        ⟨rfl, hsK (k + 1)⟩, (hmark _).subset ?_⟩
      change y ∈ tgtD (sK (k + 1)) ∩ section34CompactSplitDiskImage src f₁ (eK k)
      rw [hγ1, mem_singleton_iff.mp hy]
      exact mem_singleton _
  · intro y hy
    obtain ⟨p, ⟨hpe, hpt⟩, hy⟩ := mem_iUnion₂.mp hy
    rw [← hmark] at hy
    have hps : Section34Incident (eK k).1 p.1.1.1 := by
      rw [← hpe]
      exact p.2
    have hwp : Section34Incident w.1 p.1.1.1 := fun z hz => hps (hweK k hz)
    obtain ⟨j, hj⟩ := hscomp p.1.1 hpt hwp
    rw [hj] at hps hy
    rw [hpe] at hy
    rcases (hinc j k).mp hps with h | h
    · rw [← h, hγ0] at hy
      exact Or.inl hy
    · rw [← h, hγ1] at hy
      exact Or.inr hy

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactResidualPatchCells.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactResidualPairs.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {f₁ : E3 → E3}
  {fblBd tgtD tgtDBd : Section34CompactSimplexIndex K 3 → Set E3}
  {tgtA tgtABd : Section34CompactArcIndex K K' → Set E3}
  {tgtP : Section34CompactMarkIndex K K' → Set E3}

theorem interior_residual_inter_residual_eq_empty
    (hdisk : Section34CompactFaceDiskFamily K K' (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {Rf : Section34CompactSimplexIndex K 4 → Set E3} (hR : ∀ t, IsPLBall 3 (Rf t))
    (hDR : ∀ (t : Section34CompactSimplexIndex K 4) (s : Section34CompactSimplexIndex K 3),
      Section34Incident s.1 t.1 → tgtD s ⊆ frontier (Rf t))
    (hfr : ∀ t : Section34CompactSimplexIndex K 4, frontier (Rf t) ⊆
      (⋃ (w : Section34CompactVertexIndex K K') (_ : Section34Incident w.1 t.1),
        section34CompactVertexBallImage src f₁ w) ∪
      ⋃ (s : Section34CompactSimplexIndex K 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : ∀ t : Section34CompactSimplexIndex K 4, Disjoint (interior (Rf t))
      (⋃ (w : Section34CompactVertexIndex K K') (_ : Section34Incident w.1 t.1),
        section34CompactVertexBallImage src f₁ w))
    (h7 : ∀ (t : Section34CompactSimplexIndex K 4) (w : Section34CompactVertexIndex K K'),
      ¬ Section34Incident w.1 t.1 → Rf t ∩ section34CompactVertexBallImage src f₁ w = ∅)
    (h9 : ∀ (t : Section34CompactSimplexIndex K 4) (s : Section34CompactSimplexIndex K 3),
      ¬ Section34Incident s.1 t.1 → Rf t ∩ tgtD s = ∅)
    {t t' : Section34CompactSimplexIndex K 4} (htt : t ≠ t') :
    interior (Rf t') ∩ Rf t = ∅ := by
  classical
  have hdim : Module.finrank ℝ E3 = 2 + 1 := by simp
  obtain ⟨hD1, -⟩ := id hdisk
  have hsub : ¬ t'.1 ⊆ t.1 := fun h => htt (Subtype.ext
    (Finset.eq_of_subset_of_card_le h (le_of_eq (by rw [t.2.2, t'.2.2]))).symm)
  obtain ⟨x, hxt', hxt⟩ := Finset.not_subset.mp hsub
  have hcard : (t'.1.erase x).card = 3 := by
    rw [Finset.card_erase_of_mem hxt', t'.2.2]
  obtain ⟨y, z, u, hyz, -, -, hyzu⟩ := Finset.card_eq_three.mp hcard
  have hy : y ∈ t'.1.erase x := by
    rw [hyzu]
    simp
  have hz : z ∈ t'.1.erase x := by
    rw [hyzu]
    simp
  have hxyz : ({x, y, z} : Finset E3) ⊆ t'.1 := Finset.insert_subset hxt'
    (Finset.insert_subset (Finset.mem_of_mem_erase hy)
      (Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase hz)))
  let s : Section34CompactSimplexIndex K 3 :=
    ⟨{x, y, z}, K.down_closed t'.2.1 hxyz (Finset.insert_nonempty _ _),
      Finset.card_eq_three.mpr ⟨x, y, z, (Finset.ne_of_mem_erase hy).symm,
        (Finset.ne_of_mem_erase hz).symm, hyz, rfl⟩⟩
  have hs' : Section34Incident s.1 t'.1 := fun q hq => subset_convexHull ℝ _ (hxyz hq)
  have hs : ¬ Section34Incident s.1 t.1 :=
    not_section34Incident_of_notMem_left t.2.1
      (K.down_closed t'.2.1 (Finset.singleton_subset_iff.mpr hxt') (Finset.singleton_nonempty x))
      (Finset.mem_insert_self x _) hxt
  have hdisj : Disjoint (interior (Rf t')) (frontier (Rf t)) := by
    refine Set.disjoint_left.mpr fun q hq hqR => ?_
    rcases hfr t hqR with hq' | hq'
    · obtain ⟨w, -, hqw⟩ := mem_iUnion₂.mp hq'
      by_cases hw' : Section34Incident w.1 t'.1
      · exact Set.disjoint_left.mp (hint t') hq (mem_iUnion₂.mpr ⟨w, hw', hqw⟩)
      · have h0 : q ∈ Rf t' ∩ section34CompactVertexBallImage src f₁ w :=
          ⟨interior_subset hq, hqw⟩
        rw [h7 t' w hw'] at h0
        exact h0
    · obtain ⟨s', -, hqs'⟩ := mem_iUnion₂.mp hq'
      by_cases hs'' : Section34Incident s'.1 t'.1
      · exact Set.disjoint_left.mp disjoint_interior_frontier hq (hDR t' s' hs'' hqs')
      · have h0 : q ∈ Rf t' ∩ tgtD s' := ⟨interior_subset hq, hqs'⟩
        rw [h9 t' s' hs''] at h0
        exact h0
  rcases subset_interior_or_subset_compl_of_disjoint_frontier (hR t).isPolyhedron.isClosed
    ((hR t').isConnected_interior_of_finrank hdim).isPreconnected hdisj with hsub' | hsub'
  · exfalso
    obtain ⟨q, hq⟩ := (hD1 s).nonempty
    have hqR' : q ∈ Rf t' := (hR t').isPolyhedron.isClosed.frontier_subset (hDR t' s hs' hq)
    rw [← (hR t').closure_interior_of_finrank hdim] at hqR'
    have hqR : q ∈ Rf t :=
      closure_minimal (hsub'.trans interior_subset) (hR t).isPolyhedron.isClosed hqR'
    have h0 : q ∈ Rf t ∩ tgtD s := ⟨hqR, hq⟩
    rw [h9 t s hs] at h0
    exact h0
  · exact eq_empty_iff_forall_notMem.mpr fun q hq => hsub' hq.1 hq.2

theorem Section34CompactCutFrame.residual_inter_residual_subset
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (hdisk : Section34CompactFaceDiskFamily K K' (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {Rf : Section34CompactSimplexIndex K 4 → Set E3} (hR : ∀ t, IsPLBall 3 (Rf t))
    (hDR : ∀ (t : Section34CompactSimplexIndex K 4) (s : Section34CompactSimplexIndex K 3),
      Section34Incident s.1 t.1 → tgtD s ⊆ frontier (Rf t))
    (hfr : ∀ t : Section34CompactSimplexIndex K 4, frontier (Rf t) ⊆
      (⋃ (w : Section34CompactVertexIndex K K') (_ : Section34Incident w.1 t.1),
        section34CompactVertexBallImage src f₁ w) ∪
      ⋃ (s : Section34CompactSimplexIndex K 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : ∀ t : Section34CompactSimplexIndex K 4, Disjoint (interior (Rf t))
      (⋃ (w : Section34CompactVertexIndex K K') (_ : Section34Incident w.1 t.1),
        section34CompactVertexBallImage src f₁ w))
    (h7 : ∀ (t : Section34CompactSimplexIndex K 4) (w : Section34CompactVertexIndex K K'),
      ¬ Section34Incident w.1 t.1 → Rf t ∩ section34CompactVertexBallImage src f₁ w = ∅)
    (h9 : ∀ (t : Section34CompactSimplexIndex K 4) (s : Section34CompactSimplexIndex K 3),
      ¬ Section34Incident s.1 t.1 → Rf t ∩ tgtD s = ∅)
    {t t' : Section34CompactSimplexIndex K 4} (htt : t ≠ t') :
    Rf t ∩ Rf t' ⊆ ⋃ s, tgtD s := by
  have hdim : Module.finrank ℝ E3 = 2 + 1 := by simp
  obtain ⟨hD1, -⟩ := id hdisk
  have hDc : ∀ s, IsClosed (tgtD s) := fun s => (hD1 s).isCompact.isClosed
  have hb := interior_residual_inter_residual_eq_empty hdisk hR hDR hfr hint h7 h9 htt
  have hb' := interior_residual_inter_residual_eq_empty hdisk hR hDR hfr hint h7 h9 htt.symm
  intro y hy
  by_contra hyD
  have hyD' : ∀ s : Section34CompactSimplexIndex K 3, y ∉ tgtD s := fun s hys =>
    hyD (mem_iUnion.mpr ⟨s, hys⟩)
  have hyi : y ∉ interior (Rf t) := fun hyi => by
    have h0 : y ∈ interior (Rf t) ∩ Rf t' := ⟨hyi, hy.2⟩
    rw [hb'] at h0
    exact h0
  have hyfr : y ∈ frontier (⋃ w, section34CompactVertexBallImage src f₁ w) := by
    rcases hfr t ⟨subset_closure hy.1, hyi⟩ with hyV | hyV'
    · obtain ⟨w, -, hyw⟩ := mem_iUnion₂.mp hyV
      refine ⟨subset_closure (mem_iUnion.mpr ⟨w, hyw⟩), fun hyint => ?_⟩
      have hyc : y ∈ closure (interior (Rf t)) := by
        rw [(hR t).closure_interior_of_finrank hdim]
        exact hy.1
      obtain ⟨q, hqV, hqR⟩ := mem_closure_iff.mp hyc _ isOpen_interior hyint
      obtain ⟨u, hqu⟩ := mem_iUnion.mp (interior_subset hqV)
      by_cases hu : Section34Incident u.1 t.1
      · exact Set.disjoint_left.mp (hint t) hqR (mem_iUnion₂.mpr ⟨u, hu, hqu⟩)
      · have h0 : q ∈ Rf t ∩ section34CompactVertexBallImage src f₁ u :=
          ⟨interior_subset hqR, hqu⟩
        rw [h7 t u hu] at h0
        exact h0
    · obtain ⟨s, -, hys⟩ := mem_iUnion₂.mp hyV'
      exact absurd hys (hyD' s)
  obtain ⟨U, hU, hUR⟩ := hcut.exists_mem_nhds_sdiff_iUnion_subset_residual hf₁ (hR t) (hfr t)
    (hint t) hDc (h7 t) hy.1 hyfr fun s _ => hyD' s
  obtain ⟨U', hU', hUR'⟩ := hcut.exists_mem_nhds_sdiff_iUnion_subset_residual hf₁ (hR t')
    (hfr t') (hint t') hDc (h7 t') hy.2 hyfr fun s _ => hyD' s
  have hyc : y ∈ closure (⋃ w, section34CompactVertexBallImage src f₁ w)ᶜ := by
    rw [closure_compl]
    exact hyfr.2
  obtain ⟨q, ⟨hqU, hqU'⟩, hqV⟩ := mem_closure_iff_nhds.mp hyc (U ∩ U') (Filter.inter_mem hU hU')
  have h0 : q ∈ interior (Rf t') ∩ Rf t :=
    ⟨hUR' ⟨hqU', hqV⟩, interior_subset (hUR ⟨hqU, hqV⟩)⟩
  rw [hb] at h0
  exact h0

theorem Section34CompactCutFrame.exists_mem_nhds_frontier_subset_union
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (hdisk : Section34CompactFaceDiskFamily K K' (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {Rf : Section34CompactSimplexIndex K 4 → Set E3} (hR : ∀ t, IsPLBall 3 (Rf t))
    (hDR : ∀ (t : Section34CompactSimplexIndex K 4) (s : Section34CompactSimplexIndex K 3),
      Section34Incident s.1 t.1 → tgtD s ⊆ frontier (Rf t))
    (hfr : ∀ t : Section34CompactSimplexIndex K 4, frontier (Rf t) ⊆
      (⋃ (w : Section34CompactVertexIndex K K') (_ : Section34Incident w.1 t.1),
        section34CompactVertexBallImage src f₁ w) ∪
      ⋃ (s : Section34CompactSimplexIndex K 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : ∀ t : Section34CompactSimplexIndex K 4, Disjoint (interior (Rf t))
      (⋃ (w : Section34CompactVertexIndex K K') (_ : Section34Incident w.1 t.1),
        section34CompactVertexBallImage src f₁ w))
    (h7 : ∀ (t : Section34CompactSimplexIndex K 4) (w : Section34CompactVertexIndex K K'),
      ¬ Section34Incident w.1 t.1 → Rf t ∩ section34CompactVertexBallImage src f₁ w = ∅)
    (h9 : ∀ (t : Section34CompactSimplexIndex K 4) (s : Section34CompactSimplexIndex K 3),
      ¬ Section34Incident s.1 t.1 → Rf t ∩ tgtD s = ∅)
    {t₁ t₂ : Section34CompactSimplexIndex K 4} (ht : t₁ ≠ t₂)
    {s : Section34CompactSimplexIndex K 3} (hs₁ : Section34Incident s.1 t₁.1)
    (hs₂ : Section34Incident s.1 t₂.1) {W : Set E3}
    (hWt : W ⊆ ⋃ (w : Section34CompactVertexIndex K K') (_ : Section34Incident w.1 t₂.1),
      section34CompactVertexBallImage src f₁ w)
    (hRW : IsPLBall 3 (Rf t₁ ∪ W)) {z : E3} (hzD : z ∈ tgtD s)
    (hzV : ∀ w, z ∈ section34CompactVertexBallImage src f₁ w →
      section34CompactVertexBallImage src f₁ w ⊆ W) :
    ∃ U ∈ 𝓝 z, U ∩ frontier W ⊆ Rf t₁ ∪ Rf t₂ := by
  have hdim : Module.finrank ℝ E3 = 2 + 1 := by simp
  obtain ⟨-, hKfin, hK'fin, -⟩ := id hcut
  have _ := finite_section34CompactGraphIndex hK'fin (section34CompactGraphSkeleton K) 1
  have _ := finite_section34CompactSimplexIndex hKfin 3
  obtain ⟨hD1, -, -, -, hD5, -⟩ := id hdisk
  have hVc : ∀ u, IsClosed (section34CompactVertexBallImage src f₁ u) := fun u =>
    (hcut.isPLCellOn_vertexBallImage hf₁ u).isCompact.isClosed
  have hDc : ∀ s, IsClosed (tgtD s) := fun s => (hD1 s).isCompact.isClosed
  have hR₁c : IsClosed (Rf t₁) := (hR t₁).isPolyhedron.isClosed
  have hR₂c : IsClosed (Rf t₂) := (hR t₂).isPolyhedron.isClosed
  have hb := interior_residual_inter_residual_eq_empty hdisk hR hDR hfr hint h7 h9 ht
  have hFc : IsClosed ((⋃ (u : Section34CompactVertexIndex K K')
      (_ : z ∉ section34CompactVertexBallImage src f₁ u),
        section34CompactVertexBallImage src f₁ u) ∪
      ⋃ (s' : Section34CompactSimplexIndex K 3) (_ : z ∉ tgtD s'), tgtD s') :=
    (isClosed_iUnion_of_finite fun u => isClosed_iUnion_of_finite fun _ => hVc u).union
      (isClosed_iUnion_of_finite fun s' => isClosed_iUnion_of_finite fun _ => hDc s')
  have hzF : z ∉ (⋃ (u : Section34CompactVertexIndex K K')
      (_ : z ∉ section34CompactVertexBallImage src f₁ u),
        section34CompactVertexBallImage src f₁ u) ∪
      ⋃ (s' : Section34CompactSimplexIndex K 3) (_ : z ∉ tgtD s'), tgtD s' := by
    rintro (hz | hz)
    · obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.mp hz
      exact hu hzu
    · obtain ⟨s', hs', hzs'⟩ := mem_iUnion₂.mp hz
      exact hs' hzs'
  have hDsub : tgtD s ⊆ Rf t₁ := fun q hq => hR₁c.frontier_subset (hDR t₁ s hs₁ hq)
  have hRO : ((⋃ (u : Section34CompactVertexIndex K K')
      (_ : z ∉ section34CompactVertexBallImage src f₁ u),
        section34CompactVertexBallImage src f₁ u) ∪
      ⋃ (s' : Section34CompactSimplexIndex K 3) (_ : z ∉ tgtD s'), tgtD s')ᶜ ∩
        frontier (Rf t₂) ⊆ Rf t₁ ∪ W := by
    rintro q ⟨hqF, hqR⟩
    rcases hfr t₂ hqR with hq | hq
    · obtain ⟨u, -, hqu⟩ := mem_iUnion₂.mp hq
      by_cases hzu : z ∈ section34CompactVertexBallImage src f₁ u
      · exact Or.inr (hzV u hzu hqu)
      · exact (hqF (Or.inl (mem_iUnion₂.mpr ⟨u, hzu, hqu⟩))).elim
    · obtain ⟨s', -, hqs'⟩ := mem_iUnion₂.mp hq
      by_cases hzs' : z ∈ tgtD s'
      · have hss : s' = s := by
          by_contra hne
          exact Set.disjoint_left.mp (hD5 s' s hne) hzs' hzD
        rw [hss] at hqs'
        exact Or.inl (hDsub hqs')
      · exact (hqF (Or.inr (mem_iUnion₂.mpr ⟨s', hzs', hqs'⟩))).elim
  have hintd : Disjoint (interior (Rf t₂)) (interior (Rf t₁ ∪ W)) := by
    refine Set.disjoint_left.mpr fun q hq hq' => ?_
    rcases interior_subset hq' with hq1 | hqW
    · have h0 : q ∈ interior (Rf t₂) ∩ Rf t₁ := ⟨hq, hq1⟩
      rw [hb] at h0
      exact h0
    · exact Set.disjoint_left.mp (hint t₂) hq (hWt hqW)
  have hz₂ : z ∈ Rf t₂ := hR₂c.frontier_subset (hDR t₂ s hs₂ hzD)
  have hzfr : z ∈ frontier (Rf t₁ ∪ W) := by
    refine ⟨subset_closure (Or.inl (hDsub hzD)), fun hzi => ?_⟩
    have hzc : z ∈ closure (interior (Rf t₂)) := by
      rw [(hR t₂).closure_interior_of_finrank hdim]
      exact hz₂
    obtain ⟨q, hq, hq'⟩ := mem_closure_iff.mp hzc _ isOpen_interior hzi
    exact Set.disjoint_left.mp hintd hq' hq
  obtain ⟨U, hU, -, hUR⟩ := hRW.exists_mem_nhds_of_inter_frontier_subset (hR t₂)
    hFc.isOpen_compl hRO hintd hzF hz₂ hzfr
  refine ⟨interior U, interior_mem_nhds.mpr hU, fun q hq => ?_⟩
  have hqc : q ∈ closure Wᶜ := by
    rw [closure_compl]
    exact hq.2.2
  have hsub : interior U ∩ Wᶜ ⊆ Rf t₁ ∪ Rf t₂ := fun q' hq' => by
    by_cases h1 : q' ∈ Rf t₁
    · exact Or.inl h1
    · exact Or.inr (interior_subset (hUR ⟨interior_subset hq'.1, fun h => h.elim h1 hq'.2⟩))
  have h := closure_mono hsub (isOpen_interior.inter_closure ⟨hq.1, hqc⟩)
  rwa [(hR₁c.union hR₂c).closure_eq] at h

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactResidualPairs.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactResidualTiling.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {f₁ : E3 → E3}
  {fblBd tgtD tgtDBd : Section34CompactSimplexIndex K 3 → Set E3}
  {tgtA tgtABd : Section34CompactArcIndex K K' → Set E3}
  {tgtP : Section34CompactMarkIndex K K' → Set E3}

theorem Section34CompactCutFrame.exists_simplexIndex_four_of_edge
    (hcut : Section34CompactCutFrame C K K' src srcBd) (e : Section34CompactEdgeIndex K K') :
    ∃ t : Section34CompactSimplexIndex K 4, Section34Incident e.1 t.1 := by
  let _ : DecidableEq E3 := Classical.decEq E3
  obtain ⟨-, hK, -, hman, hsub, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hex⟩ := id hcut
  let _ : Finite K.faces := hK.to_subtype
  have hne : e.1.Nonempty := Finset.card_pos.mp (by rw [e.2.2.1]; norm_num)
  have hm := centroid_mem_openSimplex hne
  have hmconv : e.1.centroid ℝ id ∈ convexHull ℝ (e.1 : Set E3) :=
    openSimplex_subset_convexHull e.1 hm
  obtain ⟨σ, ⟨hσ, hσcard⟩, hmσ⟩ := mem_iUnion₂.mp (e.2.2.2 hmconv)
  have heσ : convexHull ℝ (e.1 : Set E3) ⊆ convexHull ℝ (σ : Set E3) :=
    hsub.convexHull_subset_of_mem_openSimplex hσ e.2.1 hm hmσ
  have hσ2 : σ.card = 1 + 1 := by
    have hpos := Finset.card_pos.mpr (K.nonempty_of_mem_faces hσ)
    by_contra hne2
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp (by omega : σ.card = 1)
    obtain ⟨a, b, hab, heab⟩ := Finset.card_eq_two.mp e.2.2.1
    have ha : a ∈ convexHull ℝ (({u} : Finset E3) : Set E3) :=
      heσ (subset_convexHull ℝ _ (by rw [heab]; simp))
    have hb : b ∈ convexHull ℝ (({u} : Finset E3) : Set E3) :=
      heσ (subset_convexHull ℝ _ (by rw [heab]; simp))
    rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at ha hb
    exact hab (ha.trans hb.symm)
  rcases hman.isPLSphere_or_isPLBall_geometricLink (n := 2) K hσ hσ2
    (by norm_num) with hL | hL
  all_goals
    obtain ⟨x, hx⟩ := hL.nonempty
    obtain ⟨ρ, hρ, -⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨v, hv⟩ := hρ.1
    have hvσ : v ∉ σ := Finset.disjoint_right.mp hρ.2.1 hv
    have hτ : insert v σ ∈ K.faces := K.down_closed hρ.2.2
      (fun z hz => (Finset.mem_insert.mp hz).elim (fun h => by
        rw [h]
        exact Finset.mem_union_right _ hv) fun h => Finset.mem_union_left _ h)
      (Finset.insert_nonempty _ _)
    obtain ⟨t, ht⟩ := hex ⟨insert v σ, hτ, by rw [Finset.card_insert_of_notMem hvσ, hσ2]⟩
    refine ⟨t, fun z hz => ?_⟩
    have hz := heσ (subset_convexHull ℝ _ hz)
    exact convexHull_min ht (convex_convexHull ℝ _)
      (convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert v σ)) hz)

theorem Section34CompactCutFrame.exists_edgeIndex_of_vertex
    (hcut : Section34CompactCutFrame C K K' src srcBd) (w : Section34CompactVertexIndex K K') :
    ∃ e : Section34CompactEdgeIndex K K', w.1 ⊆ e.1 := by
  obtain ⟨-, hK, -, hman, -⟩ := id hcut
  let _ : Finite K.faces := hK.to_subtype
  obtain ⟨p, hwp⟩ := Finset.card_eq_one.mp w.2.2.1
  have hpw : p ∈ convexHull ℝ (w.1 : Set E3) := by
    rw [hwp, Finset.coe_singleton, convexHull_singleton]
    exact mem_singleton p
  obtain ⟨σ, ⟨hσ, hσcard⟩, hpσ⟩ := mem_iUnion₂.mp (w.2.2.2 hpw)
  obtain ⟨u, v, huv, huvK, hp⟩ : ∃ u v : E3, u ≠ v ∧ ({u, v} : Finset E3) ∈ K.faces ∧
      p ∈ segment ℝ u v := by
    have hpos := Finset.card_pos.mpr (K.nonempty_of_mem_faces hσ)
    by_cases h2 : σ.card = 2
    · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2
      refine ⟨u, v, huv, hσ, ?_⟩
      rw [← convexHull_pair, ← Finset.coe_pair]
      exact hpσ
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp (by omega : σ.card = 1)
      rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hpσ
      rcases hman.isPLSphere_or_isPLBall_geometricLink (n := 2) K hσ (k := 0)
        (by rw [Finset.card_singleton]) (by norm_num)
        with hL | hL
      all_goals
        obtain ⟨v, τ, hvu, hτ, huτ, hvτ⟩ : ∃ (v : E3) (τ : Finset E3), v ≠ u ∧ τ ∈ K.faces ∧
            u ∈ τ ∧ v ∈ τ := by
          let _ : DecidableEq E3 := Classical.decEq E3
          obtain ⟨x, hx⟩ := hL.nonempty
          obtain ⟨ρ, hρ, -⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
          obtain ⟨v, hv⟩ := hρ.1
          exact ⟨v, _, fun h => Finset.disjoint_right.mp hρ.2.1 hv (by rw [h]; simp), hρ.2.2,
            Finset.mem_union_left _ (Finset.mem_singleton_self u), Finset.mem_union_right _ hv⟩
        exact ⟨u, v, hvu.symm, K.down_closed hτ
          (Finset.insert_subset huτ (Finset.singleton_subset_iff.mpr hvτ))
          (Finset.insert_nonempty _ _), by rw [hpσ]; exact left_mem_segment ℝ u v⟩
  obtain ⟨n, wv, ev, hn, -, -, -, hev, -, hsurj, -⟩ := hcut.exists_vertexIndex_path huv huvK
  obtain ⟨i, hi, rfl⟩ := hsurj w ⟨p, hp, hwp⟩
  rcases Nat.lt_or_ge i n with h | h
  · refine ⟨ev i, ?_⟩
    rw [hev i h]
    exact Finset.subset_union_left
  · refine ⟨ev (i - 1), ?_⟩
    rw [hev (i - 1) (by omega), show i - 1 + 1 = i by omega]
    exact Finset.subset_union_right

theorem Section34CompactCutFrame.isPLBall_residual_union_vertexBallImage
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (hdisk : Section34CompactFaceDiskFamily K K' (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {t : Section34CompactSimplexIndex K 4} {R : Set E3} (hR : IsPLBall 3 R)
    (hDR : ∀ s : Section34CompactSimplexIndex K 3, Section34Incident s.1 t.1 →
      tgtD s ⊆ frontier R)
    (hfr : frontier R ⊆ (⋃ (w : Section34CompactVertexIndex K K') (_ : Section34Incident w.1 t.1),
        section34CompactVertexBallImage src f₁ w) ∪
      ⋃ (s : Section34CompactSimplexIndex K 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : Disjoint (interior R) (⋃ (w : Section34CompactVertexIndex K K')
      (_ : Section34Incident w.1 t.1), section34CompactVertexBallImage src f₁ w))
    (hio : ∀ a : Section34CompactArcIndex K K', Section34Incident a.1.1.1 t.1 → ∀ y ∈ tgtA a,
      (∀ e : Section34CompactEdgeIndex K K', y ∉ section34CompactSplitDiskImage src f₁ e) →
      ∀ U ∈ 𝓝 y,
        (∃ z ∈ U, z ∈ frontier (section34CompactVertexBallImage src f₁ a.1.2) ∧ z ∈ R ∧
          z ∉ tgtD a.1.1) ∧
        ∃ z ∈ U, z ∈ frontier (section34CompactVertexBallImage src f₁ a.1.2) ∧ z ∉ R)
    (h7 : ∀ w : Section34CompactVertexIndex K K', ¬ Section34Incident w.1 t.1 →
      R ∩ section34CompactVertexBallImage src f₁ w = ∅)
    {w : Section34CompactVertexIndex K K'} (hw : Section34Incident w.1 t.1) :
    IsPLBall 3 (R ∪ section34CompactVertexBallImage src f₁ w) := by
  obtain ⟨q, hq, -⟩ := hcut.exists_residualPatch_boundary hf₁ hdisk hR hDR hfr hint hio h7 hw
  exact isPLBall_union_of_inter_eq_of_subset_frontier hR
    (hcut.isPLCellOn_vertexBallImage hf₁ w).isPLBall_three ⟨q, hq⟩ rfl
    (residual_inter_vertexBallImage_subset_frontier hR hint hw)

theorem Section34CompactCutFrame.isPLBall_residual_union_vertexBallImage_pair
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (hdisk : Section34CompactFaceDiskFamily K K' (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {t : Section34CompactSimplexIndex K 4} {R : Set E3} (hR : IsPLBall 3 R)
    (hDR : ∀ s : Section34CompactSimplexIndex K 3, Section34Incident s.1 t.1 →
      tgtD s ⊆ frontier R)
    (hfr : frontier R ⊆ (⋃ (w : Section34CompactVertexIndex K K') (_ : Section34Incident w.1 t.1),
        section34CompactVertexBallImage src f₁ w) ∪
      ⋃ (s : Section34CompactSimplexIndex K 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : Disjoint (interior R) (⋃ (w : Section34CompactVertexIndex K K')
      (_ : Section34Incident w.1 t.1), section34CompactVertexBallImage src f₁ w))
    (hio : ∀ a : Section34CompactArcIndex K K', Section34Incident a.1.1.1 t.1 → ∀ y ∈ tgtA a,
      (∀ e : Section34CompactEdgeIndex K K', y ∉ section34CompactSplitDiskImage src f₁ e) →
      ∀ U ∈ 𝓝 y,
        (∃ z ∈ U, z ∈ frontier (section34CompactVertexBallImage src f₁ a.1.2) ∧ z ∈ R ∧
          z ∉ tgtD a.1.1) ∧
        ∃ z ∈ U, z ∈ frontier (section34CompactVertexBallImage src f₁ a.1.2) ∧ z ∉ R)
    (h7 : ∀ w : Section34CompactVertexIndex K K', ¬ Section34Incident w.1 t.1 →
      R ∩ section34CompactVertexBallImage src f₁ w = ∅)
    {e : Section34CompactEdgeIndex K K'} (he : Section34Incident e.1 t.1)
    {w w' : Section34CompactVertexIndex K K'} (hww' : w ≠ w') (hwe : w.1 ⊆ e.1)
    (hw'e : w'.1 ⊆ e.1) :
    IsPLBall 3 (R ∪ (section34CompactVertexBallImage src f₁ w ∪
      section34CompactVertexBallImage src f₁ w')) := by
  have hw : Section34Incident w.1 t.1 := fun z hz => he (hwe hz)
  have hw' : Section34Incident w'.1 t.1 := fun z hz => he (hw'e hz)
  have hB1 := hcut.isPLBall_residual_union_vertexBallImage hf₁ hdisk hR hDR hfr hint hio h7 hw
  obtain ⟨q', hq', hq'b⟩ :=
    hcut.exists_residualPatch_boundary hf₁ hdisk hR hDR hfr hint hio h7 hw'
  obtain ⟨γ, hγ, -⟩ := hcut.exists_residualEdgeArc hf₁ hdisk hR hDR hfr hint hio h7 he
  obtain ⟨rE, hrE, hrEb⟩ :=
    (hcut.isPLCellOn_splitDiskImage hf₁ e).exists_isPLHomeomorphOn_stdSimplex
  have hinter := hcut.vertexBallImage_inter_eq_splitDiskImage hf₁ hww' hwe hw'e
  have hEw' : section34CompactSplitDiskImage src f₁ e ⊆
      section34CompactVertexBallImage src f₁ w' := by
    rw [← hinter]
    exact inter_subset_right
  have hPE : R ∩ section34CompactVertexBallImage src f₁ w' ∩
      section34CompactSplitDiskImage src f₁ e = R ∩ section34CompactSplitDiskImage src f₁ e := by
    rw [inter_assoc, inter_eq_right.mpr hEw']
  have hIq' : R ∩ section34CompactSplitDiskImage src f₁ e ⊆ q' '' stdSimplexBoundary 2 := by
    rw [hq'b]
    intro z hz
    exact Or.inr (mem_iUnion₂.mpr ⟨⟨(t, e), he⟩, ⟨rfl, hw'e⟩, hz⟩)
  have hIE : R ∩ section34CompactSplitDiskImage src f₁ e ⊆ rE '' stdSimplexBoundary 2 := by
    rw [← hrEb]
    exact hcut.residual_inter_splitDiskImage_subset hf₁ hR hint h7 e
  obtain ⟨qd, hqd, -⟩ := exists_isPLHomeomorphOn_union_of_inter_eq_arc hq' hrE hγ hPE hIq' hIE
  have hmeet : (R ∪ section34CompactVertexBallImage src f₁ w) ∩
      section34CompactVertexBallImage src f₁ w' =
      R ∩ section34CompactVertexBallImage src f₁ w' ∪ section34CompactSplitDiskImage src f₁ e := by
    rw [union_inter_distrib_right, hinter]
  have hsubfr : R ∩ section34CompactVertexBallImage src f₁ w' ∪
      section34CompactSplitDiskImage src f₁ e ⊆
        frontier (section34CompactVertexBallImage src f₁ w') :=
    union_subset (residual_inter_vertexBallImage_subset_frontier hR hint hw')
      (hcut.splitDiskImage_subset_frontier hf₁ hw'e)
  have h := isPLBall_union_of_inter_eq_of_subset_frontier hB1
    (hcut.isPLCellOn_vertexBallImage hf₁ w').isPLBall_three ⟨qd, hqd⟩ hmeet hsubfr
  rwa [union_assoc] at h

theorem Section34CompactCutFrame.exists_mem_nhds_frontier_pair_subset_iUnion_residual
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (hdisk : Section34CompactFaceDiskFamily K K' (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {Rf : Section34CompactSimplexIndex K 4 → Set E3} (hR : ∀ t, IsPLBall 3 (Rf t))
    (hDR : ∀ (t : Section34CompactSimplexIndex K 4) (s : Section34CompactSimplexIndex K 3),
      Section34Incident s.1 t.1 → tgtD s ⊆ frontier (Rf t))
    (hfr : ∀ t : Section34CompactSimplexIndex K 4, frontier (Rf t) ⊆
      (⋃ (w : Section34CompactVertexIndex K K') (_ : Section34Incident w.1 t.1),
        section34CompactVertexBallImage src f₁ w) ∪
      ⋃ (s : Section34CompactSimplexIndex K 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : ∀ t : Section34CompactSimplexIndex K 4, Disjoint (interior (Rf t))
      (⋃ (w : Section34CompactVertexIndex K K') (_ : Section34Incident w.1 t.1),
        section34CompactVertexBallImage src f₁ w))
    (hio : ∀ (t : Section34CompactSimplexIndex K 4) (a : Section34CompactArcIndex K K'),
      Section34Incident a.1.1.1 t.1 → ∀ y ∈ tgtA a,
      (∀ e : Section34CompactEdgeIndex K K', y ∉ section34CompactSplitDiskImage src f₁ e) →
      ∀ U ∈ 𝓝 y,
        (∃ z ∈ U, z ∈ frontier (section34CompactVertexBallImage src f₁ a.1.2) ∧ z ∈ Rf t ∧
          z ∉ tgtD a.1.1) ∧
        ∃ z ∈ U, z ∈ frontier (section34CompactVertexBallImage src f₁ a.1.2) ∧ z ∉ Rf t)
    (h7 : ∀ (t : Section34CompactSimplexIndex K 4) (w : Section34CompactVertexIndex K K'),
      ¬ Section34Incident w.1 t.1 → Rf t ∩ section34CompactVertexBallImage src f₁ w = ∅)
    (h9 : ∀ (t : Section34CompactSimplexIndex K 4) (s : Section34CompactSimplexIndex K 3),
      ¬ Section34Incident s.1 t.1 → Rf t ∩ tgtD s = ∅)
    {e : Section34CompactEdgeIndex K K'}
    {w w' : Section34CompactVertexIndex K K'} (hww' : w ≠ w') (hwe : w.1 ⊆ e.1)
    (hw'e : w'.1 ⊆ e.1) {z : E3} (hzb : z ∈ section34CompactSplitDiskImage srcBd f₁ e)
    (hzs : ∀ s : Section34CompactSimplexIndex K 3, Section34Incident e.1 s.1 → z ∈ tgtD s →
      ¬ convexHull ℝ (s.1 : Set E3) ⊆ frontier K.space)
    {t : Section34CompactSimplexIndex K 4} (het : Section34Incident e.1 t.1) (hzR : z ∈ Rf t) :
    ∃ U ∈ 𝓝 z, U ∩ frontier (section34CompactVertexBallImage src f₁ w ∪
      section34CompactVertexBallImage src f₁ w') ⊆
        ⋃ (t' : Section34CompactSimplexIndex K 4) (_ : Section34Incident e.1 t'.1), Rf t' := by
  obtain ⟨hD1, -⟩ := id hdisk
  have hDc : ∀ s, IsClosed (tgtD s) := fun s => (hD1 s).isCompact.isClosed
  have hVball : ∀ u, IsPLBall 3 (section34CompactVertexBallImage src f₁ u) := fun u =>
    (hcut.isPLCellOn_vertexBallImage hf₁ u).isPLBall_three
  have hEcell := hcut.isPLCellOn_splitDiskImage hf₁ e
  have hinter := hcut.vertexBallImage_inter_eq_splitDiskImage hf₁ hww' hwe hw'e
  obtain ⟨qE, hqE, -⟩ := hEcell.exists_isPLHomeomorphOn_stdSimplex
  have hW := isPLBall_union_of_inter_eq_of_subset_frontier (hVball w) (hVball w') ⟨qE, hqE⟩
    hinter (hcut.splitDiskImage_subset_frontier hf₁ hw'e)
  have hzW : z ∈ frontier (section34CompactVertexBallImage src f₁ w ∪
      section34CompactVertexBallImage src f₁ w') :=
    boundary_subset_frontier_union_of_inter_eq (hVball w) (hVball w') hEcell hinter
      (hcut.splitDiskImage_subset_frontier hf₁ hwe) hzb
  have hzE : z ∈ section34CompactSplitDiskImage src f₁ e := hEcell.boundary_subset hzb
  have hzww : z ∈ section34CompactVertexBallImage src f₁ w ∩
      section34CompactVertexBallImage src f₁ w' := by
    rw [hinter]
    exact hzE
  have hzV : ∀ u, z ∈ section34CompactVertexBallImage src f₁ u →
      section34CompactVertexBallImage src f₁ u ⊆
        section34CompactVertexBallImage src f₁ w ∪ section34CompactVertexBallImage src f₁ w' := by
    intro u hzu
    by_cases huw : u = w
    · rw [huw]
      exact subset_union_left
    · by_cases huw' : u = w'
      · rw [huw']
        exact subset_union_right
      · have h0 : z ∈ section34CompactVertexBallImage src f₁ u ∩
            section34CompactVertexBallImage src f₁ w ∩
            section34CompactVertexBallImage src f₁ w' := ⟨⟨hzu, hzww.1⟩, hzww.2⟩
        rw [hcut.vertexBallImage_inter_inter_eq_empty hf₁ huw huw' hww'] at h0
        exact h0.elim
  have hWt : ∀ t' : Section34CompactSimplexIndex K 4, Section34Incident e.1 t'.1 →
      section34CompactVertexBallImage src f₁ w ∪ section34CompactVertexBallImage src f₁ w' ⊆
        ⋃ (u : Section34CompactVertexIndex K K') (_ : Section34Incident u.1 t'.1),
          section34CompactVertexBallImage src f₁ u := fun t' het' =>
    union_subset (subset_iUnion₂_of_subset w (fun x hx => het' (hwe hx)) subset_rfl)
      (subset_iUnion₂_of_subset w' (fun x hx => het' (hw'e hx)) subset_rfl)
  by_cases hzD : ∃ s, z ∈ tgtD s
  · obtain ⟨s, hzs'⟩ := hzD
    have hes : Section34Incident e.1 s.1 := by
      by_contra hes
      have h0 : z ∈ tgtD s ∩ section34CompactSplitDiskImage src f₁ e := ⟨hzs', hzE⟩
      rw [hdisk.faceDisk_inter_splitDiskImage_eq_empty hcut hf₁ hes] at h0
      exact h0
    obtain ⟨t₁, t₂, ht12, hs1, hs2⟩ :=
      hcut.exists_tetra_pair_of_not_boundary_triangle s (hzs s hes hzs')
    have he1 : Section34Incident e.1 t₁.1 := fun x hx =>
      convexHull_min hs1 (convex_convexHull ℝ _) (hes hx)
    have he2 : Section34Incident e.1 t₂.1 := fun x hx =>
      convexHull_min hs2 (convex_convexHull ℝ _) (hes hx)
    have hRW := hcut.isPLBall_residual_union_vertexBallImage_pair hf₁ hdisk (hR t₁) (hDR t₁)
      (hfr t₁) (hint t₁) (hio t₁) (h7 t₁) he1 hww' hwe hw'e
    obtain ⟨U, hU, hUR⟩ := hcut.exists_mem_nhds_frontier_subset_union hf₁ hdisk hR hDR hfr hint
      h7 h9 ht12 hs1 hs2 (hWt t₂ he2) hRW hzs' hzV
    refine ⟨U, hU, fun q hq => ?_⟩
    rcases hUR hq with h | h
    · exact mem_iUnion₂.mpr ⟨t₁, he1, h⟩
    · exact mem_iUnion₂.mpr ⟨t₂, he2, h⟩
  · obtain ⟨U, hU, hUR, -⟩ := hcut.exists_mem_nhds_frontier_subset_residual hf₁ (hR t) (hfr t)
      (hint t) hDc hW (hWt t het) hzR hzW (fun u _ hzu => hzV u hzu)
      (fun s _ hzs => hzD ⟨s, hzs⟩)
    exact ⟨U, hU, fun q hq => mem_iUnion₂.mpr ⟨t, het, hUR hq⟩⟩

theorem Section34CompactCutFrame.splitDiskImage_boundary_subset_iUnion_residual
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (hdisk : Section34CompactFaceDiskFamily K K' (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {Rf : Section34CompactSimplexIndex K 4 → Set E3} (hR : ∀ t, IsPLBall 3 (Rf t))
    (hDR : ∀ (t : Section34CompactSimplexIndex K 4) (s : Section34CompactSimplexIndex K 3),
      Section34Incident s.1 t.1 → tgtD s ⊆ frontier (Rf t))
    (hfr : ∀ t : Section34CompactSimplexIndex K 4, frontier (Rf t) ⊆
      (⋃ (w : Section34CompactVertexIndex K K') (_ : Section34Incident w.1 t.1),
        section34CompactVertexBallImage src f₁ w) ∪
      ⋃ (s : Section34CompactSimplexIndex K 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : ∀ t : Section34CompactSimplexIndex K 4, Disjoint (interior (Rf t))
      (⋃ (w : Section34CompactVertexIndex K K') (_ : Section34Incident w.1 t.1),
        section34CompactVertexBallImage src f₁ w))
    (hio : ∀ (t : Section34CompactSimplexIndex K 4) (a : Section34CompactArcIndex K K'),
      Section34Incident a.1.1.1 t.1 → ∀ y ∈ tgtA a,
      (∀ e : Section34CompactEdgeIndex K K', y ∉ section34CompactSplitDiskImage src f₁ e) →
      ∀ U ∈ 𝓝 y,
        (∃ z ∈ U, z ∈ frontier (section34CompactVertexBallImage src f₁ a.1.2) ∧ z ∈ Rf t ∧
          z ∉ tgtD a.1.1) ∧
        ∃ z ∈ U, z ∈ frontier (section34CompactVertexBallImage src f₁ a.1.2) ∧ z ∉ Rf t)
    (h7 : ∀ (t : Section34CompactSimplexIndex K 4) (w : Section34CompactVertexIndex K K'),
      ¬ Section34Incident w.1 t.1 → Rf t ∩ section34CompactVertexBallImage src f₁ w = ∅)
    (h9 : ∀ (t : Section34CompactSimplexIndex K 4) (s : Section34CompactSimplexIndex K 3),
      ¬ Section34Incident s.1 t.1 → Rf t ∩ tgtD s = ∅)
    (e : Section34CompactEdgeIndex K K')
    (he : ¬ convexHull ℝ (e.1 : Set E3) ⊆ frontier K.space) :
    section34CompactSplitDiskImage srcBd f₁ e ⊆
      ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident e.1 t.1),
        Rf t ∩ section34CompactSplitDiskImage src f₁ e := by
  obtain ⟨-, hKfin, -⟩ := id hcut
  have _ := finite_section34CompactSimplexIndex hKfin 4
  have hEcell := hcut.isPLCellOn_splitDiskImage hf₁ e
  have hEc : IsClosed (section34CompactSplitDiskImage src f₁ e) := hEcell.isCompact.isClosed
  obtain ⟨w, w', hww', hew, -⟩ := hcut.splitDiskImage_eq_inter hf₁ e
  have hwe : w.1 ⊆ e.1 := by
    have h : (w.1 : Set E3) ⊆ e.1 := by
      rw [hew]
      exact subset_union_left
    exact Finset.coe_subset.mp h
  have hw'e : w'.1 ⊆ e.1 := by
    have h : (w'.1 : Set E3) ⊆ e.1 := by
      rw [hew]
      exact subset_union_right
    exact Finset.coe_subset.mp h
  have hVball : ∀ u, IsPLBall 3 (section34CompactVertexBallImage src f₁ u) := fun u =>
    (hcut.isPLCellOn_vertexBallImage hf₁ u).isPLBall_three
  have hinter := hcut.vertexBallImage_inter_eq_splitDiskImage hf₁ hww' hwe hw'e
  have hEbW : section34CompactSplitDiskImage srcBd f₁ e ⊆
      frontier (section34CompactVertexBallImage src f₁ w ∪
        section34CompactVertexBallImage src f₁ w') :=
    boundary_subset_frontier_union_of_inter_eq (hVball w) (hVball w') hEcell hinter
      (hcut.splitDiskImage_subset_frontier hf₁ hwe)
  have hCovc : IsClosed (⋃ (t : Section34CompactSimplexIndex K 4)
      (_ : Section34Incident e.1 t.1), Rf t ∩ section34CompactSplitDiskImage src f₁ e) :=
    isClosed_iUnion_of_finite fun t => isClosed_iUnion_of_finite fun _ =>
      (hR t).isPolyhedron.isClosed.inter hEc
  have hloc : ∀ z ∈ section34CompactSplitDiskImage srcBd f₁ e,
      z ∈ ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident e.1 t.1),
        Rf t ∩ section34CompactSplitDiskImage src f₁ e →
      ∃ U ∈ 𝓝 z, U ∩ section34CompactSplitDiskImage srcBd f₁ e ⊆
        ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident e.1 t.1),
          Rf t ∩ section34CompactSplitDiskImage src f₁ e := by
    intro z hzb hz
    obtain ⟨t, het, hzR, -⟩ := mem_iUnion₂.mp hz
    obtain ⟨U, hU, hUR⟩ := hcut.exists_mem_nhds_frontier_pair_subset_iUnion_residual hf₁ hdisk
      hR hDR hfr hint hio h7 h9 hww' hwe hw'e hzb
      (fun s hes _ h => he ((convexHull_min hes (convex_convexHull ℝ _)).trans h)) het hzR
    refine ⟨U, hU, fun q hq => ?_⟩
    obtain ⟨t', het', hqR⟩ := mem_iUnion₂.mp (hUR ⟨hq.1, hEbW hq.2⟩)
    exact mem_iUnion₂.mpr ⟨t', het', hqR, hEcell.boundary_subset hq.2⟩
  rcases subset_or_disjoint_of_isPreconnected_of_locally_subset
    hEcell.isPLSphere_one_of_two.isConnected.isPreconnected hCovc hloc with h | h
  · exact h
  · exfalso
    obtain ⟨t, het⟩ := hcut.exists_simplexIndex_four_of_edge e
    obtain ⟨γ, hγ, -⟩ := hcut.exists_residualEdgeArc hf₁ hdisk (hR t) (hDR t) (hfr t) (hint t)
      (hio t) (h7 t) het
    have hq : γ 0 ∈ Rf t ∩ section34CompactSplitDiskImage src f₁ e :=
      hγ.bijOn.mapsTo ⟨le_rfl, zero_le_one⟩
    exact Set.disjoint_left.mp h
      (hcut.residual_inter_splitDiskImage_subset hf₁ (hR t) (hint t) (h7 t) e hq)
      (mem_iUnion₂.mpr ⟨t, het, hq⟩)

theorem Section34CompactCutFrame.vertexBallImage_frontier_subset_iUnion_residual
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (hdisk : Section34CompactFaceDiskFamily K K' (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {Rf : Section34CompactSimplexIndex K 4 → Set E3} (hR : ∀ t, IsPLBall 3 (Rf t))
    (hDR : ∀ (t : Section34CompactSimplexIndex K 4) (s : Section34CompactSimplexIndex K 3),
      Section34Incident s.1 t.1 → tgtD s ⊆ frontier (Rf t))
    (hfr : ∀ t : Section34CompactSimplexIndex K 4, frontier (Rf t) ⊆
      (⋃ (w : Section34CompactVertexIndex K K') (_ : Section34Incident w.1 t.1),
        section34CompactVertexBallImage src f₁ w) ∪
      ⋃ (s : Section34CompactSimplexIndex K 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : ∀ t : Section34CompactSimplexIndex K 4, Disjoint (interior (Rf t))
      (⋃ (w : Section34CompactVertexIndex K K') (_ : Section34Incident w.1 t.1),
        section34CompactVertexBallImage src f₁ w))
    (hio : ∀ (t : Section34CompactSimplexIndex K 4) (a : Section34CompactArcIndex K K'),
      Section34Incident a.1.1.1 t.1 → ∀ y ∈ tgtA a,
      (∀ e : Section34CompactEdgeIndex K K', y ∉ section34CompactSplitDiskImage src f₁ e) →
      ∀ U ∈ 𝓝 y,
        (∃ z ∈ U, z ∈ frontier (section34CompactVertexBallImage src f₁ a.1.2) ∧ z ∈ Rf t ∧
          z ∉ tgtD a.1.1) ∧
        ∃ z ∈ U, z ∈ frontier (section34CompactVertexBallImage src f₁ a.1.2) ∧ z ∉ Rf t)
    (h7 : ∀ (t : Section34CompactSimplexIndex K 4) (w : Section34CompactVertexIndex K K'),
      ¬ Section34Incident w.1 t.1 → Rf t ∩ section34CompactVertexBallImage src f₁ w = ∅)
    (h9 : ∀ (t : Section34CompactSimplexIndex K 4) (s : Section34CompactSimplexIndex K 3),
      ¬ Section34Incident s.1 t.1 → Rf t ∩ tgtD s = ∅)
    (w : Section34CompactVertexIndex K K') (hw : ¬ (w.1 : Set E3) ⊆ frontier K.space) :
    frontier (section34CompactVertexBallImage src f₁ w) ⊆
      (⋃ (e : Section34CompactEdgeIndex K K') (_ : w.1 ⊆ e.1),
        section34CompactSplitDiskImage src f₁ e) ∪
      ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident w.1 t.1),
        Rf t ∩ section34CompactVertexBallImage src f₁ w := by
  obtain ⟨-, hKfin, hK'fin, -⟩ := id hcut
  have _ := finite_section34CompactSimplexIndex hKfin 4
  have _ := finite_section34CompactGraphIndex hK'fin (section34CompactGraphSkeleton K) 1
  have _ := finite_section34CompactGraphIndex hK'fin (section34CompactGraphSkeleton K) 2
  obtain ⟨hD1, -, -, -, -, -, -, hD8, -⟩ := id hdisk
  have hDc : ∀ s, IsClosed (tgtD s) := fun s => (hD1 s).isCompact.isClosed
  have hVball : ∀ u, IsPLBall 3 (section34CompactVertexBallImage src f₁ u) := fun u =>
    (hcut.isPLCellOn_vertexBallImage hf₁ u).isPLBall_three
  have hVc : ∀ u, IsClosed (section34CompactVertexBallImage src f₁ u) := fun u =>
    (hVball u).isPolyhedron.isClosed
  have hEc : ∀ e, IsClosed (section34CompactSplitDiskImage src f₁ e) := fun e =>
    (hcut.isPLCellOn_splitDiskImage hf₁ e).isCompact.isClosed
  have hCovc : IsClosed ((⋃ (e : Section34CompactEdgeIndex K K') (_ : w.1 ⊆ e.1),
        section34CompactSplitDiskImage src f₁ e) ∪
      ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident w.1 t.1),
        Rf t ∩ section34CompactVertexBallImage src f₁ w) :=
    (isClosed_iUnion_of_finite fun e => isClosed_iUnion_of_finite fun _ => hEc e).union
      (isClosed_iUnion_of_finite fun t => isClosed_iUnion_of_finite fun _ =>
        (hR t).isPolyhedron.isClosed.inter (hVc w))
  have hcapCov : ∀ e : Section34CompactEdgeIndex K K', w.1 ⊆ e.1 →
      ∀ q ∈ section34CompactSplitDiskImage src f₁ e,
      q ∈ (⋃ (e : Section34CompactEdgeIndex K K') (_ : w.1 ⊆ e.1),
        section34CompactSplitDiskImage src f₁ e) ∪
      ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident w.1 t.1),
        Rf t ∩ section34CompactVertexBallImage src f₁ w := fun e he q hq =>
    Or.inl (mem_iUnion₂.mpr ⟨e, he, hq⟩)
  have hpatchCov : ∀ t : Section34CompactSimplexIndex K 4, Section34Incident w.1 t.1 →
      ∀ q ∈ Rf t, q ∈ section34CompactVertexBallImage src f₁ w →
      q ∈ (⋃ (e : Section34CompactEdgeIndex K K') (_ : w.1 ⊆ e.1),
        section34CompactSplitDiskImage src f₁ e) ∪
      ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident w.1 t.1),
        Rf t ∩ section34CompactVertexBallImage src f₁ w := fun t ht q hq hqV =>
    Or.inr (mem_iUnion₂.mpr ⟨t, ht, hq, hqV⟩)
  have hloc : ∀ z ∈ frontier (section34CompactVertexBallImage src f₁ w),
      z ∈ (⋃ (e : Section34CompactEdgeIndex K K') (_ : w.1 ⊆ e.1),
        section34CompactSplitDiskImage src f₁ e) ∪
      ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident w.1 t.1),
        Rf t ∩ section34CompactVertexBallImage src f₁ w →
      ∃ U ∈ 𝓝 z, U ∩ frontier (section34CompactVertexBallImage src f₁ w) ⊆
        (⋃ (e : Section34CompactEdgeIndex K K') (_ : w.1 ⊆ e.1),
          section34CompactSplitDiskImage src f₁ e) ∪
        ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident w.1 t.1),
          Rf t ∩ section34CompactVertexBallImage src f₁ w := by
    intro z hzS hz
    by_cases hzcap : ∃ e : Section34CompactEdgeIndex K K', w.1 ⊆ e.1 ∧
        z ∈ section34CompactSplitDiskImage src f₁ e
    · obtain ⟨e, hwe, hzE⟩ := hzcap
      obtain ⟨w', hww', hw'e⟩ : ∃ w' : Section34CompactVertexIndex K K', w ≠ w' ∧
          w'.1 ⊆ e.1 := by
        obtain ⟨a, b, hab, habe, -⟩ := hcut.splitDiskImage_eq_inter hf₁ e
        have hae : a.1 ⊆ e.1 := by
          have h : (a.1 : Set E3) ⊆ e.1 := by
            rw [habe]
            exact subset_union_left
          exact Finset.coe_subset.mp h
        have hbe : b.1 ⊆ e.1 := by
          have h : (b.1 : Set E3) ⊆ e.1 := by
            rw [habe]
            exact subset_union_right
          exact Finset.coe_subset.mp h
        rcases eq_or_eq_of_section34CompactVertexIndex_subset e habe hwe with h | h
        · exact ⟨b, by rw [h]; exact hab, hbe⟩
        · exact ⟨a, by rw [h]; exact hab.symm, hae⟩
      have hinter := hcut.vertexBallImage_inter_eq_splitDiskImage hf₁ hww' hwe hw'e
      have hEcap : ∀ q ∈ frontier (section34CompactVertexBallImage src f₁ w),
          q ∈ section34CompactVertexBallImage src f₁ w' →
          q ∈ (⋃ (e : Section34CompactEdgeIndex K K') (_ : w.1 ⊆ e.1),
            section34CompactSplitDiskImage src f₁ e) ∪
          ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident w.1 t.1),
            Rf t ∩ section34CompactVertexBallImage src f₁ w := fun q hq hqw' =>
        hcapCov e hwe q (by rw [← hinter]; exact ⟨(hVc w).frontier_subset hq, hqw'⟩)
      have hei : ¬ convexHull ℝ (e.1 : Set E3) ⊆ frontier K.space := fun h =>
        hw fun x hx => h (subset_convexHull ℝ _ (hwe hx))
      by_cases hzb : z ∈ section34CompactSplitDiskImage srcBd f₁ e
      · obtain ⟨t, het, hzR, -⟩ := mem_iUnion₂.mp
          (hcut.splitDiskImage_boundary_subset_iUnion_residual hf₁ hdisk hR hDR hfr hint hio h7
            h9 e hei hzb)
        obtain ⟨U, hU, hUR⟩ := hcut.exists_mem_nhds_frontier_pair_subset_iUnion_residual hf₁
          hdisk hR hDR hfr hint hio h7 h9 hww' hwe hw'e hzb
          (fun s hes _ h => hei ((convexHull_min hes (convex_convexHull ℝ _)).trans h)) het hzR
        refine ⟨U, hU, fun q hq => ?_⟩
        by_cases hqw' : q ∈ section34CompactVertexBallImage src f₁ w'
        · exact hEcap q hq.2 hqw'
        · obtain ⟨t', het', hqR⟩ := mem_iUnion₂.mp
            (hUR ⟨hq.1, mem_frontier_union_of_notMem (hVc w') hq.2 hqw'⟩)
          exact hpatchCov t' (fun x hx => het' (hwe hx)) q hqR ((hVc w).frontier_subset hq.2)
      · have hzi : z ∈ interior (⋃ u, section34CompactVertexBallImage src f₁ u) :=
          hcut.splitDiskImage_sdiff_subset_interior hf₁ e ⟨hzE, hzb⟩
        have hFc : IsClosed (⋃ (u : Section34CompactVertexIndex K K') (_ : u ≠ w ∧ u ≠ w'),
            section34CompactVertexBallImage src f₁ u) :=
          isClosed_iUnion_of_finite fun u => isClosed_iUnion_of_finite fun _ => hVc u
        have hzww : z ∈ section34CompactVertexBallImage src f₁ w ∩
            section34CompactVertexBallImage src f₁ w' := by
          rw [hinter]
          exact hzE
        have hzF : z ∉ ⋃ (u : Section34CompactVertexIndex K K') (_ : u ≠ w ∧ u ≠ w'),
            section34CompactVertexBallImage src f₁ u := by
          intro h
          obtain ⟨u, ⟨huw, huw'⟩, hzu⟩ := mem_iUnion₂.mp h
          have h0 : z ∈ section34CompactVertexBallImage src f₁ u ∩
              section34CompactVertexBallImage src f₁ w ∩
              section34CompactVertexBallImage src f₁ w' := ⟨⟨hzu, hzww.1⟩, hzww.2⟩
          rw [hcut.vertexBallImage_inter_inter_eq_empty hf₁ huw huw' hww'] at h0
          exact h0
        refine ⟨interior (⋃ u, section34CompactVertexBallImage src f₁ u) ∩
          (⋃ (u : Section34CompactVertexIndex K K') (_ : u ≠ w ∧ u ≠ w'),
            section34CompactVertexBallImage src f₁ u)ᶜ,
          (isOpen_interior.inter hFc.isOpen_compl).mem_nhds ⟨hzi, hzF⟩, fun q hq => ?_⟩
        by_cases hqw' : q ∈ section34CompactVertexBallImage src f₁ w'
        · exact hEcap q hq.2 hqw'
        · exfalso
          refine hq.2.2 (mem_interior.mpr
            ⟨interior (⋃ u, section34CompactVertexBallImage src f₁ u) ∩
            (⋃ (u : Section34CompactVertexIndex K K') (_ : u ≠ w ∧ u ≠ w'),
              section34CompactVertexBallImage src f₁ u)ᶜ ∩
            (section34CompactVertexBallImage src f₁ w')ᶜ, fun y hy => ?_,
            (isOpen_interior.inter hFc.isOpen_compl).inter (hVc w').isOpen_compl,
            ⟨hq.1, hqw'⟩⟩)
          obtain ⟨⟨hy1, hy2⟩, hy3⟩ := hy
          obtain ⟨u, hyu⟩ := mem_iUnion.mp (interior_subset hy1)
          by_cases huw : u = w
          · rw [← huw]
            exact hyu
          · by_cases huw' : u = w'
            · rw [huw'] at hyu
              exact absurd hyu hy3
            · exact absurd (mem_iUnion₂.mpr ⟨u, ⟨huw, huw'⟩, hyu⟩) hy2
    · rcases hz with hz | hz
      · obtain ⟨e, he, hzE⟩ := mem_iUnion₂.mp hz
        exact absurd ⟨e, he, hzE⟩ hzcap
      · obtain ⟨t, htw, hzR, hzV⟩ := mem_iUnion₂.mp hz
        have hzV' : ∀ u, z ∈ section34CompactVertexBallImage src f₁ u →
            section34CompactVertexBallImage src f₁ u ⊆
              section34CompactVertexBallImage src f₁ w := by
          intro u hzu
          by_cases huw : u = w
          · exact (congrArg (section34CompactVertexBallImage src f₁) huw).subset
          · exfalso
            obtain ⟨e, hze⟩ := hcut.exists_mem_splitDiskImage_of_ne hf₁ huw hzu hzV
            exact hzcap ⟨e, hcut.subset_of_mem_splitDiskImage hf₁ hze hzV, hze⟩
        by_cases hzD : ∃ s, z ∈ tgtD s
        · obtain ⟨s, hzs⟩ := hzD
          have hws : Section34Incident w.1 s.1 := by
            by_contra hws
            have h0 : z ∈ tgtD s ∩ section34CompactVertexBallImage src f₁ w := ⟨hzs, hzV⟩
            rw [hD8 s w hws] at h0
            exact h0
          have hsi : ¬ convexHull ℝ (s.1 : Set E3) ⊆ frontier K.space := fun h =>
            hw (Set.Subset.trans hws h)
          obtain ⟨t₁, t₂, ht12, hs1, hs2⟩ := hcut.exists_tetra_pair_of_not_boundary_triangle s hsi
          have hw1 : Section34Incident w.1 t₁.1 := fun x hx =>
            convexHull_min hs1 (convex_convexHull ℝ _) (hws hx)
          have hw2 : Section34Incident w.1 t₂.1 := fun x hx =>
            convexHull_min hs2 (convex_convexHull ℝ _) (hws hx)
          have hRW := hcut.isPLBall_residual_union_vertexBallImage hf₁ hdisk (hR t₁) (hDR t₁)
            (hfr t₁) (hint t₁) (hio t₁) (h7 t₁) hw1
          obtain ⟨U, hU, hUR⟩ := hcut.exists_mem_nhds_frontier_subset_union hf₁ hdisk hR hDR hfr
            hint h7 h9 ht12 hs1 hs2 (subset_iUnion₂_of_subset w hw2 subset_rfl) hRW hzs hzV'
          refine ⟨U, hU, fun q hq => ?_⟩
          rcases hUR hq with h | h
          · exact hpatchCov t₁ hw1 q h ((hVc w).frontier_subset hq.2)
          · exact hpatchCov t₂ hw2 q h ((hVc w).frontier_subset hq.2)
        · obtain ⟨U, hU, hUR, -⟩ := hcut.exists_mem_nhds_frontier_subset_residual hf₁ (hR t)
            (hfr t) (hint t) hDc (hVball w) (subset_iUnion₂_of_subset w htw subset_rfl) hzR hzS
            (fun u _ hzu => hzV' u hzu) (fun s _ hzs => hzD ⟨s, hzs⟩)
          exact ⟨U, hU, fun q hq =>
            hpatchCov t htw q (hUR hq) ((hVc w).frontier_subset hq.2)⟩
  rcases subset_or_disjoint_of_isPreconnected_of_locally_subset
    (hVball w).isPLSphere_frontier.isConnected.isPreconnected hCovc hloc with h | h
  · exact h
  · exfalso
    obtain ⟨e, he⟩ := hcut.exists_edgeIndex_of_vertex w
    obtain ⟨q, hq⟩ := (hcut.isPLCellOn_splitDiskImage hf₁ e).nonempty
    exact Set.disjoint_left.mp h (hcut.splitDiskImage_subset_frontier hf₁ he hq)
      (hcapCov e he q hq)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactResidualTiling.lean ======
