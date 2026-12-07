-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34PatchEnumeration.lean, DifferentialGeometry/Topology/PiecewiseLinear/PLDiskChartGluing.lean, DifferentialGeometry/Topology/PiecewiseLinear/PLCellChartCircleRuns.lean, DifferentialGeometry/Topology/PiecewiseLinear/PLCellChartBoundary.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualBoundary.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualPatchSides.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualPatch.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualPatchCells.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualUnion.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34TetraPocket
import Submission.DG.Topology.PiecewiseLinear.PLDiskArcGluing
import Submission.DG.Topology.PiecewiseLinear.PLArcChainUnion
import Submission.DG.Topology.PiecewiseLinear.Section34TargetCells
import Submission.DG.Topology.PiecewiseLinear.Section34CompactResidualPatch
import Submission.DG.Topology.PiecewiseLinear.CircleClosedCover
import Submission.DG.Topology.PiecewiseLinear.Section34ClawBall
import Submission.DG.Topology.PiecewiseLinear.Section34CompactGeneralPosition
import Submission.DG.Topology.PiecewiseLinear.Section34ResidualForeignVertex

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PatchEnumeration.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M}

open Classical in
private theorem incident_iff_mem_of_segment {e s : Finset Ea} (hs : s ∈ 𝒦.complex.faces)
    {u v : Ea} (huv : ({u, v} : Finset Ea) ∈ 𝒦.complex.faces) (he2 : 1 < e.card)
    (he : convexHull ℝ (e : Set Ea) ⊆ segment ℝ u v) (hus : u ∈ s) :
    Section34Incident e s ↔ v ∈ s := by
  refine ⟨fun h => ?_, fun hvs => SimplicialComplex.section34Incident_of_subset_segment he hus hvs⟩
  by_contra hvs
  obtain ⟨x, hx, hxu⟩ := Finset.exists_mem_ne he2 u
  exact SimplicialComplex.not_section34Incident_of_notMem_right
      hs huv hx (he (subset_convexHull ℝ _ hx)) hxu hvs h

open Classical in
theorem Section34CutFrame.exists_patchEnum_of_vertex
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) {t : Section34SimplexIndex 𝒦 4}
    {a b c d : Ea} (htabcd : t.1 = {a, b, c, d}) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {w : Section34VertexIndex 𝒦 𝒦'}
    (hwa : w.1 = {a}) :
    ∃ (sK : Fin 3 → Section34SimplexIndex 𝒦 3)
      (eK : Fin 3 → Section34EdgeIndex 𝒦 𝒦'),
      (∀ k, Section34Incident (sK k).1 t.1) ∧ (∀ k, Section34Incident w.1 (sK k).1) ∧
      (∀ k, w.1 ⊆ (eK k).1) ∧ Function.Injective sK ∧ Function.Injective eK ∧
      (∀ k l, Section34Incident (eK l).1 (sK k).1 ↔ l = k ∨ l + 1 = k) ∧
      (∀ s : Section34SimplexIndex 𝒦 3, Section34Incident s.1 t.1 →
        Section34Incident w.1 s.1 → ∃ k, s = sK k) ∧
      ∀ e : Section34EdgeIndex 𝒦 𝒦', Section34Incident e.1 t.1 → w.1 ⊆ e.1 →
        ∃ k, e = eK k := by
  classical
  obtain ⟨-, hsub, hmap, -⟩ := id hcut
  have ht := t.2.1
  have hmem : ∀ x, x ∈ ({a, b, c, d} : Finset Ea) → x ∈ t.1 := fun x hx => by
    rw [htabcd]
    exact hx
  have ha : a ∈ t.1 := hmem a (by simp)
  have hb : b ∈ t.1 := hmem b (by simp)
  have hc : c ∈ t.1 := hmem c (by simp)
  have hd : d ∈ t.1 := hmem d (by simp)
  have hpair : ∀ {x y : Ea}, x ∈ t.1 → y ∈ t.1 → ({x, y} : Finset Ea) ∈ 𝒦.complex.faces :=
    fun hx hy => 𝒦.complex.down_closed ht
      (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
      (Finset.insert_nonempty _ _)
  have hvert : ({a} : Finset Ea) ∈ 𝒦.complex.faces :=
    𝒦.complex.down_closed ht (Finset.singleton_subset_iff.mpr ha) (Finset.singleton_nonempty a)
  have hface : ∀ {x y z : Ea}, x ∈ t.1 → y ∈ t.1 → z ∈ t.1 → x ≠ y → x ≠ z → y ≠ z →
      ({x, y, z} : Finset Ea) ∈ 𝒦.complex.faces ∧ ({x, y, z} : Finset Ea).card = 3 :=
    fun hx hy hz hxy hxz hyz =>
      ⟨𝒦.complex.down_closed ht (Finset.insert_subset hx (Finset.insert_subset hy
        (Finset.singleton_subset_iff.mpr hz))) (Finset.insert_nonempty _ _),
        Finset.card_eq_three.mpr ⟨_, _, _, hxy, hxz, hyz, rfl⟩⟩
  have hsub3 : ∀ {x y z : Ea}, x ∈ t.1 → y ∈ t.1 → z ∈ t.1 →
      Section34Incident ({x, y, z} : Finset Ea) t.1 := fun hx hy hz q hq =>
    subset_convexHull ℝ _ ((Finset.insert_subset hx (Finset.insert_subset hy
      (Finset.singleton_subset_iff.mpr hz))) hq)
  have hwinc : ∀ s : Finset Ea, a ∈ s → Section34Incident w.1 s := fun s has q hq => by
    rw [hwa, Finset.coe_singleton, mem_singleton_iff] at hq
    rw [hq]
    exact subset_convexHull ℝ _ has
  obtain ⟨eb, haeb, hebseg, hebu⟩ := hcut.exists_edgeIndex_mem_subset_segment hab (hpair ha hb)
  obtain ⟨ec, haec, hecseg, hecu⟩ := hcut.exists_edgeIndex_mem_subset_segment hac (hpair ha hc)
  obtain ⟨ed, haed, hedseg, hedu⟩ := hcut.exists_edgeIndex_mem_subset_segment had (hpair ha hd)
  have hcard2 : ∀ e : Section34EdgeIndex 𝒦 𝒦', 1 < e.1.card := fun e => by
    rw [e.2.2.1]
    norm_num
  have hedge_ne : ∀ {e e' : Section34EdgeIndex 𝒦 𝒦'} {x y : Ea}, x ∈ t.1 → y ∈ t.1 →
      x ≠ y → convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ a x →
      convexHull ℝ (e'.1 : Set Ea) ⊆ segment ℝ a y → e ≠ e' := by
    intro e e' x y hx hy hxy he he' hee
    obtain ⟨z, hz, hza⟩ := Finset.exists_mem_ne (hcard2 e) a
    have hz1 := he (subset_convexHull ℝ _ hz)
    have hz2 : z ∈ segment ℝ a y := he' (by rw [← hee]; exact subset_convexHull ℝ _ hz)
    exact hza (SimplicialComplex.segment_inter_segment_subset_singleton ht ha hx hy hxy ⟨hz1, hz2⟩)
  let sabd : Section34SimplexIndex 𝒦 3 := ⟨{a, b, d}, hface ha hb hd hab had hbd⟩
  let sabc : Section34SimplexIndex 𝒦 3 := ⟨{a, b, c}, hface ha hb hc hab hac hbc⟩
  let sacd : Section34SimplexIndex 𝒦 3 := ⟨{a, c, d}, hface ha hc hd hac had hcd⟩
  have hsne : ∀ {s s' : Section34SimplexIndex 𝒦 3} {x : Ea}, x ∈ s'.1 → x ∉ s.1 →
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
  have hib : ∀ s : Finset Ea, s ∈ 𝒦.complex.faces → a ∈ s → (Section34Incident eb.1 s ↔ b ∈ s) :=
    fun s hs has => incident_iff_mem_of_segment hs (hpair ha hb) (hcard2 eb)
      hebseg has
  have hic : ∀ s : Finset Ea, s ∈ 𝒦.complex.faces → a ∈ s → (Section34Incident ec.1 s ↔ c ∈ s) :=
    fun s hs has => incident_iff_mem_of_segment hs (hpair ha hc) (hcard2 ec)
      hecseg has
  have hid : ∀ s : Finset Ea, s ∈ 𝒦.complex.faces → a ∈ s → (Section34Incident ed.1 s ↔ d ∈ s) :=
    fun s hs has => incident_iff_mem_of_segment hs (hpair ha hd) (hcard2 ed)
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
  · rcases section34SimplexIndex_eq_of_incident ht htabcd hab hac had hbc hbd hcd s hs with
      h | h | h | h
    · exact ⟨2, Subtype.ext h⟩
    · exact ⟨1, Subtype.ext h⟩
    · refine absurd hws (SimplicialComplex.not_section34Incident_of_notMem_left s.2.1 hvert
        (by rw [hwa]; exact Finset.mem_singleton_self a) ?_)
      rw [h]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hab, hac, had⟩
    · exact ⟨0, Subtype.ext h⟩
  · have hae : a ∈ e.1 := hwe (by rw [hwa]; exact Finset.mem_singleton_self a)
    obtain ⟨x, hx, y, hy, hxy, hexy⟩ :=
      exists_segment_of_incident_section34EdgeIndex hsub hmap ht e he
    have hax : a ∈ segment ℝ x y := hexy (subset_convexHull ℝ _ hae)
    have ha' := SimplicialComplex.mem_convexHull_inter_of_mem_segment hvert (hpair hx hy) hax
      (by rw [Finset.coe_singleton, convexHull_singleton]; exact mem_singleton a)
    have hay : a = x ∨ a = y := by
      by_contra hne
      rw [not_or] at hne
      have hnot : a ∉ ({x, y} : Finset Ea) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact hne
      rw [Finset.inter_singleton_of_notMem hnot, Finset.coe_empty, convexHull_empty] at ha'
      exact ha'
    obtain ⟨z, hz, hza, hez⟩ : ∃ z ∈ t.1, z ≠ a ∧
        convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ a z := by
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

open Classical in
private theorem eq_or_eq_of_mem_pair_inter_convexHull {x y a b p : Ea}
    (hp : p ∈ convexHull ℝ (({x, y} : Set Ea) ∩ {a, b})) (hpb : p ≠ b) : a = x ∨ a = y := by
  by_contra hne
  rw [not_or] at hne
  have hsub : ({x, y} : Set Ea) ∩ {a, b} ⊆ {b} := by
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

open Classical in
theorem Section34CutFrame.exists_patchEnum_of_edge
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) {t : Section34SimplexIndex 𝒦 4}
    {a b c d : Ea} (htabcd : t.1 = {a, b, c, d}) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {w : Section34VertexIndex 𝒦 𝒦'} {p : Ea}
    (hwp : w.1 = {p}) (hp : p ∈ segment ℝ a b) (hpa : p ≠ a) (hpb : p ≠ b) :
    ∃ (sK : Fin 2 → Section34SimplexIndex 𝒦 3)
      (eK : Fin 2 → Section34EdgeIndex 𝒦 𝒦'),
      (∀ k, Section34Incident (sK k).1 t.1) ∧ (∀ k, Section34Incident w.1 (sK k).1) ∧
      (∀ k, w.1 ⊆ (eK k).1) ∧ Function.Injective sK ∧ Function.Injective eK ∧
      (∀ k l, Section34Incident (eK l).1 (sK k).1 ↔ l = k ∨ l + 1 = k) ∧
      (∀ s : Section34SimplexIndex 𝒦 3, Section34Incident s.1 t.1 →
        Section34Incident w.1 s.1 → ∃ k, s = sK k) ∧
      ∀ e : Section34EdgeIndex 𝒦 𝒦', Section34Incident e.1 t.1 → w.1 ⊆ e.1 →
        ∃ k, e = eK k := by
  classical
  obtain ⟨-, hsub, hmap, -⟩ := id hcut
  have ht := t.2.1
  have hmem : ∀ x, x ∈ ({a, b, c, d} : Finset Ea) → x ∈ t.1 := fun x hx => by
    rw [htabcd]
    exact hx
  have ha : a ∈ t.1 := hmem a (by simp)
  have hb : b ∈ t.1 := hmem b (by simp)
  have hc : c ∈ t.1 := hmem c (by simp)
  have hd : d ∈ t.1 := hmem d (by simp)
  have hpair : ∀ {x y : Ea}, x ∈ t.1 → y ∈ t.1 → ({x, y} : Finset Ea) ∈ 𝒦.complex.faces :=
    fun hx hy => 𝒦.complex.down_closed ht
      (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
      (Finset.insert_nonempty _ _)
  have hface : ∀ {x y z : Ea}, x ∈ t.1 → y ∈ t.1 → z ∈ t.1 → x ≠ y → x ≠ z → y ≠ z →
      ({x, y, z} : Finset Ea) ∈ 𝒦.complex.faces ∧ ({x, y, z} : Finset Ea).card = 3 :=
    fun hx hy hz hxy hxz hyz =>
      ⟨𝒦.complex.down_closed ht (Finset.insert_subset hx (Finset.insert_subset hy
        (Finset.singleton_subset_iff.mpr hz))) (Finset.insert_nonempty _ _),
        Finset.card_eq_three.mpr ⟨_, _, _, hxy, hxz, hyz, rfl⟩⟩
  have hsub3 : ∀ {x y z : Ea}, x ∈ t.1 → y ∈ t.1 → z ∈ t.1 →
      Section34Incident ({x, y, z} : Finset Ea) t.1 := fun hx hy hz q hq =>
    subset_convexHull ℝ _ ((Finset.insert_subset hx (Finset.insert_subset hy
      (Finset.singleton_subset_iff.mpr hz))) hq)
  have hpw : p ∈ w.1 := by
    rw [hwp]
    exact Finset.mem_singleton_self p
  have hwinc : ∀ s : Finset Ea, a ∈ s → b ∈ s → Section34Incident w.1 s := fun s has hbs q hq => by
    rw [hwp, Finset.coe_singleton, mem_singleton_iff] at hq
    rw [hq]
    exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ has)
      (subset_convexHull ℝ _ hbs) hp
  have hcard2 : ∀ e : Section34EdgeIndex 𝒦 𝒦', 1 < e.1.card := fun e => by
    rw [e.2.2.1]
    norm_num
  have hedge_eq : ∀ e e' : Section34EdgeIndex 𝒦 𝒦', e.1 ⊆ e'.1 → e = e' := fun e e' h =>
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
  have hevseg : ∀ i < n, convexHull ℝ ((ev i).1 : Set Ea) ⊆ segment ℝ a b := by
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
  let sabc : Section34SimplexIndex 𝒦 3 := ⟨{a, b, c}, hface ha hb hc hab hac hbc⟩
  let sabd : Section34SimplexIndex 𝒦 3 := ⟨{a, b, d}, hface ha hb hd hab had hbd⟩
  have hne_s : sabc ≠ sabd := fun h => by
    have hc' : c ∈ ({a, b, d} : Finset Ea) := by
      have h' : ({a, b, c} : Finset Ea) = {a, b, d} := congrArg Subtype.val h
      rw [← h']
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
    rcases hc' with h' | h' | h'
    · exact hac h'.symm
    · exact hbc h'.symm
    · exact hcd h'
  have hinc_all : ∀ i < n, ∀ s : Finset Ea, a ∈ s → b ∈ s → Section34Incident (ev i).1 s :=
    fun i hi s has hbs =>
      SimplicialComplex.section34Incident_of_subset_segment (hevseg i hi) has hbs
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
  · rcases section34SimplexIndex_eq_of_incident ht htabcd hab hac had hbc hbd hcd s hs with
      h | h | h | h
    · refine absurd hws (SimplicialComplex.not_section34Incident_of_notMem_right
      s.2.1 (hpair ha hb) hpw hp hpa ?_)
      rw [h]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hab.symm, hbc, hbd⟩
    · exact ⟨0, Subtype.ext h⟩
    · refine absurd hws (SimplicialComplex.not_section34Incident_of_notMem_right
      s.2.1 (hpair hb ha) hpw
        (by rw [segment_symm]; exact hp) hpb ?_)
      rw [h]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hab, hac, had⟩
    · exact ⟨1, Subtype.ext h⟩
  · have hpe : p ∈ e.1 := hwe hpw
    obtain ⟨x, hx, y, hy, hxy, hexy⟩ :=
      exists_segment_of_incident_section34EdgeIndex hsub hmap ht e he
    have hpxy : p ∈ segment ℝ x y := hexy (subset_convexHull ℝ _ hpe)
    have hpc :=
      SimplicialComplex.segment_inter_segment_subset (hpair hx hy) (hpair ha hb) ⟨hpxy, hp⟩
    have hax := eq_or_eq_of_mem_pair_inter_convexHull hpc hpb
    rw [Set.pair_comm a b] at hpc
    have hbx := eq_or_eq_of_mem_pair_inter_convexHull hpc hpa
    have hseg : segment ℝ x y = segment ℝ a b := by
      rcases hax with h1 | h1 <;> rcases hbx with h2 | h2
      · exact absurd (h1.trans h2.symm) hab
      · rw [← h1, ← h2]
      · rw [← h1, ← h2, segment_symm]
      · exact absurd (h1.trans h2.symm) hab
    have hes : convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ a b := by
      rw [← hseg]
      exact hexy
    obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne (hcard2 e) p
    have hqK : ({q} : Finset Ea) ∈ 𝒦'.complex.faces :=
      𝒦'.complex.down_closed e.2.1 (Finset.singleton_subset_iff.mpr hq)
        (Finset.singleton_nonempty q)
    obtain ⟨wq, hwq⟩ := exists_section34VertexIndex_eq_singleton hmap hqK (by
      rw [← hmap]
      exact e.2.2.2 ⟨q, subset_convexHull ℝ _ hq, rfl⟩)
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

open Classical in
theorem Section34CutFrame.exists_patchEnum
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) (t : Section34SimplexIndex 𝒦 4)
    {w : Section34VertexIndex 𝒦 𝒦'} (hw : Section34Incident w.1 t.1) :
    ∃ (m : ℕ) (sK : Fin (m + 2) → Section34SimplexIndex 𝒦 3)
      (eK : Fin (m + 2) → Section34EdgeIndex 𝒦 𝒦'),
      (∀ k, Section34Incident (sK k).1 t.1) ∧ (∀ k, Section34Incident w.1 (sK k).1) ∧
      (∀ k, w.1 ⊆ (eK k).1) ∧ Function.Injective sK ∧ Function.Injective eK ∧
      (∀ k l, Section34Incident (eK l).1 (sK k).1 ↔ l = k ∨ l + 1 = k) ∧
      (∀ s : Section34SimplexIndex 𝒦 3, Section34Incident s.1 t.1 →
        Section34Incident w.1 s.1 → ∃ k, s = sK k) ∧
      ∀ e : Section34EdgeIndex 𝒦 𝒦', Section34Incident e.1 t.1 → w.1 ⊆ e.1 →
        ∃ k, e = eK k := by
  classical
  obtain ⟨p, hwp⟩ := Finset.card_eq_one.mp w.2.2.1
  have hpw : p ∈ (w.1 : Set Ea) := by
    rw [hwp]
    exact Finset.mem_coe.mpr (Finset.mem_singleton_self p)
  have hpg : 𝒦.map p ∈ graphSkeletonSpace 𝒦 := by
    rw [← hcut.2.2.1]
    exact w.2.2.2 ⟨p, subset_convexHull ℝ _ hpw, rfl⟩
  obtain ⟨x, hx, y, hy, hpxy⟩ :=
    exists_mem_segment_of_mem_convexHull_of_map_mem_graphSkeleton t.2.1 (hw hpw) hpg
  have hvertex : ∀ v ∈ t.1, p = v → ∃ (sK : Fin 3 → Section34SimplexIndex 𝒦 3)
      (eK : Fin 3 → Section34EdgeIndex 𝒦 𝒦'),
      (∀ k, Section34Incident (sK k).1 t.1) ∧ (∀ k, Section34Incident w.1 (sK k).1) ∧
      (∀ k, w.1 ⊆ (eK k).1) ∧ Function.Injective sK ∧ Function.Injective eK ∧
      (∀ k l, Section34Incident (eK l).1 (sK k).1 ↔ l = k ∨ l + 1 = k) ∧
      (∀ s : Section34SimplexIndex 𝒦 3, Section34Incident s.1 t.1 →
        Section34Incident w.1 s.1 → ∃ k, s = sK k) ∧
      ∀ e : Section34EdgeIndex 𝒦 𝒦', Section34Incident e.1 t.1 → w.1 ⊆ e.1 →
        ∃ k, e = eK k := by
    intro v hv hpv
    have hcard : (t.1.erase v).card = 3 := by
      rw [Finset.card_erase_of_mem hv, t.2.2]
    obtain ⟨b, c, d, hbc, hbd, hcd, hbcd⟩ := Finset.card_eq_three.mp hcard
    have hmem : ∀ z, z ∈ ({b, c, d} : Finset Ea) → z ≠ v := fun z hz => by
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
  have hmem : ∀ z, z ∈ ({c, d} : Finset Ea) → z ≠ y ∧ z ≠ x := fun z hz => by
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
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PatchEnumeration.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLDiskChartGluing.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
  {c : OpenPartialHomeomorph M E3}

theorem IsPLCellOn.union_of_inter_eq_arc_in_chart {D₁ B₁ D₂ B₂ A Ab : Set M}
    (hD₁ : IsPLCellOn 2 D₁ B₁) (hD₂ : IsPLCellOn 2 D₂ B₂) (hA : IsPLCellOn 1 A Ab)
    (hinter : D₁ ∩ D₂ = A) (hAB₁ : A ⊆ B₁) (hAB₂ : A ⊆ B₂)
    (hc : c ∈ (plGroupoid 3).maximalAtlas M) (hD₁c : D₁ ⊆ c.source)
    (hD₂c : D₂ ⊆ c.source) :
    IsPLCellOn 2 (D₁ ∪ D₂) ((B₁ ∪ B₂) \ (A \ Ab)) := by
  have hAc : A ⊆ c.source := (hinter.symm.subset.trans inter_subset_left).trans hD₁c
  have hB₁c := hD₁.boundary_subset.trans hD₁c
  have hB₂c := hD₂.boundary_subset.trans hD₂c
  have hBc := union_subset hB₁c hB₂c
  obtain ⟨q₁, hq₁, hb₁⟩ := hD₁.exists_isPLHomeomorphOn_image_chart hc hD₁c
  obtain ⟨q₂, hq₂, hb₂⟩ := hD₂.exists_isPLHomeomorphOn_image_chart hc hD₂c
  obtain ⟨r, hr, hrb⟩ := hA.exists_isPLHomeomorphOn_image_chart hc hAc
  have hAi : IsPLCellOn 1 (c '' A) (c '' Ab) := by
    rw [hrb]
    exact isPLCellOn_id_of_isPLBall hr
  obtain ⟨γ, hγ, hγb⟩ := hAi.exists_isPLHomeomorphOn_Icc
  have hinteri : c '' D₁ ∩ c '' D₂ = c '' A := by
    rw [← c.injOn.image_inter hD₁c hD₂c, hinter]
  obtain ⟨q, hq, hqb⟩ := exists_isPLHomeomorphOn_union_of_inter_eq_arc hq₁ hq₂ hγ hinteri
    (hb₁ ▸ image_mono hAB₁) (hb₂ ▸ image_mono hAB₂)
  have hbound : q '' stdSimplexBoundary 2 = c '' ((B₁ ∪ B₂) \ (A \ Ab)) := by
    rw [hqb, ← hb₁, ← hb₂, ← hγb,
      (c.injOn.mono hBc).image_sdiff_subset (sdiff_subset.trans (hAB₁.trans subset_union_left)),
      image_union, (c.injOn.mono hAc).image_sdiff_subset hA.boundary_subset]
  rw [← image_union] at hq
  have hct : c '' (D₁ ∪ D₂) ⊆ c.target :=
    image_subset_iff.mpr fun z hz => c.map_source (union_subset hD₁c hD₂c hz)
  have hi := (isPLCellOn_id_of_isPLBall hq).image_chart_symm hc hct
  have hpull : c.symm '' (c '' (D₁ ∪ D₂)) = D₁ ∪ D₂ :=
    c.symm_image_image_of_subset_source (union_subset hD₁c hD₂c)
  have hbpull : c.symm '' (c '' ((B₁ ∪ B₂) \ (A \ Ab))) = (B₁ ∪ B₂) \ (A \ Ab) :=
    c.symm_image_image_of_subset_source (sdiff_subset.trans hBc)
  rwa [hpull, hbound, hbpull] at hi

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLDiskChartGluing.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLCellChartCircleRuns.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
  {c : OpenPartialHomeomorph M E3}

omit [T2Space M] in
theorem IsPLCellOn.exists_interval_in_chart {A : Set M} {p q : M}
    (hA : IsPLCellOn 1 A {p, q}) (hc : c ∈ (plGroupoid 3).maximalAtlas M)
    (hAc : A ⊆ c.source) :
    ∃ γ : ℝ → E3, IsPLHomeomorphOn γ (Icc 0 1) (c '' A) ∧ γ 0 = c p ∧ γ 1 = c q := by
  obtain ⟨r, hr, hrb⟩ := hA.exists_isPLHomeomorphOn_image_chart hc hAc
  have hi : IsPLCellOn 1 (c '' A) (c '' {p, q}) := by
    rw [hrb]
    exact isPLCellOn_id_of_isPLBall hr
  obtain ⟨γ, hγ, hγb⟩ := hi.exists_isPLHomeomorphOn_Icc
  rw [image_pair] at hγb
  rcases Set.pair_eq_pair_iff.mp hγb with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨γ, hγ, h0.symm, h1.symm⟩
  · refine ⟨fun t => γ (1 - t), isPLHomeomorphOn_comp_one_sub hγ, ?_, ?_⟩
    · simpa only [sub_zero] using h0.symm
    · simpa only [sub_self] using h1.symm

theorem IsPLCellOn.exists_split_of_runs_in_chart {m : ℕ} {B Bb : Set M}
    (hB : IsPLCellOn 3 B Bb) {H Hb r : Fin (m + 2) → Set M} {p q : Fin (m + 2) → M}
    (hH : ∀ k, IsPLCellOn 2 (H k) (Hb k))
    (hHB : ∀ k, H k ⊆ frontier B) (hHdisj : Pairwise fun k l => Disjoint (H k) (H l))
    (hr : ∀ k, IsPLCellOn 1 (r k) {p k, q k}) (hrB : ∀ k, r k ⊆ frontier B)
    (hrr : Pairwise fun k l => Disjoint (r k) (r l))
    (hout : ∀ k, r k ∩ H k = {q k}) (hin : ∀ k, r (k + 1) ∩ H k = {p (k + 1)})
    (hfar : ∀ k l, l ≠ k → l + 1 ≠ k → r k ∩ H l = ∅)
    (hbout : ∀ k, q k ∈ Hb k) (hbin : ∀ k, p (k + 1) ∈ Hb k)
    (hc : c ∈ (plGroupoid 3).maximalAtlas M) (hBc : B ⊆ c.source) :
    ∃ X Xb Y Yb : Set M, IsPLCellOn 2 X Xb ∧ IsPLCellOn 2 Y Yb ∧
      X ∪ Y ∪ (⋃ k, H k) = frontier B ∧ X ∩ Y = ⋃ k, r k ∧
      (∀ k, X ∩ H k ∪ Y ∩ H k = Hb k) ∧
      Xb = (⋃ k, r k) ∪ ⋃ k, X ∩ H k ∧
      Yb = (⋃ k, r k) ∪ ⋃ k, Y ∩ H k ∧
      ∀ k, IsPLCellOn 1 (X ∩ H k) {q k, p (k + 1)} ∧
        IsPLCellOn 1 (Y ∩ H k) {q k, p (k + 1)} := by
  have hBcl := hB.isCompact.isClosed
  have hHc : ∀ k, H k ⊆ c.source := fun k => (hHB k).trans (hBcl.frontier_subset.trans hBc)
  have hrc : ∀ k, r k ⊆ c.source := fun k => (hrB k).trans (hBcl.frontier_subset.trans hBc)
  have hpc : ∀ k, p k ∈ c.source := fun k =>
    hrc k ((hr k).boundary_subset (mem_insert _ _))
  have hqc : ∀ k, q k ∈ c.source := fun k =>
    hrc k ((hr k).boundary_subset (mem_insert_of_mem _ (mem_singleton _)))
  have hHbc : ∀ k, Hb k ⊆ c.source := fun k => (hH k).boundary_subset.trans (hHc k)
  obtain ⟨hBi, hBb⟩ := hB.isPLBall_image_chart hc hBc
  have hBfr : c '' frontier B = frontier (c '' B) := by
    rw [← hB.boundary_eq_frontier]
    exact hBb
  choose rH hrH hrHb using fun k => (hH k).exists_isPLHomeomorphOn_image_chart hc (hHc k)
  choose ρ hρ hρ0 hρ1 using fun k => (hr k).exists_interval_in_chart hc (hrc k)
  have hfrc : frontier (c '' B) ⊆ c.target := by
    rw [← hBfr]
    exact image_subset_iff.mpr fun z hz => c.map_source (hBc (hBcl.frontier_subset hz))
  have hdis : ∀ A D : Set M, A ⊆ c.source → D ⊆ c.source → Disjoint A D →
      Disjoint (c '' A) (c '' D) := by
    intro A D hAc hDc hAD
    rw [Set.disjoint_iff_inter_eq_empty, ← c.injOn.image_inter hAc hDc,
      Set.disjoint_iff_inter_eq_empty.mp hAD, image_empty]
  have houti : ∀ k, c '' r k ∩ c '' H k = {ρ k 1} := fun k => by
    rw [← c.injOn.image_inter (hrc k) (hHc k), hout k, image_singleton, hρ1 k]
  have hini : ∀ k, c '' r (k + 1) ∩ c '' H k = {ρ (k + 1) 0} := fun k => by
    rw [← c.injOn.image_inter (hrc (k + 1)) (hHc k), hin k, image_singleton, hρ0 (k + 1)]
  obtain ⟨X, Y, qX, qY, β, σ, τ, hX, hY, hXY, hXYi, hσ, hτ, hβb, hXH, hXb, hYb⟩ :=
    exists_split_of_runs hBi hrH
      (fun k => hBfr ▸ image_mono (hHB k))
      (fun k l hkl => hdis _ _ (hHc k) (hHc l) (hHdisj hkl)) hρ
      (fun k => hBfr ▸ image_mono (hrB k))
      (fun k l hkl => hdis _ _ (hrc k) (hrc l) (hrr hkl)) houti hini
      (fun k l h1 h2 => by
        rw [← c.injOn.image_inter (hrc k) (hHc l), hfar k l h1 h2, image_empty])
      (fun k => by rw [← hrHb k, hρ1 k]; exact mem_image_of_mem c (hbout k))
      (fun k => by rw [← hrHb k, hρ0 (k + 1)]; exact mem_image_of_mem c (hbin k))
  have hXt : X ⊆ c.target := fun z hz => hfrc (hXY.subset (Or.inl (Or.inl hz)))
  have hYt : Y ⊆ c.target := fun z hz => hfrc (hXY.subset (Or.inl (Or.inr hz)))
  have hHt : ∀ k, c '' H k ⊆ c.target := fun k =>
    image_subset_iff.mpr fun z hz => c.map_source (hHc k hz)
  have hpull : ∀ A : Set M, A ⊆ c.source → c.symm '' (c '' A) = A :=
    fun A hAc => c.symm_image_image_of_subset_source hAc
  have hinter : ∀ Z : Set E3, Z ⊆ c.target → ∀ k,
      c.symm '' (Z ∩ c '' H k) = c.symm '' Z ∩ H k := by
    intro Z hZ k
    rw [c.symm.injOn.image_inter hZ (hHt k), hpull _ (hHc k)]
  have hHX : ∀ k, X ∩ c '' H k ∪ Y ∩ c '' H k = c '' Hb k := by
    intro k
    have hcl : IsClosed (rH k '' stdSimplexBoundary 2) :=
      ((hrH k).isPLSphere_image_stdSimplexBoundary (n := 1)).isPolyhedron.isClosed
    rw [hrHb k]
    rcases hXH k with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact union_closure_sdiff_eq_of_subset hcl (hβb k)
    · rw [h1, h2, union_comm]
      exact union_closure_sdiff_eq_of_subset hcl (hβb k)
  have hXcell := (isPLCellOn_id_of_isPLBall hX).image_chart_symm hc hXt
  have hYcell := (isPLCellOn_id_of_isPLBall hY).image_chart_symm hc hYt
  refine ⟨c.symm '' X, c.symm '' (qX '' stdSimplexBoundary 2),
    c.symm '' Y, c.symm '' (qY '' stdSimplexBoundary 2), hXcell, hYcell, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hi := congrArg (fun Z => c.symm '' Z) hXY
    simpa only [image_union, image_iUnion, hpull _ (hHc _), ← hBfr,
      hpull _ (hBcl.frontier_subset.trans hBc)] using hi
  · have hi := congrArg (fun Z => c.symm '' Z) hXYi
    simpa only [c.symm.injOn.image_inter hXt hYt, image_iUnion, hpull _ (hrc _)] using hi
  · intro k
    have hi := congrArg (fun Z => c.symm '' Z) (hHX k)
    simpa only [image_union, hinter X hXt k, hinter Y hYt k, hpull _ (hHbc k)] using hi
  · rw [hXb, image_union, image_iUnion, image_iUnion]
    simp only [hpull _ (hrc _), hinter X hXt]
  · rw [hYb, image_union, image_iUnion, image_iUnion]
    simp only [hpull _ (hrc _), hinter Y hYt]
  · intro k
    have harc : ∀ Z : Set E3, Z ⊆ c.target →
        (∃ γ : ℝ → E3, IsPLHomeomorphOn γ (Icc 0 1) Z ∧
          γ 0 = ρ k 1 ∧ γ 1 = ρ (k + 1) 0) →
        IsPLCellOn 1 (c.symm '' Z) {q k, p (k + 1)} := by
      rintro Z hZ ⟨γ, hγ, h0, h1⟩
      have hi := (isPLCellOn_one_of_isPLHomeomorphOn_Icc hγ).image_chart_symm hc hZ
      simpa only [image_pair, h0, h1, hρ1 k, hρ0 (k + 1),
        c.left_inv (hqc k), c.left_inv (hpc (k + 1))] using hi
    rw [← hinter X hXt k, ← hinter Y hYt k]
    constructor
    · apply harc _ (inter_subset_left.trans hXt)
      rcases hXH k with ⟨h1, -⟩ | ⟨h1, -⟩
      · rw [h1]
        exact ⟨σ k, hσ k⟩
      · rw [h1]
        exact ⟨τ k, hτ k⟩
    · apply harc _ (inter_subset_left.trans hYt)
      rcases hXH k with ⟨-, h2⟩ | ⟨-, h2⟩
      · rw [h2]
        exact ⟨τ k, hτ k⟩
      · rw [h2]
        exact ⟨σ k, hσ k⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLCellChartCircleRuns.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLCellChartBoundary.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem IsPLCellOn.boundary_subset_frontier_union_in_chart {B₁ B₁b B₂ B₂b E Eb : Set M}
    (hE : IsPLCellOn 2 E Eb) (hB₁ : IsPLCellOn 3 B₁ B₁b) (hB₂ : IsPLCellOn 3 B₂ B₂b)
    (hEq : B₁ ∩ B₂ = E) (hEfr : E ⊆ frontier B₁)
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (hc : c ∈ (plGroupoid 3).maximalAtlas M) (hB₁c : B₁ ⊆ c.source) (hB₂c : B₂ ⊆ c.source) :
    Eb ⊆ frontier (B₁ ∪ B₂) := by
  have hEc : E ⊆ c.source := hEq.symm.subset.trans (inter_subset_left.trans hB₁c)
  obtain ⟨hB₁i, hB₁fr⟩ := hB₁.isPLBall_image_chart hc hB₁c
  obtain ⟨hB₂i, -⟩ := hB₂.isPLBall_image_chart hc hB₂c
  obtain ⟨q, hq, hqb⟩ := hE.exists_isPLHomeomorphOn_image_chart hc hEc
  have hEi : IsPLCellOn 2 (c '' E) (c '' Eb) := by
    rw [hqb]
    exact isPLCellOn_id_of_isPLBall hq
  have hEqi : c '' B₁ ∩ c '' B₂ = c '' E := by
    rw [← hEq]
    exact (c.injOn.image_inter hB₁c hB₂c).symm
  have hEfri : c '' E ⊆ frontier (c '' B₁) := by
    rw [← hB₁fr, hB₁.boundary_eq_frontier]
    exact image_mono hEfr
  have hW' := hB₂.union_of_inter_eq_of_subset_frontier_in_chart hB₁ hE
    (by rw [inter_comm, hEq]) hEfr hc hB₂c hB₁c
  have hW : IsPLCellOn 3 (B₁ ∪ B₂) (frontier (B₁ ∪ B₂)) := by
    simpa only [union_comm B₂ B₁] using hW'
  have hWfr := (hW.isPLBall_image_chart hc (union_subset hB₁c hB₂c)).2
  intro y hy
  have hcy := boundary_subset_frontier_union_of_inter_eq hB₁i hB₂i hEi hEqi hEfri
    (mem_image_of_mem c hy)
  rw [← image_union, ← hWfr] at hcy
  obtain ⟨x, hx, hxy⟩ := hcy
  have hxy' : x = y := c.injOn
    (union_subset hB₁c hB₂c (hW.isCompact.isClosed.frontier_subset hx))
    (hEc (hE.boundary_subset hy)) hxy
  exact hxy' ▸ hx

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLCellChartBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualBoundary.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPLCellOn.inter_subset_frontier_of_disjoint_interior_left
    {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    {R S : Set M} (hR : IsPLCellOn 3 R (frontier R))
    (hdis : Disjoint (interior R) S) : R ∩ S ⊆ frontier S := by
  rintro z ⟨hzR, hzS⟩
  refine ⟨subset_closure hzS, fun hzi => ?_⟩
  obtain ⟨q, hqS, hqR⟩ := mem_closure_iff.mp
    (hR.subset_closure_interior hzR) _ isOpen_interior hzi
  exact Set.disjoint_left.mp hdis hqR (interior_subset hqS)

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U : Set M₁} {h : M₁ → M₂} {η : M₁ → ℝ}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {H : Finset Ea → Set M₂} {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea} {f₁ : M₁ → M₂}
  {fbl fblBd tgtD tgtDBd : Section34SimplexIndex 𝒦 3 → Set M₂}
  {tgtA tgtABd : Section34ArcIndex 𝒦 𝒦' → Set M₂}
  {tgtP : Section34MarkIndex 𝒦 𝒦' → Set M₂}

omit [FiniteDimensional ℝ Ea] in
theorem Section34NormalPlus.residual_inter_splitDiskImage_subset
    (hdata : Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁
      (section34VertexBallImage src f₁) (section34VertexBallImage srcBd f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁) fbl fblBd)
    {t : Section34SimplexIndex 𝒦 4} {R : Set M₂} (hR : IsPLCellOn 3 R (frontier R))
    (hint : Disjoint (interior R) (⋃ (w : Section34VertexIndex 𝒦 𝒦')
      (_ : Section34Incident w.1 t.1), section34VertexBallImage src f₁ w))
    (h7 : ∀ w : Section34VertexIndex 𝒦 𝒦', ¬ Section34Incident w.1 t.1 →
      R ∩ section34VertexBallImage src f₁ w = ∅)
    (e : Section34EdgeIndex 𝒦 𝒦') :
    R ∩ section34SplitDiskImage src f₁ e ⊆ section34SplitDiskImage srcBd f₁ e := by
  have hcut := hdata.1
  have hf₁ := hdata.2.2.1.2.2.1
  by_cases he : Section34Incident e.1 t.1
  · obtain ⟨c, hc, -, hVc, -⟩ := hdata.exists_chart_tetrahedron t
    have hends : ∀ w : Section34VertexIndex 𝒦 𝒦', w.1 ⊆ e.1 →
        section34VertexBallImage src f₁ w ⊆ c.source :=
      fun w hw => hVc w (fun x hx => he (hw hx))
    intro y hy
    by_contra hyb
    have hyi := hcut.splitDiskImage_sdiff_subset_interior hf₁ e hc hends ⟨hy.2, hyb⟩
    obtain ⟨q, hqV, hqR⟩ := mem_closure_iff.mp
      (hR.subset_closure_interior hy.1) _ isOpen_interior hyi
    obtain ⟨w, hw, hqw⟩ := mem_iUnion₂.mp (interior_subset hqV)
    exact Set.disjoint_left.mp hint hqR
      (mem_iUnion₂.mpr ⟨w, fun x hx => he (hw hx), hqw⟩)
  · rw [hcut.residual_inter_splitDiskImage_eq_empty hf₁.injOn h7 he]
    exact empty_subset _

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualPatchSides.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U : Set M₁} {h : M₁ → M₂} {η : M₁ → ℝ}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {H : Finset Ea → Set M₂} {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea} {f₁ : M₁ → M₂}
  {fbl fblBd tgtD tgtDBd : Section34SimplexIndex 𝒦 3 → Set M₂}
  {tgtA tgtABd : Section34ArcIndex 𝒦 𝒦' → Set M₂}
  {tgtP : Section34MarkIndex 𝒦 𝒦' → Set M₂}

theorem Section34NormalPlus.residual_inter_vertexBallImage_eq_of_sides
    (hdata : Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁
      (section34VertexBallImage src f₁) (section34VertexBallImage srcBd f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hdisk : Section34FaceDiskFamily 𝒦 𝒦' (section34VertexBallImage src f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {t : Section34SimplexIndex 𝒦 4} {R : Set M₂} (hR : IsPLCellOn 3 R (frontier R))
    (hfr : frontier R ⊆ (⋃ (w : Section34VertexIndex 𝒦 𝒦') (_ : Section34Incident w.1 t.1),
        section34VertexBallImage src f₁ w) ∪
      ⋃ (s : Section34SimplexIndex 𝒦 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : Disjoint (interior R) (⋃ (w : Section34VertexIndex 𝒦 𝒦')
      (_ : Section34Incident w.1 t.1), section34VertexBallImage src f₁ w))
    (h7 : ∀ w : Section34VertexIndex 𝒦 𝒦', ¬ Section34Incident w.1 t.1 →
      R ∩ section34VertexBallImage src f₁ w = ∅)
    {w : Section34VertexIndex 𝒦 𝒦'} (hw : Section34Incident w.1 t.1) {m : ℕ}
    {sK : Fin (m + 2) → Section34SimplexIndex 𝒦 3}
    {eK : Fin (m + 2) → Section34EdgeIndex 𝒦 𝒦'}
    (hwsK : ∀ k, Section34Incident w.1 (sK k).1) (hweK : ∀ k, w.1 ⊆ (eK k).1)
    (heKt : ∀ k, Section34Incident (eK k).1 t.1)
    (hscomp : ∀ s : Section34SimplexIndex 𝒦 3, Section34Incident s.1 t.1 →
      Section34Incident w.1 s.1 → ∃ k, s = sK k)
    {A Ab B Bb : Set M₂} (hqA : IsPLCellOn 2 A Ab) (hqB : IsPLCellOn 2 B Bb)
    (hAB : A ∪ B ∪ (⋃ k, section34SplitDiskImage src f₁ (eK k)) =
      frontier (section34VertexBallImage src f₁ w))
    (hABi : A ∩ B = ⋃ k, tgtA ⟨(sK k, w), hwsK k⟩)
    (hH : ∀ k, A ∩ section34SplitDiskImage src f₁ (eK k) ∪
      B ∩ section34SplitDiskImage src f₁ (eK k) =
        section34SplitDiskImage srcBd f₁ (eK k))
    (hqBb : Bb = (⋃ k, tgtA ⟨(sK k, w), hwsK k⟩) ∪
      ⋃ k, B ∩ section34SplitDiskImage src f₁ (eK k))
    (hAR : A \ Ab ⊆ R)
    (hBR : Disjoint (B \ Bb) R) :
    R ∩ section34VertexBallImage src f₁ w = A ∧
      ∀ k, R ∩ section34SplitDiskImage src f₁ (eK k) =
        A ∩ section34SplitDiskImage src f₁ (eK k) := by
  have hcut := hdata.1
  have hf₁ := hdata.2.2.1.2.2.1
  have hRc : IsClosed R := hR.isCompact.isClosed
  have hVball : ∀ u, IsPLCellOn 3 (section34VertexBallImage src f₁ u)
      (frontier (section34VertexBallImage src f₁ u)) := by
    intro u
    have hu := hcut.isPLCellOn_vertexBallImage hf₁ u
    rwa [hu.boundary_eq_frontier] at hu
  have hVc : ∀ u, IsClosed (section34VertexBallImage src f₁ u) := fun u =>
    (hVball u).isCompact.isClosed
  obtain ⟨hD1, -⟩ := id hdisk
  have hDc : ∀ s, IsClosed (tgtD s) := fun s => (hD1 s).isCompact.isClosed
  have hAR' : A ⊆ R := fun z hz => closure_minimal hAR hRc
    (hqA.closure_sdiff_boundary.symm.subset hz)
  have hAS : A ⊆ frontier (section34VertexBallImage src f₁ w) := fun z hz =>
    hAB.subset (Or.inl (Or.inl hz))
  have hBS : B ⊆ frontier (section34VertexBallImage src f₁ w) := fun z hz =>
    hAB.subset (Or.inl (Or.inr hz))
  have hArun : ∀ k, tgtA ⟨(sK k, w), hwsK k⟩ ⊆ A := fun k z hz =>
    (hABi.symm.subset (mem_iUnion.mpr ⟨k, hz⟩)).1
  have hBEA : ∀ k, ∀ y ∈ R, y ∈ B ∩ section34SplitDiskImage src f₁ (eK k) → y ∈ A := by
    intro k y hyR hyBE
    by_contra hyA
    obtain ⟨a, b, hab, habe, -⟩ := hcut.splitDiskImage_eq_inter hf₁.injOn (eK k)
    have hae : a.1 ⊆ (eK k).1 := by
      have h : (a.1 : Set Ea) ⊆ (eK k).1 := by
        rw [habe]
        exact subset_union_left
      exact Finset.coe_subset.mp h
    have hbe : b.1 ⊆ (eK k).1 := by
      have h : (b.1 : Set Ea) ⊆ (eK k).1 := by
        rw [habe]
        exact subset_union_right
      exact Finset.coe_subset.mp h
    obtain ⟨w', hww', hw'e⟩ : ∃ w' : Section34VertexIndex 𝒦 𝒦', w ≠ w' ∧
        w'.1 ⊆ (eK k).1 := by
      rcases eq_or_eq_of_section34VertexIndex_subset (eK k) habe (hweK k) with h | h
      · exact ⟨b, by rw [h]; exact hab, hbe⟩
      · exact ⟨a, by rw [h]; exact hab.symm, hae⟩
    have hw't : Section34Incident w'.1 t.1 := fun z hz => heKt k (hw'e hz)
    have hinter := hcut.vertexBallImage_inter_eq_splitDiskImage hf₁ hww' (hweK k) hw'e
    obtain ⟨c, hc, -, hVcsrc, -⟩ := hdata.exists_chart_tetrahedron t
    have hE := hcut.isPLCellOn_splitDiskImage hf₁ (eK k)
    have hW := (hVball w).union_of_inter_eq_of_subset_frontier_in_chart (hVball w') hE
      hinter (hcut.splitDiskImage_subset_frontier hf₁ hw'e)
      hc (hVcsrc w hw) (hVcsrc w' hw't)
    have hyEb := hdata.residual_inter_splitDiskImage_subset hR hint h7 (eK k) ⟨hyR, hyBE.2⟩
    have hyW : y ∈ frontier (section34VertexBallImage src f₁ w ∪
        section34VertexBallImage src f₁ w') :=
      hE.boundary_subset_frontier_union_in_chart (hVball w) (hVball w') hinter
        (hcut.splitDiskImage_subset_frontier hf₁ (hweK k))
        hc (hVcsrc w hw) (hVcsrc w' hw't) hyEb
    have hyww' : y ∈ section34VertexBallImage src f₁ w ∩
        section34VertexBallImage src f₁ w' := by
      rw [hinter]
      exact hyBE.2
    obtain ⟨U, hU, hUR, -⟩ := hdata.exists_mem_nhds_frontier_subset_residual hR hfr hint hDc
      hW (union_subset (subset_iUnion₂_of_subset w hw subset_rfl)
        (subset_iUnion₂_of_subset w' hw't subset_rfl)) hyR hyW
      (fun u _ hyu => by
        by_cases huw : u = w
        · rw [huw]
          exact subset_union_left
        · by_cases huw' : u = w'
          · rw [huw']
            exact subset_union_right
          · have h0 : y ∈ section34VertexBallImage src f₁ u ∩
                section34VertexBallImage src f₁ w ∩
                section34VertexBallImage src f₁ w' := ⟨⟨hyu, hyww'.1⟩, hyww'.2⟩
            rw [hcut.vertexBallImage_inter_inter_eq_empty hf₁.injOn huw huw' hww'] at h0
            exact h0.elim)
      (fun s hs hys => by
        have hse : Section34Incident (eK k).1 s.1 := by
          by_contra hse
          have h0 : y ∈ tgtD s ∩ section34SplitDiskImage src f₁ (eK k) := ⟨hys, hyBE.2⟩
          rw [hdisk.faceDisk_inter_splitDisk_eq_empty hdata hse] at h0
          exact h0
        have hws : Section34Incident w.1 s.1 := fun z hz => hse (hweK k hz)
        obtain ⟨j, rfl⟩ := hscomp s hs hws
        exact hyA (hArun j ((hdisk.faceDisk_inter_vertexBall_eq ⟨(sK j, w), hwsK j⟩).subset
          ⟨hys, hyww'.1⟩)))
    have hyB : y ∈ closure (B \ Bb) := by
      rw [hqB.closure_sdiff_boundary]
      exact hyBE.1
    obtain ⟨q, hqU, hqB'⟩ := mem_closure_iff_nhds.mp hyB U hU
    have hqS : q ∈ frontier (section34VertexBallImage src f₁ w) := hBS hqB'.1
    have hqw' : q ∉ section34VertexBallImage src f₁ w' := fun hq => hqB'.2 (by
      rw [hqBb]
      refine Or.inr (mem_iUnion.mpr ⟨k, hqB'.1, ?_⟩)
      rw [← hinter]
      exact ⟨(hVc w).frontier_subset hqS, hq⟩)
    exact Set.disjoint_left.mp hBR hqB'
      (hUR ⟨hqU, mem_frontier_union_of_notMem (hVc w') hqS hqw'⟩)
  have hRE : ∀ k, R ∩ section34SplitDiskImage src f₁ (eK k) =
      A ∩ section34SplitDiskImage src f₁ (eK k) := by
    intro k
    apply Subset.antisymm
    · intro y hy
      have hyEb := hdata.residual_inter_splitDiskImage_subset hR hint h7 (eK k) hy
      rw [← hH k] at hyEb
      rcases hyEb with hyA | hyB
      · exact hyA
      · exact ⟨hBEA k y hy.1 hyB, hy.2⟩
    · exact fun y hy => ⟨hAR' hy.1, hy.2⟩
  refine ⟨Subset.antisymm ?_ fun y hy => ⟨hAR' hy, (hVc w).frontier_subset (hAS hy)⟩, hRE⟩
  intro y hy
  have hyS := hR.inter_subset_frontier_of_disjoint_interior_left
    (hint.mono_right (subset_iUnion₂_of_subset w hw subset_rfl)) hy
  rw [← hAB] at hyS
  rcases hyS with (hyA | hyB) | hyE
  · exact hyA
  · by_cases hyb : y ∈ Bb
    · rw [hqBb] at hyb
      rcases hyb with hyr | hyBE
      · rw [← hABi] at hyr
        exact hyr.1
      · obtain ⟨k, hk⟩ := mem_iUnion.mp hyBE
        exact hBEA k y hy.1 hk
    · exact absurd hy.1 (Set.disjoint_left.mp hBR ⟨hyB, hyb⟩)
  · obtain ⟨k, hk⟩ := mem_iUnion.mp hyE
    have h0 : y ∈ R ∩ section34SplitDiskImage src f₁ (eK k) := ⟨hy.1, hk⟩
    rw [hRE k] at h0
    exact h0.1

omit [FiniteDimensional ℝ Ea] in
theorem Section34NormalPlus.residual_sides
    (hdata : Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁
      (section34VertexBallImage src f₁) (section34VertexBallImage srcBd f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hdisk : Section34FaceDiskFamily 𝒦 𝒦' (section34VertexBallImage src f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {t : Section34SimplexIndex 𝒦 4} {R : Set M₂} (hR : IsPLCellOn 3 R (frontier R))
    (hDR : ∀ s : Section34SimplexIndex 𝒦 3, Section34Incident s.1 t.1 →
      tgtD s ⊆ frontier R)
    (hfr : frontier R ⊆ (⋃ (w : Section34VertexIndex 𝒦 𝒦') (_ : Section34Incident w.1 t.1),
        section34VertexBallImage src f₁ w) ∪
      ⋃ (s : Section34SimplexIndex 𝒦 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : Disjoint (interior R) (⋃ (w : Section34VertexIndex 𝒦 𝒦')
      (_ : Section34Incident w.1 t.1), section34VertexBallImage src f₁ w))
    (hio : ∀ a : Section34ArcIndex 𝒦 𝒦', Section34Incident a.1.1.1 t.1 → ∀ y ∈ tgtA a,
      (∀ e : Section34EdgeIndex 𝒦 𝒦', y ∉ section34SplitDiskImage src f₁ e) →
      ∀ U ∈ 𝓝 y,
        (∃ z ∈ U, z ∈ frontier (section34VertexBallImage src f₁ a.1.2) ∧ z ∈ R ∧
          z ∉ tgtD a.1.1) ∧
        ∃ z ∈ U, z ∈ frontier (section34VertexBallImage src f₁ a.1.2) ∧ z ∉ R)
    (h7 : ∀ w : Section34VertexIndex 𝒦 𝒦', ¬ Section34Incident w.1 t.1 →
      R ∩ section34VertexBallImage src f₁ w = ∅)
    {w : Section34VertexIndex 𝒦 𝒦'} {m : ℕ}
    {sK : Fin (m + 2) → Section34SimplexIndex 𝒦 3}
    {eK : Fin (m + 2) → Section34EdgeIndex 𝒦 𝒦'}
    (hsK : ∀ k, Section34Incident (sK k).1 t.1) (hwsK : ∀ k, Section34Incident w.1 (sK k).1)
    (hsinj : Function.Injective sK)
    (hscomp : ∀ s : Section34SimplexIndex 𝒦 3, Section34Incident s.1 t.1 →
      Section34Incident w.1 s.1 → ∃ k, s = sK k)
    (hecomp : ∀ e : Section34EdgeIndex 𝒦 𝒦', Section34Incident e.1 t.1 → w.1 ⊆ e.1 →
      ∃ k, e = eK k)
    {X Xb Y Yb : Set M₂} (hqX : IsPLCellOn 2 X Xb) (hqY : IsPLCellOn 2 Y Yb)
    (hXY : X ∪ Y ∪ (⋃ k, section34SplitDiskImage src f₁ (eK k)) =
      frontier (section34VertexBallImage src f₁ w))
    (hqXb : Xb = (⋃ k, tgtA ⟨(sK k, w), hwsK k⟩) ∪
      ⋃ k, X ∩ section34SplitDiskImage src f₁ (eK k))
    (hqYb : Yb = (⋃ k, tgtA ⟨(sK k, w), hwsK k⟩) ∪
      ⋃ k, Y ∩ section34SplitDiskImage src f₁ (eK k)) :
    (X \ Xb ⊆ R ∧ Disjoint (Y \ Yb) R) ∨
      (Y \ Yb ⊆ R ∧ Disjoint (X \ Xb) R) := by
  have hw : Section34Incident w.1 t.1 := fun z hz =>
    convexHull_min (hsK 0) (convex_convexHull ℝ _) (hwsK 0 hz)
  have hcut := hdata.1
  have hf₁ := hdata.2.2.1.2.2.1
  have hRc : IsClosed R := hR.isCompact.isClosed
  have hVc : ∀ u, IsClosed (section34VertexBallImage src f₁ u) := fun u =>
    (hcut.isPLCellOn_vertexBallImage hf₁ u).isCompact.isClosed
  have hEc : ∀ e, IsClosed (section34SplitDiskImage src f₁ e) := fun e =>
    (hcut.isPLCellOn_splitDiskImage hf₁ e).isCompact.isClosed
  obtain ⟨hD1, -, -, -, hD5, hA6, -, hD8, -⟩ := id hdisk
  have hDc : ∀ s, IsClosed (tgtD s) := fun s => (hD1 s).isCompact.isClosed
  have hAc : ∀ a, IsClosed (tgtA a) := fun a => (hA6 a).isCompact.isClosed
  have hrD : ∀ k, tgtA ⟨(sK k, w), hwsK k⟩ ⊆ tgtD (sK k) := fun k z hz =>
    ((hdisk.faceDisk_inter_vertexBall_eq ⟨(sK k, w), hwsK k⟩).symm.subset hz).1
  have hgen : ∀ (Z Zb : Set M₂),
      Z ⊆ frontier (section34VertexBallImage src f₁ w) →
      Zb = (⋃ k, tgtA ⟨(sK k, w), hwsK k⟩) ∪
        ⋃ k, Z ∩ section34SplitDiskImage src f₁ (eK k) →
      ∀ y ∈ Z \ Zb, y ∈ R →
        ∃ U ∈ 𝓝 y, U ∩ (Z \ Zb) ⊆ R := by
    intro Z Zb hZS hqZb y hy hyR
    have hyS := hZS hy.1
    have hyV := (hVc w).frontier_subset hyS
    obtain ⟨U, hU, hUR, -⟩ := hdata.exists_mem_nhds_frontier_subset_residual hR hfr hint hDc
      (by
        have hwc := hcut.isPLCellOn_vertexBallImage hf₁ w
        rwa [hwc.boundary_eq_frontier] at hwc)
      (subset_iUnion₂_of_subset w hw subset_rfl) hyR hyS
      (fun u _ hyu => by
        by_cases huw : u = w
        · exact (congrArg (section34VertexBallImage src f₁) huw).subset
        · exfalso
          obtain ⟨e, hye⟩ := hcut.exists_mem_splitDiskImage_of_ne hf₁.injOn huw hyu hyV
          have hwe := hcut.subset_of_mem_splitDiskImage hf₁.injOn hye hyV
          by_cases het : Section34Incident e.1 t.1
          · obtain ⟨l, rfl⟩ := hecomp e het hwe
            exact hy.2 (by
              rw [hqZb]
              exact Or.inr (mem_iUnion.mpr ⟨l, hy.1, hye⟩))
          · have h0 : y ∈ R ∩ section34SplitDiskImage src f₁ e := ⟨hyR, hye⟩
            rw [hcut.residual_inter_splitDiskImage_eq_empty hf₁.injOn h7 het] at h0
            exact h0)
      (fun s hs hys => by
        have hws : Section34Incident w.1 s.1 := by
          by_contra hws
          have h0 : y ∈ tgtD s ∩ section34VertexBallImage src f₁ w := ⟨hys, hyV⟩
          rw [hD8 s w hws] at h0
          exact h0
        obtain ⟨j, rfl⟩ := hscomp s hs hws
        exact hy.2 (by
          rw [hqZb]
          exact Or.inl (mem_iUnion.mpr ⟨j, (hdisk.faceDisk_inter_vertexBall_eq
            ⟨(sK j, w), hwsK j⟩).subset ⟨hys, hyV⟩⟩)))
    exact ⟨U, hU, fun z hz => hUR ⟨hz.1, hZS hz.2.1⟩⟩
  have hXS : X ⊆ frontier (section34VertexBallImage src f₁ w) := fun z hz =>
    hXY.subset (Or.inl (Or.inl hz))
  have hYS : Y ⊆ frontier (section34VertexBallImage src f₁ w) := fun z hz =>
    hXY.subset (Or.inl (Or.inr hz))
  have hXo : X \ Xb ⊆ R ∨
      Disjoint (X \ Xb) R :=
    subset_or_disjoint_of_isPreconnected_of_locally_subset
      (hqX.isConnected_of_sdiff_subset subset_rfl sdiff_subset).isPreconnected hRc
      (hgen X Xb hXS hqXb)
  have hYo : Y \ Yb ⊆ R ∨
      Disjoint (Y \ Yb) R :=
    subset_or_disjoint_of_isPreconnected_of_locally_subset
      (hqY.isConnected_of_sdiff_subset subset_rfl sdiff_subset).isPreconnected hRc
      (hgen Y Yb hYS hqYb)
  obtain ⟨y₀, hy₀A, hy₀E⟩ := hdisk.exists_mem_faceArc_notMem_splitDisk ⟨(sK 0, w), hwsK 0⟩
  have hFc : IsClosed ((⋃ k, section34SplitDiskImage src f₁ (eK k)) ∪
      ⋃ (k : Fin (m + 2)) (_ : k ≠ 0), tgtA ⟨(sK k, w), hwsK k⟩) :=
    (isClosed_iUnion_of_finite fun k => hEc (eK k)).union
      (isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ => hAc _)
  have hy₀F : y₀ ∉ (⋃ k, section34SplitDiskImage src f₁ (eK k)) ∪
      ⋃ (k : Fin (m + 2)) (_ : k ≠ 0), tgtA ⟨(sK k, w), hwsK k⟩ := by
    rintro (hy | hy)
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hy
      exact hy₀E (eK k) hk
    · obtain ⟨k, hk0, hk⟩ := mem_iUnion₂.mp hy
      exact Set.disjoint_left.mp (hD5 (sK 0) (sK k) (hsinj.ne (Ne.symm hk0))) (hrD 0 hy₀A)
        (hrD k hk)
  obtain ⟨⟨z, hzU, hzS, hzR, hzD⟩, z', hz'U, hz'S, hz'R⟩ :=
    hio ⟨(sK 0, w), hwsK 0⟩ (hsK 0) y₀ hy₀A hy₀E _ (hFc.isOpen_compl.mem_nhds hy₀F)
  have hclass : ∀ x ∈ ((⋃ k, section34SplitDiskImage src f₁ (eK k)) ∪
      ⋃ (k : Fin (m + 2)) (_ : k ≠ 0), tgtA ⟨(sK k, w), hwsK k⟩)ᶜ,
      x ∈ frontier (section34VertexBallImage src f₁ w) → x ∉ tgtD (sK 0) →
      x ∈ X \ Xb ∨ x ∈ Y \ Yb := by
    intro x hxF hxS hxD
    have hxE : ∀ k, x ∉ section34SplitDiskImage src f₁ (eK k) := fun k hk =>
      hxF (Or.inl (mem_iUnion.mpr ⟨k, hk⟩))
    have hxr : ∀ k, x ∉ tgtA ⟨(sK k, w), hwsK k⟩ := fun k hk => by
      by_cases hk0 : k = 0
      · subst hk0
        exact hxD (hrD 0 hk)
      · exact hxF (Or.inr (mem_iUnion₂.mpr ⟨k, hk0, hk⟩))
    rw [← hXY] at hxS
    rcases hxS with (hxX | hxY) | hxE'
    · refine Or.inl ⟨hxX, fun hb => ?_⟩
      rw [hqXb] at hb
      rcases hb with hb | hb
      · obtain ⟨k, hk⟩ := mem_iUnion.mp hb
        exact hxr k hk
      · obtain ⟨k, hk⟩ := mem_iUnion.mp hb
        exact hxE k hk.2
    · refine Or.inr ⟨hxY, fun hb => ?_⟩
      rw [hqYb] at hb
      rcases hb with hb | hb
      · obtain ⟨k, hk⟩ := mem_iUnion.mp hb
        exact hxr k hk
      · obtain ⟨k, hk⟩ := mem_iUnion.mp hb
        exact hxE k hk.2
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hxE'
      exact absurd hk (hxE k)
  have hz'D : z' ∉ tgtD (sK 0) := fun h =>
    hz'R (hRc.frontier_subset (hDR (sK 0) (hsK 0) h))
  rcases hclass z hzU hzS hzD with hzX | hzY
  · rcases hXo with hXR | hXR
    · rcases hclass z' hz'U hz'S hz'D with hz'X | hz'Y
      · exact absurd (hXR hz'X) hz'R
      · rcases hYo with hYR | hYR
        · exact absurd (hYR hz'Y) hz'R
        · exact Or.inl ⟨hXR, hYR⟩
    · exact absurd hzR (Set.disjoint_left.mp hXR hzX)
  · rcases hYo with hYR | hYR
    · rcases hclass z' hz'U hz'S hz'D with hz'X | hz'Y
      · rcases hXo with hXR | hXR
        · exact absurd (hXR hz'X) hz'R
        · exact Or.inr ⟨hYR, hXR⟩
      · exact absurd (hYR hz'Y) hz'R
    · exact absurd hzR (Set.disjoint_left.mp hYR hzY)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualPatchSides.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualPatch.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U : Set M₁} {h : M₁ → M₂} {η : M₁ → ℝ}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {H : Finset Ea → Set M₂} {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea} {f₁ : M₁ → M₂}
  {fbl fblBd tgtD tgtDBd : Section34SimplexIndex 𝒦 3 → Set M₂}
  {tgtA tgtABd : Section34ArcIndex 𝒦 𝒦' → Set M₂}
  {tgtP : Section34MarkIndex 𝒦 𝒦' → Set M₂}

theorem Section34FaceDiskFamily.exists_faceArc_endpoints
    (hdata : Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁
      (section34VertexBallImage src f₁) (section34VertexBallImage srcBd f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hdisk : Section34FaceDiskFamily 𝒦 𝒦' (section34VertexBallImage src f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {t : Section34SimplexIndex 𝒦 4} {w : Section34VertexIndex 𝒦 𝒦'} {m : ℕ}
    {sK : Fin (m + 2) → Section34SimplexIndex 𝒦 3}
    {eK : Fin (m + 2) → Section34EdgeIndex 𝒦 𝒦'}
    (hsK : ∀ k, Section34Incident (sK k).1 t.1) (hwsK : ∀ k, Section34Incident w.1 (sK k).1)
    (hweK : ∀ k, w.1 ⊆ (eK k).1) (heinj : Function.Injective eK)
    (hinc : ∀ k l, Section34Incident (eK l).1 (sK k).1 ↔ l = k ∨ l + 1 = k)
    (hecomp : ∀ e : Section34EdgeIndex 𝒦 𝒦', Section34Incident e.1 t.1 → w.1 ⊆ e.1 →
      ∃ k, e = eK k) (k : Fin (m + 2)) :
    ∃ p q : M₂, IsPLCellOn 1 (tgtA ⟨(sK k, w), hwsK k⟩) {q, p} ∧
      tgtD (sK k) ∩ section34SplitDiskImage src f₁ (eK k) = {p} ∧
      ∀ l, l + 1 = k → tgtD (sK k) ∩ section34SplitDiskImage src f₁ (eK l) = {q} := by
  have hcut := hdata.1
  have hf₁ := hdata.2.2.1.2.2.1
  obtain ⟨-, -, -, -, -, hA6, -, -, -, -, -, hA12⟩ := id hdisk
  have hEsub : ∀ e : Section34EdgeIndex 𝒦 𝒦', w.1 ⊆ e.1 →
      section34SplitDiskImage src f₁ e ⊆ section34VertexBallImage src f₁ w :=
    fun e he => (hcut.splitDiskImage_subset_frontier hf₁ he).trans
      (hcut.isPLCellOn_vertexBallImage hf₁ w).isCompact.isClosed.frontier_subset
  have hrV : tgtA ⟨(sK k, w), hwsK k⟩ =
      tgtD (sK k) ∩ section34VertexBallImage src f₁ w :=
    (hdisk.faceDisk_inter_vertexBall_eq ⟨(sK k, w), hwsK k⟩).symm
  obtain ⟨p, hp, -⟩ := hdisk.exists_faceDisk_inter_splitDisk_eq_singleton hdata (sK k)
    (eK k) ((hinc k k).mpr (Or.inl rfl))
  obtain ⟨q, hq, -⟩ := hdisk.exists_faceDisk_inter_splitDisk_eq_singleton hdata (sK k)
    (eK (k - 1)) ((hinc k (k - 1)).mpr (Or.inr (sub_add_cancel k 1)))
  have hpred : ∀ l, l + 1 = k → l = k - 1 := fun l hl => by rw [← hl, add_sub_cancel_right]
  have hpD : p ∈ tgtD (sK k) := (hp.symm.subset (mem_singleton p)).1
  have hpE : p ∈ section34SplitDiskImage src f₁ (eK k) :=
    (hp.symm.subset (mem_singleton p)).2
  have hqD : q ∈ tgtD (sK k) := (hq.symm.subset (mem_singleton q)).1
  have hqE : q ∈ section34SplitDiskImage src f₁ (eK (k - 1)) :=
    (hq.symm.subset (mem_singleton q)).2
  have hne : k - 1 ≠ k := fun h => one_ne_zero (sub_eq_self.mp h)
  have hqp : q ≠ p := fun h => Set.disjoint_left.mp
    (hcut.disjoint_splitDiskImage hf₁.injOn (heinj.ne hne)) hqE (by rw [h]; exact hpE)
  have hbd : tgtABd ⟨(sK k, w), hwsK k⟩ = {q, p} := by
    rw [hA12, hrV]
    apply Subset.antisymm
    · rintro z ⟨⟨hzD, hzV⟩, hzE⟩
      obtain ⟨e, hze⟩ := mem_iUnion.mp hzE
      have hwe := hcut.subset_of_mem_splitDiskImage hf₁.injOn hze hzV
      have hse : Section34Incident e.1 (sK k).1 := by
        by_contra hse
        have h0 : z ∈ tgtD (sK k) ∩ section34SplitDiskImage src f₁ e := ⟨hzD, hze⟩
        rw [hdisk.faceDisk_inter_splitDisk_eq_empty hdata hse] at h0
        exact h0
      have het : Section34Incident e.1 t.1 := fun x hx =>
        convexHull_min (hsK k) (convex_convexHull ℝ _) (hse hx)
      obtain ⟨l, rfl⟩ := hecomp e het hwe
      rcases (hinc k l).mp hse with hl | hl
      · rw [hl] at hze
        exact Or.inr (hp.subset ⟨hzD, hze⟩)
      · rw [hpred l hl] at hze
        exact Or.inl (hq.subset ⟨hzD, hze⟩)
    · rintro z (hz | hz)
      · rw [hz]
        exact ⟨⟨hqD, hEsub (eK (k - 1)) (hweK (k - 1)) hqE⟩, mem_iUnion.mpr ⟨_, hqE⟩⟩
      · rw [mem_singleton_iff.mp hz]
        exact ⟨⟨hpD, hEsub (eK k) (hweK k) hpE⟩, mem_iUnion.mpr ⟨_, hpE⟩⟩
  refine ⟨p, q, ?_, hp, fun l hl => by rw [hpred l hl]; exact hq⟩
  have hc := hA6 ⟨(sK k, w), hwsK k⟩
  rwa [hbd] at hc

theorem Section34NormalPlus.isPLCellOn_residualPatch
    (hdata : Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁
      (section34VertexBallImage src f₁) (section34VertexBallImage srcBd f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hdisk : Section34FaceDiskFamily 𝒦 𝒦' (section34VertexBallImage src f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {t : Section34SimplexIndex 𝒦 4} {R : Set M₂} (hR : IsPLCellOn 3 R (frontier R))
    (hDR : ∀ s : Section34SimplexIndex 𝒦 3, Section34Incident s.1 t.1 →
      tgtD s ⊆ frontier R)
    (hfr : frontier R ⊆ (⋃ (w : Section34VertexIndex 𝒦 𝒦') (_ : Section34Incident w.1 t.1),
        section34VertexBallImage src f₁ w) ∪
      ⋃ (s : Section34SimplexIndex 𝒦 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : Disjoint (interior R) (⋃ (w : Section34VertexIndex 𝒦 𝒦')
      (_ : Section34Incident w.1 t.1), section34VertexBallImage src f₁ w))
    (hio : ∀ a : Section34ArcIndex 𝒦 𝒦', Section34Incident a.1.1.1 t.1 → ∀ y ∈ tgtA a,
      (∀ e : Section34EdgeIndex 𝒦 𝒦', y ∉ section34SplitDiskImage src f₁ e) →
      ∀ U ∈ 𝓝 y,
        (∃ z ∈ U, z ∈ frontier (section34VertexBallImage src f₁ a.1.2) ∧ z ∈ R ∧
          z ∉ tgtD a.1.1) ∧
        ∃ z ∈ U, z ∈ frontier (section34VertexBallImage src f₁ a.1.2) ∧ z ∉ R)
    (h7 : ∀ w : Section34VertexIndex 𝒦 𝒦', ¬ Section34Incident w.1 t.1 →
      R ∩ section34VertexBallImage src f₁ w = ∅)
    {w : Section34VertexIndex 𝒦 𝒦'} {m : ℕ}
    {sK : Fin (m + 2) → Section34SimplexIndex 𝒦 3}
    {eK : Fin (m + 2) → Section34EdgeIndex 𝒦 𝒦'}
    (hsK : ∀ k, Section34Incident (sK k).1 t.1) (hwsK : ∀ k, Section34Incident w.1 (sK k).1)
    (hweK : ∀ k, w.1 ⊆ (eK k).1) (hsinj : Function.Injective sK)
    (heinj : Function.Injective eK)
    (hinc : ∀ k l, Section34Incident (eK l).1 (sK k).1 ↔ l = k ∨ l + 1 = k)
    (hscomp : ∀ s : Section34SimplexIndex 𝒦 3, Section34Incident s.1 t.1 →
      Section34Incident w.1 s.1 → ∃ k, s = sK k)
    (hecomp : ∀ e : Section34EdgeIndex 𝒦 𝒦', Section34Incident e.1 t.1 → w.1 ⊆ e.1 →
      ∃ k, e = eK k) :
    IsPLCellOn 2 (R ∩ section34VertexBallImage src f₁ w)
      ((⋃ k, tgtA ⟨(sK k, w), hwsK k⟩) ∪
        ⋃ k, R ∩ section34SplitDiskImage src f₁ (eK k)) ∧
    ∀ k, IsPLCellOn 1 (R ∩ section34SplitDiskImage src f₁ (eK k))
      ((tgtD (sK k) ∩ section34SplitDiskImage src f₁ (eK k)) ∪
        tgtD (sK (k + 1)) ∩ section34SplitDiskImage src f₁ (eK k)) := by
  have hcut := hdata.1
  have hf₁ := hdata.2.2.1.2.2.1
  have hw : Section34Incident w.1 t.1 := fun z hz =>
    convexHull_min (hsK 0) (convex_convexHull ℝ _) (hwsK 0 hz)
  have heKt : ∀ k, Section34Incident (eK k).1 t.1 := fun k z hz =>
    convexHull_min (hsK k) (convex_convexHull ℝ _) (((hinc k k).mpr (Or.inl rfl)) hz)
  have hVc : ∀ u, IsClosed (section34VertexBallImage src f₁ u) := fun u =>
    (hcut.isPLCellOn_vertexBallImage hf₁ u).isCompact.isClosed
  obtain ⟨-, -, -, hD4, hD5, -, hA7, -⟩ := id hdisk
  have hEsub : ∀ e : Section34EdgeIndex 𝒦 𝒦', w.1 ⊆ e.1 →
      section34SplitDiskImage src f₁ e ⊆ section34VertexBallImage src f₁ w :=
    fun e he => (hcut.splitDiskImage_subset_frontier hf₁ he).trans (hVc w).frontier_subset
  have hrV : ∀ k, tgtA ⟨(sK k, w), hwsK k⟩ =
      tgtD (sK k) ∩ section34VertexBallImage src f₁ w := fun k =>
    (hdisk.faceDisk_inter_vertexBall_eq ⟨(sK k, w), hwsK k⟩).symm
  have hrD : ∀ k, tgtA ⟨(sK k, w), hwsK k⟩ ⊆ tgtD (sK k) := fun k z hz => ((hrV k).subset hz).1
  choose p q hA hp hq using
    hdisk.exists_faceArc_endpoints hdata hsK hwsK hweK heinj hinc hecomp
  have hmarkb : ∀ k l, ∀ x, tgtD (sK k) ∩ section34SplitDiskImage src f₁ (eK l) = {x} →
      x ∈ section34SplitDiskImage srcBd f₁ (eK l) := by
    intro k l x hx
    exact (hdisk.faceDisk_inter_splitDisk_subset hdata (sK k) (eK l)
      (hx.symm.subset (mem_singleton x))).2
  have hrB : ∀ k, tgtA ⟨(sK k, w), hwsK k⟩ ⊆
      frontier (section34VertexBallImage src f₁ w) := by
    intro k z hz
    have hz' : z ∈ tgtDBd (sK k) ∩ section34VertexBallImage src f₁ w :=
      (hA7 ⟨(sK k, w), hwsK k⟩).symm.subset hz
    exact ⟨subset_closure hz'.2, fun hzi =>
      (hD4 (sK k) hz'.1).2 (interior_mono (subset_iUnion _ w) hzi)⟩
  have hout : ∀ k, tgtA ⟨(sK k, w), hwsK k⟩ ∩ section34SplitDiskImage src f₁ (eK k) =
      {p k} := fun k => by
    rw [hrV k, inter_assoc, inter_eq_right.mpr (hEsub _ (hweK k)), hp k]
  have hin : ∀ k, tgtA ⟨(sK (k + 1), w), hwsK (k + 1)⟩ ∩
      section34SplitDiskImage src f₁ (eK k) = {q (k + 1)} := fun k => by
    rw [hrV (k + 1), inter_assoc, inter_eq_right.mpr (hEsub _ (hweK k)), hq (k + 1) k rfl]
  have hfar : ∀ k l, l ≠ k → l + 1 ≠ k →
      tgtA ⟨(sK k, w), hwsK k⟩ ∩ section34SplitDiskImage src f₁ (eK l) = ∅ := by
    intro k l hlk hlk'
    rw [hrV k, inter_assoc, inter_eq_right.mpr (hEsub _ (hweK l)),
      hdisk.faceDisk_inter_splitDisk_eq_empty hdata
        (fun h => ((hinc k l).mp h).elim hlk hlk')]
  obtain ⟨c, hc, -, hVchart, -⟩ := hdata.exists_chart_tetrahedron t
  obtain ⟨X, Xb, Y, Yb, hX, hY, hXY, hXYi, hHk, hXb, hYb, hI⟩ :=
    (hcut.isPLCellOn_vertexBallImage hf₁ w).exists_split_of_runs_in_chart
      (fun k => hcut.isPLCellOn_splitDiskImage hf₁ (eK k))
      (fun k => hcut.splitDiskImage_subset_frontier hf₁ (hweK k))
      (fun k l hkl => hcut.disjoint_splitDiskImage hf₁.injOn (heinj.ne hkl)) hA hrB
      (fun k l hkl => (hD5 _ _ (hsinj.ne hkl)).mono (hrD k) (hrD l)) hout hin hfar
      (fun k => hmarkb k k _ (hp k)) (fun k => hmarkb (k + 1) k _ (hq (k + 1) k rfl))
      hc (hVchart w hw)
  have hkey : ∃ A Ab : Set M₂, IsPLCellOn 2 A Ab ∧
      Ab = (⋃ k, tgtA ⟨(sK k, w), hwsK k⟩) ∪
        ⋃ k, A ∩ section34SplitDiskImage src f₁ (eK k) ∧
      R ∩ section34VertexBallImage src f₁ w = A ∧
      (∀ k, R ∩ section34SplitDiskImage src f₁ (eK k) =
        A ∩ section34SplitDiskImage src f₁ (eK k)) ∧
      ∀ k, IsPLCellOn 1 (A ∩ section34SplitDiskImage src f₁ (eK k))
        {p k, q (k + 1)} := by
    rcases hdata.residual_sides hdisk hR hDR hfr hint hio h7 hsK hwsK hsinj hscomp hecomp
      hX hY hXY hXb hYb with ⟨hXR, hYR⟩ | ⟨hYR, hXR⟩
    · obtain ⟨hRV, hRE⟩ := hdata.residual_inter_vertexBallImage_eq_of_sides hdisk hR hfr
        hint h7 hw hwsK hweK heKt hscomp hX hY hXY hXYi hHk hYb hXR hYR
      exact ⟨X, Xb, hX, hXb, hRV, hRE, fun k => (hI k).1⟩
    · have hYX : Y ∪ X ∪ (⋃ k, section34SplitDiskImage src f₁ (eK k)) =
          frontier (section34VertexBallImage src f₁ w) := by
        rw [union_comm Y X]
        exact hXY
      have hYXi : Y ∩ X = ⋃ k, tgtA ⟨(sK k, w), hwsK k⟩ := by
        rw [inter_comm]
        exact hXYi
      have hHk' : ∀ k, Y ∩ section34SplitDiskImage src f₁ (eK k) ∪
          X ∩ section34SplitDiskImage src f₁ (eK k) =
            section34SplitDiskImage srcBd f₁ (eK k) := fun k => by
        rw [union_comm]
        exact hHk k
      obtain ⟨hRV, hRE⟩ := hdata.residual_inter_vertexBallImage_eq_of_sides hdisk hR hfr
        hint h7 hw hwsK hweK heKt hscomp hY hX hYX hYXi hHk' hXb hYR hXR
      exact ⟨Y, Yb, hY, hYb, hRV, hRE, fun k => (hI k).2⟩
  obtain ⟨A, Ab, hA, hAb, hRV, hRE, hI⟩ := hkey
  constructor
  · rw [hRV]
    have hb : Ab = (⋃ k, tgtA ⟨(sK k, w), hwsK k⟩) ∪
        ⋃ k, R ∩ section34SplitDiskImage src f₁ (eK k) := by
      rw [hAb]
      congr 1
      exact iUnion_congr fun k => (hRE k).symm
    exact hb ▸ hA
  · intro k
    rw [hRE k, hp k, hq (k + 1) k rfl, singleton_union]
    exact hI k

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualPatch.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualPatchCells.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U : Set M₁} {h : M₁ → M₂} {η : M₁ → ℝ}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {H : Finset Ea → Set M₂} {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea} {f₁ : M₁ → M₂}
  {fbl fblBd tgtD tgtDBd : Section34SimplexIndex 𝒦 3 → Set M₂}
  {tgtA tgtABd : Section34ArcIndex 𝒦 𝒦' → Set M₂}
  {tgtP : Section34MarkIndex 𝒦 𝒦' → Set M₂}

theorem Section34NormalPlus.isPLCellOn_residualPatch_boundary
    (hdata : Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁
      (section34VertexBallImage src f₁) (section34VertexBallImage srcBd f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hdisk : Section34FaceDiskFamily 𝒦 𝒦' (section34VertexBallImage src f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {t : Section34SimplexIndex 𝒦 4} {R : Set M₂} (hR : IsPLCellOn 3 R (frontier R))
    (hDR : ∀ s : Section34SimplexIndex 𝒦 3, Section34Incident s.1 t.1 →
      tgtD s ⊆ frontier R)
    (hfr : frontier R ⊆ (⋃ (w : Section34VertexIndex 𝒦 𝒦') (_ : Section34Incident w.1 t.1),
        section34VertexBallImage src f₁ w) ∪
      ⋃ (s : Section34SimplexIndex 𝒦 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : Disjoint (interior R) (⋃ (w : Section34VertexIndex 𝒦 𝒦')
      (_ : Section34Incident w.1 t.1), section34VertexBallImage src f₁ w))
    (hio : ∀ a : Section34ArcIndex 𝒦 𝒦', Section34Incident a.1.1.1 t.1 → ∀ y ∈ tgtA a,
      (∀ e : Section34EdgeIndex 𝒦 𝒦', y ∉ section34SplitDiskImage src f₁ e) →
      ∀ U ∈ 𝓝 y,
        (∃ z ∈ U, z ∈ frontier (section34VertexBallImage src f₁ a.1.2) ∧ z ∈ R ∧
          z ∉ tgtD a.1.1) ∧
        ∃ z ∈ U, z ∈ frontier (section34VertexBallImage src f₁ a.1.2) ∧ z ∉ R)
    (h7 : ∀ w : Section34VertexIndex 𝒦 𝒦', ¬ Section34Incident w.1 t.1 →
      R ∩ section34VertexBallImage src f₁ w = ∅)
    {w : Section34VertexIndex 𝒦 𝒦'} (hw : Section34Incident w.1 t.1) :
    IsPLCellOn 2 (R ∩ section34VertexBallImage src f₁ w)
      ((⋃ (a : Section34ArcIndex 𝒦 𝒦')
          (_ : a.1.2 = w ∧ Section34Incident a.1.1.1 t.1), tgtA a) ∪
        ⋃ (i : Section34EdgeArcIndex 𝒦 𝒦') (_ : i.1.1 = t ∧ w.1 ⊆ i.1.2.1),
          R ∩ section34SplitDiskImage src f₁ i.1.2) := by
  have hcut := hdata.1
  obtain ⟨m, sK, eK, hsK, hwsK, hweK, hsinj, heinj, hinc, hscomp, hecomp⟩ :=
    hcut.exists_patchEnum t hw
  obtain ⟨hcell, -⟩ := hdata.isPLCellOn_residualPatch hdisk hR hDR hfr hint hio h7 hsK hwsK
    hweK hsinj heinj hinc hscomp hecomp
  have heKt : ∀ k, Section34Incident (eK k).1 t.1 := fun k z hz =>
    convexHull_min (hsK k) (convex_convexHull ℝ _) (((hinc k k).mpr (Or.inl rfl)) hz)
  convert hcell using 1
  congr 1
  · symm
    ext y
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
  · symm
    ext y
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

theorem Section34NormalPlus.isPLCellOn_residualEdgeArc
    (hdata : Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁
      (section34VertexBallImage src f₁) (section34VertexBallImage srcBd f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hdisk : Section34FaceDiskFamily 𝒦 𝒦' (section34VertexBallImage src f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {t : Section34SimplexIndex 𝒦 4} {R : Set M₂} (hR : IsPLCellOn 3 R (frontier R))
    (hDR : ∀ s : Section34SimplexIndex 𝒦 3, Section34Incident s.1 t.1 →
      tgtD s ⊆ frontier R)
    (hfr : frontier R ⊆ (⋃ (w : Section34VertexIndex 𝒦 𝒦') (_ : Section34Incident w.1 t.1),
        section34VertexBallImage src f₁ w) ∪
      ⋃ (s : Section34SimplexIndex 𝒦 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : Disjoint (interior R) (⋃ (w : Section34VertexIndex 𝒦 𝒦')
      (_ : Section34Incident w.1 t.1), section34VertexBallImage src f₁ w))
    (hio : ∀ a : Section34ArcIndex 𝒦 𝒦', Section34Incident a.1.1.1 t.1 → ∀ y ∈ tgtA a,
      (∀ e : Section34EdgeIndex 𝒦 𝒦', y ∉ section34SplitDiskImage src f₁ e) →
      ∀ U ∈ 𝓝 y,
        (∃ z ∈ U, z ∈ frontier (section34VertexBallImage src f₁ a.1.2) ∧ z ∈ R ∧
          z ∉ tgtD a.1.1) ∧
        ∃ z ∈ U, z ∈ frontier (section34VertexBallImage src f₁ a.1.2) ∧ z ∉ R)
    (h7 : ∀ w : Section34VertexIndex 𝒦 𝒦', ¬ Section34Incident w.1 t.1 →
      R ∩ section34VertexBallImage src f₁ w = ∅)
    {e : Section34EdgeIndex 𝒦 𝒦'} (he : Section34Incident e.1 t.1) :
    IsPLCellOn 1 (R ∩ section34SplitDiskImage src f₁ e)
      (⋃ (p : Section34MarkIndex 𝒦 𝒦')
        (_ : p.1.2 = e ∧ Section34Incident p.1.1.1 t.1), tgtP p) := by
  have hcut := hdata.1
  have hf₁ := hdata.2.2.1.2.2.1
  obtain ⟨w, w', -, hew, -⟩ := hcut.splitDiskImage_eq_inter hf₁.injOn e
  have hwe : w.1 ⊆ e.1 := by
    have h : (w.1 : Set Ea) ⊆ e.1 := by
      rw [hew]
      exact subset_union_left
    exact Finset.coe_subset.mp h
  have hw : Section34Incident w.1 t.1 := fun z hz => he (hwe hz)
  obtain ⟨m, sK, eK, hsK, hwsK, hweK, hsinj, heinj, hinc, hscomp, hecomp⟩ :=
    hcut.exists_patchEnum t hw
  obtain ⟨-, hI⟩ := hdata.isPLCellOn_residualPatch hdisk hR hDR hfr hint hio h7 hsK hwsK
    hweK hsinj heinj hinc hscomp hecomp
  obtain ⟨k, rfl⟩ := hecomp e he hwe
  have hmark := hdisk.faceDisk_inter_splitDisk_eq hdata
  have hbd : (tgtD (sK k) ∩ section34SplitDiskImage src f₁ (eK k)) ∪
      tgtD (sK (k + 1)) ∩ section34SplitDiskImage src f₁ (eK k) =
      ⋃ (p : Section34MarkIndex 𝒦 𝒦')
        (_ : p.1.2 = eK k ∧ Section34Incident p.1.1.1 t.1), tgtP p := by
    apply Subset.antisymm
    · rintro y (hy | hy)
      · exact mem_iUnion₂.mpr
          ⟨⟨(sK k, eK k), (hinc k k).mpr (Or.inl rfl)⟩, ⟨rfl, hsK k⟩, (hmark _).subset hy⟩
      · exact mem_iUnion₂.mpr
          ⟨⟨(sK (k + 1), eK k), (hinc (k + 1) k).mpr (Or.inr rfl)⟩,
            ⟨rfl, hsK (k + 1)⟩, (hmark _).subset hy⟩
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
      · rw [← h] at hy
        exact Or.inl hy
      · rw [← h] at hy
        exact Or.inr hy
  exact hbd ▸ hI k

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualPatchCells.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualUnion.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U : Set M₁} {h : M₁ → M₂} {η : M₁ → ℝ}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {H : Finset Ea → Set M₂} {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea} {f₁ : M₁ → M₂}
  {fbl fblBd tgtD tgtDBd : Section34SimplexIndex 𝒦 3 → Set M₂}
  {tgtA tgtABd : Section34ArcIndex 𝒦 𝒦' → Set M₂}
  {tgtP : Section34MarkIndex 𝒦 𝒦' → Set M₂}

theorem Section34NormalPlus.isPLCellOn_residual_union_vertexBallImage
    (hdata : Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁
      (section34VertexBallImage src f₁) (section34VertexBallImage srcBd f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hdisk : Section34FaceDiskFamily 𝒦 𝒦' (section34VertexBallImage src f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {t : Section34SimplexIndex 𝒦 4} {R : Set M₂} (hR : IsPLCellOn 3 R (frontier R))
    (hRH : R ⊆ H t.1)
    (hDR : ∀ s : Section34SimplexIndex 𝒦 3, Section34Incident s.1 t.1 →
      tgtD s ⊆ frontier R)
    (hfr : frontier R ⊆ (⋃ (w : Section34VertexIndex 𝒦 𝒦') (_ : Section34Incident w.1 t.1),
        section34VertexBallImage src f₁ w) ∪
      ⋃ (s : Section34SimplexIndex 𝒦 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : Disjoint (interior R) (⋃ (w : Section34VertexIndex 𝒦 𝒦')
      (_ : Section34Incident w.1 t.1), section34VertexBallImage src f₁ w))
    (hio : ∀ a : Section34ArcIndex 𝒦 𝒦', Section34Incident a.1.1.1 t.1 → ∀ y ∈ tgtA a,
      (∀ e : Section34EdgeIndex 𝒦 𝒦', y ∉ section34SplitDiskImage src f₁ e) →
      ∀ U ∈ 𝓝 y,
        (∃ z ∈ U, z ∈ frontier (section34VertexBallImage src f₁ a.1.2) ∧ z ∈ R ∧
          z ∉ tgtD a.1.1) ∧
        ∃ z ∈ U, z ∈ frontier (section34VertexBallImage src f₁ a.1.2) ∧ z ∉ R)
    (h7 : ∀ w : Section34VertexIndex 𝒦 𝒦', ¬ Section34Incident w.1 t.1 →
      R ∩ section34VertexBallImage src f₁ w = ∅)
    {w : Section34VertexIndex 𝒦 𝒦'} (hw : Section34Incident w.1 t.1) :
    IsPLCellOn 3 (R ∪ section34VertexBallImage src f₁ w)
      (frontier (R ∪ section34VertexBallImage src f₁ w)) := by
  have hcut := hdata.1
  have hf₁ := hdata.2.2.1.2.2.1
  obtain ⟨c, hc, hHc, hVc, -⟩ := hdata.exists_chart_tetrahedron t
  have hP := hdata.isPLCellOn_residualPatch_boundary hdisk hR hDR hfr hint hio h7 hw
  exact hR.union_of_inter_eq_of_subset_frontier_in_chart
    (hcut.isPLCellOn_vertexBallImage hf₁ w) hP rfl
    (hR.inter_subset_frontier_of_disjoint_interior_left
      (hint.mono_right (subset_iUnion₂_of_subset w hw subset_rfl)))
    hc (hRH.trans hHc) (hVc w hw)

theorem Section34NormalPlus.isPLCellOn_residual_union_vertexBallImage_pair
    (hdata : Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁
      (section34VertexBallImage src f₁) (section34VertexBallImage srcBd f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hdisk : Section34FaceDiskFamily 𝒦 𝒦' (section34VertexBallImage src f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {t : Section34SimplexIndex 𝒦 4} {R : Set M₂} (hR : IsPLCellOn 3 R (frontier R))
    (hRH : R ⊆ H t.1)
    (hDR : ∀ s : Section34SimplexIndex 𝒦 3, Section34Incident s.1 t.1 →
      tgtD s ⊆ frontier R)
    (hfr : frontier R ⊆ (⋃ (w : Section34VertexIndex 𝒦 𝒦') (_ : Section34Incident w.1 t.1),
        section34VertexBallImage src f₁ w) ∪
      ⋃ (s : Section34SimplexIndex 𝒦 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : Disjoint (interior R) (⋃ (w : Section34VertexIndex 𝒦 𝒦')
      (_ : Section34Incident w.1 t.1), section34VertexBallImage src f₁ w))
    (hio : ∀ a : Section34ArcIndex 𝒦 𝒦', Section34Incident a.1.1.1 t.1 → ∀ y ∈ tgtA a,
      (∀ e : Section34EdgeIndex 𝒦 𝒦', y ∉ section34SplitDiskImage src f₁ e) →
      ∀ U ∈ 𝓝 y,
        (∃ z ∈ U, z ∈ frontier (section34VertexBallImage src f₁ a.1.2) ∧ z ∈ R ∧
          z ∉ tgtD a.1.1) ∧
        ∃ z ∈ U, z ∈ frontier (section34VertexBallImage src f₁ a.1.2) ∧ z ∉ R)
    (h7 : ∀ w : Section34VertexIndex 𝒦 𝒦', ¬ Section34Incident w.1 t.1 →
      R ∩ section34VertexBallImage src f₁ w = ∅)
    {e : Section34EdgeIndex 𝒦 𝒦'} (he : Section34Incident e.1 t.1)
    {w w' : Section34VertexIndex 𝒦 𝒦'} (hww' : w ≠ w') (hwe : w.1 ⊆ e.1)
    (hw'e : w'.1 ⊆ e.1) :
    IsPLCellOn 3 (R ∪ (section34VertexBallImage src f₁ w ∪
      section34VertexBallImage src f₁ w'))
      (frontier (R ∪ (section34VertexBallImage src f₁ w ∪
        section34VertexBallImage src f₁ w'))) := by
  have hcut := hdata.1
  have hf₁ := hdata.2.2.1.2.2.1
  have hw : Section34Incident w.1 t.1 := fun z hz => he (hwe hz)
  have hw' : Section34Incident w'.1 t.1 := fun z hz => he (hw'e hz)
  have hB1 := hdata.isPLCellOn_residual_union_vertexBallImage hdisk hR hRH hDR hfr hint hio h7 hw
  have hP := hdata.isPLCellOn_residualPatch_boundary hdisk hR hDR hfr hint hio h7 hw'
  have hI := hdata.isPLCellOn_residualEdgeArc hdisk hR hDR hfr hint hio h7 he
  have hE := hcut.isPLCellOn_splitDiskImage hf₁ e
  obtain ⟨c, hc, hHc, hVc, -⟩ := hdata.exists_chart_tetrahedron t
  have hinter := hcut.vertexBallImage_inter_eq_splitDiskImage hf₁ hww' hwe hw'e
  have hEw' : section34SplitDiskImage src f₁ e ⊆
      section34VertexBallImage src f₁ w' := by
    rw [← hinter]
    exact inter_subset_right
  have hPE : R ∩ section34VertexBallImage src f₁ w' ∩
      section34SplitDiskImage src f₁ e = R ∩ section34SplitDiskImage src f₁ e := by
    rw [inter_assoc, inter_eq_right.mpr hEw']
  have hIq' : R ∩ section34SplitDiskImage src f₁ e ⊆
      (⋃ (a : Section34ArcIndex 𝒦 𝒦')
        (_ : a.1.2 = w' ∧ Section34Incident a.1.1.1 t.1), tgtA a) ∪
      ⋃ (i : Section34EdgeArcIndex 𝒦 𝒦') (_ : i.1.1 = t ∧ w'.1 ⊆ i.1.2.1),
        R ∩ section34SplitDiskImage src f₁ i.1.2 := by
    intro z hz
    exact Or.inr (mem_iUnion₂.mpr ⟨⟨(t, e), he⟩, ⟨rfl, hw'e⟩, hz⟩)
  have hIE := hdata.residual_inter_splitDiskImage_subset hR hint h7 e
  have hD := hP.union_of_inter_eq_arc_in_chart hE hI hPE hIq' hIE hc
    (inter_subset_right.trans (hVc w' hw')) (hEw'.trans (hVc w' hw'))
  have hmeet : (R ∪ section34VertexBallImage src f₁ w) ∩
      section34VertexBallImage src f₁ w' =
      R ∩ section34VertexBallImage src f₁ w' ∪ section34SplitDiskImage src f₁ e := by
    rw [union_inter_distrib_right, hinter]
  have hsubfr : R ∩ section34VertexBallImage src f₁ w' ∪
      section34SplitDiskImage src f₁ e ⊆
        frontier (section34VertexBallImage src f₁ w') :=
    union_subset (hR.inter_subset_frontier_of_disjoint_interior_left
      (hint.mono_right (subset_iUnion₂_of_subset w' hw' subset_rfl)))
      (hcut.splitDiskImage_subset_frontier hf₁ hw'e)
  have h := hB1.union_of_inter_eq_of_subset_frontier_in_chart
    (hcut.isPLCellOn_vertexBallImage hf₁ w') hD hmeet hsubfr
    hc (union_subset (hRH.trans hHc) (hVc w hw)) (hVc w' hw')
  rwa [union_assoc] at h

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualUnion.lean ======
