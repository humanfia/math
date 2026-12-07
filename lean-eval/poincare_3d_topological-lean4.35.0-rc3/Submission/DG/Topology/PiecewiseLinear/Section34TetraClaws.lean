-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34TetraPaths.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34TetraClaws.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34TetraSkeleton

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34TetraPaths.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M}

open Classical in
theorem Section34CutFrame.exists_vertexIndex_path
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) {u v : Ea} (huv : u ≠ v)
    (huvK : ({u, v} : Finset Ea) ∈ 𝒦.complex.faces) :
    ∃ (n : ℕ) (w : ℕ → Section34VertexIndex 𝒦 𝒦')
      (e : ℕ → Section34EdgeIndex 𝒦 𝒦'),
      0 < n ∧ (w 0).1 = {u} ∧ (w n).1 = {v} ∧
      (∀ i ≤ n, ∃ p ∈ segment ℝ u v, (w i).1 = {p} ∧ (0 < i → i < n → p ≠ u ∧ p ≠ v)) ∧
      (∀ i < n, (e i).1 = (w i).1 ∪ (w (i + 1)).1) ∧
      (∀ i ≤ n, ∀ j ≤ n, w i = w j → i = j) ∧
      (∀ w' : Section34VertexIndex 𝒦 𝒦', (∃ p ∈ segment ℝ u v, w'.1 = {p}) →
        ∃ i ≤ n, w' = w i) ∧
      ∀ i ≤ n, ∀ j ≤ n, i + 1 < j → ∀ e' : Section34EdgeIndex 𝒦 𝒦',
        (w i).1 ⊆ e'.1 → (w j).1 ⊆ e'.1 → False := by
  classical
  obtain ⟨-, hsub, hmap, -⟩ := id hcut
  obtain ⟨n, c, hn, hc0, hcn, hmono, hvert, hedge, hsurj, hK'edge⟩ :=
    𝒦.exists_path_of_edge 𝒦' hsub huv huvK
  set L := AffineMap.lineMap (k := ℝ) u v
  have hLinj : Function.Injective L := AffineMap.lineMap_injective ℝ huv
  have hseg : segment ℝ u v = L '' Icc 0 1 := segment_eq_image_lineMap ℝ u v
  have hcIcc : ∀ i ≤ n, c i ∈ Icc (0 : ℝ) 1 := by
    intro i hi
    have h0 := hmono.monotoneOn (show 0 ∈ Iic n from Nat.zero_le n) (show i ∈ Iic n from hi)
      (Nat.zero_le i)
    have h1 := hmono.monotoneOn (show i ∈ Iic n from hi)
      (show n ∈ Iic n from Set.mem_Iic.mpr le_rfl) hi
    rw [hc0] at h0
    rw [hcn] at h1
    exact ⟨h0, h1⟩
  have hpt : ∀ i ≤ n, L (c i) ∈ segment ℝ u v := fun i hi => hseg ▸ ⟨c i, hcIcc i hi, rfl⟩
  have hgraph : ∀ {p}, p ∈ segment ℝ u v → 𝒦.map p ∈ graphSkeletonSpace 𝒦 :=
    fun hp => map_mem_graphSkeletonSpace_of_mem_segment huvK hp
  have hw : ∀ i ≤ n, ∃ w' : Section34VertexIndex 𝒦 𝒦', w'.1 = {L (c i)} := fun i hi =>
    exists_section34VertexIndex_eq_singleton hmap (hvert i hi) (hgraph (hpt i hi))
  set w : ℕ → Section34VertexIndex 𝒦 𝒦' := fun i =>
    if h : i ≤ n then Classical.choose (hw i h) else Classical.choose (hw 0 (Nat.zero_le n))
  have hwspec : ∀ i ≤ n, (w i).1 = {L (c i)} := fun i hi => by
    change (if h : i ≤ n then Classical.choose (hw i h)
      else Classical.choose (hw 0 (Nat.zero_le n))).1 = _
    rw [dite_eq_left hi]
    exact Classical.choose_spec (hw i hi)
  have hinj : ∀ i ≤ n, ∀ j ≤ n, c i = c j → i = j := fun i hi j hj h =>
    hmono.injOn (show i ∈ Iic n from hi) (show j ∈ Iic n from hj) h
  have hne : ∀ i < n, L (c i) ≠ L (c (i + 1)) := fun i hi h =>
    absurd (hinj i hi.le (i + 1) hi (hLinj h)) (by omega)
  have he : ∀ i < n, ∃ e' : Section34EdgeIndex 𝒦 𝒦', e'.1 = {L (c i), L (c (i + 1))} :=
    fun i hi => exists_section34EdgeIndex_eq_pair hmap (hne i hi) (hedge i hi)
      (fun z hz => hgraph ((convex_segment u v).segment_subset
        (hpt i hi.le) (hpt (i + 1) hi) hz))
  set e : ℕ → Section34EdgeIndex 𝒦 𝒦' := fun i =>
    if h : i < n then Classical.choose (he i h) else Classical.choose (he 0 hn)
  have hespec : ∀ i < n, (e i).1 = {L (c i), L (c (i + 1))} := fun i hi => by
    change (if h : i < n then Classical.choose (he i h) else Classical.choose (he 0 hn)).1 = _
    rw [dite_eq_left hi]
    exact Classical.choose_spec (he i hi)
  refine ⟨n, w, e, hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hwspec 0 (Nat.zero_le n), hc0, AffineMap.lineMap_apply_zero]
  · rw [hwspec n le_rfl, hcn, AffineMap.lineMap_apply_one]
  · intro i hi
    refine ⟨L (c i), hpt i hi, hwspec i hi, fun hi0 hin => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rw [← AffineMap.lineMap_apply_zero (k := ℝ) u v, ← hc0] at h
      exact absurd (hinj i hi 0 (Nat.zero_le n) (hLinj h)) (by omega)
    · rw [← AffineMap.lineMap_apply_one (k := ℝ) u v, ← hcn] at h
      exact absurd (hinj i hi n le_rfl (hLinj h)) (by omega)
  · intro i hi
    rw [hespec i hi, hwspec i hi.le, hwspec (i + 1) hi, Finset.insert_eq]
  · intro i hi j hj h
    have h' := congrArg Subtype.val h
    rw [hwspec i hi, hwspec j hj] at h'
    exact hinj i hi j hj (hLinj (Finset.singleton_injective h'))
  · rintro w' ⟨p, hp, hw'⟩
    rw [hseg] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    obtain ⟨i, hi, hct⟩ := hsurj t ht (hw' ▸ w'.2.1)
    exact ⟨i, hi, Subtype.ext (by rw [hw', hwspec i hi, hct])⟩
  · intro i hi j hj hij e' hie hje
    rw [hwspec i hi] at hie
    rw [hwspec j hj] at hje
    have hij' : L (c i) ≠ L (c j) := fun h => absurd (hinj i hi j hj (hLinj h)) (by omega)
    have hpair : ({L (c i), L (c j)} : Finset Ea) = e'.1 := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hie (Finset.mem_singleton_self _)
        · rw [Finset.mem_singleton.mp hz]
          exact hje (Finset.mem_singleton_self _)
      · rw [e'.2.2.1, Finset.card_pair hij']
    have hconv : convexHull ℝ (e'.1 : Set Ea) ⊆ segment ℝ u v := by
      rw [← hpair, Finset.coe_pair, convexHull_pair]
      exact (convex_segment u v).segment_subset (hpt i hi) (hpt j hj)
    obtain ⟨m, hm, hme⟩ := hK'edge e'.1 e'.2.1 hconv e'.2.2.1
    rw [← hpair] at hme
    have hmem : L (c i) ∈ ({L (c m), L (c (m + 1))} : Finset Ea) :=
      hme ▸ Finset.mem_insert_self _ _
    have hmem' : L (c j) ∈ ({L (c m), L (c (m + 1))} : Finset Ea) :=
      hme ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hmem with h1 | h1 <;>
      rcases Finset.mem_insert.mp hmem' with h2 | h2
    · exact hij' (h1.trans h2.symm)
    · have e1 := hinj i hi m hm.le (hLinj h1)
      have e2 := hinj j hj (m + 1) hm (hLinj (Finset.mem_singleton.mp h2))
      omega
    · have e1 := hinj i hi (m + 1) hm (hLinj (Finset.mem_singleton.mp h1))
      have e2 := hinj j hj m hm.le (hLinj h2)
      omega
    · exact hij' ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)

open Classical in
theorem Section34CutFrame.exists_edgeIndex_mem_subset_segment
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) {u v : Ea} (huv : u ≠ v)
    (huvK : ({u, v} : Finset Ea) ∈ 𝒦.complex.faces) :
    ∃ e : Section34EdgeIndex 𝒦 𝒦', u ∈ e.1 ∧
      convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ u v ∧
      ∀ e' : Section34EdgeIndex 𝒦 𝒦', u ∈ e'.1 →
        convexHull ℝ (e'.1 : Set Ea) ⊆ segment ℝ u v → e' = e := by
  classical
  obtain ⟨-, hsub, hmap, -⟩ := id hcut
  obtain ⟨n, c, hn, hc0, hcn, hmono, -, hedge, -, hsurj⟩ :=
    𝒦.exists_path_of_edge 𝒦' hsub huv huvK
  let L := AffineMap.lineMap (k := ℝ) u v
  have hLinj : Function.Injective L := AffineMap.lineMap_injective ℝ huv
  have hinj : ∀ i ≤ n, ∀ j ≤ n, c i = c j → i = j := fun i hi j hj hij =>
    hmono.injOn (show i ∈ Iic n from hi) (show j ∈ Iic n from hj) hij
  have hcIcc : ∀ i ≤ n, c i ∈ Icc (0 : ℝ) 1 := by
    intro i hi
    have h0 := hmono.monotoneOn (show 0 ∈ Iic n from Nat.zero_le n)
      (show i ∈ Iic n from hi) (Nat.zero_le i)
    have h1 := hmono.monotoneOn (show i ∈ Iic n from hi)
      (show n ∈ Iic n from Set.mem_Iic.mpr le_rfl) hi
    exact ⟨hc0 ▸ h0, hcn ▸ h1⟩
  have hpt : ∀ i ≤ n, L (c i) ∈ segment ℝ u v := fun i hi =>
    (segment_eq_image_lineMap ℝ u v).symm ▸ ⟨c i, hcIcc i hi, rfl⟩
  have hne : L (c 0) ≠ L (c 1) := fun h =>
    absurd (hinj 0 (Nat.zero_le n) 1 hn (hLinj h)) (by omega)
  have heconv : convexHull ℝ ({L (c 0), L (c 1)} : Set Ea) ⊆ segment ℝ u v := by
    rw [convexHull_pair]
    exact (convex_segment u v).segment_subset (hpt 0 (Nat.zero_le n)) (hpt 1 hn)
  obtain ⟨e, he⟩ := exists_section34EdgeIndex_eq_pair hmap hne (hedge 0 hn)
    (fun z hz => map_mem_graphSkeletonSpace_of_mem_segment huvK
      ((convex_segment u v).segment_subset (hpt 0 (Nat.zero_le n)) (hpt 1 hn) hz))
  have hL0 : L (c 0) = u := by rw [hc0]; exact AffineMap.lineMap_apply_zero u v
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [he, hL0]
    exact Finset.mem_insert_self _ _
  · rw [he, Finset.coe_pair]
    exact heconv
  · intro e' hue' he'
    obtain ⟨i, hi, hei⟩ := hsurj e'.1 e'.2.1 he' e'.2.2.1
    have hu := hue'
    rw [hei] at hu
    change u ∈ ({L (c i), L (c (i + 1))} : Finset Ea) at hu
    rw [← hL0] at hu
    have hi0 : i = 0 := by
      rcases Finset.mem_insert.mp hu with h | h
      · exact (hinj 0 (Nat.zero_le n) i hi.le (hLinj h)).symm
      · have hbad := hinj 0 (Nat.zero_le n) (i + 1) hi
          (hLinj (Finset.mem_singleton.mp h))
        omega
    exact Subtype.ext (by rw [hei, hi0, he])

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34TetraPaths.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34TetraClaws.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]

namespace SimplicialComplex

variable {K : Geometry.SimplicialComplex ℝ Ea}

open Classical in
theorem segment_inter_segment_subset {x y u v : Ea}
    (hxy : ({x, y} : Finset Ea) ∈ K.faces) (huv : ({u, v} : Finset Ea) ∈ K.faces) :
    segment ℝ x y ∩ segment ℝ u v ⊆ convexHull ℝ (({x, y} : Set Ea) ∩ {u, v}) := by
  have h := K.inter_subset_convexHull hxy huv
  rwa [Finset.coe_pair, Finset.coe_pair, convexHull_pair, convexHull_pair] at h

open Classical in
theorem segment_inter_segment_subset_singleton {t : Finset Ea} (ht : t ∈ K.faces)
    {a b c : Ea} (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t) (hbc : b ≠ c) :
    segment ℝ a b ∩ segment ℝ a c ⊆ {a} := by
  have hface : ∀ {u v : Ea}, u ∈ t → v ∈ t → ({u, v} : Finset Ea) ∈ K.faces := fun hu hv =>
    K.down_closed ht (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv))
      (Finset.insert_nonempty _ _)
  intro z hz
  have h := segment_inter_segment_subset (hface ha hb) (hface ha hc) hz
  have hset : ({a, b} : Set Ea) ∩ {a, c} ⊆ {a} := by
    rintro u ⟨hu1, hu2⟩
    rcases hu1 with hu1 | hu1
    · rw [hu1]
      exact mem_singleton _
    · rw [mem_singleton_iff.mp hu1] at hu2 ⊢
      rcases hu2 with h' | h'
      · rw [h']
        exact mem_singleton _
      · exact absurd (mem_singleton_iff.mp h') hbc
  have h' := convexHull_mono hset h
  rwa [convexHull_singleton] at h'

open Classical in
theorem disjoint_segment_segment {t : Finset Ea} (ht : t ∈ K.faces)
    {a b c d : Ea} (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t) (hd : d ∈ t) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) : Disjoint (segment ℝ a b) (segment ℝ c d) := by
  have hface : ∀ {u v : Ea}, u ∈ t → v ∈ t → ({u, v} : Finset Ea) ∈ K.faces := fun hu hv =>
    K.down_closed ht (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv))
      (Finset.insert_nonempty _ _)
  refine Set.disjoint_left.mpr fun z hz hz' => ?_
  have h := segment_inter_segment_subset (hface ha hb) (hface hc hd) ⟨hz, hz'⟩
  have hset : ({a, b} : Set Ea) ∩ {c, d} = ∅ := by
    refine eq_empty_of_forall_notMem fun u hu => ?_
    rcases hu.1 with hu1 | hu1 <;> rcases hu.2 with hu2 | hu2
    · exact hac (hu1.symm.trans hu2)
    · exact had (hu1.symm.trans (mem_singleton_iff.mp hu2))
    · exact hbc ((mem_singleton_iff.mp hu1).symm.trans hu2)
    · exact hbd ((mem_singleton_iff.mp hu1).symm.trans (mem_singleton_iff.mp hu2))
  rw [hset, convexHull_empty] at h
  exact h

open Classical in
theorem mem_claw_or_mem_claw_of_mem_segment {t : Finset Ea} {a b c d : Ea}
    (htabcd : t = {a, b, c, d}) {x y p : Ea} (hx : x ∈ t) (hy : y ∈ t)
    (hp : p ∈ segment ℝ x y) :
    (p ∈ segment ℝ a b ∨ (p ∈ segment ℝ a c ∧ p ≠ c) ∨ (p ∈ segment ℝ b d ∧ p ≠ d)) ∨
      (p ∈ segment ℝ d c ∨ (p ∈ segment ℝ d a ∧ p ≠ a) ∨ (p ∈ segment ℝ c b ∧ p ≠ b)) := by
  have hab : p ∈ segment ℝ a b → (p ∈ segment ℝ a b ∨ (p ∈ segment ℝ a c ∧ p ≠ c) ∨
      (p ∈ segment ℝ b d ∧ p ≠ d)) ∨
      (p ∈ segment ℝ d c ∨ (p ∈ segment ℝ d a ∧ p ≠ a) ∨ (p ∈ segment ℝ c b ∧ p ≠ b)) := fun h =>
    Or.inl (Or.inl h)
  have hdc : p ∈ segment ℝ d c → (p ∈ segment ℝ a b ∨ (p ∈ segment ℝ a c ∧ p ≠ c) ∨
      (p ∈ segment ℝ b d ∧ p ≠ d)) ∨
      (p ∈ segment ℝ d c ∨ (p ∈ segment ℝ d a ∧ p ≠ a) ∨ (p ∈ segment ℝ c b ∧ p ≠ b)) := fun h =>
    Or.inr (Or.inl h)
  have hac : p ∈ segment ℝ a c → (p ∈ segment ℝ a b ∨ (p ∈ segment ℝ a c ∧ p ≠ c) ∨
      (p ∈ segment ℝ b d ∧ p ≠ d)) ∨
      (p ∈ segment ℝ d c ∨ (p ∈ segment ℝ d a ∧ p ≠ a) ∨ (p ∈ segment ℝ c b ∧ p ≠ b)) := by
    intro h
    by_cases hpc : p = c
    · exact Or.inr (Or.inl (hpc ▸ right_mem_segment ℝ d c))
    · exact Or.inl (Or.inr (Or.inl ⟨h, hpc⟩))
  have had : p ∈ segment ℝ d a → (p ∈ segment ℝ a b ∨ (p ∈ segment ℝ a c ∧ p ≠ c) ∨
      (p ∈ segment ℝ b d ∧ p ≠ d)) ∨
      (p ∈ segment ℝ d c ∨ (p ∈ segment ℝ d a ∧ p ≠ a) ∨ (p ∈ segment ℝ c b ∧ p ≠ b)) := by
    intro h
    by_cases hpa : p = a
    · exact Or.inl (Or.inl (hpa ▸ left_mem_segment ℝ a b))
    · exact Or.inr (Or.inr (Or.inl ⟨h, hpa⟩))
  have hcb : p ∈ segment ℝ c b → (p ∈ segment ℝ a b ∨ (p ∈ segment ℝ a c ∧ p ≠ c) ∨
      (p ∈ segment ℝ b d ∧ p ≠ d)) ∨
      (p ∈ segment ℝ d c ∨ (p ∈ segment ℝ d a ∧ p ≠ a) ∨ (p ∈ segment ℝ c b ∧ p ≠ b)) := by
    intro h
    by_cases hpb : p = b
    · exact Or.inl (Or.inl (hpb ▸ right_mem_segment ℝ a b))
    · exact Or.inr (Or.inr (Or.inr ⟨h, hpb⟩))
  have hbd : p ∈ segment ℝ b d → (p ∈ segment ℝ a b ∨ (p ∈ segment ℝ a c ∧ p ≠ c) ∨
      (p ∈ segment ℝ b d ∧ p ≠ d)) ∨
      (p ∈ segment ℝ d c ∨ (p ∈ segment ℝ d a ∧ p ≠ a) ∨ (p ∈ segment ℝ c b ∧ p ≠ b)) := by
    intro h
    by_cases hpd : p = d
    · exact Or.inr (Or.inl (hpd ▸ left_mem_segment ℝ d c))
    · exact Or.inl (Or.inr (Or.inr ⟨h, hpd⟩))
  rw [htabcd] at hx hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  have hsymm : ∀ u v : Ea, p ∈ segment ℝ u v → p ∈ segment ℝ v u := fun u v h => by
    rwa [segment_symm]
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  all_goals first
    | exact hab hp
    | exact hab (hsymm _ _ hp)
    | exact hdc hp
    | exact hdc (hsymm _ _ hp)
    | exact hac hp
    | exact hac (hsymm _ _ hp)
    | exact had hp
    | exact had (hsymm _ _ hp)
    | exact hcb hp
    | exact hcb (hsymm _ _ hp)
    | exact hbd hp
    | exact hbd (hsymm _ _ hp)
    | (rw [segment_same, mem_singleton_iff] at hp
       first
        | exact hab (hp ▸ left_mem_segment ℝ _ _)
        | exact hab (hp ▸ right_mem_segment ℝ _ _)
        | exact hdc (hp ▸ left_mem_segment ℝ _ _)
        | exact hdc (hp ▸ right_mem_segment ℝ _ _))

open Classical in
theorem not_mem_claw_and_mem_claw {t : Finset Ea} (ht : t ∈ K.faces) {a b c d : Ea}
    (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t) (hd : d ∈ t) (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {p : Ea}
    (h₁ : p ∈ segment ℝ a b ∨ (p ∈ segment ℝ a c ∧ p ≠ c) ∨ (p ∈ segment ℝ b d ∧ p ≠ d))
    (h₂ : p ∈ segment ℝ d c ∨ (p ∈ segment ℝ d a ∧ p ≠ a) ∨ (p ∈ segment ℝ c b ∧ p ≠ b)) :
    False := by
  have hsymm : ∀ {u v : Ea}, p ∈ segment ℝ u v → p ∈ segment ℝ v u := fun h => by
    rwa [segment_symm]
  have hone : ∀ {u v w : Ea}, u ∈ t → v ∈ t → w ∈ t → v ≠ w → p ∈ segment ℝ u v →
      p ∈ segment ℝ u w → p = u := fun hu hv hw hvw h h' =>
    mem_singleton_iff.mp (segment_inter_segment_subset_singleton ht hu hv hw hvw
      ⟨h, h'⟩)
  rcases h₁ with h₁ | ⟨h₁, h₁c⟩ | ⟨h₁, h₁d⟩ <;> rcases h₂ with h₂ | ⟨h₂, h₂a⟩ | ⟨h₂, h₂b⟩
  · exact Set.disjoint_left.mp (disjoint_segment_segment ht ha hb hd hc had hac
      hbd hbc) h₁ h₂
  · exact h₂a (hone ha hb hd hbd h₁ (hsymm h₂))
  · exact h₂b (hone hb ha hc hac (hsymm h₁) (hsymm h₂))
  · exact h₁c (hone hc ha hd had (hsymm h₁) (hsymm h₂))
  · exact h₂a (hone ha hc hd hcd h₁ (hsymm h₂))
  · exact h₁c (hone hc ha hb hab (hsymm h₁) h₂)
  · exact h₁d (hone hd hb hc hbc (hsymm h₁) h₂)
  · exact h₁d (hone hd hb ha hab.symm (hsymm h₁) h₂)
  · exact h₂b (hone hb hd hc hcd.symm h₁ (hsymm h₂))

end SimplicialComplex

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M}

open Classical in
theorem Section34CutFrame.mem_segment_of_mem_segment_of_ne_of_incident
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    {t : Finset Ea} (ht : t ∈ 𝒦.complex.faces) {u v p q : Ea} (hu : u ∈ t) (hv : v ∈ t)
    (hp : p ∈ segment ℝ u v) (hpu : p ≠ u) (hpv : p ≠ v) (e : Section34EdgeIndex 𝒦 𝒦')
    (hpe : p ∈ e.1) (hqe : q ∈ e.1) (het : Section34Incident e.1 t) : q ∈ segment ℝ u v := by
  classical
  obtain ⟨-, hsub, hmap, -⟩ := id hcut
  obtain ⟨u', hu', v', hv', -, hconv⟩ :=
    exists_segment_of_incident_section34EdgeIndex hsub hmap ht e het
  have hpseg : p ∈ segment ℝ u' v' := hconv (subset_convexHull ℝ _ hpe)
  have huv : u ≠ v := by
    rintro rfl
    rw [segment_same] at hp
    exact hpu hp
  have hface : ∀ {a b : Ea}, a ∈ t → b ∈ t → ({a, b} : Finset Ea) ∈ 𝒦.complex.faces := fun ha hb =>
    𝒦.complex.down_closed ht (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))
      (Finset.insert_nonempty _ _)
  have hmeet := SimplicialComplex.segment_inter_segment_subset (hface hu hv) (hface hu' hv')
    ⟨hp, hpseg⟩
  have hin : ∀ {a b : Ea}, a ∉ ({u', v'} : Set Ea) →
      ({a, b} : Set Ea) ∩ {u', v'} ⊆ {b} := by
    intro a b ha z hz
    rcases hz.1 with rfl | rfl
    · exact absurd hz.2 ha
    · exact mem_singleton _
  have huin : u ∈ ({u', v'} : Set Ea) := by
    by_contra h
    have := convexHull_mono (hin (b := v) h) hmeet
    rw [convexHull_singleton] at this
    exact hpv this
  have hvin : v ∈ ({u', v'} : Set Ea) := by
    by_contra h
    have hmeet' : p ∈ convexHull ℝ (({v, u} : Set Ea) ∩ {u', v'}) := by
      rw [pair_comm]
      exact hmeet
    have := convexHull_mono (hin (b := u) h) hmeet'
    rw [convexHull_singleton] at this
    exact hpu this
  simp only [mem_insert_iff, mem_singleton_iff] at huin hvin
  have hsegeq : segment ℝ u' v' = segment ℝ u v := by
    rcases huin with h1 | h1 <;> rcases hvin with h2 | h2
    · exact absurd (h1.trans h2.symm) huv
    · rw [h1, h2]
    · rw [h1, h2, segment_symm]
    · exact absurd (h1.trans h2.symm) huv
  exact hsegeq ▸ hconv (subset_convexHull ℝ _ hqe)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34TetraClaws.lean ======
