-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/FourDiskPocket.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34TetraFaces.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34TetraEdges.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34TetraHoles.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ClawHoles.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34TetraFaceRuns.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34TetraPocket.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34CompactTetraCircle
import Submission.DG.Topology.PiecewiseLinear.TwoBallPocket
import Submission.DG.Topology.PiecewiseLinear.Section34TetraSkeleton
import Submission.DG.Topology.PiecewiseLinear.Section34TetraClaws
import Submission.DG.Topology.PiecewiseLinear.Section34ClawBall
import Submission.DG.Topology.PiecewiseLinear.Section34FaceRuns

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/FourDiskPocket.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_isPLBall_frontier_eq_of_four_disks {B₁ B₂ : Set E3} (hB₁ : IsPLBall 3 B₁)
    (hB₂ : IsPLBall 3 B₂) {H D : Fin 4 → Set E3}
    {rH qD : Fin 4 → (Fin 3 → ℝ) → E3} {γ₁ γ₂ : Fin 4 → ℝ → E3}
    (hrH : ∀ k, IsPLHomeomorphOn (rH k) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (H k))
    (hHdisj : Pairwise fun k l => Disjoint (H k) (H l)) (h12 : B₁ ∩ B₂ = ⋃ k, H k)
    (hH₁ : ∀ k, H k ⊆ frontier B₁) (hH₂ : ∀ k, H k ⊆ frontier B₂)
    (hHint : ∀ k, H k \ rH k '' stdSimplexBoundary 2 ⊆ interior (B₁ ∪ B₂))
    (hqD : ∀ k, IsPLHomeomorphOn (qD k) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D k))
    (hDdisj : Pairwise fun k l => Disjoint (D k) (D l))
    (hγ₁ : ∀ k, IsPLHomeomorphOn (γ₁ k) (Icc 0 1) (D k ∩ B₁))
    (hγ₂ : ∀ k, IsPLHomeomorphOn (γ₂ k) (Icc 0 1) (D k ∩ B₂))
    (hDb : ∀ k, qD k '' stdSimplexBoundary 2 = D k ∩ B₁ ∪ D k ∩ B₂)
    (hint₁ : ∀ k, D k ∩ B₁ ∩ (D k ∩ B₂) = {γ₁ k 0, γ₁ k 1})
    (hint₂ : ∀ k, D k ∩ B₁ ∩ (D k ∩ B₂) = {γ₂ k 0, γ₂ k 1})
    (hDfr₁ : ∀ k, D k ∩ B₁ ⊆ frontier B₁)
    (hDfr₂ : ∀ k, D k ∩ B₂ ⊆ frontier B₂)
    (hout : ∀ k, D k ∩ H k = {γ₁ k 1})
    (hin : ∀ k, D (k + 1) ∩ H k = {γ₁ (k + 1) 0})
    (hfar : ∀ k l, l ≠ k → l + 1 ≠ k → D k ∩ H l = ∅)
    (hbout : ∀ k, γ₁ k 1 ∈ rH k '' stdSimplexBoundary 2)
    (hbin : ∀ k, γ₁ (k + 1) 0 ∈ rH k '' stdSimplexBoundary 2) :
    ∃ R A Ω : Set E3, IsPLBall 3 R ∧ frontier R = A ∪ (⋃ k, D k) ∪ Ω ∧
      A ⊆ frontier B₁ ∧ Ω ⊆ frontier B₂ ∧
      (∃ qA : (Fin 3 → ℝ) → E3, IsPLHomeomorphOn qA (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) A ∧
        ∀ k, D k ∩ B₁ ⊆ qA '' stdSimplexBoundary 2) ∧
      (∃ qΩ : (Fin 3 → ℝ) → E3, IsPLHomeomorphOn qΩ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Ω ∧
        ∀ k, D k ∩ B₂ ⊆ qΩ '' stdSimplexBoundary 2) ∧
      Ω ∩ B₁ ⊆ A ∧ A ∩ B₂ ⊆ Ω ∧ Disjoint (interior R) (B₁ ∪ B₂) := by
  have hB₁c := hB₁.isPolyhedron.isClosed
  have hHB₁ : ∀ k, H k ⊆ B₁ := fun k => (hH₁ k).trans hB₁c.frontier_subset
  obtain ⟨X, Y, qX, qY, β, σ, hqX, hqY, hXY, hXYi, hσ, hβb, hXH, hqXb, hqYb⟩ :=
    exists_split_of_four_runs (r := fun k => D k ∩ B₁) hB₁ hrH hH₁ hHdisj hγ₁ hDfr₁
      (fun k l hkl => (hDdisj hkl).mono inter_subset_left inter_subset_left)
      (fun k => by
        rw [← hout k]
        ext z
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hHB₁ k h.2⟩, h.2⟩⟩)
      (fun k => by
        rw [← hin k]
        ext z
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hHB₁ k h.2⟩, h.2⟩⟩)
      (fun k l h1 h2 =>
        subset_eq_empty (inter_subset_inter_left _ inter_subset_left) (hfar k l h1 h2))
      hbout hbin
  obtain ⟨R, A, Ω, qA, qΩ, hR, hRf, hAXY, hqA, hqAb, hqΩ, hqΩb, hΩB₂, hΩB₁, hdisj⟩ :=
    exists_isPLBall_frontier_eq_of_two_balls hB₁ hB₂ hrH hHdisj h12 hH₁ hH₂ hHint
      hqD hDdisj hγ₁ hγ₂ (fun _ => rfl) (fun _ => rfl) hDb hint₁ hint₂ hDfr₁ hDfr₂
      hqX hqY hXY hXYi hσ hβb hXH hqXb hqYb
  have hAB₁ : A ⊆ frontier B₁ := by
    rw [← hXY]
    rcases hAXY with rfl | rfl
    · exact subset_union_left.trans subset_union_left
    · exact subset_union_right.trans subset_union_left
  refine ⟨R, A, Ω, hR, hRf, hAB₁, hΩB₂, ⟨qA, hqA, fun k => ?_⟩,
    ⟨qΩ, hqΩ, fun k => ?_⟩, ?_, ?_, hdisj⟩
  · rw [hqAb]
    exact (subset_iUnion (fun k => D k ∩ B₁) k).trans subset_union_left
  · rw [hqΩb]
    exact (subset_iUnion (fun k => D k ∩ B₂) k).trans subset_union_left
  · rw [hΩB₁]
    exact iUnion_subset fun k => inter_subset_left
  · rintro z ⟨hzA, hz2⟩
    have hz12 : z ∈ B₁ ∩ B₂ := ⟨hB₁c.frontier_subset (hAB₁ hzA), hz2⟩
    rw [h12] at hz12
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz12
    have hzb : z ∈ qΩ '' stdSimplexBoundary 2 := by
      rw [hqΩb]
      exact Or.inr (mem_iUnion.mpr ⟨k, hzA, hk⟩)
    rw [← hqΩ.image_eq]
    exact image_mono (s := stdSimplexBoundary 2) (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
      (fun x hx => hx.1) hzb

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/FourDiskPocket.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34TetraFaces.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]

namespace SimplicialComplex

variable {K : Geometry.SimplicialComplex ℝ Ea}

open Classical in
theorem mem_convexHull_inter_of_mem_segment {s : Finset Ea} (hs : s ∈ K.faces) {u v x : Ea}
    (huv : ({u, v} : Finset Ea) ∈ K.faces) (hx : x ∈ segment ℝ u v)
    (hxs : x ∈ convexHull ℝ (s : Set Ea)) :
    x ∈ convexHull ℝ ((({u, v} : Finset Ea) ∩ s : Finset Ea) : Set Ea) := by
  classical
  have h := K.inter_subset_convexHull huv hs
    ⟨by rw [Finset.coe_pair, convexHull_pair]; exact hx, hxs⟩
  rwa [← Finset.coe_inter] at h

open Classical in
theorem section34Incident_of_subset_segment {e s : Finset Ea} {u v : Ea}
    (he : convexHull ℝ (e : Set Ea) ⊆ segment ℝ u v) (hu : u ∈ s) (hv : v ∈ s) :
    Section34Incident e s := fun _ hz =>
  (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hu) (subset_convexHull ℝ _ hv)
    (he (subset_convexHull ℝ _ hz))

open Classical in
theorem not_section34Incident_of_notMem_left {e s : Finset Ea} (hs : s ∈ K.faces) {u : Ea}
    (huK : ({u} : Finset Ea) ∈ K.faces) (hue : u ∈ e) (hus : u ∉ s) :
    ¬ Section34Incident e s := by
  classical
  intro h
  have hu : u ∈ convexHull ℝ (s : Set Ea) := h (Finset.mem_coe.mpr hue)
  have h' := K.inter_subset_convexHull huK hs
    ⟨subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_singleton_self u)), hu⟩
  rw [← Finset.coe_inter, Finset.singleton_inter_of_notMem hus, Finset.coe_empty,
    convexHull_empty] at h'
  exact h'

open Classical in
theorem not_section34Incident_of_notMem_right {e s : Finset Ea} (hs : s ∈ K.faces)
    {u v x : Ea} (huv : ({u, v} : Finset Ea) ∈ K.faces) (hx : x ∈ e) (hxseg : x ∈ segment ℝ u v)
    (hxu : x ≠ u) (hvs : v ∉ s) : ¬ Section34Incident e s := by
  classical
  intro h
  have hxs : x ∈ convexHull ℝ (s : Set Ea) := h (Finset.mem_coe.mpr hx)
  have h' := mem_convexHull_inter_of_mem_segment hs huv hxseg hxs
  have hsub : (({u, v} : Finset Ea) ∩ s : Finset Ea) ⊆ {u} := by
    intro z hz
    rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with ⟨hz | hz, hzs⟩
    · exact Finset.mem_singleton.mpr hz
    · rw [hz] at hzs
      exact absurd hzs hvs
  have h'' := convexHull_mono (Finset.coe_subset.mpr hsub) h'
  rw [Finset.coe_singleton, convexHull_singleton] at h''
  exact hxu h''

end SimplicialComplex

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U : Set M} {𝒦 : LocallyFinitePLPieceIn Ea 3 M U}

open Classical in
theorem section34SimplexIndex_eq_of_incident {t : Finset Ea} (ht : t ∈ 𝒦.complex.faces)
    {a b c d : Ea} (htabcd : t = {a, b, c, d}) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (s : Section34SimplexIndex 𝒦 3)
    (hs : Section34Incident s.1 t) :
    s.1 = {a, c, d} ∨ s.1 = {a, b, c} ∨ s.1 = {b, c, d} ∨ s.1 = {a, b, d} := by
  classical
  have hsub : s.1 ⊆ t := by
    intro x hx
    have hxK : ({x} : Finset Ea) ∈ 𝒦.complex.faces :=
      𝒦.complex.down_closed s.2.1 (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x)
    have h := 𝒦.complex.inter_subset_convexHull hxK ht
      ⟨subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_singleton_self x)),
        hs (Finset.mem_coe.mpr hx)⟩
    rw [← Finset.coe_inter] at h
    by_contra hxt
    rw [Finset.singleton_inter_of_notMem hxt, Finset.coe_empty, convexHull_empty] at h
    exact h
  rw [htabcd] at hsub
  have hcard3 : ∀ {x y z : Ea}, x ≠ y → x ≠ z → y ≠ z → ({x, y, z} : Finset Ea).card = 3 :=
    fun hxy hxz hyz => Finset.card_eq_three.mpr ⟨_, _, _, hxy, hxz, hyz, rfl⟩
  have hsub3 : ∀ {x y z : Ea}, s.1 ⊆ {x, y, z} → x ≠ y → x ≠ z → y ≠ z → s.1 = {x, y, z} :=
    fun h hxy hxz hyz => Finset.eq_of_subset_of_card_le h (by rw [hcard3 hxy hxz hyz, s.2.2])
  have hmiss : ∀ x ∈ s.1, x = a ∨ x = b ∨ x = c ∨ x = d := fun x hx => by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hsub hx
  by_cases hbs : b ∈ s.1
  · by_cases has : a ∈ s.1
    · by_cases hcs : c ∈ s.1
      · refine Or.inr (Or.inl (Finset.eq_of_subset_of_card_le ?_ ?_).symm)
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact has
          · exact hbs
          · exact hcs
        · rw [s.2.2, hcard3 hab hac hbc]
      · refine Or.inr (Or.inr (Or.inr (hsub3 (fun x hx => ?_) hab had hbd)))
        rcases hmiss x hx with rfl | rfl | rfl | rfl
        · simp
        · simp
        · exact absurd hx hcs
        · simp
    · refine Or.inr (Or.inr (Or.inl (hsub3 (fun x hx => ?_) hbc hbd hcd)))
      rcases hmiss x hx with rfl | rfl | rfl | rfl
      · exact absurd hx has
      · simp
      · simp
      · simp
  · refine Or.inl (hsub3 (fun x hx => ?_) hac had hcd)
    rcases hmiss x hx with rfl | rfl | rfl | rfl
    · simp
    · exact absurd hx hbs
    · simp
    · simp

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34TetraFaces.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34TetraEdges.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M}

open Classical in
theorem Section34CutFrame.mem_segment_of_mem_claw_of_mem_claw
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) {t : Finset Ea} (ht : t ∈ 𝒦.complex.faces)
    {a b c d : Ea} (htabcd : t = {a, b, c, d}) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {e : Section34EdgeIndex 𝒦 𝒦'} {p p' : Ea}
    (hpe : p ∈ e.1) (hp'e : p' ∈ e.1)
    (hp : p ∈ segment ℝ a b ∨ (p ∈ segment ℝ a c ∧ p ≠ c) ∨ (p ∈ segment ℝ b d ∧ p ≠ d))
    (hp' : p' ∈ segment ℝ d c ∨ (p' ∈ segment ℝ d a ∧ p' ≠ a) ∨
      (p' ∈ segment ℝ c b ∧ p' ≠ b)) :
    (a ∈ e.1 ∧ convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ a d) ∨
      (b ∈ e.1 ∧ convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ b c) ∨
      (c ∈ e.1 ∧ convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ c a) ∨
      (d ∈ e.1 ∧ convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ d b) := by
  classical
  obtain ⟨-, hsub, hmap, -⟩ := id hcut
  have ha : a ∈ t := by rw [htabcd]; simp
  have hb : b ∈ t := by rw [htabcd]; simp
  have hc : c ∈ t := by rw [htabcd]; simp
  have hd : d ∈ t := by rw [htabcd]; simp
  have hsegt : ∀ {u v : Ea}, u ∈ t → v ∈ t → segment ℝ u v ⊆ convexHull ℝ (t : Set Ea) :=
    fun hu hv => (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hu)
      (subset_convexHull ℝ _ hv)
  have hpt : p ∈ convexHull ℝ (t : Set Ea) := by
    rcases hp with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact hsegt ha hb h
    · exact hsegt ha hc h
    · exact hsegt hb hd h
  have hp't : p' ∈ convexHull ℝ (t : Set Ea) := by
    rcases hp' with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact hsegt hd hc h
    · exact hsegt hd ha h
    · exact hsegt hc hb h
  have hpp' : p ≠ p' := by
    rintro rfl
    exact SimplicialComplex.not_mem_claw_and_mem_claw ht ha hb hc hd hab hac had hbc hbd hcd hp hp'
  have hinc : Section34Incident e.1 t := by
    intro z hz
    have hpair : ({p, p'} : Finset Ea) = e.1 := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hpe (Finset.singleton_subset_iff.mpr hp'e))
      (by rw [e.2.2.1, Finset.card_pair hpp'])
    rw [← hpair] at hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hpt
    · rw [Finset.mem_singleton.mp hz]
      exact hp't
  obtain ⟨x, hx, y, hy, hxy, hconv⟩ :=
    exists_segment_of_incident_section34EdgeIndex hsub hmap ht e hinc
  have hq : ∀ {q : Ea}, q ∈ e.1 → ∀ {u v : Ea}, convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ u v →
      q ∈ segment ℝ u v := fun hq _ _ h => h (subset_convexHull ℝ _ hq)
  have hnot : ∀ {q : Ea},
      (q ∈ segment ℝ a b ∨ (q ∈ segment ℝ a c ∧ q ≠ c) ∨ (q ∈ segment ℝ b d ∧ q ≠ d)) →
      (q ∈ segment ℝ d c ∨ (q ∈ segment ℝ d a ∧ q ≠ a) ∨ (q ∈ segment ℝ c b ∧ q ≠ b)) →
      False := fun h₁ h₂ =>
        SimplicialComplex.not_mem_claw_and_mem_claw ht ha hb hc hd hab hac had hbc hbd hcd h₁ h₂
  have hsab : convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ a b → False := fun h =>
    hnot (Or.inl (hq hp'e h)) hp'
  have hscd : convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ d c → False := fun h =>
    hnot hp (Or.inl (hq hpe h))
  have hsac : convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ c a →
      c ∈ e.1 ∧ convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ c a := by
    intro h
    refine ⟨?_, h⟩
    by_cases hpc : p' = c
    · exact hpc ▸ hp'e
    · have h' : p' ∈ segment ℝ a c := by
        rw [segment_symm]
        exact hq hp'e h
      exact (hnot (Or.inr (Or.inl ⟨h', hpc⟩)) hp').elim
  have hsad : convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ a d →
      a ∈ e.1 ∧ convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ a d := by
    intro h
    refine ⟨?_, h⟩
    by_cases hpa : p = a
    · exact hpa ▸ hpe
    · have h' : p ∈ segment ℝ d a := by
        rw [segment_symm]
        exact hq hpe h
      exact (hnot hp (Or.inr (Or.inl ⟨h', hpa⟩))).elim
  have hsbc : convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ b c →
      b ∈ e.1 ∧ convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ b c := by
    intro h
    refine ⟨?_, h⟩
    by_cases hpb : p = b
    · exact hpb ▸ hpe
    · have h' : p ∈ segment ℝ c b := by
        rw [segment_symm]
        exact hq hpe h
      exact (hnot hp (Or.inr (Or.inr ⟨h', hpb⟩))).elim
  have hsbd : convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ d b →
      d ∈ e.1 ∧ convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ d b := by
    intro h
    refine ⟨?_, h⟩
    by_cases hpd : p' = d
    · exact hpd ▸ hp'e
    · have h' : p' ∈ segment ℝ b d := by
        rw [segment_symm]
        exact hq hp'e h
      exact (hnot (Or.inr (Or.inr ⟨h', hpd⟩)) hp').elim
  have hsw : ∀ {u v : Ea}, convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ u v →
      convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ v u := fun h => by
    rwa [segment_symm]
  rw [htabcd] at hx hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hxy
    | exact (hsab hconv).elim
    | exact (hsab (hsw hconv)).elim
    | exact (hscd hconv).elim
    | exact (hscd (hsw hconv)).elim
    | exact Or.inr (Or.inr (Or.inl (hsac hconv)))
    | exact Or.inr (Or.inr (Or.inl (hsac (hsw hconv))))
    | exact Or.inl (hsad hconv)
    | exact Or.inl (hsad (hsw hconv))
    | exact Or.inr (Or.inl (hsbc hconv))
    | exact Or.inr (Or.inl (hsbc (hsw hconv)))
    | exact Or.inr (Or.inr (Or.inr (hsbd hconv)))
    | exact Or.inr (Or.inr (Or.inr (hsbd (hsw hconv))))

theorem exists_section34VertexIndex_pair_of_mem_edgeIndex
    (e : Section34EdgeIndex 𝒦 𝒦') {u : Ea} (hu : u ∈ e.1) :
    ∃ (w w' : Section34VertexIndex 𝒦 𝒦') (p' : Ea), w.1 = {u} ∧ w'.1 = {p'} ∧
      p' ∈ e.1 ∧ p' ≠ u ∧ w.1 ⊆ e.1 ∧ w'.1 ⊆ e.1 := by
  classical
  have hvert : ∀ {q : Ea}, q ∈ e.1 → ∃ w : Section34VertexIndex 𝒦 𝒦', w.1 = {q} := by
    intro q hq
    have hsub : ({q} : Finset Ea) ⊆ e.1 := Finset.singleton_subset_iff.mpr hq
    refine ⟨⟨{q}, 𝒦'.complex.down_closed e.2.1 hsub (Finset.singleton_nonempty q),
      Finset.card_singleton q, ?_⟩, rfl⟩
    exact (image_mono (convexHull_mono (Finset.coe_subset.mpr hsub))).trans e.2.2.2
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp e.2.2.1
  obtain ⟨p', hp', hp'u⟩ : ∃ p', p' ∈ e.1 ∧ p' ≠ u := by
    have hu' := hu
    rw [he] at hu'
    rcases Finset.mem_insert.mp hu' with rfl | hu'
    · exact ⟨b, he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hab.symm⟩
    · have hub := Finset.mem_singleton.mp hu'
      exact ⟨a, he ▸ Finset.mem_insert_self a {b}, fun h => hab (h.trans hub)⟩
  obtain ⟨w, hw⟩ := hvert hu
  obtain ⟨w', hw'⟩ := hvert hp'
  refine ⟨w, w', p', hw, hw', hp', hp'u, ?_, ?_⟩
  · rw [hw]
    exact Finset.singleton_subset_iff.mpr hu
  · rw [hw']
    exact Finset.singleton_subset_iff.mpr hp'

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34TetraEdges.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34TetraHoles.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {f₁ : M₁ → M₂}

open Classical in
theorem Section34CutFrame.splitDiskImage_subset_frontier_clawBall
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : IsPLHomeomorphInto 3 f₁ (section34CutNeighborhood src))
    {t : Finset Ea} (ht : t ∈ 𝒦.complex.faces) {a b c d : Ea} (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t)
    (hd : d ∈ t) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) {e : Section34EdgeIndex 𝒦 𝒦'} {w w' : Section34VertexIndex 𝒦 𝒦'}
    {p p' : Ea} (hw : w.1 = {p}) (hw' : w'.1 = {p'})
    (hp : p ∈ segment ℝ a b ∨ (p ∈ segment ℝ a c ∧ p ≠ c) ∨ (p ∈ segment ℝ b d ∧ p ≠ d))
    (hp' : p' ∈ segment ℝ d c ∨ (p' ∈ segment ℝ d a ∧ p' ≠ a) ∨
      (p' ∈ segment ℝ c b ∧ p' ≠ b))
    (hwe : w.1 ⊆ e.1) (hw'e : w'.1 ⊆ e.1)
    {chart : OpenPartialHomeomorph M₂ (EuclideanSpace ℝ (Fin 3))}
    (hchart : chart ∈ (plGroupoid 3).maximalAtlas M₂)
    (hVc : ∀ v : Section34VertexIndex 𝒦 𝒦', v.1 ⊆ e.1 →
      section34VertexBallImage src f₁ v ⊆ chart.source) :
    section34SplitDiskImage src f₁ e ⊆
        section34ClawBall (section34VertexBallImage src f₁) a b c d ∩
          section34ClawBall (section34VertexBallImage src f₁) d c a b ∧
      section34SplitDiskImage src f₁ e ⊆
        frontier (section34ClawBall (section34VertexBallImage src f₁) a b c d) ∧
      section34SplitDiskImage src f₁ e ⊆
        frontier (section34ClawBall (section34VertexBallImage src f₁) d c a b) ∧
      section34SplitDiskImage src f₁ e \ section34SplitDiskImage srcBd f₁ e ⊆
        interior (section34ClawBall (section34VertexBallImage src f₁) a b c d ∪
          section34ClawBall (section34VertexBallImage src f₁) d c a b) := by
  set V := section34VertexBallImage src f₁
  set B₁ := section34ClawBall V a b c d
  set B₂ := section34ClawBall V d c a b
  have hnot : ∀ {q : Ea},
      (q ∈ segment ℝ a b ∨ (q ∈ segment ℝ a c ∧ q ≠ c) ∨ (q ∈ segment ℝ b d ∧ q ≠ d)) →
      (q ∈ segment ℝ d c ∨ (q ∈ segment ℝ d a ∧ q ≠ a) ∨ (q ∈ segment ℝ c b ∧ q ≠ b)) →
      False := fun h₁ h₂ =>
        SimplicialComplex.not_mem_claw_and_mem_claw ht ha hb hc hd hab hac had hbc hbd hcd h₁ h₂
  have hww : w ≠ w' := by
    intro h
    have hpp : p = p' := by
      rw [h, hw'] at hw
      exact (Finset.singleton_injective hw).symm
    rw [hpp] at hp
    exact hnot hp hp'
  have hwB₁ : V w ⊆ B₁ := fun z hz => mem_iUnion₂.mpr ⟨w, ⟨p, hw, hp⟩, hz⟩
  have hw'B₂ : V w' ⊆ B₂ := fun z hz => mem_iUnion₂.mpr ⟨w', ⟨p', hw', hp'⟩, hz⟩
  have hE : V w ∩ V w' = section34SplitDiskImage src f₁ e :=
    hcut.vertexBallImage_inter_eq_splitDiskImage hf₁ hww hwe hw'e
  have hint₁ : Disjoint (interior (V w')) B₁ := by
    refine Set.disjoint_left.mpr fun z hz hzB => ?_
    obtain ⟨u, ⟨q, hu, hq⟩, hzu⟩ := mem_iUnion₂.mp hzB
    have hu' : w' ≠ u := by
      intro h
      rw [← h, hw'] at hu
      rw [← Finset.singleton_injective hu] at hq
      exact hnot hq hp'
    exact Set.disjoint_left.mp (hcut.disjoint_interior_vertexBallImage hf₁ hu') hz hzu
  have hint₂ : Disjoint (interior (V w)) B₂ := by
    refine Set.disjoint_left.mpr fun z hz hzB => ?_
    obtain ⟨u, ⟨q, hu, hq⟩, hzu⟩ := mem_iUnion₂.mp hzB
    have hu' : w ≠ u := by
      intro h
      rw [← h, hw] at hu
      rw [← Finset.singleton_injective hu] at hq
      exact hnot hp hq
    exact Set.disjoint_left.mp (hcut.disjoint_interior_vertexBallImage hf₁ hu') hz hzu
  have hfr : ∀ {P W : Set M₂}, P ⊆ closure (interior W) → Disjoint (interior W) B₁ →
      P ⊆ B₁ → P ⊆ frontier B₁ := by
    intro P W hPW hWB hPB z hz
    refine ⟨subset_closure (hPB hz), fun hzi => ?_⟩
    obtain ⟨y, hyo, hyW⟩ := mem_closure_iff.mp (hPW hz) _ isOpen_interior hzi
    exact Set.disjoint_left.mp hWB hyW (interior_subset hyo)
  have hfr₂ : ∀ {P W : Set M₂}, P ⊆ closure (interior W) → Disjoint (interior W) B₂ →
      P ⊆ B₂ → P ⊆ frontier B₂ := by
    intro P W hPW hWB hPB z hz
    refine ⟨subset_closure (hPB hz), fun hzi => ?_⟩
    obtain ⟨y, hyo, hyW⟩ := mem_closure_iff.mp (hPW hz) _ isOpen_interior hzi
    exact Set.disjoint_left.mp hWB hyW (interior_subset hyo)
  have hVw := hcut.isPLCellOn_vertexBallImage hf₁ w
  have hVw' := hcut.isPLCellOn_vertexBallImage hf₁ w'
  have hEfw : section34SplitDiskImage src f₁ e ⊆ frontier (V w) :=
    hcut.splitDiskImage_subset_frontier hf₁ hwe
  have hEfw' : section34SplitDiskImage src f₁ e ⊆ frontier (V w') :=
    hcut.splitDiskImage_subset_frontier hf₁ hw'e
  have hcl : ∀ (W Wb : Set M₂), IsPLCellOn 3 W Wb →
      frontier W ⊆ closure (interior W) := fun _ _ hW =>
    hW.isCompact.isClosed.frontier_subset.trans hW.subset_closure_interior
  have hEB : section34SplitDiskImage src f₁ e ⊆ B₁ ∩ B₂ := by
    rw [← hE]
    exact inter_subset_inter hwB₁ hw'B₂
  refine ⟨hEB, hfr (hEfw'.trans (hcl _ _ hVw')) hint₁ (hEB.trans inter_subset_left),
    hfr₂ (hEfw.trans (hcl _ _ hVw)) hint₂ (hEB.trans inter_subset_right), ?_⟩
  have hpp : p ≠ p' := by
    intro h
    have h' : w = w' := Subtype.ext (by rw [hw, hw', h])
    exact hww h'
  have hepair : e.1 = {p, p'} :=
    (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset (hwe (by rw [hw]; simp))
        (Finset.singleton_subset_iff.mpr (hw'e (by rw [hw']; simp))))
      (by rw [e.2.2.1, Finset.card_pair hpp])).symm
  have hends : (e.1 : Set Ea) = (w.1 : Set Ea) ∪ (w'.1 : Set Ea) := by
    rw [hepair, hw, hw']
    simp only [Finset.coe_pair, Finset.coe_singleton, singleton_union]
  refine (hcut.splitDiskImage_sdiff_subset_interior hf₁ e hchart hVc).trans
    (interior_mono (iUnion₂_subset fun v hv => ?_))
  rcases eq_or_eq_of_section34VertexIndex_subset e hends hv with rfl | rfl
  · exact hwB₁.trans subset_union_left
  · exact hw'B₂.trans subset_union_right

open Classical in
theorem Section34CutFrame.clawBall_inter_clawBall
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : IsPLHomeomorphInto 3 f₁ (section34CutNeighborhood src))
    {t : Finset Ea} (ht : t ∈ 𝒦.complex.faces) {a b c d : Ea} (htabcd : t = {a, b, c, d})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {ea eb ec ed : Section34EdgeIndex 𝒦 𝒦'}
    (hea : ∀ e : Section34EdgeIndex 𝒦 𝒦', a ∈ e.1 →
      convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ a d → e = ea)
    (heb : ∀ e : Section34EdgeIndex 𝒦 𝒦', b ∈ e.1 →
      convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ b c → e = eb)
    (hec : ∀ e : Section34EdgeIndex 𝒦 𝒦', c ∈ e.1 →
      convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ c a → e = ec)
    (hed : ∀ e : Section34EdgeIndex 𝒦 𝒦', d ∈ e.1 →
      convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ d b → e = ed) :
    section34ClawBall (section34VertexBallImage src f₁) a b c d ∩
        section34ClawBall (section34VertexBallImage src f₁) d c a b ⊆
      section34SplitDiskImage src f₁ ea ∪ section34SplitDiskImage src f₁ eb ∪
        section34SplitDiskImage src f₁ ec ∪ section34SplitDiskImage src f₁ ed := by
  have ha : a ∈ t := by rw [htabcd]; simp
  have hb : b ∈ t := by rw [htabcd]; simp
  have hc : c ∈ t := by rw [htabcd]; simp
  have hd : d ∈ t := by rw [htabcd]; simp
  rintro z ⟨hz1, hz2⟩
  obtain ⟨w, ⟨p, hw, hp⟩, hzw⟩ := mem_iUnion₂.mp hz1
  obtain ⟨w', ⟨p', hw', hp'⟩, hzw'⟩ := mem_iUnion₂.mp hz2
  have hww : w ≠ w' := by
    intro h
    rw [h, hw'] at hw
    rw [Finset.singleton_injective hw] at hp'
    exact SimplicialComplex.not_mem_claw_and_mem_claw ht ha hb hc hd hab hac had hbc hbd hcd hp hp'
  obtain ⟨e, hze⟩ := hcut.exists_mem_splitDiskImage_of_ne hf₁.injOn hww hzw hzw'
  have hpe : p ∈ e.1 := hcut.subset_of_mem_splitDiskImage hf₁.injOn hze hzw
    (by rw [hw]; exact Finset.mem_singleton_self p)
  have hp'e : p' ∈ e.1 := hcut.subset_of_mem_splitDiskImage hf₁.injOn hze hzw'
    (by rw [hw']; exact Finset.mem_singleton_self p')
  rcases hcut.mem_segment_of_mem_claw_of_mem_claw ht htabcd hab hac had hbc hbd hcd hpe hp'e hp
    hp' with h | h | h | h
  · rw [hea e h.1 h.2] at hze
    exact Or.inl (Or.inl (Or.inl hze))
  · rw [heb e h.1 h.2] at hze
    exact Or.inl (Or.inl (Or.inr hze))
  · rw [hec e h.1 h.2] at hze
    exact Or.inl (Or.inr hze)
  · rw [hed e h.1 h.2] at hze
    exact Or.inr hze

omit [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] in
open Classical in
theorem section34VertexBallImage_subset_clawBall_union (hmap : 𝒦'.map = 𝒦.map)
    {t : Finset Ea} (ht : t ∈ 𝒦.complex.faces) {a b c d : Ea} (htabcd : t = {a, b, c, d})
    {w : Section34VertexIndex 𝒦 𝒦'} (hw : Section34Incident w.1 t) :
    section34VertexBallImage src f₁ w ⊆
      section34ClawBall (section34VertexBallImage src f₁) a b c d ∪
        section34ClawBall (section34VertexBallImage src f₁) d c a b := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp w.2.2.1
  have hpw : p ∈ (w.1 : Set Ea) := by
    rw [hp]
    exact Finset.mem_coe.mpr (Finset.mem_singleton_self p)
  have hpg : 𝒦.map p ∈ graphSkeletonSpace 𝒦 := by
    rw [← hmap]
    exact w.2.2.2 ⟨p, subset_convexHull ℝ _ hpw, rfl⟩
  obtain ⟨x, hx, y, hy, hpxy⟩ :=
    exists_mem_segment_of_mem_convexHull_of_map_mem_graphSkeleton ht (hw hpw) hpg
  intro z hz
  rcases SimplicialComplex.mem_claw_or_mem_claw_of_mem_segment htabcd hx hy hpxy with h | h
  · exact Or.inl (mem_iUnion₂.mpr ⟨w, ⟨p, hp, h⟩, hz⟩)
  · exact Or.inr (mem_iUnion₂.mpr ⟨w, ⟨p, hp, h⟩, hz⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34TetraHoles.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ClawHoles.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {f₁ : M₁ → M₂}

open Classical in
theorem Section34CutFrame.clawBall_holes
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : IsPLHomeomorphInto 3 f₁ (section34CutNeighborhood src))
    {t : Finset Ea} (ht : t ∈ 𝒦.complex.faces) {a b c d : Ea} (htabcd : t = {a, b, c, d})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {ea eb ec ed : Section34EdgeIndex 𝒦 𝒦'}
    (hea₁ : a ∈ ea.1) (hea₂ : convexHull ℝ (ea.1 : Set Ea) ⊆ segment ℝ a d)
    (hea : ∀ e : Section34EdgeIndex 𝒦 𝒦', a ∈ e.1 →
      convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ a d → e = ea)
    (heb₁ : b ∈ eb.1) (heb₂ : convexHull ℝ (eb.1 : Set Ea) ⊆ segment ℝ b c)
    (heb : ∀ e : Section34EdgeIndex 𝒦 𝒦', b ∈ e.1 →
      convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ b c → e = eb)
    (hec₁ : c ∈ ec.1) (hec₂ : convexHull ℝ (ec.1 : Set Ea) ⊆ segment ℝ c a)
    (hec : ∀ e : Section34EdgeIndex 𝒦 𝒦', c ∈ e.1 →
      convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ c a → e = ec)
    (hed₁ : d ∈ ed.1) (hed₂ : convexHull ℝ (ed.1 : Set Ea) ⊆ segment ℝ d b)
    (hed : ∀ e : Section34EdgeIndex 𝒦 𝒦', d ∈ e.1 →
      convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ d b → e = ed)
    {chart : OpenPartialHomeomorph M₂ (EuclideanSpace ℝ (Fin 3))}
    (hchart : chart ∈ (plGroupoid 3).maximalAtlas M₂)
    (hVc : ∀ w : Section34VertexIndex 𝒦 𝒦', Section34Incident w.1 t →
      section34VertexBallImage src f₁ w ⊆ chart.source) :
    (∀ k l : Fin 4, k ≠ l → ![ec, eb, ed, ea] k ≠ ![ec, eb, ed, ea] l) ∧
      section34ClawBall (section34VertexBallImage src f₁) a b c d ∩
          section34ClawBall (section34VertexBallImage src f₁) d c a b =
        ⋃ k, section34SplitDiskImage src f₁ (![ec, eb, ed, ea] k) ∧
      (∀ k, section34SplitDiskImage src f₁ (![ec, eb, ed, ea] k) ⊆
        frontier (section34ClawBall (section34VertexBallImage src f₁) a b c d)) ∧
      (∀ k, section34SplitDiskImage src f₁ (![ec, eb, ed, ea] k) ⊆
        frontier (section34ClawBall (section34VertexBallImage src f₁) d c a b)) ∧
      ∀ k, section34SplitDiskImage src f₁ (![ec, eb, ed, ea] k) \
          section34SplitDiskImage srcBd f₁ (![ec, eb, ed, ea] k) ⊆
        interior (section34ClawBall (section34VertexBallImage src f₁) a b c d ∪
          section34ClawBall (section34VertexBallImage src f₁) d c a b) := by
  have ha : a ∈ t := by rw [htabcd]; simp
  have hb : b ∈ t := by rw [htabcd]; simp
  have hc : c ∈ t := by rw [htabcd]; simp
  have hd : d ∈ t := by rw [htabcd]; simp
  have hVce : ∀ {e : Section34EdgeIndex 𝒦 𝒦'} {u v : Ea}, u ∈ t → v ∈ t →
      convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ u v →
      ∀ w : Section34VertexIndex 𝒦 𝒦', w.1 ⊆ e.1 →
        section34VertexBallImage src f₁ w ⊆ chart.source := by
    intro e u v hu hv he w hw
    apply hVc w
    intro z hz
    exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hu)
      (subset_convexHull ℝ _ hv) (he (subset_convexHull ℝ _ (hw hz)))
  have hseg : ∀ {e : Section34EdgeIndex 𝒦 𝒦'} {u v x : Ea},
      convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ u v → x ∈ e.1 → x ∈ segment ℝ u v :=
    fun he hx => he (subset_convexHull ℝ _ hx)
  have hsymm : ∀ {u v x : Ea}, x ∈ segment ℝ u v → x ∈ segment ℝ v u := fun h => by
    rwa [segment_symm]
  obtain ⟨wa, wa', pa, hwa, hwa', hpae, hpaa, hwae, hwa'e⟩ :=
    exists_section34VertexIndex_pair_of_mem_edgeIndex ea hea₁
  obtain ⟨wb, wb', pb, hwb, hwb', hpbe, hpbb, hwbe, hwb'e⟩ :=
    exists_section34VertexIndex_pair_of_mem_edgeIndex eb heb₁
  obtain ⟨wc, wc', pc, hwc, hwc', hpce, hpcc, hwce, hwc'e⟩ :=
    exists_section34VertexIndex_pair_of_mem_edgeIndex ec hec₁
  obtain ⟨wd, wd', pd, hwd, hwd', hpde, hpdd, hwde, hwd'e⟩ :=
    exists_section34VertexIndex_pair_of_mem_edgeIndex ed hed₁
  have hA := hcut.splitDiskImage_subset_frontier_clawBall hf₁ ht ha hb hc hd hab hac had hbc
    hbd hcd hwa hwa' (Or.inl (left_mem_segment ℝ a b))
    (Or.inr (Or.inl ⟨hsymm (hseg hea₂ hpae), hpaa⟩)) hwae hwa'e hchart (hVce ha hd hea₂)
  have hB := hcut.splitDiskImage_subset_frontier_clawBall hf₁ ht ha hb hc hd hab hac had hbc
    hbd hcd hwb hwb' (Or.inl (right_mem_segment ℝ a b))
    (Or.inr (Or.inr ⟨hsymm (hseg heb₂ hpbe), hpbb⟩)) hwbe hwb'e hchart (hVce hb hc heb₂)
  have hC := hcut.splitDiskImage_subset_frontier_clawBall hf₁ ht ha hb hc hd hab hac had hbc
    hbd hcd hwc' hwc (Or.inr (Or.inl ⟨hsymm (hseg hec₂ hpce), hpcc⟩))
    (Or.inl (right_mem_segment ℝ d c)) hwc'e hwce hchart (hVce hc ha hec₂)
  have hD := hcut.splitDiskImage_subset_frontier_clawBall hf₁ ht ha hb hc hd hab hac had hbc
    hbd hcd hwd' hwd (Or.inr (Or.inr ⟨hsymm (hseg hed₂ hpde), hpdd⟩))
    (Or.inl (left_mem_segment ℝ d c)) hwd'e hwde hchart (hVce hd hb hed₂)
  have hone : ∀ {u v w x : Ea}, u ∈ t → v ∈ t → w ∈ t → v ≠ w → x ∈ segment ℝ u v →
      x ∈ segment ℝ u w → x = u := fun hu hv hw hvw h h' =>
    mem_singleton_iff.mp (SimplicialComplex.segment_inter_segment_subset_singleton ht hu hv hw hvw
      ⟨h, h'⟩)
  have hab' : ea ≠ eb := by
    intro h
    have h1 : a ∈ segment ℝ b c := hseg heb₂ (by rw [← h]; exact hea₁)
    exact Set.disjoint_left.mp (SimplicialComplex.disjoint_segment_segment ht ha hd hb hc hab hac
      hbd.symm hcd.symm) (left_mem_segment ℝ a d) h1
  have hac' : ea ≠ ec := by
    intro h
    have h1 : c ∈ segment ℝ a d := hseg hea₂ (by rw [h]; exact hec₁)
    exact hac (hone ha hd hc hcd.symm h1 (right_mem_segment ℝ a c)).symm
  have had' : ea ≠ ed := by
    intro h
    have h1 : a ∈ segment ℝ d b := hseg hed₂ (by rw [← h]; exact hea₁)
    exact had (hone hd hb ha hab.symm h1 (right_mem_segment ℝ d a))
  have hbc' : eb ≠ ec := by
    intro h
    have h1 : b ∈ segment ℝ c a := hseg hec₂ (by rw [← h]; exact heb₁)
    exact hbc (hone hc ha hb hab h1 (right_mem_segment ℝ c b))
  have hbd' : eb ≠ ed := by
    intro h
    have h1 : d ∈ segment ℝ b c := hseg heb₂ (by rw [h]; exact hed₁)
    exact hbd (hone hb hc hd hcd h1 (right_mem_segment ℝ b d)).symm
  have hcd' : ec ≠ ed := by
    intro h
    have h1 : c ∈ segment ℝ d b := hseg hed₂ (by rw [← h]; exact hec₁)
    exact Set.disjoint_left.mp (SimplicialComplex.disjoint_segment_segment ht hc ha hd hb hcd
      hbc.symm had hab) (left_mem_segment ℝ c a) h1
  have hsubU := hcut.clawBall_inter_clawBall hf₁ ht htabcd hab hac had hbc hbd hcd hea heb hec hed
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k l hkl
    fin_cases k <;> fin_cases l
    all_goals first
      | exact absurd rfl hkl
      | exact hbc' | exact hbc'.symm | exact hcd' | exact hcd'.symm | exact hac' | exact hac'.symm
      | exact hbd' | exact hbd'.symm | exact hab' | exact hab'.symm | exact had' | exact had'.symm
  · apply Subset.antisymm
    · intro z hz
      rcases hsubU hz with ((h | h) | h) | h
      · exact mem_iUnion.mpr ⟨3, h⟩
      · exact mem_iUnion.mpr ⟨1, h⟩
      · exact mem_iUnion.mpr ⟨0, h⟩
      · exact mem_iUnion.mpr ⟨2, h⟩
    · refine iUnion_subset fun k => ?_
      fin_cases k
      exacts [hC.1, hB.1, hD.1, hA.1]
  · intro k
    fin_cases k
    exacts [hC.2.1, hB.2.1, hD.2.1, hA.2.1]
  · intro k
    fin_cases k
    exacts [hC.2.2.1, hB.2.2.1, hD.2.2.1, hA.2.2.1]
  · intro k
    fin_cases k
    exacts [hC.2.2.2, hB.2.2.2, hD.2.2.2, hA.2.2.2]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ClawHoles.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34TetraFaceRuns.lean ======
section


open Set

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

open Classical in
theorem Section34FaceDiskFamily.exists_faceRuns_of_tetra
    (hdata : Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁
      (section34VertexBallImage src f₁) (section34VertexBallImage srcBd f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hdisk : Section34FaceDiskFamily 𝒦 𝒦' (section34VertexBallImage src f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {t : Finset Ea} (ht : t ∈ 𝒦.complex.faces) {a b c d : Ea} (htabcd : t = {a, b, c, d})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {ea eb ec ed : Section34EdgeIndex 𝒦 𝒦'}
    (hea₁ : a ∈ ea.1) (hea₂ : convexHull ℝ (ea.1 : Set Ea) ⊆ segment ℝ a d)
    (heb₁ : b ∈ eb.1) (heb₂ : convexHull ℝ (eb.1 : Set Ea) ⊆ segment ℝ b c)
    (hec₁ : c ∈ ec.1) (hec₂ : convexHull ℝ (ec.1 : Set Ea) ⊆ segment ℝ c a)
    (hed₁ : d ∈ ed.1) (hed₂ : convexHull ℝ (ed.1 : Set Ea) ⊆ segment ℝ d b)
    (hinj : ∀ k l : Fin 4, k ≠ l → ![ec, eb, ed, ea] k ≠ ![ec, eb, ed, ea] l)
    (h12 : section34ClawBall (section34VertexBallImage src f₁) a b c d ∩
        section34ClawBall (section34VertexBallImage src f₁) d c a b =
      ⋃ k, section34SplitDiskImage src f₁ (![ec, eb, ed, ea] k))
    {sacd sabc sbcd sabd : Section34SimplexIndex 𝒦 3} (hsacd : sacd.1 = {a, c, d})
    (hsabc : sabc.1 = {a, b, c}) (hsbcd : sbcd.1 = {b, c, d}) (hsabd : sabd.1 = {a, b, d})
    {chart : OpenPartialHomeomorph M₂ E3}
    (hchart : chart ∈ (plGroupoid 3).maximalAtlas M₂)
    (hVchart : ∀ w : Section34VertexIndex 𝒦 𝒦', Section34Incident w.1 t →
      section34VertexBallImage src f₁ w ⊆ chart.source)
    (hDchart : ∀ s : Section34SimplexIndex 𝒦 3, Section34Incident s.1 t →
      tgtD s ⊆ chart.source) :
    ∃ (pin pout : Fin 4 → M₂) (γ₁ γ₂ : Fin 4 → ℝ → E3),
      (∀ k, pin k ∈ section34SplitDiskImage srcBd f₁ (![ec, eb, ed, ea] (k - 1))) ∧
      (∀ k, pout k ∈ section34SplitDiskImage srcBd f₁ (![ec, eb, ed, ea] k)) ∧
      (∀ k, tgtD (![sacd, sabc, sbcd, sabd] k) ∩
        section34SplitDiskImage src f₁ (![ec, eb, ed, ea] (k - 1)) = {pin k}) ∧
      (∀ k, tgtD (![sacd, sabc, sbcd, sabd] k) ∩
        section34SplitDiskImage src f₁ (![ec, eb, ed, ea] k) = {pout k}) ∧
      (∀ k l, l ≠ k - 1 → l ≠ k → tgtD (![sacd, sabc, sbcd, sabd] k) ∩
        section34SplitDiskImage src f₁ (![ec, eb, ed, ea] l) = ∅) ∧
      (∀ k, tgtDBd (![sacd, sabc, sbcd, sabd] k) =
        tgtD (![sacd, sabc, sbcd, sabd] k) ∩
            section34ClawBall (section34VertexBallImage src f₁) a b c d ∪
          tgtD (![sacd, sabc, sbcd, sabd] k) ∩
            section34ClawBall (section34VertexBallImage src f₁) d c a b) ∧
      (∀ k, tgtD (![sacd, sabc, sbcd, sabd] k) ∩
          section34ClawBall (section34VertexBallImage src f₁) a b c d ∩
        (tgtD (![sacd, sabc, sbcd, sabd] k) ∩
          section34ClawBall (section34VertexBallImage src f₁) d c a b) =
        {pin k, pout k}) ∧
      (∀ k, IsPLHomeomorphOn (γ₁ k) (Icc 0 1)
        (chart '' (tgtD (![sacd, sabc, sbcd, sabd] k) ∩
          section34ClawBall (section34VertexBallImage src f₁) a b c d)) ∧
        γ₁ k 0 = chart (pin k) ∧ γ₁ k 1 = chart (pout k)) ∧
      ∀ k, IsPLHomeomorphOn (γ₂ k) (Icc 0 1)
        (chart '' (tgtD (![sacd, sabc, sbcd, sabd] k) ∩
          section34ClawBall (section34VertexBallImage src f₁) d c a b)) ∧
        γ₂ k 0 = chart (pin k) ∧ γ₂ k 1 = chart (pout k) := by
  classical
  have hcut := hdata.1
  have hf₁ := hdata.2.2.1.2.2.1
  have hmap := hcut.2.2.1
  set V := section34VertexBallImage src f₁
  set B₁ := section34ClawBall V a b c d
  set B₂ := section34ClawBall V d c a b
  have ha : a ∈ t := by rw [htabcd]; simp
  have hb : b ∈ t := by rw [htabcd]; simp
  have hc : c ∈ t := by rw [htabcd]; simp
  have hd : d ∈ t := by rw [htabcd]; simp
  have hvK : ∀ {u : Ea}, u ∈ t → ({u} : Finset Ea) ∈ 𝒦.complex.faces := fun hu =>
    𝒦.complex.down_closed ht (Finset.singleton_subset_iff.mpr hu) (Finset.singleton_nonempty _)
  have hpK : ∀ {u v : Ea}, u ∈ t → v ∈ t → ({u, v} : Finset Ea) ∈ 𝒦.complex.faces := fun hu hv =>
    𝒦.complex.down_closed ht (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv))
      (Finset.insert_nonempty _ _)
  have hB₁c : IsClosed B₁ :=
    (hcut.isPLCellOn_section34ClawBall hf₁ ht ha hb hc hd hab hac hbd had hbc
      hcd hchart hVchart).isCompact.isClosed
  have hB₂c : IsClosed B₂ :=
    (hcut.isPLCellOn_section34ClawBall hf₁ ht hd hc ha hb hcd.symm had.symm hbc.symm
      hbd.symm hac.symm hab hchart hVchart).isCompact.isClosed
  have hsub : B₁ ∪ B₂ ⊆ ⋃ w, V w := by
    refine union_subset (iUnion₂_subset fun w _ => subset_iUnion V w)
      (iUnion₂_subset fun w _ => subset_iUnion V w)
  have hst : ∀ {s : Section34SimplexIndex 𝒦 3}, (s.1 : Set Ea) ⊆ t →
      ∀ w : Section34VertexIndex 𝒦 𝒦', Section34Incident w.1 s.1 → V w ⊆ B₁ ∪ B₂ :=
    fun hs w hw => section34VertexBallImage_subset_clawBall_union hmap ht htabcd
      (hw.trans (convexHull_min (hs.trans (subset_convexHull ℝ _)) (convex_convexHull ℝ _)))
  have hsubt : ∀ {s : Finset Ea} {x y z : Ea}, s = {x, y, z} → x ∈ t → y ∈ t → z ∈ t →
      (s : Set Ea) ⊆ t := by
    intro s x y z hs hx hy hz u hu
    rw [hs] at hu
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  obtain ⟨wa, wa', pa, hwa, -, hpae, hpaa, -, -⟩ :=
    exists_section34VertexIndex_pair_of_mem_edgeIndex ea hea₁
  obtain ⟨wb, wb', pb, hwb, -, hpbe, hpbb, -, -⟩ :=
    exists_section34VertexIndex_pair_of_mem_edgeIndex eb heb₁
  obtain ⟨wc, wc', pc, hwc, -, hpce, hpcc, -, -⟩ :=
    exists_section34VertexIndex_pair_of_mem_edgeIndex ec hec₁
  obtain ⟨wd, wd', pd, hwd, -, hpde, hpdd, -, -⟩ :=
    exists_section34VertexIndex_pair_of_mem_edgeIndex ed hed₁
  have hVa : V wa ⊆ B₁ := fun z hz =>
    mem_iUnion₂.mpr ⟨wa, ⟨a, hwa, Or.inl (left_mem_segment ℝ a b)⟩, hz⟩
  have hVb : V wb ⊆ B₁ := fun z hz =>
    mem_iUnion₂.mpr ⟨wb, ⟨b, hwb, Or.inl (right_mem_segment ℝ a b)⟩, hz⟩
  have hVc : V wc ⊆ B₂ := fun z hz =>
    mem_iUnion₂.mpr ⟨wc, ⟨c, hwc, Or.inl (right_mem_segment ℝ d c)⟩, hz⟩
  have hVd : V wd ⊆ B₂ := fun z hz =>
    mem_iUnion₂.mpr ⟨wd, ⟨d, hwd, Or.inl (left_mem_segment ℝ d c)⟩, hz⟩
  have hwinc : ∀ {w : Section34VertexIndex 𝒦 𝒦'} {u : Ea} {s : Finset Ea}, w.1 = {u} →
      u ∈ s → Section34Incident w.1 s := by
    intro w u s hw hu z hz
    rw [hw, Finset.coe_singleton] at hz
    rw [mem_singleton_iff.mp hz]
    exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hu)
  have hseg : ∀ {e : Section34EdgeIndex 𝒦 𝒦'} {u v x : Ea},
      convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ u v → x ∈ e.1 → x ∈ segment ℝ u v :=
    fun he hx => he (subset_convexHull ℝ _ hx)
  have hmem : ∀ {s : Finset Ea} {x y z u : Ea}, s = {x, y, z} → (u = x ∨ u = y ∨ u = z) →
      u ∈ s := by
    intro s x y z u hs hu
    rw [hs]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hu
  have hnmem : ∀ {s : Finset Ea} {x y z u : Ea}, s = {x, y, z} → u ≠ x → u ≠ y → u ≠ z →
      u ∉ s := by
    intro s x y z u hs hx hy hz hu
    rw [hs] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with h | h | h
    · exact hx h
    · exact hy h
    · exact hz h
  have hDc : ∀ {s : Section34SimplexIndex 𝒦 3}, (s.1 : Set Ea) ⊆ t →
      tgtD s ⊆ chart.source := fun hs =>
    hDchart _ (hs.trans (subset_convexHull ℝ _))
  have hface : ∀ k : Fin 4, ∃ (p q : M₂) (g₁ g₂ : ℝ → E3),
      p ∈ section34SplitDiskImage srcBd f₁ (![ec, eb, ed, ea] (k - 1)) ∧
      q ∈ section34SplitDiskImage srcBd f₁ (![ec, eb, ed, ea] k) ∧
      tgtD (![sacd, sabc, sbcd, sabd] k) ∩
        section34SplitDiskImage src f₁ (![ec, eb, ed, ea] (k - 1)) = {p} ∧
      tgtD (![sacd, sabc, sbcd, sabd] k) ∩
        section34SplitDiskImage src f₁ (![ec, eb, ed, ea] k) = {q} ∧
      (∀ l, l ≠ k - 1 → l ≠ k → tgtD (![sacd, sabc, sbcd, sabd] k) ∩
        section34SplitDiskImage src f₁ (![ec, eb, ed, ea] l) = ∅) ∧
      tgtDBd (![sacd, sabc, sbcd, sabd] k) =
        tgtD (![sacd, sabc, sbcd, sabd] k) ∩ B₁ ∪ tgtD (![sacd, sabc, sbcd, sabd] k) ∩ B₂ ∧
      tgtD (![sacd, sabc, sbcd, sabd] k) ∩ B₁ ∩ (tgtD (![sacd, sabc, sbcd, sabd] k) ∩ B₂) =
        {p, q} ∧
      (IsPLHomeomorphOn g₁ (Icc 0 1)
        (chart '' (tgtD (![sacd, sabc, sbcd, sabd] k) ∩ B₁)) ∧
        g₁ 0 = chart p ∧ g₁ 1 = chart q) ∧
      (IsPLHomeomorphOn g₂ (Icc 0 1)
        (chart '' (tgtD (![sacd, sabc, sbcd, sabd] k) ∩ B₂)) ∧
        g₂ 0 = chart p ∧ g₂ 1 = chart q) := by
    intro k
    fin_cases k
    · obtain ⟨p, q, hp, hq, hDi, hDj, hDo, hDb, hint, ⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩ :=
        hdisk.exists_runs_of_face hdata hB₁c hB₂c hsub h12 sacd
          (hst (hsubt hsacd ha hc hd)) (i := 3) (j := 0) (hinj 3 0 (by decide))
          (SimplicialComplex.section34Incident_of_subset_segment hea₂
            (hmem hsacd (Or.inl rfl))
            (hmem hsacd (Or.inr (Or.inr rfl))))
          (SimplicialComplex.section34Incident_of_subset_segment hec₂
            (hmem hsacd (Or.inr (Or.inl rfl)))
            (hmem hsacd (Or.inl rfl)))
          (fun l h1 h2 => by
            fin_cases l
            · exact absurd rfl h2
            · exact SimplicialComplex.not_section34Incident_of_notMem_left sacd.2.1 (hvK hb) heb₁
                (hnmem hsacd hab.symm hbc hbd)
            · exact SimplicialComplex.not_section34Incident_of_notMem_right
                sacd.2.1 (hpK hd hb) hpde
                (hseg hed₂ hpde) hpdd (hnmem hsacd hab.symm hbc hbd)
            · exact absurd rfl h1)
          (hwinc hwa (hmem hsacd (Or.inl rfl))) (hwinc hwd (hmem hsacd (Or.inr (Or.inr rfl))))
          hVa hVd hchart (hDc (hsubt hsacd ha hc hd))
      exact ⟨p, q, g₁, g₂, hp, hq, hDi, hDj, hDo, hDb, hint, hg₁, hg₂⟩
    · obtain ⟨p, q, hp, hq, hDi, hDj, hDo, hDb, hint, ⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩ :=
        hdisk.exists_runs_of_face hdata hB₁c hB₂c hsub h12 sabc
          (hst (hsubt hsabc ha hb hc)) (i := 0) (j := 1) (hinj 0 1 (by decide))
          (SimplicialComplex.section34Incident_of_subset_segment hec₂
            (hmem hsabc (Or.inr (Or.inr rfl)))
            (hmem hsabc (Or.inl rfl)))
          (SimplicialComplex.section34Incident_of_subset_segment heb₂
            (hmem hsabc (Or.inr (Or.inl rfl)))
            (hmem hsabc (Or.inr (Or.inr rfl))))
          (fun l h1 h2 => by
            fin_cases l
            · exact absurd rfl h1
            · exact absurd rfl h2
            · exact SimplicialComplex.not_section34Incident_of_notMem_left sabc.2.1 (hvK hd) hed₁
                (hnmem hsabc had.symm hbd.symm hcd.symm)
            · exact SimplicialComplex.not_section34Incident_of_notMem_right
                sabc.2.1 (hpK ha hd) hpae
                (hseg hea₂ hpae) hpaa (hnmem hsabc had.symm hbd.symm hcd.symm))
          (hwinc hwa (hmem hsabc (Or.inl rfl))) (hwinc hwc (hmem hsabc (Or.inr (Or.inr rfl))))
          hVa hVc hchart (hDc (hsubt hsabc ha hb hc))
      exact ⟨p, q, g₁, g₂, hp, hq, hDi, hDj, hDo, hDb, hint, hg₁, hg₂⟩
    · obtain ⟨p, q, hp, hq, hDi, hDj, hDo, hDb, hint, ⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩ :=
        hdisk.exists_runs_of_face hdata hB₁c hB₂c hsub h12 sbcd
          (hst (hsubt hsbcd hb hc hd)) (i := 1) (j := 2) (hinj 1 2 (by decide))
          (SimplicialComplex.section34Incident_of_subset_segment heb₂
            (hmem hsbcd (Or.inl rfl))
            (hmem hsbcd (Or.inr (Or.inl rfl))))
          (SimplicialComplex.section34Incident_of_subset_segment hed₂
            (hmem hsbcd (Or.inr (Or.inr rfl)))
            (hmem hsbcd (Or.inl rfl)))
          (fun l h1 h2 => by
            fin_cases l
            · exact SimplicialComplex.not_section34Incident_of_notMem_right
                sbcd.2.1 (hpK hc ha) hpce
                (hseg hec₂ hpce) hpcc (hnmem hsbcd hab hac had)
            · exact absurd rfl h1
            · exact absurd rfl h2
            · exact SimplicialComplex.not_section34Incident_of_notMem_left sbcd.2.1 (hvK ha) hea₁
                (hnmem hsbcd hab hac had))
          (hwinc hwb (hmem hsbcd (Or.inl rfl))) (hwinc hwc (hmem hsbcd (Or.inr (Or.inl rfl))))
          hVb hVc hchart (hDc (hsubt hsbcd hb hc hd))
      exact ⟨p, q, g₁, g₂, hp, hq, hDi, hDj, hDo, hDb, hint, hg₁, hg₂⟩
    · obtain ⟨p, q, hp, hq, hDi, hDj, hDo, hDb, hint, ⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩ :=
        hdisk.exists_runs_of_face hdata hB₁c hB₂c hsub h12 sabd
          (hst (hsubt hsabd ha hb hd)) (i := 2) (j := 3) (hinj 2 3 (by decide))
          (SimplicialComplex.section34Incident_of_subset_segment hed₂
            (hmem hsabd (Or.inr (Or.inr rfl)))
            (hmem hsabd (Or.inr (Or.inl rfl))))
          (SimplicialComplex.section34Incident_of_subset_segment hea₂
            (hmem hsabd (Or.inl rfl))
            (hmem hsabd (Or.inr (Or.inr rfl))))
          (fun l h1 h2 => by
            fin_cases l
            · exact SimplicialComplex.not_section34Incident_of_notMem_left sabd.2.1 (hvK hc) hec₁
                (hnmem hsabd hac.symm hbc.symm hcd)
            · exact SimplicialComplex.not_section34Incident_of_notMem_right
                sabd.2.1 (hpK hb hc) hpbe
                (hseg heb₂ hpbe) hpbb (hnmem hsabd hac.symm hbc.symm hcd)
            · exact absurd rfl h1
            · exact absurd rfl h2)
          (hwinc hwa (hmem hsabd (Or.inl rfl))) (hwinc hwd (hmem hsabd (Or.inr (Or.inr rfl))))
          hVa hVd hchart (hDc (hsubt hsabd ha hb hd))
      exact ⟨p, q, g₁, g₂, hp, hq, hDi, hDj, hDo, hDb, hint, hg₁, hg₂⟩
  choose pin pout γ₁ γ₂ hp hq hDi hDj hDo hDb hint hg₁ hg₂ using hface
  exact ⟨pin, pout, γ₁, γ₂, hp, hq, hDi, hDj, hDo, hDb, hint, hg₁, hg₂⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34TetraFaceRuns.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34TetraPocket.lean ======
section


open Set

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

open Classical in
theorem Section34NormalPlus.exists_isPLBall_of_tetra_in_chart
    (hdata : Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁
      (section34VertexBallImage src f₁) (section34VertexBallImage srcBd f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hdisk : Section34FaceDiskFamily 𝒦 𝒦' (section34VertexBallImage src f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {t : Finset Ea} (ht : t ∈ 𝒦.complex.faces) {a b c d : Ea} (htabcd : t = {a, b, c, d})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {ea eb ec ed : Section34EdgeIndex 𝒦 𝒦'}
    (hea₁ : a ∈ ea.1) (hea₂ : convexHull ℝ (ea.1 : Set Ea) ⊆ segment ℝ a d)
    (hea : ∀ e : Section34EdgeIndex 𝒦 𝒦', a ∈ e.1 →
      convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ a d → e = ea)
    (heb₁ : b ∈ eb.1) (heb₂ : convexHull ℝ (eb.1 : Set Ea) ⊆ segment ℝ b c)
    (heb : ∀ e : Section34EdgeIndex 𝒦 𝒦', b ∈ e.1 →
      convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ b c → e = eb)
    (hec₁ : c ∈ ec.1) (hec₂ : convexHull ℝ (ec.1 : Set Ea) ⊆ segment ℝ c a)
    (hec : ∀ e : Section34EdgeIndex 𝒦 𝒦', c ∈ e.1 →
      convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ c a → e = ec)
    (hed₁ : d ∈ ed.1) (hed₂ : convexHull ℝ (ed.1 : Set Ea) ⊆ segment ℝ d b)
    (hed : ∀ e : Section34EdgeIndex 𝒦 𝒦', d ∈ e.1 →
      convexHull ℝ (e.1 : Set Ea) ⊆ segment ℝ d b → e = ed)
    {sacd sabc sbcd sabd : Section34SimplexIndex 𝒦 3} (hsacd : sacd.1 = {a, c, d})
    (hsabc : sabc.1 = {a, b, c}) (hsbcd : sbcd.1 = {b, c, d}) (hsabd : sabd.1 = {a, b, d})
    {chart : OpenPartialHomeomorph M₂ E3}
    (hchart : chart ∈ (plGroupoid 3).maximalAtlas M₂)
    (hVchart : ∀ w : Section34VertexIndex 𝒦 𝒦', Section34Incident w.1 t →
      section34VertexBallImage src f₁ w ⊆ chart.source)
    (hDchart : ∀ s : Section34SimplexIndex 𝒦 3, Section34Incident s.1 t →
      tgtD s ⊆ chart.source) :
    let C₁ := chart '' section34ClawBall (section34VertexBallImage src f₁) a b c d
    let C₂ := chart '' section34ClawBall (section34VertexBallImage src f₁) d c a b
    let D : Fin 4 → Set E3 := fun k => chart '' tgtD (![sacd, sabc, sbcd, sabd] k)
    ∃ R A Ω : Set E3, IsPLBall 3 R ∧ frontier R = A ∪ (⋃ k, D k) ∪ Ω ∧
      A ⊆ frontier C₁ ∧ Ω ⊆ frontier C₂ ∧
      (∃ qA : (Fin 3 → ℝ) → E3, IsPLHomeomorphOn qA (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) A ∧
        ∀ k, D k ∩ C₁ ⊆ qA '' stdSimplexBoundary 2) ∧
      (∃ qΩ : (Fin 3 → ℝ) → E3, IsPLHomeomorphOn qΩ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Ω ∧
        ∀ k, D k ∩ C₂ ⊆ qΩ '' stdSimplexBoundary 2) ∧
      Ω ∩ C₁ ⊆ A ∧ A ∩ C₂ ⊆ Ω ∧ Disjoint (interior R) (C₁ ∪ C₂) := by
  classical
  have hcut := hdata.1
  have hf₁ := hdata.2.2.1.2.2.1
  obtain ⟨hinj, h12M, hH₁M, hH₂M, hHintM⟩ := hcut.clawBall_holes hf₁ ht htabcd hab hac had
    hbc hbd hcd hea₁ hea₂ hea heb₁ heb₂ heb hec₁ hec₂ hec hed₁ hed₂ hed hchart hVchart
  obtain ⟨pin, pout, γ₁, γ₂, hp, hq, hDi, hDj, hDo, hDbM, hintM, hg₁, hg₂⟩ :=
    hdisk.exists_faceRuns_of_tetra hdata ht htabcd hab hac had hbc hbd hcd hea₁ hea₂ heb₁
      heb₂ hec₁ hec₂ hed₁ hed₂ hinj h12M hsacd hsabc hsbcd hsabd hchart hVchart hDchart
  set V := section34VertexBallImage src f₁
  set B₁ := section34ClawBall V a b c d
  set B₂ := section34ClawBall V d c a b
  let C₁ := chart '' B₁
  let C₂ := chart '' B₂
  let eH : Fin 4 → Section34EdgeIndex 𝒦 𝒦' := ![ec, eb, ed, ea]
  let F : Fin 4 → Section34SimplexIndex 𝒦 3 := ![sacd, sabc, sbcd, sabd]
  let E : Fin 4 → Set M₂ := fun k => section34SplitDiskImage src f₁ (eH k)
  let Eb : Fin 4 → Set M₂ := fun k => section34SplitDiskImage srcBd f₁ (eH k)
  let DH : Fin 4 → Set E3 := fun k => chart '' E k
  let D : Fin 4 → Set E3 := fun k => chart '' tgtD (F k)
  have ha : a ∈ t := by rw [htabcd]; simp
  have hb : b ∈ t := by rw [htabcd]; simp
  have hc : c ∈ t := by rw [htabcd]; simp
  have hd : d ∈ t := by rw [htabcd]; simp
  have hsegt : ∀ {x y : Ea}, x ∈ t → y ∈ t → segment ℝ x y ⊆ convexHull ℝ (t : Set Ea) :=
    fun hx hy => (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hx)
      (subset_convexHull ℝ _ hy)
  have hBc : ∀ x y x' y' : Ea, x ∈ t → y ∈ t → x' ∈ t → y' ∈ t →
      section34ClawBall V x y x' y' ⊆ chart.source := by
    intro x y x' y' hx hy hx' hy' z hz
    obtain ⟨w, ⟨p, hwp, hpc⟩, hzw⟩ := mem_iUnion₂.mp hz
    refine hVchart w ?_ hzw
    rw [Section34Incident, hwp, Finset.coe_singleton, singleton_subset_iff]
    rcases hpc with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact hsegt hx hy h
    · exact hsegt hx hx' h
    · exact hsegt hy hy' h
  have hB₁src : B₁ ⊆ chart.source := hBc a b c d ha hb hc hd
  have hB₂src : B₂ ⊆ chart.source := hBc d c a b hd hc ha hb
  have hB₁M := hcut.isPLCellOn_section34ClawBall hf₁ ht ha hb hc hd hab hac hbd had hbc hcd
    hchart hVchart
  have hB₂M := hcut.isPLCellOn_section34ClawBall hf₁ ht hd hc ha hb hcd.symm had.symm hbc.symm
    hbd.symm hac.symm hab hchart hVchart
  have hB₁closed : IsClosed B₁ := hB₁M.isCompact.isClosed
  obtain ⟨hB₁, hfr₁⟩ := hB₁M.isPLBall_image_chart hchart hB₁src
  obtain ⟨hB₂, hfr₂⟩ := hB₂M.isPLBall_image_chart hchart hB₂src
  have hEsrc : ∀ k, E k ⊆ chart.source :=
    fun k => (hH₁M k).trans (hB₁closed.frontier_subset.trans hB₁src)
  have htri : ∀ {s : Finset Ea} {x y z : Ea}, s = {x, y, z} →
      x ∈ t → y ∈ t → z ∈ t → Section34Incident s t := by
    intro s x y z hs hx hy hz u hu
    rw [hs] at hu
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    · exact subset_convexHull ℝ _ hx
    · exact subset_convexHull ℝ _ hy
    · exact subset_convexHull ℝ _ hz
  have hFt : ∀ k, Section34Incident (F k).1 t := by
    intro k
    fin_cases k
    exacts [htri hsacd ha hc hd, htri hsabc ha hb hc, htri hsbcd hb hc hd, htri hsabd ha hb hd]
  have hDsrc : ∀ k, tgtD (F k) ⊆ chart.source := fun k => hDchart (F k) (hFt k)
  have hinter : ∀ {P Q : Set M₂}, P ⊆ chart.source → Q ⊆ chart.source →
      chart '' (P ∩ Q) = chart '' P ∩ chart '' Q := fun hP hQ => chart.injOn.image_inter hP hQ
  have hdisjImage : ∀ {P Q : Set M₂}, P ⊆ chart.source → Q ⊆ chart.source →
      Disjoint P Q → Disjoint (chart '' P) (chart '' Q) := by
    intro P Q hP hQ hPQ
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hyx' : y = x := chart.injOn (hQ hy) (hP hx) hyx
    exact Set.disjoint_left.mp hPQ hx (hyx' ▸ hy)
  have h12 : C₁ ∩ C₂ = ⋃ k, DH k := by
    change chart '' B₁ ∩ chart '' B₂ = ⋃ k, chart '' E k
    rw [← hinter hB₁src hB₂src, h12M, image_iUnion]
  have hH₁ : ∀ k, DH k ⊆ frontier C₁ := by
    intro k
    rw [← hfr₁]
    exact image_mono (hH₁M k)
  have hH₂ : ∀ k, DH k ⊆ frontier C₂ := by
    intro k
    rw [← hfr₂]
    exact image_mono (hH₂M k)
  have hrHex : ∀ k, ∃ r : (Fin 3 → ℝ) → E3,
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (DH k) ∧
        chart '' Eb k = r '' stdSimplexBoundary 2 := fun k =>
    (hcut.isPLCellOn_splitDiskImage hf₁ (eH k)).exists_isPLHomeomorphOn_image_chart
      hchart (hEsrc k)
  choose rH hrH hrHb using hrHex
  obtain ⟨hD1, -, hD3, hD4, hD5, -⟩ := id hdisk
  have hqDex : ∀ k, ∃ q : (Fin 3 → ℝ) → E3,
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D k) ∧
        chart '' tgtDBd (F k) = q '' stdSimplexBoundary 2 := fun k =>
    (hD1 (F k)).exists_isPLHomeomorphOn_image_chart hchart (hDsrc k)
  choose qD hqD hqDb using hqDex
  have hHdisj : Pairwise fun k l => Disjoint (DH k) (DH l) := fun k l hkl =>
    hdisjImage (hEsrc k) (hEsrc l) (hcut.disjoint_splitDiskImage hf₁.injOn (hinj k l hkl))
  have hHint : ∀ k, DH k \ rH k '' stdSimplexBoundary 2 ⊆ interior (C₁ ∪ C₂) := by
    intro k z hz
    obtain ⟨x, hx, rfl⟩ := hz.1
    have hxb : x ∉ Eb k := fun hxb => hz.2 (hrHb k ▸ mem_image_of_mem chart hxb)
    have hxi : x ∈ interior (B₁ ∪ B₂) := hHintM k ⟨hx, hxb⟩
    have hi : chart '' interior (B₁ ∪ B₂) ⊆ interior (chart '' (B₁ ∪ B₂)) :=
      interior_maximal (image_mono interior_subset)
        (chart.isOpen_image_of_subset_source isOpen_interior
          (interior_subset.trans (union_subset hB₁src hB₂src)))
    rw [image_union] at hi
    exact hi (mem_image_of_mem chart hxi)
  have hne : ∀ {s s' : Section34SimplexIndex 𝒦 3} {u : Ea}, u ∈ s.1 → u ∉ s'.1 →
      s ≠ s' := fun hu hu' h => hu' (h ▸ hu)
  have hmem : ∀ {s : Finset Ea} {x y z u : Ea}, s = {x, y, z} → (u = x ∨ u = y ∨ u = z) →
      u ∈ s := by
    intro s x y z u hs hu
    rw [hs]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hu
  have hnmem : ∀ {s : Finset Ea} {x y z u : Ea}, s = {x, y, z} → u ≠ x → u ≠ y → u ≠ z →
      u ∉ s := by
    intro s x y z u hs hx hy hz hu
    rw [hs] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with h | h | h
    · exact hx h
    · exact hy h
    · exact hz h
  have h01 : sacd ≠ sabc := hne (hmem hsabc (Or.inr (Or.inl rfl)) : b ∈ sabc.1)
    (hnmem hsacd hab.symm hbc hbd) |>.symm
  have h02 : sacd ≠ sbcd := hne (hmem hsacd (Or.inl rfl) : a ∈ sacd.1) (hnmem hsbcd hab hac had)
  have h03 : sacd ≠ sabd := hne (hmem hsacd (Or.inr (Or.inl rfl)) : c ∈ sacd.1)
    (hnmem hsabd hac.symm hbc.symm hcd)
  have h12' : sabc ≠ sbcd := hne (hmem hsabc (Or.inl rfl) : a ∈ sabc.1) (hnmem hsbcd hab hac had)
  have h13 : sabc ≠ sabd := hne (hmem hsabc (Or.inr (Or.inr rfl)) : c ∈ sabc.1)
    (hnmem hsabd hac.symm hbc.symm hcd)
  have h23 : sbcd ≠ sabd := hne (hmem hsbcd (Or.inr (Or.inl rfl)) : c ∈ sbcd.1)
    (hnmem hsabd hac.symm hbc.symm hcd)
  have hFinj : ∀ k l : Fin 4, k ≠ l → F k ≠ F l := by
    intro k l hkl
    fin_cases k <;> fin_cases l
    all_goals first
      | exact absurd rfl hkl
      | exact h01 | exact h01.symm | exact h02 | exact h02.symm | exact h03 | exact h03.symm
      | exact h12' | exact h12'.symm | exact h13 | exact h13.symm | exact h23 | exact h23.symm
  have hDdisj : Pairwise fun k l => Disjoint (D k) (D l) := fun k l hkl =>
    hdisjImage (hDsrc k) (hDsrc l) (hD5 (F k) (F l) (hFinj k l hkl))
  have hγ₁ : ∀ k, IsPLHomeomorphOn (γ₁ k) (Icc 0 1) (D k ∩ C₁) := by
    intro k
    rw [← hinter (hDsrc k) hB₁src]
    exact (hg₁ k).1
  have hγ₂ : ∀ k, IsPLHomeomorphOn (γ₂ k) (Icc 0 1) (D k ∩ C₂) := by
    intro k
    rw [← hinter (hDsrc k) hB₂src]
    exact (hg₂ k).1
  have hDb : ∀ k, qD k '' stdSimplexBoundary 2 = D k ∩ C₁ ∪ D k ∩ C₂ := by
    intro k
    rw [← hqDb k, hDbM k, image_union, hinter (hDsrc k) hB₁src,
      hinter (hDsrc k) hB₂src]
  have hint : ∀ k, D k ∩ C₁ ∩ (D k ∩ C₂) = {chart (pin k), chart (pout k)} := by
    intro k
    rw [← hinter (hDsrc k) hB₁src, ← hinter (hDsrc k) hB₂src,
      ← hinter (inter_subset_left.trans (hDsrc k)) (inter_subset_left.trans (hDsrc k)),
      hintM k, image_pair]
  have hBV : ∀ x y x' y' : Ea, section34ClawBall V x y x' y' ⊆ ⋃ w, V w :=
    fun _ _ _ _ => iUnion₂_subset fun w _ => subset_iUnion V w
  have hDfrM : ∀ (s : Section34SimplexIndex 𝒦 3) {B : Set M₂}, B ⊆ ⋃ w, V w →
      tgtD s ∩ B ⊆ frontier B := by
    intro s B hB z hz
    have hzDb : z ∈ tgtDBd s := by
      rw [← hD3 s]
      exact ⟨hz.1, hB hz.2⟩
    exact ⟨subset_closure hz.2, fun hzi => (hD4 s hzDb).2 (interior_mono hB hzi)⟩
  have hDfr₁ : ∀ k, D k ∩ C₁ ⊆ frontier C₁ := by
    intro k
    rw [← hfr₁, ← hinter (hDsrc k) hB₁src]
    exact image_mono (hDfrM (F k) (hBV _ _ _ _))
  have hDfr₂ : ∀ k, D k ∩ C₂ ⊆ frontier C₂ := by
    intro k
    rw [← hfr₂, ← hinter (hDsrc k) hB₂src]
    exact image_mono (hDfrM (F k) (hBV _ _ _ _))
  have hout : ∀ k, D k ∩ DH k = {γ₁ k 1} := by
    intro k
    rw [← hinter (hDsrc k) (hEsrc k), hDj k, image_singleton, (hg₁ k).2.2]
  have hsub1 : ∀ k : Fin 4, k + 1 - 1 = k := fun k => add_sub_cancel_right k 1
  have hin : ∀ k, D (k + 1) ∩ DH k = {γ₁ (k + 1) 0} := by
    intro k
    rw [← hinter (hDsrc (k + 1)) (hEsrc k), (hg₁ (k + 1)).2.1]
    have hi := hDi (k + 1)
    rw [hsub1 k] at hi
    rw [hi, image_singleton]
  have hfar : ∀ k l, l ≠ k → l + 1 ≠ k → D k ∩ DH l = ∅ := by
    intro k l h1 h2
    have hl : l ≠ k - 1 := fun h => h2 (by rw [h, sub_add_cancel])
    rw [← hinter (hDsrc k) (hEsrc l), hDo k l hl h1, image_empty]
  have hbout : ∀ k, γ₁ k 1 ∈ rH k '' stdSimplexBoundary 2 := by
    intro k
    rw [(hg₁ k).2.2, ← hrHb k]
    exact mem_image_of_mem chart (hq k)
  have hbin : ∀ k, γ₁ (k + 1) 0 ∈ rH k '' stdSimplexBoundary 2 := by
    intro k
    rw [(hg₁ (k + 1)).2.1, ← hrHb k]
    have hi := hp (k + 1)
    rw [hsub1 k] at hi
    exact mem_image_of_mem chart hi
  exact exists_isPLBall_frontier_eq_of_four_disks hB₁ hB₂ hrH hHdisj h12 hH₁ hH₂ hHint
    hqD hDdisj hγ₁ hγ₂ hDb
    (fun k => by rw [(hg₁ k).2.1, (hg₁ k).2.2]; exact hint k)
    (fun k => by rw [(hg₂ k).2.1, (hg₂ k).2.2]; exact hint k)
    hDfr₁ hDfr₂ hout hin hfar hbout hbin

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34TetraPocket.lean ======
