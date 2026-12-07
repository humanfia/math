-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34CollarAvoidance.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SynchronizedSeamSides.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34FillingCornerBoundary.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SynchronizedShellTraces.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CylindricalCollarTrace.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SynchronizedCollarRadius.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SynchronizedFillingEnlargement.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34AnnularCollarExtensionSupport
import Submission.DG.Topology.PiecewiseLinear.Section34CylindricalLocalChart
import Submission.DG.Topology.PiecewiseLinear.Section34CrossingRibbonAnnuli
import Submission.DG.Topology.PiecewiseLinear.Section34ActualSeamCorrection
import Submission.DG.Topology.PiecewiseLinear.Section34CrossingCornerCollarExterior
import Submission.DG.Topology.PiecewiseLinear.Section34FillingCollarRibbonTraces
import Submission.DG.Topology.PiecewiseLinear.Section34CollaredFillingCylinderSquare
import Submission.DG.Topology.PiecewiseLinear.Section34SeamMarkedBandFilling

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CollarAvoidance.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_short_collar_disjoint_of_closed
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S P : Set X} (hS : IsCompact S) {c : ℝ} (hc : 0 < c)
    {ρ : X × ℝ → X} (hρ : ContinuousOn ρ (S ×ˢ Icc (0 : ℝ) c))
    (hρP : MapsTo ρ (S ×ˢ Icc (0 : ℝ) c) P)
    (hzero : ∀ x ∈ S, ρ (x, 0) = x) {u : X → Y} (hu : ContinuousOn u P)
    {Z : Set Y} (hZ : IsClosed Z) (hdis : Disjoint (u '' S) Z) :
    ∃ d : ℝ, 0 < d ∧ d ≤ c ∧ Disjoint ((u ∘ ρ) '' (S ×ˢ Icc (0 : ℝ) d)) Z := by
  have hO : Zᶜ ∈ 𝓝ˢ[univ] (u '' S) := by
    simpa only [nhdsSetWithin, Filter.principal_univ, inf_top_eq] using
      hZ.isOpen_compl.mem_nhdsSet.mpr (disjoint_left.mp hdis)
  obtain ⟨d, hd, hdc, hsmall⟩ := exists_short_product_image_subset_of_compact hS hc
    (hu.comp hρ hρP) (mapsTo_univ _ _)
    (fun x hx => by
      change u (ρ (x, 0)) ∈ u '' S
      rw [hzero x hx]
      exact mem_image_of_mem u hx) hO
  exact ⟨d, hd, hdc, disjoint_left.mpr fun x hx => hsmall hx⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CollarAvoidance.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SynchronizedSeamSides.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCylindricalDiagram.image_base_arc_sides_of_signed_seam_formulas
    {E V M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : V × ℝ → E} {Q A₀ A₁ : Set V} {R P C : Set E}
    (hg : IsCylindricalDiagram g Q R) (hends : ∀ p ∈ Q, g (p, 0) = g (p, 1))
    {u : E → M} (hu : InjOn u P) (hRP : R ⊆ P) (hA₀ : A₀ ⊆ Q) (hA₁ : A₁ ⊆ Q)
    {As Bs F D : Set M}
    (hface₀ : (u ∘ g) '' (A₀ ×ˢ Icc (0 : ℝ) 1) = F)
    (hface₁ : (u ∘ g) '' (A₁ ×ˢ Icc (0 : ℝ) 1) = D)
    (hcontact₀ : As ∩ u '' R = F) (hcontact₁ : Bs ∩ u '' R = D)
    {f : (ℝ × ℝ) × ℝ → E}
    (hfirst : u '' (f '' (section34MarkedRibbon 0 ∪ section34MarkedRibbon 2)) = u '' C ∩ As)
    (hsecond : u '' (f '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3)) = u '' C ∩ Bs)
    {γ : ℝ → V} {e : ℝ} (he : e ≤ 1) (hγ : MapsTo γ (Icc (-e) e) Q)
    {ν : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hν : MapsTo ν (stdSimplexBoundary 2) (stdSimplexBoundary 2)) {a b : Bool}
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
      ν (stdTriangleLoop s) = stdTriangleLoop q → ∀ t ∈ Icc (0 : ℝ) e,
        g (γ t, s) = f (t • fourSpokeModelLeaf (if a then 0 else 2), q))
    (hneg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
      ν (stdTriangleLoop s) = stdTriangleLoop q → ∀ t ∈ Icc (-e) 0,
        g (γ t, s) = f ((-t) • fourSpokeModelLeaf (if b then 1 else 3), q)) :
    γ '' Icc 0 e ⊆ A₀ ∧ γ '' Icc (-e) 0 ⊆ A₁ := by
  have hbase (A : Set V) (S T : Set M) (hAQ : A ⊆ Q)
      (hface : (u ∘ g) '' (A ×ˢ Icc (0 : ℝ) 1) = T) (hcontact : S ∩ u '' R = T)
      {x : V} (hx : x ∈ Q) (hS : u (g (x, 0)) ∈ S) : x ∈ A := by
    have hxR : g (x, 0) ∈ R := hg.image_eq.subset
      (mem_image_of_mem g ⟨hx, by norm_num⟩)
    obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, heq⟩ := hface.symm.subset
      (hcontact.subset ⟨hS, mem_image_of_mem u hxR⟩)
    have hyR : g (y, t) ∈ R := hg.image_eq.subset
      (mem_image_of_mem g ⟨hAQ hy, ht⟩)
    have hxy := hg.fst_eq_of_eq_of_equal_ends hends ⟨hAQ hy, ht⟩ ⟨hx, by norm_num⟩
      (hu (hRP hyR) (hRP hxR) heq)
    change y = x at hxy
    exact hxy ▸ hy
  obtain ⟨q, hq, heq⟩ := stdTriangleLoop_image.symm.subset
    (hν (stdTriangleLoop_image.subset (mem_image_of_mem _ (show (0 : ℝ) ∈ Icc 0 1 by norm_num))))
  have hribbon (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (i : Fin 4) :
      (r • fourSpokeModelLeaf i, q) ∈ section34MarkedRibbon i := by
    refine ⟨?_, hq⟩
    rw [segment_eq_image]
    exact ⟨r, hr, by simp⟩
  constructor
  · rintro _ ⟨t, ht, rfl⟩
    have ht' : t ∈ Icc (-e) e := ⟨by linarith [ht.1, ht.2], ht.2⟩
    apply hbase A₀ As F hA₀ hface₀ hcontact₀ (hγ ht')
    rw [hpos 0 (by norm_num) q hq heq.symm t ht]
    apply (hfirst.subset ?_).2
    apply mem_image_of_mem u
    apply mem_image_of_mem f
    have hm := hribbon t ⟨ht.1, ht.2.trans he⟩ (if a then 0 else 2)
    cases a
    · exact Or.inr hm
    · exact Or.inl hm
  · rintro _ ⟨t, ht, rfl⟩
    have ht' : t ∈ Icc (-e) e := ⟨ht.1, by linarith [ht.1, ht.2]⟩
    apply hbase A₁ Bs D hA₁ hface₁ hcontact₁ (hγ ht')
    rw [hneg 0 (by norm_num) q hq heq.symm t ht]
    apply (hsecond.subset ?_).2
    apply mem_image_of_mem u
    apply mem_image_of_mem f
    have hm := hribbon (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (if b then 1 else 3)
    cases b
    · exact Or.inr hm
    · exact Or.inl hm

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SynchronizedSeamSides.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34FillingCornerBoundary.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem section34_corner_base_subset_incident_spokes (a b : Bool) :
    section34CornerBase a b ⊆
      segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf (if a then 0 else 2)) ∪
        segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf (if b then 1 else 3)) := by
  rintro p (⟨hx, hy⟩ | ⟨hx, hy⟩)
  · left
    rw [mem_segment_zero_prod_iff]
    cases a
    · exact ⟨-p.1, by linarith [hx.2], by linarith [hx.1],
        by simp [fourSpokeModelLeaf], by simpa [fourSpokeModelLeaf] using hy⟩
    · exact ⟨p.1, hx.1, by linarith [hx.2], by simp [fourSpokeModelLeaf],
        by simpa [fourSpokeModelLeaf] using hy⟩
  · right
    rw [mem_segment_zero_prod_iff]
    cases b
    · exact ⟨-p.2, by linarith [hy.2], by linarith [hy.1],
        by simpa [fourSpokeModelLeaf] using hx, by simp [fourSpokeModelLeaf]⟩
    · exact ⟨p.2, hy.1, by linarith [hy.2], by simpa [fourSpokeModelLeaf] using hx,
        by simp [fourSpokeModelLeaf]⟩

theorem section34_corner_base_subset_frontier_of_target_contacts
    {E M : Type*} [TopologicalSpace E]
    {P R C : Set E} {u : E → M} (hu : InjOn u P) (hRP : R ⊆ P)
    (hfrontP : frontier R ⊆ P) {As Bs F D : Set M}
    (hfront : u '' frontier R = D ∪ F) (hF : As ∩ u '' R = F) (hD : Bs ∩ u '' R = D)
    {f : (ℝ × ℝ) × ℝ → E}
    (hfirst : u '' (f '' (section34MarkedRibbon 0 ∪ section34MarkedRibbon 2)) = u '' C ∩ As)
    (hsecond : u '' (f '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3)) = u '' C ∩ Bs)
    (a b : Bool)
    (hquad : f '' (section34CrossingQuadrant a b ×ˢ Icc (0 : ℝ) 1) = C ∩ R) :
    f '' (section34CornerBase a b ×ˢ Icc (0 : ℝ) 1) ⊆ frontier R := by
  rintro x ⟨⟨p, s⟩, ⟨hp, hs⟩, rfl⟩
  have hxR := (hquad.subset
    ⟨(p, s), ⟨section34_corner_base_subset a b hp, hs⟩, rfl⟩).2
  have huDF : u (f (p, s)) ∈ D ∪ F := by
    rcases section34_corner_base_subset_incident_spokes a b hp with hx | hx
    · right
      apply hF.subset
      refine ⟨?_, mem_image_of_mem u hxR⟩
      apply (hfirst.subset ?_).2
      refine ⟨f (p, s), ⟨(p, s), ?_, rfl⟩, rfl⟩
      cases a
      · exact Or.inr ⟨hx, hs⟩
      · exact Or.inl ⟨hx, hs⟩
    · left
      apply hD.subset
      refine ⟨?_, mem_image_of_mem u hxR⟩
      apply (hsecond.subset ?_).2
      refine ⟨f (p, s), ⟨(p, s), ?_, rfl⟩, rfl⟩
      cases b
      · exact Or.inr ⟨hx, hs⟩
      · exact Or.inl ⟨hx, hs⟩
  obtain ⟨z, hz, heq⟩ := hfront.symm.subset huDF
  exact hu (hfrontP hz) (hRP hxR) heq ▸ hz

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34FillingCornerBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SynchronizedShellTraces.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem image_cylinder_region_of_circle_reparametrization
    {A B E : Type*} {F : A × ℝ → E} {f : B × ℝ → E} {η : ℝ → A} {v : ℝ → B}
    {ν : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hν : BijOn ν (stdSimplexBoundary 2) (stdSimplexBoundary 2)) {T : Set ℝ}
    (hformula : ∀ r ∈ T, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
      ν (stdTriangleLoop s) = stdTriangleLoop q → F (η r, s) = f (v r, q)) :
    F '' ((η '' T) ×ˢ Icc (0 : ℝ) 1) = f '' ((v '' T) ×ˢ Icc (0 : ℝ) 1) := by
  apply Subset.antisymm
  · rintro y ⟨⟨p, s⟩, ⟨⟨r, hr, rfl⟩, hs⟩, rfl⟩
    have hz := hν.mapsTo (stdTriangleLoop_image.subset (mem_image_of_mem stdTriangleLoop hs))
    obtain ⟨q, hq, heq⟩ := stdTriangleLoop_image.symm.subset hz
    exact ⟨(v r, q), ⟨mem_image_of_mem v hr, hq⟩, (hformula r hr s hs q hq heq.symm).symm⟩
  · rintro y ⟨⟨p, q⟩, ⟨⟨r, hr, rfl⟩, hq⟩, rfl⟩
    obtain ⟨z, hz, hzq⟩ :=
      hν.surjOn (stdTriangleLoop_image.subset (mem_image_of_mem stdTriangleLoop hq))
    obtain ⟨s, hs, rfl⟩ := stdTriangleLoop_image.symm.subset hz
    exact ⟨(η r, s), ⟨mem_image_of_mem η hr, hs⟩, hformula r hr s hs q hq hzq⟩

theorem synchronized_exterior_shell_ribbon_formulas
    {E : Type*} {g H f : (ℝ × ℝ) × ℝ → E} {ρ : E × ℝ → E}
    {γ : ℝ → ℝ × ℝ} {ν : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {L : Set E} {c e : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hce : c / 2 ≤ e)
    (a b : Bool)
    (hγ : MapsTo γ (Icc (-e) e) (frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)))
    (hshell : ∀ p ∈ frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1),
      ∀ r ∈ Icc (0 : ℝ) c, ∀ s ∈ Icc (0 : ℝ) 1,
        H (section34SquareShellFlatten c (p, r), s) = ρ (g (p, s), r))
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
      ν (stdTriangleLoop s) = stdTriangleLoop q →
      ∀ t ∈ Icc (0 : ℝ) e, g (γ t, s) = f (t • fourSpokeModelLeaf (if a then 0 else 2), q))
    (hneg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
      ν (stdTriangleLoop s) = stdTriangleLoop q → ∀ t ∈ Icc (-e) 0,
        g (γ t, s) = f ((-t) • fourSpokeModelLeaf (if b then 1 else 3), q))
    (hfeet : ∀ r ∈ Icc (0 : ℝ) c, ∀ q ∈ Icc (0 : ℝ) 1,
      f ((0, if b then r / 2 else -r / 2), q) ∈ L ∧
        f ((if a then r / 2 else -r / 2, 0), q) ∈ L)
    (hread : ∀ p ∈ section34CornerBase a b, ∀ q ∈ Icc (0 : ℝ) 1,
      f (p, q) ∈ L → ∀ r ∈ Icc (0 : ℝ) c,
        ρ (f (p, q), r) = f (section34CornerExteriorPush a b (p, r), q)) :
    ∀ r ∈ Icc (0 : ℝ) c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
      ν (stdTriangleLoop s) = stdTriangleLoop q →
      H (section34SquareShellFlatten c (γ (-r / 2), r), s) =
        f ((if a then -r / 2 else r / 2, 0), q) ∧
      H (section34SquareShellFlatten c (γ (r / 2), r), s) =
        f ((0, if b then -r / 2 else r / 2), q) := by
  intro r hr s hs q hq heq
  have he : 0 ≤ e := (div_nonneg hc (by norm_num)).trans hce
  have htp : r / 2 ∈ Icc (0 : ℝ) e := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have htn : -r / 2 ∈ Icc (-e) 0 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hp : (0, if b then r / 2 else -r / 2) ∈ section34CornerBase a b := by
    right
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_prod,
      mem_singleton_iff, mem_Icc, true_and] <;> constructor <;> linarith [hr.1, hr.2]
  have hn : (if a then r / 2 else -r / 2, 0) ∈ section34CornerBase a b := by
    left
    cases a <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_prod,
      mem_singleton_iff, mem_Icc, and_true] <;> constructor <;> linarith [hr.1, hr.2]
  have hnegFoot : (-(-r / 2)) • fourSpokeModelLeaf (if b then 1 else 3) =
      (0, if b then r / 2 else -r / 2) := by
    cases b <;> simp [fourSpokeModelLeaf]
    ring
  have hposFoot : (r / 2) • fourSpokeModelLeaf (if a then 0 else 2) =
      (if a then r / 2 else -r / 2, 0) := by
    cases a <;> simp [fourSpokeModelLeaf]
    ring
  constructor
  · rw [hshell _ (hγ ⟨htn.1, htn.2.trans he⟩) r hr s hs,
      hneg s hs q hq heq _ htn, hnegFoot, hread _ hp q hq (hfeet r hr q hq).1 r hr]
    congr 1
    apply Prod.ext
    · apply Prod.ext <;> cases a <;> cases b <;>
        simp [section34CornerExteriorPush, section34CornerPush] <;> ring
    · rfl
  · rw [hshell _ (hγ ⟨(neg_nonpos.mpr he).trans htp.1, htp.2⟩) r hr s hs,
      hpos s hs q hq heq _ htp, hposFoot, hread _ hn q hq (hfeet r hr q hq).2 r hr]
    congr 1
    apply Prod.ext
    · apply Prod.ext <;> cases a <;> cases b <;>
        simp [section34CornerExteriorPush, section34CornerPush] <;> ring
    · rfl

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SynchronizedShellTraces.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CylindricalCollarTrace.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem cylindrical_trace_of_collar_level_traces
    {E M X ι : Type*} {u : E → M} {ρ : E × ℝ → E} {F : X × ℝ → M}
    {R W S : Set E} {A : Set M} {B : Set X} {η : ι → ℝ → X} {c : ℝ}
    (hSR : S ⊆ R) (hW : ρ '' (S ×ˢ Icc (0 : ℝ) c) = W)
    (hzero : ∀ x ∈ S, ρ (x, 0) = x)
    (htrace : u '' R ∩ A = F '' (B ×ˢ Icc (0 : ℝ) 1)) (hcore : ∀ k, η k 0 ∈ B)
    (hlevels : ∀ t ∈ Ioc (0 : ℝ) c, (u ∘ ρ) '' (S ×ˢ {t}) ∩ A =
      ⋃ k, F '' ({η k t} ×ˢ Icc (0 : ℝ) 1)) :
    u '' (R ∪ W) ∩ A = F '' ((B ∪ ⋃ k, η k '' Icc (0 : ℝ) c) ×ˢ Icc (0 : ℝ) 1) := by
  have hbase : u '' R ∩ A ⊆
      F '' ((B ∪ ⋃ k, η k '' Icc (0 : ℝ) c) ×ˢ Icc (0 : ℝ) 1) := by
    rw [htrace]
    exact image_mono (prod_mono_left subset_union_left)
  apply Subset.antisymm
  · rintro y ⟨⟨x, hx, rfl⟩, hxA⟩
    rcases hx with hx | hx
    · exact hbase ⟨mem_image_of_mem u hx, hxA⟩
    · obtain ⟨⟨p, t⟩, ⟨hp, ht⟩, rfl⟩ := hW.symm.subset hx
      by_cases ht0 : t = 0
      · rw [ht0, hzero p hp] at hxA ⊢
        exact hbase ⟨mem_image_of_mem u (hSR hp), hxA⟩
      · have htp : t ∈ Ioc (0 : ℝ) c := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
        have hm := (hlevels t htp).subset
          ⟨⟨(p, t), ⟨hp, rfl⟩, rfl⟩, hxA⟩
        obtain ⟨k, ⟨⟨q, s⟩, ⟨hq, hs⟩, heq⟩⟩ := mem_iUnion.mp hm
        refine ⟨(q, s), ⟨Or.inr (mem_iUnion.mpr ⟨k, ?_⟩), hs⟩, heq⟩
        exact ⟨t, ht, hq.symm⟩
  · rintro y ⟨⟨q, s⟩, ⟨hq, hs⟩, rfl⟩
    rcases hq with hq | hq
    · obtain ⟨hyR, hyA⟩ := htrace.symm.subset (mem_image_of_mem F ⟨hq, hs⟩)
      exact ⟨image_mono subset_union_left hyR, hyA⟩
    · obtain ⟨k, ⟨t, ht, rfl⟩⟩ := mem_iUnion.mp hq
      by_cases ht0 : t = 0
      · subst t
        obtain ⟨hyR, hyA⟩ := htrace.symm.subset (mem_image_of_mem F ⟨hcore k, hs⟩)
        exact ⟨image_mono subset_union_left hyR, hyA⟩
      · have htp : t ∈ Ioc (0 : ℝ) c := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
        have hm := (hlevels t htp).symm.subset
          (mem_iUnion.mpr ⟨k, (η k t, s), ⟨rfl, hs⟩, rfl⟩)
        obtain ⟨⟨⟨p, r⟩, ⟨hp, hr⟩, heq⟩, hyA⟩ := hm
        have hrt : r = t := hr
        subst r
        exact ⟨⟨ρ (p, t), Or.inr (hW.subset (mem_image_of_mem ρ ⟨hp, ht⟩)), heq⟩, hyA⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CylindricalCollarTrace.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SynchronizedCollarRadius.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_common_seam_collar_radius
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Fin 2 → (ℝ × ℝ) × ℝ → E} {C : Fin 2 → Set E} {S L : Set E}
    (hf : ∀ k, IsCylindricalDiagram (f k) spliceSquare (C k)) (a b : Fin 2 → Bool)
    (hbase : ∀ k, f k '' (section34CornerBase (a k) (b k) ×ˢ Icc (0 : ℝ) 1) ⊆ S)
    (hL : ∀ k, L ∈ 𝓝ˢ[S] (f k '' section34MarkedAxis))
    {c : ℝ} (hc : 0 < c) (e : Fin 2 → ℝ) (he : ∀ k, 0 < e k) :
    ∃ d : ℝ, 0 < d ∧ d ≤ c ∧ d ≤ 1 ∧ (∀ k, d / 2 ≤ e k) ∧
      ∀ k r, r ∈ Icc (0 : ℝ) d → ∀ s ∈ Icc (0 : ℝ) 1,
        f k ((0, if b k then r / 2 else -r / 2), s) ∈ L ∧
          f k ((if a k then r / 2 else -r / 2, 0), s) ∈ L := by
  choose δ hδ hδ1 hshort using fun k =>
    (hf k).exists_short_corner_strip_in_neighborhood (a k) (b k) (hbase k) (hL k)
  let d := min c (min (min (δ 0) (δ 1)) (2 * min (e 0) (e 1)))
  have hd : 0 < d := lt_min hc
    (lt_min (lt_min (hδ 0) (hδ 1)) (mul_pos (by norm_num) (lt_min (he 0) (he 1))))
  have hdc : d ≤ c := min_le_left _ _
  have hdδ (k : Fin 2) : d ≤ δ k := by
    have hh : d ≤ min (δ 0) (δ 1) :=
      (min_le_right c _).trans (min_le_left (min (δ 0) (δ 1)) _)
    fin_cases k
    · exact hh.trans (min_le_left _ _)
    · exact hh.trans (min_le_right _ _)
  have hde (k : Fin 2) : d / 2 ≤ e k := by
    have hh : d ≤ 2 * min (e 0) (e 1) :=
      (min_le_right c _).trans (min_le_right (min (δ 0) (δ 1)) _)
    fin_cases k
    · change d / 2 ≤ e 0
      linarith [min_le_left (e 0) (e 1)]
    · change d / 2 ≤ e 1
      linarith [min_le_right (e 0) (e 1)]
  refine ⟨d, hd, hdc, (hdδ 0).trans (hδ1 0), hde, ?_⟩
  intro k r hr s hs
  have hp₀ : (0, if b k then (1 : ℝ) / 2 else -1 / 2) ∈
      section34CornerBase (a k) (b k) := by
    right
    cases b k <;> norm_num
  have hp₁ : (if a k then (1 : ℝ) / 2 else -1 / 2, 0) ∈
      section34CornerBase (a k) (b k) := by
    left
    cases a k <;> norm_num
  have hh₀ := hshort k _ hp₀ s hs r ⟨hr.1, hr.2.trans (hdδ k)⟩
  have hh₁ := hshort k _ hp₁ s hs r ⟨hr.1, hr.2.trans (hdδ k)⟩
  constructor
  · cases hb : b k <;>
      simpa [hb, Prod.smul_mk, smul_eq_mul, div_eq_mul_inv] using hh₀
  · cases ha : a k <;>
      simpa [ha, Prod.smul_mk, smul_eq_mul, div_eq_mul_inv] using hh₁

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SynchronizedCollarRadius.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SynchronizedFillingEnlargement.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem Section34SeamMarkedBandFilling.exists_synchronized_enlargement_avoiding
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {Cc Cp Cq As Bs S T D F J₀ J₁ : Set M}
    (h : Section34SeamMarkedBandFilling Cc Cp Cq As Bs S T D F J₀ J₁)
    {Z : Set M} (hZ : IsClosed Z) (hZsheet : Z ⊆ As ∪ Bs)
    (hZfaces : Disjoint Z (D ∪ F)) :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → M)
      (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
      (g H : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3))
      (a : Fin 2 → ℝ × ℝ) (A₀ A₁ : Set (ℝ × ℝ)) (δ₀ δ₁ : ℝ → ℝ × ℝ)
      (C : Fin 2 → Set (EuclideanSpace ℝ (Fin 3)))
      (f : Fin 2 → (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)) (α β : Fin 2 → Bool)
      (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
      (L W : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ)
      (θ : Fin 2 → ℝ × ℝ → ℝ × ℝ) (e : Fin 2 → ℝ)
      (ν : Fin 2 → (Fin 3 → ℝ) → (Fin 3 → ℝ)),
      let Q := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
      let Q' := Icc (-c) (1 + c) ×ˢ Icc (-c) (1 + c)
      let γ := fun k t => θ k (t / 2 + 1 / 2, 0)
      let η₀ := fun k r => section34SquareShellFlatten c (γ k (-r / 2), r)
      let η₁ := fun k r => section34SquareShellFlatten c (γ k (r / 2), r)
      (IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧ u '' P = Cc ∧
      R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 R ∧ R.space ⊆ P ∧
      IsCylindricalDiagram g Q R.space ∧ (∀ p ∈ Q, g (p, 0) = g (p, 1)) ∧
      frontier R.space = g '' (frontier Q ×ˢ Icc (0 : ℝ) 1) ∧
      IsPLHomeomorphOn δ₀ (Icc 0 1) A₀ ∧ IsPLHomeomorphOn δ₁ (Icc 0 1) A₁ ∧
      δ₀ 0 = a 0 ∧ δ₀ 1 = a 1 ∧ δ₁ 0 = a 0 ∧ δ₁ 1 = a 1 ∧
      A₀ ∪ A₁ = frontier Q ∧ A₀ ∩ A₁ = {a 0, a 1} ∧
      (u ∘ g) '' (A₀ ×ˢ Icc (0 : ℝ) 1) = F ∧
      (u ∘ g) '' (A₁ ×ˢ Icc (0 : ℝ) 1) = D ∧
      Disjoint (C 0) (C 1) ∧
      (∀ k, IsCylindricalDiagram (f k) spliceSquare (C k) ∧ C k ⊆ P ∧
        (∀ p ∈ spliceSquare, f k (p, 0) = f k (p, 1)) ∧
        u '' (f k '' section34MarkedAxis) = ![J₀, J₁] k) ∧
      0 < c ∧ c ≤ 1 ∧ (R.space ∪ W) ⊆ interior P ∧ u '' (R.space ∪ W) ⊆ interior S ∧
      IsPLHomeomorphOn ρ (frontier R.space ×ˢ Icc (0 : ℝ) c) W ∧
      (∀ x ∈ frontier R.space, ρ (x, 0) = x) ∧ W ∩ R.space = frontier R.space ∧
      IsCylindricalDiagram H Q' (R.space ∪ W) ∧
      (∀ p ∈ Q', H (p, 0) = H (p, 1)) ∧ EqOn H g (Q ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ p ∈ frontier Q, ∀ r ∈ Icc (0 : ℝ) c, ∀ s ∈ Icc (0 : ℝ) 1,
        H (section34SquareShellFlatten c (p, r), s) = ρ (g (p, s), r)) ∧
      (∀ k, IsPLHomeomorphOn (θ k) Q Q ∧ θ k (1 / 2, 0) = a k ∧
        0 < e k ∧ e k ≤ 1 / 2 ∧ c / 2 ≤ e k ∧
        IsPLHomeomorphOn (ν k) (stdSimplexBoundary 2) (stdSimplexBoundary 2) ∧
        MapsTo (γ k) (Icc (-e k) (e k)) (frontier Q) ∧
        γ k '' Icc (0 : ℝ) (e k) ⊆ A₀ ∧ γ k '' Icc (-e k) 0 ⊆ A₁ ∧
        (u ∘ g) '' ({a k} ×ˢ Icc (0 : ℝ) 1) = ![J₀, J₁] k ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
          ν k (stdTriangleLoop s) = stdTriangleLoop q → ∀ t ∈ Icc (0 : ℝ) (e k),
          g (γ k t, s) = f k (t • fourSpokeModelLeaf (if α k then 0 else 2), q)) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
          ν k (stdTriangleLoop s) = stdTriangleLoop q → ∀ t ∈ Icc (-e k) 0,
          g (γ k t, s) = f k ((-t) • fourSpokeModelLeaf (if β k then 1 else 3), q)) ∧
      (∀ k r, r ∈ Icc (0 : ℝ) c → ∀ s ∈ Icc (0 : ℝ) 1,
        f k ((0, if β k then r / 2 else -r / 2), s) ∈ L ∧
          f k ((if α k then r / 2 else -r / 2, 0), s) ∈ L) ∧
      (∀ k r, r ∈ Icc (0 : ℝ) c → ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ q ∈ Icc (0 : ℝ) 1, ν k (stdTriangleLoop s) = stdTriangleLoop q →
          H (η₀ k r, s) = f k ((if α k then -r / 2 else r / 2, 0), q) ∧
          H (η₁ k r, s) = f k ((0, if β k then -r / 2 else r / 2), q)) ∧
      u '' (R.space ∪ W) ∩ As =
        (u ∘ H) '' ((A₀ ∪ ⋃ k, η₀ k '' Icc (0 : ℝ) c) ×ˢ Icc (0 : ℝ) 1) ∧
      u '' (R.space ∪ W) ∩ Bs =
        (u ∘ H) '' ((A₁ ∪ ⋃ k, η₁ k '' Icc (0 : ℝ) c) ×ˢ Icc (0 : ℝ) 1)) ∧
      Disjoint (u '' (R.space ∪ W)) Z := by
  obtain ⟨P, u, R, g₀, a, A₀, A₁, δ₀, δ₁, hP, hu, hcell, hRfin, hR, hRP, -, -,
    -, -, hfront, -, hfirst, hsecond, -, -, ha, -, -, -, hδ₀, hδ₁, hδ₀₀, hδ₀₁,
    hδ₁₀, hδ₁₁, hcover, hinter, -, -, C, f, α, β, hCdis, -, hfamily,
    c₀, L, W₀, ρ, _, -, -, -, -, -, hsupport₀, hc₀, -, _, _, -, _, hLnhds, _, _, hWP₀,
    _, hρ₀, hzero, hWR₀, _, hread, _, hlevels, Hc, θ, e, ν, -, hg, hends, hface₀,
    hface₁, hPg, hframe⟩ := h
  let _ : Finite R.faces := hRfin.to_subtype
  let Q := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let g := Hc ∘ g₀
  have hRclosed : IsClosed R.space := (isPolyhedron_space R).isClosed
  have hfrontP := hRclosed.frontier_subset.trans hRP
  have hRint : R.space ⊆ interior P := by
    intro x hx
    by_cases hi : x ∈ interior R.space
    · exact interior_mono hRP hi
    · have hxfront : x ∈ frontier R.space := ⟨subset_closure hx, hi⟩
      exact hWP₀ ((hWR₀.symm ▸ hxfront).1)
  have hbase (k : Fin 2) :
      f k '' (section34CornerBase (α k) (β k) ×ˢ Icc (0 : ℝ) 1) ⊆ frontier R.space :=
    section34_corner_base_subset_frontier_of_target_contacts hu.injOn hRP hfrontP
      hfront hfirst hsecond (hfamily k).2.2.2.2.2.1 (hfamily k).2.2.2.2.2.2.1
      (α k) (β k) (hfamily k).2.2.2.2.2.2.2.2.2.2
  have hLn (k : Fin 2) : L.space ∈ 𝓝ˢ[frontier R.space] (f k '' section34MarkedAxis) := by
    rw [nhdsSetWithin, Filter.mem_inf_principal, mem_nhdsSet_iff_forall]
    intro x hx
    apply Filter.mem_inf_principal.mp
    apply hLnhds x
    fin_cases k
    · exact Or.inl hx
    · exact Or.inr hx
  have hRZ : Disjoint (u '' R.space) Z := by
    apply disjoint_left.mpr
    intro x hx hxZ
    apply disjoint_left.mp hZfaces hxZ
    rcases hZsheet hxZ with hA | hB
    · exact Or.inr (hfirst ▸ ⟨hA, hx⟩)
    · exact Or.inl (hsecond ▸ ⟨hB, hx⟩)
  obtain ⟨c₁, hc₁, hc₁c, hcollarZ⟩ := exists_short_collar_disjoint_of_closed
    (isPolyhedron_space R).frontier.isCompact hc₀ hρ₀.isPiecewiseAffineOn.continuousOn
    (hρ₀.bijOn.mapsTo.mono_right (hWP₀.trans interior_subset)) hzero hu.continuousOn hZ
    (hRZ.mono_left (image_mono hRclosed.frontier_subset))
  obtain ⟨c, hc, hcc₁, hc1, hce, hfeet⟩ := exists_common_seam_collar_radius
    (fun k => (hfamily k).2.2.1) α β hbase hLn hc₁ e (fun k => (hframe k).2.2.1)
  have hcc := hcc₁.trans hc₁c
  have hsmall : frontier R.space ×ˢ Icc (0 : ℝ) c ⊆
      frontier R.space ×ˢ Icc (0 : ℝ) c₀ := prod_mono_right (Icc_subset_Icc le_rfl hcc)
  let W := ρ '' (frontier R.space ×ˢ Icc (0 : ℝ) c)
  have hρ : IsPLHomeomorphOn ρ (frontier R.space ×ˢ Icc (0 : ℝ) c) W :=
    hρ₀.restrict ((isPolyhedron_space R).frontier.prod isHPolytope_Icc.isPolyhedron) hsmall
  have hWW : W ⊆ W₀ := (image_mono hsmall).trans hρ₀.image_eq.subset
  have hWZ : Disjoint (u '' W) Z := by
    rw [show W = ρ '' (frontier R.space ×ˢ Icc (0 : ℝ) c) from rfl, ← image_comp]
    exact hcollarZ.mono_left
      (image_mono (prod_mono_right (Icc_subset_Icc le_rfl hcc₁)))
  have havoid : Disjoint (u '' (R.space ∪ W)) Z := by
    rw [image_union]
    exact hRZ.union_left hWZ
  have hWR : W ∩ R.space = frontier R.space := by
    apply Subset.antisymm ((inter_subset_inter_left _ hWW).trans hWR₀.subset)
    intro x hx
    exact ⟨hzero x hx ▸ hρ.bijOn.mapsTo ⟨hx, by constructor <;> linarith⟩,
      hRclosed.frontier_subset hx⟩
  have hAQ : A₀ ⊆ Q :=
    (subset_union_left.trans hcover.subset).trans
      isPLBall_unit_square.isPolyhedron.isClosed.frontier_subset
  have hBQ : A₁ ⊆ Q :=
    (subset_union_right.trans hcover.subset).trans
      isPLBall_unit_square.isPolyhedron.isClosed.frontier_subset
  have hside : frontier R.space = g '' (frontier Q ×ˢ Icc (0 : ℝ) 1) := by
    apply (hu.injOn.image_eq_image_iff hfrontP
      (((image_mono (prod_mono_left
        isPLBall_unit_square.isPolyhedron.isClosed.frontier_subset)).trans
          hg.image_eq.subset).trans hRP)).mp
    rw [hfront, ← hcover, union_prod, image_union, image_union, ← image_comp, ← image_comp,
      hface₀, hface₁, union_comm]
  obtain ⟨_, H, hH, hHends, hHeq, hshell⟩ :=
    hg.exists_expanded_square_of_outward_collar hends hside hc hρ hzero hWR
  let γ := fun k t => θ k (t / 2 + 1 / 2, 0)
  let η₀ := fun k r => section34SquareShellFlatten c (γ k (-r / 2), r)
  let η₁ := fun k r => section34SquareShellFlatten c (γ k (r / 2), r)
  have hγ (k : Fin 2) : MapsTo (γ k) (Icc (-e k) (e k)) (frontier Q) := by
    have hθbd : θ k '' frontier Q = frontier Q := by
      obtain ⟨v, hv⟩ := isPLBall_unit_square
      conv_lhs => rw [← hv.image_stdSimplexBoundary_eq_frontier_real_prod, ← image_comp]
      exact (hv.trans (hframe k).1).image_stdSimplexBoundary_eq_frontier_real_prod
    intro t ht
    apply hθbd.subset
    refine ⟨(t / 2 + 1 / 2, 0), ?_, rfl⟩
    rw [frontier_prod_eq, isClosed_Icc.closure_eq, frontier_Icc (zero_le_one' ℝ)]
    refine Or.inl ⟨?_, by simp⟩
    constructor <;> linarith [ht.1, ht.2, (hframe k).2.2.2.1]
  have hγsides (k : Fin 2) := hg.image_base_arc_sides_of_signed_seam_formulas hends
    hu.injOn hRP hAQ hBQ hface₀ hface₁ hfirst hsecond
    (hfamily k).2.2.2.2.2.1 (hfamily k).2.2.2.2.2.2.1
    ((hframe k).2.2.2.1.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
    ((hγ k).mono_right isPLBall_unit_square.isPolyhedron.isClosed.frontier_subset)
    (hframe k).2.2.2.2.1.bijOn.mapsTo (hframe k).2.2.2.2.2.1 (hframe k).2.2.2.2.2.2
  have hshellread (k : Fin 2) := synchronized_exterior_shell_ribbon_formulas hc.le hc1
    (hce k) (α k) (β k) (hγ k) hshell (hframe k).2.2.2.2.2.1
      (hframe k).2.2.2.2.2.2 (hfeet k)
      (fun p hp s hs hL r hr =>
        (hread k p hp s hs hL r ⟨hr.1, hr.2.trans hcc⟩).1)
  have hbaseImage {A : Set (ℝ × ℝ)} (hA : A ⊆ Q) :
      (u ∘ H) '' (A ×ˢ Icc (0 : ℝ) 1) = (u ∘ g) '' (A ×ˢ Icc (0 : ℝ) 1) := by
    rw [image_comp, image_comp, (hHeq.mono (prod_mono_left hA)).image_eq]
  have hcore (k : Fin 2) : η₀ k 0 = a k ∧ η₁ k 0 = a k := by
    have hγzero : γ k 0 = a k := by simpa only [γ, zero_div, zero_add] using (hframe k).2.1
    have haQ := isPLBall_unit_square.isPolyhedron.isClosed.frontier_subset (ha k)
    constructor <;> simp only [η₀, η₁, neg_zero, zero_div, hγzero,
      section34_square_shell_flatten_zero hc.le haQ]
  have hηimage (k : Fin 2) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) c) :
      (u ∘ H) '' ({η₀ k r} ×ˢ Icc (0 : ℝ) 1) =
        (u ∘ f k) '' ({(if α k then -r / 2 else r / 2, 0)} ×ˢ Icc (0 : ℝ) 1) ∧
      (u ∘ H) '' ({η₁ k r} ×ˢ Icc (0 : ℝ) 1) =
        (u ∘ f k) '' ({(0, if β k then -r / 2 else r / 2)} ×ˢ Icc (0 : ℝ) 1) := by
    constructor
    · have hh := image_cylinder_region_of_circle_reparametrization (F := u ∘ H) (f := u ∘ f k)
        (η := η₀ k) (v := fun r => (if α k then -r / 2 else r / 2, 0))
        ((hframe k).2.2.2.2.1.bijOn) (T := {r})
        (fun t ht s hs q hq heq => congrArg u ((hshellread k t (ht.symm ▸ hr) s hs q hq heq).1))
      simpa only [image_singleton] using hh
    · have hh := image_cylinder_region_of_circle_reparametrization (F := u ∘ H) (f := u ∘ f k)
        (η := η₁ k) (v := fun r => (0, if β k then -r / 2 else r / 2))
        ((hframe k).2.2.2.2.1.bijOn) (T := {r})
        (fun t ht s hs q hq heq => congrArg u ((hshellread k t (ht.symm ▸ hr) s hs q hq heq).2))
      simpa only [image_singleton] using hh
  have htraceA : u '' (R.space ∪ W) ∩ As =
      (u ∘ H) '' ((A₀ ∪ ⋃ k, η₀ k '' Icc (0 : ℝ) c) ×ˢ Icc (0 : ℝ) 1) := by
    apply cylindrical_trace_of_collar_level_traces hRclosed.frontier_subset hρ.image_eq hzero
    · rw [inter_comm, hfirst, hbaseImage hAQ, hface₀]
    · intro k
      rw [(hcore k).1]
      fin_cases k
      · exact hδ₀₀ ▸ hδ₀.bijOn.mapsTo (by norm_num : (0 : ℝ) ∈ Icc 0 1)
      · exact hδ₀₁ ▸ hδ₀.bijOn.mapsTo (by norm_num : (1 : ℝ) ∈ Icc 0 1)
    · intro r hr
      rw [(hlevels r ⟨hr.1, hr.2.trans hcc⟩).1]
      apply iUnion_congr
      intro k
      exact (hηimage k r ⟨hr.1.le, hr.2⟩).1.symm
  have htraceB : u '' (R.space ∪ W) ∩ Bs =
      (u ∘ H) '' ((A₁ ∪ ⋃ k, η₁ k '' Icc (0 : ℝ) c) ×ˢ Icc (0 : ℝ) 1) := by
    apply cylindrical_trace_of_collar_level_traces hRclosed.frontier_subset hρ.image_eq hzero
    · rw [inter_comm, hsecond, hbaseImage hBQ, hface₁]
    · intro k
      rw [(hcore k).2]
      fin_cases k
      · exact hδ₁₀ ▸ hδ₁.bijOn.mapsTo (by norm_num : (0 : ℝ) ∈ Icc 0 1)
      · exact hδ₁₁ ▸ hδ₁.bijOn.mapsTo (by norm_num : (1 : ℝ) ∈ Icc 0 1)
    · intro r hr
      rw [(hlevels r ⟨hr.1, hr.2.trans hcc⟩).2]
      apply iUnion_congr
      intro k
      exact (hηimage k r ⟨hr.1.le, hr.2⟩).2.symm
  refine ⟨P, u, R, g, H, a, A₀, A₁, δ₀, δ₁, C, f, α, β, ρ, L.space, W, c, θ, e, ν,
    ?_, havoid⟩
  refine ⟨hP, hu, hcell, hRfin, hR, hRP, hg, hends, hside, hδ₀, hδ₁, hδ₀₀, hδ₀₁, hδ₁₀, hδ₁₁,
    hcover, hinter, hface₀, hface₁, hCdis, ?_, hc, hc1,
    union_subset hRint (hWW.trans hWP₀),
    (image_mono (union_subset_union_right _ hWW)).trans hsupport₀, hρ, hzero, hWR,
    hH, hHends, hHeq, hshell, ?_, hfeet, hshellread, htraceA, htraceB⟩
  · intro k
    exact ⟨(hfamily k).2.2.1, (hfamily k).2.1.trans interior_subset,
      (hfamily k).2.2.2.1, (hfamily k).2.2.2.2.1⟩
  · intro k
    exact ⟨(hframe k).1, (hframe k).2.1, (hframe k).2.2.1, (hframe k).2.2.2.1,
      hce k, (hframe k).2.2.2.2.1, hγ k, (hγsides k).1, (hγsides k).2, hPg k,
      (hframe k).2.2.2.2.2.1, (hframe k).2.2.2.2.2.2⟩

open Classical in
theorem Section34SeamMarkedBandFilling.exists_synchronized_enlargement
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {Cc Cp Cq As Bs S T D F J₀ J₁ : Set M}
    (h : Section34SeamMarkedBandFilling Cc Cp Cq As Bs S T D F J₀ J₁) :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → M)
      (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
      (g H : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3))
      (a : Fin 2 → ℝ × ℝ) (A₀ A₁ : Set (ℝ × ℝ)) (δ₀ δ₁ : ℝ → ℝ × ℝ)
      (C : Fin 2 → Set (EuclideanSpace ℝ (Fin 3)))
      (f : Fin 2 → (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)) (α β : Fin 2 → Bool)
      (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
      (L W : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ)
      (θ : Fin 2 → ℝ × ℝ → ℝ × ℝ) (e : Fin 2 → ℝ)
      (ν : Fin 2 → (Fin 3 → ℝ) → (Fin 3 → ℝ)),
      let Q := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
      let Q' := Icc (-c) (1 + c) ×ˢ Icc (-c) (1 + c)
      let γ := fun k t => θ k (t / 2 + 1 / 2, 0)
      let η₀ := fun k r => section34SquareShellFlatten c (γ k (-r / 2), r)
      let η₁ := fun k r => section34SquareShellFlatten c (γ k (r / 2), r)
      IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧ u '' P = Cc ∧
      R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 R ∧ R.space ⊆ P ∧
      IsCylindricalDiagram g Q R.space ∧ (∀ p ∈ Q, g (p, 0) = g (p, 1)) ∧
      frontier R.space = g '' (frontier Q ×ˢ Icc (0 : ℝ) 1) ∧
      IsPLHomeomorphOn δ₀ (Icc 0 1) A₀ ∧ IsPLHomeomorphOn δ₁ (Icc 0 1) A₁ ∧
      δ₀ 0 = a 0 ∧ δ₀ 1 = a 1 ∧ δ₁ 0 = a 0 ∧ δ₁ 1 = a 1 ∧
      A₀ ∪ A₁ = frontier Q ∧ A₀ ∩ A₁ = {a 0, a 1} ∧
      (u ∘ g) '' (A₀ ×ˢ Icc (0 : ℝ) 1) = F ∧
      (u ∘ g) '' (A₁ ×ˢ Icc (0 : ℝ) 1) = D ∧
      Disjoint (C 0) (C 1) ∧
      (∀ k, IsCylindricalDiagram (f k) spliceSquare (C k) ∧ C k ⊆ P ∧
        (∀ p ∈ spliceSquare, f k (p, 0) = f k (p, 1)) ∧
        u '' (f k '' section34MarkedAxis) = ![J₀, J₁] k) ∧
      0 < c ∧ c ≤ 1 ∧ (R.space ∪ W) ⊆ interior P ∧ u '' (R.space ∪ W) ⊆ interior S ∧
      IsPLHomeomorphOn ρ (frontier R.space ×ˢ Icc (0 : ℝ) c) W ∧
      (∀ x ∈ frontier R.space, ρ (x, 0) = x) ∧ W ∩ R.space = frontier R.space ∧
      IsCylindricalDiagram H Q' (R.space ∪ W) ∧
      (∀ p ∈ Q', H (p, 0) = H (p, 1)) ∧ EqOn H g (Q ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ p ∈ frontier Q, ∀ r ∈ Icc (0 : ℝ) c, ∀ s ∈ Icc (0 : ℝ) 1,
        H (section34SquareShellFlatten c (p, r), s) = ρ (g (p, s), r)) ∧
      (∀ k, IsPLHomeomorphOn (θ k) Q Q ∧ θ k (1 / 2, 0) = a k ∧
        0 < e k ∧ e k ≤ 1 / 2 ∧ c / 2 ≤ e k ∧
        IsPLHomeomorphOn (ν k) (stdSimplexBoundary 2) (stdSimplexBoundary 2) ∧
        MapsTo (γ k) (Icc (-e k) (e k)) (frontier Q) ∧
        γ k '' Icc (0 : ℝ) (e k) ⊆ A₀ ∧ γ k '' Icc (-e k) 0 ⊆ A₁ ∧
        (u ∘ g) '' ({a k} ×ˢ Icc (0 : ℝ) 1) = ![J₀, J₁] k ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
          ν k (stdTriangleLoop s) = stdTriangleLoop q → ∀ t ∈ Icc (0 : ℝ) (e k),
          g (γ k t, s) = f k (t • fourSpokeModelLeaf (if α k then 0 else 2), q)) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
          ν k (stdTriangleLoop s) = stdTriangleLoop q → ∀ t ∈ Icc (-e k) 0,
          g (γ k t, s) = f k ((-t) • fourSpokeModelLeaf (if β k then 1 else 3), q)) ∧
      (∀ k r, r ∈ Icc (0 : ℝ) c → ∀ s ∈ Icc (0 : ℝ) 1,
        f k ((0, if β k then r / 2 else -r / 2), s) ∈ L ∧
          f k ((if α k then r / 2 else -r / 2, 0), s) ∈ L) ∧
      (∀ k r, r ∈ Icc (0 : ℝ) c → ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ q ∈ Icc (0 : ℝ) 1, ν k (stdTriangleLoop s) = stdTriangleLoop q →
          H (η₀ k r, s) = f k ((if α k then -r / 2 else r / 2, 0), q) ∧
          H (η₁ k r, s) = f k ((0, if β k then -r / 2 else r / 2), q)) ∧
      u '' (R.space ∪ W) ∩ As =
        (u ∘ H) '' ((A₀ ∪ ⋃ k, η₀ k '' Icc (0 : ℝ) c) ×ˢ Icc (0 : ℝ) 1) ∧
      u '' (R.space ∪ W) ∩ Bs =
        (u ∘ H) '' ((A₁ ∪ ⋃ k, η₁ k '' Icc (0 : ℝ) c) ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨P, u, R, g, H, a, A₀, A₁, δ₀, δ₁, C, f, α, β, ρ, L, W, c, θ, e, ν,
    hdata, -⟩ := h.exists_synchronized_enlargement_avoiding isClosed_empty
      (empty_subset _) (empty_disjoint _)
  exact ⟨P, u, R, g, H, a, A₀, A₁, δ₀, δ₁, C, f, α, β, ρ, L, W, c, θ, e, ν, hdata⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SynchronizedFillingEnlargement.lean ======
