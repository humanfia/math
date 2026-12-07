-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34ActualFillingCollarTraces.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ActualFillingRibbonTraces.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ActualCollaredFillingCylinder.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PairedFillingSeamNeighborhood.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamMarkedBandFilling.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34ActualFillingBoundaryCollar
import Submission.DG.Topology.PiecewiseLinear.Section34CollarSheetLocalization
import Submission.DG.Topology.PiecewiseLinear.Section34FillingCollarRibbonTraces
import Submission.DG.Topology.PiecewiseLinear.Section34CollaredFillingCylinderExpanded
import Submission.DG.Topology.PiecewiseLinear.Section34FaceAlignedBandFilling
import Submission.DG.Topology.PiecewiseLinear.Section34ActualFillingCrossingNeighborhood
import Submission.DG.Topology.PiecewiseLinear.Section34ActualSeamCorrection

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ActualFillingCollarTraces.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem exists_section34_actual_filling_collar_traces
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M₂}
    (hP : IsPLBall 3 P) (hu : IsPLHomeomorphInto 3 u P)
    (hmodel : u '' P = G (ends e).1 '' Cc (ends e).1)
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 3 R)
    (hsolid : IsTopologicalSolidTorus R.space) (hRP : R.space ⊆ P)
    (hRT : u '' R.space ⊆ Tp e) {D F : Set M₂}
    (hfront : u '' frontier R.space = D ∪ F)
    (hcontactA : G (ends e).1 '' CpBd (ends e).1 ∩ u '' R.space = F)
    (hcontactB : G (ends e).2 '' CpBd (ends e).2 ∩ u '' R.space = D)
    {i j : ℕ} (hJDF : Pg e i ∪ Pg e j ⊆ D ∩ F)
    (hfill : Section34FaceAlignedBandFilling
      (G (ends e).1 '' Cc (ends e).1) (G (ends e).1 '' Cp (ends e).1)
      (G (ends e).1 '' CpBd (ends e).1) (G (ends e).2 '' CpBd (ends e).2) (Tp e) D F
      (Pg e i) (Pg e j))
    {C : Fin 2 → Set (EuclideanSpace ℝ (Fin 3))}
    {f : Fin 2 → (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hC : ∀ k, IsPolyhedron (C k)) (hCP : ∀ k, C k ⊆ interior P)
    (hf : ∀ k, IsCylindricalDiagram (f k) spliceSquare (C k))
    (haxis : ∀ k, u '' (f k '' section34MarkedAxis) = ![Pg e i, Pg e j] k)
    (hfirst : ∀ k, u '' (f k '' (section34MarkedRibbon 0 ∪ section34MarkedRibbon 2)) =
      u '' C k ∩ G (ends e).1 '' CpBd (ends e).1)
    (hsecond : ∀ k, u '' (f k '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3)) =
      u '' C k ∩ G (ends e).2 '' CpBd (ends e).2)
    (hpages : ∀ k, ∀ l : Fin 4, u '' (f k '' section34MarkedRibbon l) = u '' C k ∩
      ![G (ends e).1 '' CpBd (ends e).1 ∩ G (ends e).2 '' Cp (ends e).2,
        G (ends e).2 '' CpBd (ends e).2 ∩ G (ends e).1 '' Cp (ends e).1,
        G (ends e).1 '' CpBd (ends e).1 \ interior (G (ends e).2 '' Cp (ends e).2),
        G (ends e).2 '' CpBd (ends e).2 \ interior (G (ends e).1 '' Cp (ends e).1)] l)
    (hJC : ∀ k, ![Pg e i, Pg e j] k ⊆ interior (u '' C k))
    (hends : ∀ k, ∀ p ∈ spliceSquare, f k (p, 0) = f k (p, 1)) (a b : Fin 2 → Bool)
    (hquad : ∀ k, f k '' (section34CrossingQuadrant (a k) (b k) ×ˢ Icc (0 : ℝ) 1) =
      C k ∩ R.space) (hdis : Disjoint (C 0) (C 1)) :
    let J := (f 0 '' section34MarkedAxis) ∪ (f 1 '' section34MarkedAxis)
    let B := fun k => f k '' (section34CornerBase (a k) (b k) ×ˢ Icc (0 : ℝ) 1)
    ∃ (c : ℝ) (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
      (W : Set (EuclideanSpace ℝ (Fin 3)))
      (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)),
      0 < c ∧ c ≤ 1 ∧ L.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 2 L ∧
      L.space ⊆ frontier R.space ∩ (B 0 ∪ B 1) ∧ J ⊆ L.space ∧
      (∀ x ∈ J, L.space ∈ 𝓝[frontier R.space] x) ∧
      J = Function.invFunOn u P '' (Pg e i ∪ Pg e j) ∧
      IsPolyhedron W ∧ W ⊆ interior P ∧ u '' W ⊆ interior (Sp e) ∧
      IsPLHomeomorphOn ρ (frontier R.space ×ˢ Icc (0 : ℝ) c) W ∧
      (∀ x ∈ frontier R.space, ρ (x, 0) = x) ∧ W ∩ R.space = frontier R.space ∧
      MapsTo ρ (frontier R.space ×ˢ Ioc (0 : ℝ) c) (interior P \ R.space) ∧
      (∀ k, ∀ p ∈ section34CornerBase (a k) (b k), ∀ s ∈ Icc (0 : ℝ) 1,
        f k (p, s) ∈ L.space → ∀ t ∈ Icc (0 : ℝ) c,
          ρ (f k (p, s), t) = f k (section34CornerExteriorPush (a k) (b k) (p, t), s) ∧
          (u (ρ (f k (p, s), t)) ∈ G (ends e).1 '' CpBd (ends e).1 ↔
            p.2 = (if b k then t / 2 else -t / 2)) ∧
          (u (ρ (f k (p, s), t)) ∈ G (ends e).2 '' CpBd (ends e).2 ↔
            p.1 = (if a k then t / 2 else -t / 2))) ∧
      ∀ x ∈ frontier R.space, ∀ t ∈ Ioc (0 : ℝ) c,
        (u (ρ (x, t)) ∈ G (ends e).1 '' CpBd (ends e).1 ↔
          ∃ k p s, p ∈ section34CornerBase (a k) (b k) ∧ s ∈ Icc (0 : ℝ) 1 ∧
            x = f k (p, s) ∧ x ∈ L.space ∧ p.2 = (if b k then t / 2 else -t / 2)) ∧
        (u (ρ (x, t)) ∈ G (ends e).2 '' CpBd (ends e).2 ↔
          ∃ k p s, p ∈ section34CornerBase (a k) (b k) ∧ s ∈ Icc (0 : ℝ) 1 ∧
            x = f k (p, s) ∧ x ∈ L.space ∧ p.1 = (if a k then t / 2 else -t / 2)) := by
  obtain ⟨c, L, W, ρ, hc, hc1, hLfin, hL, hLB, hJL, hLnhds, hJid, hW, hWP, huW,
      hρ, hzero, htrace, hpositive, hread⟩ :=
    exists_section34_actual_filling_boundary_exterior_collar hprep hpack e hP hu hmodel R
      hR hsolid hRP hRT hfront hcontactA hcontactB hJDF hC hCP hf haxis hfirst hsecond
      hpages hJC hends a b hquad hdis
  have hRc := (isPolyhedron_space R).isCompact
  have hfrontP : frontier R.space ⊆ P := hRc.isClosed.frontier_subset.trans hRP
  have hJpre : frontier R.space ∩ u ⁻¹' (Pg e i ∪ Pg e j) ⊆
      (f 0 '' section34MarkedAxis) ∪ (f 1 '' section34MarkedAxis) := by
    rw [hJid]
    intro x hx
    exact ⟨u x, hx.2, hu.injOn.leftInvOn_invFunOn (hfrontP hx.1)⟩
  have hLn : L.space ∈ 𝓝ˢ[frontier R.space]
      (frontier R.space ∩ u ⁻¹' (Pg e i ∪ Pg e j)) := by
    rw [nhdsSetWithin, Filter.mem_inf_principal, mem_nhdsSet_iff_forall]
    intro x hx
    exact Filter.mem_inf_principal.mp (hLnhds x (hJpre hx))
  obtain ⟨d, hd, hdc, hlocal⟩ :=
    exists_section34_collar_sheet_localization hprep hpack e hfill hu hRc hRP hfront hLn hc
      hρ.isPiecewiseAffineOn.continuousOn
      (hρ.bijOn.mapsTo.mono_right (hWP.trans interior_subset)) hzero
      (fun z hz => (hpositive hz).2)
  let W' := ρ '' (frontier R.space ×ˢ Icc (0 : ℝ) d)
  have hsmall : frontier R.space ×ˢ Icc (0 : ℝ) d ⊆
      frontier R.space ×ˢ Icc (0 : ℝ) c :=
    prod_mono_right (Icc_subset_Icc le_rfl hdc)
  have hpoly : IsPolyhedron (frontier R.space ×ˢ Icc (0 : ℝ) d) :=
    (isPolyhedron_space R).frontier.prod isHPolytope_Icc.isPolyhedron
  have hρ' : IsPLHomeomorphOn ρ (frontier R.space ×ˢ Icc (0 : ℝ) d) W' :=
    hρ.restrict hpoly hsmall
  have hWW : W' ⊆ W := (image_mono hsmall).trans hρ.image_eq.subset
  have htrace' : W' ∩ R.space = frontier R.space := by
    refine Subset.antisymm ((inter_subset_inter_left _ hWW).trans htrace.subset) ?_
    intro x hx
    exact ⟨⟨(x, 0), ⟨hx, le_rfl, hd.le⟩, hzero x hx⟩, hRc.isClosed.frontier_subset hx⟩
  have hrepr : ∀ x ∈ L.space, ∃ k p s,
      p ∈ section34CornerBase (a k) (b k) ∧ s ∈ Icc (0 : ℝ) 1 ∧ x = f k (p, s) := by
    intro x hx
    rcases (hLB hx).2 with hx | hx
    · obtain ⟨⟨p, s⟩, ⟨hp, hs⟩, hps⟩ := hx
      exact ⟨0, p, s, hp, hs, hps.symm⟩
    · obtain ⟨⟨p, s⟩, ⟨hp, hs⟩, hps⟩ := hx
      exact ⟨1, p, s, hp, hs, hps.symm⟩
  refine ⟨d, L, W', ρ, hd, hdc.trans hc1, hLfin, hL, hLB, hJL, hLnhds, hJid,
    hρ'.isPiecewiseAffineOn.isPolyhedron_image hpoly, hWW.trans hWP,
    (image_mono hWW).trans huW, hρ', hzero, htrace', ?_, ?_, ?_⟩
  · intro z hz
    exact hpositive ⟨hz.1, hz.2.1, hz.2.2.trans hdc⟩
  · intro k p hp s hs hx t ht
    exact hread k p hp s hs hx t ⟨ht.1, ht.2.trans hdc⟩
  · intro x hx t ht
    have ht' : t ∈ Icc (0 : ℝ) c := ⟨ht.1.le, ht.2.trans hdc⟩
    constructor
    · constructor
      · intro hy
        have hxL := hlocal x hx t ht (Or.inl hy)
        obtain ⟨k, p, s, hp, hs, hps⟩ := hrepr x hxL
        refine ⟨k, p, s, hp, hs, hps, hxL, ?_⟩
        rw [hps] at hy hxL
        exact (hread k p hp s hs hxL t ht').2.1.mp hy
      · rintro ⟨k, p, s, hp, hs, hps, hxL, hp₂⟩
        rw [hps] at hxL ⊢
        exact (hread k p hp s hs hxL t ht').2.1.mpr hp₂
    · constructor
      · intro hy
        have hxL := hlocal x hx t ht (Or.inr hy)
        obtain ⟨k, p, s, hp, hs, hps⟩ := hrepr x hxL
        refine ⟨k, p, s, hp, hs, hps, hxL, ?_⟩
        rw [hps] at hy hxL
        exact (hread k p hp s hs hxL t ht').2.2.mp hy
      · rintro ⟨k, p, s, hp, hs, hps, hxL, hp₁⟩
        rw [hps] at hxL ⊢
        exact (hread k p hp s hs hxL t ht').2.2.mpr hp₁

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ActualFillingCollarTraces.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ActualFillingRibbonTraces.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem exists_section34_actual_filling_ribbon_traces
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M₂}
    (hP : IsPLBall 3 P) (hu : IsPLHomeomorphInto 3 u P)
    (hmodel : u '' P = G (ends e).1 '' Cc (ends e).1)
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 3 R)
    (hsolid : IsTopologicalSolidTorus R.space) (hRP : R.space ⊆ P)
    (hRT : u '' R.space ⊆ Tp e) {D F : Set M₂}
    (hfront : u '' frontier R.space = D ∪ F)
    (hcontactA : G (ends e).1 '' CpBd (ends e).1 ∩ u '' R.space = F)
    (hcontactB : G (ends e).2 '' CpBd (ends e).2 ∩ u '' R.space = D)
    {i j : ℕ} (hJDF : Pg e i ∪ Pg e j ⊆ D ∩ F)
    (hfill : Section34FaceAlignedBandFilling
      (G (ends e).1 '' Cc (ends e).1) (G (ends e).1 '' Cp (ends e).1)
      (G (ends e).1 '' CpBd (ends e).1) (G (ends e).2 '' CpBd (ends e).2) (Tp e) D F
      (Pg e i) (Pg e j))
    {C : Fin 2 → Set (EuclideanSpace ℝ (Fin 3))}
    {f : Fin 2 → (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hC : ∀ k, IsPolyhedron (C k)) (hCP : ∀ k, C k ⊆ interior P)
    (hf : ∀ k, IsCylindricalDiagram (f k) spliceSquare (C k))
    (haxis : ∀ k, u '' (f k '' section34MarkedAxis) = ![Pg e i, Pg e j] k)
    (hfirst : ∀ k, u '' (f k '' (section34MarkedRibbon 0 ∪ section34MarkedRibbon 2)) =
      u '' C k ∩ G (ends e).1 '' CpBd (ends e).1)
    (hsecond : ∀ k, u '' (f k '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3)) =
      u '' C k ∩ G (ends e).2 '' CpBd (ends e).2)
    (hpages : ∀ k, ∀ l : Fin 4, u '' (f k '' section34MarkedRibbon l) = u '' C k ∩
      ![G (ends e).1 '' CpBd (ends e).1 ∩ G (ends e).2 '' Cp (ends e).2,
        G (ends e).2 '' CpBd (ends e).2 ∩ G (ends e).1 '' Cp (ends e).1,
        G (ends e).1 '' CpBd (ends e).1 \ interior (G (ends e).2 '' Cp (ends e).2),
        G (ends e).2 '' CpBd (ends e).2 \ interior (G (ends e).1 '' Cp (ends e).1)] l)
    (hJC : ∀ k, ![Pg e i, Pg e j] k ⊆ interior (u '' C k))
    (hends : ∀ k, ∀ p ∈ spliceSquare, f k (p, 0) = f k (p, 1)) (a b : Fin 2 → Bool)
    (hquad : ∀ k, f k '' (section34CrossingQuadrant (a k) (b k) ×ˢ Icc (0 : ℝ) 1) =
      C k ∩ R.space) (hdis : Disjoint (C 0) (C 1)) :
    let J := (f 0 '' section34MarkedAxis) ∪ (f 1 '' section34MarkedAxis)
    let B := fun k => f k '' (section34CornerBase (a k) (b k) ×ˢ Icc (0 : ℝ) 1)
    ∃ (c : ℝ) (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
      (W : Set (EuclideanSpace ℝ (Fin 3)))
      (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)),
      0 < c ∧ c ≤ 1 ∧ L.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 2 L ∧
      L.space ⊆ frontier R.space ∩ (B 0 ∪ B 1) ∧ J ⊆ L.space ∧
      (∀ x ∈ J, L.space ∈ 𝓝[frontier R.space] x) ∧
      J = Function.invFunOn u P '' (Pg e i ∪ Pg e j) ∧
      IsPolyhedron W ∧ W ⊆ interior P ∧ u '' W ⊆ interior (Sp e) ∧
      IsPLHomeomorphOn ρ (frontier R.space ×ˢ Icc (0 : ℝ) c) W ∧
      (∀ x ∈ frontier R.space, ρ (x, 0) = x) ∧ W ∩ R.space = frontier R.space ∧
      MapsTo ρ (frontier R.space ×ˢ Ioc (0 : ℝ) c) (interior P \ R.space) ∧
      (∀ k, ∀ p ∈ section34CornerBase (a k) (b k), ∀ s ∈ Icc (0 : ℝ) 1,
        f k (p, s) ∈ L.space → ∀ t ∈ Icc (0 : ℝ) c,
          ρ (f k (p, s), t) = f k (section34CornerExteriorPush (a k) (b k) (p, t), s) ∧
          (u (ρ (f k (p, s), t)) ∈ G (ends e).1 '' CpBd (ends e).1 ↔
            p.2 = (if b k then t / 2 else -t / 2)) ∧
          (u (ρ (f k (p, s), t)) ∈ G (ends e).2 '' CpBd (ends e).2 ↔
            p.1 = (if a k then t / 2 else -t / 2))) ∧
      (∀ x ∈ frontier R.space, ∀ t ∈ Ioc (0 : ℝ) c,
        (u (ρ (x, t)) ∈ G (ends e).1 '' CpBd (ends e).1 ↔
          ∃ k p s, p ∈ section34CornerBase (a k) (b k) ∧ s ∈ Icc (0 : ℝ) 1 ∧
            x = f k (p, s) ∧ x ∈ L.space ∧ p.2 = (if b k then t / 2 else -t / 2)) ∧
        (u (ρ (x, t)) ∈ G (ends e).2 '' CpBd (ends e).2 ↔
          ∃ k p s, p ∈ section34CornerBase (a k) (b k) ∧ s ∈ Icc (0 : ℝ) 1 ∧
            x = f k (p, s) ∧ x ∈ L.space ∧ p.1 = (if a k then t / 2 else -t / 2))) ∧
      ∀ t ∈ Ioc (0 : ℝ) c,
        (u ∘ ρ) '' (frontier R.space ×ˢ {t}) ∩ G (ends e).1 '' CpBd (ends e).1 =
          ⋃ k, (u ∘ f k) ''
            ({((if a k then -t / 2 else t / 2), 0)} ×ˢ Icc (0 : ℝ) 1) ∧
        (u ∘ ρ) '' (frontier R.space ×ˢ {t}) ∩ G (ends e).2 '' CpBd (ends e).2 =
          ⋃ k, (u ∘ f k) ''
            ({(0, if b k then -t / 2 else t / 2)} ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨c, L, W, ρ, hc, hc1, hLfin, hL, hLB, hJL, hLnhds, hJid, -, hWP, huW,
      hρ, hzero, htrace, hpositive, hread, hfull⟩ :=
    exists_section34_actual_filling_collar_traces hprep hpack e hP hu hmodel R hR hsolid
      hRP hRT hfront hcontactA hcontactB hJDF hfill hC hCP hf haxis hfirst hsecond hpages
      hJC hends a b hquad hdis
  obtain ⟨-, hX, hY, -, -, hclosedR, -, -, hRX, hRY, -, hcanonical, -⟩ :=
    section34_paired_filling_model_regions hprep hpack e hP hu hmodel R hR hsolid hRP hRT
      hfront hcontactA hcontactB hJDF hC hCP hf haxis hfirst hsecond hpages hJC
  have hbase (k : Fin 2) :
      f k '' (section34CornerBase (a k) (b k) ×ˢ Icc (0 : ℝ) 1) ⊆ frontier R.space := by
    obtain ⟨_, -, -, -, -, -, hB, -⟩ :=
      (hf k).exists_crossing_corner_collar_outside_filling (hends k) (a k) (b k)
        (hcanonical k).1 (hcanonical k).2.1 (hcanonical k).2.2.1 hX hY hclosedR
        (hquad k) hRX hRY
    exact hB.symm.subset.trans inter_subset_right
  have hLn (k : Fin 2) :
      L.space ∈ 𝓝ˢ[frontier R.space] (f k '' section34MarkedAxis) := by
    rw [nhdsSetWithin, Filter.mem_inf_principal, mem_nhdsSet_iff_forall]
    intro x hx
    apply Filter.mem_inf_principal.mp
    apply hLnhds x
    fin_cases k
    · exact Or.inl hx
    · exact Or.inr hx
  choose δ hδ hδ1 hshort using fun k =>
    (hf k).exists_short_corner_strip_in_neighborhood (a k) (b k) (hbase k) (hLn k)
  let d := min c (min (δ 0) (δ 1))
  have hd : 0 < d := lt_min hc (lt_min (hδ 0) (hδ 1))
  have hdc : d ≤ c := min_le_left _ _
  have hdt (k : Fin 2) : d ≤ δ k := by
    fin_cases k
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hfeet (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) d) (k : Fin 2)
      (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      f k ((0, if b k then t / 2 else -t / 2), s) ∈ L.space ∧
      f k ((if a k then t / 2 else -t / 2, 0), s) ∈ L.space := by
    have hp₀ : (0, if b k then (1 : ℝ) / 2 else -1 / 2) ∈
        section34CornerBase (a k) (b k) := by
      right
      cases b k <;> norm_num
    have hp₁ : (if a k then (1 : ℝ) / 2 else -1 / 2, 0) ∈
        section34CornerBase (a k) (b k) := by
      left
      cases a k <;> norm_num
    have hh₀ := hshort k _ hp₀ s hs t ⟨ht.1.le, ht.2.trans (hdt k)⟩
    have hh₁ := hshort k _ hp₁ s hs t ⟨ht.1.le, ht.2.trans (hdt k)⟩
    constructor
    · cases hb : b k <;>
        simpa [hb, Prod.smul_mk, smul_eq_mul, div_eq_mul_inv] using hh₀
    · cases ha : a k <;>
        simpa [ha, Prod.smul_mk, smul_eq_mul, div_eq_mul_inv] using hh₁
  let W' := ρ '' (frontier R.space ×ˢ Icc (0 : ℝ) d)
  have hsmall : frontier R.space ×ˢ Icc (0 : ℝ) d ⊆
      frontier R.space ×ˢ Icc (0 : ℝ) c :=
    prod_mono_right (Icc_subset_Icc le_rfl hdc)
  have hpoly : IsPolyhedron (frontier R.space ×ˢ Icc (0 : ℝ) d) :=
    (isPolyhedron_space R).frontier.prod isHPolytope_Icc.isPolyhedron
  have hρ' : IsPLHomeomorphOn ρ (frontier R.space ×ˢ Icc (0 : ℝ) d) W' :=
    hρ.restrict hpoly hsmall
  have hWW : W' ⊆ W := (image_mono hsmall).trans hρ.image_eq.subset
  have htrace' : W' ∩ R.space = frontier R.space := by
    refine Subset.antisymm ((inter_subset_inter_left _ hWW).trans htrace.subset) ?_
    intro x hx
    exact ⟨⟨(x, 0), ⟨hx, le_rfl, hd.le⟩, hzero x hx⟩, hclosedR.frontier_subset hx⟩
  refine ⟨d, L, W', ρ, hd, hdc.trans hc1, hLfin, hL, hLB, hJL, hLnhds, hJid,
    hρ'.isPiecewiseAffineOn.isPolyhedron_image hpoly, hWW.trans hWP,
    (image_mono hWW).trans huW, hρ', hzero, htrace', ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact hpositive ⟨hz.1, hz.2.1, hz.2.2.trans hdc⟩
  · intro k p hp s hs hx t ht
    exact hread k p hp s hs hx t ⟨ht.1, ht.2.trans hdc⟩
  · intro x hx t ht
    exact hfull x hx t ⟨ht.1, ht.2.trans hdc⟩
  · intro t ht
    exact section34_whole_collar_level_ribbon_traces a b ht.1 (ht.2.trans (hdc.trans hc1))
      hbase (hfeet t ht)
      (fun k p hp s hs hx => (hread k p hp s hs hx t ⟨ht.1.le, ht.2.trans hdc⟩).1)
      (fun x hx => hfull x hx t ⟨ht.1, ht.2.trans hdc⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ActualFillingRibbonTraces.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ActualCollaredFillingCylinder.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem exists_section34_actual_collared_filling_cylinder
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M₂}
    (hP : IsPLBall 3 P) (hu : IsPLHomeomorphInto 3 u P)
    (hmodel : u '' P = G (ends e).1 '' Cc (ends e).1)
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 3 R)
    (hsolid : IsTopologicalSolidTorus R.space) (hRP : R.space ⊆ P)
    (hRT : u '' R.space ⊆ Tp e) {D F : Set M₂}
    (hfront : u '' frontier R.space = D ∪ F)
    (hcontactA : G (ends e).1 '' CpBd (ends e).1 ∩ u '' R.space = F)
    (hcontactB : G (ends e).2 '' CpBd (ends e).2 ∩ u '' R.space = D)
    {i j : ℕ} (hJDF : Pg e i ∪ Pg e j ⊆ D ∩ F)
    (hfill : Section34FaceAlignedBandFilling
      (G (ends e).1 '' Cc (ends e).1) (G (ends e).1 '' Cp (ends e).1)
      (G (ends e).1 '' CpBd (ends e).1) (G (ends e).2 '' CpBd (ends e).2) (Tp e) D F
      (Pg e i) (Pg e j))
    {C : Fin 2 → Set (EuclideanSpace ℝ (Fin 3))}
    {f : Fin 2 → (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hC : ∀ k, IsPolyhedron (C k)) (hCP : ∀ k, C k ⊆ interior P)
    (hf : ∀ k, IsCylindricalDiagram (f k) spliceSquare (C k))
    (haxis : ∀ k, u '' (f k '' section34MarkedAxis) = ![Pg e i, Pg e j] k)
    (hfirst : ∀ k, u '' (f k '' (section34MarkedRibbon 0 ∪ section34MarkedRibbon 2)) =
      u '' C k ∩ G (ends e).1 '' CpBd (ends e).1)
    (hsecond : ∀ k, u '' (f k '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3)) =
      u '' C k ∩ G (ends e).2 '' CpBd (ends e).2)
    (hpages : ∀ k, ∀ l : Fin 4, u '' (f k '' section34MarkedRibbon l) = u '' C k ∩
      ![G (ends e).1 '' CpBd (ends e).1 ∩ G (ends e).2 '' Cp (ends e).2,
        G (ends e).2 '' CpBd (ends e).2 ∩ G (ends e).1 '' Cp (ends e).1,
        G (ends e).1 '' CpBd (ends e).1 \ interior (G (ends e).2 '' Cp (ends e).2),
        G (ends e).2 '' CpBd (ends e).2 \ interior (G (ends e).1 '' Cp (ends e).1)] l)
    (hJC : ∀ k, ![Pg e i, Pg e j] k ⊆ interior (u '' C k))
    (hends : ∀ k, ∀ p ∈ spliceSquare, f k (p, 0) = f k (p, 1)) (a b : Fin 2 → Bool)
    (hquad : ∀ k, f k '' (section34CrossingQuadrant (a k) (b k) ×ˢ Icc (0 : ℝ) 1) =
      C k ∩ R.space) (hdis : Disjoint (C 0) (C 1))
    {g : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg : IsCylindricalDiagram g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) R.space)
    (hgends : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, g (p, 0) = g (p, 1))
    (hgfront : frontier R.space =
      g '' (frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1)) :
    let J := (f 0 '' section34MarkedAxis) ∪ (f 1 '' section34MarkedAxis)
    let B := fun k => f k '' (section34CornerBase (a k) (b k) ×ˢ Icc (0 : ℝ) 1)
    ∃ (c : ℝ) (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
      (W : Set (EuclideanSpace ℝ (Fin 3)))
      (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
      (H : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)),
      let V := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
      let D := Icc (-c) (1 + c) ×ˢ Icc (-c) (1 + c)
      IsPLBall 2 D ∧ IsCylindricalDiagram H D (R.space ∪ W) ∧
      (∀ z ∈ D, H (z, 0) = H (z, 1)) ∧
      EqOn H g (V ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ p ∈ frontier V, ∀ t ∈ Icc (0 : ℝ) c, ∀ s ∈ Icc (0 : ℝ) 1,
        H (section34SquareShellFlatten c (p, t), s) = ρ (g (p, s), t)) ∧
      u '' (R.space ∪ W) ⊆ interior (Sp e) ∧
      0 < c ∧ c ≤ 1 ∧ L.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 2 L ∧
      L.space ⊆ frontier R.space ∩ (B 0 ∪ B 1) ∧ J ⊆ L.space ∧
      (∀ x ∈ J, L.space ∈ 𝓝[frontier R.space] x) ∧
      J = Function.invFunOn u P '' (Pg e i ∪ Pg e j) ∧
      IsPolyhedron W ∧ W ⊆ interior P ∧ u '' W ⊆ interior (Sp e) ∧
      IsPLHomeomorphOn ρ (frontier R.space ×ˢ Icc (0 : ℝ) c) W ∧
      (∀ x ∈ frontier R.space, ρ (x, 0) = x) ∧ W ∩ R.space = frontier R.space ∧
      MapsTo ρ (frontier R.space ×ˢ Ioc (0 : ℝ) c) (interior P \ R.space) ∧
      (∀ k, ∀ p ∈ section34CornerBase (a k) (b k), ∀ s ∈ Icc (0 : ℝ) 1,
        f k (p, s) ∈ L.space → ∀ t ∈ Icc (0 : ℝ) c,
          ρ (f k (p, s), t) = f k (section34CornerExteriorPush (a k) (b k) (p, t), s) ∧
          (u (ρ (f k (p, s), t)) ∈ G (ends e).1 '' CpBd (ends e).1 ↔
            p.2 = (if b k then t / 2 else -t / 2)) ∧
          (u (ρ (f k (p, s), t)) ∈ G (ends e).2 '' CpBd (ends e).2 ↔
            p.1 = (if a k then t / 2 else -t / 2))) ∧
      (∀ x ∈ frontier R.space, ∀ t ∈ Ioc (0 : ℝ) c,
        (u (ρ (x, t)) ∈ G (ends e).1 '' CpBd (ends e).1 ↔
          ∃ k p s, p ∈ section34CornerBase (a k) (b k) ∧ s ∈ Icc (0 : ℝ) 1 ∧
            x = f k (p, s) ∧ x ∈ L.space ∧ p.2 = (if b k then t / 2 else -t / 2)) ∧
        (u (ρ (x, t)) ∈ G (ends e).2 '' CpBd (ends e).2 ↔
          ∃ k p s, p ∈ section34CornerBase (a k) (b k) ∧ s ∈ Icc (0 : ℝ) 1 ∧
            x = f k (p, s) ∧ x ∈ L.space ∧ p.1 = (if a k then t / 2 else -t / 2))) ∧
      ∀ t ∈ Ioc (0 : ℝ) c,
        (u ∘ ρ) '' (frontier R.space ×ˢ {t}) ∩ G (ends e).1 '' CpBd (ends e).1 =
          ⋃ k, (u ∘ f k) ''
            ({((if a k then -t / 2 else t / 2), 0)} ×ˢ Icc (0 : ℝ) 1) ∧
        (u ∘ ρ) '' (frontier R.space ×ˢ {t}) ∩ G (ends e).2 '' CpBd (ends e).2 =
          ⋃ k, (u ∘ f k) ''
            ({(0, if b k then -t / 2 else t / 2)} ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨c, L, W, ρ, hc, hc1, hLfin, hL, hLB, hJL, hLnhds, haxisModel,
      hW, hWP, hWSp, hρ, hzero, htrace, hpositive, hread, hfull, hlevels⟩ :=
    exists_section34_actual_filling_ribbon_traces hprep hpack e hP hu hmodel
      R hR hsolid hRP hRT hfront hcontactA hcontactB hJDF hfill hC hCP hf haxis
      hfirst hsecond hpages hJC hends a b hquad hdis
  obtain ⟨hD, H, hH, hHends, hHbottom, hHshell⟩ :=
    hg.exists_expanded_square_of_outward_collar hgends hgfront hc hρ hzero htrace
  refine ⟨c, L, W, ρ, H, hD, hH, hHends, hHbottom, hHshell, ?_,
    hc, hc1, hLfin, hL, hLB, hJL, hLnhds, haxisModel,
    hW, hWP, hWSp, hρ, hzero, htrace, hpositive, hread, hfull, hlevels⟩
  rw [image_union]
  exact union_subset (hRT.trans (section34_inner_tube_subset_interior_outer hprep hpack e)) hWSp

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ActualCollaredFillingCylinder.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PairedFillingSeamNeighborhood.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem Section34FaceAlignedBandFilling.seams_subset_faces {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {Cc Cp As Bs T D F J₀ J₁ : Set M}
    (h : Section34FaceAlignedBandFilling Cc Cp As Bs T D F J₀ J₁) :
    J₀ ∪ J₁ ⊆ D ∩ F := by
  obtain ⟨P, u, R, g, a, A₀, A₁, δ₀, δ₁, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hzero, hone, hδ₀, hδ₁, hδ₀₀, hδ₀₁, hδ₁₀, hδ₁₁, -, -, hface₀, hface₁⟩ := h
  have hA₀ : {a 0, a 1} ⊆ A₀ := by
    rintro x (rfl | rfl)
    · exact hδ₀₀ ▸ hδ₀.bijOn.mapsTo (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    · exact hδ₀₁ ▸ hδ₀.bijOn.mapsTo (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  have hA₁ : {a 0, a 1} ⊆ A₁ := by
    rintro x (rfl | rfl)
    · exact hδ₁₀ ▸ hδ₁.bijOn.mapsTo (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    · exact hδ₁₁ ▸ hδ₁.bijOn.mapsTo (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  have hseams : J₀ ∪ J₁ = (u ∘ g) '' ({a 0, a 1} ×ˢ Icc (0 : ℝ) 1) := by
    rw [← hzero, ← hone, ← image_union, ← union_prod, singleton_union]
  rw [hseams]
  exact subset_inter
    (hface₁ ▸ image_mono (prod_mono hA₁ Subset.rfl))
    (hface₀ ▸ image_mono (prod_mono hA₀ Subset.rfl))

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem exists_section34_paired_filling_seam_neighborhoods
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {i j : ℕ} (hi : i < cnt e) (hj : j < cnt e) (hij : i ≠ j)
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M₂}
    (hP : IsPLBall 3 P) (hu : IsPLHomeomorphInto 3 u P)
    (hmodel : u '' P = G (ends e).1 '' Cc (ends e).1)
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 3 R)
    (hsolid : IsTopologicalSolidTorus R.space) (hRP : R.space ⊆ P)
    (hRT : u '' R.space ⊆ Tp e) {D F : Set M₂}
    (hfront : u '' frontier R.space = D ∪ F)
    (hcontactA : G (ends e).1 '' CpBd (ends e).1 ∩ u '' R.space = F)
    (hcontactB : G (ends e).2 '' CpBd (ends e).2 ∩ u '' R.space = D)
    (hJDF : Pg e i ∪ Pg e j ⊆ D ∩ F)
    {O : Set M₂} (hO : IsOpen O) (hJO : Pg e i ∪ Pg e j ⊆ O) :
    ∃ (N : Fin 2 → Set M₂) (C : Fin 2 → Set (EuclideanSpace ℝ (Fin 3)))
      (f : Fin 2 → (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)) (a b : Fin 2 → Bool),
      (∀ k, IsOpen (N k) ∧ Pg e (![i, j] k) ⊆ N k ∧ N k ⊆ O) ∧
      Disjoint (N 0) (N 1) ∧ Disjoint (C 0) (C 1) ∧
      Disjoint (u '' C 0) (u '' C 1) ∧ ∀ k,
      IsPolyhedron (C k) ∧ C k ⊆ interior P ∧ IsCylindricalDiagram (f k) spliceSquare (C k) ∧
      (∀ x ∈ spliceSquare, f k (x, 0) = f k (x, 1)) ∧
      u '' (f k '' section34MarkedAxis) = Pg e (![i, j] k) ∧
      u '' (f k '' (section34MarkedRibbon 0 ∪ section34MarkedRibbon 2)) =
        u '' C k ∩ G (ends e).1 '' CpBd (ends e).1 ∧
      u '' (f k '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3)) =
        u '' C k ∩ G (ends e).2 '' CpBd (ends e).2 ∧
      (∀ l : Fin 4, u '' (f k '' section34MarkedRibbon l) = u '' C k ∩
        ![G (ends e).1 '' CpBd (ends e).1 ∩ G (ends e).2 '' Cp (ends e).2,
          G (ends e).2 '' CpBd (ends e).2 ∩ G (ends e).1 '' Cp (ends e).1,
          G (ends e).1 '' CpBd (ends e).1 \ interior (G (ends e).2 '' Cp (ends e).2),
          G (ends e).2 '' CpBd (ends e).2 \ interior (G (ends e).1 '' Cp (ends e).1)] l) ∧
      u '' C k ⊆ N k ∧ Pg e (![i, j] k) ⊆ interior (u '' C k) ∧
      f k '' (section34CrossingQuadrant (a k) (b k) ×ˢ Icc (0 : ℝ) 1) = C k ∩ R.space := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hpoly, hdis, -⟩ := id hpack
  have hclosed (k : ℕ) (hk : k < cnt e) : IsClosed (Pg e k) := by
    obtain ⟨Q, -⟩ := (hpoly e k hk).1
    exact Q.piece.isCompact.isClosed
  obtain ⟨V₀, V₁, hV₀, hV₁, hJV₀, hJV₁, hVdis⟩ :=
    normal_separation (hclosed i hi) (hclosed j hj) (hdis e i hi j hj hij)
  let N : Fin 2 → Set M₂ := ![O ∩ V₀, O ∩ V₁]
  have hN (k : Fin 2) : IsOpen (N k) ∧ Pg e (![i, j] k) ⊆ N k ∧ N k ⊆ O := by
    fin_cases k
    · exact ⟨hO.inter hV₀, fun x hx => ⟨hJO (Or.inl hx), hJV₀ hx⟩, inter_subset_left⟩
    · exact ⟨hO.inter hV₁, fun x hx => ⟨hJO (Or.inr hx), hJV₁ hx⟩, inter_subset_left⟩
  have hNdis : Disjoint (N 0) (N 1) := hVdis.mono inter_subset_right inter_subset_right
  have hindex (k : Fin 2) : ![i, j] k < cnt e := by
    fin_cases k
    · exact hi
    · exact hj
  have hfaces (k : Fin 2) : Pg e (![i, j] k) ⊆ D ∩ F := by
    fin_cases k
    · exact subset_union_left.trans hJDF
    · exact subset_union_right.trans hJDF
  have hex (k : Fin 2) := exists_section34_filling_seam_neighborhood hprep hpack e
    (hindex k) hP hu hmodel R hR hsolid hRP hRT hfront hcontactA hcontactB
    (hfaces k) (hN k).1 (hN k).2.1
  choose C f a b hcf using hex
  have hCN (k : Fin 2) : u '' C k ⊆ N k := by
    obtain ⟨-, -, -, -, -, -, -, -, hCN, -⟩ := hcf k
    exact hCN
  have htarget : Disjoint (u '' C 0) (u '' C 1) := hNdis.mono (hCN 0) (hCN 1)
  exact ⟨N, C, f, a, b, hN, hNdis,
    disjoint_left.mpr (fun x hx hy => disjoint_left.mp htarget
      (mem_image_of_mem u hx) (mem_image_of_mem u hy)), htarget, hcf⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PairedFillingSeamNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamMarkedBandFilling.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

def Section34SeamMarkedBandFilling {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (Cc Cp Cq As Bs S T D F J₀ J₁ : Set M) : Prop :=
    ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → M)
      (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
      (g : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)) (a : Fin 2 → ℝ × ℝ)
      (A₀ A₁ : Set (ℝ × ℝ)) (δ₀ δ₁ : ℝ → ℝ × ℝ),
      IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧ u '' P = Cc ∧
      R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 R ∧ R.space ⊆ P ∧
      IsCombinatorialSolidTorus R.space ∧
      IsCylindricalDiagram g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) R.space ∧
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, g (x, 0) = g (x, 1)) ∧
      frontier R.space = g '' (frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) ∧
      u '' frontier R.space = D ∪ F ∧ u '' R.space ⊆ T ∧
      As ∩ u '' R.space = F ∧ Bs ∩ u '' R.space = D ∧
      u '' R.space ∩ frontier T = F ∩ frontier T ∧
      (u '' R.space ⊆ Cp ∨ u '' R.space ∩ Cp = F) ∧
      (∀ k, a k ∈ frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) ∧
      Function.Injective a ∧
      (u ∘ g) '' ({a 0} ×ˢ Icc (0 : ℝ) 1) = J₀ ∧
      (u ∘ g) '' ({a 1} ×ˢ Icc (0 : ℝ) 1) = J₁ ∧
      IsPLHomeomorphOn δ₀ (Icc 0 1) A₀ ∧ IsPLHomeomorphOn δ₁ (Icc 0 1) A₁ ∧
      δ₀ 0 = a 0 ∧ δ₀ 1 = a 1 ∧ δ₁ 0 = a 0 ∧ δ₁ 1 = a 1 ∧
      A₀ ∪ A₁ = frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      A₀ ∩ A₁ = {a 0, a 1} ∧
      (u ∘ g) '' (A₀ ×ˢ Icc (0 : ℝ) 1) = F ∧
      (u ∘ g) '' (A₁ ×ˢ Icc (0 : ℝ) 1) = D ∧
      ∃ (C : Fin 2 → Set (EuclideanSpace ℝ (Fin 3)))
        (f : Fin 2 → (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)) (α β : Fin 2 → Bool),
        Disjoint (C 0) (C 1) ∧ Disjoint (u '' C 0) (u '' C 1) ∧ (∀ k,
          IsPolyhedron (C k) ∧ C k ⊆ interior P ∧
          IsCylindricalDiagram (f k) spliceSquare (C k) ∧
          (∀ x ∈ spliceSquare, f k (x, 0) = f k (x, 1)) ∧
          u '' (f k '' section34MarkedAxis) = ![J₀, J₁] k ∧
          u '' (f k '' (section34MarkedRibbon 0 ∪ section34MarkedRibbon 2)) = u '' C k ∩ As ∧
          u '' (f k '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3)) = u '' C k ∩ Bs ∧
          (∀ l : Fin 4, u '' (f k '' section34MarkedRibbon l) = u '' C k ∩
            ![As ∩ Cq, Bs ∩ Cp, As \ interior Cq, Bs \ interior Cp] l) ∧
          u '' C k ⊆ interior S ∧ ![J₀, J₁] k ⊆ interior (u '' C k) ∧
          f k '' (section34CrossingQuadrant (α k) (β k) ×ˢ Icc (0 : ℝ) 1) = C k ∩ R.space) ∧
        let J := (f 0 '' section34MarkedAxis) ∪ (f 1 '' section34MarkedAxis)
        let B := fun k => f k '' (section34CornerBase (α k) (β k) ×ˢ Icc (0 : ℝ) 1)
        ∃ (c : ℝ) (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
          (W : Set (EuclideanSpace ℝ (Fin 3)))
          (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
          (H : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)),
          let V := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
          let V' := Icc (-c) (1 + c) ×ˢ Icc (-c) (1 + c)
          IsPLBall 2 V' ∧ IsCylindricalDiagram H V' (R.space ∪ W) ∧
          (∀ z ∈ V', H (z, 0) = H (z, 1)) ∧
          EqOn H g (V ×ˢ Icc (0 : ℝ) 1) ∧
          (∀ p ∈ frontier V, ∀ t ∈ Icc (0 : ℝ) c, ∀ s ∈ Icc (0 : ℝ) 1,
            H (section34SquareShellFlatten c (p, t), s) = ρ (g (p, s), t)) ∧
          u '' (R.space ∪ W) ⊆ interior S ∧
          0 < c ∧ c ≤ 1 ∧ L.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 2 L ∧
          L.space ⊆ frontier R.space ∩ (B 0 ∪ B 1) ∧ J ⊆ L.space ∧
          (∀ x ∈ J, L.space ∈ 𝓝[frontier R.space] x) ∧
          J = Function.invFunOn u P '' (J₀ ∪ J₁) ∧
          IsPolyhedron W ∧ W ⊆ interior P ∧ u '' W ⊆ interior S ∧
          IsPLHomeomorphOn ρ (frontier R.space ×ˢ Icc (0 : ℝ) c) W ∧
          (∀ x ∈ frontier R.space, ρ (x, 0) = x) ∧ W ∩ R.space = frontier R.space ∧
          MapsTo ρ (frontier R.space ×ˢ Ioc (0 : ℝ) c) (interior P \ R.space) ∧
          (∀ k, ∀ p ∈ section34CornerBase (α k) (β k), ∀ s ∈ Icc (0 : ℝ) 1,
            f k (p, s) ∈ L.space → ∀ t ∈ Icc (0 : ℝ) c,
              ρ (f k (p, s), t) = f k (section34CornerExteriorPush (α k) (β k) (p, t), s) ∧
              (u (ρ (f k (p, s), t)) ∈ As ↔
                p.2 = (if β k then t / 2 else -t / 2)) ∧
              (u (ρ (f k (p, s), t)) ∈ Bs ↔
                p.1 = (if α k then t / 2 else -t / 2))) ∧
          (∀ x ∈ frontier R.space, ∀ t ∈ Ioc (0 : ℝ) c,
            (u (ρ (x, t)) ∈ As ↔
              ∃ k p s, p ∈ section34CornerBase (α k) (β k) ∧ s ∈ Icc (0 : ℝ) 1 ∧
                x = f k (p, s) ∧ x ∈ L.space ∧ p.2 = (if β k then t / 2 else -t / 2)) ∧
            (u (ρ (x, t)) ∈ Bs ↔
              ∃ k p s, p ∈ section34CornerBase (α k) (β k) ∧ s ∈ Icc (0 : ℝ) 1 ∧
                x = f k (p, s) ∧ x ∈ L.space ∧ p.1 = (if α k then t / 2 else -t / 2))) ∧
          (∀ t ∈ Ioc (0 : ℝ) c,
            (u ∘ ρ) '' (frontier R.space ×ˢ {t}) ∩ As =
              ⋃ k, (u ∘ f k) ''
                ({((if α k then -t / 2 else t / 2), 0)} ×ˢ Icc (0 : ℝ) 1) ∧
            (u ∘ ρ) '' (frontier R.space ×ˢ {t}) ∩ Bs =
              ⋃ k, (u ∘ f k) ''
                ({(0, if β k then -t / 2 else t / 2)} ×ˢ Icc (0 : ℝ) 1)) ∧
          ∃ (Hc : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
            (θ : Fin 2 → ℝ × ℝ → ℝ × ℝ) (e : Fin 2 → ℝ)
            (ν : Fin 2 → (Fin 3 → ℝ) → (Fin 3 → ℝ)),
            IsPLHomeomorphOn Hc R.space R.space ∧
            IsCylindricalDiagram (Hc ∘ g) V R.space ∧
            (∀ p ∈ V, (Hc ∘ g) (p, 0) = (Hc ∘ g) (p, 1)) ∧
            (u ∘ Hc ∘ g) '' (A₀ ×ˢ Icc (0 : ℝ) 1) = F ∧
            (u ∘ Hc ∘ g) '' (A₁ ×ˢ Icc (0 : ℝ) 1) = D ∧
            (∀ k, (u ∘ Hc ∘ g) '' ({a k} ×ˢ Icc (0 : ℝ) 1) = ![J₀, J₁] k) ∧
            ∀ k, IsPLHomeomorphOn (θ k) V V ∧ θ k (1 / 2, 0) = a k ∧
              0 < e k ∧ e k ≤ 1 / 2 ∧
              IsPLHomeomorphOn (ν k) (stdSimplexBoundary 2) (stdSimplexBoundary 2) ∧
              (∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
                ν k (stdTriangleLoop s) = stdTriangleLoop q →
                ∀ t ∈ Icc (0 : ℝ) (e k), (Hc ∘ g) (θ k (t / 2 + 1 / 2, 0), s) =
                  f k (t • fourSpokeModelLeaf (if α k then 0 else 2), q)) ∧
              ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
                ν k (stdTriangleLoop s) = stdTriangleLoop q →
                ∀ t ∈ Icc (-e k) 0, (Hc ∘ g) (θ k (t / 2 + 1 / 2, 0), s) =
                  f k ((-t) • fourSpokeModelLeaf (if β k then 1 else 3), q)

theorem Section34SeamMarkedBandFilling.toFaceAlignedBandFilling {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {Cc Cp Cq As Bs S T D F J₀ J₁ : Set M}
    (h : Section34SeamMarkedBandFilling Cc Cp Cq As Bs S T D F J₀ J₁) :
    Section34FaceAlignedBandFilling Cc Cp As Bs T D F J₀ J₁ := by
  obtain ⟨P, u, R, g, a, A₀, A₁, δ₀, δ₁, hP, hu, hcell, hRfin, hR, hRP, hsolid,
    hg, hends, hside, hfront, hT, hfirst, hsecond, hcontact, hposition, ha, hinj,
    hzero, hone, hδ₀, hδ₁, hδ₀₀, hδ₀₁, hδ₁₀, hδ₁₁, hcover, hinter, hface₀, hface₁, -⟩ := h
  exact ⟨P, u, R, g, a, A₀, A₁, δ₀, δ₁, hP, hu, hcell, hRfin, hR, hRP, hsolid,
    hg, hends, hside, hfront, hT, hfirst, hsecond, hcontact, hposition, ha, hinj,
    hzero, hone, hδ₀, hδ₁, hδ₀₀, hδ₀₁, hδ₁₀, hδ₁₁, hcover, hinter, hface₀, hface₁⟩

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem section34_seam_marked_band_filling
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {i j : ℕ} (hi : i < cnt e) (hj : j < cnt e) (hij : i ≠ j) {D F : Set M₂}
    (hfill : Section34FaceAlignedBandFilling
      (G (ends e).1 '' Cc (ends e).1) (G (ends e).1 '' Cp (ends e).1)
      (G (ends e).1 '' CpBd (ends e).1) (G (ends e).2 '' CpBd (ends e).2) (Tp e) D F
      (Pg e i) (Pg e j)) :
    Section34SeamMarkedBandFilling
      (G (ends e).1 '' Cc (ends e).1) (G (ends e).1 '' Cp (ends e).1)
      (G (ends e).2 '' Cp (ends e).2)
      (G (ends e).1 '' CpBd (ends e).1) (G (ends e).2 '' CpBd (ends e).2)
      (Sp e) (Tp e) D F (Pg e i) (Pg e j) := by
  have hseams := hfill.seams_subset_faces
  obtain ⟨P, u, R, g, a, A₀, A₁, δ₀, δ₁, hP, hu, hcell, hRfin, hR, hRP, hsolid,
    hg, hends, hside, hfront, hT, hfirst, hsecond, hcontact, hposition, ha, hinj,
    hzero, hone, hδ₀, hδ₁, hδ₀₀, hδ₀₁, hδ₁₀, hδ₁₁, hcover, hinter, hface₀, hface₁⟩ := id hfill
  let _ : Finite R.faces := hRfin.to_subtype
  have hJO : Pg e i ∪ Pg e j ⊆ interior (Sp e) := by
    intro x hx
    exact section34_inner_tube_subset_interior_outer hprep hpack e
      (hT (hsecond.symm.subset (hseams hx).1).2)
  obtain ⟨N, C, f, α, β, hN, -, hCdis, htarget, hcf⟩ :=
    exists_section34_paired_filling_seam_neighborhoods hprep hpack e hi hj hij hP hu
      hcell R hR hsolid.1 hRP hT hfront hfirst hsecond hseams isOpen_interior hJO
  have hfamily : ∀ k,
      IsPolyhedron (C k) ∧ C k ⊆ interior P ∧
      IsCylindricalDiagram (f k) spliceSquare (C k) ∧
      (∀ x ∈ spliceSquare, f k (x, 0) = f k (x, 1)) ∧
      u '' (f k '' section34MarkedAxis) = ![Pg e i, Pg e j] k ∧
      u '' (f k '' (section34MarkedRibbon 0 ∪ section34MarkedRibbon 2)) =
        u '' C k ∩ G (ends e).1 '' CpBd (ends e).1 ∧
      u '' (f k '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3)) =
        u '' C k ∩ G (ends e).2 '' CpBd (ends e).2 ∧
      (∀ l : Fin 4, u '' (f k '' section34MarkedRibbon l) = u '' C k ∩
        ![G (ends e).1 '' CpBd (ends e).1 ∩ G (ends e).2 '' Cp (ends e).2,
          G (ends e).2 '' CpBd (ends e).2 ∩ G (ends e).1 '' Cp (ends e).1,
          G (ends e).1 '' CpBd (ends e).1 \ interior (G (ends e).2 '' Cp (ends e).2),
          G (ends e).2 '' CpBd (ends e).2 \ interior (G (ends e).1 '' Cp (ends e).1)] l) ∧
      u '' C k ⊆ interior (Sp e) ∧ ![Pg e i, Pg e j] k ⊆ interior (u '' C k) ∧
      f k '' (section34CrossingQuadrant (α k) (β k) ×ˢ Icc (0 : ℝ) 1) = C k ∩ R.space := by
    intro k
    have hindex : Pg e (![i, j] k) = ![Pg e i, Pg e j] k := by fin_cases k <;> rfl
    obtain ⟨hC, hCP, hf, hfends, haxis, hA, hB, hpages, hCN, hJC, hquad⟩ := hcf k
    rw [hindex] at haxis hJC
    exact ⟨hC, hCP, hf, hfends, haxis, hA, hB, hpages, hCN.trans (hN k).2.2, hJC, hquad⟩
  obtain ⟨c, L, W, ρ, H, hcollar⟩ :=
    exists_section34_actual_collared_filling_cylinder hprep hpack e hP hu hcell R hR
      hsolid.1 hRP hT hfront hfirst hsecond hseams hfill
      (fun k => (hfamily k).1) (fun k => (hfamily k).2.1)
      (fun k => (hfamily k).2.2.1) (fun k => (hfamily k).2.2.2.2.1)
      (fun k => (hfamily k).2.2.2.2.2.1) (fun k => (hfamily k).2.2.2.2.2.2.1)
      (fun k => (hfamily k).2.2.2.2.2.2.2.1)
      (fun k => (hfamily k).2.2.2.2.2.2.2.2.2.1)
      (fun k => (hfamily k).2.2.2.1) α β
      (fun k => (hfamily k).2.2.2.2.2.2.2.2.2.2) hCdis hg hends hside
  have hcorrection := exists_actual_paired_seam_correction hu.injOn R hR hRP hg hends
    hside hfirst hsecond hδ₀ hδ₁ hδ₀₀ hδ₀₁ hδ₁₀ hδ₁₁ hcover hinter hface₀ hface₁
    (by
      intro k
      fin_cases k
      · exact hzero
      · exact hone)
    (fun k => (hfamily k).2.1.trans interior_subset)
    (fun k => (hfamily k).2.2.1) (fun k => (hfamily k).2.2.2.1)
    (fun k => (hfamily k).2.2.2.2.1) (fun k => (hfamily k).2.2.2.2.2.1)
    (fun k => (hfamily k).2.2.2.2.2.2.1) α β
    (fun k => (hfamily k).2.2.2.2.2.2.2.2.2.2)
  obtain ⟨hbase, hH, hHends, hHeq, hshell, hsupport, hc, hc1, hLfin, hL,
    hLB, hJL, hLnhds, haxisModel, hW, hWP, hWSp, hρ, hρzero, htrace,
    hpositive, hread, hfull, hlevels⟩ := hcollar
  exact ⟨P, u, R, g, a, A₀, A₁, δ₀, δ₁, hP, hu, hcell, hRfin, hR, hRP, hsolid,
    hg, hends, hside, hfront, hT, hfirst, hsecond, hcontact, hposition, ha, hinj,
    hzero, hone, hδ₀, hδ₁, hδ₀₀, hδ₀₁, hδ₁₀, hδ₁₁, hcover, hinter, hface₀, hface₁,
    C, f, α, β, hCdis, htarget, hfamily, c, L, W, ρ, H,
    hbase, hH, hHends, hHeq, hshell, hsupport, hc, hc1, hLfin, hL,
    hLB, hJL, hLnhds, haxisModel, hW, hWP, hWSp, hρ, hρzero, htrace,
    hpositive, hread, hfull, hlevels, hcorrection⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamMarkedBandFilling.lean ======
