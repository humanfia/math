-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingDiskMotion.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34DiskMotionTrace.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SecondVertexMotion.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SecondMotionCarriers.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SingleCircleAnnulusComponents.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SingleTraceSides.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SingleCrossingComponents.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CarrierSingleTraceRemoval.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34TargetDiskCancellation
import Submission.DG.Topology.PiecewiseLinear.Section34ContactSupport
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingDiskRims
import Submission.DG.Topology.PiecewiseLinear.Section34SupportedVertexModification
import Submission.DG.Topology.PiecewiseLinear.Section34CrossingPreservation
import Submission.DG.Topology.PiecewiseLinear.IsPLHomeomorphIntoMonoOfIsPLCellOn
import Submission.DG.Topology.PiecewiseLinear.Section34ModelMotionTransport
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingConditionsAfterCancellation
import Submission.DG.Topology.PiecewiseLinear.Section34AnnularBandNeighborhood
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingSideConnectivity
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingGenerators
import Submission.DG.Topology.PiecewiseLinear.SphericalCircleBicollar
import Submission.DG.Topology.Connected.BicollarComplement
import Submission.DG.Topology.PiecewiseLinear.Section34CrossingSideConnectivity
import Submission.DG.Topology.PiecewiseLinear.Section34CrossingOutsideDensity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingDiskMotion.lean ======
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

theorem exists_section34_piercing_disk_cancellation_motion
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') {i : ℕ} (hi : i < cnt e)
    {D : Set M₂} (hD : IsPLCellOn 2 D (Pg e i))
    (hDT : D ⊆ G (ends e).2 '' Bb e ∩ Tp e)
    (htrace : D ∩ G (ends e).1 '' CpBd (ends e).1 = Pg e i) :
    ∃ I : Set (Fin (cnt e)), I.Nonempty ∧ Nat.card I < cnt e ∧
      ∃ (K : Set M₂) (ψ : M₂ ≃ₜ M₂), IsCompact K ∧ K ⊆ interior (Sp e) ∧ EqOn ψ id Kᶜ ∧
        IsPLOn 3 3 ψ (interior (G (ends e).1 '' Cc (ends e).1)) ∧
        Disjoint K (G (ends e).1 '' (Ab₀ e ∪ Ab₁ e)) ∧
        Disjoint K (G (ends e).2 '' (Bb₀ e ∪ Bb₁ e)) ∧
        (∀ j : I, Disjoint K (Pg e j.1.val)) ∧
        G (ends e).1 '' CpBd (ends e).1 ∩ ψ '' (G (ends e).2 '' CpBd (ends e).2) =
          ⋃ j : I, Pg e j.1.val := by
  obtain ⟨F, C, hF, hFA, hC, hCT, hmeet, -, -⟩ :=
    exists_section34_filling_with_exact_first_trace hprep hpack e hi hD hDT htrace
  obtain ⟨I, hne, hcard, hsubtrace, -, hclosed⟩ :=
    exists_section34_strict_trace_subfamily_after_disk hprep hpack e hi hF hFA
  have hFrim := section34_piercing_disk_disjoint_first_rims hprep hpack e hi hF hFA
  have hArimclosed : IsClosed (G (ends e).1 '' (Ab₀ e ∪ Ab₁ e)) := by
    rw [image_union]
    have hends := (section34_piercing_annuli hprep hpack e).1.ends_isCompact
    exact (hends.1.union hends.2).isClosed
  have hTS := section34_inner_tube_subset_interior_outer hprep hpack e
  have hrimclosed : IsClosed (G (ends e).2 '' (Bb₀ e ∪ Bb₁ e)) := by
    rw [image_union]
    have hends := (section34_piercing_annuli hprep hpack e).2.ends_isCompact
    exact (hends.1.union hends.2).isClosed
  obtain ⟨-, hCc, hCpCc, -, hCp, -, -, -, -, -, -, -, hSnCc, -, hAa, hBb, -⟩ := hprep
  obtain ⟨hG, -, -, htube, -, -, -, -, hBrim, -, hGCp, -⟩ := hpack
  obtain ⟨P, r, u, hr, hu, hCcEq, -⟩ := (hCc (ends e).1).image (hG (ends e).1)
  have hSpCc : Sp e ⊆ G (ends e).1 '' Cc (ends e).1 := by
    rw [(htube e).1]
    exact image_mono (hSnCc e _ (Or.inl rfl))
  have hAP : G (ends e).1 '' Cp (ends e).1 ⊆ u '' P := by
    rw [← hCcEq]
    exact image_mono (hCpCc _).2.1
  have hΩP : interior (Sp e) ⊆ interior (u '' P) := by
    rw [← hCcEq]
    exact interior_mono hSpCc
  have hArimBd : G (ends e).1 '' (Ab₀ e ∪ Ab₁ e) ⊆ G (ends e).1 '' CpBd (ends e).1 :=
    image_mono ((union_subset (hAa e).2.first_subset (hAa e).2.second_subset).trans
      ((hAa e).1 ▸ inter_subset_left))
  have hCΩ : C ⊆ interior (Sp e) \
      (G (ends e).1 '' (Ab₀ e ∪ Ab₁ e) ∪ G (ends e).2 '' (Bb₀ e ∪ Bb₁ e)) := by
    intro x hx
    refine ⟨hTS (hCT hx), ?_⟩
    rintro (hxA | hxB)
    · exact disjoint_left.mp hFrim (hmeet.subset ⟨hArimBd hxA, hx⟩) hxA
    · exact disjoint_left.mp (hBrim e).2 hxB (hCT hx)
  have hR : ((G (ends e).1 '' CpBd (ends e).1 \ C) ∩
      G (ends e).2 '' CpBd (ends e).2) =
      (G (ends e).1 '' CpBd (ends e).1 ∩ G (ends e).2 '' CpBd (ends e).2) \ F := by
    rw [← hmeet]
    ext x
    simp only [mem_inter_iff, mem_sdiff]
    tauto
  obtain ⟨K, ψ, hK, hKS, hfix, hψ, hKR, -, hcancel⟩ :=
    hu.exists_relative_second_disk_cancellation ⟨r, hr⟩ ((hCp _).image (hGCp _)) hAP
      ((hCp _).image (hGCp _)) hC hD hF hmeet htrace
      ((hDT.trans inter_subset_left).trans (image_mono (hBb e).1))
      (hR ▸ hclosed) (isOpen_interior.sdiff (hArimclosed.union hrimclosed)) hCΩ
      (sdiff_subset.trans hΩP)
  rw [← hCcEq] at hψ
  rw [hR, hsubtrace] at hKR hcancel
  refine ⟨I, hne, hcard, K, ψ, hK, hKS.trans sdiff_subset, hfix, hψ, ?_, ?_, ?_, hcancel⟩
  · exact disjoint_left.mpr fun _ hx hxR => (hKS hx).2 (Or.inl hxR)
  · exact disjoint_left.mpr fun _ hx hxR => (hKS hx).2 (Or.inr hxR)
  · exact fun j => hKR.mono_right (subset_iUnion (fun k : I => Pg e k.1.val) j)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingDiskMotion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34DiskMotionTrace.lean ======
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

theorem section34_disk_motion_active_trace
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') (I : Set (Fin (cnt e)))
    (ψ : M₂ ≃ₜ M₂) {K : Set M₂} (hK : IsCompact K) (hKS : K ⊆ interior (Sp e))
    (hfix : EqOn ψ id Kᶜ) (hrimA : Disjoint K (G (ends e).1 '' (Ab₀ e ∪ Ab₁ e)))
    (hrim : Disjoint K (G (ends e).2 '' (Bb₀ e ∪ Bb₁ e)))
    (hkeep : ∀ j : I, Disjoint K (Pg e j.1.val))
    (hcancel : G (ends e).1 '' CpBd (ends e).1 ∩ ψ '' (G (ends e).2 '' CpBd (ends e).2) =
      ⋃ j : I, Pg e j.1.val) :
    let G' := section34VertexModification G (ends e).2 ψ
    (G' (ends e).1 '' CpBd (ends e).1 ∩ G' (ends e).2 '' CpBd (ends e).2 ⊆
      G' (ends e).1 '' (Aa e \ (Ab₀ e ∪ Ab₁ e)) ∩
        G' (ends e).2 '' (Bb e \ (Bb₀ e ∪ Bb₁ e)) ∩ interior (Tp e)) ∧
    (G' (ends e).1 '' Ab₀ e ⊆ interior (G' (ends e).2 '' Cp (ends e).2) ∧
      Disjoint (G' (ends e).1 '' Ab₁ e) (G' (ends e).2 '' Cp (ends e).2)) ∧
    (G' (ends e).2 '' Bb e ⊆ interior (Sp e) ∧
      Disjoint (G' (ends e).2 '' (Bb₀ e ∪ Bb₁ e)) (Tp e)) ∧
    G' (ends e).1 '' Aa e ∩ G' (ends e).2 '' Bb e = ⋃ j : I, Pg e j.1.val ∧
    (∀ j : I, IsPolyhedralSphere (n := 3) 1 (Pg e j.1.val)) ∧
    (Pairwise fun j k : I => Disjoint (Pg e j.1.val) (Pg e k.1.val)) ∧
    ∀ y ∈ G' (ends e).1 '' Aa e ∩ G' (ends e).2 '' Bb e,
      ∃ c ∈ (plGroupoid 3).maximalAtlas M₂, y ∈ c.source ∧
        HasPLCrossingAt (c '' (G' (ends e).1 '' Aa e ∩ c.source))
          (c '' (G' (ends e).2 '' Bb e ∩ c.source)) (c y) := by
  let G' := section34VertexModification G (ends e).2 ψ
  obtain ⟨-, -, -, -, -, -, -, -, hends, -, -, -, -, -, hAa, hBb, -⟩ := hprep
  obtain ⟨-, -, -, -, -, -, hmeetOld, hsideOld, hBbOld, -, -, -, -, -, -, -, -, hPg, hdis,
    hcross, -⟩ := hpack
  have hGa : G' (ends e).1 = G (ends e).1 :=
    section34VertexModification_of_ne G (ends e).2 ψ (hends e).1
  have hGb : G' (ends e).2 = ψ ∘ G (ends e).2 :=
    section34VertexModification_self G (ends e).2 ψ
  have hAB : Aa e ⊆ CpBd (ends e).1 := (hAa e).1 ▸ inter_subset_left
  have hBB : Bb e ⊆ CpBd (ends e).2 := (hBb e).1
  have hfixPg (j : I) : EqOn ψ id (Pg e j.1.val) :=
    fun _ hx => hfix (disjoint_right.mp (hkeep j) hx)
  have hfull : G' (ends e).1 '' CpBd (ends e).1 ∩ G' (ends e).2 '' CpBd (ends e).2 =
      ⋃ j : I, Pg e j.1.val := by rw [hGa, hGb, image_comp]; exact hcancel
  have hmeet : G' (ends e).1 '' CpBd (ends e).1 ∩ G' (ends e).2 '' CpBd (ends e).2 ⊆
      G' (ends e).1 '' (Aa e \ (Ab₀ e ∪ Ab₁ e)) ∩
        G' (ends e).2 '' (Bb e \ (Bb₀ e ∪ Bb₁ e)) ∩ interior (Tp e) := by
    intro y hy
    obtain ⟨j, hyj⟩ := mem_iUnion.mp (hfull ▸ hy)
    have hold := (hPg e j.1.val j.1.isLt).2 hyj
    have hbdOld : y ∈ G (ends e).1 '' CpBd (ends e).1 ∩ G (ends e).2 '' CpBd (ends e).2 :=
      ⟨image_mono (sdiff_subset.trans hAB) hold.1, image_mono (sdiff_subset.trans hBB) hold.2⟩
    refine ⟨⟨?_, ?_⟩, (hmeetOld e hbdOld).2⟩
    · rw [hGa]
      exact hold.1
    · rw [hGb, image_comp]
      exact ⟨y, hold.2, hfixPg j hyj⟩
  have htr : G' (ends e).1 '' Aa e ∩ G' (ends e).2 '' Bb e = ⋃ j : I, Pg e j.1.val := by
    apply Subset.antisymm
    · intro y hy
      exact hfull ▸ And.intro (image_mono hAB hy.1) (image_mono hBB hy.2)
    · intro y hy
      have hm := hmeet (hfull.symm ▸ hy)
      exact ⟨image_mono sdiff_subset hm.1.1, image_mono sdiff_subset hm.1.2⟩
  have hfixS : EqOn ψ id (interior (Sp e))ᶜ :=
    hfix.mono (compl_subset_compl.mpr hKS)
  have hψS : ψ '' interior (Sp e) = interior (Sp e) :=
    image_eq_of_homeomorph_eqOn_compl_of_subset ψ hfixS Subset.rfl
  have hfixRim : EqOn ψ id (G (ends e).2 '' (Bb₀ e ∪ Bb₁ e)) :=
    fun _ hx => hfix (disjoint_right.mp hrim hx)
  have hfixA : EqOn ψ id (G (ends e).1 '' (Ab₀ e ∪ Ab₁ e)) :=
    fun _ hx => hfix (disjoint_right.mp hrimA hx)
  have hside : G' (ends e).1 '' Ab₀ e ⊆ interior (G' (ends e).2 '' Cp (ends e).2) ∧
      Disjoint (G' (ends e).1 '' Ab₁ e) (G' (ends e).2 '' Cp (ends e).2) := by
    rw [hGa, hGb, image_comp, ← ψ.image_interior]
    constructor
    · intro x hx
      exact ⟨x, (hsideOld e).1 hx, hfixA (image_mono subset_union_left hx)⟩
    · apply disjoint_left.mpr
      rintro x hxA ⟨y, hy, hyx⟩
      have hxy : y = x := ψ.injective
        (hyx.trans (hfixA (image_mono subset_union_right hxA)).symm)
      exact disjoint_left.mp (hsideOld e).2 hxA (hxy ▸ hy)
  refine ⟨hmeet, hside, ⟨?_, ?_⟩, htr, fun j => (hPg e j.1.val j.1.isLt).1, ?_, ?_⟩
  · change G' (ends e).2 '' Bb e ⊆ interior (Sp e)
    rw [hGb, image_comp, ← hψS]
    exact image_mono (hBbOld e).1
  · change Disjoint (G' (ends e).2 '' (Bb₀ e ∪ Bb₁ e)) (Tp e)
    rw [hGb, image_comp, hfixRim.image_eq, image_id]
    exact (hBbOld e).2
  · intro j k hjk
    exact hdis e j.1.val j.1.isLt k.1.val k.1.isLt
      (fun h => hjk (Subtype.ext (Fin.ext h)))
  · intro y hy
    obtain ⟨j, hyj⟩ := mem_iUnion.mp (htr ▸ hy)
    have hold := (hPg e j.1.val j.1.isLt).2 hyj
    obtain ⟨c, hc, hyc, hcrossc⟩ := hcross e y
      ⟨image_mono sdiff_subset hold.1, image_mono sdiff_subset hold.2⟩
    refine ⟨c, hc, hyc, ?_⟩
    change HasPLCrossingAt (c '' (G' (ends e).1 '' Aa e ∩ c.source))
      (c '' (G' (ends e).2 '' Bb e ∩ c.source)) (c y)
    rw [hGa, hGb, image_comp]
    exact hcrossc.image_right_of_fixed_neighborhood ψ hK.isClosed.isOpen_compl hfix
      (disjoint_right.mp (hkeep j) hyj) hyc

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34DiskMotionTrace.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SecondVertexMotion.lean ======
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

theorem section34_second_vertex_motion_properties
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e₀ : Section34EdgeIndex 𝒦 𝒦') (ψ : M₂ ≃ₜ M₂) {K : Set M₂}
    (hK : IsCompact K) (hKS : K ⊆ interior (Sp e₀)) (hfix : EqOn ψ id Kᶜ)
    (hψ : IsPLOn 3 3 ψ (interior (G (ends e₀).1 '' Cc (ends e₀).1))) :
    let G' := section34VertexModification G (ends e₀).2 ψ
    (∀ w, IsPLHomeomorphInto 3 (G' w) (Cc w)) ∧
    (∀ w, IsPLHomeomorphInto 3 (G' w) (Cp w)) ∧
    (∀ w, G' w '' Cc w ⊆ Q w) ∧
    (∀ e, Sp e = G' (ends e).1 '' Sn e ∧ Tp e = G' (ends e).1 '' Tn e) ∧
    (∀ w, EqOn (G' w) (G w) {x ∈ Cc w | G w x ∉ interior (Sp e₀)}) ∧
    (∀ w, ∀ x ∈ Cp w, G w x ∈ interior (Sp e₀) → G' w x ∈ interior (Sp e₀)) ∧
    ∀ e, e ≠ e₀ → G' (ends e).1 '' Aa e = G (ends e).1 '' Aa e ∧
      G' (ends e).2 '' Bb e = G (ends e).2 '' Bb e := by
  let a := (ends e₀).1
  let b := (ends e₀).2
  let G' := section34VertexModification G b ψ
  obtain ⟨-, hCc, hsub, -, hCp, -, -, -, hends, -, -, -, hSnCc, -⟩ := id hprep
  obtain ⟨hG, hQ, hSn, htubes, -⟩ := id hpack
  have hGa : G' a = G a := section34VertexModification_of_ne G b ψ (hends e₀).1
  have hGb : G' b = ψ ∘ G b := section34VertexModification_self G b ψ
  have hGother {w : Section34VertexIndex 𝒦 𝒦'} (hw : w ≠ b) : G' w = G w :=
    section34VertexModification_of_ne G b ψ hw
  have hfixS : EqOn ψ id (interior (Sp e₀))ᶜ :=
    hfix.mono (compl_subset_compl.mpr hKS)
  have hoff : ∀ w, EqOn (G' w) (G w) {x ∈ Cc w | G w x ∉ interior (Sp e₀)} :=
    fun w x hx => section34VertexModification_eqOn G b ψ hfixS w hx.2
  have hin : ∀ w, ∀ x ∈ Cp w, G w x ∈ interior (Sp e₀) → G' w x ∈ interior (Sp e₀) :=
    fun w x _ hx => (section34VertexModification_mem_iff G b ψ hfixS w x).mpr hx
  have hSpCc : Sp e₀ ⊆ G a '' Cc a := by
    rw [(htubes e₀).1]
    exact image_mono (hSnCc e₀ a (Or.inl rfl))
  have hG' : ∀ w, IsPLHomeomorphInto 3 (G' w) (Cc w) := by
    intro w
    by_cases hw : w = b
    · subst w
      rw [hGb]
      exact (hG b).postcomp_of_supported_isPLOn (hCc b) ψ hψ isOpen_interior
        hK.isClosed (hKS.trans (interior_mono hSpCc)) hfix
    · rw [hGother hw]
      exact hG w
  have hQb : Sp e₀ ⊆ Q b := (htubes e₀).1 ▸ (hSn e₀).2
  have hψQb : ψ '' Q b = Q b :=
    image_eq_of_homeomorph_eqOn_compl_of_subset ψ hfix (hKS.trans (interior_subset.trans hQb))
  have hQ' : ∀ w, G' w '' Cc w ⊆ Q w := by
    intro w
    by_cases hw : w = b
    · subst w
      rw [hGb, image_comp, ← hψQb]
      exact image_mono (hQ b)
    · rw [hGother hw]
      exact hQ w
  have htubes' : ∀ e, Sp e = G' (ends e).1 '' Sn e ∧ Tp e = G' (ends e).1 '' Tn e := by
    intro e
    by_cases he : e = e₀
    · subst e
      change Sp e₀ = G' a '' Sn e₀ ∧ Tp e₀ = G' a '' Tn e₀
      rw [hGa]
      exact htubes e₀
    · exact section34Step_other_tube_images hprep hpack G' e₀ hoff e he
  exact ⟨hG', fun w => (hG' w).mono_of_isPLCellOn (hCp w) (hsub w).2.1,
    hQ', htubes', hoff, hin, section34Step_other_annulus_images hprep hpack G' e₀ hoff⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SecondVertexMotion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SecondMotionCarriers.lean ======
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

theorem section34_second_motion_cross_carriers
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e₀ : Section34EdgeIndex 𝒦 𝒦') (ψ : M₂ ≃ₜ M₂)
    (hfix : EqOn ψ id (interior (Sp e₀))ᶜ)
    (hforeign : ∀ e, e ≠ e₀ →
      ((ends e₀).2 = (ends e).1 ∨ (ends e₀).2 = (ends e).2) →
        EqOn ψ id (G (ends e₀).2 '' Sn e)) :
    let G' := section34VertexModification G (ends e₀).2 ψ
    ∀ e, G' (ends e).2 '' Sn e ⊆ Q (ends e).1 ∧
      G' (ends e).1 '' Sn e ⊆ Q (ends e).2 := by
  let a := (ends e₀).1
  let b := (ends e₀).2
  let G' := section34VertexModification G b ψ
  obtain ⟨-, -, -, -, -, -, -, -, hends, -, -, -, hSnCc, -⟩ := hprep
  obtain ⟨-, hQ, hSn, htube, -⟩ := hpack
  have hGa : G' a = G a := section34VertexModification_of_ne G b ψ (hends e₀).1
  have hGb : G' b = ψ ∘ G b := section34VertexModification_self G b ψ
  have hSpQa : interior (Sp e₀) ⊆ Q a := by
    rw [(htube e₀).1]
    exact interior_subset.trans ((image_mono (hSnCc e₀ a (Or.inl rfl))).trans (hQ a))
  have hψQa : ψ '' Q a = Q a :=
    image_eq_of_homeomorph_eqOn_compl_of_subset ψ hfix hSpQa
  have hforeignImage (e : Section34EdgeIndex 𝒦 𝒦') (he : e ≠ e₀)
      (w : Section34VertexIndex 𝒦 𝒦') (hw : w = (ends e).1 ∨ w = (ends e).2) :
      G' w '' Sn e = G w '' Sn e := by
    by_cases hwb : w = b
    · subst w
      rw [hGb, image_comp]
      exact ((hforeign e he hw).image_eq).trans (image_id' _)
    · have heq : G' w = G w := section34VertexModification_of_ne G b ψ hwb
      rw [heq]
  change ∀ e, G' (ends e).2 '' Sn e ⊆ Q (ends e).1 ∧
    G' (ends e).1 '' Sn e ⊆ Q (ends e).2
  intro e
  by_cases he : e = e₀
  · subst e
    change G' b '' Sn e₀ ⊆ Q a ∧ G' a '' Sn e₀ ⊆ Q b
    rw [hGa, hGb, image_comp]
    exact ⟨fun x hx => hψQa ▸ image_mono (hSn e₀).1 hx, (hSn e₀).2⟩
  · rw [hforeignImage e he _ (Or.inr rfl), hforeignImage e he _ (Or.inl rfl)]
    exact hSn e

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SecondMotionCarriers.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SingleCircleAnnulusComponents.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLSphere.exists_connected_pair_cover_annulus_sdiff_circle {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S A A₀ A₁ J : Set E} (hS : IsPLSphere 2 S) (hA : IsAnnulusOn A A₀ A₁)
    (hAS : A ⊆ S) (hJ : IsPLSphere 1 J) (hJA : J ⊆ A)
    (hends : Disjoint J (A₀ ∪ A₁)) :
    ∃ L R : Set E, IsConnected L ∧ IsConnected R ∧ L ∪ R = A \ J := by
  obtain ⟨hchart⟩ := hS.nonempty_chartedSpace_two
  let _ := hchart
  let _ := hA.locallyConnectedSpace
  have hA' := hA.preimage_subtype hAS
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.mp
    (isOpen_interior : IsOpen (interior ((Subtype.val : S → E) ⁻¹' A)))
  have hJO : J ⊆ O := by
    intro x hx
    have hxA : (⟨x, hAS (hJA hx)⟩ : S) ∈ (Subtype.val : S → E) ⁻¹' A := hJA hx
    have hxint := (mem_interior_iff_notMem_frontier hxA).mpr fun hfr =>
      disjoint_left.mp hends hx (hA'.frontier_subset hfr)
    exact show (⟨x, hAS (hJA hx)⟩ : S) ∈ (Subtype.val : S → E) ⁻¹' O from
      hOeq.symm ▸ hxint
  have hOA : O ∩ S ⊆ A := by
    rintro x ⟨hxO, hxS⟩
    have hx : (⟨x, hxS⟩ : S) ∈ (Subtype.val : S → E) ⁻¹' O := hxO
    have hxint : (⟨x, hxS⟩ : S) ∈ interior ((Subtype.val : S → E) ⁻¹' A) :=
      hOeq ▸ hx
    exact show (⟨x, hxS⟩ : S) ∈ (Subtype.val : S → E) ⁻¹' A from
      interior_subset hxint
  obtain ⟨W, ρ, -, -, hWO, hW, hρ, hzero⟩ :=
    hS.exists_bicollar_of_isPLSphere_one hJ (hJA.trans hAS)
      (mem_nhdsSetWithin.mpr ⟨O, hO, hJO, hOA⟩)
  have hWA : W ⊆ A := hWO
  have hW' : W ∈ 𝓝ˢ[A] J := nhdsSetWithin_mono_right hAS hW
  obtain ⟨a, ha, b, hb, hpair⟩ :=
    DifferentialGeometry.Topology.exists_connectedComponentIn_pair_sdiff_of_bicollar
      hA.isConnected.isPreconnected hJ.isConnected hJ.isPolyhedron.isClosed hWA hW'
      hρ.isPiecewiseAffineOn.continuousOn hρ.bijOn hzero
  refine ⟨connectedComponentIn (A \ J) a, connectedComponentIn (A \ J) b,
    isConnected_connectedComponentIn_iff.mpr ha,
    isConnected_connectedComponentIn_iff.mpr hb, ?_⟩
  apply Subset.antisymm
    (union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _))
  intro x hx
  rcases hpair x hx with hxa | hxb
  · exact Or.inl (hxa ▸ mem_connectedComponentIn hx)
  · exact Or.inr (hxb ▸ mem_connectedComponentIn hx)

theorem IsPLCellOn.exists_connected_pair_cover_annulus_sdiff_circle {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B A A₀ A₁ J : Set M} (hS : IsPLCellOn 3 S B) (hA : IsAnnulusOn A A₀ A₁)
    (hAB : A ⊆ B) (hJ : IsPolyhedralSphere (n := 3) 1 J) (hJA : J ⊆ A)
    (hends : Disjoint J (A₀ ∪ A₁)) :
    ∃ L R : Set M, IsConnected L ∧ IsConnected R ∧ L ∪ R = A \ J := by
  obtain ⟨P, r, u, hr, hu, -, hB⟩ := hS
  have hP : IsPLBall 3 P := ⟨r, hr⟩
  have hfront : frontier P ⊆ P := hP.isPolyhedron.isClosed.frontier_subset
  rw [hr.image_stdSimplexBoundary_eq_frontier] at hB
  have hAP : A ⊆ u '' P := hAB.trans (hB ▸ image_mono hfront)
  have hJP : J ⊆ u '' P := hJA.trans hAP
  let τ := Function.invFunOn u P
  have hleft : LeftInvOn τ u P := hu.injOn.leftInvOn_invFunOn
  have hright : RightInvOn τ u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
  have hτc : ContinuousOn τ (u '' P) := (hu.isPLOn_inverse hleft).continuousOn
  have hτi : InjOn τ (u '' P) := by
    intro x hx y hy hxy
    rw [← hright hx, ← hright hy, hxy]
  have hA' := hA.image_of_continuousOn_injOn (hτc.mono hAP) (hτi.mono hAP)
  have hA'S : τ '' A ⊆ frontier P := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ : x ∈ u '' frontier P := hB ▸ hAB hx
    rw [hleft (hfront hz)]
    exact hz
  have hJ' : IsPLSphere 1 (τ '' J) := hu.isPLSphere_invFunOn_image hJ hJP
  have hends' : Disjoint (τ '' J) ((τ '' A₀) ∪ (τ '' A₁)) := by
    rw [← image_union]
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hyP := hAP ((union_subset hA.first_subset hA.second_subset) hy)
    exact disjoint_left.mp hends hx (hτi (hJP hx) hyP hxy.symm ▸ hy)
  obtain ⟨L, R, hL, hR, hLR⟩ :=
    hP.isPLSphere_frontier.exists_connected_pair_cover_annulus_sdiff_circle
      hA' hA'S hJ' (image_mono hJA) hends'
  have hsub : L ∪ R ⊆ P := hLR ▸ sdiff_subset.trans (hA'S.trans hfront)
  refine ⟨u '' L, u '' R,
    hL.image u (hu.continuousOn.mono (subset_union_left.trans hsub)),
    hR.image u (hu.continuousOn.mono (subset_union_right.trans hsub)), ?_⟩
  rw [← image_union, hLR, ← (hτi.mono hAP).image_sdiff_subset hJA, image_image]
  exact (image_congr (s := A \ J) fun x hx => hright (hAP hx.1)).trans (image_id' (A \ J))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SingleCircleAnnulusComponents.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SingleTraceSides.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem connected_sides_of_pair_cover {M : Type*} [TopologicalSpace M]
    {A X J L R : Set M} (hX : IsClosed X) (htrace : A ∩ frontier X = J)
    (hL : IsConnected L) (hR : IsConnected R) (hcover : L ∪ R = A \ J)
    (hpos : (A ∩ interior X).Nonempty) (hneg : (A \ X).Nonempty)
    (hattach : J ⊆ closure (A ∩ interior X)) :
    IsConnected (A ∩ X) ∧ IsConnected (A \ X) := by
  have hside (Y : Set M) (hY : IsConnected Y) (hYA : Y ⊆ A \ J) :
      Y ⊆ interior X ∨ Y ⊆ Xᶜ := by
    apply hY.isPreconnected.subset_or_subset isOpen_interior hX.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset)
    intro x hx
    by_cases hxX : x ∈ X
    · exact Or.inl ((mem_interior_iff_notMem_frontier hxX).mpr
        (fun hxfr => (hYA hx).2 (htrace.subset ⟨(hYA hx).1, hxfr⟩)))
    · exact Or.inr hxX
  have hLA : L ⊆ A \ J := subset_union_left.trans hcover.subset
  have hRA : R ⊆ A \ J := subset_union_right.trans hcover.subset
  have hposA : A ∩ interior X ⊆ A \ J := by
    rintro x ⟨hxA, hxX⟩
    exact ⟨hxA, fun hxJ => disjoint_left.mp disjoint_interior_frontier hxX
      (htrace.superset hxJ).2⟩
  have hnegA : A \ X ⊆ A \ J := by
    rintro x ⟨hxA, hxX⟩
    exact ⟨hxA, fun hxJ => hxX (hX.frontier_subset (htrace.superset hxJ).2)⟩
  have heq {Y Z : Set M} (hYZ : Y ∪ Z = A \ J)
      (hY : Y ⊆ interior X) (hZ : Z ⊆ Xᶜ) :
      A ∩ interior X = Y ∧ A \ X = Z := by
    constructor
    · apply Subset.antisymm
      · intro x hx
        rcases hYZ.superset (hposA hx) with hy | hz
        · exact hy
        · exact (hZ hz (interior_subset hx.2)).elim
      · exact fun _ hx => ⟨(hYZ.subset (Or.inl hx)).1, hY hx⟩
    · apply Subset.antisymm
      · intro x hx
        rcases hYZ.superset (hnegA hx) with hy | hz
        · exact (hx.2 (interior_subset (hY hy))).elim
        · exact hz
      · exact fun _ hx => ⟨(hYZ.subset (Or.inr hx)).1, hZ hx⟩
  have hboth : IsConnected (A ∩ interior X) ∧ IsConnected (A \ X) := by
    rcases hside L hL hLA with hLi | hLo <;> rcases hside R hR hRA with hRi | hRo
    · obtain ⟨x, hx⟩ := hneg
      rcases hcover.superset (hnegA hx) with hxL | hxR
      · exact (hx.2 (interior_subset (hLi hxL))).elim
      · exact (hx.2 (interior_subset (hRi hxR))).elim
    · obtain ⟨hp, hn⟩ := heq hcover hLi hRo
      exact ⟨hp.symm ▸ hL, hn.symm ▸ hR⟩
    · obtain ⟨hp, hn⟩ := heq ((union_comm R L).trans hcover) hRi hLo
      exact ⟨hp.symm ▸ hR, hn.symm ▸ hL⟩
    · obtain ⟨x, hx⟩ := hpos
      rcases hcover.superset (hposA hx) with hxL | hxR
      · exact (hLo hxL (interior_subset hx.2)).elim
      · exact (hRo hxR (interior_subset hx.2)).elim
  refine ⟨hboth.1.subset_closure (inter_subset_inter_right A interior_subset) ?_, hboth.2⟩
  rintro x ⟨hxA, hxX⟩
  by_cases hxi : x ∈ interior X
  · exact subset_closure ⟨hxA, hxi⟩
  · exact hattach (htrace.subset ⟨hxA, subset_closure hxX, hxi⟩)

theorem IsPLCellOn.isConnected_annulus_sides_of_single_circle {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B A A₀ A₁ J X : Set M} (hS : IsPLCellOn 3 S B) (hA : IsAnnulusOn A A₀ A₁)
    (hAB : A ⊆ B) (hJ : IsPolyhedralSphere (n := 3) 1 J) (hJA : J ⊆ A)
    (hends : Disjoint J (A₀ ∪ A₁)) (hX : IsClosed X) (htrace : A ∩ frontier X = J)
    (hpos : (A ∩ interior X).Nonempty) (hneg : (A \ X).Nonempty)
    (hattach : J ⊆ closure (A ∩ interior X)) :
    IsConnected (A ∩ X) ∧ IsConnected (A \ X) := by
  obtain ⟨L, R, hL, hR, hcover⟩ :=
    hS.exists_connected_pair_cover_annulus_sdiff_circle hA hAB hJ hJA hends
  exact connected_sides_of_pair_cover hX htrace hL hR hcover hpos hneg hattach

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SingleTraceSides.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SingleCrossingComponents.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.mem_closure_annulus_sides_of_chart_crossing {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B X Xb A A₀ A₁ : Set M} (hS : IsPLCellOn 3 S B) (hX : IsPLCellOn 3 X Xb)
    (hA : IsAnnulusOn A A₀ A₁) (hAB : A ⊆ B) {x : M}
    (hxA : x ∈ A) (hxX : x ∈ Xb) (hxends : x ∉ A₀ ∪ A₁)
    (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) (hxc : x ∈ c.source)
    (hcross : HasPLCrossingAt (c '' (A ∩ c.source)) (c '' (Xb ∩ c.source)) (c x)) :
    x ∈ closure (A ∩ interior X) ∧ x ∈ closure (A \ X) := by
  have hreg : closure (interior X) = X := by
    rw [← hX.sdiff_boundary_eq_interior]
    exact hX.closure_sdiff_boundary
  have hball := fun N hN => hS.exists_ball_chart_in_annulus hA hAB hxA hxends (N := N) hN
  have hfront : x ∈ frontier X := hX.boundary_eq_frontier ▸ hxX
  have hcross' := hX.boundary_eq_frontier ▸ hcross
  have hxcl : x ∈ closure (interior X) := hreg.symm ▸ hX.boundary_subset hxX
  obtain ⟨V, -, -, -, hV⟩ := exists_connected_inside_slice_of_chart_crossing
    hX.isCompact.isClosed hxcl c hxc hcross' hball
  obtain ⟨W, -, -, -, hW⟩ := exists_connected_outside_slice_of_chart_crossing
    hX.isCompact.isClosed hreg c hxc hcross' hfront hball
  exact ⟨closure_mono inter_subset_left hV, closure_mono inter_subset_left hW⟩

theorem IsPLCellOn.isConnected_annulus_sides_of_single_crossing {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B X Xb A A₀ A₁ J : Set M} (hS : IsPLCellOn 3 S B) (hX : IsPLCellOn 3 X Xb)
    (hA : IsAnnulusOn A A₀ A₁) (hAB : A ⊆ B)
    (hJ : IsPolyhedralSphere (n := 3) 1 J) (hends : Disjoint J (A₀ ∪ A₁))
    (htrace : A ∩ Xb = J)
    (hcross : ∀ x ∈ J, ∃ c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
      x ∈ c.source ∧
        HasPLCrossingAt (c '' (A ∩ c.source)) (c '' (Xb ∩ c.source)) (c x)) :
    IsConnected (A ∩ X) ∧ IsConnected (A \ X) := by
  have hcl : ∀ x ∈ J, x ∈ closure (A ∩ interior X) ∧ x ∈ closure (A \ X) := by
    intro x hx
    obtain ⟨c, hxc, hcross⟩ := hcross x hx
    exact hS.mem_closure_annulus_sides_of_chart_crossing hX hA hAB
      (htrace.superset hx).1 (htrace.superset hx).2
      (fun h => disjoint_left.mp hends hx h) c hxc hcross
  have hne : J.Nonempty := by
    obtain ⟨T, hT⟩ := hJ
    exact T.piece.bijOn.image_eq ▸ hT.nonempty.image T.piece.map
  obtain ⟨x, hx⟩ := hne
  have hpos := closure_nonempty_iff.mp ⟨x, (hcl x hx).1⟩
  have hneg := closure_nonempty_iff.mp ⟨x, (hcl x hx).2⟩
  apply hS.isConnected_annulus_sides_of_single_circle hA hAB hJ
    (htrace.symm.subset.trans inter_subset_left) hends hX.isCompact.isClosed
    (hX.boundary_eq_frontier ▸ htrace) hpos hneg
  exact fun x hx => (hcl x hx).1

theorem IsPLCellOn.component_conditions_of_single_crossing {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B X Xb A A₀ A₁ J : Set M} (hS : IsPLCellOn 3 S B) (hX : IsPLCellOn 3 X Xb)
    (hA : IsAnnulusOn A A₀ A₁) (hAB : A ⊆ B)
    (hJ : IsPolyhedralSphere (n := 3) 1 J) (hends : Disjoint J (A₀ ∪ A₁))
    (htrace : A ∩ Xb = J)
    (hcross : ∀ x ∈ J, ∃ c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
      x ∈ c.source ∧
        HasPLCrossingAt (c '' (A ∩ c.source)) (c '' (Xb ∩ c.source)) (c x)) (T : Set M) :
    (∃ a ∈ A ∩ X, ∀ z ∈ A ∩ X, z ∉ T → z ∈ connectedComponentIn (A ∩ X) a) ∧
      ∃ b ∈ A \ X, ∀ z ∈ A \ X, z ∉ T → z ∈ connectedComponentIn (A \ X) b := by
  obtain ⟨hin, hout⟩ := hS.isConnected_annulus_sides_of_single_crossing
    hX hA hAB hJ hends htrace hcross
  obtain ⟨a, ha⟩ := hin.nonempty
  obtain ⟨b, hb⟩ := hout.nonempty
  exact ⟨⟨a, ha, fun _ hz _ => hin.isPreconnected.subset_connectedComponentIn ha Subset.rfl hz⟩,
    ⟨b, hb, fun _ hz _ => hout.isPreconnected.subset_connectedComponentIn hb Subset.rfl hz⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SingleCrossingComponents.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CarrierSingleTraceRemoval.lean ======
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

theorem section34_second_motion_cross_carriers_of_mapsTo
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e₀ : Section34EdgeIndex 𝒦 𝒦') (ψ : M₂ ≃ₜ M₂)
    (hfix : EqOn ψ id (interior (Sp e₀))ᶜ)
    (hforeign : ∀ e, e ≠ e₀ → (ends e).2 = (ends e₀).2 →
      MapsTo ψ (G (ends e₀).2 '' Sn e ∩ interior (Sp e₀)) (Q (ends e).1)) :
    let G' := section34VertexModification G (ends e₀).2 ψ
    ∀ e, G' (ends e).2 '' Sn e ⊆ Q (ends e).1 ∧
      G' (ends e).1 '' Sn e ⊆ Q (ends e).2 := by
  let a := (ends e₀).1
  let b := (ends e₀).2
  let G' := section34VertexModification G b ψ
  obtain ⟨-, -, -, -, -, -, -, -, hends, -, -, -, hSnCc, -⟩ := hprep
  obtain ⟨-, hQ, hSn, htube, -, hdis, -⟩ := hpack
  have hGb : G' b = ψ ∘ G b := section34VertexModification_self G b ψ
  have hGother {w : Section34VertexIndex 𝒦 𝒦'} (hw : w ≠ b) : G' w = G w :=
    section34VertexModification_of_ne G b ψ hw
  have hSpQa : interior (Sp e₀) ⊆ Q a := by
    rw [(htube e₀).1]
    exact interior_subset.trans ((image_mono (hSnCc e₀ a (Or.inl rfl))).trans (hQ a))
  have hψQa : ψ '' Q a = Q a :=
    image_eq_of_homeomorph_eqOn_compl_of_subset ψ hfix hSpQa
  have hfirst (e : Section34EdgeIndex 𝒦 𝒦') :
      G' (ends e).1 '' Sn e = G (ends e).1 '' Sn e := by
    by_cases heb : (ends e).1 = b
    · have he : e ≠ e₀ := by
        intro h
        subst e
        exact (hends e₀).1 heb
      have hfixed : EqOn ψ id (G (ends e).1 '' Sn e) := by
        intro x hx
        apply hfix
        exact fun hin => disjoint_left.mp (hdis e e₀ he)
          ((htube e).1.symm ▸ hx) (interior_subset hin)
      rw [show G' (ends e).1 = ψ ∘ G (ends e).1 by
        rw [heb]; exact section34VertexModification_self G b ψ, image_comp]
      exact hfixed.image_eq.trans (image_id' _)
    · rw [hGother heb]
  change ∀ e, G' (ends e).2 '' Sn e ⊆ Q (ends e).1 ∧
    G' (ends e).1 '' Sn e ⊆ Q (ends e).2
  intro e
  refine ⟨?_, by rw [hfirst]; exact (hSn e).2⟩
  by_cases he : e = e₀
  · subst e
    change (section34VertexModification G b ψ b) '' Sn e₀ ⊆ Q a
    rw [section34VertexModification_self, image_comp]
    exact fun x hx => hψQa.subset (image_mono (hSn e₀).1 hx)
  · by_cases heb : (ends e).2 = b
    · rw [heb, hGb, image_comp]
      rintro y ⟨x, hx, rfl⟩
      by_cases hxin : x ∈ interior (Sp e₀)
      · exact hforeign e he heb ⟨hx, hxin⟩
      · rw [hfix hxin]
        exact (hSn e).1 (heb.symm ▸ hx)
    · rw [hGother heb]
      exact (hSn e).1

theorem section34_single_trace_carrier_motion_conditions
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e₀ : Section34EdgeIndex 𝒦 𝒦') (k : Fin (cnt e₀))
    (ψ : M₂ ≃ₜ M₂) {K : Set M₂} (hK : IsCompact K) (hKS : K ⊆ interior (Sp e₀))
    (hfix : EqOn ψ id Kᶜ) (hψ : IsPLOn 3 3 ψ (interior (G (ends e₀).1 '' Cc (ends e₀).1)))
    (hrimA : Disjoint K (G (ends e₀).1 '' (Ab₀ e₀ ∪ Ab₁ e₀)))
    (hrimB : Disjoint K (G (ends e₀).2 '' (Bb₀ e₀ ∪ Bb₁ e₀)))
    (hkeep : Disjoint K (Pg e₀ k.val))
    (hcancel : G (ends e₀).1 '' CpBd (ends e₀).1 ∩ ψ '' (G (ends e₀).2 '' CpBd (ends e₀).2) =
      Pg e₀ k.val) :
    (G (ends e₀).1 '' CpBd (ends e₀).1 ∩ ψ '' (G (ends e₀).2 '' CpBd (ends e₀).2) ⊆
      G (ends e₀).1 '' (Aa e₀ \ (Ab₀ e₀ ∪ Ab₁ e₀)) ∩
        ψ '' (G (ends e₀).2 '' (Bb e₀ \ (Bb₀ e₀ ∪ Bb₁ e₀))) ∩ interior (Tp e₀)) ∧
    (G (ends e₀).1 '' Ab₀ e₀ ⊆ interior (ψ '' (G (ends e₀).2 '' Cp (ends e₀).2)) ∧
      Disjoint (G (ends e₀).1 '' Ab₁ e₀) (ψ '' (G (ends e₀).2 '' Cp (ends e₀).2))) ∧
    (ψ '' (G (ends e₀).2 '' Bb e₀) ⊆ interior (Sp e₀) ∧
      Disjoint (ψ '' (G (ends e₀).2 '' (Bb₀ e₀ ∪ Bb₁ e₀))) (Tp e₀)) ∧
    (∃ y₀ ∈ ψ '' (G (ends e₀).2 '' Bb e₀) ∩ G (ends e₀).1 '' Cp (ends e₀).1,
      ∀ z ∈ ψ '' (G (ends e₀).2 '' Bb e₀) ∩ G (ends e₀).1 '' Cp (ends e₀).1, z ∉ Tp e₀ →
        z ∈ connectedComponentIn
          (ψ '' (G (ends e₀).2 '' Bb e₀) ∩ G (ends e₀).1 '' Cp (ends e₀).1) y₀) ∧
    (∃ y₀ ∈ ψ '' (G (ends e₀).2 '' Bb e₀) \ G (ends e₀).1 '' Cp (ends e₀).1,
      ∀ z ∈ ψ '' (G (ends e₀).2 '' Bb e₀) \ G (ends e₀).1 '' Cp (ends e₀).1, z ∉ Tp e₀ →
        z ∈ connectedComponentIn
          (ψ '' (G (ends e₀).2 '' Bb e₀) \ G (ends e₀).1 '' Cp (ends e₀).1) y₀) ∧
    G (ends e₀).1 '' Aa e₀ ∩ ψ '' (G (ends e₀).2 '' Bb e₀) = Pg e₀ k.val ∧
    IsPolyhedralSphere (n := 3) 1 (Pg e₀ k.val) ∧
    ∀ y ∈ G (ends e₀).1 '' Aa e₀ ∩ ψ '' (G (ends e₀).2 '' Bb e₀),
      ∃ c ∈ (plGroupoid 3).maximalAtlas M₂, y ∈ c.source ∧
        HasPLCrossingAt (c '' (G (ends e₀).1 '' Aa e₀ ∩ c.source))
          (c '' (ψ '' (G (ends e₀).2 '' Bb e₀) ∩ c.source)) (c y) := by
  classical
  let I : Set (Fin (cnt e₀)) := {k}
  have hcover : (⋃ j : I, Pg e₀ j.1.val) = Pg e₀ k.val := by simp [I]
  have hkeepI : ∀ j : I, Disjoint K (Pg e₀ j.1.val) := by
    intro j
    have hj : j.1 = k := j.2
    exact hj.symm ▸ hkeep
  obtain ⟨-, hGp', -, -, -, -, -⟩ :=
    section34_second_vertex_motion_properties hprep hpack e₀ ψ hK hKS hfix hψ
  obtain ⟨hmeet, hside, hBb, htr, hsph, -, hcross⟩ :=
    section34_disk_motion_active_trace hprep hpack e₀ I ψ hK hKS hfix hrimA hrimB hkeepI
      (hcancel.trans hcover.symm)
  rw [hcover] at htr
  obtain ⟨-, -, -, -, hCp, -, -, -, hends, -, -, -, -, -, hAa, hBbOld, -⟩ := id hprep
  have hGa : section34VertexModification G (ends e₀).2 ψ (ends e₀).1 = G (ends e₀).1 :=
    section34VertexModification_of_ne G (ends e₀).2 ψ (hends e₀).1
  have hGb : section34VertexModification G (ends e₀).2 ψ (ends e₀).2 = ψ ∘ G (ends e₀).2 :=
    section34VertexModification_self G (ends e₀).2 ψ
  have hAB : Aa e₀ ⊆ CpBd (ends e₀).1 := (hAa e₀).1 ▸ inter_subset_left
  have hBB : Bb e₀ ⊆ CpBd (ends e₀).2 := (hBbOld e₀).1
  have hfull : section34VertexModification G (ends e₀).2 ψ (ends e₀).1 '' CpBd (ends e₀).1 ∩
      section34VertexModification G (ends e₀).2 ψ (ends e₀).2 '' CpBd (ends e₀).2 =
      Pg e₀ k.val := by
    rw [hGa, hGb, image_comp]
    exact hcancel
  have htrace : section34VertexModification G (ends e₀).2 ψ (ends e₀).2 '' Bb e₀ ∩
      section34VertexModification G (ends e₀).2 ψ (ends e₀).1 '' CpBd (ends e₀).1 =
      Pg e₀ k.val := by
    apply Subset.antisymm
    · exact fun _ hx => hfull.subset ⟨hx.2, image_mono hBB hx.1⟩
    · exact fun _ hx =>
        ⟨(htr.superset hx).2, image_mono hAB (htr.superset hx).1⟩
  have hJT : Pg e₀ k.val ⊆ interior (Tp e₀) :=
    fun _ hx => (hmeet (hfull.superset hx)).2
  have hann := (section34_piercing_annuli hprep hpack e₀).2.image_of_continuousOn_injOn
    ψ.continuous.continuousOn ψ.injective.injOn
  have hAeq : section34VertexModification G (ends e₀).2 ψ (ends e₀).1 '' Aa e₀ =
      section34VertexModification G (ends e₀).2 ψ (ends e₀).1 '' CpBd (ends e₀).1 ∩ Tp e₀ := by
    rw [hGa]
    exact section34_first_annulus_eq_boundary_inter_tube hprep hpack e₀
  have hsingleCross : ∀ x ∈ Pg e₀ k.val,
      ∃ c : OpenPartialHomeomorph M₂ (EuclideanSpace ℝ (Fin 3)), x ∈ c.source ∧
        HasPLCrossingAt
          (c '' (section34VertexModification G (ends e₀).2 ψ (ends e₀).2 '' Bb e₀ ∩ c.source))
          (c '' (section34VertexModification G (ends e₀).2 ψ (ends e₀).1 '' CpBd (ends e₀).1 ∩
            c.source)) (c x) := by
    intro x hx
    obtain ⟨c, -, hxc, hc⟩ := hcross x (htr.superset hx)
    refine ⟨c, hxc, hc.symm.congr (Filter.Eventually.of_forall fun _ => Iff.rfl) ?_⟩
    filter_upwards [(c.isOpen_image_source_inter isOpen_interior).mem_nhds
      ⟨x, ⟨hxc, hJT hx⟩, rfl⟩] with y hy
    obtain ⟨z, ⟨hzs, hzT⟩, rfl⟩ := hy
    have hmem (V : Set M₂) : c z ∈ c '' (V ∩ c.source) ↔ z ∈ V := by
      constructor
      · rintro ⟨w, ⟨hw, hws⟩, hwz⟩
        exact c.injOn hws hzs hwz ▸ hw
      · exact fun hz => ⟨z, ⟨hz, hzs⟩, rfl⟩
    rw [hmem, hmem, hAeq]
    exact and_iff_left (interior_subset hzT)
  have hann' : IsAnnulusOn (section34VertexModification G (ends e₀).2 ψ (ends e₀).2 '' Bb e₀)
      (section34VertexModification G (ends e₀).2 ψ (ends e₀).2 '' Bb₀ e₀)
      (section34VertexModification G (ends e₀).2 ψ (ends e₀).2 '' Bb₁ e₀) := by
    rw [hGb, image_comp, image_comp, image_comp]
    exact hann
  have hJends : Disjoint (Pg e₀ k.val)
      (section34VertexModification G (ends e₀).2 ψ (ends e₀).2 '' Bb₀ e₀ ∪
        section34VertexModification G (ends e₀).2 ψ (ends e₀).2 '' Bb₁ e₀) := by
    rw [← image_union]
    exact disjoint_left.mpr fun _ hx hy => disjoint_left.mp hBb.2 hy (interior_subset (hJT hx))
  obtain ⟨hcompIn, hcompOut⟩ :=
    ((hCp (ends e₀).2).image (hGp' (ends e₀).2)).component_conditions_of_single_crossing
      ((hCp (ends e₀).1).image (hGp' (ends e₀).1)) hann' (image_mono hBB) (hsph ⟨k, by simp [I]⟩)
      hJends htrace hsingleCross (Tp e₀)
  simp only [hGa, hGb, image_comp] at hmeet hside hBb htr hcross hcompIn hcompOut
  exact ⟨hmeet, hside, hBb, hcompIn, hcompOut, htr, hsph ⟨k, by simp [I]⟩, hcross⟩

theorem section34_removal_step_of_single_trace_carrier_motion
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e₀ : Section34EdgeIndex 𝒦 𝒦')
    (k : Fin (cnt e₀)) (hlt : 1 < cnt e₀)
    (ψ : M₂ ≃ₜ M₂) {K : Set M₂} (hK : IsCompact K) (hKS : K ⊆ interior (Sp e₀))
    (hfix : EqOn ψ id Kᶜ) (hψ : IsPLOn 3 3 ψ (interior (G (ends e₀).1 '' Cc (ends e₀).1)))
    (hrimA : Disjoint K (G (ends e₀).1 '' (Ab₀ e₀ ∪ Ab₁ e₀)))
    (hrimB : Disjoint K (G (ends e₀).2 '' (Bb₀ e₀ ∪ Bb₁ e₀)))
    (hkeep : Disjoint K (Pg e₀ k.val))
    (hforeign : ∀ e, e ≠ e₀ → (ends e).2 = (ends e₀).2 →
      MapsTo ψ (G (ends e₀).2 '' Sn e ∩ interior (Sp e₀)) (Q (ends e).1))
    (hcancel : G (ends e₀).1 '' CpBd (ends e₀).1 ∩ ψ '' (G (ends e₀).2 '' CpBd (ends e₀).2) =
      Pg e₀ k.val) :
    ∃ (G' : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂) (cnt' : Section34EdgeIndex 𝒦 𝒦' → ℕ)
      (Pg' : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂),
      Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁
          Sp Tp cnt' Pg' G' ∧ cnt' e₀ < cnt e₀ ∧
        (∀ e, e ≠ e₀ → cnt' e = cnt e) ∧
        (∀ w, EqOn (G' w) (G w) {x ∈ Cc w | G w x ∉ interior (Sp e₀)}) ∧
        ∀ e, e ≠ e₀ → G' (ends e).1 '' Aa e = G (ends e).1 '' Aa e ∧
          G' (ends e).2 '' Bb e = G (ends e).2 '' Bb e := by
  classical
  obtain ⟨hG', hGp', hQ', htubes, hoff, hin, -⟩ :=
    section34_second_vertex_motion_properties hprep hpack e₀ ψ hK hKS hfix hψ
  obtain ⟨hmeet, hside, hBb, hcompIn, hcompOut, htr, hsph, hcross⟩ :=
    section34_single_trace_carrier_motion_conditions hprep hpack e₀ k ψ hK hKS hfix hψ hrimA
      hrimB hkeep hcancel
  have hcrossQ := section34_second_motion_cross_carriers_of_mapsTo hprep hpack e₀ ψ
    (hfix.mono (compl_subset_compl.mpr hKS)) hforeign
  obtain ⟨-, -, -, -, -, -, -, -, hends, -⟩ := id hprep
  have hGa : section34VertexModification G (ends e₀).2 ψ (ends e₀).1 = G (ends e₀).1 :=
    section34VertexModification_of_ne G (ends e₀).2 ψ (hends e₀).1
  have hGb : section34VertexModification G (ends e₀).2 ψ (ends e₀).2 = ψ ∘ G (ends e₀).2 :=
    section34VertexModification_self G (ends e₀).2 ψ
  let C : Fin 1 → Set M₂ := fun _ => Pg e₀ k.val
  have hC : (⋃ i, C i) = Pg e₀ k.val := iUnion_const _
  obtain ⟨cnt', Pg', hp, hlt', hcnt, hannOther⟩ := piercing_conditions_after_cancellation
    hprep hpack (section34VertexModification G (ends e₀).2 ψ) e₀ 1 C hlt hoff hin (htubes e₀)
    hG' hQ' hcrossQ (by simpa only [hGa, hGb, image_comp] using hmeet)
    (by simpa only [hGa, hGb, image_comp] using hside)
    (by simpa only [hGb, image_comp] using hBb.2)
    (by simpa only [hGa, hGb, image_comp] using hcompIn)
    (by simpa only [hGa, hGb, image_comp] using hcompOut)
    (by simpa only [hGa, hGb, image_comp, hC] using htr) (fun _ => hsph)
    (fun j l hne => (hne (Subsingleton.elim j l)).elim)
    (by simpa only [hGa, hGb, image_comp] using hcross)
  exact ⟨section34VertexModification G (ends e₀).2 ψ, cnt', Pg', hp, hlt', hcnt, hoff, hannOther⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CarrierSingleTraceRemoval.lean ======
