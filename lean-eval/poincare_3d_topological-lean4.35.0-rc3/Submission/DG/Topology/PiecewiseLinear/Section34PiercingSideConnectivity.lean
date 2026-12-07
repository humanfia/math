-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnulusLocalConnectivity.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingComponentClosure.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingSideConnectivity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34AnnularBandComponents
import Submission.DG.Topology.PiecewiseLinear.PolyhedronLocalConnectedness
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingSourceBicollar
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingComponentTrapping
import Submission.DG.Topology.PiecewiseLinear.Section34CrossingSideConnectivity
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingGenerators
import Submission.DG.Topology.PiecewiseLinear.Section34ProtectedCellMotion

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnulusLocalConnectivity.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_open_connected_inter_of_locallyConnectedSpace {M : Type*}
    [TopologicalSpace M] {B O : Set M} [LocallyConnectedSpace B]
    (hO : IsOpen O) {x : M} (hxB : x ∈ B) (hxO : x ∈ O) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧ IsConnected (B ∩ V) := by
  let x' : B := ⟨x, hxB⟩
  have hpre : (Subtype.val : B → M) ⁻¹' O ∈ 𝓝 x' :=
    (hO.preimage continuous_subtype_val).mem_nhds hxO
  obtain ⟨W, hWO, hW, hxW, hWconn⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance x' _ hpre
  obtain ⟨V, hV, hVW⟩ := isOpen_induced_iff.mp hW
  have hxV : x ∈ V := show x' ∈ (Subtype.val : B → M) ⁻¹' V from hVW.symm ▸ hxW
  have himage : (Subtype.val : B → M) '' W = B ∩ (V ∩ O) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzV : z ∈ (Subtype.val : B → M) ⁻¹' V := hVW.symm ▸ hz
      exact ⟨z.2, hzV, hWO hz⟩
    · rintro ⟨hyB, hyV, -⟩
      exact ⟨⟨y, hyB⟩, hVW ▸ hyV, rfl⟩
  refine ⟨V ∩ O, hV.inter hO, ⟨hxV, hxO⟩, inter_subset_right, ?_⟩
  rw [← himage]
  exact hWconn.image Subtype.val continuous_subtype_val.continuousOn

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnulusLocalConnectivity.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingComponentClosure.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem closure_component_eq_of_local_sides
    {X : Type*} [TopologicalSpace X] {U D : Set X} (hUD : U ⊆ D) (hD : IsClosed D)
    (hdense : D ⊆ closure U)
    (hlocal : ∀ y ∈ D, ∃ V : Set X, IsOpen V ∧ y ∈ V ∧ IsPreconnected (U ∩ V))
    {x : X} (hx : x ∈ U) : closure (connectedComponentIn U x) = connectedComponentIn D x := by
  have hCsub : closure (connectedComponentIn U x) ⊆ D :=
    closure_minimal ((connectedComponentIn_subset U x).trans hUD) hD
  have hdisj : Disjoint (closure (connectedComponentIn U x))
      (closure (D \ closure (connectedComponentIn U x))) := by
    refine Set.disjoint_left.mpr ?_
    intro y hy hyout
    obtain ⟨V, hVo, hyV, hconn⟩ := hlocal y (hCsub hy)
    obtain ⟨z, hzV, hzC⟩ := mem_closure_iff.mp hy V hVo hyV
    have hzU := connectedComponentIn_subset U x hzC
    have hUV : U ∩ V ⊆ connectedComponentIn U x := by
      rw [connectedComponentIn_eq hzC]
      exact hconn.subset_connectedComponentIn ⟨hzU, hzV⟩ inter_subset_left
    obtain ⟨w, hwV, hwD, hwout⟩ := mem_closure_iff.mp hyout V hVo hyV
    exact hwout (closure_mono hUV (hVo.closure_inter ⟨hdense hwD, hwV⟩))
  apply Subset.antisymm
  · exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx)) hCsub
  · have hcover : connectedComponentIn D x ⊆ closure (connectedComponentIn U x) ∪
        closure (D \ closure (connectedComponentIn U x)) := by
      intro y hy
      by_cases hyC : y ∈ closure (connectedComponentIn U x)
      · exact Or.inl hyC
      · exact Or.inr (subset_closure ⟨connectedComponentIn_subset D x hy, hyC⟩)
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_connectedComponentIn
      _ _ isClosed_closure isClosed_closure hcover
      (by rw [hdisj.inter_eq, inter_empty]) with h | h
    · exact h
    · exact (Set.disjoint_left.mp hdisj (subset_closure (mem_connectedComponentIn hx))
        (h (mem_connectedComponentIn (hUD hx)))).elim


universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U W : Set M₁} {h : M₁ → M₂}
  {η ψ : M₁ → ℝ} {H : Finset Ea → Set M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ct : Section34SimplexIndex 𝒦 3 → OpenPartialHomeomorph M₂ (EuclideanSpace ℝ (Fin 3))}
  {Sd : Section34SimplexIndex 𝒦 3 → Set (EuclideanSpace ℝ (Fin 3))}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

omit [FiniteDimensional ℝ Ea] in
theorem section34_second_annulus_isCompact
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (e : Section34EdgeIndex 𝒦 𝒦') : IsCompact (G (ends e).2 '' Bb e) := by
  obtain ⟨-, -, hsub, -, hCp, -, -, -, -, -, -, -, -, -, -, hBb, -⟩ := hprep
  obtain ⟨hG, -⟩ := hpack
  obtain ⟨f, -, -⟩ := (hBb e).2
  have hcompact : IsCompact (Bb e) := isCompact_iff_compactSpace.mpr f.compactSpace
  exact hcompact.image_of_continuousOn ((hG _).continuousOn.mono
    (((hBb e).1.trans (hCp _).boundary_subset).trans (hsub _).2.1))

omit [FiniteDimensional ℝ Ea] in
theorem section34_trace_free_component_eq_inside
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (e : Section34EdgeIndex 𝒦 𝒦') (y : M₂)
    (hy : y ∈ G (ends e).2 '' Bb e ∩ interior (G (ends e).1 '' Cp (ends e).1)) :
    connectedComponentIn (G (ends e).2 '' Bb e \ G (ends e).1 '' CpBd (ends e).1) y =
      connectedComponentIn
        (G (ends e).2 '' Bb e ∩ interior (G (ends e).1 '' Cp (ends e).1)) y := by
  have hside := section34_trace_free_component_side hprep hpack e y
  obtain ⟨-, -, -, -, hCp, -⟩ := hprep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hG, -⟩ := hpack
  have hfront := ((hCp (ends e).1).image_boundary_interior (hG (ends e).1)).1
  have hsub : G (ends e).2 '' Bb e ∩ interior (G (ends e).1 '' Cp (ends e).1) ⊆
      G (ends e).2 '' Bb e \ G (ends e).1 '' CpBd (ends e).1 := by
    intro z hz
    refine ⟨hz.1, fun hzBd => ?_⟩
    rw [hfront] at hzBd
    exact hzBd.2 hz.2
  have hycomp := mem_connectedComponentIn (hsub hy)
  apply Subset.antisymm
  · rcases hside with hin | hout
    · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hycomp
        (fun z hz => ⟨(connectedComponentIn_subset _ _ hz).1, hin hz⟩)
    · exact (hout hycomp (interior_subset hy.2)).elim
  · exact connectedComponentIn_mono y hsub

omit [FiniteDimensional ℝ Ea] in
theorem section34_trace_free_component_eq_outside
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (e : Section34EdgeIndex 𝒦 𝒦') (y : M₂)
    (hy : y ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1) :
    connectedComponentIn (G (ends e).2 '' Bb e \ G (ends e).1 '' CpBd (ends e).1) y =
      connectedComponentIn (G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1) y := by
  have hside := section34_trace_free_component_side hprep hpack e y
  obtain ⟨-, -, -, -, hCp, -⟩ := hprep
  have hsub : G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1 ⊆
      G (ends e).2 '' Bb e \ G (ends e).1 '' CpBd (ends e).1 :=
    fun z hz => ⟨hz.1, fun hzBd => hz.2 (image_mono (hCp _).boundary_subset hzBd)⟩
  have hycomp := mem_connectedComponentIn (hsub hy)
  apply Subset.antisymm
  · rcases hside with hin | hout
    · exact (hy.2 (interior_subset (hin hycomp))).elim
    · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hycomp
        (fun z hz => ⟨(connectedComponentIn_subset _ _ hz).1, hout hz⟩)
  · exact connectedComponentIn_mono y hsub

omit [FiniteDimensional ℝ Ea] in
theorem section34_inside_component_closure_eq_of_local_sides
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (e : Section34EdgeIndex 𝒦 𝒦')
    (hdense : G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1 ⊆
      closure (G (ends e).2 '' Bb e ∩ interior (G (ends e).1 '' Cp (ends e).1)))
    (hlocal : ∀ z ∈ G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1,
      ∃ V : Set M₂, IsOpen V ∧ z ∈ V ∧
        IsPreconnected ((G (ends e).2 '' Bb e ∩ interior (G (ends e).1 '' Cp (ends e).1)) ∩ V))
    (y : M₂) (hy : y ∈ G (ends e).2 '' Bb e ∩ interior (G (ends e).1 '' Cp (ends e).1)) :
    closure (connectedComponentIn
      (G (ends e).2 '' Bb e \ G (ends e).1 '' CpBd (ends e).1) y) =
      connectedComponentIn (G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1) y := by
  rw [section34_trace_free_component_eq_inside hprep hpack e y hy]
  have hBclosed := (section34_second_annulus_isCompact hprep hpack e).isClosed
  obtain ⟨-, -, -, -, hCp, -⟩ := hprep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hG, -⟩ := hpack
  have hCclosed := ((hCp (ends e).1).image (hG (ends e).1)).isCompact.isClosed
  exact closure_component_eq_of_local_sides
    (U := G (ends e).2 '' Bb e ∩ interior (G (ends e).1 '' Cp (ends e).1))
    (D := G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1)
    (fun z hz => ⟨hz.1, interior_subset hz.2⟩) (hBclosed.inter hCclosed) hdense hlocal hy

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingComponentClosure.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingSideConnectivity.lean ======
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


theorem section34_first_annulus_eq_boundary_inter_tube
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') :
    G (ends e).1 '' Aa e = G (ends e).1 '' CpBd (ends e).1 ∩ Tp e := by
  obtain ⟨-, -, hsub, -, hCp, -, -, -, -, -, -, htor, hSnCc, -, hAa, -⟩ := hprep
  obtain ⟨hG, -, -, htube, -⟩ := hpack
  rw [(hAa e).1, (hG (ends e).1).injOn.image_inter
    ((hCp _).boundary_subset.trans (hsub _).2.1)
    (((htor e).1.trans interior_subset).trans (hSnCc e _ (Or.inl rfl))), ← (htube e).2]

theorem section34_crossing_inside_slice
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') {x : M₂}
    (hx : x ∈ G (ends e).1 '' CpBd (ends e).1 ∩ G (ends e).2 '' Bb e) :
    ∃ V : Set M₂, IsOpen V ∧ x ∈ V ∧
      IsPreconnected (G (ends e).2 '' Bb e ∩
        interior (G (ends e).1 '' Cp (ends e).1) ∩ V) ∧
      x ∈ closure (G (ends e).2 '' Bb e ∩
        interior (G (ends e).1 '' Cp (ends e).1) ∩ V) := by
  have hAeq := section34_first_annulus_eq_boundary_inter_tube hprep hpack e
  have hann := (section34_piercing_annuli hprep hpack e).2
  obtain ⟨-, -, hsub, -, hCp, -, -, -, -, -, -, -, -, -, -, hBb, -⟩ := id hprep
  obtain ⟨hG, -, -, -, -, -, hmeet, -, hBdis, -, hGp, -, -, -, -, -, -, -, -, hcross, -⟩ :=
    id hpack
  have hcellA := (hCp (ends e).1).image (hGp (ends e).1)
  have hcellB := (hCp (ends e).2).image (hGp (ends e).2)
  have hxmeet := hmeet e ⟨hx.1, image_mono (hBb e).1 hx.2⟩
  have hxtrace : x ∈ G (ends e).1 '' Aa e ∩ G (ends e).2 '' Bb e :=
    ⟨image_mono sdiff_subset hxmeet.1.1, hx.2⟩
  obtain ⟨c, -, hxc, hcross⟩ := hcross e x hxtrace
  have hcongr : ∀ᶠ z in 𝓝 (c x),
      z ∈ c '' (G (ends e).1 '' Aa e ∩ c.source) ↔
        z ∈ c '' (frontier (G (ends e).1 '' Cp (ends e).1) ∩ c.source) := by
    filter_upwards [(c.isOpen_image_source_inter isOpen_interior).mem_nhds
      ⟨x, ⟨hxc, hxmeet.2⟩, rfl⟩] with z hz
    obtain ⟨y, ⟨hys, hyT⟩, rfl⟩ := hz
    have hmem (S : Set M₂) : c y ∈ c '' (S ∩ c.source) ↔ y ∈ S := by
      constructor
      · rintro ⟨w, ⟨hw, hws⟩, hwy⟩
        exact c.injOn hws hys hwy ▸ hw
      · exact fun hy => ⟨y, ⟨hy, hys⟩, rfl⟩
    rw [hmem, hmem, hAeq, ← hcellA.boundary_eq_frontier]
    exact and_iff_left (interior_subset hyT)
  have hcross' := hcross.symm.congr (Filter.Eventually.of_forall fun _ => Iff.rfl) hcongr
  refine exists_connected_inside_slice_of_chart_crossing hcellA.isCompact.isClosed
    (X := G (ends e).1 '' Cp (ends e).1) ?_ c hxc hcross' ?_
  · have hcl : closure (interior (G (ends e).1 '' Cp (ends e).1)) =
        G (ends e).1 '' Cp (ends e).1 := by
      rw [← hcellA.sdiff_boundary_eq_interior]
      exact hcellA.closure_sdiff_boundary
    rw [hcl]
    exact hcellA.boundary_subset hx.1
  · intro N hN
    apply hcellB.exists_ball_chart_in_annulus hann (image_mono (hBb e).1) hx.2 ?_ hN
    intro hxends
    rw [← image_union] at hxends
    exact disjoint_left.mp (hBdis e).2 hxends (interior_subset hxmeet.2)

theorem section34_inside_local_sides
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') :
    ∀ x ∈ G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1,
      ∃ V : Set M₂, IsOpen V ∧ x ∈ V ∧
        IsPreconnected (G (ends e).2 '' Bb e ∩
          interior (G (ends e).1 '' Cp (ends e).1) ∩ V) ∧
        x ∈ closure (G (ends e).2 '' Bb e ∩
          interior (G (ends e).1 '' Cp (ends e).1) ∩ V) := by
  intro x hx
  by_cases hxi : x ∈ interior (G (ends e).1 '' Cp (ends e).1)
  · let _ := (section34_piercing_annuli hprep hpack e).2.locallyConnectedSpace
    obtain ⟨V, hV, hxV, hVA, hconn⟩ :=
      exists_open_connected_inter_of_locallyConnectedSpace isOpen_interior hx.1 hxi
    have heq : G (ends e).2 '' Bb e ∩ interior (G (ends e).1 '' Cp (ends e).1) ∩ V =
        G (ends e).2 '' Bb e ∩ V := by
      ext y
      exact ⟨fun hy => ⟨hy.1.1, hy.2⟩, fun hy => ⟨⟨hy.1, hVA hy.2⟩, hy.2⟩⟩
    exact ⟨V, hV, hxV, heq ▸ hconn.isPreconnected, subset_closure ⟨⟨hx.1, hxi⟩, hxV⟩⟩
  · have hfront : G (ends e).1 '' CpBd (ends e).1 =
        frontier (G (ends e).1 '' Cp (ends e).1) := by
      obtain ⟨-, -, -, -, hCp, -⟩ := hprep
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hG, -⟩ := hpack
      exact ((hCp _).image_boundary_interior (hG _)).1
    exact section34_crossing_inside_slice hprep hpack e
      ⟨hfront.symm ▸ And.intro (subset_closure hx.2) hxi, hx.1⟩

theorem section34_inside_component_closure_eq
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') (y : M₂)
    (hy : y ∈ G (ends e).2 '' Bb e ∩ interior (G (ends e).1 '' Cp (ends e).1)) :
    closure (connectedComponentIn
      (G (ends e).2 '' Bb e \ G (ends e).1 '' CpBd (ends e).1) y) =
      connectedComponentIn (G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1) y := by
  have hlocal := section34_inside_local_sides hprep hpack e
  apply section34_inside_component_closure_eq_of_local_sides hprep hpack e ?_ ?_ y hy
  · intro x hx
    obtain ⟨V, -, -, -, hxV⟩ := hlocal x hx
    exact closure_mono inter_subset_left hxV
  · intro x hx
    obtain ⟨V, hV, hxV, hc, -⟩ := hlocal x hx
    exact ⟨V, hV, hxV, hc⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingSideConnectivity.lean ======
