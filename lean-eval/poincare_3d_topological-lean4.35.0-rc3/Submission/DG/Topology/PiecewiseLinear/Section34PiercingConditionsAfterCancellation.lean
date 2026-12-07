-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34ProtectedSupportIsolation.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ProtectedCircleSupport.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ProtectedLensPreservation.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ProtectedBoundaryPreservation.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingTraceNonempty.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingReindex.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingConditionsAfterCancellation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Module.Connected
import Submission.DG.Topology.PiecewiseLinear.Section34Frame
import Submission.DG.Topology.PiecewiseLinear.BallUnionFrontier
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingGenerators
import Mathlib.SetTheory.Cardinal.Finite
import Submission.DG.Topology.PiecewiseLinear.GeneralPosition
import Submission.DG.Topology.PiecewiseLinear.PolyhedronIn
import Submission.DG.Topology.PiecewiseLinear.IsPLHomeomorphIntoMonoOfIsPLCellOn

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ProtectedSupportIsolation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

private theorem isConnected_of_isTopologicalSolidTorus {M : Type*} [TopologicalSpace M]
    {S : Set M} (hS : IsTopologicalSolidTorus S) : IsConnected S := by
  obtain ⟨f⟩ := hS
  let _ : ConnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isConnected_iff_connectedSpace.mp (Metric.isConnected_closedBall zero_le_one)
  let _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isConnected_iff_connectedSpace.mp
      (isConnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 zero_le_one)
  exact isConnected_iff_connectedSpace.mpr (f.connectedSpace_iff.mpr inferInstance)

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
theorem section34_lens_disjoint_other_cell
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (e : Section34EdgeIndex 𝒦 𝒦') (w : Section34VertexIndex 𝒦 𝒦')
    (hw₁ : w ≠ (ends e).1) (hw₂ : w ≠ (ends e).2) :
    Disjoint (G (ends e).1 '' Cp (ends e).1 ∩ G (ends e).2 '' Cp (ends e).2)
      (G w '' Cp w) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnonedge, -⟩ := hprep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hsep, -, -, -, -, -, -, hlens, -⟩ := hpack
  refine Set.disjoint_left.mpr ?_
  intro y hy hyw
  by_cases hed : ∃ d : Section34EdgeIndex 𝒦 𝒦',
      ((ends e).1 = (ends d).1 ∧ w = (ends d).2) ∨
        ((ends e).1 = (ends d).2 ∧ w = (ends d).1)
  · obtain ⟨d, hd | hd⟩ := hed
    · have hne : e ≠ d := by
        intro he
        subst d
        exact hw₂ hd.2
      exact Set.disjoint_left.mp (hlens e d hne) hy
        ⟨hd.1 ▸ hy.1, hd.2 ▸ hyw⟩
    · have hne : e ≠ d := by
        intro he
        subst d
        exact hw₁ hd.2
      exact Set.disjoint_left.mp (hlens e d hne) hy
        ⟨hd.2 ▸ hyw, hd.1 ▸ hy.1⟩
  · exact Set.disjoint_left.mp (hsep _ _ (hnonedge _ _ hw₁.symm hed)) hy.1 hyw

omit [FiniteDimensional ℝ Ea] in
theorem section34_support_isConnected
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (e : Section34EdgeIndex 𝒦 𝒦') : IsConnected (Sp e) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, htor, hSnCc, -⟩ := hprep
  obtain ⟨hG, -, -, hSp, -⟩ := hpack
  rw [(hSp e).1]
  exact (isConnected_of_isTopologicalSolidTorus (htor e).2.1).image _
    ((hG _).continuousOn.mono (hSnCc e _ (Or.inl rfl)))

omit [FiniteDimensional ℝ Ea] in
theorem section34_support_inter_lens_nonempty
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (e : Section34EdgeIndex 𝒦 𝒦') :
    (Sp e ∩ (G (ends e).1 '' Cp (ends e).1 ∩ G (ends e).2 '' Cp (ends e).2)).Nonempty := by
  obtain ⟨-, -, -, -, hCp, -, -, -, -, -, -, -, -, -, -, hBb, -⟩ := hprep
  obtain ⟨-, -, -, -, -, -, -, -, hBbSp, -, -, -, -, -, hin, -⟩ := hpack
  obtain ⟨y, hy, -⟩ := hin e
  exact ⟨y, interior_subset ((hBbSp e).1 hy.1), hy.2,
    image_mono ((hBb e).1.trans (hCp _).boundary_subset) hy.1⟩

omit [FiniteDimensional ℝ Ea] in
theorem section34_support_disjoint_other_cell
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (e : Section34EdgeIndex 𝒦 𝒦') (w : Section34VertexIndex 𝒦 𝒦')
    (hw₁ : w ≠ (ends e).1) (hw₂ : w ≠ (ends e).2) : Disjoint (Sp e) (G w '' Cp w) := by
  have hconn := (section34_support_isConnected hprep hpack e).isPreconnected
  have hlens := section34_lens_disjoint_other_cell hprep hpack e w hw₁ hw₂
  obtain ⟨y, hySp, hyLens⟩ := section34_support_inter_lens_nonempty hprep hpack e
  obtain ⟨-, -, -, -, hCp, -⟩ := hprep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hG, -, hbd, -⟩ := hpack
  have hclosed : IsClosed (G w '' Cp w) := ((hCp w).image (hG w)).isCompact.isClosed
  have hfront : Disjoint (Sp e) (frontier (G w '' Cp w)) := by
    rw [← ((hCp w).image_boundary_interior (hG w)).1]
    exact hbd e w hw₁ hw₂
  have hcover : Sp e ⊆ interior (G w '' Cp w) ∪ (G w '' Cp w)ᶜ := by
    intro x hx
    by_cases hxi : x ∈ interior (G w '' Cp w)
    · exact Or.inl hxi
    · exact Or.inr fun hxG => Set.disjoint_left.mp hfront hx
        ⟨subset_closure hxG, hxi⟩
  rcases hconn.subset_or_subset isOpen_interior hclosed.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hcover with hinside | houtside
  · exact (Set.disjoint_left.mp hlens hyLens (interior_subset (hinside hySp))).elim
  · exact Set.disjoint_left.mpr fun x hxSp hxG => houtside hxSp hxG

omit [FiniteDimensional ℝ Ea] in
theorem section34_support_disjoint_other_lens
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (e d : Section34EdgeIndex 𝒦 𝒦') (hed : e ≠ d) :
    Disjoint (Sp e)
      (G (ends d).1 '' Cp (ends d).1 ∩ G (ends d).2 '' Cp (ends d).2) := by
  have hisolate := section34_support_disjoint_other_cell hprep hpack e
  obtain ⟨-, -, -, -, -, -, -, -, hends, -⟩ := hprep
  by_cases hda : (ends d).1 = (ends e).1 ∨ (ends d).1 = (ends e).2
  · by_cases hdb : (ends d).2 = (ends e).1 ∨ (ends d).2 = (ends e).2
    · exfalso
      apply hed
      apply Subtype.ext
      apply Finset.coe_injective
      rw [(hends e).2.1, (hends d).2.1]
      rcases hda with hda | hda <;> rcases hdb with hdb | hdb
      · exact ((hends d).1 (hda.trans hdb.symm)).elim
      · rw [hda, hdb]
      · rw [hda, hdb, union_comm]
      · exact ((hends d).1 (hda.trans hdb.symm)).elim
    · exact (hisolate _ (fun h => hdb (Or.inl h)) (fun h => hdb (Or.inr h))).mono_right
        inter_subset_right
  · exact (hisolate _ (fun h => hda (Or.inl h)) (fun h => hda (Or.inr h))).mono_right
      inter_subset_left

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ProtectedSupportIsolation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ProtectedCircleSupport.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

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
theorem section34Core_of_eqOn_off_support (G' : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂)
    (hcp : ∀ w, IsPLCellOn 3 (Cp w) (CpBd w)) (hCpCc : ∀ w, Cp w ⊆ Cc w)
    (hG : ∀ w, IsPLHomeomorphInto 3 (G w) (Cp w))
    (hG' : ∀ w, IsPLHomeomorphInto 3 (G' w) (Cp w))
    (hcore : ∀ w, h '' Kcore w ⊆ interior (G w '' Cp w))
    (hdisj : ∀ w e, Disjoint (h '' Kcore w) (Sp e))
    (hoff : ∀ w, EqOn (G' w) (G w) {x ∈ Cc w | ∀ e, G w x ∉ interior (Sp e)}) :
    ∀ w, h '' Kcore w ⊆ interior (G' w '' Cp w) := by
  intro w y hy
  have h1 : y ∈ G w '' (Cp w \ CpBd w) := by
    rw [((hcp w).image_boundary_interior (hG w)).2]
    exact hcore w hy
  obtain ⟨x, hx, hxy⟩ := h1
  have hoffx : x ∈ {x ∈ Cc w | ∀ e, G w x ∉ interior (Sp e)} := by
    refine ⟨hCpCc w hx.1, fun e hmem => ?_⟩
    have hmem' : y ∈ Sp e := by rw [← hxy]; exact interior_subset hmem
    exact Set.disjoint_left.mp (hdisj w e) hy hmem'
  rw [← ((hcp w).image_boundary_interior (hG' w)).2]
  exact ⟨x, hx, (hoff w hoffx).trans hxy⟩

omit [FiniteDimensional ℝ Ea] in
theorem section34Step_eqOn_marker_and_boundary
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (G' : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂) (e₀ : Section34EdgeIndex 𝒦 𝒦')
    (hoff : ∀ w, EqOn (G' w) (G w) {x ∈ Cc w | G w x ∉ interior (Sp e₀)}) :
    (∀ w, EqOn (G' w) (G w) (simplexBody 𝒦' w.1)) ∧
      ∀ w, w ≠ (ends e₀).1 → w ≠ (ends e₀).2 → EqOn (G' w) (G w) (CpBd w) := by
  obtain ⟨-, -, hsubs, -, hcpcell, hbody, -⟩ := hprep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hmark, hbd, -⟩ := hpack
  have hcp : ∀ w, IsPLCellOn 3 (Cp w) (CpBd w) := hcpcell
  constructor
  · intro w
    refine eqOn_of_eqOn_off_support (hoff w) ?_ ?_
    · exact ((hbody w).trans interior_subset).trans (hsubs w).2.1
    · exact (hmark w e₀).mono_right interior_subset
  · intro w hw1 hw2
    refine eqOn_of_eqOn_off_support (hoff w) ?_ ?_
    · exact ((hcp w).boundary_subset).trans (hsubs w).2.1
    · exact ((hbd e₀ w hw1 hw2).symm).mono_right interior_subset

omit [FiniteDimensional ℝ Ea] in
theorem section34Step_eqOn_other_tubes
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (G' : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂) (e₀ : Section34EdgeIndex 𝒦 𝒦')
    (hoff : ∀ w, EqOn (G' w) (G w) {x ∈ Cc w | G w x ∉ interior (Sp e₀)})
    (e : Section34EdgeIndex 𝒦 𝒦') (he : e ≠ e₀) :
    EqOn (G' (ends e).1) (G (ends e).1) (Sn e) ∧
      EqOn (G' (ends e).1) (G (ends e).1) (Tn e) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hTnSn, hSnCc, -⟩ := hprep
  obtain ⟨-, -, -, hSp, -, hdisj, -⟩ := hpack
  have hfix : EqOn (G' (ends e).1) (G (ends e).1) (Sn e) := by
    refine eqOn_of_eqOn_off_support (hoff (ends e).1) (hSnCc e _ (Or.inl rfl)) ?_
    rw [← (hSp e).1]
    exact (hdisj e e₀ he).mono_right interior_subset
  exact ⟨hfix, hfix.mono ((hTnSn e).1.trans interior_subset)⟩

omit [FiniteDimensional ℝ Ea] in
theorem section34Step_eqOn_other_annuli
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (G' : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂) (e₀ : Section34EdgeIndex 𝒦 𝒦')
    (hoff : ∀ w, EqOn (G' w) (G w) {x ∈ Cc w | G w x ∉ interior (Sp e₀)})
    (e : Section34EdgeIndex 𝒦 𝒦') (he : e ≠ e₀) :
    EqOn (G' (ends e).1) (G (ends e).1) (Aa e) ∧
      EqOn (G' (ends e).2) (G (ends e).2) (Bb e) := by
  have hTn := (section34Step_eqOn_other_tubes hprep hpack G' e₀ hoff e he).2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hSnCc, -, hAa, -, -, hBb, -⟩ := hprep
  obtain ⟨-, -, -, -, -, hdisj, -, -, hBbSp, -⟩ := hpack
  constructor
  · apply hTn.mono
    rw [(hAa e).1]
    exact inter_subset_right
  · refine eqOn_of_eqOn_off_support (hoff (ends e).2) ?_ ?_
    · exact ((hBb e).1.trans interior_subset).trans (hSnCc e _ (Or.inr rfl))
    · exact (hdisj e e₀ he).mono ((hBbSp e).1.trans interior_subset) interior_subset

omit [FiniteDimensional ℝ Ea] in
theorem section34Step_other_tube_images
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (G' : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂) (e₀ : Section34EdgeIndex 𝒦 𝒦')
    (hoff : ∀ w, EqOn (G' w) (G w) {x ∈ Cc w | G w x ∉ interior (Sp e₀)})
    (e : Section34EdgeIndex 𝒦 𝒦') (he : e ≠ e₀) :
    Sp e = G' (ends e).1 '' Sn e ∧ Tp e = G' (ends e).1 '' Tn e := by
  obtain ⟨hSn, hTn⟩ := section34Step_eqOn_other_tubes hprep hpack G' e₀ hoff e he
  obtain ⟨-, -, -, hSp, -⟩ := hpack
  exact ⟨(hSp e).1.trans hSn.image_eq.symm, (hSp e).2.trans hTn.image_eq.symm⟩

omit [FiniteDimensional ℝ Ea] in
theorem section34Step_other_annulus_images
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (G' : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂) (e₀ : Section34EdgeIndex 𝒦 𝒦')
    (hoff : ∀ w, EqOn (G' w) (G w) {x ∈ Cc w | G w x ∉ interior (Sp e₀)}) :
    ∀ e, e ≠ e₀ → G' (ends e).1 '' Aa e = G (ends e).1 '' Aa e ∧
      G' (ends e).2 '' Bb e = G (ends e).2 '' Bb e := by
  intro e he
  obtain ⟨hAa, hBb⟩ := section34Step_eqOn_other_annuli hprep hpack G' e₀ hoff e he
  exact ⟨hAa.image_eq, hBb.image_eq⟩

omit [FiniteDimensional ℝ Ea] in
theorem section34Step_cell_image_diff_support
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (G' : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂) (e₀ : Section34EdgeIndex 𝒦 𝒦')
    (hoff : ∀ w, EqOn (G' w) (G w) {x ∈ Cc w | G w x ∉ interior (Sp e₀)})
    (hin : ∀ w, ∀ x ∈ Cp w, G w x ∈ interior (Sp e₀) → G' w x ∈ interior (Sp e₀))
    (w : Section34VertexIndex 𝒦 𝒦') :
    G' w '' Cp w \ interior (Sp e₀) = G w '' Cp w \ interior (Sp e₀) := by
  obtain ⟨-, -, hsub, -⟩ := hprep
  apply Subset.antisymm
  · rintro y ⟨⟨x, hx, rfl⟩, hy⟩
    have hxoff : G w x ∉ interior (Sp e₀) := fun hxin => hy (hin w x hx hxin)
    exact ⟨⟨x, hx, (hoff w ⟨(hsub w).2.1 hx, hxoff⟩).symm⟩, hy⟩
  · rintro y ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨⟨x, hx, hoff w ⟨(hsub w).2.1 hx, hy⟩⟩, hy⟩

omit [FiniteDimensional ℝ Ea] in
theorem section34Step_lens_diff_support
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (G' : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂) (e₀ : Section34EdgeIndex 𝒦 𝒦')
    (hoff : ∀ w, EqOn (G' w) (G w) {x ∈ Cc w | G w x ∉ interior (Sp e₀)})
    (hin : ∀ w, ∀ x ∈ Cp w, G w x ∈ interior (Sp e₀) → G' w x ∈ interior (Sp e₀))
    (e : Section34EdgeIndex 𝒦 𝒦') :
    (G' (ends e).1 '' Cp (ends e).1 ∩ G' (ends e).2 '' Cp (ends e).2) \ interior (Sp e₀) =
      (G (ends e).1 '' Cp (ends e).1 ∩ G (ends e).2 '' Cp (ends e).2) \ interior (Sp e₀) := by
  have ha := section34Step_cell_image_diff_support hprep G' e₀ hoff hin (ends e).1
  have hb := section34Step_cell_image_diff_support hprep G' e₀ hoff hin (ends e).2
  ext y
  constructor
  · rintro ⟨⟨hya, hyb⟩, hy⟩
    exact ⟨⟨((Set.ext_iff.mp ha y).mp ⟨hya, hy⟩).1,
      ((Set.ext_iff.mp hb y).mp ⟨hyb, hy⟩).1⟩, hy⟩
  · rintro ⟨⟨hya, hyb⟩, hy⟩
    exact ⟨⟨((Set.ext_iff.mp ha y).mpr ⟨hya, hy⟩).1,
      ((Set.ext_iff.mp hb y).mpr ⟨hyb, hy⟩).1⟩, hy⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ProtectedCircleSupport.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ProtectedLensPreservation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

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
theorem section34Step_eqOn_other_cells
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (G' : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂) (e₀ : Section34EdgeIndex 𝒦 𝒦')
    (hoff : ∀ w, EqOn (G' w) (G w) {x ∈ Cc w | G w x ∉ interior (Sp e₀)})
    (w : Section34VertexIndex 𝒦 𝒦') (hw₁ : w ≠ (ends e₀).1) (hw₂ : w ≠ (ends e₀).2) :
    EqOn (G' w) (G w) (Cp w) := by
  have hdisj := section34_support_disjoint_other_cell hprep hpack e₀ w hw₁ hw₂
  obtain ⟨-, -, hsub, -⟩ := hprep
  exact eqOn_of_eqOn_off_support (hoff w) (hsub w).2.1
    (hdisj.symm.mono_right interior_subset)

omit [FiniteDimensional ℝ Ea] in
theorem section34Step_support_disjoint_other_lens
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (G' : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂) (e₀ : Section34EdgeIndex 𝒦 𝒦')
    (hoff : ∀ w, EqOn (G' w) (G w) {x ∈ Cc w | G w x ∉ interior (Sp e₀)})
    (e : Section34EdgeIndex 𝒦 𝒦') (he : e ≠ e₀) :
    Disjoint (Sp e₀)
      (G' (ends e).1 '' Cp (ends e).1 ∩ G' (ends e).2 '' Cp (ends e).2) := by
  have hisolate : ∀ w, w ≠ (ends e₀).1 → w ≠ (ends e₀).2 → Disjoint (Sp e₀) (G' w '' Cp w) := by
    intro w hw₁ hw₂
    rw [(section34Step_eqOn_other_cells hprep hpack G' e₀ hoff w hw₁ hw₂).image_eq]
    exact section34_support_disjoint_other_cell hprep hpack e₀ w hw₁ hw₂
  obtain ⟨-, -, -, -, -, -, -, -, hends, -⟩ := hprep
  by_cases hda : (ends e).1 = (ends e₀).1 ∨ (ends e).1 = (ends e₀).2
  · by_cases hdb : (ends e).2 = (ends e₀).1 ∨ (ends e).2 = (ends e₀).2
    · exfalso
      apply he
      apply Subtype.ext
      apply Finset.coe_injective
      rw [(hends e).2.1, (hends e₀).2.1]
      rcases hda with hda | hda <;> rcases hdb with hdb | hdb
      · exact ((hends e).1 (hda.trans hdb.symm)).elim
      · rw [hda, hdb]
      · rw [hda, hdb, union_comm]
      · exact ((hends e).1 (hda.trans hdb.symm)).elim
    · exact (hisolate _ (fun h => hdb (Or.inl h)) (fun h => hdb (Or.inr h))).mono_right
        inter_subset_right
  · exact (hisolate _ (fun h => hda (Or.inl h)) (fun h => hda (Or.inr h))).mono_right
      inter_subset_left

omit [FiniteDimensional ℝ Ea] in
theorem section34Step_other_lens_eq
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (G' : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂) (e₀ : Section34EdgeIndex 𝒦 𝒦')
    (hoff : ∀ w, EqOn (G' w) (G w) {x ∈ Cc w | G w x ∉ interior (Sp e₀)})
    (hin : ∀ w, ∀ x ∈ Cp w, G w x ∈ interior (Sp e₀) → G' w x ∈ interior (Sp e₀))
    (e : Section34EdgeIndex 𝒦 𝒦') (he : e ≠ e₀) :
    G' (ends e).1 '' Cp (ends e).1 ∩ G' (ends e).2 '' Cp (ends e).2 =
      G (ends e).1 '' Cp (ends e).1 ∩ G (ends e).2 '' Cp (ends e).2 := by
  have hdiff := section34Step_lens_diff_support hprep G' e₀ hoff hin e
  have hnew := section34Step_support_disjoint_other_lens hprep hpack G' e₀ hoff e he
  have hold := section34_support_disjoint_other_lens hprep hpack e₀ e he.symm
  rw [sdiff_eq_left.mpr (hnew.symm.mono_right interior_subset),
    sdiff_eq_left.mpr (hold.symm.mono_right interior_subset)] at hdiff
  exact hdiff

omit [FiniteDimensional ℝ Ea] in
theorem section34Step_lenses_disjoint
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (G' : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂) (e₀ : Section34EdgeIndex 𝒦 𝒦')
    (hoff : ∀ w, EqOn (G' w) (G w) {x ∈ Cc w | G w x ∉ interior (Sp e₀)})
    (hin : ∀ w, ∀ x ∈ Cp w, G w x ∈ interior (Sp e₀) → G' w x ∈ interior (Sp e₀)) :
    ∀ e d, e ≠ d →
      Disjoint (G' (ends e).1 '' Cp (ends e).1 ∩ G' (ends e).2 '' Cp (ends e).2)
        (G' (ends d).1 '' Cp (ends d).1 ∩ G' (ends d).2 '' Cp (ends d).2) := by
  have hdiff := section34Step_lens_diff_support hprep G' e₀ hoff hin
  have hnew := section34Step_support_disjoint_other_lens hprep hpack G' e₀ hoff
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlens, -⟩ := hpack
  intro e d hed
  refine Set.disjoint_left.mpr ?_
  intro y hye hyd
  have hyoff : y ∉ interior (Sp e₀) := by
    by_cases he : e = e₀
    · exact fun hy => Set.disjoint_left.mp (hnew d (fun hd => hed (he.trans hd.symm)))
        (interior_subset hy) hyd
    · exact fun hy => Set.disjoint_left.mp (hnew e he) (interior_subset hy) hye
  exact Set.disjoint_left.mp (hlens e d hed)
    ((Set.ext_iff.mp (hdiff e) y).mp ⟨hye, hyoff⟩).1
    ((Set.ext_iff.mp (hdiff d) y).mp ⟨hyd, hyoff⟩).1

omit [FiniteDimensional ℝ Ea] in
theorem section34Step_disjoint_cells
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (G' : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂) (e₀ : Section34EdgeIndex 𝒦 𝒦')
    (hoff : ∀ w, EqOn (G' w) (G w) {x ∈ Cc w | G w x ∉ interior (Sp e₀)})
    (hin : ∀ w, ∀ x ∈ Cp w, G w x ∈ interior (Sp e₀) → G' w x ∈ interior (Sp e₀)) :
    ∀ w w', Disjoint (Cp w) (Cp w') → Disjoint (G' w '' Cp w) (G' w' '' Cp w') := by
  have hdiff := section34Step_cell_image_diff_support hprep G' e₀ hoff hin
  have hnew : ∀ w, w ≠ (ends e₀).1 → w ≠ (ends e₀).2 →
      Disjoint (Sp e₀) (G' w '' Cp w) := by
    intro w hw₁ hw₂
    rw [(section34Step_eqOn_other_cells hprep hpack G' e₀ hoff w hw₁ hw₂).image_eq]
    exact section34_support_disjoint_other_cell hprep hpack e₀ w hw₁ hw₂
  obtain ⟨-, -, -, -, hCp, -, -, -, -, -, -, -, -, -, -, hBb, -, -, -, -, -, hcomp, -⟩ := hprep
  obtain ⟨x, hx, -⟩ := (hcomp e₀).1
  have hxa : x ∈ Cp (ends e₀).1 := hx.2
  have hxb : x ∈ Cp (ends e₀).2 := (hCp _).boundary_subset ((hBb e₀).1 hx.1)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hsep, -⟩ := hpack
  intro w w' hww'
  refine Set.disjoint_left.mpr ?_
  intro y hyw hyw'
  have hyoff : y ∉ interior (Sp e₀) := by
    by_cases hw : w = (ends e₀).1 ∨ w = (ends e₀).2
    · by_cases hw' : w' = (ends e₀).1 ∨ w' = (ends e₀).2
      · exact (Set.disjoint_left.mp hww'
          (hw.elim (fun h => h.symm ▸ hxa) (fun h => h.symm ▸ hxb))
          (hw'.elim (fun h => h.symm ▸ hxa) (fun h => h.symm ▸ hxb))).elim
      · exact fun hy => Set.disjoint_left.mp
          (hnew w' (fun h => hw' (Or.inl h)) (fun h => hw' (Or.inr h)))
          (interior_subset hy) hyw'
    · exact fun hy => Set.disjoint_left.mp
        (hnew w (fun h => hw (Or.inl h)) (fun h => hw (Or.inr h)))
        (interior_subset hy) hyw
  exact Set.disjoint_left.mp (hsep w w' hww')
    ((Set.ext_iff.mp (hdiff w) y).mp ⟨hyw, hyoff⟩).1
    ((Set.ext_iff.mp (hdiff w') y).mp ⟨hyw', hyoff⟩).1

omit [FiniteDimensional ℝ Ea] in
theorem section34Step_marker_exclusion
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (G' : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂) (e₀ : Section34EdgeIndex 𝒦 𝒦')
    (hoff : ∀ w, EqOn (G' w) (G w) {x ∈ Cc w | G w x ∉ interior (Sp e₀)})
    (hin : ∀ w, ∀ x ∈ Cp w, G w x ∈ interior (Sp e₀) → G' w x ∈ interior (Sp e₀)) :
    ∀ w w', w ≠ w' → Disjoint (h '' simplexBody 𝒦' w.1) (G' w' '' Cp w') := by
  have hdiff := section34Step_cell_image_diff_support hprep G' e₀ hoff hin
  obtain ⟨-, -, -, -, -, -, -, -, -, hgraph, -, -, -, -, -, -, -, -, -, -, -, hmark⟩ := hpack
  intro w w' hww'
  refine Set.disjoint_left.mpr ?_
  intro y hy hyw'
  have hyoff : y ∉ interior (Sp e₀) := fun hys =>
    Set.disjoint_left.mp (hgraph e₀) (interior_subset hys) (image_mono w.2.2.2 hy)
  exact Set.disjoint_left.mp (hmark w w' hww') hy
    ((Set.ext_iff.mp (hdiff w') y).mp ⟨hyw', hyoff⟩).1

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ProtectedLensPreservation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ProtectedBoundaryPreservation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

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
private theorem mem_modified_image_iff
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (G' : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂) (e₀ : Section34EdgeIndex 𝒦 𝒦')
    (hoff : ∀ w, EqOn (G' w) (G w) {x ∈ Cc w | G w x ∉ interior (Sp e₀)})
    (hin : ∀ w, ∀ x ∈ Cp w, G w x ∈ interior (Sp e₀) → G' w x ∈ interior (Sp e₀))
    (w : Section34VertexIndex 𝒦 𝒦') {A : Set M₁} (hA : A ⊆ Cp w)
    {y : M₂} (hy : y ∉ interior (Sp e₀)) : y ∈ G' w '' A ↔ y ∈ G w '' A := by
  obtain ⟨-, -, hsub, -⟩ := hprep
  constructor
  · rintro ⟨x, hx, hxy⟩
    have hout : G w x ∉ interior (Sp e₀) := fun hxV => hy (hxy ▸ hin w x (hA hx) hxV)
    exact ⟨x, hx, (hoff w ⟨(hsub w).2.1 (hA hx), hout⟩).symm.trans hxy⟩
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, hx, (hoff w ⟨(hsub w).2.1 (hA hx), hxy ▸ hy⟩).trans hxy⟩

omit [FiniteDimensional ℝ Ea] in
private theorem mem_modified_interior_iff
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (G' : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂) (e₀ : Section34EdgeIndex 𝒦 𝒦')
    (hoff : ∀ w, EqOn (G' w) (G w) {x ∈ Cc w | G w x ∉ interior (Sp e₀)})
    (hin : ∀ w, ∀ x ∈ Cp w, G w x ∈ interior (Sp e₀) → G' w x ∈ interior (Sp e₀))
    (hG' : ∀ w, IsPLHomeomorphInto 3 (G' w) (Cp w))
    (w : Section34VertexIndex 𝒦 𝒦') {y : M₂} (hy : y ∉ interior (Sp e₀)) :
    y ∈ interior (G' w '' Cp w) ↔ y ∈ interior (G w '' Cp w) := by
  obtain ⟨-, -, -, -, hCp, -⟩ := id hprep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hG, -⟩ := hpack
  rw [← ((hCp w).image_boundary_interior (hG' w)).2,
    ← ((hCp w).image_boundary_interior (hG w)).2]
  exact mem_modified_image_iff hprep G' e₀ hoff hin w sdiff_subset hy

omit [FiniteDimensional ℝ Ea] in
private theorem first_annulus_image_subset_support
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') :
    G (ends e).1 '' Aa e ⊆ Sp e := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hTnSn, -, -, hAa, -⟩ := hprep
  obtain ⟨-, -, -, hSp, -⟩ := hpack
  rw [(hSp e).1, (hAa e).1]
  exact image_mono (inter_subset_right.trans ((hTnSn e).1.trans interior_subset))

omit [FiniteDimensional ℝ Ea] in
theorem section34Step_other_boundary_intersection
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (G' : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂) (e₀ : Section34EdgeIndex 𝒦 𝒦')
    (hoff : ∀ w, EqOn (G' w) (G w) {x ∈ Cc w | G w x ∉ interior (Sp e₀)})
    (hin : ∀ w, ∀ x ∈ Cp w, G w x ∈ interior (Sp e₀) → G' w x ∈ interior (Sp e₀))
    (e : Section34EdgeIndex 𝒦 𝒦') (he : e ≠ e₀) :
    G' (ends e).1 '' CpBd (ends e).1 ∩ G' (ends e).2 '' CpBd (ends e).2 =
      G (ends e).1 '' CpBd (ends e).1 ∩ G (ends e).2 '' CpBd (ends e).2 := by
  have hlens := section34Step_other_lens_eq hprep hpack G' e₀ hoff hin e he
  have hsep := section34_support_disjoint_other_lens hprep hpack e₀ e he.symm
  obtain ⟨-, -, -, -, hCp, -⟩ := id hprep
  have hmono (F : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂) :
      F (ends e).1 '' CpBd (ends e).1 ∩ F (ends e).2 '' CpBd (ends e).2 ⊆
        F (ends e).1 '' Cp (ends e).1 ∩ F (ends e).2 '' Cp (ends e).2 :=
    inter_subset_inter (image_mono (hCp _).boundary_subset)
      (image_mono (hCp _).boundary_subset)
  ext y
  by_cases hy : y ∈ interior (Sp e₀)
  · have hold : y ∉ G (ends e).1 '' Cp (ends e).1 ∩ G (ends e).2 '' Cp (ends e).2 :=
      fun hmem => Set.disjoint_left.mp hsep (interior_subset hy) hmem
    have hnew : y ∉ G' (ends e).1 '' Cp (ends e).1 ∩ G' (ends e).2 '' Cp (ends e).2 := by
      rwa [hlens]
    exact iff_of_false (fun hmem => hnew (hmono G' hmem))
      (fun hmem => hold (hmono G hmem))
  · exact and_congr
      (mem_modified_image_iff hprep G' e₀ hoff hin _ (hCp _).boundary_subset hy)
      (mem_modified_image_iff hprep G' e₀ hoff hin _ (hCp _).boundary_subset hy)

omit [FiniteDimensional ℝ Ea] in
theorem section34Step_other_boundary_containment
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (G' : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂) (e₀ : Section34EdgeIndex 𝒦 𝒦')
    (hoff : ∀ w, EqOn (G' w) (G w) {x ∈ Cc w | G w x ∉ interior (Sp e₀)})
    (hin : ∀ w, ∀ x ∈ Cp w, G w x ∈ interior (Sp e₀) → G' w x ∈ interior (Sp e₀))
    (e : Section34EdgeIndex 𝒦 𝒦') (he : e ≠ e₀) :
    G' (ends e).1 '' CpBd (ends e).1 ∩ G' (ends e).2 '' CpBd (ends e).2 ⊆
      G' (ends e).1 '' (Aa e \ (Ab₀ e ∪ Ab₁ e)) ∩
        G' (ends e).2 '' (Bb e \ (Bb₀ e ∪ Bb₁ e)) ∩ interior (Tp e) := by
  rw [section34Step_other_boundary_intersection hprep hpack G' e₀ hoff hin e he]
  obtain ⟨hA, hB⟩ := section34Step_eqOn_other_annuli hprep hpack G' e₀ hoff e he
  rw [(hA.mono sdiff_subset).image_eq, (hB.mono sdiff_subset).image_eq]
  obtain ⟨-, -, -, -, -, -, hmeet, -⟩ := hpack
  exact hmeet e

omit [FiniteDimensional ℝ Ea] in
theorem section34Step_other_piercing_sides
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (G' : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂) (e₀ : Section34EdgeIndex 𝒦 𝒦')
    (hoff : ∀ w, EqOn (G' w) (G w) {x ∈ Cc w | G w x ∉ interior (Sp e₀)})
    (hin : ∀ w, ∀ x ∈ Cp w, G w x ∈ interior (Sp e₀) → G' w x ∈ interior (Sp e₀))
    (hG' : ∀ w, IsPLHomeomorphInto 3 (G' w) (Cp w))
    (e : Section34EdgeIndex 𝒦 𝒦') (he : e ≠ e₀) :
    G' (ends e).1 '' Ab₀ e ⊆ interior (G' (ends e).2 '' Cp (ends e).2) ∧
      Disjoint (G' (ends e).1 '' Ab₁ e) (G' (ends e).2 '' Cp (ends e).2) := by
  have hA := (section34Step_eqOn_other_annuli hprep hpack G' e₀ hoff e he).1
  have hASp := first_annulus_image_subset_support hprep hpack e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hAa, -⟩ := id hprep
  obtain ⟨-, -, -, -, -, hdisj, -, hside, -⟩ := id hpack
  have hout : ∀ y ∈ G (ends e).1 '' Aa e, y ∉ interior (Sp e₀) :=
    fun y hy hyV => Set.disjoint_left.mp (hdisj e e₀ he) (hASp hy) (interior_subset hyV)
  rw [(hA.mono (hAa e).2.first_subset).image_eq,
    (hA.mono (hAa e).2.second_subset).image_eq]
  constructor
  · intro y hy
    exact (mem_modified_interior_iff hprep hpack G' e₀ hoff hin hG' _
      (hout y (image_mono (hAa e).2.first_subset hy))).mpr ((hside e).1 hy)
  · refine Set.disjoint_left.mpr ?_
    intro y hy hyCp
    have hyV := hout y (image_mono (hAa e).2.second_subset hy)
    exact Set.disjoint_left.mp (hside e).2 hy
      ((mem_modified_image_iff hprep G' e₀ hoff hin _ Subset.rfl hyV).mp hyCp)

omit [FiniteDimensional ℝ Ea] in
theorem section34Step_other_component_sets
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (G' : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂) (e₀ : Section34EdgeIndex 𝒦 𝒦')
    (hoff : ∀ w, EqOn (G' w) (G w) {x ∈ Cc w | G w x ∉ interior (Sp e₀)})
    (hin : ∀ w, ∀ x ∈ Cp w, G w x ∈ interior (Sp e₀) → G' w x ∈ interior (Sp e₀))
    (e : Section34EdgeIndex 𝒦 𝒦') (he : e ≠ e₀) :
    (G' (ends e).2 '' Bb e ∩ G' (ends e).1 '' Cp (ends e).1 =
      G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1) ∧
      (G' (ends e).2 '' Bb e \ G' (ends e).1 '' Cp (ends e).1 =
        G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1) := by
  rw [(section34Step_other_annulus_images hprep hpack G' e₀ hoff e he).2]
  obtain ⟨-, -, -, -, -, hdisj, -, -, hBb, -⟩ := hpack
  have hout : ∀ y ∈ G (ends e).2 '' Bb e, y ∉ interior (Sp e₀) :=
    fun y hy hyV => Set.disjoint_left.mp (hdisj e e₀ he)
      (interior_subset ((hBb e).1 hy)) (interior_subset hyV)
  constructor
  · ext y
    by_cases hy : y ∈ G (ends e).2 '' Bb e
    · exact and_congr Iff.rfl
        (mem_modified_image_iff hprep G' e₀ hoff hin _ Subset.rfl (hout y hy))
    · simp only [mem_inter_iff, hy, false_and]
  · ext y
    by_cases hy : y ∈ G (ends e).2 '' Bb e
    · exact and_congr Iff.rfl
        (not_congr (mem_modified_image_iff hprep G' e₀ hoff hin _ Subset.rfl (hout y hy)))
    · simp only [mem_sdiff, hy, false_and]

omit [FiniteDimensional ℝ Ea] in
theorem section34Step_support_disjoint_other_boundaries
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (G' : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂) (e₀ : Section34EdgeIndex 𝒦 𝒦')
    (hoff : ∀ w, EqOn (G' w) (G w) {x ∈ Cc w | G w x ∉ interior (Sp e₀)})
    (hin : ∀ w, ∀ x ∈ Cp w, G w x ∈ interior (Sp e₀) → G' w x ∈ interior (Sp e₀))
    (e : Section34EdgeIndex 𝒦 𝒦') (w : Section34VertexIndex 𝒦 𝒦')
    (hw₁ : w ≠ (ends e).1) (hw₂ : w ≠ (ends e).2) :
    Disjoint (Sp e) (G' w '' CpBd w) := by
  obtain ⟨-, -, -, -, hCp, -⟩ := id hprep
  obtain ⟨-, -, -, -, -, hdisj, -, -, -, -, -, -, hbd, -⟩ := id hpack
  by_cases he : e = e₀
  · subst e
    rw [((section34Step_eqOn_marker_and_boundary hprep hpack G' e₀ hoff).2 w hw₁ hw₂).image_eq]
    exact hbd e₀ w hw₁ hw₂
  · refine Set.disjoint_left.mpr ?_
    intro y hy hyBd
    have hyV : y ∉ interior (Sp e₀) :=
      fun hyV => Set.disjoint_left.mp (hdisj e e₀ he) hy (interior_subset hyV)
    exact Set.disjoint_left.mp (hbd e w hw₁ hw₂) hy
      ((mem_modified_image_iff hprep G' e₀ hoff hin w (hCp w).boundary_subset hyV).mp hyBd)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ProtectedBoundaryPreservation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingTraceNonempty.lean ======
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

theorem section34_piercing_trace_nonempty_of_sides
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hG : ∀ w, IsPLHomeomorphInto 3 (G w) (Cp w)) (e : Section34EdgeIndex 𝒦 𝒦')
    (hboundary : G (ends e).1 '' CpBd (ends e).1 ∩ G (ends e).2 '' CpBd (ends e).2 ⊆
      G (ends e).2 '' Bb e)
    (hside : G (ends e).1 '' Ab₀ e ⊆ G (ends e).2 '' Cp (ends e).2 ∧
      Disjoint (G (ends e).1 '' Ab₁ e) (G (ends e).2 '' Cp (ends e).2)) :
    (G (ends e).1 '' Aa e ∩ G (ends e).2 '' Bb e).Nonempty := by
  obtain ⟨-, -, -, -, hCp, -, -, -, -, -, -, -, -, -, hAa, -⟩ := hprep
  have hABd : Aa e ⊆ CpBd (ends e).1 := (hAa e).1 ▸ inter_subset_left
  have hACp := hABd.trans (hCp _).boundary_subset
  have hconn := (hAa e).2.isConnected.image _ ((hG _).continuousOn.mono hACp)
  obtain ⟨x, hx⟩ := (hAa e).2.ends_nonempty.1.image (G (ends e).1)
  obtain ⟨y, hy⟩ := (hAa e).2.ends_nonempty.2.image (G (ends e).1)
  have hmeet : (G (ends e).1 '' Aa e ∩ G (ends e).2 '' Cp (ends e).2).Nonempty :=
    ⟨x, image_mono (hAa e).2.first_subset hx, hside.1 hx⟩
  by_contra hnone
  have havoid : Disjoint (G (ends e).1 '' Aa e)
      (frontier (G (ends e).2 '' Cp (ends e).2)) := by
    rw [← ((hCp (ends e).2).image_boundary_interior (hG (ends e).2)).1]
    exact disjoint_left.mpr fun z hzA hzB =>
      hnone ⟨z, hzA, hboundary ⟨image_mono hABd hzA, hzB⟩⟩
  have hsub := IsPreconnected.subset_of_disjoint_frontier hconn.isPreconnected hmeet havoid
  exact disjoint_left.mp hside.2 hy (hsub (image_mono (hAa e).2.second_subset hy))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingTraceNonempty.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingReindex.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_reindexed_piercing_family_of_strict_decrease
    {E M ι : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [Finite ι] [Nonempty ι]
    {A B D A' B' D' : E → Set M} {cnt : E → ℕ} {Pg : E → ℕ → Set M}
    (e₀ : E) (C : ι → Set M)
    (htrace : ∀ e, 0 < cnt e ∧ A e ∩ B e = ⋃ i < cnt e, Pg e i)
    (hsphere : ∀ e, ∀ i < cnt e, IsPolyhedralSphere (n := 3) 1 (Pg e i) ∧ Pg e i ⊆ D e)
    (hdisj : ∀ e, ∀ i < cnt e, ∀ j < cnt e, i ≠ j → Disjoint (Pg e i) (Pg e j))
    (hcross : ∀ e, ∀ y ∈ A e ∩ B e,
      ∃ c ∈ (plGroupoid 3).maximalAtlas M, y ∈ c.source ∧
        HasPLCrossingAt (c '' (A e ∩ c.source)) (c '' (B e ∩ c.source)) (c y))
    (hforeign : ∀ e, e ≠ e₀ → A' e = A e ∧ B' e = B e ∧ D' e = D e)
    (hCtrace : A' e₀ ∩ B' e₀ = ⋃ i, C i)
    (hCsphere : ∀ i, IsPolyhedralSphere (n := 3) 1 (C i) ∧ C i ⊆ D' e₀)
    (hCdisj : Pairwise fun i j => Disjoint (C i) (C j))
    (hCcross : ∀ y ∈ A' e₀ ∩ B' e₀,
      ∃ c ∈ (plGroupoid 3).maximalAtlas M, y ∈ c.source ∧
        HasPLCrossingAt (c '' (A' e₀ ∩ c.source)) (c '' (B' e₀ ∩ c.source)) (c y))
    (hcard : Nat.card ι < cnt e₀) :
    ∃ (cnt' : E → ℕ) (Pg' : E → ℕ → Set M),
      cnt' e₀ = Nat.card ι ∧ cnt' e₀ < cnt e₀ ∧
      (∀ e, e ≠ e₀ → cnt' e = cnt e ∧ Pg' e = Pg e) ∧
      (∀ e, 0 < cnt' e ∧ A' e ∩ B' e = ⋃ i < cnt' e, Pg' e i) ∧
      (∀ e, ∀ i < cnt' e, IsPolyhedralSphere (n := 3) 1 (Pg' e i) ∧ Pg' e i ⊆ D' e) ∧
      (∀ e, ∀ i < cnt' e, ∀ j < cnt' e, i ≠ j → Disjoint (Pg' e i) (Pg' e j)) ∧
      ∀ e, ∀ y ∈ A' e ∩ B' e,
        ∃ c ∈ (plGroupoid 3).maximalAtlas M, y ∈ c.source ∧
          HasPLCrossingAt (c '' (A' e ∩ c.source)) (c '' (B' e ∩ c.source)) (c y) := by
  classical
  let r : ι ≃ Fin (Nat.card ι) := Nat.equivFinOfCardPos Nat.card_pos.ne'
  let Pc : ℕ → Set M := fun i =>
    if hi : i < Nat.card ι then C (r.symm ⟨i, hi⟩) else ∅
  have hPc (i : ℕ) (hi : i < Nat.card ι) : Pc i = C (r.symm ⟨i, hi⟩) := by
    simp only [Pc, dite_eq_left hi]
  have hcover : (⋃ i < Nat.card ι, Pc i) = ⋃ j, C j := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi, hy⟩ := mem_iUnion₂.mp hy
      rw [hPc i hi] at hy
      exact mem_iUnion.mpr ⟨r.symm ⟨i, hi⟩, hy⟩
    · intro hy
      obtain ⟨j, hy⟩ := mem_iUnion.mp hy
      refine mem_iUnion₂.mpr ⟨(r j).val, (r j).isLt, ?_⟩
      simpa only [hPc _ (r j).isLt, r.symm_apply_apply] using hy
  have hPcdisj : ∀ i < Nat.card ι, ∀ j < Nat.card ι,
      i ≠ j → Disjoint (Pc i) (Pc j) := by
    intro i hi j hj hij
    rw [hPc i hi, hPc j hj]
    apply hCdisj
    intro heq
    exact hij (congrArg Fin.val (r.symm.injective heq))
  let cnt' := Function.update cnt e₀ (Nat.card ι)
  let Pg' := Function.update Pg e₀ Pc
  have hcnt : cnt' e₀ = Nat.card ι := Function.update_self _ _ _
  have hPg : Pg' e₀ = Pc := Function.update_self _ _ _
  have hother : ∀ e, e ≠ e₀ → cnt' e = cnt e ∧ Pg' e = Pg e := by
    intro e he
    exact ⟨Function.update_of_ne he _ _, Function.update_of_ne he _ _⟩
  refine ⟨cnt', Pg', hcnt, hcnt ▸ hcard, hother, ?_, ?_, ?_, ?_⟩
  · intro e
    by_cases he : e = e₀
    · subst e
      rw [hcnt, hPg]
      exact ⟨Nat.card_pos, hCtrace.trans hcover.symm⟩
    · rw [(hother e he).1, (hother e he).2,
        (hforeign e he).1, (hforeign e he).2.1]
      exact htrace e
  · intro e i hi
    by_cases he : e = e₀
    · subst e
      rw [hcnt] at hi
      rw [hPg, hPc i hi]
      exact hCsphere _
    · rw [(hother e he).1] at hi
      rw [(hother e he).2, (hforeign e he).2.2]
      exact hsphere e i hi
  · intro e i hi j hj hij
    by_cases he : e = e₀
    · subst e
      rw [hcnt] at hi hj
      rw [hPg]
      exact hPcdisj i hi j hj hij
    · rw [(hother e he).1] at hi hj
      rw [(hother e he).2]
      exact hdisj e i hi j hj hij
  · intro e y hy
    by_cases he : e = e₀
    · subst e
      exact hCcross y hy
    · rw [(hforeign e he).1, (hforeign e he).2.1] at hy ⊢
      exact hcross e y hy

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingReindex.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingConditionsAfterCancellation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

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
theorem piercing_conditions_after_cancellation
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (G' : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂) (e₀ : Section34EdgeIndex 𝒦 𝒦')
    (n : ℕ) (C : Fin n → Set M₂) (hnlt : n < cnt e₀)
    (hoff : ∀ w, EqOn (G' w) (G w) {x ∈ Cc w | G w x ∉ interior (Sp e₀)})
    (hin : ∀ w, ∀ x ∈ Cp w, G w x ∈ interior (Sp e₀) → G' w x ∈ interior (Sp e₀))
    (htube : Sp e₀ = G' (ends e₀).1 '' Sn e₀ ∧ Tp e₀ = G' (ends e₀).1 '' Tn e₀)
    (hG' : ∀ w, IsPLHomeomorphInto 3 (G' w) (Cc w))
    (hQ' : ∀ w, G' w '' Cc w ⊆ Q w)
    (hSn' : ∀ e, G' (ends e).2 '' Sn e ⊆ Q (ends e).1 ∧
      G' (ends e).1 '' Sn e ⊆ Q (ends e).2)
    (hmeet : G' (ends e₀).1 '' CpBd (ends e₀).1 ∩ G' (ends e₀).2 '' CpBd (ends e₀).2 ⊆
      G' (ends e₀).1 '' (Aa e₀ \ (Ab₀ e₀ ∪ Ab₁ e₀)) ∩
        G' (ends e₀).2 '' (Bb e₀ \ (Bb₀ e₀ ∪ Bb₁ e₀)) ∩ interior (Tp e₀))
    (hside : G' (ends e₀).1 '' Ab₀ e₀ ⊆ interior (G' (ends e₀).2 '' Cp (ends e₀).2) ∧
      Disjoint (G' (ends e₀).1 '' Ab₁ e₀) (G' (ends e₀).2 '' Cp (ends e₀).2))
    (hBb : Disjoint (G' (ends e₀).2 '' (Bb₀ e₀ ∪ Bb₁ e₀)) (Tp e₀))
    (hcompIn : ∃ y₀ ∈ G' (ends e₀).2 '' Bb e₀ ∩ G' (ends e₀).1 '' Cp (ends e₀).1,
      ∀ z ∈ G' (ends e₀).2 '' Bb e₀ ∩ G' (ends e₀).1 '' Cp (ends e₀).1, z ∉ Tp e₀ →
        z ∈ connectedComponentIn
          (G' (ends e₀).2 '' Bb e₀ ∩ G' (ends e₀).1 '' Cp (ends e₀).1) y₀)
    (hcompOut : ∃ y₀ ∈ G' (ends e₀).2 '' Bb e₀ \ G' (ends e₀).1 '' Cp (ends e₀).1,
      ∀ z ∈ G' (ends e₀).2 '' Bb e₀ \ G' (ends e₀).1 '' Cp (ends e₀).1, z ∉ Tp e₀ →
        z ∈ connectedComponentIn
          (G' (ends e₀).2 '' Bb e₀ \ G' (ends e₀).1 '' Cp (ends e₀).1) y₀)
    (hCtrace : G' (ends e₀).1 '' Aa e₀ ∩ G' (ends e₀).2 '' Bb e₀ = ⋃ i, C i)
    (hCsphere : ∀ i, IsPolyhedralSphere (n := 3) 1 (C i))
    (hCdisj : Pairwise fun i j => Disjoint (C i) (C j))
    (hCcross : ∀ y ∈ G' (ends e₀).1 '' Aa e₀ ∩ G' (ends e₀).2 '' Bb e₀,
      ∃ c ∈ (plGroupoid 3).maximalAtlas M₂, y ∈ c.source ∧
        HasPLCrossingAt (c '' (G' (ends e₀).1 '' Aa e₀ ∩ c.source))
          (c '' (G' (ends e₀).2 '' Bb e₀ ∩ c.source)) (c y)) :
    ∃ (cnt' : Section34EdgeIndex 𝒦 𝒦' → ℕ) (Pg' : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂),
      Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁
          Sp Tp cnt' Pg' G' ∧
        cnt' e₀ < cnt e₀ ∧
        (∀ e, e ≠ e₀ → cnt' e = cnt e) ∧
        ∀ e, e ≠ e₀ → G' (ends e).1 '' Aa e = G (ends e).1 '' Aa e ∧
          G' (ends e).2 '' Bb e = G (ends e).2 '' Bb e := by
  obtain ⟨-, -, hsub, -, hCp, -, -, -, -, -, -, -, -, -, hAaSource, hBbSource, -⟩ := id hprep
  have hGp' : ∀ w, IsPLHomeomorphInto 3 (G' w) (Cp w) :=
    fun w => (hG' w).mono_of_isPLCellOn (hCp w) (hsub w).2.1
  have hnonempty := section34_piercing_trace_nonempty_of_sides hprep hGp' e₀
    (fun _ hx => image_mono sdiff_subset (hmeet hx).1.2)
    ⟨fun _ hx => interior_subset (hside.1 hx), hside.2⟩
  rw [hCtrace] at hnonempty
  obtain ⟨y, hy⟩ := hnonempty
  obtain ⟨i, -⟩ := mem_iUnion.mp hy
  have : NeZero n := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i) i.2)⟩
  have hAsub : Aa e₀ ⊆ CpBd (ends e₀).1 := (hAaSource e₀).1 ▸ inter_subset_left
  have hCsphereLocal : ∀ i, IsPolyhedralSphere (n := 3) 1 (C i) ∧
      C i ⊆ G' (ends e₀).1 '' (Aa e₀ \ (Ab₀ e₀ ∪ Ab₁ e₀)) ∩
        G' (ends e₀).2 '' (Bb e₀ \ (Bb₀ e₀ ∪ Bb₁ e₀)) := by
    refine fun i => ⟨hCsphere i, fun x hx => ?_⟩
    have htrace : x ∈ G' (ends e₀).1 '' Aa e₀ ∩ G' (ends e₀).2 '' Bb e₀ :=
      hCtrace ▸ mem_iUnion_of_mem i hx
    exact (hmeet ⟨image_mono hAsub htrace.1, image_mono (hBbSource e₀).1 htrace.2⟩).1
  have hforeign := section34Step_other_annulus_images hprep hpack G' e₀ hoff
  have hforeignInterior : ∀ e, e ≠ e₀ →
      G' (ends e).1 '' (Aa e \ (Ab₀ e ∪ Ab₁ e)) ∩
          G' (ends e).2 '' (Bb e \ (Bb₀ e ∪ Bb₁ e)) =
        G (ends e).1 '' (Aa e \ (Ab₀ e ∪ Ab₁ e)) ∩
          G (ends e).2 '' (Bb e \ (Bb₀ e ∪ Bb₁ e)) := by
    intro e he
    obtain ⟨hA, hB⟩ := section34Step_eqOn_other_annuli hprep hpack G' e₀ hoff e he
    rw [(hA.mono sdiff_subset).image_eq, (hB.mono sdiff_subset).image_eq]
  obtain ⟨-, -, -, -, hlf, hdisj, -, -, -, hgraph, -, hmark, -, -, -, -, htrace,
    hsphere, hdisjtrace, hcross, -⟩ := id hpack
  obtain ⟨cnt', Pg', -, hlt', hother, htrace', hsphere', hdisjtrace', hcross'⟩ :=
    exists_reindexed_piercing_family_of_strict_decrease
      (A := fun e => G (ends e).1 '' Aa e) (B := fun e => G (ends e).2 '' Bb e)
      (D := fun e => G (ends e).1 '' (Aa e \ (Ab₀ e ∪ Ab₁ e)) ∩
        G (ends e).2 '' (Bb e \ (Bb₀ e ∪ Bb₁ e)))
      (A' := fun e => G' (ends e).1 '' Aa e) (B' := fun e => G' (ends e).2 '' Bb e)
      (D' := fun e => G' (ends e).1 '' (Aa e \ (Ab₀ e ∪ Ab₁ e)) ∩
        G' (ends e).2 '' (Bb e \ (Bb₀ e ∪ Bb₁ e)))
      e₀ C htrace hsphere hdisjtrace hcross
      (fun e he => ⟨(hforeign e he).1, (hforeign e he).2, hforeignInterior e he⟩)
      hCtrace hCsphereLocal hCdisj hCcross (by simpa only [Nat.card_fin] using hnlt)
  have htubes : ∀ e, Sp e = G' (ends e).1 '' Sn e ∧ Tp e = G' (ends e).1 '' Tn e := by
    intro e
    by_cases he : e = e₀
    · exact he ▸ htube
    · exact section34Step_other_tube_images hprep hpack G' e₀ hoff e he
  have hmarkers := (section34Step_eqOn_marker_and_boundary hprep hpack G' e₀ hoff).1
  have hmark' : ∀ w e, Disjoint (G' w '' simplexBody 𝒦' w.1) (Sp e) := by
    intro w e
    rw [(hmarkers w).image_eq]
    exact hmark w e
  obtain ⟨-, -, -, -, -, -, -, -, hBbOld, -, -, -, -, -, hcompInOld,
    hcompOutOld, -⟩ := id hpack
  refine ⟨cnt', Pg', ?_, hlt', fun e he => (hother e he).1, hforeign⟩
  refine ⟨hG', hQ', hSn', htubes, hlf, hdisj, ?_, ?_, ?_, hgraph, hGp', hmark',
    section34Step_support_disjoint_other_boundaries hprep hpack G' e₀ hoff hin,
    section34Step_disjoint_cells hprep hpack G' e₀ hoff hin, ?_, ?_, htrace', hsphere',
    hdisjtrace', hcross', section34Step_lenses_disjoint hprep hpack G' e₀ hoff hin,
    section34Step_marker_exclusion hprep hpack G' e₀ hoff hin⟩
  · intro e
    by_cases he : e = e₀
    · exact he ▸ hmeet
    · exact section34Step_other_boundary_containment hprep hpack G' e₀ hoff hin e he
  · intro e
    by_cases he : e = e₀
    · exact he ▸ hside
    · exact section34Step_other_piercing_sides hprep hpack G' e₀ hoff hin hGp' e he
  · intro e
    by_cases he : e = e₀
    · subst e
      refine ⟨?_, hBb⟩
      rintro _ ⟨x, hx, rfl⟩
      exact hin _ x ((hCp _).boundary_subset ((hBbSource e₀).1 hx))
        ((hBbOld e₀).1 ⟨x, hx, rfl⟩)
    · have hB := (section34Step_eqOn_other_annuli hprep hpack G' e₀ hoff e he).2
      rw [hB.image_eq, (hB.mono (union_subset (hBbSource e).2.first_subset
        (hBbSource e).2.second_subset)).image_eq]
      exact hBbOld e
  · intro e
    by_cases he : e = e₀
    · exact he ▸ hcompIn
    · rw [(section34Step_other_component_sets hprep hpack G' e₀ hoff hin e he).1]
      exact hcompInOld e
  · intro e
    by_cases he : e = e₀
    · exact he ▸ hcompOut
    · rw [(section34Step_other_component_sets hprep hpack G' e₀ hoff hin e he).2]
      exact hcompOutOld e

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingConditionsAfterCancellation.lean ======
