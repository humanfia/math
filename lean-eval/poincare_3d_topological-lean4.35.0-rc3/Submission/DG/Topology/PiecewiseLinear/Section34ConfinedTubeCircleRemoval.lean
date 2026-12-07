-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34RetainedTraceNonempty.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CarrierBandDescent.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SingleTraceMotion.lean, DifferentialGeometry/Topology/PiecewiseLinear/DisjointSupportedMotionComposition.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ConfinedTubeCircleRemoval.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34SurvivingTrace
import Submission.DG.Topology.PiecewiseLinear.Section34CurrentCarrierBandStep
import Submission.DG.Topology.PiecewiseLinear.Section34EssentialSubfamilyMotion
import Submission.DG.Topology.PiecewiseLinear.Section34ModelMotionTransport
import Submission.DG.Topology.PiecewiseLinear.Section34CarrierSingleTraceRemoval
import Submission.DG.Topology.PiecewiseLinear.Section34ConfinedTubePiercingConditions
import Submission.DG.Topology.PiecewiseLinear.Section34IncidentEdgeFinite
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingConditionsAfterCancellation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34RetainedTraceNonempty.lean ======
section


open Set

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

theorem section34_modified_second_boundary_trace_nonempty
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') (Ψ : M₂ ≃ₜ M₂)
    (hfix : EqOn Ψ id (G (ends e).1 '' (Ab₀ e ∪ Ab₁ e))) :
    (G (ends e).1 '' CpBd (ends e).1 ∩ Ψ '' (G (ends e).2 '' CpBd (ends e).2)).Nonempty := by
  have hinv : EqOn Ψ.symm id (G (ends e).1 '' (Ab₀ e ∪ Ab₁ e)) := by
    intro x hx
    have heq := congrArg Ψ.symm (hfix hx)
    simpa only [Homeomorph.symm_apply_apply, id_eq] using heq.symm
  obtain ⟨x, ⟨y, hy, hyx⟩, hxB⟩ :=
    section34_modified_first_boundary_trace_nonempty hprep hpack e Ψ.symm hinv
  refine ⟨Ψ x, ?_, mem_image_of_mem Ψ hxB⟩
  rw [← hyx, Ψ.apply_symm_apply]
  exact hy

theorem section34_retained_trace_nonempty
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') (Ψ : M₂ ≃ₜ M₂)
    (hfix : EqOn Ψ id (G (ends e).1 '' (Ab₀ e ∪ Ab₁ e)))
    {ι : Type*} {Γ : ι → Set M₂} (I : Set ι)
    (htrace : G (ends e).1 '' CpBd (ends e).1 ∩
      Ψ '' (G (ends e).2 '' CpBd (ends e).2) = ⋃ k : I, Γ k.1) :
    I.Nonempty := by
  obtain ⟨x, hx⟩ := section34_modified_second_boundary_trace_nonempty hprep hpack e Ψ hfix
  obtain ⟨k, -⟩ := mem_iUnion.mp (htrace.subset hx)
  exact ⟨k.1, k.2⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34RetainedTraceNonempty.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CarrierBandDescent.lean ======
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

theorem exists_section34_singleton_carrier_family_of_current_trace
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') (I : Set (Fin (cnt e)))
    (Ψ : M₂ ≃ₜ M₂) {K : Set M₂}
    (hK : IsCompact K) (hKS : K ⊆ interior (Sp e)) (hfix : EqOn Ψ id Kᶜ)
    (hΨ : IsPLOn 3 3 Ψ (interior (G (ends e).1 '' Cc (ends e).1)))
    (hArim : Disjoint K (G (ends e).1 '' (Ab₀ e ∪ Ab₁ e)))
    (hBrim : Disjoint K (G (ends e).2 '' (Bb₀ e ∪ Bb₁ e)))
    (hout : Disjoint K
      (closure (G (ends e).2 '' CpBd (ends e).2 \ G (ends e).2 '' Bb e)))
    (hkeep : ∀ i : I, Disjoint K (Pg e i.1.val))
    (hcarry : ∀ i : I, CarriesFundamentalGroupOnto (Pg e i.1.val) (Sp e))
    (htrace : G (ends e).1 '' CpBd (ends e).1 ∩ Ψ '' (G (ends e).2 '' CpBd (ends e).2) =
      ⋃ i : I, Pg e i.1.val) :
    ∃ (J : Set (Fin (cnt e))) (K' : Set M₂) (Φ : M₂ ≃ₜ M₂),
      J ⊆ I ∧ Nat.card J = 1 ∧ IsCompact K' ∧ K' ⊆ interior (Sp e) ∧
      EqOn Φ id K'ᶜ ∧ IsPLOn 3 3 Φ (interior (G (ends e).1 '' Cc (ends e).1)) ∧
      Disjoint K' (G (ends e).1 '' (Ab₀ e ∪ Ab₁ e)) ∧
      Disjoint K' (G (ends e).2 '' (Bb₀ e ∪ Bb₁ e)) ∧
      Disjoint K' (closure (G (ends e).2 '' CpBd (ends e).2 \ G (ends e).2 '' Bb e)) ∧
      (∀ j : J, Disjoint K' (Pg e j.1.val)) ∧
      (∀ j : J, ∀ x ∈ Pg e j.1.val, Φ =ᶠ[𝓝 x] id) ∧
      G (ends e).1 '' CpBd (ends e).1 ∩ Φ '' (G (ends e).2 '' CpBd (ends e).2) =
        ⋃ j : J, Pg e j.1.val := by
  classical
  by_cases hlt : 1 < Nat.card I
  · obtain ⟨J, Φ, K₁, hdec, hK₁, hK₁S, hfix₁, hΦ, hArim₁, hBrim₁, hout₁,
        hkeep₁, -, htrace₁⟩ :=
      exists_section34_current_carrier_band_step hprep hpack e I hlt Ψ hK hKS hfix hΨ
        hBrim hout hkeep hcarry htrace
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hSnCc, -⟩ := id hprep
    obtain ⟨-, -, -, htube, -⟩ := id hpack
    have hSpCc : Sp e ⊆ G (ends e).1 '' Cc (ends e).1 := by
      rw [(htube e).1]
      exact image_mono (hSnCc e _ (Or.inl rfl))
    have hZ := disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨hArim, hBrim⟩, hout⟩
    have hZ₁ := disjoint_union_right.mpr
      ⟨disjoint_union_right.mpr ⟨hArim₁, hBrim₁⟩, hout₁⟩
    obtain ⟨hIsub, -, hK', hK'S, hfix', hPL', -, -, hkeep', -, htrace'⟩ :=
      supported_second_trace_motion_comp (Γ := fun k : Fin (cnt e) => Pg e k.val)
        Ψ Φ hK hK₁ hKS hK₁S (interior_mono hSpCc)
        hfix hfix₁ hΨ hΦ hZ hZ₁ I J hkeep hkeep₁ htrace₁
    have hArim' := disjoint_union_left.mpr ⟨hArim, hArim₁⟩
    have hBrim' := disjoint_union_left.mpr ⟨hBrim, hBrim₁⟩
    have hout' := disjoint_union_left.mpr ⟨hout, hout₁⟩
    have hcarry' (i : Subtype.val '' J) :
        CarriesFundamentalGroupOnto (Pg e i.1.val) (Sp e) := hcarry ⟨i.1, hIsub i.2⟩
    obtain ⟨J', K', Φ', hJ', hrest⟩ :=
      exists_section34_singleton_carrier_family_of_current_trace hprep hpack e
        (Subtype.val '' J) (Ψ.trans Φ) hK' hK'S hfix' hPL' hArim' hBrim' hout'
        hkeep' hcarry' htrace'
    exact ⟨J', K', Φ', hJ'.trans hIsub, hrest⟩
  · have hfixA : EqOn Ψ id (G (ends e).1 '' (Ab₀ e ∪ Ab₁ e)) :=
      fun _ hx => hfix (disjoint_right.mp hArim hx)
    have hne := section34_retained_trace_nonempty hprep hpack e Ψ hfixA
      (Γ := fun k : Fin (cnt e) => Pg e k.val) I htrace
    let _ : Nonempty I := hne.to_subtype
    have hpos : 0 < Nat.card I := Nat.card_pos
    refine ⟨I, K, Ψ, Subset.rfl, by omega, hK, hKS, hfix, hΨ, hArim, hBrim, hout,
      hkeep, ?_, htrace⟩
    intro i x hx
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds
      (disjoint_right.mp (hkeep i) hx)] with y hy
    exact hfix hy
termination_by Nat.card I
decreasing_by
  simpa only [Nat.card_image_of_injective Subtype.val_injective] using hdec

theorem exists_section34_single_carrier_trace_of_current_family
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') (I : Set (Fin (cnt e)))
    (Ψ : M₂ ≃ₜ M₂) {K : Set M₂}
    (hK : IsCompact K) (hKS : K ⊆ interior (Sp e)) (hfix : EqOn Ψ id Kᶜ)
    (hΨ : IsPLOn 3 3 Ψ (interior (G (ends e).1 '' Cc (ends e).1)))
    (hArim : Disjoint K (G (ends e).1 '' (Ab₀ e ∪ Ab₁ e)))
    (hBrim : Disjoint K (G (ends e).2 '' (Bb₀ e ∪ Bb₁ e)))
    (hout : Disjoint K
      (closure (G (ends e).2 '' CpBd (ends e).2 \ G (ends e).2 '' Bb e)))
    (hkeep : ∀ i : I, Disjoint K (Pg e i.1.val))
    (hcarry : ∀ i : I, CarriesFundamentalGroupOnto (Pg e i.1.val) (Sp e))
    (htrace : G (ends e).1 '' CpBd (ends e).1 ∩ Ψ '' (G (ends e).2 '' CpBd (ends e).2) =
      ⋃ i : I, Pg e i.1.val) :
    ∃ (i : I) (K' : Set M₂) (Φ : M₂ ≃ₜ M₂),
      IsCompact K' ∧ K' ⊆ interior (Sp e) ∧ EqOn Φ id K'ᶜ ∧
      IsPLOn 3 3 Φ (interior (G (ends e).1 '' Cc (ends e).1)) ∧
      Disjoint K' (G (ends e).1 '' (Ab₀ e ∪ Ab₁ e)) ∧
      Disjoint K' (G (ends e).2 '' (Bb₀ e ∪ Bb₁ e)) ∧
      Disjoint K' (closure (G (ends e).2 '' CpBd (ends e).2 \ G (ends e).2 '' Bb e)) ∧
      Disjoint K' (Pg e i.1.val) ∧ (∀ x ∈ Pg e i.1.val, Φ =ᶠ[𝓝 x] id) ∧
      CarriesFundamentalGroupOnto (Pg e i.1.val) (Sp e) ∧
      G (ends e).1 '' CpBd (ends e).1 ∩ Φ '' (G (ends e).2 '' CpBd (ends e).2) =
        Pg e i.1.val := by
  obtain ⟨J, K', Φ, hJI, hcard, hK', hK'S, hfix', hΦ, hArim', hBrim', hout',
      hkeep', hgerm, htrace'⟩ :=
    exists_section34_singleton_carrier_family_of_current_trace hprep hpack e I Ψ hK hKS
      hfix hΨ hArim hBrim hout hkeep hcarry htrace
  obtain ⟨i, hi⟩ := Nat.card_eq_one_iff_exists.mp hcard
  refine ⟨⟨i.1, hJI i.2⟩, K', Φ, hK', hK'S, hfix', hΦ, hArim', hBrim', hout',
    hkeep' i, hgerm i, hcarry ⟨i.1, hJI i.2⟩, htrace'.trans ?_⟩
  apply Subset.antisymm
  · intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact hi j ▸ hj
  · exact subset_iUnion (fun j : J => Pg e j.1.val) i

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CarrierBandDescent.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SingleTraceMotion.lean ======
section


open Set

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

theorem exists_section34_single_trace_motion
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') :
    ∃ (k : Fin (cnt e)) (K : Set M₂) (ψ : M₂ ≃ₜ M₂),
      IsCompact K ∧ K ⊆ interior (Sp e) ∧ EqOn ψ id Kᶜ ∧
      IsPLOn 3 3 ψ (interior (G (ends e).1 '' Cc (ends e).1)) ∧
      Disjoint K (G (ends e).1 '' (Ab₀ e ∪ Ab₁ e)) ∧
      Disjoint K (G (ends e).2 '' (Bb₀ e ∪ Bb₁ e)) ∧
      Disjoint K (closure (G (ends e).2 '' CpBd (ends e).2 \ G (ends e).2 '' Bb e)) ∧
      Disjoint K (Pg e k.val) ∧
      G (ends e).1 '' CpBd (ends e).1 ∩ ψ '' (G (ends e).2 '' CpBd (ends e).2) = Pg e k.val := by
  obtain ⟨I, -, -, hcarry, K₀, Ψ, hK₀, hK₀S, hfix₀, hΨ, hArim₀, hBrim₀, hout₀,
      hkeep₀, -, htrace₀⟩ := exists_section34_essential_subfamily_motion hprep hpack e
  obtain ⟨k, K, Φ, hK, hKS, hfix, hΦ, hArim, hBrim, hout, hkeep, -, -, htrace⟩ :=
    exists_section34_single_carrier_trace_of_current_family hprep hpack e I Ψ hK₀ hK₀S
      hfix₀ hΨ hArim₀ hBrim₀ hout₀ hkeep₀ hcarry htrace₀
  exact ⟨k.1, K, Φ, hK, hKS, hfix, hΦ, hArim, hBrim, hout, hkeep, htrace⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SingleTraceMotion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DisjointSupportedMotionComposition.lean ======
section


open Function Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem homeomorph_apply_mem_iff_of_eqOn_id_compl {Y : Type*} [TopologicalSpace Y] (φ : Y ≃ₜ Y)
    {K T : Set Y} (hfix : EqOn φ id Kᶜ) (hKT : K ⊆ T) (y : Y) : φ y ∈ T ↔ y ∈ T := by
  by_cases hy : y ∈ K
  · have hφy : φ y ∈ K := by
      by_contra hnot
      have h1 : φ (φ y) = φ y := hfix hnot
      have h2 : φ y = y := φ.injective h1
      rw [h2] at hnot
      exact hnot hy
    exact ⟨fun _ => hKT hy, fun _ => hKT hφy⟩
  · rw [hfix hy, id_eq]

theorem exists_homeomorph_of_finite_disjoint_supported_isPLOn {ι M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] (s : Finset ι) (K O : ι → Set N)
    (φ : ι → N ≃ₜ N) (hdis : Pairwise (Disjoint on K)) (hfix : ∀ i ∈ s, EqOn (φ i) id (K i)ᶜ)
    (hK : ∀ i ∈ s, IsClosed (K i)) (hO : ∀ i ∈ s, IsOpen (O i)) (hKO : ∀ i ∈ s, K i ⊆ O i)
    (hφ : ∀ i ∈ s, IsPLOn 3 3 (φ i) (O i)) :
    ∃ Φ : N ≃ₜ N, (∀ i ∈ s, EqOn Φ (φ i) (K i)) ∧ EqOn Φ id (⋃ i ∈ s, K i)ᶜ ∧
      ∀ {d : ℕ} {D Bd : Set M} (f : M → N), IsPLHomeomorphInto 3 f D → IsPLCellOn d D Bd →
        IsPLHomeomorphInto 3 (Φ ∘ f) D := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Homeomorph.refl N, ?_, fun _ _ => rfl, ?_⟩
    · simp
    · intro d D Bd f hf _
      have hcomp : ⇑(Homeomorph.refl N) ∘ f = f := rfl
      rw [hcomp]
      exact hf
  | insert i s hi ih =>
    obtain ⟨Φ, hΦeq, hΦfix, hΦpl⟩ := ih
      (fun j hj => hfix j (Finset.mem_insert_of_mem hj))
      (fun j hj => hK j (Finset.mem_insert_of_mem hj))
      (fun j hj => hO j (Finset.mem_insert_of_mem hj))
      (fun j hj => hKO j (Finset.mem_insert_of_mem hj))
      (fun j hj => hφ j (Finset.mem_insert_of_mem hj))
    refine ⟨Φ.trans (φ i), ?_, ?_, ?_⟩
    · intro j hj x hx
      rcases Finset.mem_insert.mp hj with hji | hj
      · rw [hji] at hx ⊢
        have hxout : x ∉ ⋃ j ∈ s, K j := by
          intro hxU
          obtain ⟨j', hj', hxj'⟩ := mem_iUnion₂.mp hxU
          exact Set.disjoint_left.mp (hdis (show i ≠ j' from fun heq => hi (heq.symm ▸ hj')))
            hx hxj'
        change φ i (Φ x) = φ i x
        rw [hΦfix hxout, id_eq]
      · have hji : j ≠ i := fun heq => hi (heq ▸ hj)
        have hy : φ j x ∈ K j := (homeomorph_apply_mem_iff_of_eqOn_id_compl (φ j)
          (hfix j (Finset.mem_insert_of_mem hj)) Subset.rfl x).mpr hx
        change φ i (Φ x) = φ j x
        rw [hΦeq j hj hx]
        exact hfix i (Finset.mem_insert_self _ _) (Set.disjoint_left.mp (hdis hji) hy)
    · intro x hx
      have hxi : x ∉ K i := fun hxi => hx (mem_iUnion₂.mpr ⟨i, Finset.mem_insert_self _ _, hxi⟩)
      have hxs : x ∉ ⋃ j ∈ s, K j := by
        intro hxU
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxU
        exact hx (mem_iUnion₂.mpr ⟨j, Finset.mem_insert_of_mem hj, hxj⟩)
      change φ i (Φ x) = x
      rw [hΦfix hxs, id_eq, hfix i (Finset.mem_insert_self _ _) hxi, id_eq]
    · intro d D Bd f hf hD
      have h2 := (hΦpl f hf hD).postcomp_of_supported_isPLOn hD (φ i)
        (hφ i (Finset.mem_insert_self _ _)) (hO i (Finset.mem_insert_self _ _))
        (hK i (Finset.mem_insert_self _ _)) (hKO i (Finset.mem_insert_self _ _))
        (hfix i (Finset.mem_insert_self _ _))
      have hcomp : ⇑(Φ.trans (φ i)) ∘ f = ⇑(φ i) ∘ (⇑Φ ∘ f) :=
        funext fun x => Homeomorph.trans_apply Φ (φ i) (f x)
      rw [hcomp]
      exact h2

namespace SupportedHomeomorphFamily

variable {ι V Y : Type*} [TopologicalSpace Y] {tgt : ι → V} {K : ι → Set Y} {ψ : ι → Y ≃ₜ Y}
  {Ψ : V → Y ≃ₜ Y}

theorem apply_of_forall_notMem (hΨfix : ∀ v, EqOn (Ψ v) id (⋃ i, ⋃ (_ : tgt i = v), K i)ᶜ)
    {v : V} {y : Y} (hy : ∀ i, tgt i = v → y ∉ K i) : Ψ v y = y :=
  hΨfix v fun hmem => by
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hmem
    exact hy i hi hyi

theorem apply_of_mem_support (hΨeq : ∀ i, EqOn (Ψ (tgt i)) (ψ i) (K i)) {i : ι} {v : V}
    (hi : tgt i = v) {y : Y} (hy : y ∈ K i) : Ψ v y = ψ i y := by
  subst hi
  exact hΨeq i hy

theorem apply_of_forall_notMem_other (hfix : ∀ i, EqOn (ψ i) id (K i)ᶜ)
    (hΨeq : ∀ i, EqOn (Ψ (tgt i)) (ψ i) (K i))
    (hΨfix : ∀ v, EqOn (Ψ v) id (⋃ i, ⋃ (_ : tgt i = v), K i)ᶜ) {i : ι} {y : Y}
    (hy : ∀ j, tgt j = tgt i → j ≠ i → y ∉ K j) : Ψ (tgt i) y = ψ i y := by
  by_cases hyi : y ∈ K i
  · exact hΨeq i hyi
  · rw [apply_of_forall_notMem hΨfix, hfix i hyi, id_eq]
    intro j hj
    by_cases hji : j = i
    · rw [hji]
      exact hyi
    · exact hy j hj hji

theorem apply_mem_iff (hfix : ∀ i, EqOn (ψ i) id (K i)ᶜ)
    (hΨeq : ∀ i, EqOn (Ψ (tgt i)) (ψ i) (K i))
    (hΨfix : ∀ v, EqOn (Ψ v) id (⋃ i, ⋃ (_ : tgt i = v), K i)ᶜ) {v : V} {T : Set Y}
    (hT : ∀ i, tgt i = v → K i ⊆ T ∨ Disjoint (K i) T) (y : Y) : Ψ v y ∈ T ↔ y ∈ T := by
  by_cases hy : ∃ i, tgt i = v ∧ y ∈ K i
  · obtain ⟨i, hi, hyi⟩ := hy
    rw [apply_of_mem_support hΨeq hi hyi]
    have hmem : ψ i y ∈ K i :=
      (homeomorph_apply_mem_iff_of_eqOn_id_compl (ψ i) (hfix i) Subset.rfl y).mpr hyi
    rcases hT i hi with hsub | hdisj
    · exact ⟨fun _ => hsub hyi, fun _ => hsub hmem⟩
    · exact ⟨fun h => (Set.disjoint_left.mp hdisj hmem h).elim,
        fun h => (Set.disjoint_left.mp hdisj hyi h).elim⟩
  · rw [apply_of_forall_notMem hΨfix fun i hi hyi => hy ⟨i, hi, hyi⟩]

theorem image_inter_eq (hfix : ∀ i, EqOn (ψ i) id (K i)ᶜ)
    (hΨeq : ∀ i, EqOn (Ψ (tgt i)) (ψ i) (K i))
    (hΨfix : ∀ v, EqOn (Ψ v) id (⋃ i, ⋃ (_ : tgt i = v), K i)ᶜ) {v : V} {T : Set Y}
    (hT : ∀ i, tgt i = v → Disjoint (K i) T) (A : Set Y) : Ψ v '' A ∩ T = A ∩ T := by
  ext y
  constructor
  · rintro ⟨⟨x, hxA, rfl⟩, hyT⟩
    have hx : ∀ i, tgt i = v → x ∉ K i := by
      intro i hi hxi
      have hmem : Ψ v x ∈ K i := by
        rw [apply_of_mem_support hΨeq hi hxi]
        exact (homeomorph_apply_mem_iff_of_eqOn_id_compl (ψ i) (hfix i) Subset.rfl x).mpr hxi
      exact Set.disjoint_left.mp (hT i hi) hmem hyT
    rw [apply_of_forall_notMem hΨfix hx] at hyT ⊢
    exact ⟨hxA, hyT⟩
  · rintro ⟨hyA, hyT⟩
    have hy : ∀ i, tgt i = v → y ∉ K i := fun i hi hyi => Set.disjoint_left.mp (hT i hi) hyi hyT
    exact ⟨⟨y, hyA, apply_of_forall_notMem hΨfix hy⟩, hyT⟩

theorem image_inter_eq_image_inter (hfix : ∀ i, EqOn (ψ i) id (K i)ᶜ)
    (hdis : ∀ i j, i ≠ j → Disjoint (K i) (K j)) (hΨeq : ∀ i, EqOn (Ψ (tgt i)) (ψ i) (K i))
    (hΨfix : ∀ v, EqOn (Ψ v) id (⋃ i, ⋃ (_ : tgt i = v), K i)ᶜ) {i : ι} {T : Set Y}
    (hT : ∀ j, tgt j = tgt i → j ≠ i → Disjoint (K j) T) (A : Set Y) :
    Ψ (tgt i) '' A ∩ T = ψ i '' A ∩ T := by
  ext y
  constructor
  · rintro ⟨⟨x, hxA, rfl⟩, hyT⟩
    have hx : ∀ j, tgt j = tgt i → j ≠ i → x ∉ K j := by
      intro j hj hji hxj
      have hmem : Ψ (tgt i) x ∈ K j := by
        rw [apply_of_mem_support hΨeq hj hxj]
        exact (homeomorph_apply_mem_iff_of_eqOn_id_compl (ψ j) (hfix j) Subset.rfl x).mpr hxj
      exact Set.disjoint_left.mp (hT j hj hji) hmem hyT
    rw [apply_of_forall_notMem_other hfix hΨeq hΨfix hx] at hyT ⊢
    exact ⟨⟨x, hxA, rfl⟩, hyT⟩
  · rintro ⟨⟨x, hxA, rfl⟩, hyT⟩
    have hx : ∀ j, tgt j = tgt i → j ≠ i → x ∉ K j := by
      intro j hj hji hxj
      have hxi : x ∉ K i := fun hxi => Set.disjoint_left.mp (hdis j i hji) hxj hxi
      have hmem : ψ i x ∈ K j := by
        rw [hfix i hxi, id_eq]
        exact hxj
      exact Set.disjoint_left.mp (hT j hj hji) hmem hyT
    exact ⟨⟨x, hxA, apply_of_forall_notMem_other hfix hΨeq hΨfix hx⟩, hyT⟩

theorem image_subset_union (hfix : ∀ i, EqOn (ψ i) id (K i)ᶜ)
    (hΨeq : ∀ i, EqOn (Ψ (tgt i)) (ψ i) (K i))
    (hΨfix : ∀ v, EqOn (Ψ v) id (⋃ i, ⋃ (_ : tgt i = v), K i)ᶜ) (v : V) (A : Set Y) :
    Ψ v '' A ⊆ A ∪ ⋃ i, ⋃ (_ : tgt i = v), K i := by
  rintro _ ⟨x, hxA, rfl⟩
  by_cases hx : ∃ i, tgt i = v ∧ x ∈ K i
  · obtain ⟨i, hi, hxi⟩ := hx
    rw [apply_of_mem_support hΨeq hi hxi]
    exact Or.inr (mem_iUnion₂.mpr ⟨i, hi,
      (homeomorph_apply_mem_iff_of_eqOn_id_compl (ψ i) (hfix i) Subset.rfl x).mpr hxi⟩)
  · rw [apply_of_forall_notMem hΨfix fun i hi hxi => hx ⟨i, hi, hxi⟩]
    exact Or.inl hxA

end SupportedHomeomorphFamily

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DisjointSupportedMotionComposition.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ConfinedTubeCircleRemoval.lean ======
section


open Function Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section Edges

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}

theorem section34_edge_eq_of_ends_eq
    (hends : ∀ e, (e.1 : Set Ea) = ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea))
    {e d : Section34EdgeIndex 𝒦 𝒦'} (h₁ : (ends e).1 = (ends d).1)
    (h₂ : (ends e).2 = (ends d).2) : e = d := by
  apply Subtype.ext
  apply Finset.coe_injective
  rw [hends e, hends d, h₁, h₂]

theorem section34_edge_eq_of_ends_swap
    (hends : ∀ e, (e.1 : Set Ea) = ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea))
    {e d : Section34EdgeIndex 𝒦 𝒦'} (h₁ : (ends e).1 = (ends d).2)
    (h₂ : (ends e).2 = (ends d).1) : e = d := by
  apply Subtype.ext
  apply Finset.coe_injective
  rw [hends e, hends d, h₁, h₂, union_comm]

variable {M₂ : Type u} [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]

theorem exists_section34_vertex_supported_motions
    (hends : ∀ e, (e.1 : Set Ea) = ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea))
    (K O : Section34EdgeIndex 𝒦 𝒦' → Set M₂) (ψ : Section34EdgeIndex 𝒦 𝒦' → M₂ ≃ₜ M₂)
    (hdis : Pairwise (Disjoint on K)) (hfix : ∀ e, EqOn (ψ e) id (K e)ᶜ)
    (hK : ∀ e, IsClosed (K e)) (hO : ∀ e, IsOpen (O e)) (hKO : ∀ e, K e ⊆ O e)
    (hψ : ∀ e, IsPLOn 3 3 (ψ e) (O e)) :
    ∃ Ψ : Section34VertexIndex 𝒦 𝒦' → M₂ ≃ₜ M₂,
      (∀ e, EqOn (Ψ (ends e).2) (ψ e) (K e)) ∧
      (∀ w, EqOn (Ψ w) id (⋃ e, ⋃ (_ : (ends e).2 = w), K e)ᶜ) ∧
      ∀ w, ∀ {d : ℕ} {D Bd : Set M₁} (f : M₁ → M₂), IsPLHomeomorphInto 3 f D →
        IsPLCellOn d D Bd → IsPLHomeomorphInto 3 (Ψ w ∘ f) D := by
  classical
  have hfinite (w : Section34VertexIndex 𝒦 𝒦') :
      {e : Section34EdgeIndex 𝒦 𝒦' | (ends e).2 = w}.Finite := by
    have hi : {e : Section34EdgeIndex 𝒦 𝒦' | w = (ends e).1 ∨ w = (ends e).2}.Finite :=
      Set.finite_coe_iff.mp (section34_incident_edges_finite hends w)
    exact hi.subset fun _ he => Or.inr he.symm
  have hw (w : Section34VertexIndex 𝒦 𝒦') :=
    exists_homeomorph_of_finite_disjoint_supported_isPLOn (M := M₁) (hfinite w).toFinset K O ψ
      hdis (fun e _ => hfix e) (fun e _ => hK e) (fun e _ => hO e) (fun e _ => hKO e)
      (fun e _ => hψ e)
  choose Ψ hΨeq hΨfix hΨpl using hw
  refine ⟨Ψ, fun e => hΨeq _ e ((hfinite _).mem_toFinset.mpr (by simp)), fun w => ?_, hΨpl⟩
  intro y hy
  refine hΨfix w ?_
  intro hmem
  obtain ⟨e, he, hye⟩ := mem_iUnion₂.mp hmem
  exact hy (mem_iUnion₂.mpr ⟨e, (hfinite w).mem_toFinset.mp he, hye⟩)

end Edges

section Removal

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

theorem section34ConfinedTubePiercingConditions_of_single_trace_motions
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (k : ∀ e, Fin (cnt e)) (K : Section34EdgeIndex 𝒦 𝒦' → Set M₂)
    (ψ : Section34EdgeIndex 𝒦 𝒦' → M₂ ≃ₜ M₂)
    (hK : ∀ e, IsCompact (K e)) (hKS : ∀ e, K e ⊆ interior (Sp e))
    (hfix : ∀ e, EqOn (ψ e) id (K e)ᶜ)
    (hψ : ∀ e, IsPLOn 3 3 (ψ e) (interior (G (ends e).1 '' Cc (ends e).1)))
    (hrimA : ∀ e, Disjoint (K e) (G (ends e).1 '' (Ab₀ e ∪ Ab₁ e)))
    (hrimB : ∀ e, Disjoint (K e) (G (ends e).2 '' (Bb₀ e ∪ Bb₁ e)))
    (hkeep : ∀ e, Disjoint (K e) (Pg e (k e).val))
    (hcancel : ∀ e, G (ends e).1 '' CpBd (ends e).1 ∩
      ψ e '' (G (ends e).2 '' CpBd (ends e).2) = Pg e (k e).val)
    (Ψ : Section34VertexIndex 𝒦 𝒦' → M₂ ≃ₜ M₂)
    (hΨeq : ∀ e, EqOn (Ψ (ends e).2) (ψ e) (K e))
    (hΨfix : ∀ w, EqOn (Ψ w) id (⋃ e, ⋃ (_ : (ends e).2 = w), K e)ᶜ)
    (hΨpl : ∀ w, IsPLHomeomorphInto 3 (Ψ w ∘ G w) (Cc w))
    (G' : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂) (hG' : ∀ w, G' w = Ψ w ∘ G w)
    (cnt' : Section34EdgeIndex 𝒦 𝒦' → ℕ) (hcnt' : ∀ e, cnt' e = 1)
    (Pg' : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂) (hPg' : ∀ e i, Pg' e i = Pg e (k e).val) :
    Section34ConfinedTubePiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
        Bb₁ Sp Tp cnt' Pg' G' ∧
      (∀ w, EqOn (G' w) (G w) {x ∈ Cc w | ∀ e, G w x ∉ interior (Sp e)}) ∧
      ∀ w, EqOn (G' w) (G w) (simplexBody 𝒦' w.1) := by
  classical
  obtain ⟨-, -, hsub, -, hCp, -, -, -, hends, -, -, htor, hSnCc, -, hAa, hBbP, -⟩ := id hprep
  obtain ⟨-, hQ, hSn, htube, hlf, hdisj, hmeet, hside, hBbSp, hgraph, hGp, hmark, hbd, hsep,
    -, -, -, -, -, -, hlens, hbodysep⟩ := id hpack
  have hends' : ∀ e, (e.1 : Set Ea) = ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea) :=
    fun e => (hends e).2.1
  have hne : ∀ e, (ends e).1 ≠ (ends e).2 := fun e => (hends e).1
  have hKSp : ∀ e, K e ⊆ Sp e := fun e => (hKS e).trans interior_subset
  have hKdisjSp : ∀ d e, d ≠ e → Disjoint (K d) (Sp e) :=
    fun d e hde => (hdisj d e hde).mono_left (hKSp d)
  have hKK : ∀ d e, d ≠ e → Disjoint (K d) (K e) :=
    fun d e hde => (hKdisjSp d e hde).mono_right (hKSp e)
  have hCpCc : ∀ w, Cp w ⊆ Cc w := fun w => (hsub w).2.1
  have hTnSn : ∀ e, Tn e ⊆ Sn e := fun e => (htor e).1.trans interior_subset
  have hTpSp : ∀ e, Tp e ⊆ Sp e := by
    intro e
    rw [(htube e).1, (htube e).2]
    exact image_mono (hTnSn e)
  have hAaTn : ∀ e, Aa e ⊆ Tn e := fun e => (hAa e).1 ▸ inter_subset_right
  have hAaSp : ∀ e, G (ends e).1 '' Aa e ⊆ Sp e := by
    intro e
    rw [(htube e).1]
    exact image_mono ((hAaTn e).trans (hTnSn e))
  have hBbSp' : ∀ e, G (ends e).2 '' Bb e ⊆ Sp e := fun e => (hBbSp e).1.trans interior_subset
  have hAaBd : ∀ e, Aa e ⊆ CpBd (ends e).1 := fun e => (hAa e).1 ▸ inter_subset_left
  have hAaCp : ∀ e, Aa e ⊆ Cp (ends e).1 := fun e => (hAaBd e).trans (hCp _).boundary_subset
  have hBbCp : ∀ e, Bb e ⊆ Cp (ends e).2 := fun e => (hBbP e).1.trans (hCp _).boundary_subset
  have hSpQ : ∀ e, Sp e ⊆ Q (ends e).1 ∩ Q (ends e).2 := by
    intro e
    rw [(htube e).1]
    exact subset_inter ((image_mono (hSnCc e _ (Or.inl rfl))).trans (hQ _)) (hSn e).2
  have hincFin : ∀ w, {d : Section34EdgeIndex 𝒦 𝒦' | (ends d).2 = w}.Finite := by
    intro w
    have hi : {d : Section34EdgeIndex 𝒦 𝒦' | w = (ends d).1 ∨ w = (ends d).2}.Finite :=
      Set.finite_coe_iff.mp (section34_incident_edges_finite hends' w)
    exact hi.subset fun _ hd => Or.inr hd.symm
  have hnotEnd₂ : ∀ e d, (ends d).2 = (ends e).1 →
      (ends e).2 ≠ (ends d).1 ∧ (ends e).2 ≠ (ends d).2 := by
    intro e d hd
    have hde : d ≠ e := fun h => by
      subst h
      exact hne _ hd.symm
    exact ⟨fun h => hde (section34_edge_eq_of_ends_swap hends' hd.symm h).symm,
      fun h => hne e (h.trans hd).symm⟩
  have hnotEnd₁ : ∀ e d, (ends d).2 = (ends e).2 → d ≠ e →
      (ends e).1 ≠ (ends d).1 ∧ (ends e).1 ≠ (ends d).2 := by
    intro e d hd hde
    exact ⟨fun h => hde (section34_edge_eq_of_ends_eq hends' h hd.symm).symm,
      fun h => hne e (h.trans hd)⟩
  have hΨid : ∀ w y, (∀ d, (ends d).2 = w → y ∉ K d) → Ψ w y = y :=
    fun w y hy => SupportedHomeomorphFamily.apply_of_forall_notMem
      (tgt := fun e => (ends e).2) hΨfix hy
  have hΨK : ∀ w d y, (ends d).2 = w → y ∈ K d → Ψ w y = ψ d y :=
    fun w d y hd hy => SupportedHomeomorphFamily.apply_of_mem_support
      (tgt := fun e => (ends e).2) hΨeq hd hy
  have hΨψ : ∀ e y, (∀ d, (ends d).2 = (ends e).2 → d ≠ e → y ∉ K d) →
      Ψ (ends e).2 y = ψ e y :=
    fun e y hy => SupportedHomeomorphFamily.apply_of_forall_notMem_other
      (tgt := fun e => (ends e).2) hfix hΨeq hΨfix hy
  have hΨmem : ∀ w (T : Set M₂), (∀ d, (ends d).2 = w → K d ⊆ T ∨ Disjoint (K d) T) →
      ∀ y, Ψ w y ∈ T ↔ y ∈ T :=
    fun w T hT y => SupportedHomeomorphFamily.apply_mem_iff (tgt := fun e => (ends e).2) hfix
      hΨeq hΨfix hT y
  have hΨinter₁ : ∀ w (T A : Set M₂), (∀ d, (ends d).2 = w → Disjoint (K d) T) →
      Ψ w '' A ∩ T = A ∩ T :=
    fun w T A hT => SupportedHomeomorphFamily.image_inter_eq (tgt := fun e => (ends e).2) hfix
      hΨeq hΨfix hT A
  have hΨinter₂ : ∀ e (T A : Set M₂),
      (∀ d, (ends d).2 = (ends e).2 → d ≠ e → Disjoint (K d) T) →
      Ψ (ends e).2 '' A ∩ T = ψ e '' A ∩ T :=
    fun e T A hT => SupportedHomeomorphFamily.image_inter_eq_image_inter
      (tgt := fun e => (ends e).2) hfix hKK hΨeq hΨfix hT A
  have hΨsub : ∀ w (A : Set M₂), Ψ w '' A ⊆ A ∪ ⋃ d, ⋃ (_ : (ends d).2 = w), K d :=
    fun w A => SupportedHomeomorphFamily.image_subset_union (tgt := fun e => (ends e).2) hfix
      hΨeq hΨfix w A
  have hfixSp : ∀ e w, w ≠ (ends e).2 → ∀ y ∈ Sp e, Ψ w y = y :=
    fun e w hw y hy => hΨid w y fun d hd hyd =>
      disjoint_left.mp (hKdisjSp d e fun h => hw (by subst h; exact hd.symm)) hyd hy
  have hmoveSp : ∀ e, ∀ y ∈ Sp e, Ψ (ends e).2 y = ψ e y :=
    fun e y hy => hΨψ e y fun d _ hde hyd => disjoint_left.mp (hKdisjSp d e hde) hyd hy
  have hAfix : ∀ e (X : Set M₂), X ⊆ Sp e → Ψ (ends e).1 '' X = X := by
    intro e X hX
    have hEq : EqOn (Ψ (ends e).1) id X := fun y hy => hfixSp e _ (hne e) y (hX hy)
    rw [hEq.image_eq, image_id]
  have hBmove : ∀ e (X : Set M₂), X ⊆ Sp e → Ψ (ends e).2 '' X = ψ e '' X := by
    intro e X hX
    have hEq : EqOn (Ψ (ends e).2) (ψ e) X := fun y hy => hmoveSp e y (hX hy)
    exact hEq.image_eq
  have hψSp : ∀ e y, ψ e y ∈ Sp e ↔ y ∈ Sp e :=
    fun e y => homeomorph_apply_mem_iff_of_eqOn_id_compl (ψ e) (hfix e) (hKSp e) y
  have hlensA : ∀ e (X : Set M₂), X ⊆ Sp e →
      X ∩ Ψ (ends e).1 '' (G (ends e).1 '' Cp (ends e).1) =
        X ∩ G (ends e).1 '' Cp (ends e).1 := by
    intro e X hX
    have hI := hΨinter₁ (ends e).1 (Sp e) (G (ends e).1 '' Cp (ends e).1)
      fun d hd => hKdisjSp d e fun h => hne e (by subst h; exact hd.symm)
    ext y
    constructor
    · rintro ⟨hy1, hy2⟩
      exact ⟨hy1, (hI.subset ⟨hy2, hX hy1⟩).1⟩
    · rintro ⟨hy1, hy2⟩
      exact ⟨hy1, (hI.symm.subset ⟨hy2, hX hy1⟩).1⟩
  have hlensA' : ∀ e (X : Set M₂), X ⊆ Sp e →
      X \ Ψ (ends e).1 '' (G (ends e).1 '' Cp (ends e).1) =
        X \ G (ends e).1 '' Cp (ends e).1 := by
    intro e X hX
    have hI := hΨinter₁ (ends e).1 (Sp e) (G (ends e).1 '' Cp (ends e).1)
      fun d hd => hKdisjSp d e fun h => hne e (by subst h; exact hd.symm)
    ext y
    constructor
    · rintro ⟨hy1, hy2⟩
      exact ⟨hy1, fun hy => hy2 (hI.symm.subset ⟨hy, hX hy1⟩).1⟩
    · rintro ⟨hy1, hy2⟩
      exact ⟨hy1, fun hy => hy2 (hI.subset ⟨hy, hX hy1⟩).1⟩
  have hout := fun e => section34_single_trace_carrier_motion_conditions hprep hpack e (k e)
    (ψ e) (hK e) (hKS e) (hfix e) (hψ e) (hrimA e) (hrimB e) (hkeep e) (hcancel e)
  have hsphereInter : ∀ e, Ψ (ends e).1 '' (G (ends e).1 '' CpBd (ends e).1) ∩
      Ψ (ends e).2 '' (G (ends e).2 '' CpBd (ends e).2) =
      G (ends e).1 '' CpBd (ends e).1 ∩ ψ e '' (G (ends e).2 '' CpBd (ends e).2) := by
    intro e
    apply Subset.antisymm
    · rintro y ⟨⟨u, hu, rfl⟩, ⟨v, hv, hvy⟩⟩
      by_cases hu' : ∃ d, (ends d).2 = (ends e).1 ∧ u ∈ K d
      · obtain ⟨d, hd, hud⟩ := hu'
        exfalso
        have hyd : Ψ (ends e).1 u ∈ K d := by
          rw [hΨK _ d u hd hud]
          exact (homeomorph_apply_mem_iff_of_eqOn_id_compl (ψ d) (hfix d) Subset.rfl u).mpr hud
        have hvSp : v ∈ Sp d := by
          have hyv : Ψ (ends e).2 v ∈ Sp d := by
            rw [hvy]
            exact hKSp d hyd
          exact (hΨmem (ends e).2 (Sp d) (fun d' hd' => Or.inr
            (hKdisjSp d' d fun h => by
              subst h
              exact hne e (hd.symm.trans hd'))) v).mp hyv
        exact disjoint_left.mp (hbd d (ends e).2 (hnotEnd₂ e d hd).1 (hnotEnd₂ e d hd).2) hvSp hv
      · have hΨu : Ψ (ends e).1 u = u := hΨid _ u fun d hd hud => hu' ⟨d, hd, hud⟩
        rw [hΨu] at hvy ⊢
        by_cases hv' : ∃ d, (ends d).2 = (ends e).2 ∧ d ≠ e ∧ v ∈ K d
        · obtain ⟨d, hd, hde, hvd⟩ := hv'
          exfalso
          have hud : u ∈ K d := by
            rw [← hvy, hΨK _ d v hd hvd]
            exact (homeomorph_apply_mem_iff_of_eqOn_id_compl (ψ d) (hfix d) Subset.rfl v).mpr hvd
          exact disjoint_left.mp (hbd d (ends e).1 (hnotEnd₁ e d hd hde).1
            (hnotEnd₁ e d hd hde).2) (hKSp d hud) hu
        · rw [hΨψ e v fun d hd hde hvd => hv' ⟨d, hd, hde, hvd⟩] at hvy
          exact ⟨hu, ⟨v, hv, hvy⟩⟩
    · rintro y ⟨hy, ⟨v, hv, rfl⟩⟩
      have hySp : ψ e v ∈ Sp e :=
        hTpSp e (interior_subset ((hout e).1 ⟨hy, ⟨v, hv, rfl⟩⟩).2)
      have hvSp : v ∈ Sp e := (hψSp e v).mp hySp
      exact ⟨⟨ψ e v, hy, hfixSp e _ (hne e) _ hySp⟩, ⟨v, hv, hmoveSp e v hvSp⟩⟩
  have hmarkerFix : ∀ w, Ψ w '' (G w '' simplexBody 𝒦' w.1) = G w '' simplexBody 𝒦' w.1 := by
    intro w
    have hEq : EqOn (Ψ w) id (G w '' simplexBody 𝒦' w.1) := fun y hy =>
      hΨid w y fun d _ hyd => disjoint_left.mp (hmark w d) hy (hKSp d hyd)
    rw [hEq.image_eq, image_id]
  have htraceNonempty : ∀ d, (G (ends d).1 '' Aa d ∩ G (ends d).2 '' Bb d).Nonempty :=
    fun d => section34_piercing_trace_nonempty_of_sides hprep hGp d
      (fun _ hx => image_mono sdiff_subset (hmeet d hx).1.2)
      ⟨fun _ hx => interior_subset ((hside d).1 hx), (hside d).2⟩
  refine ⟨⟨fun w => ?_, fun w => ?_, hSpQ, fun e => ?_, hlf, hdisj, fun e => ?_, fun e => ?_,
    fun e => ?_, hgraph, fun w => ?_, fun w e => ?_, fun e w hw₁ hw₂ => ?_, fun w w' hww => ?_,
    fun e => ?_, fun e => ?_, fun e => ?_, fun e i _ => ?_, fun e i hi j hj hij => ?_,
    fun e => ?_, fun e d hed => ?_, fun w w' hww => ?_⟩, fun w x hx => ?_, fun w x hx => ?_⟩
  · rw [hG' w]
    exact hΨpl w
  · rw [hG' w, image_comp]
    rintro _ ⟨y, hy, rfl⟩
    by_cases hyK : ∃ d, (ends d).2 = w ∧ y ∈ K d
    · obtain ⟨d, hd, hyd⟩ := hyK
      rw [hΨK w d y hd hyd]
      have hQd : Sp d ⊆ Q (ends d).2 := (hSpQ d).trans inter_subset_right
      rw [hd] at hQd
      exact hQd (hKSp d
        ((homeomorph_apply_mem_iff_of_eqOn_id_compl (ψ d) (hfix d) Subset.rfl y).mpr hyd))
    · rw [hΨid w y fun d hd hyd => hyK ⟨d, hd, hyd⟩]
      exact hQ w hy
  · simp only [hG', image_comp]
    rw [hAfix e _ (htube e).1.ge, hAfix e _ ((htube e).2.ge.trans (hTpSp e))]
    exact htube e
  · simp only [hG', image_comp]
    rw [hsphereInter e, hAfix e _ ((image_mono sdiff_subset).trans (hAaSp e)),
      hBmove e _ ((image_mono sdiff_subset).trans (hBbSp' e))]
    exact (hout e).1
  · simp only [hG', image_comp]
    rw [hAfix e _ ((image_mono (hAa e).2.first_subset).trans (hAaSp e)),
      hAfix e _ ((image_mono (hAa e).2.second_subset).trans (hAaSp e))]
    obtain ⟨hside1, hside2⟩ := (hout e).2.1
    have hfinite : {d : Section34EdgeIndex 𝒦 𝒦' | (ends d).2 = (ends e).2 ∧ d ≠ e}.Finite :=
      (hincFin (ends e).2).subset fun _ hd => hd.1
    have hclosed : IsClosed (⋃ d ∈ {d : Section34EdgeIndex 𝒦 𝒦' | (ends d).2 = (ends e).2 ∧
        d ≠ e}, K d) :=
      hfinite.isClosed_biUnion fun d _ => (hK d).isClosed
    have hinter := hΨinter₂ e (⋃ d ∈ {d : Section34EdgeIndex 𝒦 𝒦' | (ends d).2 = (ends e).2 ∧
        d ≠ e}, K d)ᶜ (G (ends e).2 '' Cp (ends e).2) fun d hd hde =>
      disjoint_left.mpr fun y hyK hyV => hyV (subset_biUnion_of_mem (u := K) (show d ∈ {d |
        (ends d).2 = (ends e).2 ∧ d ≠ e} from ⟨hd, hde⟩) hyK)
    have hSpV : Sp e ⊆ (⋃ d ∈ {d : Section34EdgeIndex 𝒦 𝒦' | (ends d).2 = (ends e).2 ∧
        d ≠ e}, K d)ᶜ := by
      intro y hy hyK
      obtain ⟨d, ⟨-, hde⟩, hyd⟩ := mem_iUnion₂.mp hyK
      exact disjoint_left.mp (hKdisjSp d e hde) hyd hy
    constructor
    · intro y hy
      have hyV := hSpV (hAaSp e (image_mono (hAa e).2.first_subset hy))
      rw [mem_interior_iff_mem_nhds]
      refine Filter.mem_of_superset (Filter.inter_mem (mem_interior_iff_mem_nhds.mp (hside1 hy))
        (hclosed.isOpen_compl.mem_nhds hyV)) ?_
      rw [← hinter]
      exact inter_subset_left
    · refine disjoint_left.mpr fun y hy hy' => ?_
      have hyV := hSpV (hAaSp e (image_mono (hAa e).2.second_subset hy))
      have hmem : y ∈ Ψ (ends e).2 '' (G (ends e).2 '' Cp (ends e).2) ∩ (⋃ d ∈ {d :
          Section34EdgeIndex 𝒦 𝒦' | (ends d).2 = (ends e).2 ∧ d ≠ e}, K d)ᶜ := ⟨hy', hyV⟩
      rw [hinter] at hmem
      exact disjoint_left.mp hside2 hy hmem.1
  · simp only [hG', image_comp]
    rw [hBmove e _ (hBbSp' e), hBmove e _ ((image_mono (union_subset (hBbP e).2.first_subset
      (hBbP e).2.second_subset)).trans (hBbSp' e))]
    exact (hout e).2.2.1
  · rw [hG' w]
    exact (hΨpl w).mono_of_isPLCellOn (hCp w) (hCpCc w)
  · rw [hG' w, image_comp, hmarkerFix w]
    exact hmark w e
  · rw [hG' w, image_comp, disjoint_iff_inter_eq_empty, inter_comm,
      hΨinter₁ w (Sp e) _ fun d hd => hKdisjSp d e fun h => hw₂ (by subst h; exact hd.symm),
      inter_comm,
      ← disjoint_iff_inter_eq_empty]
    exact hbd e w hw₁ hw₂
  · rw [hG' w, hG' w', image_comp, image_comp]
    by_cases hww' : w = w'
    · subst hww'
      have hempty : Cp w = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx => disjoint_left.mp hww hx hx
      simp only [hempty, image_empty]
      exact Set.empty_disjoint _
    · have hnoedge : ∀ d, ¬ ((w = (ends d).1 ∧ w' = (ends d).2) ∨
          (w = (ends d).2 ∧ w' = (ends d).1)) := by
        rintro d (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · obtain ⟨y, hy⟩ := htraceNonempty d
          exact disjoint_left.mp (hsep _ _ hww) (image_mono (hAaCp d) hy.1)
            (image_mono (hBbCp d) hy.2)
        · obtain ⟨y, hy⟩ := htraceNonempty d
          exact disjoint_left.mp (hsep _ _ hww) (image_mono (hBbCp d) hy.2)
            (image_mono (hAaCp d) hy.1)
      refine disjoint_of_subset (hΨsub w _) (hΨsub w' _) (disjoint_left.mpr ?_)
      rintro y (hy | hy) (hy' | hy')
      · exact disjoint_left.mp (hsep w w' hww) hy hy'
      · obtain ⟨d', hd', hyd'⟩ := mem_iUnion₂.mp hy'
        have h1 : w ≠ (ends d').1 := fun h => hnoedge d' (Or.inl ⟨h, hd'.symm⟩)
        have h2 : w ≠ (ends d').2 := fun h => hww' (h.trans hd')
        exact disjoint_left.mp (section34_support_disjoint_other_cell hprep hpack d' w h1 h2)
          (hKSp d' hyd') hy
      · obtain ⟨d, hd, hyd⟩ := mem_iUnion₂.mp hy
        have h1 : w' ≠ (ends d).1 := fun h => hnoedge d (Or.inr ⟨hd.symm, h⟩)
        have h2 : w' ≠ (ends d).2 := fun h => hww' (hd.symm.trans h.symm)
        exact disjoint_left.mp (section34_support_disjoint_other_cell hprep hpack d w' h1 h2)
          (hKSp d hyd) hy'
      · obtain ⟨d, hd, hyd⟩ := mem_iUnion₂.mp hy
        obtain ⟨d', hd', hyd'⟩ := mem_iUnion₂.mp hy'
        have hdd : d ≠ d' := fun h => by
          subst h
          exact hww' (hd.symm.trans hd')
        exact disjoint_left.mp (hKK d d' hdd) hyd hyd'
  · simp only [hG', image_comp]
    rw [hBmove e _ (hBbSp' e), hlensA e (ψ e '' (G (ends e).2 '' Bb e)) (by
      rintro _ ⟨y, hy, rfl⟩
      exact (hψSp e y).mpr (hBbSp' e hy))]
    exact (hout e).2.2.2.1
  · simp only [hG', image_comp]
    rw [hBmove e _ (hBbSp' e), hlensA' e (ψ e '' (G (ends e).2 '' Bb e)) (by
      rintro _ ⟨y, hy, rfl⟩
      exact (hψSp e y).mpr (hBbSp' e hy))]
    exact (hout e).2.2.2.2.1
  · refine ⟨by rw [hcnt' e]; exact Nat.one_pos, ?_⟩
    rw [hG' (ends e).1, hG' (ends e).2, image_comp, image_comp, hAfix e _ (hAaSp e),
      hBmove e _ (hBbSp' e), (hout e).2.2.2.2.2.1]
    ext y
    simp only [mem_iUnion, exists_prop, hPg', hcnt']
    exact ⟨fun hy => ⟨0, Nat.one_pos, hy⟩, fun ⟨_, _, hy⟩ => hy⟩
  · rw [hPg' e i, hG' (ends e).1, hG' (ends e).2, image_comp, image_comp,
      hAfix e _ ((image_mono sdiff_subset).trans (hAaSp e)),
      hBmove e _ ((image_mono sdiff_subset).trans (hBbSp' e))]
    refine ⟨(hout e).2.2.2.2.2.2.1, fun y hy => ?_⟩
    have hy' : y ∈ G (ends e).1 '' CpBd (ends e).1 ∩ ψ e '' (G (ends e).2 '' CpBd (ends e).2) := by
      rw [hcancel e]
      exact hy
    exact ((hout e).1 hy').1
  · rw [hcnt'] at hi hj
    exact absurd (by omega : i = j) hij
  · simp only [hG', image_comp]
    rw [hAfix e _ (hAaSp e), hBmove e _ (hBbSp' e)]
    exact (hout e).2.2.2.2.2.2.2
  · simp only [hG', image_comp]
    have hL : ∀ e, Ψ (ends e).1 '' (G (ends e).1 '' Cp (ends e).1) ∩
        Ψ (ends e).2 '' (G (ends e).2 '' Cp (ends e).2) ⊆
        (G (ends e).1 '' Cp (ends e).1 ∩ G (ends e).2 '' Cp (ends e).2) ∪ Sp e := by
      intro e y hy
      rcases hΨsub (ends e).1 _ hy.1 with hy1 | hy1 <;>
        rcases hΨsub (ends e).2 _ hy.2 with hy2 | hy2
      · exact Or.inl ⟨hy1, hy2⟩
      · obtain ⟨d', hd', hyd'⟩ := mem_iUnion₂.mp hy2
        rcases eq_or_ne d' e with hde | hde
        · subst hde
          exact Or.inr (hKSp _ hyd')
        · exact (disjoint_left.mp (section34_support_disjoint_other_cell hprep hpack d'
            (ends e).1 (hnotEnd₁ e d' hd' hde).1 (hnotEnd₁ e d' hd' hde).2) (hKSp d' hyd')
            hy1).elim
      · obtain ⟨d', hd', hyd'⟩ := mem_iUnion₂.mp hy1
        exact (disjoint_left.mp (section34_support_disjoint_other_cell hprep hpack d'
          (ends e).2 (hnotEnd₂ e d' hd').1 (hnotEnd₂ e d' hd').2) (hKSp d' hyd') hy2).elim
      · obtain ⟨d₁, hd₁, hyd₁⟩ := mem_iUnion₂.mp hy1
        obtain ⟨d₂, hd₂, hyd₂⟩ := mem_iUnion₂.mp hy2
        have h12 : d₁ ≠ d₂ := fun h => by
          subst h
          exact hne e (hd₁.symm.trans hd₂)
        exact (disjoint_left.mp (hKK d₁ d₂ h12) hyd₁ hyd₂).elim
    refine disjoint_of_subset (hL e) (hL d) ?_
    rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    exact ⟨⟨hlens e d hed, (section34_support_disjoint_other_lens hprep hpack d e hed.symm).symm⟩,
      ⟨section34_support_disjoint_other_lens hprep hpack e d hed, hdisj e d hed⟩⟩
  · rw [hG' w', image_comp]
    refine Disjoint.mono_right (hΨsub w' _) ?_
    rw [Set.disjoint_union_right]
    refine ⟨hbodysep w w' hww, disjoint_left.mpr fun y hy hyK => ?_⟩
    obtain ⟨d, -, hyd⟩ := mem_iUnion₂.mp hyK
    exact disjoint_left.mp (hgraph d) (hKSp d hyd) (image_mono w.2.2.2 hy)
  · rw [hG' w, Function.comp_apply]
    exact hΨid w (G w x) fun d _ hxd => hx.2 d (hKS d hxd)
  · rw [hG' w, Function.comp_apply]
    exact hΨid w (G w x) fun d _ hxd => disjoint_left.mp (hmark w d) ⟨x, hx, rfl⟩ (hKSp d hxd)

theorem exists_section34ConfinedTubePiercingConditions_count_eq_one
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) :
    ∃ (G' : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂) (cnt' : Section34EdgeIndex 𝒦 𝒦' → ℕ)
      (Pg' : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂),
      Section34ConfinedTubePiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
          Bb₁ Sp Tp cnt' Pg' G' ∧
        (∀ e, cnt' e = 1) ∧
        (∀ w, EqOn (G' w) (G w) {x ∈ Cc w | ∀ e, G w x ∉ interior (Sp e)}) ∧
        ∀ w, EqOn (G' w) (G w) (simplexBody 𝒦' w.1) := by
  classical
  choose k K ψ hK hKS hfix hψ hrimA hrimB _hout hkeep hcancel using
    fun e => exists_section34_single_trace_motion hprep hpack e
  obtain ⟨-, hCc, -, -, -, -, -, -, hends, -, -, -, hSnCc, -⟩ := id hprep
  obtain ⟨hG, -, -, htube, -, hdisj, -⟩ := id hpack
  have hends' : ∀ e, (e.1 : Set Ea) = ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea) :=
    fun e => (hends e).2.1
  have hKdis : Pairwise (Disjoint on K) := fun e d hed =>
    (hdisj e d hed).mono ((hKS e).trans interior_subset) ((hKS d).trans interior_subset)
  have hKO : ∀ e, K e ⊆ interior (G (ends e).1 '' Cc (ends e).1) := by
    intro e
    refine (hKS e).trans (interior_mono ?_)
    rw [(htube e).1]
    exact image_mono (hSnCc e _ (Or.inl rfl))
  obtain ⟨Ψ, hΨeq, hΨfix, hΨpl⟩ := exists_section34_vertex_supported_motions hends' K
    (fun e => interior (G (ends e).1 '' Cc (ends e).1)) ψ hKdis hfix (fun e => (hK e).isClosed)
    (fun _ => isOpen_interior) hKO hψ
  obtain ⟨hP, hoff, hmarker⟩ := section34ConfinedTubePiercingConditions_of_single_trace_motions
    hprep hpack k K ψ hK hKS hfix hψ hrimA hrimB hkeep hcancel Ψ hΨeq hΨfix
    (fun w => hΨpl w (G w) (hG w) (hCc w)) (fun w => Ψ w ∘ G w) (fun _ => rfl) (fun _ => 1)
    (fun _ => rfl) (fun e _ => Pg e (k e).val) (fun _ _ => rfl)
  exact ⟨fun w => Ψ w ∘ G w, fun _ => 1, fun e _ => Pg e (k e).val, hP, fun _ => rfl, hoff,
    hmarker⟩

end Removal

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ConfinedTubeCircleRemoval.lean ======
