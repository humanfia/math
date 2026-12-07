-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentMotionComposition.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CarrierSubfamilyDescent.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34EssentialSubfamilyMotion.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Data.Set.Card
import Submission.DG.Topology.PiecewiseLinear.Section34ModelMotionTransport
import Submission.DG.Topology.PiecewiseLinear.LocallyFiniteSupportedModification
import Submission.DG.Topology.PiecewiseLinear.Section34CarrierCancellationDescent
import Submission.DG.Topology.PiecewiseLinear.Section34RegularCircleCylinder
import Submission.DG.Topology.PiecewiseLinear.SolidTorusProduct

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentMotionComposition.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem supported_second_trace_motion_comp
    {M ι : Type*} [TopologicalSpace M] [T2Space M] {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {A B S O Z K₀ K₁ : Set M} {Γ : ι → Set M}
    (Ψ Φ : M ≃ₜ M) (hK₀ : IsCompact K₀) (hK₁ : IsCompact K₁)
    (hK₀S : K₀ ⊆ S) (hK₁S : K₁ ⊆ S) (hSO : S ⊆ O)
    (hfix₀ : EqOn Ψ id K₀ᶜ) (hfix₁ : EqOn Φ id K₁ᶜ)
    (hΨ : IsPLOn n n Ψ O) (hΦ : IsPLOn n n Φ O)
    (hZ₀ : Disjoint K₀ Z) (hZ₁ : Disjoint K₁ Z)
    (I : Set ι) (J : Set I)
    (hkeep₀ : ∀ i : I, Disjoint K₀ (Γ i.1))
    (hkeep₁ : ∀ j : J, Disjoint K₁ (Γ j.1.1))
    (htrace : A ∩ Φ '' (Ψ '' B) = ⋃ j : J, Γ j.1.1) :
    let I' : Set ι := Subtype.val '' J
    let H := Ψ.trans Φ
    I' ⊆ I ∧ Nat.card I' = Nat.card J ∧
      IsCompact (K₀ ∪ K₁) ∧ K₀ ∪ K₁ ⊆ S ∧ EqOn H id (K₀ ∪ K₁)ᶜ ∧
      IsPLOn n n H O ∧ Disjoint (K₀ ∪ K₁) Z ∧ EqOn H id Z ∧
      (∀ i : I', Disjoint (K₀ ∪ K₁) (Γ i.1)) ∧
      (∀ i : I', ∀ x ∈ Γ i.1, H =ᶠ[𝓝 x] id) ∧
      A ∩ H '' B = ⋃ i : I', Γ i.1 := by
  let I' : Set ι := Subtype.val '' J
  let H := Ψ.trans Φ
  have hI : I' ⊆ I := by
    rintro i ⟨j, hj, rfl⟩
    exact j.2
  have hfix : EqOn H id (K₀ ∪ K₁)ᶜ := by
    intro x hx
    change Φ (Ψ x) = x
    calc
      Φ (Ψ x) = Φ x := congrArg Φ (hfix₀ (fun h => hx (Or.inl h)))
      _ = x := hfix₁ (fun h => hx (Or.inr h))
  have hZ : Disjoint (K₀ ∪ K₁) Z := disjoint_union_left.mpr ⟨hZ₀, hZ₁⟩
  have hkeep (i : I') : Disjoint (K₀ ∪ K₁) (Γ i.1) := by
    obtain ⟨j, hj, hji⟩ := i.2
    exact disjoint_union_left.mpr ⟨hkeep₀ ⟨i.1, hI i.2⟩, hji ▸ hkeep₁ ⟨j, hj⟩⟩
  have hO : Ψ '' O = O :=
    image_eq_of_homeomorph_eqOn_compl_of_subset Ψ hfix₀ (hK₀S.trans hSO)
  have hPL : IsPLOn n n H O := hΦ.comp_of_mapsTo hΨ
    (fun x hx => hO.subset (mem_image_of_mem Ψ hx))
  have hunion : (⋃ j : J, Γ j.1.1) = ⋃ i : I', Γ i.1 := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨⟨j.1.1, ⟨j.1, j.2, rfl⟩⟩, hxj⟩
    · intro x hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      obtain ⟨j, hj, hji⟩ := i.2
      exact mem_iUnion.mpr ⟨⟨j, hj⟩, hji.symm ▸ hxi⟩
  refine ⟨hI, Nat.card_image_of_injective Subtype.val_injective J,
    hK₀.union hK₁, union_subset hK₀S hK₁S, hfix, hPL, hZ,
    fun x hx => hfix (disjoint_right.mp hZ hx), hkeep, ?_, ?_⟩
  · intro i x hx
    filter_upwards [(hK₀.union hK₁).isClosed.isOpen_compl.mem_nhds
      (disjoint_right.mp (hkeep i) hx)] with y hy
    exact hfix hy
  · change A ∩ (Φ ∘ Ψ) '' B = _
    rw [image_comp, htrace, hunion]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentMotionComposition.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CarrierSubfamilyDescent.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphInto.exists_carrier_subfamily_without_annular_disks
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [Finite ι]
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) (hP : IsPLBall 3 P)
    (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite L.faces]
    (hL : IsCombinatorialManifoldWithBoundary 3 L) (hLP : L.space ⊆ P)
    (hT : IsTopologicalSolidTorus L.space)
    {A Ab B Bb Aa Aa₀ Aa₁ Ba Ba₀ Ba₁ : Set M} {J : ι → Set M}
    (hA : IsPLCellOn 3 A Ab) (hAP : A ⊆ u '' P) (hB : IsPLCellOn 3 B Bb)
    (hAa : IsAnnulusOn Aa Aa₀ Aa₁) (hAaB : Aa ⊆ Ab)
    (hAaT : Aa ⊆ interior (u '' L.space))
    (hBa : IsAnnulusOn Ba Ba₀ Ba₁) (hBaB : Ba ⊆ Bb)
    (hBaT : Ba ⊆ interior (u '' L.space))
    (hJ : ∀ j, IsPolyhedralSphere (n := 3) 1 (J j))
    (hJA : ∀ j, J j ⊆ Aa) (hJB : ∀ j, J j ⊆ Ba)
    (hendsA : ∀ j, Disjoint (J j) (Aa₀ ∪ Aa₁))
    (hendsB : ∀ j, Disjoint (J j) (Ba₀ ∪ Ba₁))
    (hdis : Pairwise fun j k => Disjoint (J j) (J k)) (htrace : Ab ∩ Bb = ⋃ j, J j)
    (k : ι) (hcarry : CarriesFundamentalGroupOnto (J k) (u '' L.space)) :
    ∃ I : Set ι, k ∈ I ∧
      (∀ j, CarriesFundamentalGroupOnto (J j) (u '' L.space) → j ∈ I) ∧
      (∀ j : I, ¬ ∃ D : Set M, IsPLCellOn 2 D (J j.1) ∧ D ⊆ Aa) ∧
      ∃ (K : Set M) (ψ : M ≃ₜ M), IsCompact K ∧ K ⊆ interior (u '' L.space) ∧
        EqOn ψ id Kᶜ ∧ IsPLOn 3 3 ψ (interior (u '' P)) ∧
        Disjoint K (Aa₀ ∪ Aa₁) ∧ Disjoint K (Ba₀ ∪ Ba₁) ∧
        Disjoint K (closure (Bb \ Ba)) ∧ (∀ j : I, Disjoint K (J j.1)) ∧
        (∀ j : I, ∀ x ∈ J j.1, ψ =ᶠ[𝓝 x] id) ∧ Ab ∩ ψ '' Bb = ⋃ j : I, J j.1 := by
  classical
  by_cases hall : ∀ j, ¬ ∃ D : Set M, IsPLCellOn 2 D (J j) ∧ D ⊆ Aa
  · refine ⟨univ, mem_univ k, fun _ _ => mem_univ _, fun j => hall j.1,
      ∅, Homeomorph.refl M, isCompact_empty, empty_subset _, fun _ _ => rfl,
      hu.isPLOn_id_interior_image, by simp, by simp, by simp,
      fun _ => by simp, fun _ _ _ => Filter.EventuallyEq.refl _ _, ?_⟩
    change Ab ∩ id '' Bb = _
    simpa only [image_id, iUnion_subtype, mem_univ, iUnion_true] using htrace
  · obtain ⟨j, hj⟩ := not_forall.mp hall
    obtain ⟨D, hD, hDA⟩ := not_not.mp hj
    have hT' := hT.image_of_continuousOn_injOn (hu.continuousOn.mono hLP)
      (hu.injOn.mono hLP)
    have hkne : (J k).Nonempty := by
      obtain ⟨Q, hQ⟩ := hJ k
      exact Q.piece.bijOn.image_eq ▸ hQ.nonempty.image Q.piece.map
    have hBcarry := hBa.carriesFundamentalGroupOnto_first_of_subset
      (hBaT.trans interior_subset) (hJB k) hkne hcarry
    obtain ⟨D', hD', hDBa⟩ := hB.exists_annular_disk_of_disk_in_solid_torus hBa hBaB
      (hBaT.trans interior_subset) (hJ j) (hJB j) (hendsB j) hT' hBcarry hD
      ((hDA.trans hAaT).trans interior_subset)
    obtain ⟨I, hkI, hcard, hcar₁, C, K₁, ψ₁, -, -, -, hK₁, hK₁T, hfix₁, hψ₁,
      hArim₁, hBrim₁, hout₁, hkeep₁, -, htrace₁⟩ :=
      hu.exists_innermost_disk_cancellation_retaining_carrier hP L hL hLP hT
        hA hAP hB hAa hAaB hAaT hBa hBaB hBaT hJ hJA hJB hendsA hendsB hdis htrace
        k hcarry ⟨j, D', hD', hDBa⟩
    have hKP₁ := hK₁T.trans (interior_mono (image_mono hLP))
    have hB' := hB.image_of_supported_isPLOn ψ₁ hψ₁ isOpen_interior hK₁.isClosed hKP₁ hfix₁
    have hBa₀ : ψ₁ '' Ba₀ = Ba₀ := by
      exact (image_congr fun x hx => hfix₁
        (disjoint_right.mp hBrim₁ (Or.inl hx))).trans (image_id' _)
    have hBa₁ : ψ₁ '' Ba₁ = Ba₁ := by
      exact (image_congr fun x hx => hfix₁
        (disjoint_right.mp hBrim₁ (Or.inr hx))).trans (image_id' _)
    have hBa' := hBa.image_of_continuousOn_injOn ψ₁.continuous.continuousOn ψ₁.injective.injOn
    rw [hBa₀, hBa₁] at hBa'
    have himageT : ψ₁ '' interior (u '' L.space) = interior (u '' L.space) :=
      image_eq_of_homeomorph_eqOn_compl_of_subset ψ₁ hfix₁ hK₁T
    have hBaT' : ψ₁ '' Ba ⊆ interior (u '' L.space) := himageT ▸ image_mono hBaT
    have hJB' (j : I) : J j.1 ⊆ ψ₁ '' Ba := by
      intro x hx
      exact ⟨x, hJB j.1 hx, hfix₁ (disjoint_right.mp (hkeep₁ j) hx)⟩
    have hdis' : Pairwise fun j l : I => Disjoint (J j.1) (J l.1) :=
      fun j l hjl => hdis (fun heq => hjl (Subtype.ext heq))
    obtain ⟨I₂, hk₂, hcar₂, hess₂, K₂, ψ₂, hK₂, hK₂T, hfix₂, hψ₂,
      hArim₂, hBrim₂, hout₂, hkeep₂, -, htrace₂⟩ :=
      hu.exists_carrier_subfamily_without_annular_disks hP L hL hLP hT hA hAP hB'
        hAa hAaB hAaT hBa' (image_mono hBaB) hBaT'
        (fun j : I => hJ j.1) (fun j : I => hJA j.1) hJB'
        (fun j : I => hendsA j.1) (fun j : I => hendsB j.1) hdis' htrace₁
        ⟨k, hkI⟩ hcarry
    have houtimage : ψ₁ '' Bb \ ψ₁ '' Ba = Bb \ Ba := by
      rw [← image_sdiff ψ₁.injective]
      exact (image_congr fun x hx => hfix₁
        (disjoint_right.mp hout₁ (subset_closure hx))).trans (image_id' _)
    rw [houtimage] at hout₂
    have hZ₁ := disjoint_union_right.mpr
      ⟨disjoint_union_right.mpr ⟨hArim₁, hBrim₁⟩, hout₁⟩
    have hZ₂ := disjoint_union_right.mpr
      ⟨disjoint_union_right.mpr ⟨hArim₂, hBrim₂⟩, hout₂⟩
    obtain ⟨-, -, hK, hKT, hfix, hPL, -, -, hkeep, hnear, htrace'⟩ :=
      supported_second_trace_motion_comp ψ₁ ψ₂ hK₁ hK₂ hK₁T hK₂T
        (interior_mono (image_mono hLP)) hfix₁ hfix₂ hψ₁ hψ₂ hZ₁ hZ₂
        I I₂ hkeep₁ hkeep₂ htrace₂
    refine ⟨Subtype.val '' I₂, ⟨⟨k, hkI⟩, hk₂, rfl⟩, ?_, ?_,
      K₁ ∪ K₂, ψ₁.trans ψ₂, hK, hKT, hfix, hPL,
      disjoint_union_left.mpr ⟨hArim₁, hArim₂⟩,
      disjoint_union_left.mpr ⟨hBrim₁, hBrim₂⟩,
      disjoint_union_left.mpr ⟨hout₁, hout₂⟩, hkeep, hnear, htrace'⟩
    · intro j hj
      exact ⟨⟨j, hcar₁ j hj⟩, hcar₂ ⟨j, hcar₁ j hj⟩ hj, rfl⟩
    · intro j
      obtain ⟨i, hi, hij⟩ := j.2
      exact hij ▸ hess₂ ⟨i, hi⟩
termination_by Nat.card ι

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CarrierSubfamilyDescent.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34EssentialSubfamilyMotion.lean ======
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

theorem exists_section34_essential_subfamily_motion
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') :
    ∃ I : Set (Fin (cnt e)), I.Nonempty ∧
      (∀ j : Fin (cnt e), CarriesFundamentalGroupOnto (Pg e j.val) (Sp e) → j ∈ I) ∧
      (∀ j : I, CarriesFundamentalGroupOnto (Pg e j.1.val) (Sp e)) ∧
      ∃ (K : Set M₂) (ψ : M₂ ≃ₜ M₂), IsCompact K ∧ K ⊆ interior (Sp e) ∧ EqOn ψ id Kᶜ ∧
        IsPLOn 3 3 ψ (interior (G (ends e).1 '' Cc (ends e).1)) ∧
        Disjoint K (G (ends e).1 '' (Ab₀ e ∪ Ab₁ e)) ∧
        Disjoint K (G (ends e).2 '' (Bb₀ e ∪ Bb₁ e)) ∧
        Disjoint K (closure (G (ends e).2 '' CpBd (ends e).2 \ G (ends e).2 '' Bb e)) ∧
        (∀ j : I, Disjoint K (Pg e j.1.val)) ∧
        (∀ j : I, ∀ x ∈ Pg e j.1.val, ψ =ᶠ[𝓝 x] id) ∧
        G (ends e).1 '' CpBd (ends e).1 ∩ ψ '' (G (ends e).2 '' CpBd (ends e).2) =
          ⋃ j : I, Pg e j.1.val := by
  obtain ⟨k, hk, hcarry, -, -⟩ :=
    exists_section34_piercing_circle_carrying_generators hprep hpack e
  obtain ⟨P, u, R, f, hP, hu, huP, hRfin, hRP, huR, hR, hf, hfends⟩ :=
    exists_section34_outer_tube_cylindrical_model hprep hpack e
  let _ : Finite R.faces := hRfin.to_subtype
  have hRT := hf.isTopologicalSolidTorus_of_eq_ends (isPLBall_stdSimplex 2) hfends
  have hTS := section34_inner_tube_subset_interior_outer hprep hpack e
  have hann := section34_piercing_annuli hprep hpack e
  obtain ⟨-, -, hCpCc, -, hCp, -, -, -, -, -, -, -, -, -, hAa, hBb, -⟩ := id hprep
  obtain ⟨-, -, -, htube, -, -, hbound, -, hBaS, -, hGp, -, -, -, -, -, hcount,
    hPg, hdis, -⟩ := id hpack
  have hAB : Aa e ⊆ CpBd (ends e).1 := (hAa e).1 ▸ inter_subset_left
  have hBB := (hBb e).1
  have hAaB := image_mono (f := G (ends e).1) hAB
  have hBaB := image_mono (f := G (ends e).2) hBB
  have hAT : G (ends e).1 '' Aa e ⊆ interior (u '' R.space) := by
    rw [huR]
    apply Subset.trans _ hTS
    rw [(htube e).2]
    exact image_mono ((hAa e).1 ▸ inter_subset_right)
  have hBT : G (ends e).2 '' Bb e ⊆ interior (u '' R.space) := huR.symm ▸ (hBaS e).1
  have hAP : G (ends e).1 '' Cp (ends e).1 ⊆ u '' P := by
    rw [huP]
    exact image_mono (hCpCc _).2.1
  have hJA (j : Fin (cnt e)) : Pg e j.val ⊆ G (ends e).1 '' Aa e :=
    fun _ hx => image_mono sdiff_subset ((hPg e j.val j.isLt).2 hx).1
  have hJB (j : Fin (cnt e)) : Pg e j.val ⊆ G (ends e).2 '' Bb e :=
    fun _ hx => image_mono sdiff_subset ((hPg e j.val j.isLt).2 hx).2
  have hArim (j : Fin (cnt e)) : Disjoint (Pg e j.val)
      (G (ends e).1 '' Ab₀ e ∪ G (ends e).1 '' Ab₁ e) := by
    rw [← image_union]
    have hsub : Pg e j.val ⊆
        G (ends e).1 '' Aa e \ G (ends e).1 '' (Ab₀ e ∪ Ab₁ e) := by
      rw [← ((hGp _).injOn.mono (hAB.trans (hCp _).boundary_subset)).image_sdiff_subset
        (union_subset (hAa e).2.first_subset (hAa e).2.second_subset)]
      exact fun _ hx => ((hPg e j.val j.isLt).2 hx).1
    exact disjoint_left.mpr fun _ hx hy => (hsub hx).2 hy
  have hBrim (j : Fin (cnt e)) : Disjoint (Pg e j.val)
      (G (ends e).2 '' Bb₀ e ∪ G (ends e).2 '' Bb₁ e) := by
    rw [← image_union]
    have hsub : Pg e j.val ⊆
        G (ends e).2 '' Bb e \ G (ends e).2 '' (Bb₀ e ∪ Bb₁ e) := by
      rw [← ((hGp _).injOn.mono (hBB.trans (hCp _).boundary_subset)).image_sdiff_subset
        (union_subset (hBb e).2.first_subset (hBb e).2.second_subset)]
      exact fun _ hx => ((hPg e j.val j.isLt).2 hx).2
    exact disjoint_left.mpr fun _ hx hy => (hsub hx).2 hy
  have hpair : Pairwise fun j l : Fin (cnt e) => Disjoint (Pg e j.val) (Pg e l.val) :=
    fun j l hjl => hdis e j.val j.isLt l.val l.isLt (fun heq => hjl (Fin.ext heq))
  have htrace : G (ends e).1 '' CpBd (ends e).1 ∩ G (ends e).2 '' CpBd (ends e).2 =
      ⋃ j : Fin (cnt e), Pg e j.val := by
    apply Subset.antisymm
    · intro x hx
      have hxAB := (hbound e hx).1
      have hxann := (hcount e).2.subset
        ⟨image_mono sdiff_subset hxAB.1, image_mono sdiff_subset hxAB.2⟩
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxann
      exact mem_iUnion.mpr ⟨⟨j, hj⟩, hxj⟩
    · intro x hx
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
      exact ⟨hAaB (hJA j hxj), hBaB (hJB j hxj)⟩
  obtain ⟨I, hkI, hcarriers, hess, K, ψ, hK, hKS, hfix, hψ, hKA, hKB, hout,
    hkeep, hnear, hcancel⟩ :=
    hu.exists_carrier_subfamily_without_annular_disks hP R hR hRP hRT
      ((hCp _).image (hGp _)) hAP ((hCp _).image (hGp _)) hann.1 hAaB hAT
      hann.2 hBaB hBT (fun j : Fin (cnt e) => (hPg e j.val j.isLt).1)
      hJA hJB hArim hBrim hpair htrace ⟨k, hk⟩ (huR.symm ▸ hcarry)
  rw [huR] at hKS hcarriers
  rw [huP] at hψ
  rw [← image_union] at hKA hKB
  refine ⟨I, ⟨⟨k, hk⟩, hkI⟩, hcarriers, ?_, K, ψ, hK, hKS, hfix, hψ,
    hKA, hKB, hout, hkeep, hnear, hcancel⟩
  intro j
  exact (section34_piercing_generators_of_essential_first hprep hpack e j.1.isLt
    (hess j)).1

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34EssentialSubfamilyMotion.lean ======
