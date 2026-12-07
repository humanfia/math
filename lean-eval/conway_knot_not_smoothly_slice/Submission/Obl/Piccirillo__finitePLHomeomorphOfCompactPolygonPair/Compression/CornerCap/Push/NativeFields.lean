-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/NativeFields.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.FieldCoordinates

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
section

open Set Filter Topology Manifold
open scoped ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.exists_pair_coordinate_field, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeFields.lean:17-49, lib 73afa41051ce.
--   where it stands there: section | section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Filter Topology Manifold Mathoverflow1973 | open scoped ContDiff
/-- Pull back a constant coordinate vector in a chart retaining both face heights. -/
theorem exists_pair_coordinate_field
    {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [TopologicalSpace M] [ChartedSpace F M] [IsManifold (𝓘(ℝ, F)) ∞ M]
    {a b : M → ℝ} (ha : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ a)
    (hb : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ b)
    (e : PartialDiffeomorph (𝓘(ℝ, F)) (𝓘(ℝ, (ℝ × ℝ) × ℝ)) M ((ℝ × ℝ) × ℝ) ∞)
    (he : ∀ x ∈ e.source, (e x).1 = (a x, b x)) (v : ℝ × ℝ) :
    ∃ V : (x : M) → TangentSpace (𝓘(ℝ, F)) x,
      ContMDiffOn (𝓘(ℝ, F)) (𝓘(ℝ, F).tangent) ∞
        (fun x => (⟨x, V x⟩ : TangentBundle (𝓘(ℝ, F)) M)) e.source ∧
      ∀ x ∈ e.source, mvfderiv (𝓘(ℝ, F)) a x (V x) = v.1 ∧
        mvfderiv (𝓘(ℝ, F)) b x (V x) = v.2 := by
  let V := Smale.FlowConstruction.partialChartField e (fun _ => (v, 0))
  refine ⟨V, Smale.FlowConstruction.contMDiffOn_partialChartField e contDiff_const, ?_⟩
  intro x hx
  have hpair : (fun z => (a (e.symm z), b (e.symm z))) =ᶠ[𝓝 (e x)] Prod.fst := by
    filter_upwards [e.open_target.mem_nhds (e.map_source' hx)] with z hz
    have h := he (e.symm z) (e.map_target' hz)
    have hz' : e (e.symm z) = z := e.right_inv' hz
    rw [hz'] at h
    exact h.symm
  constructor
  · rw [Smale.FlowConstruction.mvfderiv_partialChartField ha e _ hx]
    have hfirst : a ∘ e.symm =ᶠ[𝓝 (e x)] (fun z : (ℝ × ℝ) × ℝ => z.1.1) :=
      hpair.mono (fun z hz => congrArg Prod.fst hz)
    rw [hfirst.fderiv_eq, ((hasFDerivAt_id (e x)).fst.fst).fderiv]
    rfl
  · rw [Smale.FlowConstruction.mvfderiv_partialChartField hb e _ hx]
    have hsecond : b ∘ e.symm =ᶠ[𝓝 (e x)] (fun z : (ℝ × ℝ) × ℝ => z.1.2) :=
      hpair.mono (fun z hz => congrArg Prod.snd hz)
    rw [hsecond.fderiv_eq, ((hasFDerivAt_id (e x)).fst.snd).fderiv]
    rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.exists_prescribed_pair_field, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeFields.lean:51-112, lib 73afa41051ce.
--   where it stands there: section | section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Filter Topology Manifold Mathoverflow1973 | open scoped ContDiff
/-- Glue local pair-coordinate fields, retaining a prescribed compact cutoff.
The affine-fiber gluing follows the scalar construction in pinned
`LeanPool.HopfProblem`, `Recognition/Smale1.lean`,
`Smale.FlowConstruction.exists_prescribedDerivativeField`. -/
theorem exists_prescribed_pair_field
    {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] [IsManifold (𝓘(ℝ, F)) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {a b χ : M → ℝ} (ha : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ a)
    (hb : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ b)
    (hχ : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ χ)
    {U : Set M} (hχU : tsupport χ ⊆ U)
    (hcharts : ∀ p ∈ U, ∃ e : PartialDiffeomorph (𝓘(ℝ, F))
      (𝓘(ℝ, (ℝ × ℝ) × ℝ)) M ((ℝ × ℝ) × ℝ) ∞,
      p ∈ e.source ∧ ∀ x ∈ e.source, (e x).1 = (a x, b x))
    (v : ℝ × ℝ) :
    ∃ V : (x : M) → TangentSpace (𝓘(ℝ, F)) x,
      ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, F).tangent) ∞
        (fun x => (⟨x, V x⟩ : TangentBundle (𝓘(ℝ, F)) M)) ∧
      (∀ x, mvfderiv (𝓘(ℝ, F)) a x (V x) = χ x * v.1 ∧
        mvfderiv (𝓘(ℝ, F)) b x (V x) = χ x * v.2) ∧
      (∀ x, χ x = 0 → V x = 0) := by
  let C : (x : M) → Set (TangentSpace (𝓘(ℝ, F)) x) := fun x =>
    {w | mvfderiv (𝓘(ℝ, F)) a x w = χ x * v.1 ∧
      mvfderiv (𝓘(ℝ, F)) b x w = χ x * v.2 ∧ (χ x = 0 → w = 0)}
  have hC (x : M) : Convex ℝ (C x) := by
    have hzero : Convex ℝ {w : TangentSpace (𝓘(ℝ, F)) x | χ x = 0 → w = 0} := by
      by_cases hx : χ x = 0
      · simpa [hx] using
          (convex_singleton (0 : TangentSpace (𝓘(ℝ, F)) x))
      · simpa [hx] using
          (convex_univ : Convex ℝ (univ : Set (TangentSpace (𝓘(ℝ, F)) x)))
    exact ((convex_singleton (χ x * v.1)).linear_preimage
      (mvfderiv (𝓘(ℝ, F)) a x).toLinearMap).inter
      (((convex_singleton (χ x * v.2)).linear_preimage
        (mvfderiv (𝓘(ℝ, F)) b x).toLinearMap).inter hzero)
  have hlocal : ∀ p : M, ∃ W ∈ 𝓝 p,
      ∃ V : (x : M) → TangentSpace (𝓘(ℝ, F)) x,
        ContMDiffOn (𝓘(ℝ, F)) (𝓘(ℝ, F).tangent) ∞
          (fun x => (⟨x, V x⟩ : TangentBundle (𝓘(ℝ, F)) M)) W ∧
          ∀ x ∈ W, V x ∈ C x := by
    intro p
    by_cases hp : p ∈ U
    · obtain ⟨e, hp, he⟩ := hcharts p hp
      obtain ⟨V, hV, hder⟩ := exists_pair_coordinate_field ha hb e he v
      refine ⟨e.source, e.open_source.mem_nhds hp, fun x => χ x • V x,
        hχ.contMDiffOn.smul_section hV, ?_⟩
      intro x hx
      obtain ⟨hax, hbx⟩ := hder x hx
      change _ = _ ∧ _ = _ ∧ _
      rw [map_smul, map_smul, hax, hbx, smul_eq_mul, smul_eq_mul]
      exact ⟨rfl, rfl, fun hz => by simp only [hz, zero_smul]⟩
    · have hps : p ∉ tsupport χ := fun h => hp (hχU h)
      refine ⟨(tsupport χ)ᶜ, (isClosed_tsupport χ).isOpen_compl.mem_nhds hps,
        fun _ => 0, (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓘(ℝ, F)))).contMDiffOn, ?_⟩
      intro x hx
      have hz : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      change _ = _ ∧ _ = _ ∧ _
      simp [hz]
  obtain ⟨V, hV⟩ := exists_contMDiffSection_forall_mem_convex_of_local (n := ⊤)
    (𝓘(ℝ, F)) (TangentSpace (𝓘(ℝ, F)) (M := M)) C hC hlocal
  exact ⟨V, V.contMDiff, fun x => ⟨(hV x).1, (hV x).2.1⟩, fun x => (hV x).2.2⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.exists_compact_pair_field_bounded, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeFields.lean:114-155, lib 73afa41051ce.
--   where it stands there: section | section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Filter Topology Manifold Mathoverflow1973 | open scoped ContDiff
/-- A compact subset of the pair-coordinate locus admits a compactly supported
field which changes both heights by prescribed constants on a neighborhood. -/
theorem exists_compact_pair_field_bounded
    {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] [IsManifold (𝓘(ℝ, F)) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {a b : M → ℝ} (ha : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ a)
    (hb : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ b)
    {K U : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hcharts : ∀ p ∈ U, ∃ e : PartialDiffeomorph (𝓘(ℝ, F))
      (𝓘(ℝ, (ℝ × ℝ) × ℝ)) M ((ℝ × ℝ) × ℝ) ∞,
      p ∈ e.source ∧ ∀ x ∈ e.source, (e x).1 = (a x, b x))
    (v : ℝ × ℝ) :
    ∃ (V : (x : M) → TangentSpace (𝓘(ℝ, F)) x) (χ : M → ℝ) (W : Set M),
      ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, F).tangent) ∞
        (fun x => (⟨x, V x⟩ : TangentBundle (𝓘(ℝ, F)) M)) ∧
      IsCompact (closure {x | V x ≠ 0}) ∧ IsOpen W ∧ K ⊆ W ∧
      (∀ x ∈ W, χ x = 1) ∧
      (∀ x, mvfderiv (𝓘(ℝ, F)) a x (V x) = χ x * v.1 ∧
        mvfderiv (𝓘(ℝ, F)) b x (V x) = χ x * v.2) ∧
      (∀ x ∉ U, V x = 0) ∧
      ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ χ ∧ range χ ⊆ Icc 0 1 := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace F M
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨N, hN, hLN, hNU⟩ := exists_compact_between hL hU hLU
  obtain ⟨χ, hχ, hbound, hsupp, hone⟩ := exists_contMDiff_support_eq_eq_one_iff
    (I := 𝓘(ℝ, F)) (n := ⊤) isOpen_interior hL.isClosed hLN
  have hχN : tsupport χ ⊆ N := by
    rw [tsupport, hsupp]
    exact closure_minimal interior_subset hN.isClosed
  obtain ⟨V, hV, hder, hzero⟩ := exists_prescribed_pair_field ha hb hχ
    (hχN.trans hNU) hcharts v
  have hVN : closure {x | V x ≠ 0} ⊆ N := by
    apply closure_minimal ?_ hN.isClosed
    intro x hx
    exact hχN (subset_closure (show x ∈ Function.support χ from fun hz => hx (hzero x hz)))
  refine ⟨V, χ, interior L, hV, hN.of_isClosed_subset isClosed_closure hVN,
    isOpen_interior, hKL, fun x hx => (hone x).mp (interior_subset hx), hder, ?_, hχ, hbound⟩
  intro x hx
  apply hzero x
  apply image_eq_zero_of_notMem_tsupport
  exact fun h => hx (hNU (hχN h))

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
