-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/BoundaryNeighborhoodRealization.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/AdaptedCapMap.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/AdaptedCapSide.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/AdaptedCleanCap.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/CrossRegluedSourceReading.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/CrossSeamTubeReading.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/CrossRegluedCellReading.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchDisjointDescent.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundaryCaseFromTube.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundaryCaseFromReading.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/DescentStepOrientable.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.ProjectedCellInDouble
import Submission.DG.Topology.PiecewiseLinear.Combinatorial
import Submission.DG.Topology.PiecewiseLinear.DerivedNeighborhood
import Submission.DG.Topology.PiecewiseLinear.Gluing
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.SingularCell
import Submission.DG.Topology.PiecewiseLinear.PiecewiseAffine
import Submission.DG.Topology.PiecewiseLinear.Polyhedra
import Submission.DG.Topology.PiecewiseLinear.Pasting
import Submission.DG.Topology.PiecewiseLinear.GeneralPosition
import Submission.DG.Topology.PiecewiseLinear.BallFrontier
import Submission.DG.Topology.PiecewiseLinear.Product
import Submission.DG.Topology.PiecewiseLinear.PLPath
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchCaseOne
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.AdaptedCapCollar
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.AdaptedCapPrism
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.AdaptedCapSource
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.InnermostCleanDisk
import Submission.DG.Topology.PiecewiseLinear.BranchBoundarySweep
import Submission.DG.Topology.PiecewiseLinear.ArcStraighteningJunction
import Submission.DG.Topology.PiecewiseLinear.PLHomeomorphGluing
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.CrossSeamResolvedCell
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.CrossSeamTubePages
import Submission.DG.Topology.PiecewiseLinear.PieceTransition
import Submission.DG.Topology.InvarianceOfDomainManifold
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.BranchCollarSourceCharts
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.BoundaryCaseOfCut
import Submission.DG.Topology.PiecewiseLinear.BoundaryAdaptation
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.MoiseChainPL
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.LemmaTwoBuffered
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.LemmaTwoOrientable
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.BoundaryTubeProducerDouble

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BoundaryNeighborhoodRealization.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem NormalSystem.exists_boundaryNeighborhood_realization
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : NormalSystem E) :
    letI : Finite S.manifoldComplex.faces := S.manifoldComplex_faces_finite.to_subtype
    letI := combinatorialChartedSpace (double 3 S.manifoldComplex)
      (isCombinatorialManifold_double_succ_succ S.manifoldComplex S.isManifold)
    let ι := simplicialMap S.manifoldComplex
      (glueEmbed₂ (PiecewiseLinear.boundaryComplex 3 S.manifoldComplex) id)
    let B := ((↑) : (double 3 S.manifoldComplex).space → E × E × ℝ) ⁻¹'
      (ι '' S.boundaryNeighborhood.space)
    ∀ {D : SingularTwoCell (double 3 S.manifoldComplex).space},
      Set.range D.boundary ⊆ B →
      ∃ (ρ : S.boundaryNeighborhoodSpace → (double 3 S.manifoldComplex).space)
        (f : frontier D.domain → S.boundaryNeighborhoodSpace),
        IsEmbedding ρ ∧ B ⊆ Set.range ρ ∧ Continuous f ∧
          (∀ y : S.boundaryNeighborhoodSpace,
            ((ρ y : (double 3 S.manifoldComplex).space) : E × E × ℝ) = ι (y : E)) ∧
          ∀ z : frontier D.domain, ρ (f z) = D z := by
  intro ι B D hD
  let K := S.manifoldComplex
  let _ : Finite K.faces := S.manifoldComplex_faces_finite.to_subtype
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (double 3 K).space :=
    combinatorialChartedSpace (double 3 K)
      (isCombinatorialManifold_double_succ_succ K S.isManifold)
  let Bc := normalSystemBoundaryComplex S.neighborhood
  let A := glued₂ K Bc id
  let L := double 3 K
  have hBK_faces : Bc.faces ⊆ K.faces := boundaryComplex_faces_subset 3 K
  have hBK_space : Bc.space ⊆ K.space := space_mono_of_faces_subset hBK_faces
  have hNK_space : S.boundaryNeighborhood.space ⊆ K.space :=
    (derivedNeighborhood_space_subset Bc S.loopComplex).trans hBK_space
  have hι : IsPLHomeomorphOn ι K.space A.space :=
    isPLHomeomorphOn_embedComplex K (glueEmbed₂ Bc id) (glueSnd E E) (fun _ _ _ _ => rfl)
  have hAL : A.space ⊆ L.space := by
    dsimp only [L, double]
    rw [gluedComplex_space]
    exact subset_union_right
  have hρ_maps : ∀ y : S.boundaryNeighborhoodSpace, ι (y : E) ∈ L.space :=
    fun y => hAL (hι.1.mapsTo (hNK_space y.2))
  let ρ : S.boundaryNeighborhoodSpace → L.space := fun y => ⟨ι (y : E), hρ_maps y⟩
  have hι_cont : Continuous (fun y : S.boundaryNeighborhoodSpace => ι (y : E)) :=
    hι.2.1.continuousOn.comp_continuous continuous_subtype_val (fun y => hNK_space y.2)
  have hρ_cont : Continuous ρ := hι_cont.codRestrict (fun y => hρ_maps y)
  have hρ_inj : Function.Injective ρ := by
    intro y₁ y₂ h
    have hval : ι (y₁ : E) = ι (y₂ : E) := congrArg Subtype.val h
    exact Subtype.ext (hι.1.injOn (hNK_space y₁.2) (hNK_space y₂.2) hval)
  have hBfaces : Bc.faces.Finite := S.manifoldComplex_faces_finite.subset hBK_faces
  have _ : Finite Bc.faces := hBfaces.to_subtype
  have hNfaces : S.boundaryNeighborhood.faces.Finite :=
    derivedNeighborhood_faces_finite Bc S.loopComplex
  have _ : Finite S.boundaryNeighborhood.faces := hNfaces.to_subtype
  have hNpoly : IsPolyhedron S.boundaryNeighborhood.space :=
    isPolyhedron_space S.boundaryNeighborhood
  have _ : CompactSpace S.boundaryNeighborhoodSpace :=
    isCompact_iff_compactSpace.mp hNpoly.isCompact
  have hclosed : IsClosedEmbedding ρ := hρ_cont.isClosedEmbedding hρ_inj
  have hemb : IsEmbedding ρ := hclosed.isEmbedding
  have hB_sub : B ⊆ Set.range ρ := by
    intro p hp
    obtain ⟨x, hx, hpx⟩ := hp
    refine ⟨⟨x, hx⟩, Subtype.ext hpx⟩
  let f : frontier D.domain → S.boundaryNeighborhoodSpace := fun z =>
    Classical.choose (Set.mem_range.mp (hB_sub (hD ⟨z, rfl⟩)))
  have hfz : ∀ z : frontier D.domain, ρ (f z) = D z := fun z =>
    (Classical.choose_spec (Set.mem_range.mp (hB_sub (hD ⟨z, rfl⟩)))).trans (D.boundary_apply z)
  have hf_cont : Continuous f := by
    rw [hemb.isInducing.continuous_iff]
    rw [show ρ ∘ f = ⇑D.boundary from
      funext fun z => Classical.choose_spec (Set.mem_range.mp (hB_sub (hD ⟨z, rfl⟩)))]
    exact D.boundary.continuous
  refine ⟨ρ, f, hemb, hB_sub, hf_cont, fun _ => rfl, hfz⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BoundaryNeighborhoodRealization.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/AdaptedCapMap.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem exists_capMap_of_centeredPrism {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {prism : (Fin 3 → ℝ) × ℝ → M}
    {b : EuclideanSpace ℝ (Fin 2) → (Fin 3 → ℝ)} {E A : Set (EuclideanSpace ℝ (Fin 2))}
    {ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)} {s h₀ σ : ℝ}
    (hE : IsPLBall 2 E) (hs : 0 < s) (hρ : IsPLHomeomorphOn ρ (frontier E ×ˢ Icc (-s) 0) A)
    (hρ0 : ∀ x ∈ frontier E, ρ (x, 0) = x) (hAE : A ∩ E = frontier E) (hh₀ : 0 < h₀)
    (hh₀1 : h₀ ≤ 1) (hσ : σ = 1 ∨ σ = -1)
    (hinj : InjOn prism (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1))
    (hb : MapsTo b (E ∪ A) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))) (hbpa : IsPiecewiseAffineOn b (E ∪ A))
    (hbinj : InjOn b (E ∪ A))
    (hpl : ∀ (G : EuclideanSpace ℝ (Fin 2) → (Fin 3 → ℝ) × ℝ)
      (S : Set (EuclideanSpace ℝ (Fin 2))), IsPiecewiseAffineOn G S →
        MapsTo G S (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) → IsPLOn 2 3 (prism ∘ G) S) :
    ∃ F : EuclideanSpace ℝ (Fin 2) → M, IsPLOn 2 3 F (E ∪ A) ∧ InjOn F (E ∪ A) ∧
      (∀ x ∈ ρ '' (frontier E ×ˢ {-s}), F x = prism (b x, 0)) ∧
        ∀ x ∈ E ∪ A, ∃ t ∈ Icc (0 : ℝ) h₀, F x = prism (b x, σ * t) ∧
          (x ∉ ρ '' (frontier E ×ˢ {-s}) → 0 < t) := by
  classical
  set T := frontier E with hTdef
  have hTpoly : IsPolyhedron T := hE.isPLSphere_frontier.isPolyhedron
  have hEclosed : IsClosed E := hE.isPolyhedron.isCompact.isClosed
  have hρinj : ∀ t ∈ T, ∀ u ∈ Icc (-s) 0, ∀ t' ∈ T, ∀ u' ∈ Icc (-s) 0,
      ρ (t, u) = ρ (t', u') → t = t' ∧ u = u' := by
    intro t ht u hu t' ht' u' hu' h
    have h' := hρ.bijOn.injOn ⟨ht, hu⟩ ⟨ht', hu'⟩ h
    exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
  have hρinv : ∀ t ∈ T, ∀ u ∈ Icc (-s) 0,
      Function.invFunOn ρ (T ×ˢ Icc (-s) 0) (ρ (t, u)) = (t, u) :=
    fun t ht u hu => hρ.bijOn.injOn.leftInvOn_invFunOn ⟨ht, hu⟩
  have hpiece : ∀ a c : ℝ, -s ≤ a → c ≤ 0 → IsPolyhedron (ρ '' (T ×ˢ Icc a c)) := by
    intro a c ha hc
    have hpoly : IsPolyhedron (T ×ˢ Icc a c) := hTpoly.prod isHPolytope_Icc.isPolyhedron
    have hsub : T ×ˢ Icc a c ⊆ T ×ˢ Icc (-s) 0 := prod_mono Subset.rfl (Icc_subset_Icc ha hc)
    exact hpoly.image_of_isPiecewiseAffineOn
      (hρ.isPiecewiseAffineOn.mono_of_isPolyhedron hpoly hsub) (hρ.bijOn.injOn.mono hsub)
  have hs2 : -s ≤ -(s / 2) := by linarith
  have hs2' : -(s / 2) ≤ 0 := by linarith
  set A₁ := ρ '' (T ×ˢ Icc (-(s / 2)) 0) with hA₁def
  set A₂ := ρ '' (T ×ˢ Icc (-s) (-(s / 2))) with hA₂def
  have hA : A = A₁ ∪ A₂ := by
    rw [← hρ.image_eq, hA₁def, hA₂def, ← image_union, ← prod_union, union_comm,
      Icc_union_Icc_eq_Icc hs2 hs2']
  have hEA : E ∪ A = E ∪ A₁ ∪ A₂ := by rw [hA, union_assoc]
  have hA₁poly : IsPolyhedron A₁ := hpiece _ _ hs2 le_rfl
  have hA₂poly : IsPolyhedron A₂ := hpiece _ _ le_rfl hs2'
  have hP₁poly : IsPolyhedron (E ∪ A₁) := hE.isPolyhedron.union hA₁poly
  have hA₂A : A₂ ⊆ A := by rw [hA]; exact subset_union_right
  have hA₁A : A₁ ⊆ A := by rw [hA]; exact subset_union_left
  have hAT : ∀ x ∈ A, ∃ t ∈ T, ∃ u ∈ Icc (-s) 0, ρ (t, u) = x := by
    intro x hx
    obtain ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩ := hρ.bijOn.surjOn hx
    exact ⟨t, ht, u, hu, rfl⟩
  have hEρ : ∀ t ∈ T, ∀ u ∈ Icc (-s) 0, ρ (t, u) ∈ E → u = 0 := by
    intro t ht u hu hmem
    have hT' : ρ (t, u) ∈ T := by
      rw [← hAE]
      exact ⟨hρ.bijOn.mapsTo ⟨ht, hu⟩, hmem⟩
    have h := hρinj (ρ (t, u)) hT' 0 ⟨by linarith, le_rfl⟩ t ht u hu (hρ0 _ hT')
    exact h.2.symm
  set g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x =>
    h₀ * 2 / s * (Function.invFunOn ρ (T ×ˢ Icc (-s) 0) x).2 + 2 * h₀ with hgdef
  have hgpa : IsPiecewiseAffineOn g A₂ := by
    have hinv := hρ.isPiecewiseAffineOn_invFunOn.mono_of_isPolyhedron hA₂poly hA₂A
    exact (hinv.affine_comp (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).toAffineMap).affine_comp
      ((h₀ * 2 / s) • AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ (2 * h₀))
  have hgval : ∀ t ∈ T, ∀ u ∈ Icc (-s) 0, g (ρ (t, u)) = 2 * h₀ * (u + s) / s := by
    intro t ht u hu
    rw [hgdef]
    simp only
    rw [hρinv t ht u hu, eq_div_iff hs.ne']
    calc (h₀ * 2 / s * u + 2 * h₀) * s = h₀ * 2 / s * s * u + 2 * h₀ * s := by ring
      _ = h₀ * 2 * u + 2 * h₀ * s := by rw [div_mul_cancel₀ _ hs.ne']
      _ = 2 * h₀ * (u + s) := by ring
  have hconst : IsPiecewiseAffineOn (fun _ : EuclideanSpace ℝ (Fin 2) => h₀) (E ∪ A₁) :=
    ((isPiecewiseAffineOn_of_affine (AffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) h₀)
      isOpen_univ).mono_of_isPolyhedron hP₁poly (subset_univ _)).congr fun _ _ => rfl
  have hagree : EqOn (fun _ : EuclideanSpace ℝ (Fin 2) => h₀) g ((E ∪ A₁) ∩ A₂) := by
    rintro x ⟨hx₁, ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩⟩
    have hu' : u ∈ Icc (-s) 0 := ⟨hu.1, by linarith [hu.2]⟩
    rcases hx₁ with hxE | ⟨⟨t', u'⟩, ⟨ht', hu'₁⟩, hxt⟩
    · have := hEρ t ht u hu' hxE
      linarith [hu.2]
    · have h := hρinj t' ht' u' ⟨by linarith [hu'₁.1], hu'₁.2⟩ t ht u hu' hxt
      have hu2 : u = -(s / 2) := by linarith [hu'₁.1, hu.2, h.2]
      change h₀ = g (ρ (t, u))
      rw [hgval t ht u hu', hu2, eq_div_iff hs.ne']
      ring
  obtain ⟨ℓ, hℓpa, hℓ₁, hℓ₂⟩ : ∃ ℓ : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsPiecewiseAffineOn ℓ (E ∪ A₁ ∪ A₂) ∧ EqOn ℓ (fun _ => h₀) (E ∪ A₁) ∧ EqOn ℓ g A₂ := by
    refine ⟨_, hconst.piecewise_of_isClosed hgpa hP₁poly.isClosed hA₂poly.isClosed hagree,
      fun x hx => ite_eq_left hx, fun x hx => ?_⟩
    by_cases hx₁ : x ∈ E ∪ A₁
    · exact (ite_eq_left hx₁).trans (hagree ⟨hx₁, hx⟩)
    · exact ite_eq_right hx₁
  have hℓrange : ∀ x ∈ E ∪ A₁ ∪ A₂, 0 ≤ ℓ x ∧ ℓ x ≤ h₀ := by
    rintro x (hx | hx)
    · rw [hℓ₁ hx]
      exact ⟨hh₀.le, le_rfl⟩
    · obtain ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩ := hx
      rw [hℓ₂ ⟨(t, u), ⟨ht, hu⟩, rfl⟩, hgval t ht u ⟨hu.1, by linarith [hu.2]⟩]
      constructor
      · exact div_nonneg (mul_nonneg (by linarith) (by linarith [hu.1])) hs.le
      · rw [div_le_iff₀ hs]
        nlinarith [mul_nonneg hh₀.le (show 0 ≤ -(2 * u + s) by linarith [hu.2])]
  have hℓzero : ∀ x ∈ E ∪ A₁ ∪ A₂, ℓ x = 0 → x ∈ ρ '' (T ×ˢ {-s}) := by
    rintro x (hx | hx) h0
    · rw [hℓ₁ hx] at h0
      exact absurd h0 hh₀.ne'
    · obtain ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩ := hx
      rw [hℓ₂ ⟨(t, u), ⟨ht, hu⟩, rfl⟩, hgval t ht u ⟨hu.1, by linarith [hu.2]⟩] at h0
      have hus : u + s = 0 := by
        rcases mul_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hs.ne') with h | h
        · exact absurd h (mul_pos two_pos hh₀).ne'
        · exact h
      exact ⟨(t, u), ⟨ht, show u = -s by linarith⟩, rfl⟩
  have hℓbd : ∀ x ∈ ρ '' (T ×ˢ {-s}), ℓ x = 0 := by
    rintro _ ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
    have hu' : u = -s := hu
    have hmem : ρ (t, u) ∈ A₂ :=
      ⟨(t, u), ⟨ht, le_of_eq (by rw [hu']), by rw [hu']; exact hs2⟩, rfl⟩
    rw [hℓ₂ hmem, hgval t ht u ⟨le_of_eq (by rw [hu']), by linarith⟩, hu']
    simp
  set G : EuclideanSpace ℝ (Fin 2) → (Fin 3 → ℝ) × ℝ := fun x => (b x, σ * ℓ x) with hGdef
  have hGpa : IsPiecewiseAffineOn G (E ∪ A) := by
    rw [hEA] at hbpa ⊢
    exact (hbpa.prod_mk (hℓpa.affine_comp (σ • AffineMap.id ℝ ℝ))).congr fun x _ => by
      simp [hGdef]
  have hGmaps : MapsTo G (E ∪ A) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hℓrange x (hEA ▸ hx)
    have hσℓ : σ * ℓ x ∈ Icc (-1 : ℝ) 1 := by
      rcases hσ with h | h <;> rw [h] <;> constructor <;> linarith
    exact ⟨hb hx, hσℓ⟩
  refine ⟨prism ∘ G, hpl G (E ∪ A) hGpa hGmaps, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    exact hbinj hx hy (congrArg Prod.fst (hinj (hGmaps hx) (hGmaps hy) hxy))
  · intro x hx
    change prism (b x, σ * ℓ x) = prism (b x, 0)
    rw [hℓbd x hx, mul_zero]
  · intro x hx
    obtain ⟨h1, h2⟩ := hℓrange x (hEA ▸ hx)
    exact ⟨ℓ x, ⟨h1, h2⟩, rfl, fun hxb =>
      lt_of_le_of_ne h1 fun h0 => hxb (hℓzero x (hEA ▸ hx) h0.symm)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/AdaptedCapMap.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/AdaptedCapSide.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

private theorem exists_mem_Ioo_of_eventually_nhdsWithin_Icc {P : ℝ → Prop}
    (h : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] 0, P s) : ∀ ε > 0, ∃ s ∈ Ioo (0 : ℝ) ε, P s := by
  intro ε hε
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp h
  have hm : 0 < min (min ε δ) 1 := lt_min (lt_min hε hδ) one_pos
  refine ⟨min (min ε δ) 1 / 2, ⟨half_pos hm, ?_⟩, hsub ⟨?_, ?_, ?_⟩⟩
  · linarith [min_le_left (min ε δ) 1, min_le_left ε δ]
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hm)]
    linarith [min_le_left (min ε δ) 1, min_le_right ε δ]
  · exact (half_pos hm).le
  · linarith [min_le_right (min ε δ) 1]

namespace NormalSingularCellData

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}

theorem exists_isPreconnected_sideGerm_of_isTwoSidedBranchCollar [T2Space M]
    (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch}
    (hc : ¬hD.singularSet.IsBoundaryBranch c) {J T Q E C : Set (EuclideanSpace ℝ (Fin 2))}
    {ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    {τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hτ : hD.IsBranchDeckInvolution c (J ∪ T) τ)
    (hρ : hD.IsTwoSidedBranchCollar c (J ∪ T) (Q ∪ E) C ρ) (hJT : Disjoint J T)
    (hT : IsCompact T) (hQ : IsCompact Q) (hQdom : Q ⊆ D.domain) (hJQ : J ⊆ Q)
    (hinj : InjOn (⇑D) Q) {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ J) {W₀ : Set M}
    (hW₀ : IsOpen W₀) (haW₀ : ⇑D a ∈ W₀) :
    ∃ O : Set M, O ⊆ W₀ ∧ IsPreconnected O ∧
      Disjoint O (⇑D '' (Q ∪ ρ '' (T ×ˢ Icc (-1 : ℝ) 0))) ∧
        (∀ ε > 0, ∃ s ∈ Ioo (0 : ℝ) ε, ⇑D (ρ (a, -s)) ∈ O) ∧
          ∃ b ∈ T, ∀ ε > 0, ∃ s ∈ Ioo (0 : ℝ) ε, ⇑D (ρ (b, s)) ∈ O := by
  classical
  obtain ⟨e, he⟩ := hD.exists_isMarkedCrossingChartAt hc hτ hρ (Or.inl ha)
  obtain ⟨hpre, -, hCint, hJTC, hCnhds, hρpl, hρ0, -, hCQ, -, -, -, -⟩ := id hρ
  obtain ⟨-, -, -, hτmaps, -, hτne, -, -, hτfib⟩ := id hτ
  obtain ⟨-, hpe, hep, Pa, Pb, haPa, hτPb, -, -, -, hPa, hPb, -, -, -, -, hsheetA, hsheetB,
    hcarrier, hsignA, hsignB⟩ := he
  set p := ⇑D a with hpdef
  have hCdom : C ⊆ D.domain := hCint.trans interior_subset
  have hρmaps : ∀ w ∈ J ∪ T, ∀ u ∈ Icc (-1 : ℝ) 1, ρ (w, u) ∈ C := fun w hw u hu =>
    hρpl.bijOn.mapsTo ⟨hw, hu⟩
  have hρinj : ∀ w ∈ J ∪ T, ∀ u ∈ Icc (-1 : ℝ) 1, ∀ w' ∈ J ∪ T, ∀ u' ∈ Icc (-1 : ℝ) 1,
      ρ (w, u) = ρ (w', u') → w = w' ∧ u = u' := by
    intro w hw u hu w' hw' u' hu' h
    have h' := hρpl.bijOn.injOn ⟨hw, hu⟩ ⟨hw', hu'⟩ h
    exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
  have hρJT : ∀ w ∈ J ∪ T, ∀ u ∈ Icc (-1 : ℝ) 1, ρ (w, u) ∈ J ∪ T → u = 0 := by
    intro w hw u hu hmem
    have h := hρinj (ρ (w, u)) hmem 0 ⟨by norm_num, by norm_num⟩ w hw u hu
      (hρ0 _ hmem)
    exact h.2.symm
  have hcarrier_pre : ∀ x ∈ D.domain, ⇑D x ∈ hD.singularSet.branchCarrier c → x ∈ J ∪ T := by
    intro x hx hxc
    have hmem : x ∈ hD.branchPreimage c := ⟨hx, hxc⟩
    rwa [hpre] at hmem
  have hcarrier_img : ∀ w ∈ J ∪ T, ⇑D w ∈ hD.singularSet.branchCarrier c := by
    intro w hw
    have hmem : w ∈ hD.branchPreimage c := hpre.symm.subset hw
    exact hmem.2
  have haJT : a ∈ J ∪ T := Or.inl ha
  have hτa : τ a ∈ T := by
    rcases hτmaps haJT with h | h
    · exact absurd (hinj (hJQ h) (hJQ ha) (hτfib a haJT (τ a) (hτmaps haJT) |>.mpr
        (Or.inr rfl)).symm) (hτne a haJT)
    · exact h
  have hτaJT : τ a ∈ J ∪ T := Or.inr hτa
  set Oa := interior (Pa ∩ C) with hOadef
  set Ob := interior (Pb ∩ C) with hObdef
  have haOa : a ∈ Oa := mem_interior_iff_mem_nhds.mpr (Filter.inter_mem hPa (hCnhds a haJT))
  have hτOb : τ a ∈ Ob :=
    mem_interior_iff_mem_nhds.mpr (Filter.inter_mem hPb (hCnhds (τ a) hτaJT))
  have hIcc10 : Icc (-1 : ℝ) 0 ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc le_rfl (by norm_num)
  have hTρcomp : IsCompact (ρ '' (T ×ˢ Icc (-1 : ℝ) 0)) :=
    (hT.prod isCompact_Icc).image_of_continuousOn
      (hρpl.isPiecewiseAffineOn.continuousOn.mono
        (prod_mono subset_union_right hIcc10))
  have hTρC : ρ '' (T ×ˢ Icc (-1 : ℝ) 0) ⊆ C := by
    rintro _ ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
    exact hρmaps t (Or.inr ht) u (hIcc10 hu)
  set K₁ := ⇑D '' (Q \ Oa) with hK₁def
  set K₂ := ⇑D '' (ρ '' (T ×ˢ Icc (-1 : ℝ) 0) \ Ob) with hK₂def
  have hK₁closed : IsClosed K₁ :=
    ((hQ.diff isOpen_interior).image_of_continuousOn
      (D.continuousOn.mono (sdiff_subset.trans hQdom))).isClosed
  have hK₂closed : IsClosed K₂ :=
    ((hTρcomp.diff isOpen_interior).image_of_continuousOn
      (D.continuousOn.mono (sdiff_subset.trans (hTρC.trans hCdom)))).isClosed
  have hpK₁ : p ∉ K₁ := by
    rintro ⟨x, ⟨hxQ, hxOa⟩, hx⟩
    exact hxOa (hinj hxQ (hJQ ha) hx ▸ haOa)
  have hpK₂ : p ∉ K₂ := by
    rintro ⟨x, ⟨⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩, hxOb⟩, hx⟩
    have hxC := hρmaps t (Or.inr ht) u (hIcc10 hu)
    have hxJT : ρ (t, u) ∈ J ∪ T := by
      refine hcarrier_pre _ (hCdom hxC) ?_
      rw [hx]
      exact hcarrier_img a haJT
    have hu0 := hρJT t (Or.inr ht) u (hIcc10 hu) hxJT
    rw [hu0, hρ0 t (Or.inr ht)] at hx hxOb
    rcases (hτfib a haJT t (Or.inr ht)).mp hx.symm with h | h
    · exact Set.disjoint_left.mp hJT ha (h ▸ ht)
    · exact hxOb (h ▸ hτOb)
  set G : Set M := {z | z ∈ W₀ ∧ z ∉ K₁ ∧ z ∉ K₂ ∧ z ∈ e.source ∧
    (z ∈ ⇑D '' Pa ↔ (e z).2.2 = 0) ∧ (z ∈ ⇑D '' Pb ↔ (e z).2.1 = 0) ∧
      (z ∈ hD.singularSet.branchCarrier c ↔ (e z).2 = 0)} with hGdef
  have hG : G ∈ 𝓝 p := by
    filter_upwards [hW₀.mem_nhds haW₀, hK₁closed.isOpen_compl.mem_nhds hpK₁,
      hK₂closed.isOpen_compl.mem_nhds hpK₂, e.open_source.mem_nhds hpe, hsheetA, hsheetB,
      hcarrier] with z h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  have hS : e.target ∩ e.symm ⁻¹' G ∈ 𝓝 (0 : ℝ × ℝ × ℝ) := by
    rw [← hep]
    refine Filter.inter_mem (e.open_target.mem_nhds (e.map_source hpe)) ?_
    refine (e.continuousAt_symm (e.map_source hpe)).preimage_mem_nhds ?_
    rw [e.left_inv hpe]
    exact hG
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hS
  set H : Set (ℝ × ℝ × ℝ) := {q | q.2.1 < 0 ∨ 0 < q.2.2} with hHdef
  have hfst : IsLinearMap ℝ fun q : ℝ × ℝ × ℝ => q.2.1 :=
    ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))).isLinear
  have hsnd : IsLinearMap ℝ fun q : ℝ × ℝ × ℝ => q.2.2 :=
    ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))).isLinear
  have hHball : Metric.ball (0 : ℝ × ℝ × ℝ) r ∩ H =
      (Metric.ball (0 : ℝ × ℝ × ℝ) r ∩ {q | q.2.1 < 0}) ∪
        (Metric.ball (0 : ℝ × ℝ × ℝ) r ∩ {q | 0 < q.2.2}) := by
    rw [hHdef, ofPred_or, inter_union_distrib_left]
  have hq₀ : ((0 : ℝ), -(r / 2), r / 2) ∈ Metric.ball (0 : ℝ × ℝ × ℝ) r := by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt (norm_prod_le_iff.mpr ⟨by simp [(half_pos hr).le],
      norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩) (half_lt_self hr)
    · rw [norm_neg, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    · rw [Real.norm_eq_abs, abs_of_pos (half_pos hr)]
  have hpcH : IsPreconnected (Metric.ball (0 : ℝ × ℝ × ℝ) r ∩ H) := by
    rw [hHball]
    refine IsPreconnected.union ((0 : ℝ), -(r / 2), r / 2)
      ⟨hq₀, show -(r / 2) < 0 by linarith⟩ ⟨hq₀, show (0 : ℝ) < r / 2 by linarith⟩
      ((convex_ball _ _).inter (convex_halfSpace_lt hfst 0)).isPreconnected
      ((convex_ball _ _).inter (convex_halfSpace_gt hsnd 0)).isPreconnected
  have hmemG : ∀ q ∈ Metric.ball (0 : ℝ × ℝ × ℝ) r,
      q ∈ e.target ∧ e.symm q ∈ G := fun q hq => hball hq
  refine ⟨e.symm '' (Metric.ball (0 : ℝ × ℝ × ℝ) r ∩ H), ?_, ?_, ?_, ?_, ⟨τ a, hτa, ?_⟩⟩
  · rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
    exact (hmemG q hq).2.1
  · exact hpcH.image _ (e.continuousOn_symm.mono fun q hq => (hmemG q hq.1).1)
  · refine Set.disjoint_left.mpr ?_
    rintro _ ⟨q, ⟨hq, hqH⟩, rfl⟩ ⟨x, hx, hxz⟩
    obtain ⟨hqt, hGz⟩ := hmemG q hq
    obtain ⟨-, hzK₁, hzK₂, -, hzA, hzB, hzC⟩ := hGz
    have heq : e (e.symm q) = q := e.right_inv hqt
    rcases hx with hxQ | hxT
    · have hxOa : x ∈ Oa := by
        by_contra hxOa
        exact hzK₁ ⟨x, ⟨hxQ, hxOa⟩, hxz⟩
      have hxPaC := interior_subset hxOa
      have hw0 : q.2.2 = 0 := by
        rw [← heq]
        exact hzA.mp ⟨x, hxPaC.1, hxz⟩
      have hxCQ : x ∈ C ∩ (Q ∪ E) := ⟨hxPaC.2, Or.inl hxQ⟩
      rw [hCQ] at hxCQ
      obtain ⟨⟨w, u⟩, ⟨hw, hu⟩, hwu⟩ := hxCQ
      have hv : 0 ≤ q.2.1 := by
        rcases eq_or_lt_of_le hu.1 with h | h
        · have hxw : x = w := by rw [← hwu, show u = 0 from h.symm, hρ0 w hw]
          have hzcar : e.symm q ∈ hD.singularSet.branchCarrier c := by
            rw [← hxz, hxw]
            exact hcarrier_img w hw
          have hz0 := hzC.mp hzcar
          rw [heq] at hz0
          exact le_of_eq (congrArg Prod.fst hz0).symm
        · have hpos := (hsignA x hxPaC.1).mpr ⟨u, ⟨h, hu.2⟩, w, hw, hwu.symm⟩
          rw [hxz, heq] at hpos
          exact hpos.le
      rcases hqH with h | h
      · linarith
      · rw [hw0] at h
        exact lt_irrefl _ h
    · have hxOb : x ∈ Ob := by
        by_contra hxOb
        exact hzK₂ ⟨x, ⟨hxT, hxOb⟩, hxz⟩
      have hxPbC := interior_subset hxOb
      have hv0 : q.2.1 = 0 := by
        rw [← heq]
        exact hzB.mp ⟨x, hxPbC.1, hxz⟩
      obtain ⟨⟨t, u⟩, ⟨ht, hu⟩, hxtu⟩ := hxT
      have hnotpos : ¬0 < q.2.2 := by
        intro hpos
        rw [← heq, ← hxz] at hpos
        obtain ⟨s, hs, w, hw, hxw⟩ := (hsignB x hxPbC.1).mp hpos
        have h := hρinj t (Or.inr ht) u (hIcc10 hu) w hw s ⟨by linarith [hs.1], hs.2⟩
          (hxtu.trans hxw)
        linarith [hu.2, hs.1, h.2]
      rcases hqH with h | h
      · rw [hv0] at h
        exact lt_irrefl _ h
      · exact hnotpos h
  · have hmapsA : MapsTo (fun s : ℝ => (a, -s)) (Icc (0 : ℝ) 1)
        ((J ∪ T) ×ˢ Icc (-1 : ℝ) 1) :=
      fun s hs => ⟨haJT, by linarith [hs.2], by linarith [hs.1]⟩
    have hρA : ContinuousOn (fun s : ℝ => ρ (a, -s)) (Icc (0 : ℝ) 1) :=
      hρpl.isPiecewiseAffineOn.continuousOn.comp (by fun_prop) hmapsA
    have hφA : ContinuousOn (fun s : ℝ => ⇑D (ρ (a, -s))) (Icc (0 : ℝ) 1) :=
      D.continuousOn.comp hρA fun s hs => hCdom (hρpl.bijOn.mapsTo (hmapsA hs))
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hρA0 : ρ (a, -0) = a := by rw [neg_zero, hρ0 a haJT]
    have hW₁ : IsOpen (e.source ∩ e ⁻¹' Metric.ball (0 : ℝ × ℝ × ℝ) r) :=
      e.isOpen_inter_preimage Metric.isOpen_ball
    have hpW₁ : p ∈ e.source ∩ e ⁻¹' Metric.ball (0 : ℝ × ℝ × ℝ) r :=
      ⟨hpe, by rw [mem_preimage, hep]; exact Metric.mem_ball_self hr⟩
    have hevent : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] 0, s ∈ Icc (0 : ℝ) 1 ∧
        ⇑D (ρ (a, -s)) ∈ e.source ∩ e ⁻¹' Metric.ball (0 : ℝ × ℝ × ℝ) r ∧ ρ (a, -s) ∈ Pa := by
      refine Filter.inter_mem (s := Icc (0 : ℝ) 1)
        (t := {s : ℝ | ⇑D (ρ (a, -s)) ∈ e.source ∩ e ⁻¹' Metric.ball (0 : ℝ × ℝ × ℝ) r ∧
          ρ (a, -s) ∈ Pa}) self_mem_nhdsWithin
        (Filter.inter_mem (s := {s : ℝ | ⇑D (ρ (a, -s)) ∈ e.source ∩ e ⁻¹' Metric.ball (0 : ℝ × ℝ × ℝ) r})
          (t := {s : ℝ | ρ (a, -s) ∈ Pa}) ?_ ?_)
      · exact (hφA 0 h0).preimage_mem_nhdsWithin (by
          change e.source ∩ e ⁻¹' Metric.ball (0 : ℝ × ℝ × ℝ) r ∈ 𝓝 (⇑D (ρ (a, -0)))
          rw [hρA0]
          exact hW₁.mem_nhds hpW₁)
      · exact (hρA 0 h0).preimage_mem_nhdsWithin (by
          rw [hρA0]
          exact hPa)
    intro ε hε
    obtain ⟨s, hs, hsI, ⟨hse, hsb⟩, hsPa⟩ :=
      exists_mem_Ioo_of_eventually_nhdsWithin_Icc hevent ε hε
    refine ⟨s, hs, e (⇑D (ρ (a, -s))), ⟨hsb, ?_⟩, e.left_inv hse⟩
    obtain ⟨-, hGz⟩ := hmemG _ hsb
    rw [e.left_inv hse] at hGz
    obtain ⟨-, -, -, -, hzA, -, hzC⟩ := hGz
    have hsI' : -s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hsI.2], by linarith [hs.1]⟩
    have hw0 : (e (⇑D (ρ (a, -s)))).2.2 = 0 := hzA.mp ⟨_, hsPa, rfl⟩
    have hnotpos : ¬0 < (e (⇑D (ρ (a, -s)))).2.1 := by
      intro hpos
      obtain ⟨s', hs', w, hw, hxw⟩ := (hsignA _ hsPa).mp hpos
      have h := hρinj a haJT (-s) hsI' w hw s' ⟨by linarith [hs'.1], hs'.2⟩ hxw
      linarith [hs.1, hs'.1, h.2]
    have hne : (e (⇑D (ρ (a, -s)))).2.1 ≠ 0 := by
      intro hv0
      have hz0 : (e (⇑D (ρ (a, -s)))).2 = 0 := Prod.ext hv0 hw0
      have hmemJT := hcarrier_pre _ (hCdom (hρmaps a haJT (-s) hsI')) (hzC.mpr hz0)
      have := hρJT a haJT (-s) hsI' hmemJT
      linarith [hs.1]
    exact Or.inl (lt_of_le_of_ne (not_lt.mp hnotpos) hne)
  · have hmapsB : MapsTo (fun s : ℝ => (τ a, s)) (Icc (0 : ℝ) 1)
        ((J ∪ T) ×ˢ Icc (-1 : ℝ) 1) :=
      fun s hs => ⟨hτaJT, by linarith [hs.1], hs.2⟩
    have hρB : ContinuousOn (fun s : ℝ => ρ (τ a, s)) (Icc (0 : ℝ) 1) :=
      hρpl.isPiecewiseAffineOn.continuousOn.comp (by fun_prop) hmapsB
    have hφB : ContinuousOn (fun s : ℝ => ⇑D (ρ (τ a, s))) (Icc (0 : ℝ) 1) :=
      D.continuousOn.comp hρB fun s hs => hCdom (hρpl.bijOn.mapsTo (hmapsB hs))
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hρB0 : ρ (τ a, 0) = τ a := hρ0 (τ a) hτaJT
    have hDτ : ⇑D (τ a) = p := ((hτfib a haJT (τ a) hτaJT).mpr (Or.inr rfl)).symm
    have hW₁ : IsOpen (e.source ∩ e ⁻¹' Metric.ball (0 : ℝ × ℝ × ℝ) r) :=
      e.isOpen_inter_preimage Metric.isOpen_ball
    have hpW₁ : p ∈ e.source ∩ e ⁻¹' Metric.ball (0 : ℝ × ℝ × ℝ) r :=
      ⟨hpe, by rw [mem_preimage, hep]; exact Metric.mem_ball_self hr⟩
    have hevent : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] 0, s ∈ Icc (0 : ℝ) 1 ∧
        ⇑D (ρ (τ a, s)) ∈ e.source ∩ e ⁻¹' Metric.ball (0 : ℝ × ℝ × ℝ) r ∧
          ρ (τ a, s) ∈ Pb := by
      refine Filter.inter_mem (s := Icc (0 : ℝ) 1)
        (t := {s : ℝ | ⇑D (ρ (τ a, s)) ∈ e.source ∩ e ⁻¹' Metric.ball (0 : ℝ × ℝ × ℝ) r ∧
          ρ (τ a, s) ∈ Pb}) self_mem_nhdsWithin
        (Filter.inter_mem (s := {s : ℝ | ⇑D (ρ (τ a, s)) ∈ e.source ∩ e ⁻¹' Metric.ball (0 : ℝ × ℝ × ℝ) r})
          (t := {s : ℝ | ρ (τ a, s) ∈ Pb}) ?_ ?_)
      · exact (hφB 0 h0).preimage_mem_nhdsWithin (by
          change e.source ∩ e ⁻¹' Metric.ball (0 : ℝ × ℝ × ℝ) r ∈ 𝓝 (⇑D (ρ (τ a, 0)))
          rw [hρB0, hDτ]
          exact hW₁.mem_nhds hpW₁)
      · exact (hρB 0 h0).preimage_mem_nhdsWithin (by
          rw [hρB0]
          exact hPb)
    intro ε hε
    obtain ⟨s, hs, hsI, ⟨hse, hsb⟩, hsPb⟩ :=
      exists_mem_Ioo_of_eventually_nhdsWithin_Icc hevent ε hε
    refine ⟨s, hs, e (⇑D (ρ (τ a, s))), ⟨hsb, ?_⟩, e.left_inv hse⟩
    exact Or.inr ((hsignB _ hsPb).mpr ⟨s, ⟨hs.1, hsI.2⟩, τ a, hτaJT, rfl⟩)

end NormalSingularCellData

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/AdaptedCapSide.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/AdaptedCleanCap.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

namespace NormalSingularCellData

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}

theorem exists_adaptedCleanCap_of_disjoint_innermost_cleanDisk [T2Space M]
    [HasGroupoid M (plGroupoid 3)]
    (hD : NormalSingularCellData D BdM B)
    {c : hD.singularSet.Branch} (hc : ¬hD.singularSet.IsBoundaryBranch c)
    {J T Q E : Set (EuclideanSpace ℝ (Fin 2))}
    {k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hJ : IsPLSphere 1 J) (hT : IsPLSphere 1 T) (hJT : Disjoint J T)
    (hpre : hD.branchPreimage c = J ∪ T)
    (hQ : IsPLBall 2 Q) (hQsub : Q ⊆ interior D.domain) (hfrontQ : frontier Q = J)
    (hclean : doublePointPreimage (⇑D) D.domain ∩ Q = J) (hinj : InjOn (⇑D) Q)
    (hE : IsPLBall 2 E) (hfrontE : frontier E = T)
    (hk : IsPLHomeomorphOn k E Q) (hkT : k '' T = J) (hkcompat : EqOn (⇑D) (⇑D ∘ k) T)
    (hdisjoint : Disjoint Q E)
    {V : Set M} (hV : IsOpen V) (hQV : ⇑D '' Q ⊆ V) (hVBd : Disjoint V BdM) :
    ∃ (E' : Set (EuclideanSpace ℝ (Fin 2))) (Δ : SingularTwoCell M),
      IsPLBall 2 E' ∧ E ⊆ interior E' ∧ E' ⊆ interior D.domain ∧ Disjoint Q E' ∧
        (E' \ E) ∩ doublePointPreimage (⇑D) D.domain = ∅ ∧
          Δ.domain = E' ∧ InjOn (⇑Δ) E' ∧ ⇑Δ '' E' ⊆ V ∧ EqOn (⇑Δ) (⇑D) (frontier E') ∧
            ⇑Δ '' E' ∩ ⇑D '' D.domain = ⇑D '' frontier E' := by
  classical
  let _ := hVBd
  subst hfrontQ hfrontE
  set J := frontier Q with hJdef
  set T := frontier E with hTdef
  have hQdom : Q ⊆ D.domain := hQsub.trans interior_subset
  have hQclosed : IsClosed Q := hQ.isPolyhedron.isCompact.isClosed
  have hEclosed : IsClosed E := hE.isPolyhedron.isCompact.isClosed
  have hJQ : J ⊆ Q := hQclosed.frontier_subset
  have hTE : T ⊆ E := hEclosed.frontier_subset
  have hJcomp : IsCompact J := hJ.isPolyhedron.isCompact
  have hTcomp : IsCompact T := hT.isPolyhedron.isCompact
  have hTpoly : IsPolyhedron T := hT.isPolyhedron
  have hJTint : J ∪ T ⊆ interior D.domain := by
    rw [← hpre]
    exact hD.branchPreimage_subset_interior_of_not_boundaryBranch hc
  have hEint : E ⊆ interior D.domain :=
    isPLBall_subset_interior_of_frontier_subset_interior hE D.isPLBall_domain
      fun x hx => hJTint (Or.inr hx)
  have hcarrier_pre : ∀ x ∈ D.domain, ⇑D x ∈ hD.singularSet.branchCarrier c → x ∈ J ∪ T := by
    intro x hx hxc
    have hmem : x ∈ hD.branchPreimage c := ⟨hx, hxc⟩
    rwa [hpre] at hmem
  have hcarrier_img : ∀ w ∈ J ∪ T, ⇑D w ∈ hD.singularSet.branchCarrier c := by
    intro w hw
    have hmem : w ∈ hD.branchPreimage c := hpre.symm.subset hw
    exact hmem.2
  have hdpp_of_ne : ∀ x ∈ D.domain, ∀ y ∈ D.domain, x ≠ y → ⇑D x = ⇑D y →
      x ∈ doublePointPreimage (⇑D) D.domain := fun x hx y hy hxy h =>
    ⟨hx, x, hx, y, hy, hxy, rfl, h.symm⟩
  have hkQ : ∀ x ∈ E, k x ∈ Q := fun x hx => hk.bijOn.mapsTo hx
  obtain ⟨C, ρ, hρ, hρJE, hρTQ⟩ :=
    hD.exists_isTwoSidedBranchCollar_of_branchPreimage_eq_union hc hpre hQ rfl hE rfl hdisjoint
  obtain ⟨τ, hτ⟩ := hD.exists_isBranchDeckInvolution_of_branchPreimage_eq c hpre
  obtain ⟨-, -, hCint, -, hCnhds, hρpl, hρ0, hCdpp, hCQ, -, -, -, -⟩ := id hρ
  have hCdom : C ⊆ D.domain := hCint.trans interior_subset
  have hI : ∀ u ∈ Icc (-1 : ℝ) 0, u ∈ Icc (-1 : ℝ) 1 := fun u hu =>
    ⟨hu.1, by linarith [hu.2]⟩
  have hρmaps : ∀ w ∈ J ∪ T, ∀ u ∈ Icc (-1 : ℝ) 1, ρ (w, u) ∈ C := fun w hw u hu =>
    hρpl.bijOn.mapsTo ⟨hw, hu⟩
  have hρdom : ∀ w ∈ J ∪ T, ∀ u ∈ Icc (-1 : ℝ) 1, ρ (w, u) ∈ D.domain := fun w hw u hu =>
    hCdom (hρmaps w hw u hu)
  have hρinj : ∀ w ∈ J ∪ T, ∀ u ∈ Icc (-1 : ℝ) 1, ∀ w' ∈ J ∪ T, ∀ u' ∈ Icc (-1 : ℝ) 1,
      ρ (w, u) = ρ (w', u') → w = w' ∧ u = u' := by
    intro w hw u hu w' hw' u' hu' h
    have h' := hρpl.bijOn.injOn ⟨hw, hu⟩ ⟨hw', hu'⟩ h
    exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
  have hρdpp : ∀ w ∈ J ∪ T, ∀ u ∈ Icc (-1 : ℝ) 1,
      ρ (w, u) ∈ doublePointPreimage (⇑D) D.domain → u = 0 := by
    intro w hw u hu hd
    have hmem : ρ (w, u) ∈ J ∪ T := hCdpp.subset ⟨hd, hρmaps w hw u hu⟩
    exact (hρinj (ρ (w, u)) hmem 0 ⟨by norm_num, by norm_num⟩ w hw u hu (hρ0 _ hmem)).2.symm
  have hρTQ' : ∀ t ∈ T, ∀ u ∈ Icc (-1 : ℝ) 1, ρ (t, u) ∉ Q := fun t ht u hu hq =>
    Set.disjoint_left.mp hρTQ ⟨(t, u), ⟨ht, hu⟩, rfl⟩ hq
  have hρJE' : ∀ j ∈ J, ∀ u ∈ Icc (-1 : ℝ) 1, ρ (j, u) ∉ E := fun j hj u hu he =>
    Set.disjoint_left.mp hρJE ⟨(j, u), ⟨hj, hu⟩, rfl⟩ he
  have hρinside : ∀ w ∈ J ∪ T, ∀ u ∈ Icc (-1 : ℝ) 1, ρ (w, u) ∈ Q ∪ E → 0 ≤ u := by
    intro w hw u hu hmem
    have hCQE : ρ (w, u) ∈ C ∩ (Q ∪ E) := ⟨hρmaps w hw u hu, hmem⟩
    rw [hCQ] at hCQE
    obtain ⟨⟨w', u'⟩, ⟨hw', hu'⟩, heq⟩ := hCQE
    have h := hρinj w' hw' u' ⟨by linarith [hu'.1], hu'.2⟩ w hw u hu heq
    linarith [hu'.1, h.2]
  have hρoutside : ∀ w ∈ J ∪ T, ∀ u ∈ Icc (-1 : ℝ) 1, 0 ≤ u → ρ (w, u) ∈ Q ∪ E := by
    intro w hw u hu hu0
    have hmem : ρ (w, u) ∈ C ∩ (Q ∪ E) := by
      rw [hCQ]
      exact ⟨(w, u), ⟨hw, hu0, hu.2⟩, rfl⟩
    exact hmem.2
  have hρTE : ∀ t ∈ T, ∀ u ∈ Icc (-1 : ℝ) 1, ρ (t, u) ∈ E ↔ 0 ≤ u := by
    intro t ht u hu
    refine ⟨fun h => hρinside t (Or.inr ht) u hu (Or.inr h), fun h => ?_⟩
    rcases hρoutside t (Or.inr ht) u hu h with hq | he
    · exact absurd hq (hρTQ' t ht u hu)
    · exact he
  have hρJQ : ∀ j ∈ J, ∀ u ∈ Icc (-1 : ℝ) 1, ρ (j, u) ∈ Q ↔ 0 ≤ u := by
    intro j hj u hu
    refine ⟨fun h => hρinside j (Or.inl hj) u hu (Or.inl h), fun h => ?_⟩
    rcases hρoutside j (Or.inl hj) u hu h with hq | he
    · exact hq
    · exact absurd he (hρJE' j hj u hu)
  have hρcont : ContinuousOn ρ ((J ∪ T) ×ˢ Icc (-1 : ℝ) 1) :=
    hρpl.isPiecewiseAffineOn.continuousOn
  have hDρcont : ContinuousOn (fun p => ⇑D (ρ p)) ((J ∪ T) ×ˢ Icc (-1 : ℝ) 1) :=
    D.continuousOn.comp hρcont fun p hp => hCdom (hρpl.bijOn.mapsTo hp)
  obtain ⟨sa, hsa, hsa1, hsaC⟩ := exists_pos_forall_prod_Icc_mem_of_isCompact
    (hJcomp.union hTcomp) hρcont isOpen_interior fun x hx => by
      rw [hρ0 x hx]
      exact mem_interior_iff_mem_nhds.mpr (hCnhds x hx)
  obtain ⟨sb, hsb, -, hsbV⟩ := exists_pos_forall_prod_Icc_mem_of_isCompact
    hTcomp (hDρcont.mono (prod_mono subset_union_right Subset.rfl)) hV fun t ht => by
      rw [hρ0 t (Or.inr ht), hkcompat ht]
      exact hQV ⟨k t, hkQ t (hTE ht), rfl⟩
  set s₀ := min sa sb with hs₀def
  have hs₀ : 0 < s₀ := lt_min hsa hsb
  have hs₀a : s₀ ≤ sa := min_le_left _ _
  have hs₀b : s₀ ≤ sb := min_le_right _ _
  have hs₀1 : s₀ ≤ 1 := hs₀a.trans hsa1
  have hs₀C : ∀ w ∈ J ∪ T, ∀ u ∈ Icc (-s₀) s₀, ρ (w, u) ∈ interior C := fun w hw u hu =>
    hsaC w hw u ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hs₀V : ∀ t ∈ T, ∀ u ∈ Icc (-s₀) s₀, ⇑D (ρ (t, u)) ∈ V := fun t ht u hu =>
    hsbV t ht u ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hρT : IsPLHomeomorphOn ρ (T ×ˢ Icc (-1 : ℝ) 1) (ρ '' (T ×ˢ Icc (-1 : ℝ) 1)) :=
    hρpl.restrict (hTpoly.prod isHPolytope_Icc.isPolyhedron)
      (prod_mono subset_union_right Subset.rfl)
  have hout : ρ '' (T ×ˢ Icc (-1 : ℝ) 0) ∩ E = T := by
    apply Subset.antisymm
    · rintro _ ⟨⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩, hEt⟩
      have hu0 : u = 0 := le_antisymm hu.2 ((hρTE t ht u (hI u hu)).mp hEt)
      rw [hu0, hρ0 t (Or.inr ht)]
      exact ht
    · intro t ht
      exact ⟨⟨(t, 0), ⟨ht, by norm_num, le_rfl⟩, hρ0 t (Or.inr ht)⟩, hTE ht⟩
  obtain ⟨hE₂ball, hE₂front, hEE₂⟩ := isPLBall_union_image_outerCollar hE hρT
    (fun x hx => hρ0 x (Or.inr hx)) hout hs₀ hs₀1
  have hs₁ : 0 < s₀ / 2 := half_pos hs₀
  have hs₁1 : s₀ / 2 ≤ 1 := by linarith
  obtain ⟨hE'ball, hE'front, hEE'⟩ := isPLBall_union_image_outerCollar hE hρT
    (fun x hx => hρ0 x (Or.inr hx)) hout hs₁ hs₁1
  set A₂ := ρ '' (T ×ˢ Icc (-s₀) 0) with hA₂def
  set A' := ρ '' (T ×ˢ Icc (-(s₀ / 2)) 0) with hA'def
  have hA₂I : ∀ u ∈ Icc (-s₀) 0, u ∈ Icc (-1 : ℝ) 1 := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hA'I : ∀ u ∈ Icc (-(s₀ / 2)) 0, u ∈ Icc (-s₀) 0 := fun u hu =>
    ⟨by linarith [hu.1], hu.2⟩
  have hA'A₂ : A' ⊆ A₂ := image_mono (prod_mono Subset.rfl fun u hu => hA'I u hu)
  have hE'E₂ : E ∪ A' ⊆ interior (E ∪ A₂) := by
    rintro x (hx | ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩)
    · exact hEE₂ hx
    · have hmem : ρ (t, u) ∈ E ∪ A₂ := Or.inr ⟨(t, u), ⟨ht, hA'I u hu⟩, rfl⟩
      refine (mem_interior_iff_notMem_frontier hmem).mpr ?_
      rw [hE₂front]
      rintro ⟨⟨t', u'⟩, ⟨ht', hu'⟩, heq⟩
      have hu'' : u' = -s₀ := hu'
      have h := hρinj t' (Or.inr ht') u' ⟨by linarith, by linarith⟩ t (Or.inr ht) u
        (hA₂I u (hA'I u hu)) heq
      linarith [hu.1, h.2]
  have hTIcc : IsPolyhedron (T ×ˢ Icc (-s₀) 0) := hTpoly.prod isHPolytope_Icc.isPolyhedron
  have hA₂sub : T ×ˢ Icc (-s₀) 0 ⊆ T ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono Subset.rfl fun u hu => hA₂I u hu
  have hA₂poly : IsPolyhedron A₂ :=
    hTIcc.image_of_isPiecewiseAffineOn
      (hρT.isPiecewiseAffineOn.mono_of_isPolyhedron hTIcc hA₂sub)
      (hρT.bijOn.injOn.mono hA₂sub)
  have hA₂dom : A₂ ⊆ D.domain := by
    rintro _ ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
    exact hρdom t (Or.inr ht) u (hA₂I u hu)
  have hA₂C : A₂ ⊆ C := by
    rintro _ ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
    exact hρmaps t (Or.inr ht) u (hA₂I u hu)
  have hEA₂ : E ∩ A₂ ⊆ T := by
    rintro x ⟨hxE, ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩⟩
    have hu0 : u = 0 := le_antisymm hu.2 ((hρTE t ht u (hA₂I u hu)).mp hxE)
    rw [hu0, hρ0 t (Or.inr ht)]
    exact ht
  obtain ⟨β, hβpl, hβE, hβA⟩ : ∃ β : EuclideanSpace ℝ (Fin 2) → M,
      IsPLOn 2 3 β (E ∪ A₂) ∧ EqOn β (⇑D ∘ k) E ∧ EqOn β (⇑D) A₂ := by
    have hf : IsPLOn 2 3 (⇑D ∘ k) E :=
      isPLOn_comp_isPiecewiseAffineOn_of_mapsTo D.isPLOn hk.isPiecewiseAffineOn
        fun x hx => hQdom (hkQ x hx)
    have hg : IsPLOn 2 3 (⇑D) A₂ := D.isPLOn.mono_of_isPolyhedron hA₂poly hA₂dom
    have hfg : EqOn (⇑D ∘ k) (⇑D) (E ∩ A₂) := fun x hx => (hkcompat (hEA₂ hx)).symm
    refine ⟨_, hf.piecewise_of_isClosed hg hEclosed hA₂poly.isClosed hfg,
      fun x hx => ite_eq_left hx, fun x hx => ?_⟩
    by_cases hxE : x ∈ E
    · exact (ite_eq_left hxE).trans (hfg ⟨hxE, hx⟩)
    · exact ite_eq_right hxE
  have hβT : ∀ t ∈ T, β t = ⇑D t := fun t ht => (hβE (hTE ht)).trans (hkcompat ht).symm
  have hβk : ∀ t ∈ E, β t = ⇑D (k t) := fun t ht => hβE ht
  have hβEinj : InjOn β E := by
    intro x hx y hy hxy
    rw [hβE hx, hβE hy] at hxy
    exact hk.bijOn.injOn hx hy (hinj (hkQ x hx) (hkQ y hy) hxy)
  have hA₂dpp : ∀ y ∈ A₂, y ∈ doublePointPreimage (⇑D) D.domain → y ∈ E := by
    rintro _ ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩ hd
    rw [hρdpp t (Or.inr ht) u (hA₂I u hu) hd, hρ0 t (Or.inr ht)]
    exact hTE ht
  have hA₂Q : ∀ y ∈ A₂, y ∉ Q := by
    rintro _ ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
    exact hρTQ' t ht u (hA₂I u hu)
  have hβinj : InjOn β (E ∪ A₂) := by
    have hmixed : ∀ x ∈ E, ∀ y ∈ A₂, y ∉ E → β x ≠ β y := by
      intro x hx y hy hyE hxy
      rw [hβE hx, hβA hy] at hxy
      have hne : y ≠ k x := fun h => hA₂Q y hy (by rw [h]; exact hkQ x hx)
      exact hyE (hA₂dpp y hy (hdpp_of_ne y (hA₂dom hy) (k x) (hQdom (hkQ x hx)) hne
        hxy.symm))
    intro x hx y hy hxy
    by_cases hxE : x ∈ E <;> by_cases hyE : y ∈ E
    · exact hβEinj hxE hyE hxy
    · exact absurd hxy (hmixed x hxE y (hy.resolve_left hyE) hyE)
    · exact absurd hxy.symm (hmixed y hyE x (hx.resolve_left hxE) hxE)
    · have hxA := hx.resolve_left hxE
      have hyA := hy.resolve_left hyE
      rw [hβA hxA, hβA hyA] at hxy
      by_contra hne
      exact hxE (hA₂dpp x hxA (hdpp_of_ne x (hA₂dom hxA) y (hA₂dom hyA) hne hxy))
  have hβV : β '' (E ∪ A₂) ⊆ V := by
    rintro _ ⟨x, hx | hx, rfl⟩
    · rw [hβE hx]
      exact hQV ⟨k x, hkQ x hx, rfl⟩
    · rw [hβA hx]
      obtain ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩ := hx
      exact hs₀V t ht u ⟨hu.1, by linarith [hu.2]⟩
  obtain ⟨prism, b, hPcont, hPinj, hPV, hPnhds, hPcenter, hbmaps, hbpa, hbβ, hPpl⟩ :=
    exists_centeredPrism_of_isPLOn hE'ball hE₂ball hE'E₂ hβpl hβinj hV hβV
  set N := prism '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) with hNdef
  set Lo := prism '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 0) with hLodef
  set Up := prism '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1) with hUpdef
  set Ce := prism '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ {(0 : ℝ)}) with hCedef
  have hstdc : IsCompact (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) := Convexity.StdSimplex.isCompact_coordinateSet ℝ (Fin 3)
  have hLoclosed : IsClosed Lo :=
    ((hstdc.prod isCompact_Icc).image_of_continuousOn
      (hPcont.mono (prod_mono Subset.rfl (Icc_subset_Icc le_rfl (by norm_num))))).isClosed
  have hUpclosed : IsClosed Up :=
    ((hstdc.prod isCompact_Icc).image_of_continuousOn
      (hPcont.mono (prod_mono Subset.rfl (Icc_subset_Icc (by norm_num) le_rfl)))).isClosed
  have hNLoUp : N = Lo ∪ Up := by
    rw [hNdef, hLodef, hUpdef, ← image_union, ← prod_union,
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  have hLoUp : ∀ z ∈ Lo, z ∈ Up → z ∈ Ce := by
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hpq⟩
    have hpq' := hPinj ⟨hq.1, by linarith [hq.2.1], hq.2.2⟩
      ⟨hp.1, hp.2.1, by linarith [hp.2.2]⟩ hpq
    have h1 : q.2 = p.2 := congrArg Prod.snd hpq'
    refine ⟨p, ⟨hp.1, ?_⟩, rfl⟩
    change p.2 = 0
    linarith [hp.2.2, hq.2.1]
  have hCeβ : Ce ⊆ β '' (E ∪ A₂) := by
    rw [hPcenter]
    exact inter_subset_left
  have hsplit : ∀ S : Set M, IsPreconnected S → S ⊆ N → Disjoint S Ce →
      S ⊆ Upᶜ ∨ S ⊆ Loᶜ := by
    intro S hS hSN hSCe
    refine isPreconnected_iff_subset_of_disjoint.mp hS _ _ hUpclosed.isOpen_compl
      hLoclosed.isOpen_compl ?_ ?_
    · intro z hz
      by_cases hzU : z ∈ Up
      · by_cases hzL : z ∈ Lo
        · exact absurd (hLoUp z hzL hzU) (Set.disjoint_left.mp hSCe hz)
        · exact Or.inr hzL
      · exact Or.inl hzU
    · refine Set.eq_empty_iff_forall_notMem.mpr ?_
      rintro z ⟨hz, hzU, hzL⟩
      have hzN : z ∈ Lo ∪ Up := by
        rw [← hNLoUp]
        exact hSN hz
      rcases hzN with h | h
      · exact hzL h
      · exact hzU h
  have hsame : ∀ S : Set M, IsPreconnected S → S ⊆ N → Disjoint S Ce → ∀ O : Set M,
      O ⊆ N → (S ∩ O).Nonempty → (O ⊆ Upᶜ → S ⊆ Upᶜ) ∧ (O ⊆ Loᶜ → S ⊆ Loᶜ) := by
    intro S hS hSN hSCe O hON hSO
    obtain ⟨z, hzS, hzO⟩ := hSO
    have hzN : z ∈ Lo ∪ Up := by
      rw [← hNLoUp]
      exact hSN hzS
    rcases hsplit S hS hSN hSCe with h | h
    · refine ⟨fun _ => h, fun hO => ?_⟩
      rcases hzN with hz | hz
      · exact absurd hz (hO hzO)
      · exact absurd hz (h hzS)
    · refine ⟨fun hO => ?_, fun _ => h⟩
      rcases hzN with hz | hz
      · exact absurd hz (h hzS)
      · exact absurd hz (hO hzO)
  obtain ⟨a₀, ha₀⟩ := hJ.nonempty
  have ha₀' : a₀ ∈ k '' T := by
    rw [hkT]
    exact ha₀
  obtain ⟨t₀, ht₀, hkt₀⟩ := ha₀'
  have hDa₀ : ⇑D a₀ ∈ interior N := by
    rw [← hkt₀, ← hβk t₀ (hTE ht₀)]
    exact mem_interior_iff_mem_nhds.mpr (hPnhds t₀ (Or.inl (hTE ht₀)))
  obtain ⟨O, hOW, hOpc, hOdisj, hgermA, b₀, hb₀, hgermB⟩ :=
    hD.exists_isPreconnected_sideGerm_of_isTwoSidedBranchCollar hc hτ hρ hJT hTcomp
      hQ.isPolyhedron.isCompact hQdom hJQ hinj ha₀ isOpen_interior hDa₀
  have hβsub : β '' (E ∪ A₂) ⊆ ⇑D '' (Q ∪ ρ '' (T ×ˢ Icc (-1 : ℝ) 0)) := by
    rintro _ ⟨x, hx | hx, rfl⟩
    · rw [hβE hx]
      exact ⟨k x, Or.inl (hkQ x hx), rfl⟩
    · rw [hβA hx]
      obtain ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩ := hx
      exact ⟨ρ (t, u), Or.inr ⟨(t, u), ⟨ht, by linarith [hu.1], hu.2⟩, rfl⟩, rfl⟩
  have hON : O ⊆ N := hOW.trans interior_subset
  have hOCe : Disjoint O Ce := hOdisj.mono_right (hCeβ.trans hβsub)
  have hOside := hsplit O hOpc hON hOCe
  have hJTN : ∀ w ∈ J ∪ T, (fun p => ⇑D (ρ p)) (w, 0) ∈ interior N := by
    rintro w (hw | hw)
    · change ⇑D (ρ (w, 0)) ∈ interior N
      rw [hρ0 w (Or.inl hw)]
      have hw' : w ∈ k '' T := by
        rw [hkT]
        exact hw
      obtain ⟨t, ht, rfl⟩ := hw'
      rw [← hβk t (hTE ht)]
      exact mem_interior_iff_mem_nhds.mpr (hPnhds t (Or.inl (hTE ht)))
    · change ⇑D (ρ (w, 0)) ∈ interior N
      rw [hρ0 w (Or.inr hw), ← hβT w hw]
      exact mem_interior_iff_mem_nhds.mpr (hPnhds w (Or.inl (hTE hw)))
  obtain ⟨ε₀, hε₀, -, hε₀N⟩ := exists_pos_forall_prod_Icc_mem_of_isCompact
    (hJcomp.union hTcomp) hDρcont isOpen_interior hJTN
  set ε := min ε₀ s₀ with hεdef
  have hε : 0 < ε := lt_min hε₀ hs₀
  have hεε₀ : ε ≤ ε₀ := min_le_left _ _
  have hεs₀ : ε ≤ s₀ := min_le_right _ _
  set A₁ := (fun p => ⇑D (ρ p)) '' (J ×ˢ Ico (-ε) 0) with hA₁def
  set Ain := (fun p => ⇑D (ρ p)) '' (T ×ˢ Ioc 0 ε) with hAindef
  have hIcoI : ∀ u ∈ Ico (-ε) 0, u ∈ Icc (-1 : ℝ) 1 := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hIocI : ∀ u ∈ Ioc 0 ε, u ∈ Icc (-1 : ℝ) 1 := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hA₁pc : IsPreconnected A₁ :=
    ((IsPLSphere.isConnected (n := 0) hJ).isPreconnected.prod
      (convex_Ico (-ε) (0 : ℝ)).isPreconnected).image _
      (hDρcont.mono (prod_mono subset_union_left fun u hu => hIcoI u hu))
  have hAinpc : IsPreconnected Ain :=
    ((IsPLSphere.isConnected (n := 0) hT).isPreconnected.prod
      (convex_Ioc (0 : ℝ) ε).isPreconnected).image _
      (hDρcont.mono (prod_mono subset_union_right fun u hu => hIocI u hu))
  have hA₁N : A₁ ⊆ N := by
    rintro _ ⟨⟨j, u⟩, ⟨hj, hu⟩, rfl⟩
    exact interior_subset (hε₀N j (Or.inl hj) u ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hAinN : Ain ⊆ N := by
    rintro _ ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
    exact interior_subset (hε₀N t (Or.inr ht) u ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hfarDPP : ∀ x ∈ D.domain, x ∉ Q ∪ ρ '' (T ×ˢ Icc (-1 : ℝ) 0) →
      ⇑D x ∈ ⇑D '' (Q ∪ ρ '' (T ×ˢ Icc (-1 : ℝ) 0)) →
        x ∈ doublePointPreimage (⇑D) D.domain := by
    rintro x hx hxn ⟨y, hy, hyx⟩
    have hydom : y ∈ D.domain := by
      rcases hy with hy | ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      · exact hQdom hy
      · exact hρdom t (Or.inr ht) u (hI u hu)
    exact hdpp_of_ne x hx y hydom (fun h => hxn (by rw [h]; exact hy)) hyx.symm
  have hA₁Ce : Disjoint A₁ Ce := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨⟨j, u⟩, ⟨hj, hu⟩, rfl⟩ hCe
    have huI := hIcoI u hu
    have hnot : ρ (j, u) ∉ Q ∪ ρ '' (T ×ˢ Icc (-1 : ℝ) 0) := by
      rintro (hq | ⟨⟨t, u'⟩, ⟨ht, hu'⟩, heq⟩)
      · have := (hρJQ j hj u huI).mp hq
        linarith [hu.2]
      · have h := hρinj t (Or.inr ht) u' (hI u' hu') j (Or.inl hj) u huI heq
        exact Set.disjoint_left.mp hJT hj (by rw [← h.1]; exact ht)
    have hd := hfarDPP (ρ (j, u)) (hρdom j (Or.inl hj) u huI) hnot (hβsub (hCeβ hCe))
    have := hρdpp j (Or.inl hj) u huI hd
    linarith [hu.2]
  have hAinCe : Disjoint Ain Ce := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩ hCe
    have huI := hIocI u hu
    have hnot : ρ (t, u) ∉ Q ∪ ρ '' (T ×ˢ Icc (-1 : ℝ) 0) := by
      rintro (hq | ⟨⟨t', u'⟩, ⟨ht', hu'⟩, heq⟩)
      · exact hρTQ' t ht u huI hq
      · have h := hρinj t' (Or.inr ht') u' (hI u' hu') t (Or.inr ht) u huI heq
        linarith [hu.1, hu'.2, h.2]
    have hd := hfarDPP (ρ (t, u)) (hρdom t (Or.inr ht) u huI) hnot (hβsub (hCeβ hCe))
    have := hρdpp t (Or.inr ht) u huI hd
    linarith [hu.1]
  have hA₁O : (A₁ ∩ O).Nonempty := by
    obtain ⟨s, hs, hsO⟩ := hgermA ε hε
    exact ⟨_, ⟨(a₀, -s), ⟨ha₀, by linarith [hs.2], by linarith [hs.1]⟩, rfl⟩, hsO⟩
  have hAinO : (Ain ∩ O).Nonempty := by
    obtain ⟨s, hs, hsO⟩ := hgermB ε hε
    exact ⟨_, ⟨(b₀, s), ⟨hb₀, hs.1, hs.2.le⟩, rfl⟩, hsO⟩
  obtain ⟨σ, hσ, hσA₁, hσAin⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ p ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3), ∀ t ∈ Ioc (0 : ℝ) 1, prism (p, σ * t) ∉ A₁) ∧
        ∀ p ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3), ∀ t ∈ Ioc (0 : ℝ) 1, prism (p, σ * t) ∉ Ain := by
    rcases hOside with hO | hO
    · refine ⟨1, Or.inl rfl, fun p hp t ht hmem => ?_, fun p hp t ht hmem => ?_⟩
      · exact (hsame A₁ hA₁pc hA₁N hA₁Ce O hON hA₁O).1 hO hmem
          ⟨(p, 1 * t), ⟨hp, by rw [one_mul]; exact ht.1.le, by rw [one_mul]; exact ht.2⟩, rfl⟩
      · exact (hsame Ain hAinpc hAinN hAinCe O hON hAinO).1 hO hmem
          ⟨(p, 1 * t), ⟨hp, by rw [one_mul]; exact ht.1.le, by rw [one_mul]; exact ht.2⟩, rfl⟩
    · refine ⟨-1, Or.inr rfl, fun p hp t ht hmem => ?_, fun p hp t ht hmem => ?_⟩
      · exact (hsame A₁ hA₁pc hA₁N hA₁Ce O hON hA₁O).2 hO hmem
          ⟨(p, -1 * t), ⟨hp, by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
      · exact (hsame Ain hAinpc hAinN hAinCe O hON hAinO).2 hO hmem
          ⟨(p, -1 * t), ⟨hp, by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
  set O₁ := ρ '' ((J ∪ T) ×ˢ Ioo (-s₀) s₀) with hO₁def
  have hIooI : Ioo (-s₀) s₀ ⊆ Icc (-1 : ℝ) 1 := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hO₁open : IsOpen O₁ := by
    have hρpl' : IsPLHomeomorphOn ρ ((J ∪ T) ×ˢ Icc (-1 : ℝ) 1) (C ∩ univ) := by
      rw [inter_univ]
      exact hρpl
    obtain ⟨Ω, hΩ, hΩeq⟩ := hρpl'.exists_image_eq_inter
      ((isOpen_univ.prod isOpen_Ioo :
        IsOpen ((univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ Ioo (-s₀) s₀)))
    have hdom : (J ∪ T) ×ˢ Icc (-1 : ℝ) 1 ∩
        (univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ Ioo (-s₀) s₀ =
          (J ∪ T) ×ˢ Ioo (-s₀) s₀ := by
      rw [prod_inter_prod, inter_univ, inter_eq_right.mpr hIooI]
    rw [hdom, univ_inter] at hΩeq
    have hO₁int : O₁ ⊆ interior C := by
      rintro _ ⟨⟨w, u⟩, ⟨hw, hu⟩, rfl⟩
      exact hs₀C w hw u ⟨hu.1.le, hu.2.le⟩
    have heq : O₁ = interior C ∩ Ω := by
      apply Subset.antisymm
      · intro x hx
        exact ⟨hO₁int hx, (hΩeq.subset hx).2⟩
      · intro x hx
        exact hΩeq.symm.subset ⟨interior_subset hx.1, hx.2⟩
    rw [heq]
    exact isOpen_interior.inter hΩ
  set F₁ := ⇑D '' (D.domain \ (interior Q ∪ O₁)) with hF₁def
  set F₂ := (fun p => ⇑D (ρ p)) '' (J ×ˢ Icc (-s₀) (-ε)) with hF₂def
  set F₃ := (fun p => ⇑D (ρ p)) '' (T ×ˢ Icc ε s₀) with hF₃def
  have hF₁c : IsCompact F₁ :=
    (D.isPLBall_domain.isPolyhedron.isCompact.diff
      (isOpen_interior.union hO₁open)).image_of_continuousOn (D.continuousOn.mono sdiff_subset)
  have hF₂c : IsCompact F₂ :=
    (hJcomp.prod isCompact_Icc).image_of_continuousOn
      (hDρcont.mono (prod_mono subset_union_left fun u hu =>
        ⟨by linarith [hu.1], by linarith [hu.2]⟩))
  have hF₃c : IsCompact F₃ :=
    (hTcomp.prod isCompact_Icc).image_of_continuousOn
      (hDρcont.mono (prod_mono subset_union_right fun u hu =>
        ⟨by linarith [hu.1], by linarith [hu.2]⟩))
  have hFclosed : IsClosed (F₁ ∪ F₂ ∪ F₃) := ((hF₁c.union hF₂c).union hF₃c).isClosed
  have hSrcD : ∀ z ∈ β '' (E ∪ A'), ∃ y ∈ Q ∪ A', ⇑D y = z := by
    rintro _ ⟨x, hx | hx, rfl⟩
    · exact ⟨k x, Or.inl (hkQ x hx), (hβE hx).symm⟩
    · exact ⟨x, Or.inr hx, (hβA (hA'A₂ hx)).symm⟩
  have hSrcO₁ : ∀ y ∈ Q ∪ A', y ∈ interior Q ∪ O₁ := by
    rintro y (hy | ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩)
    · by_cases hyi : y ∈ interior Q
      · exact Or.inl hyi
      · have hyJ : y ∈ J := ⟨subset_closure hy, hyi⟩
        exact Or.inr ⟨(y, 0), ⟨Or.inl hyJ, by linarith, hs₀⟩, hρ0 y (Or.inl hyJ)⟩
    · exact Or.inr ⟨(t, u), ⟨Or.inr ht, by linarith [hu.1], by linarith [hu.2]⟩, rfl⟩
  have hSrcDPP : ∀ y ∈ Q ∪ A', y ∈ doublePointPreimage (⇑D) D.domain → y ∈ J ∪ T := by
    rintro y (hy | ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩) hd
    · exact Or.inl (hclean.subset ⟨hd, hy⟩)
    · rw [hρdpp t (Or.inr ht) u (hA₂I u (hA'I u hu)) hd, hρ0 t (Or.inr ht)]
      exact Or.inr ht
  have hSrcdom : ∀ y ∈ Q ∪ A', y ∈ D.domain := by
    rintro y (hy | hy)
    · exact hQdom hy
    · exact hA₂dom (hA'A₂ hy)
  have hFdisj : ∀ z ∈ β '' (E ∪ A'), z ∉ F₁ ∪ F₂ ∪ F₃ := by
    intro z hz hzF
    obtain ⟨y, hy, hyz⟩ := hSrcD z hz
    have hydom := hSrcdom y hy
    rcases hzF with (⟨x, ⟨hxdom, hxn⟩, hxz⟩ | ⟨⟨j, u⟩, ⟨hj, hu⟩, hxz⟩) |
      ⟨⟨t, u⟩, ⟨ht, hu⟩, hxz⟩
    · have hne : y ≠ x := fun h => hxn (by rw [← h]; exact hSrcO₁ y hy)
      have hyJT := hSrcDPP y hy (hdpp_of_ne y hydom x hxdom hne (hyz.trans hxz.symm))
      have hxJT := hcarrier_pre x hxdom (by rw [hxz, ← hyz]; exact hcarrier_img y hyJT)
      exact hxn (Or.inr ⟨(x, 0), ⟨hxJT, by linarith, hs₀⟩, hρ0 x hxJT⟩)
    · have huI : u ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hne : ρ (j, u) ∉ Q ∪ A' := by
        rintro (hq | ⟨⟨t, u'⟩, ⟨ht, hu'⟩, heq⟩)
        · have := (hρJQ j hj u huI).mp hq
          linarith [hu.2]
        · have h := hρinj t (Or.inr ht) u' (hA₂I u' (hA'I u' hu')) j (Or.inl hj) u huI heq
          exact Set.disjoint_left.mp hJT hj (by rw [← h.1]; exact ht)
      have hd := hdpp_of_ne (ρ (j, u)) (hρdom j (Or.inl hj) u huI) y hydom
        (fun h => hne (by rw [h]; exact hy)) (hxz.trans hyz.symm)
      have := hρdpp j (Or.inl hj) u huI hd
      linarith [hu.2]
    · have huI : u ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hne : ρ (t, u) ∉ Q ∪ A' := by
        rintro (hq | ⟨⟨t', u'⟩, ⟨ht', hu'⟩, heq⟩)
        · exact hρTQ' t ht u huI hq
        · have h := hρinj t' (Or.inr ht') u' (hA₂I u' (hA'I u' hu')) t (Or.inr ht) u huI heq
          linarith [hu.1, hu'.2, h.2]
      have hd := hdpp_of_ne (ρ (t, u)) (hρdom t (Or.inr ht) u huI) y hydom
        (fun h => hne (by rw [h]; exact hy)) (hxz.trans hyz.symm)
      have := hρdpp t (Or.inr ht) u huI hd
      linarith [hu.1]
  have hKc : IsCompact (b '' (E ∪ A')) :=
    hE'ball.isPolyhedron.isCompact.image_of_continuousOn hbpa.continuousOn
  have hKstd : b '' (E ∪ A') ⊆ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hbmaps hx
  obtain ⟨h₀, hh₀, hh₀1, hh₀F⟩ := exists_pos_forall_prod_Icc_mem_of_isCompact hKc
    (hPcont.mono (prod_mono hKstd Subset.rfl)) hFclosed.isOpen_compl (by
      rintro _ ⟨x, hx, rfl⟩
      rw [hbβ x hx]
      exact hFdisj (β x) ⟨x, hx, rfl⟩)
  have hρA' : IsPLHomeomorphOn ρ (T ×ˢ Icc (-(s₀ / 2)) 0) A' :=
    hρT.restrict (hTpoly.prod isHPolytope_Icc.isPolyhedron)
      (prod_mono Subset.rfl fun u hu => hA₂I u (hA'I u hu))
  have hA'E : A' ∩ E = T := by
    apply Subset.antisymm
    · intro x hx
      exact hEA₂ ⟨hx.2, hA'A₂ hx.1⟩
    · intro t ht
      exact ⟨⟨(t, 0), ⟨ht, by linarith, le_rfl⟩, hρ0 t (Or.inr ht)⟩, hTE ht⟩
  have hE'E₂' : E ∪ A' ⊆ E ∪ A₂ := union_subset_union_right E hA'A₂
  have hbinj : InjOn b (E ∪ A') := by
    intro x hx y hy hxy
    apply hβinj (hE'E₂' hx) (hE'E₂' hy)
    rw [← hbβ x hx, ← hbβ y hy, hxy]
  obtain ⟨F, hFpl, hFinj, hFbd, hFrange⟩ := exists_capMap_of_centeredPrism hE hs₁ hρA'
    (fun x hx => hρ0 x (Or.inr hx)) hA'E hh₀ hh₀1 hσ hPinj (fun x hx => hbmaps hx) hbpa
    hbinj hPpl
  have hbdA' : ρ '' (T ×ˢ {-(s₀ / 2)}) ⊆ A' :=
    image_mono (prod_mono Subset.rfl fun u hu => ⟨le_of_eq hu.symm, by
      rw [show u = -(s₀ / 2) from hu]
      linarith⟩)
  have hFD : ∀ x ∈ frontier (E ∪ A'), F x = ⇑D x := by
    intro x hx
    rw [hE'front] at hx
    rw [hFbd x hx, hbβ x (Or.inr (hbdA' hx)), hβA (hA'A₂ (hbdA' hx))]
  have hQβ : ∀ y ∈ Q, ⇑D y ∈ β '' (E ∪ A₂) := by
    intro y hy
    obtain ⟨e, he, hke⟩ := hk.bijOn.surjOn hy
    refine ⟨e, Or.inl he, ?_⟩
    rw [hβE he]
    change ⇑D (k e) = ⇑D y
    rw [hke]
  have hσt : ∀ t ∈ Icc (0 : ℝ) h₀, σ * t ∈ Icc (-h₀) h₀ := by
    intro t ht
    rcases hσ with h | h <;> rw [h] <;> constructor <;> linarith [ht.1, ht.2]
  have hσt1 : ∀ t ∈ Icc (0 : ℝ) h₀, σ * t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [(hσt t ht).1], by linarith [(hσt t ht).2]⟩
  have hFnot : ∀ x ∈ E ∪ A', x ∉ frontier (E ∪ A') → ∀ y ∈ D.domain, F x ≠ ⇑D y := by
    intro x hx hxb y hy hxy
    rw [hE'front] at hxb
    obtain ⟨t, ht, hFx, htpos⟩ := hFrange x hx
    have ht0 := htpos hxb
    have hbx := hbmaps hx
    have hyz : ⇑D y = prism (b x, σ * t) := hxy.symm.trans hFx
    have hzN : ⇑D y ∈ N := by
      rw [hyz]
      exact ⟨(b x, σ * t), ⟨hbx, hσt1 t ht⟩, rfl⟩
    have hzF : ⇑D y ∉ F₁ ∪ F₂ ∪ F₃ := by
      rw [hyz]
      exact hh₀F (b x) ⟨x, hx, rfl⟩ (σ * t) (hσt t ht)
    have hzβ : ⇑D y ∉ β '' (E ∪ A₂) := by
      intro hzb
      have hzCe : ⇑D y ∈ Ce := by
        rw [hPcenter]
        exact ⟨hzb, hzN⟩
      rw [hyz] at hzCe
      obtain ⟨p, hp, hpz⟩ := hzCe
      have hp2 : p.2 = 0 := hp.2
      have h := hPinj ⟨hp.1, by rw [hp2]; exact ⟨by norm_num, by norm_num⟩⟩ ⟨hbx, hσt1 t ht⟩ hpz
      have h2 : p.2 = σ * t := congrArg Prod.snd h
      rcases hσ with hσ1 | hσ1 <;> rw [hσ1] at h2 <;> linarith
    have htI : t ∈ Ioc (0 : ℝ) 1 := ⟨ht0, ht.2.trans hh₀1⟩
    by_cases hyfar : y ∈ interior Q ∪ O₁
    · rcases hyfar with hyQ | ⟨⟨w, u⟩, ⟨hw, hu⟩, rfl⟩
      · exact hzβ (hQβ y (interior_subset hyQ))
      · have huI := hIooI hu
        rcases hw with hj | ht'
        · by_cases hu0 : 0 ≤ u
          · exact hzβ (hQβ _ ((hρJQ w hj u huI).mpr hu0))
          · by_cases hue : -ε ≤ u
            · refine hσA₁ (b x) hbx t htI ?_
              rw [← hyz]
              exact ⟨(w, u), ⟨hj, hue, lt_of_not_ge hu0⟩, rfl⟩
            · exact hzF (Or.inl (Or.inr ⟨(w, u), ⟨hj, hu.1.le, (lt_of_not_ge hue).le⟩, rfl⟩))
        · by_cases hu0 : u ≤ 0
          · exact hzβ ⟨ρ (w, u), Or.inr ⟨(w, u), ⟨ht', hu.1.le, hu0⟩, rfl⟩,
              hβA ⟨(w, u), ⟨ht', hu.1.le, hu0⟩, rfl⟩⟩
          · by_cases hue : u ≤ ε
            · refine hσAin (b x) hbx t htI ?_
              rw [← hyz]
              exact ⟨(w, u), ⟨ht', lt_of_not_ge hu0, hue⟩, rfl⟩
            · exact hzF (Or.inr ⟨(w, u), ⟨ht', (lt_of_not_ge hue).le, hu.2.le⟩, rfl⟩)
    · exact hzF (Or.inl (Or.inl ⟨y, ⟨hy, hyfar⟩, rfl⟩))
  have hE'dom : E ∪ A' ⊆ D.domain := union_subset (hEint.trans interior_subset)
    fun x hx => hA₂dom (hA'A₂ hx)
  refine ⟨E ∪ A', ⟨E ∪ A', hE'ball, F, hFpl⟩, hE'ball, hEE', ?_, ?_, ?_, rfl, hFinj, ?_,
    hFD, ?_⟩
  · exact union_subset hEint fun x hx => hCint (hA₂C (hA'A₂ hx))
  · refine Set.disjoint_union_right.mpr ⟨hdisjoint, Set.disjoint_left.mpr fun x hxQ hxA =>
      hA₂Q x (hA'A₂ hxA) hxQ⟩
  · refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro x ⟨⟨hxU, hxE⟩, hxd⟩
    have hxA : x ∈ A' := hxU.resolve_left hxE
    exact hxE (hA₂dpp x (hA'A₂ hxA) hxd)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, ht, hFx, -⟩ := hFrange x hx
    change F x ∈ V
    rw [hFx]
    exact hPV ⟨(b x, σ * t), ⟨hbmaps hx, hσt1 t ht⟩, rfl⟩
  · apply Subset.antisymm
    · rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
      by_cases hxb : x ∈ frontier (E ∪ A')
      · exact ⟨x, hxb, (hFD x hxb).symm⟩
      · exact absurd hyx.symm (hFnot x hx hxb y hy)
    · rintro _ ⟨x, hxb, rfl⟩
      have hxE' : x ∈ E ∪ A' := hE'ball.isPolyhedron.isCompact.isClosed.frontier_subset hxb
      exact ⟨⟨x, hxE', hFD x hxb⟩, ⟨x, hE'dom hxE', rfl⟩⟩

end NormalSingularCellData

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/AdaptedCleanCap.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/CrossRegluedSourceReading.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem exists_plCrossSeamReading_of_four_source_pages
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {chart : (ℝ × ℝ) × ℝ → M} {G : SingularTwoCell M}
    {Z₀ Z₁ Z₂ Z₃ Jpos Jneg : Set (EuclideanSpace ℝ (Fin 2))}
    {g₀ g₁ g₂ g₃ : EuclideanSpace ℝ (Fin 2) → (ℝ × ℝ) × ℝ}
    (hZ₀ : IsPolyhedron Z₀) (hZ₁ : IsPolyhedron Z₁)
    (hZ₂ : IsPolyhedron Z₂) (hZ₃ : IsPolyhedron Z₃)
    (hg₀ : IsPLHomeomorphOn g₀ Z₀ (crossRayPosX ×ˢ Icc (0 : ℝ) 1))
    (hg₁ : IsPLHomeomorphOn g₁ Z₁ (crossRayNegX ×ˢ Icc (0 : ℝ) 1))
    (hg₂ : IsPLHomeomorphOn g₂ Z₂ (crossRayPosY ×ˢ Icc (0 : ℝ) 1))
    (hg₃ : IsPLHomeomorphOn g₃ Z₃ (crossRayNegY ×ˢ Icc (0 : ℝ) 1))
    (hJpos : Z₀ ∩ Z₃ = Jpos) (hJneg : Z₁ ∩ Z₂ = Jneg)
    (hdisj₀₁ : Disjoint Z₀ Z₁) (hdisj₀₂ : Disjoint Z₀ Z₂)
    (hdisj₁₃ : Disjoint Z₁ Z₃) (hdisj₂₃ : Disjoint Z₂ Z₃)
    (hseamPos : EqOn g₀ g₃ Jpos) (hseamNeg : EqOn g₁ g₂ Jneg)
    (hinterPos : SurjOn g₀ (Z₀ ∩ Z₃)
      ((crossRayPosX ×ˢ Icc (0 : ℝ) 1) ∩ (crossRayNegY ×ˢ Icc (0 : ℝ) 1)))
    (hinterNeg : SurjOn g₁ (Z₁ ∩ Z₂)
      ((crossRayNegX ×ˢ Icc (0 : ℝ) 1) ∩ (crossRayPosY ×ˢ Icc (0 : ℝ) 1)))
    (hG₀ : EqOn (⇑G) (chart ∘ g₀) Z₀)
    (hG₁ : EqOn (⇑G) (chart ∘ g₁) Z₁)
    (hG₂ : EqOn (⇑G) (chart ∘ g₂) Z₂)
    (hG₃ : EqOn (⇑G) (chart ∘ g₃) Z₃)
    (hsource : (Z₀ ∪ Z₃) ∪ (Z₁ ∪ Z₂) =
      G.domain ∩ ⇑G ⁻¹' (chart '' spliceCylinder))
    (hboundary₀ : ∀ x ∈ Z₀,
      (x ∈ frontier G.domain ↔ (g₀ x).2 = 0 ∨ (g₀ x).2 = 1))
    (hboundary₁ : ∀ x ∈ Z₁,
      (x ∈ frontier G.domain ↔ (g₁ x).2 = 0 ∨ (g₁ x).2 = 1))
    (hboundary₂ : ∀ x ∈ Z₂,
      (x ∈ frontier G.domain ↔ (g₂ x).2 = 0 ∨ (g₂ x).2 = 1))
    (hboundary₃ : ∀ x ∈ Z₃,
      (x ∈ frontier G.domain ↔ (g₃ x).2 = 0 ∨ (g₃ x).2 = 1))
    (hwall₀ : ∀ x ∈ Z₀ ∩ closure (G.domain \ ((Z₀ ∪ Z₃) ∪ (Z₁ ∪ Z₂))),
      g₀ x ∈ spliceSquareBoundary ×ˢ Icc (0 : ℝ) 1)
    (hwall₁ : ∀ x ∈ Z₁ ∩ closure (G.domain \ ((Z₀ ∪ Z₃) ∪ (Z₁ ∪ Z₂))),
      g₁ x ∈ spliceSquareBoundary ×ˢ Icc (0 : ℝ) 1)
    (hwall₂ : ∀ x ∈ Z₂ ∩ closure (G.domain \ ((Z₀ ∪ Z₃) ∪ (Z₁ ∪ Z₂))),
      g₂ x ∈ spliceSquareBoundary ×ˢ Icc (0 : ℝ) 1)
    (hwall₃ : ∀ x ∈ Z₃ ∩ closure (G.domain \ ((Z₀ ∪ Z₃) ∪ (Z₁ ∪ Z₂))),
      g₃ x ∈ spliceSquareBoundary ×ˢ Icc (0 : ℝ) 1) :
    Nonempty (PLCrossSeamReading chart G) := by
  have hfgPos : EqOn g₀ g₃ (Z₀ ∩ Z₃) := by
    intro x hx
    exact hseamPos (hJpos.symm ▸ hx)
  have hinterPos' : SurjOn g₀ (Z₀ ∩ Z₃)
      ((crossRayPosX ×ˢ Icc (0 : ℝ) 1) ∩ (crossRayNegY ×ˢ Icc (0 : ℝ) 1)) := hinterPos
  obtain ⟨cpos, hcpos, hc₀, hc₃⟩ :=
    exists_isPLHomeomorphOn_union hZ₀ hZ₃ hg₀ hg₃ hfgPos hinterPos'
  have hfgNeg : EqOn g₁ g₂ (Z₁ ∩ Z₂) := by
    intro x hx
    exact hseamNeg (hJneg.symm ▸ hx)
  have hinterNeg' : SurjOn g₁ (Z₁ ∩ Z₂)
      ((crossRayNegX ×ˢ Icc (0 : ℝ) 1) ∩ (crossRayPosY ×ˢ Icc (0 : ℝ) 1)) := hinterNeg
  obtain ⟨cneg, hcneg, hc₁, hc₂⟩ :=
    exists_isPLHomeomorphOn_union hZ₁ hZ₂ hg₁ hg₂ hfgNeg hinterNeg'
  have htargetPos :
      (crossRayPosX ×ˢ Icc (0 : ℝ) 1) ∪ (crossRayNegY ×ˢ Icc (0 : ℝ) 1) = bentSheetPos := by
    rw [bentSheetPos, bentArcPos, Set.union_prod]
  have htargetNeg :
      (crossRayNegX ×ˢ Icc (0 : ℝ) 1) ∪ (crossRayPosY ×ˢ Icc (0 : ℝ) 1) = bentSheetNeg := by
    rw [bentSheetNeg, bentArcNeg, Set.union_prod]
  rw [htargetPos] at hcpos
  rw [htargetNeg] at hcneg
  let sourcePos : Set (EuclideanSpace ℝ (Fin 2)) := Z₀ ∪ Z₃
  let sourceNeg : Set (EuclideanSpace ℝ (Fin 2)) := Z₁ ∪ Z₂
  have hsourceDisjoint : Disjoint sourcePos sourceNeg := by
    rw [Set.disjoint_left]
    intro x hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Set.disjoint_left.mp hdisj₀₁ hx hy
    · exact Set.disjoint_left.mp hdisj₀₂ hx hy
    · exact Set.disjoint_left.mp hdisj₁₃ hy hx
    · exact Set.disjoint_left.mp hdisj₂₃ hy hx
  let P : Set (EuclideanSpace ℝ (Fin 2)) := sourcePos ∪ sourceNeg
  have hsource' : sourcePos ∪ sourceNeg =
      G.domain ∩ ⇑G ⁻¹' (chart '' spliceCylinder) := by
    simpa [sourcePos, sourceNeg, P] using hsource
  have hPpoly : IsPolyhedron P := by
    dsimp [P, sourcePos, sourceNeg]
    exact (hZ₀.union hZ₃).union (hZ₁.union hZ₂)
  let face : Set (EuclideanSpace ℝ (Fin 2)) := closure (G.domain \ P)
  have hfacePoly : IsPolyhedron face := by
    dsimp [face]
    exact G.isPLBall_domain.isPolyhedron.closure_sdiff hPpoly
  have hfaceSubset : face ⊆ G.domain := by
    dsimp [face]
    exact closure_minimal sdiff_subset G.isPLBall_domain.isPolyhedron.isClosed
  have hcover : sourcePos ∪ sourceNeg ∪ face = G.domain := by
    apply Subset.antisymm
    · intro x hx
      rcases hx with hx | hx
      · have hxdomain := hsource'.symm ▸ hx
        exact hxdomain.1
      · exact hfaceSubset hx
    · intro x hx
      by_cases hxp : x ∈ P
      · exact Or.inl hxp
      · exact Or.inr (subset_closure ⟨hx, hxp⟩)
  classical
  let coord : EuclideanSpace ℝ (Fin 2) → Bool × ((ℝ × ℝ) × ℝ) :=
    fun x => if x ∈ sourcePos then (true, cpos x) else (false, cneg x)
  have hcoordPos : EqOn (fun x => (coord x).2) cpos sourcePos := by
    intro x hx
    simp [coord, hx]
  have hcoordNeg : EqOn (fun x => (coord x).2) cneg sourceNeg := by
    intro x hx
    have hnot : x ∉ sourcePos := fun hxp =>
      Set.disjoint_left.mp hsourceDisjoint hxp hx
    simp [coord, hnot]
  have hboundary : ∀ x ∈ sourcePos ∪ sourceNeg,
      (x ∈ frontier G.domain ↔ (coord x).2.2 = 0 ∨ (coord x).2.2 = 1) := by
    intro x hx
    rcases hx with hx | hx
    · rcases hx with hx | hx
      · have hcx : (coord x).2 = cpos x := hcoordPos (Or.inl hx)
        have hcg : cpos x = g₀ x := hc₀ hx
        rw [hcx, hcg]
        exact hboundary₀ x hx
      · have hcx : (coord x).2 = cpos x := hcoordPos (Or.inr hx)
        have hcg : cpos x = g₃ x := hc₃ hx
        rw [hcx, hcg]
        exact hboundary₃ x hx
    · rcases hx with hx | hx
      · have hcx : (coord x).2 = cneg x := hcoordNeg (Or.inl hx)
        have hcg : cneg x = g₁ x := hc₁ hx
        rw [hcx, hcg]
        exact hboundary₁ x hx
      · have hcx : (coord x).2 = cneg x := hcoordNeg (Or.inr hx)
        have hcg : cneg x = g₂ x := hc₂ hx
        rw [hcx, hcg]
        exact hboundary₂ x hx
  have hwall : ∀ x ∈ (sourcePos ∪ sourceNeg) ∩ face,
      (coord x).2 ∈ spliceSquareBoundary ×ˢ Icc (0 : ℝ) 1 := by
    intro x hx
    have hfacex := hx.2
    rcases hx.1 with hx | hx
    · rcases hx with hx | hx
      · have hcx : (coord x).2 = cpos x := hcoordPos (Or.inl hx)
        have hcg : cpos x = g₀ x := hc₀ hx
        rw [hcx, hcg]
        exact hwall₀ x ⟨hx, by simpa [face] using hfacex⟩
      · have hcx : (coord x).2 = cpos x := hcoordPos (Or.inr hx)
        have hcg : cpos x = g₃ x := hc₃ hx
        rw [hcx, hcg]
        exact hwall₃ x ⟨hx, by simpa [face] using hfacex⟩
    · rcases hx with hx | hx
      · have hcx : (coord x).2 = cneg x := hcoordNeg (Or.inl hx)
        have hcg : cneg x = g₁ x := hc₁ hx
        rw [hcx, hcg]
        exact hwall₁ x ⟨hx, by simpa [face] using hfacex⟩
      · have hcx : (coord x).2 = cneg x := hcoordNeg (Or.inr hx)
        have hcg : cneg x = g₂ x := hc₂ hx
        rw [hcx, hcg]
        exact hwall₂ x ⟨hx, by simpa [face] using hfacex⟩
  have hreglued : EqOn (⇑G) (chart ∘ crossSeamInclude ∘ coord)
      (sourcePos ∪ sourceNeg) := by
    intro x hx
    rcases hx with hx | hx
    · rcases hx with hx | hx
      · have hcx : (coord x).2 = cpos x := hcoordPos (Or.inl hx)
        calc
          G x = chart (g₀ x) := hG₀ hx
          _ = chart (cpos x) := congrArg chart (hc₀ hx).symm
          _ = chart (crossSeamInclude (coord x)) := by rw [crossSeamInclude, hcx]
      · have hcx : (coord x).2 = cpos x := hcoordPos (Or.inr hx)
        calc
          G x = chart (g₃ x) := hG₃ hx
          _ = chart (cpos x) := congrArg chart (hc₃ hx).symm
          _ = chart (crossSeamInclude (coord x)) := by rw [crossSeamInclude, hcx]
    · rcases hx with hx | hx
      · have hcx : (coord x).2 = cneg x := hcoordNeg (Or.inl hx)
        calc
          G x = chart (g₁ x) := hG₁ hx
          _ = chart (cneg x) := congrArg chart (hc₁ hx).symm
          _ = chart (crossSeamInclude (coord x)) := by rw [crossSeamInclude, hcx]
      · have hcx : (coord x).2 = cneg x := hcoordNeg (Or.inr hx)
        calc
          G x = chart (g₂ x) := hG₂ hx
          _ = chart (cneg x) := congrArg chart (hc₂ hx).symm
          _ = chart (crossSeamInclude (coord x)) := by rw [crossSeamInclude, hcx]
  let R : PLCrossSeamReading chart G := {
    coord := coord
    sourcePos := sourcePos
    sourceNeg := sourceNeg
    face := face
    isPLHomeomorphOn_pos := hcpos.congr hcoordPos
    isPLHomeomorphOn_neg := hcneg.congr hcoordNeg
    coord_fst_pos := by
      intro x hx
      simp [coord, hx]
    coord_fst_neg := by
      intro x hx
      have hnot : x ∉ sourcePos := fun hxp =>
        Set.disjoint_left.mp hsourceDisjoint hxp hx
      simp [coord, hnot]
    source_eq := hsource'
    isPolyhedron_face := hfacePoly
    union_eq := hcover
    reglued_eq := hreglued
    overlap_lateral := hwall
    boundary_iff_end := hboundary }
  exact ⟨R⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/CrossRegluedSourceReading.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/CrossSeamTubeReading.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem isOpen_image_crossSeamBox {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {chart : (ℝ × ℝ) × ℝ → M}
    (hchart : ContinuousOn chart spliceCylinder) (hinjc : InjOn chart spliceCylinder) :
    IsOpen (chart '' ((Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ×ˢ Ioo (0 : ℝ) 1)) := by
  have hBcyl : (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ×ˢ Ioo (0 : ℝ) 1 ⊆ spliceCylinder :=
    prod_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) Ioo_subset_Icc_self
  have hBo : IsOpen ((Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ×ˢ Ioo (0 : ℝ) 1) :=
    (isOpen_Ioo.prod isOpen_Ioo).prod isOpen_Ioo
  have hU : IsOpen (spliceEmbedding '' ((Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ×ˢ Ioo (0 : ℝ) 1)) :=
    spliceEmbedding.toHomeomorph.isOpenMap _ hBo
  have hc : ContinuousOn (chart ∘ spliceEmbedding.symm)
      (spliceEmbedding '' ((Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ×ˢ Ioo (0 : ℝ) 1)) := by
    refine (hchart.mono hBcyl).comp spliceEmbedding.symm.continuous.continuousOn ?_
    rintro _ ⟨q, hq, rfl⟩
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hq
  have hi : InjOn (chart ∘ spliceEmbedding.symm)
      (spliceEmbedding '' ((Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ×ˢ Ioo (0 : ℝ) 1)) := by
    rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ hqq
    simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] at hqq
    rw [hinjc (hBcyl hq) (hBcyl hq') hqq]
  have h := isOpen_image_of_continuousOn_injOn (E := EuclideanSpace ℝ (Fin 3)) hU hc hi
  rwa [image_comp, spliceEmbedding.symm_image_image] at h

theorem disjoint_crossSeamPage_of_class {X : Type*} [TopologicalSpace X] [T2Space X]
    {chart : (ℝ × ℝ) × ℝ → X} {f : EuclideanSpace ℝ (Fin 2) → X}
    {Dom J₁ J₂ : Set (EuclideanSpace ℝ (Fin 2))} (hchart : ContinuousOn chart spliceCylinder)
    (hinjc : InjOn chart spliceCylinder) (hDom : IsClosed Dom) (hf : ContinuousOn f Dom)
    (hJ : Dom ∩ f ⁻¹' (chart '' spliceCore) = J₁ ∪ J₂) {i j : Fin 4} (hij : i ≠ j)
    (hi : Disjoint J₂ (crossSeamPage chart f Dom i))
    (hj : Disjoint J₁ (crossSeamPage chart f Dom j)) :
    Disjoint (crossSeamPage chart f Dom i) (crossSeamPage chart f Dom j) := by
  rw [disjoint_left]
  intro x hxi hxj
  obtain ⟨hxD, q, hq, hqx⟩ := crossSeamPage_subset_preimage hchart hDom hf i hxi
  obtain ⟨-, q', hq', hq'x⟩ := crossSeamPage_subset_preimage hchart hDom hf j hxj
  have hqq : q = q' := hinjc (crossSheetOf_subset_spliceCylinder i hq)
    (crossSheetOf_subset_spliceCylinder j hq') (hqx.trans hq'x.symm)
  rw [← hqq] at hq'
  have hxJ : x ∈ Dom ∩ f ⁻¹' (chart '' spliceCore) :=
    ⟨hxD, q, crossSheetOf_inter_subset hij ⟨hq, hq'⟩, hqx⟩
  rw [hJ] at hxJ
  rcases hxJ with h | h
  · exact disjoint_left.mp hj h hxj
  · exact disjoint_left.mp hi h hxi

theorem nonempty_plCrossSeamReading_of_crossSeamPage {M : Type u} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {chart : (ℝ × ℝ) × ℝ → M}
    (hPL : PLSeamTubeChart M chart) (hchart : ContinuousOn chart spliceCylinder)
    (hinjc : InjOn chart spliceCylinder) {G : SingularTwoCell M}
    {J₁ J₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hJ : G.domain ∩ ⇑G ⁻¹' (chart '' spliceCore) = J₁ ∪ J₂) (hJ₁ : IsClosed J₁)
    (hJ₂ : IsClosed J₂) (hJJ : Disjoint J₁ J₂) (hinj₁ : InjOn (⇑G) J₁) (hinj₂ : InjOn (⇑G) J₂)
    (hsurj₁ : chart '' spliceCore ⊆ ⇑G '' J₁) (hsurj₂ : chart '' spliceCore ⊆ ⇑G '' J₂)
    (huniq : ∀ x ∈ G.domain, ∀ y ∈ G.domain, G x = G y →
      G x ∈ chart '' (crossingFigure \ spliceCore) → x = y)
    (himage : ∀ x ∈ G.domain, G x ∈ chart '' spliceCylinder → G x ∈ chart '' crossingFigure)
    (hsurj : chart '' crossingFigure ⊆ ⇑G '' G.domain) {BdM : Set M}
    (htube : chart '' spliceCylinder ∩ BdM = chart '' spliceEndDisks)
    (hfront : ∀ x ∈ frontier G.domain, G x ∈ BdM)
    (hbd : ∀ x ∈ G.domain, G x ∈ BdM → G x ∈ chart '' (crossingFigure \ spliceCore) →
      x ∈ frontier G.domain)
    (h0 : J₁ ⊆ crossSeamPage chart G G.domain 0) (h3 : J₁ ⊆ crossSeamPage chart G G.domain 3)
    (h1 : J₂ ⊆ crossSeamPage chart G G.domain 1) (h2 : J₂ ⊆ crossSeamPage chart G G.domain 2) :
    Nonempty (PLCrossSeamReading chart G) := by
  have hDomB := G.isPLBall_domain
  have hDom : IsCompact G.domain := hDomB.isPolyhedron.isCompact
  have hf := G.continuousOn
  have hopen := isOpen_image_crossSeamBox hchart hinjc
  have hψ : IsPiecewiseAffineOn (Function.invFunOn chart spliceCylinder ∘ ⇑G)
      (G.domain ∩ ⇑G ⁻¹' (chart '' spliceCylinder)) := by
    have h := hPL.piece.isPiecewiseAffineOn_invFunOn_comp G.isPLOn
    rwa [hPL.map_eq, hPL.space_eq] at h
  have hhu : ∀ i, ∀ x ∈ G.domain, ∀ y ∈ G.domain, G x = G y →
      G x ∈ chart '' crossOpenSheetOf i → x = y := fun i x hx y hy hxy hm =>
    huniq x hx y hy hxy (image_mono (show crossOpenSheetOf i ⊆ crossingFigure \ spliceCore from
      fun w hw => ⟨crossSheetOf_subset_crossingFigure i (crossOpenSheetOf_subset_crossSheetOf i hw),
        disjoint_left.mp (disjoint_crossOpenSheetOf_spliceCore i) hw⟩) hm)
  have hsu : ∀ i, chart '' crossOpenSheetOf i ⊆ ⇑G '' G.domain := fun i =>
    (image_mono ((crossOpenSheetOf_subset_crossSheetOf i).trans
      (crossSheetOf_subset_crossingFigure i))).trans hsurj
  have hJ' : G.domain ∩ ⇑G ⁻¹' (chart '' spliceCore) = J₂ ∪ J₁ := by rw [hJ, union_comm]
  have hcne : spliceCore.Nonempty :=
    ⟨(((0 : ℝ), (0 : ℝ)), 0), ⟨mem_singleton _, ⟨le_rfl, zero_le_one⟩⟩⟩
  obtain ⟨y₁, hy₁⟩ := hcne.image chart
  obtain ⟨z₁, hz₁, -⟩ := hsurj₁ hy₁
  obtain ⟨z₂, hz₂, -⟩ := hsurj₂ hy₁
  have hcl₁ : ∀ i, J₁ ⊆ crossSeamPage chart G G.domain i →
      Disjoint J₂ (crossSeamPage chart G G.domain i) := fun i hi =>
    (crossSeamPage_class hchart hinjc hDom hf hJ hJ₁ hJ₂ hJJ hinj₁ hinj₂ hsurj₁ hsurj₂ (hhu i)
      (hsu i)).elim (fun h => h.2) fun h => absurd (hi hz₁) (disjoint_left.mp h.2 hz₁)
  have hcl₂ : ∀ i, J₂ ⊆ crossSeamPage chart G G.domain i →
      Disjoint J₁ (crossSeamPage chart G G.domain i) := fun i hi =>
    (crossSeamPage_class hchart hinjc hDom hf hJ hJ₁ hJ₂ hJJ hinj₁ hinj₂ hsurj₁ hsurj₂ (hhu i)
      (hsu i)).elim (fun h => absurd (hi hz₂) (disjoint_left.mp h.2 hz₂)) fun h => h.2
  have hPLh₁ : ∀ i, J₁ ⊆ crossSeamPage chart G G.domain i →
      IsPLHomeomorphOn (Function.invFunOn chart spliceCylinder ∘ ⇑G)
        (crossSeamPage chart G G.domain i) (crossSheetOf i) := fun i hi =>
    isPLHomeomorphOn_crossSeamPage hchart hinjc hDom hf hJ hinj₁ hsurj₁ (hhu i) (hsu i) hψ hi
      (hcl₁ i hi)
  have hPLh₂ : ∀ i, J₂ ⊆ crossSeamPage chart G G.domain i →
      IsPLHomeomorphOn (Function.invFunOn chart spliceCylinder ∘ ⇑G)
        (crossSeamPage chart G G.domain i) (crossSheetOf i) := fun i hi =>
    isPLHomeomorphOn_crossSeamPage hchart hinjc hDom hf hJ' hinj₂ hsurj₂ (hhu i) (hsu i) hψ hi
      (hcl₂ i hi)
  have hbdy : ∀ i, (J₁ ⊆ crossSeamPage chart G G.domain i ∨
      J₂ ⊆ crossSeamPage chart G G.domain i) → ∀ x ∈ crossSeamPage chart G G.domain i,
      (x ∈ frontier G.domain ↔ ((Function.invFunOn chart spliceCylinder ∘ ⇑G) x).2 = 0 ∨
        ((Function.invFunOn chart spliceCylinder ∘ ⇑G) x).2 = 1) := by
    rintro i (hi | hi) x hx
    · exact mem_frontier_iff_of_mem_crossSeamPage hchart hinjc hDom hf hJ hinj₁ hsurj₁ (hhu i)
        (hsu i) hi (hcl₁ i hi) htube hfront hbd hx
    · exact mem_frontier_iff_of_mem_crossSeamPage hchart hinjc hDom hf hJ' hinj₂ hsurj₂ (hhu i)
        (hsu i) hi (hcl₂ i hi) htube hfront hbd hx
  have hcov : ∀ x ∈ G.domain, G x ∈ chart '' spliceCylinder →
      x ∈ crossSeamPage chart G G.domain 0 ∨ x ∈ crossSeamPage chart G G.domain 1 ∨
        x ∈ crossSeamPage chart G G.domain 2 ∨ x ∈ crossSeamPage chart G G.domain 3 := by
    intro x hx hfx
    obtain ⟨i, hi⟩ := exists_mem_crossSeamPage_of_mem himage hJ ⟨0, h0⟩ ⟨1, h1⟩ hx hfx
    fin_cases i
    exacts [Or.inl hi, Or.inr (Or.inl hi), Or.inr (Or.inr (Or.inl hi)), Or.inr (Or.inr (Or.inr hi))]
  have hsub : ∀ i, crossSeamPage chart G G.domain i ⊆
      G.domain ∩ ⇑G ⁻¹' (chart '' spliceCylinder) := fun i =>
    (crossSeamPage_subset_preimage hchart hDom.isClosed hf i).trans
      (inter_subset_inter_right _ (preimage_mono (image_mono
        (crossSheetOf_subset_spliceCylinder i))))
  have hsource : (crossSeamPage chart G G.domain 0 ∪ crossSeamPage chart G G.domain 3) ∪
      (crossSeamPage chart G G.domain 2 ∪ crossSeamPage chart G G.domain 1) =
        G.domain ∩ ⇑G ⁻¹' (chart '' spliceCylinder) := by
    apply Subset.antisymm
    · exact union_subset (union_subset (hsub 0) (hsub 3)) (union_subset (hsub 2) (hsub 1))
    · rintro x ⟨hx, hfx⟩
      rcases hcov x hx hfx with h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr h)
  have hfrontier : ∀ z ∈ G.domain, G z ∈ chart '' spliceCylinder →
      (z ∈ frontier G.domain ↔ ((Function.invFunOn chart spliceCylinder ∘ ⇑G) z).2 = 0 ∨
        ((Function.invFunOn chart spliceCylinder ∘ ⇑G) z).2 = 1) := by
    intro z hz hfz
    rcases hcov z hz hfz with h | h | h | h
    · exact hbdy 0 (Or.inl h0) z h
    · exact hbdy 1 (Or.inr h1) z h
    · exact hbdy 2 (Or.inr h2) z h
    · exact hbdy 3 (Or.inl h3) z h
  have hwall₁ : ∀ i, J₁ ⊆ crossSeamPage chart G G.domain i →
      ∀ x ∈ crossSeamPage chart G G.domain i ∩ closure (G.domain \
        ((crossSeamPage chart G G.domain 0 ∪ crossSeamPage chart G G.domain 3) ∪
          (crossSeamPage chart G G.domain 2 ∪ crossSeamPage chart G G.domain 1))),
      (Function.invFunOn chart spliceCylinder ∘ ⇑G) x ∈
        spliceSquareBoundary ×ˢ Icc (0 : ℝ) 1 := by
    intro i hi x hx
    rw [hsource] at hx
    exact crossSeamPage_wall hchart hinjc hDomB hf hJ hinj₁ hsurj₁ (hhu i) (hsu i) hi
      (hcl₁ i hi) hopen hfrontier hx.1 hx.2
  have hwall₂ : ∀ i, J₂ ⊆ crossSeamPage chart G G.domain i →
      ∀ x ∈ crossSeamPage chart G G.domain i ∩ closure (G.domain \
        ((crossSeamPage chart G G.domain 0 ∪ crossSeamPage chart G G.domain 3) ∪
          (crossSeamPage chart G G.domain 2 ∪ crossSeamPage chart G G.domain 1))),
      (Function.invFunOn chart spliceCylinder ∘ ⇑G) x ∈
        spliceSquareBoundary ×ˢ Icc (0 : ℝ) 1 := by
    intro i hi x hx
    rw [hsource] at hx
    exact crossSeamPage_wall hchart hinjc hDomB hf hJ' hinj₂ hsurj₂ (hhu i) (hsu i) hi
      (hcl₂ i hi) hopen hfrontier hx.1 hx.2
  have hG : ∀ i, EqOn (⇑G) (chart ∘ (Function.invFunOn chart spliceCylinder ∘ ⇑G))
      (crossSeamPage chart G G.domain i) := fun i x hx =>
    (Function.invFunOn_eq (hsub i hx).2).symm
  have hsurjI : ∀ {i j : Fin 4} {J : Set (EuclideanSpace ℝ (Fin 2))}, i ≠ j →
      chart '' spliceCore ⊆ ⇑G '' J → J ⊆ crossSeamPage chart G G.domain i →
      J ⊆ crossSeamPage chart G G.domain j →
      SurjOn (Function.invFunOn chart spliceCylinder ∘ ⇑G)
        (crossSeamPage chart G G.domain i ∩ crossSeamPage chart G G.domain j)
        (crossSheetOf i ∩ crossSheetOf j) := by
    intro i j J hij hsJ hJi hJj q hq
    have hqc := crossSheetOf_inter_subset hij hq
    obtain ⟨x, hx, hxq⟩ := hsJ ⟨q, hqc, rfl⟩
    refine ⟨x, ⟨hJi hx, hJj hx⟩, ?_⟩
    change Function.invFunOn chart spliceCylinder (G x) = q
    rw [hxq]
    exact hinjc.leftInvOn_invFunOn (spliceCore_subset_spliceCylinder hqc)
  exact exists_plCrossSeamReading_of_four_source_pages
    (isPolyhedron_crossSeamPage hchart hinjc hDom hf hψ 0)
    (isPolyhedron_crossSeamPage hchart hinjc hDom hf hψ 2)
    (isPolyhedron_crossSeamPage hchart hinjc hDom hf hψ 1)
    (isPolyhedron_crossSeamPage hchart hinjc hDom hf hψ 3)
    (hPLh₁ 0 h0) (hPLh₂ 2 h2) (hPLh₂ 1 h1) (hPLh₁ 3 h3) rfl rfl
    (disjoint_crossSeamPage_of_class hchart hinjc hDom.isClosed hf hJ (by decide) (hcl₁ 0 h0)
      (hcl₂ 2 h2))
    (disjoint_crossSeamPage_of_class hchart hinjc hDom.isClosed hf hJ (by decide) (hcl₁ 0 h0)
      (hcl₂ 1 h1))
    (disjoint_crossSeamPage_of_class hchart hinjc hDom.isClosed hf hJ' (by decide) (hcl₂ 2 h2)
      (hcl₁ 3 h3))
    (disjoint_crossSeamPage_of_class hchart hinjc hDom.isClosed hf hJ' (by decide) (hcl₂ 1 h1)
      (hcl₁ 3 h3))
    (fun _ _ => rfl) (fun _ _ => rfl) (hsurjI (by decide) hsurj₁ h0 h3)
    (hsurjI (by decide) hsurj₂ h2 h1) (hG 0) (hG 2) (hG 1) (hG 3) hsource
    (hbdy 0 (Or.inl h0)) (hbdy 2 (Or.inr h2)) (hbdy 1 (Or.inr h1)) (hbdy 3 (Or.inl h3))
    (hwall₁ 0 h0) (hwall₂ 2 h2) (hwall₂ 1 h1) (hwall₁ 3 h3)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/CrossSeamTubeReading.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/CrossRegluedCellReading.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem false_of_three_mem_fiber {α β : Type*} {f : α → β} {Dom : Set α}
    (hfib : ∀ y, (Dom ∩ f ⁻¹' {y}).encard ≤ 2) {x y z : α} (hx : x ∈ Dom) (hy : y ∈ Dom)
    (hz : z ∈ Dom) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hfy : f y = f x)
    (hfz : f z = f x) : False := by
  have hsub : ({x, y, z} : Set α) ⊆ Dom ∩ f ⁻¹' {f x} := by
    rintro w (rfl | rfl | rfl)
    · exact ⟨hx, rfl⟩
    · exact ⟨hy, hfy⟩
    · exact ⟨hz, hfz⟩
  have hnot : x ∉ ({y, z} : Set α) := by
    rintro (h | h)
    · exact hxy h
    · exact hxz h
  have hcard : ({x, y, z} : Set α).encard = 3 := by
    rw [encard_insert_of_notMem hnot, encard_pair hyz]
    rfl
  have hle := (encard_le_encard hsub).trans (hfib (f x))
  rw [hcard] at hle
  exact absurd hle (by decide)

theorem false_of_isOpen_inter_subset {O W V K : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} (hO : IsOpen O) (hxO : x ∈ O) (hV : IsPLBall 2 V)
    (hxV : x ∈ V) (hOW : O ∩ V ⊆ W) (hWV : W ∩ V ⊆ K) (hK : interior K = ∅) : False := by
  have hxcl : x ∈ closure (interior V) := by
    rw [IsPLBall.closure_interior (n := 1) hV]
    exact hxV
  obtain ⟨z, hzO, hzV⟩ := mem_closure_iff.mp hxcl O hO hxO
  have hsub : O ∩ interior V ⊆ K := fun w hw =>
    hWV ⟨hOW ⟨hw.1, interior_subset hw.2⟩, interior_subset hw.2⟩
  have hzK : z ∈ interior K := interior_maximal hsub (hO.inter isOpen_interior) ⟨hzO, hzV⟩
  rw [hK] at hzK
  exact hzK

section Helpers

variable {X : Type*} [TopologicalSpace X] [T2Space X] {chart : (ℝ × ℝ) × ℝ → X}
  {f : EuclideanSpace ℝ (Fin 2) → X} {Dom J₁ J₂ : Set (EuclideanSpace ℝ (Fin 2))}

theorem isPreconnected_inter_preimage_crossOpenSheetOf (hchart : ContinuousOn chart spliceCylinder)
    (hDom : IsCompact Dom) (hf : ContinuousOn f Dom) {i : Fin 4}
    (huniq : ∀ x ∈ Dom, ∀ y ∈ Dom, f x = f y → f x ∈ chart '' crossOpenSheetOf i → x = y)
    (hsurj : chart '' crossOpenSheetOf i ⊆ f '' Dom) :
    IsPreconnected (Dom ∩ f ⁻¹' (chart '' crossOpenSheetOf i)) := by
  have hcont : ContinuousOn (Function.invFunOn f Dom ∘ chart) (crossOpenSheetOf i) :=
    (continuousOn_invFunOn_of_isCompact_of_forall_eq hDom hf hsurj huniq).comp
      (hchart.mono (crossOpenSheetOf_subset_spliceCylinder i)) fun q hq => ⟨q, hq, rfl⟩
  have heq : Dom ∩ f ⁻¹' (chart '' crossOpenSheetOf i) =
      (Function.invFunOn f Dom ∘ chart) '' crossOpenSheetOf i := by
    ext x
    constructor
    · rintro ⟨hx, q, hq, hqx⟩
      refine ⟨q, hq, ?_⟩
      have hex : ∃ a ∈ Dom, f a = chart q := ⟨x, hx, hqx.symm⟩
      exact huniq _ (Function.invFunOn_mem hex) x hx ((Function.invFunOn_eq hex).trans hqx)
        (by rw [Function.invFunOn_eq hex]; exact ⟨q, hq, rfl⟩)
    · rintro ⟨q, hq, rfl⟩
      have hex : ∃ a ∈ Dom, f a = chart q := hsurj ⟨q, hq, rfl⟩
      exact ⟨Function.invFunOn_mem hex, q, hq, (Function.invFunOn_eq hex).symm⟩
  rw [heq]
  exact (convex_crossOpenSheetOf i).isPreconnected.image _ hcont

omit [TopologicalSpace X] [T2Space X] in
theorem nonempty_inter_preimage_crossOpenSheetOf {i : Fin 4}
    (hsurj : chart '' crossOpenSheetOf i ⊆ f '' Dom) :
    (Dom ∩ f ⁻¹' (chart '' crossOpenSheetOf i)).Nonempty := by
  have hq : ((1 : ℝ) • crossDirOf i, (0 : ℝ)) ∈ crossOpenSheetOf i :=
    smul_crossDirOf_mem_crossOpenSheetOf i one_pos le_rfl ⟨le_rfl, zero_le_one⟩
  obtain ⟨x, hx, hxq⟩ := hsurj ⟨_, hq, rfl⟩
  exact ⟨x, hx, _, hq, hxq.symm⟩

omit [TopologicalSpace X] [T2Space X] in
theorem disjoint_inter_preimage_crossOpenSheetOf (hinjc : InjOn chart spliceCylinder)
    (hJ : Dom ∩ f ⁻¹' (chart '' spliceCore) = J₁ ∪ J₂) (i : Fin 4) :
    Disjoint (Dom ∩ f ⁻¹' (chart '' crossOpenSheetOf i)) (J₁ ∪ J₂) := by
  rw [← hJ, disjoint_left]
  rintro x ⟨-, q, hq, hqx⟩ ⟨-, q', hq', hq'x⟩
  have hqq : q = q' := hinjc (crossOpenSheetOf_subset_spliceCylinder i hq)
    (spliceCore_subset_spliceCylinder hq') (hqx.trans hq'x.symm)
  rw [hqq] at hq
  exact disjoint_left.mp (disjoint_crossOpenSheetOf_spliceCore i) hq hq'

theorem crossSeamPage_subset_of_three_closed (hchart : ContinuousOn chart spliceCylinder)
    (hinjc : InjOn chart spliceCylinder) (hDom : IsCompact Dom) (hf : ContinuousOn f Dom)
    (hJ : Dom ∩ f ⁻¹' (chart '' spliceCore) = J₁ ∪ J₂) {i : Fin 4}
    (huniq : ∀ x ∈ Dom, ∀ y ∈ Dom, f x = f y → f x ∈ chart '' crossOpenSheetOf i → x = y)
    (hsurj : chart '' crossOpenSheetOf i ⊆ f '' Dom) {U₁ U₂ U₃ : Set (EuclideanSpace ℝ (Fin 2))}
    (hU₁ : IsClosed U₁) (hU₂ : IsClosed U₂) (hU₃ : IsClosed U₃) (hcover : Dom ⊆ U₁ ∪ U₂ ∪ U₃)
    (h₁₂ : U₁ ∩ U₂ ⊆ J₁ ∪ J₂) (h₂₃ : U₂ ∩ U₃ ⊆ J₁ ∪ J₂) (h₁₃ : Disjoint U₁ U₃) :
    crossSeamPage chart f Dom i ⊆ U₁ ∨ crossSeamPage chart f Dom i ⊆ U₂ ∨
      crossSeamPage chart f Dom i ⊆ U₃ := by
  have hconn := isPreconnected_inter_preimage_crossOpenSheetOf hchart hDom hf huniq hsurj
  have hdJ := disjoint_inter_preimage_crossOpenSheetOf hinjc hJ i
  rcases subset_or_disjoint_of_isPreconnected_of_three_closed hU₁ hU₂ hU₃ hconn
    (inter_subset_left.trans hcover) (hdJ.mono_right h₁₂) (hdJ.mono_right h₂₃) with hd | hs
  · have h13 : Dom ∩ f ⁻¹' (chart '' crossOpenSheetOf i) ⊆ U₁ ∪ U₃ := by
      intro x hx
      rcases hcover hx.1 with (h | h) | h
      · exact Or.inl h
      · exact absurd h (disjoint_left.mp hd hx)
      · exact Or.inr h
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn U₁ U₃ hU₁ hU₃ h13
      (by rw [h₁₃.inter_eq, inter_empty]) with h | h
    · exact Or.inl (closure_minimal h hU₁)
    · exact Or.inr (Or.inr (closure_minimal h hU₃))
  · exact Or.inr (Or.inl (closure_minimal hs hU₂))

omit [T2Space X] in
theorem exists_isOpen_forall_mem_crossSeamPage (hf : ContinuousOn f Dom)
    (hopen : IsOpen (chart '' ((Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ×ˢ Ioo (0 : ℝ) 1)))
    (himage : ∀ x ∈ Dom, f x ∈ chart '' spliceCylinder → f x ∈ chart '' crossingFigure)
    (hJ : Dom ∩ f ⁻¹' (chart '' spliceCore) = J₁ ∪ J₂)
    (hJ₁page : ∃ i, J₁ ⊆ crossSeamPage chart f Dom i)
    (hJ₂page : ∃ i, J₂ ⊆ crossSeamPage chart f Dom i)
    (hclass : ∀ i, J₁ ⊆ crossSeamPage chart f Dom i ∨ Disjoint J₁ (crossSeamPage chart f Dom i))
    {x₁ : EuclideanSpace ℝ (Fin 2)} (hx₁ : x₁ ∈ J₁) (hx₁D : x₁ ∈ Dom)
    (hfx₁ : f x₁ ∈ chart '' ((Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ×ˢ Ioo (0 : ℝ) 1)) :
    ∃ O : Set (EuclideanSpace ℝ (Fin 2)), IsOpen O ∧ x₁ ∈ O ∧
      ∀ y ∈ O ∩ Dom, ∃ i, J₁ ⊆ crossSeamPage chart f Dom i ∧ y ∈ crossSeamPage chart f Dom i := by
  obtain ⟨O₀, hO₀, hx₁O₀, hO₀sub⟩ := mem_nhdsWithin.mp (hf x₁ hx₁D (hopen.mem_nhds hfx₁))
  have hTc : IsClosed (⋃ j ∈ {j : Fin 4 | Disjoint J₁ (crossSeamPage chart f Dom j)},
      crossSeamPage chart f Dom j) :=
    (toFinite _).isClosed_biUnion fun _ _ => isClosed_closure
  refine ⟨O₀ \ ⋃ j ∈ {j : Fin 4 | Disjoint J₁ (crossSeamPage chart f Dom j)},
    crossSeamPage chart f Dom j, hO₀.sdiff hTc, ⟨hx₁O₀, ?_⟩, ?_⟩
  · simp only [mem_iUnion, mem_ofPred_eq, not_exists]
    exact fun j hj => disjoint_left.mp hj hx₁
  · rintro y ⟨⟨hyO, hyT⟩, hyD⟩
    have hfy : f y ∈ chart '' ((Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ×ˢ Ioo (0 : ℝ) 1) :=
      hO₀sub ⟨hyO, hyD⟩
    have hfy' : f y ∈ chart '' spliceCylinder := image_mono
      (prod_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) Ioo_subset_Icc_self) hfy
    obtain ⟨i, hi⟩ := exists_mem_crossSeamPage_of_mem himage hJ hJ₁page hJ₂page hyD hfy'
    rcases hclass i with h | h
    · exact ⟨i, h, hi⟩
    · exact absurd (mem_biUnion (x := i) h hi) hyT

end Helpers

theorem crossSeamPage_comp_crossQuarterTurn {X : Type*} (chart : (ℝ × ℝ) × ℝ → X)
    (f : EuclideanSpace ℝ (Fin 2) → X) (Dom : Set (EuclideanSpace ℝ (Fin 2))) (i : Fin 4) :
    crossSeamPage (chart ∘ crossQuarterTurn) f Dom i = crossSeamPage chart f Dom (i + 1) := by
  rw [crossSeamPage, crossSeamPage, image_comp, image_crossQuarterTurn_crossOpenSheetOf]

theorem nonempty_plCrossSeamReading_comp_crossQuarterTurn {M : Type u} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {chart : (ℝ × ℝ) × ℝ → M}
    (hPL : PLSeamTubeChart M chart) (hchart : ContinuousOn chart spliceCylinder)
    (hinjc : InjOn chart spliceCylinder) {G : SingularTwoCell M}
    {J₁ J₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hJ : G.domain ∩ ⇑G ⁻¹' (chart '' spliceCore) = J₁ ∪ J₂) (hJ₁ : IsClosed J₁)
    (hJ₂ : IsClosed J₂) (hJJ : Disjoint J₁ J₂) (hinj₁ : InjOn (⇑G) J₁) (hinj₂ : InjOn (⇑G) J₂)
    (hsurj₁ : chart '' spliceCore ⊆ ⇑G '' J₁) (hsurj₂ : chart '' spliceCore ⊆ ⇑G '' J₂)
    (huniq : ∀ x ∈ G.domain, ∀ y ∈ G.domain, G x = G y →
      G x ∈ chart '' (crossingFigure \ spliceCore) → x = y)
    (himage : ∀ x ∈ G.domain, G x ∈ chart '' spliceCylinder → G x ∈ chart '' crossingFigure)
    (hsurj : chart '' crossingFigure ⊆ ⇑G '' G.domain) {BdM : Set M}
    (htube : chart '' spliceCylinder ∩ BdM = chart '' spliceEndDisks)
    (hfront : ∀ x ∈ frontier G.domain, G x ∈ BdM)
    (hbd : ∀ x ∈ G.domain, G x ∈ BdM → G x ∈ chart '' (crossingFigure \ spliceCore) →
      x ∈ frontier G.domain)
    (h1 : J₁ ⊆ crossSeamPage chart G G.domain 1) (h0 : J₁ ⊆ crossSeamPage chart G G.domain 0)
    (h2 : J₂ ⊆ crossSeamPage chart G G.domain 2) (h3 : J₂ ⊆ crossSeamPage chart G G.domain 3) :
    Nonempty (PLCrossSeamReading (chart ∘ crossQuarterTurn) G) := by
  obtain ⟨hPL'⟩ := nonempty_plSeamTubeChart_comp_crossQuarterTurn hPL
  have hcore : (chart ∘ crossQuarterTurn) '' spliceCore = chart '' spliceCore := by
    rw [image_comp, image_crossQuarterTurn_spliceCore]
  have hfig : (chart ∘ crossQuarterTurn) '' crossingFigure = chart '' crossingFigure := by
    rw [image_comp, image_crossQuarterTurn_crossingFigure]
  have hcyl : (chart ∘ crossQuarterTurn) '' spliceCylinder = chart '' spliceCylinder := by
    rw [image_comp, image_crossQuarterTurn_spliceCylinder]
  have hend : (chart ∘ crossQuarterTurn) '' spliceEndDisks = chart '' spliceEndDisks := by
    rw [image_comp, image_crossQuarterTurn_spliceEndDisks]
  have hfc : (chart ∘ crossQuarterTurn) '' (crossingFigure \ spliceCore) =
      chart '' (crossingFigure \ spliceCore) := by
    rw [image_comp, image_sdiff injective_crossQuarterTurn, image_crossQuarterTurn_crossingFigure,
      image_crossQuarterTurn_spliceCore]
  refine nonempty_plCrossSeamReading_of_crossSeamPage hPL'
    (hchart.comp continuous_crossQuarterTurn.continuousOn mapsTo_crossQuarterTurn_spliceCylinder)
    (hinjc.comp injective_crossQuarterTurn.injOn mapsTo_crossQuarterTurn_spliceCylinder)
    (by rw [hcore]; exact hJ) hJ₁ hJ₂ hJJ hinj₁ hinj₂ (by rw [hcore]; exact hsurj₁)
    (by rw [hcore]; exact hsurj₂) (by rw [hfc]; exact huniq)
    (by rw [hcyl, hfig]; exact himage) (by rw [hfig]; exact hsurj) (by rw [hcyl, hend]; exact htube)
    hfront (by rw [hfc]; exact hbd) ?_ ?_ ?_ ?_
  · rw [crossSeamPage_comp_crossQuarterTurn]
    exact h1
  · rw [crossSeamPage_comp_crossQuarterTurn]
    exact h0
  · rw [crossSeamPage_comp_crossQuarterTurn]
    exact h2
  · rw [crossSeamPage_comp_crossQuarterTurn]
    exact h3

theorem exists_plCrossSeamReading_of_isCrossRegluedCell
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
    {D : SingularTwoCell M} {BdM B U : Set M} {hD : NormalSingularCellData D BdM B}
    {c : hD.singularSet.Branch} (T : CrossSeamTubeData hD c U)
    (hchart : PLSeamTubeChart M T.chart)
    (htubeBdM : T.chart '' spliceCylinder ∩ BdM = T.chart '' spliceEndDisks)
    {G : SingularTwoCell M} (hG : hD.IsCrossRegluedCell c G) :
    Nonempty (PLCrossSeamReading T.chart G) ∨
      Nonempty (PLCrossSeamReading (T.chart ∘ crossQuarterTurn) G) := by
  have hGim := hD.image_subset_of_isCrossRegluedCell hG
  have hGdps := hD.doublePointSet_eq_of_isCrossRegluedCell hG
  have hGfr := hD.image_frontier_eq_of_isCrossRegluedCell hG
  obtain ⟨A, C, U₁, U₂, U₃, P, Q, P', Q', A', _, _, _, _, _, _, _, _, g, f₁, f₂, h, f₃, H, hA, hC,
    hAC, hpre, hg, hcompat, -, -, -, -, -, hdomains, hinter₁₂, hinter₂₃, hdisj₁₃, hP, hQ,
    hHdomain, hf₁, hf₂, hf₁seam, hf₂seam, hH₁, hH₂, hA'def, -, hA'seam, -, -, hP', hQ',
    hGdomain, hh, hf₃, hhseam, hf₃seam, hGH, hG₃, -⟩ := hG
  have hcc : ContinuousOn T.chart spliceCylinder := T.isTube.continuousOn_chart
  have hci : InjOn T.chart spliceCylinder := T.isTube.injOn_chart
  have hcore : T.chart '' spliceCore = hD.singularSet.branchCarrier c := T.isTube.image_spliceCore
  have hfig : T.chart '' crossingFigure = ⇑D '' D.domain ∩ T.chart '' spliceCylinder :=
    T.isTube.image_crossingFigure
  have hdps : doublePointSet (⇑D) D.domain ∩ T.chart '' spliceCylinder =
      hD.singularSet.branchCarrier c := T.doublePointSet_inter_image_spliceCylinder
  have hopen := isOpen_image_crossSeamBox hcc hci
  have hDdom : IsCompact D.domain := D.isPLBall_domain.isPolyhedron.isCompact
  have hDc := D.continuousOn
  have hGdom : IsCompact G.domain := G.isPLBall_domain.isPolyhedron.isCompact
  have hGc := G.continuousOn
  have hAcl : IsClosed A := hA.isPolyhedron.isCompact.isClosed
  have hCcl : IsClosed C := hC.isPolyhedron.isCompact.isClosed
  have hU₁b : IsPLBall 2 U₁ := hP.of_isPLHomeomorphOn hf₁
  have hU₂b : IsPLBall 2 U₂ := hQ.of_isPLHomeomorphOn hf₂
  have hU₃b : IsPLBall 2 U₃ := hQ'.of_isPLHomeomorphOn hf₃
  have hU₁c : IsClosed U₁ := hU₁b.isPolyhedron.isCompact.isClosed
  have hU₂c : IsClosed U₂ := hU₂b.isPolyhedron.isCompact.isClosed
  have hU₃c : IsClosed U₃ := hU₃b.isPolyhedron.isCompact.isClosed
  have hPc : IsClosed P := hP.isPolyhedron.isCompact.isClosed
  have hQc : IsClosed Q := hQ.isPolyhedron.isCompact.isClosed
  have hP'c : IsClosed P' := hP'.isPolyhedron.isCompact.isClosed
  have hQ'c : IsClosed Q' := hQ'.isPolyhedron.isCompact.isClosed
  have hU₁D : U₁ ⊆ D.domain := by
    rw [← hdomains]
    exact subset_union_left.trans subset_union_left
  have hU₂D : U₂ ⊆ D.domain := by
    rw [← hdomains]
    exact subset_union_right.trans subset_union_left
  have hU₃D : U₃ ⊆ D.domain := by
    rw [← hdomains]
    exact subset_union_right
  have hAU₁ : A ⊆ U₁ := by
    rw [← hinter₁₂]
    exact inter_subset_left
  have hAU₂ : A ⊆ U₂ := by
    rw [← hinter₁₂]
    exact inter_subset_right
  have hCU₂ : C ⊆ U₂ := by
    rw [← hinter₂₃]
    exact inter_subset_left
  have hCU₃ : C ⊆ U₃ := by
    rw [← hinter₂₃]
    exact inter_subset_right
  have hAD : A ⊆ D.domain := hAU₁.trans hU₁D
  have hCD : C ⊆ D.domain := hCU₃.trans hU₃D
  have hAint : interior A = ∅ := hA.interior_eq_empty_of_lt_finrank (by simp)
  have hCint : interior C = ∅ := hC.interior_eq_empty_of_lt_finrank (by simp)
  have hinjA : InjOn (⇑D) A := by
    intro x hx y hy hxy
    by_contra hne
    have hgx := hg.bijOn.mapsTo hx
    refine false_of_three_mem_fiber hD.fiber_le_two (hAD hx) (hAD hy) (hCD hgx) hne
      (fun he => disjoint_left.mp hAC hx (by rw [he]; exact hgx))
      (fun he => disjoint_left.mp hAC hy (by rw [he]; exact hgx)) hxy.symm (hcompat hx).symm
  have hinjC : InjOn (⇑D) C := by
    intro x hx y hy hxy
    by_contra hne
    obtain ⟨x', hx', rfl⟩ := hg.bijOn.surjOn hx
    refine false_of_three_mem_fiber hD.fiber_le_two (hCD hx) (hCD hy) (hAD hx') hne
      (fun he => disjoint_left.mp hAC hx' (by rw [← he]; exact hx))
      (fun he => disjoint_left.mp hAC hx' (by rw [← he]; exact hy)) hxy.symm (hcompat hx')
  have hAcar : ∀ y ∈ A, D y ∈ hD.singularSet.branchCarrier c := by
    intro y hy
    have hm : y ∈ hD.branchPreimage c := by
      rw [hpre]
      exact Or.inl hy
    exact hm.2
  have hCcar : ∀ y ∈ C, D y ∈ hD.singularSet.branchCarrier c := by
    intro y hy
    have hm : y ∈ hD.branchPreimage c := by
      rw [hpre]
      exact Or.inr hy
    exact hm.2
  have hJD : D.domain ∩ ⇑D ⁻¹' (T.chart '' spliceCore) = A ∪ C := by
    rw [hcore]
    exact hpre
  have hsurjA : T.chart '' spliceCore ⊆ ⇑D '' A := by
    rw [hcore]
    intro y hy
    obtain ⟨x, hx, -, -, -, hxy, -⟩ := hD.singularSet.branchCarrier_subset_doublePointSet c hy
    have hxAC : x ∈ A ∪ C := by
      rw [← hpre]
      exact ⟨hx, by rw [mem_preimage, hxy]; exact hy⟩
    rcases hxAC with hxA | hxC
    · exact ⟨x, hxA, hxy⟩
    · obtain ⟨x', hx', rfl⟩ := hg.bijOn.surjOn hxC
      exact ⟨x', hx', (hcompat hx').trans hxy⟩
  have hsurjC : T.chart '' spliceCore ⊆ ⇑D '' C := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hsurjA hy
    exact ⟨g x, hg.bijOn.mapsTo hx, (hcompat hx).symm⟩
  have hnotcore : ∀ y ∈ T.chart '' (crossingFigure \ spliceCore),
      y ∉ hD.singularSet.branchCarrier c := by
    rintro y ⟨q, hq, rfl⟩ hy
    rw [← hcore] at hy
    exact hq.2 (mem_of_apply_mem_image_of_injOn hci spliceCore_subset_spliceCylinder
      (crossingFigure_subset_spliceCylinder hq.1) hy)
  have hfigcyl : T.chart '' (crossingFigure \ spliceCore) ⊆ T.chart '' spliceCylinder :=
    image_mono (sdiff_subset.trans crossingFigure_subset_spliceCylinder)
  have huniqD : ∀ x ∈ D.domain, ∀ y ∈ D.domain, D x = D y →
      D x ∈ T.chart '' (crossingFigure \ spliceCore) → x = y := by
    intro x hx y hy hxy hm
    by_contra hne
    apply hnotcore _ hm
    rw [← hdps]
    exact ⟨⟨x, hx, y, hy, hne, rfl, hxy.symm⟩, hfigcyl hm⟩
  have himageD : ∀ x ∈ D.domain, D x ∈ T.chart '' spliceCylinder →
      D x ∈ T.chart '' crossingFigure := fun x hx hfx => by
    rw [hfig]
    exact ⟨⟨x, hx, rfl⟩, hfx⟩
  have hsurjD : T.chart '' crossingFigure ⊆ ⇑D '' D.domain := by
    rw [hfig]
    exact inter_subset_left
  have hmidcore : (((0 : ℝ), (0 : ℝ)), (1 / 2 : ℝ)) ∈ spliceCore :=
    ⟨mem_singleton _, by norm_num, by norm_num⟩
  have hmid : T.chart (((0 : ℝ), (0 : ℝ)), 1 / 2) ∈ hD.singularSet.branchCarrier c := by
    rw [← hcore]
    exact ⟨_, hmidcore, rfl⟩
  have hmidBd : T.chart (((0 : ℝ), (0 : ℝ)), 1 / 2) ∉ BdM := by
    intro hB
    have hm : T.chart (((0 : ℝ), (0 : ℝ)), 1 / 2) ∈ T.chart '' spliceEndDisks := by
      rw [← htubeBdM]
      exact ⟨⟨_, spliceCore_subset_spliceCylinder hmidcore, rfl⟩, hB⟩
    have hq := (mem_of_apply_mem_image_of_injOn hci spliceEndDisks_subset_spliceCylinder
      (spliceCore_subset_spliceCylinder hmidcore) hm).2
    rcases hq with hq | hq <;> norm_num at hq
  obtain ⟨e, -, hze, hcross⟩ := hD.hasPLTwoSidedDoubleCrossingAt_of_notMem_boundary
    (hD.singularSet.branchCarrier_subset_doublePointSet c hmid) hmidBd
  obtain ⟨k, hAk, hAk2, hCk1, hCk3⟩ := exists_opposite_crossSeamPage hcc hci hDdom hDc hJD hAcl
    hCcl hAC hinjA hinjC hsurjA hsurjC huniqD himageD hsurjD hopen hze hcross
  have hhuD : ∀ i, ∀ x ∈ D.domain, ∀ y ∈ D.domain, D x = D y →
      D x ∈ T.chart '' crossOpenSheetOf i → x = y := fun i x hx y hy hxy hm =>
    huniqD x hx y hy hxy (image_mono (crossOpenSheetOf_subset_sdiff i) hm)
  have hsuD : ∀ i, T.chart '' crossOpenSheetOf i ⊆ ⇑D '' D.domain := fun i =>
    (image_mono ((crossOpenSheetOf_subset_sdiff i).trans sdiff_subset)).trans hsurjD
  have hclassD := fun i => crossSeamPage_class hcc hci hDdom hDc hJD hAcl hCcl hAC hinjA hinjC
    hsurjA hsurjC (hhuD i) (hsuD i)
  have hplaceD : ∀ i, crossSeamPage T.chart D D.domain i ⊆ U₁ ∨
      crossSeamPage T.chart D D.domain i ⊆ U₂ ∨ crossSeamPage T.chart D D.domain i ⊆ U₃ :=
    fun i => crossSeamPage_subset_of_three_closed hcc hci hDdom hDc hJD (hhuD i) (hsuD i) hU₁c
      hU₂c hU₃c hdomains.symm.subset (by rw [hinter₁₂]; exact subset_union_left)
      (by rw [hinter₂₃]; exact subset_union_right) hdisj₁₃
  have hpick : ∀ i, ∀ y ∈ D.domain ∩ ⇑D ⁻¹' (T.chart '' crossOpenSheetOf i),
      (y ∈ U₁ → crossSeamPage T.chart D D.domain i ⊆ U₁) ∧
      (y ∈ U₂ → crossSeamPage T.chart D D.domain i ⊆ U₂) ∧
      (y ∈ U₃ → crossSeamPage T.chart D D.domain i ⊆ U₃) := by
    intro i y hy
    have hyZ : y ∈ crossSeamPage T.chart D D.domain i := subset_closure hy
    have hyAC : y ∉ A ∪ C :=
      disjoint_left.mp (disjoint_inter_preimage_crossOpenSheetOf hci hJD i) hy
    refine ⟨fun hy1 => ?_, fun hy2 => ?_, fun hy3 => ?_⟩
    · rcases hplaceD i with h1 | h2 | h3
      · exact h1
      · exact absurd (Or.inl (hinter₁₂.subset ⟨hy1, h2 hyZ⟩)) hyAC
      · exact absurd (h3 hyZ) (disjoint_left.mp hdisj₁₃ hy1)
    · rcases hplaceD i with h1 | h2 | h3
      · exact absurd (Or.inl (hinter₁₂.subset ⟨h1 hyZ, hy2⟩)) hyAC
      · exact h2
      · exact absurd (Or.inr (hinter₂₃.subset ⟨hy2, h3 hyZ⟩)) hyAC
    · rcases hplaceD i with h1 | h2 | h3
      · exact absurd hy3 (disjoint_left.mp hdisj₁₃ (h1 hyZ))
      · exact absurd (Or.inr (hinter₂₃.subset ⟨h2 hyZ, hy3⟩)) hyAC
      · exact h3
  have hAone : ∀ i, A ⊆ crossSeamPage T.chart D D.domain i →
      crossSeamPage T.chart D D.domain i ⊆ U₁ ∨ crossSeamPage T.chart D D.domain i ⊆ U₂ := by
    intro i hi
    rcases hplaceD i with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · obtain ⟨x, hx⟩ := hA.nonempty
      exact absurd (h3 (hi hx)) (disjoint_left.mp hdisj₁₃ (hAU₁ hx))
  have hCone : ∀ i, C ⊆ crossSeamPage T.chart D D.domain i →
      crossSeamPage T.chart D D.domain i ⊆ U₂ ∨ crossSeamPage T.chart D D.domain i ⊆ U₃ := by
    intro i hi
    rcases hplaceD i with h1 | h2 | h3
    · obtain ⟨x, hx⟩ := hC.nonempty
      exact absurd (hCU₃ hx) (disjoint_left.mp hdisj₁₃ (h1 (hi hx)))
    · exact Or.inl h2
    · exact Or.inr h3
  have hfour : ∀ i k : Fin 4, i = k ∨ i = k + 1 ∨ i = k + 2 ∨ i = k + 3 := by decide
  have hAnC : ∀ i, A ⊆ crossSeamPage T.chart D D.domain i →
      C ⊆ crossSeamPage T.chart D D.domain i → False := by
    intro i hAi hCi
    obtain ⟨x, hx⟩ := hA.nonempty
    obtain ⟨y, hy⟩ := hC.nonempty
    rcases hclassD i with ⟨-, hd⟩ | ⟨-, hd⟩
    · exact disjoint_left.mp hd hy (hCi hy)
    · exact disjoint_left.mp hd hx (hAi hx)
  have hAonly : ∀ i, A ⊆ crossSeamPage T.chart D D.domain i → i = k ∨ i = k + 2 := by
    intro i hi
    rcases hfour i k with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (hAnC _ hi hCk1).elim
    · exact Or.inr rfl
    · exact (hAnC _ hi hCk3).elim
  have hConly : ∀ i, C ⊆ crossSeamPage T.chart D D.domain i → i = k + 1 ∨ i = k + 3 := by
    intro i hi
    rcases hfour i k with rfl | rfl | rfl | rfl
    · exact (hAnC _ hAk hi).elim
    · exact Or.inl rfl
    · exact (hAnC _ hAk2 hi).elim
    · exact Or.inr rfl
  have hBox : ∀ y : M, y = T.chart (((0 : ℝ), (0 : ℝ)), 1 / 2) →
      y ∈ T.chart '' ((Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ×ˢ Ioo (0 : ℝ) 1) := by
    rintro y rfl
    exact ⟨_, ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num,
      by norm_num⟩⟩, rfl⟩
  obtain ⟨a₀, ha₀A, ha₀⟩ := hsurjA ⟨_, hmidcore, rfl⟩
  obtain ⟨c₀, hc₀C, hc₀⟩ := hsurjC ⟨_, hmidcore, rfl⟩
  have hJD' : D.domain ∩ ⇑D ⁻¹' (T.chart '' spliceCore) = C ∪ A := by rw [hJD, union_comm]
  obtain ⟨OA, hOA, ha₀OA, hOAsub⟩ := exists_isOpen_forall_mem_crossSeamPage hDc hopen himageD
    hJD ⟨k, hAk⟩ ⟨k + 1, hCk1⟩
    (fun i => (hclassD i).elim (fun hi => Or.inl hi.1) fun hi => Or.inr hi.2) ha₀A (hAD ha₀A)
    (hBox _ ha₀)
  obtain ⟨OC, hOC, hc₀OC, hOCsub⟩ := exists_isOpen_forall_mem_crossSeamPage hDc hopen himageD
    hJD' ⟨k + 1, hCk1⟩ ⟨k, hAk⟩
    (fun i => (hclassD i).elim (fun hi => Or.inr hi.2) fun hi => Or.inl hi.1) hc₀C (hCD hc₀C)
    (hBox _ hc₀)
  have hplA : (crossSeamPage T.chart D D.domain k ⊆ U₁ ∧
      crossSeamPage T.chart D D.domain (k + 2) ⊆ U₂) ∨
      (crossSeamPage T.chart D D.domain k ⊆ U₂ ∧
        crossSeamPage T.chart D D.domain (k + 2) ⊆ U₁) := by
    have hboth : ∀ V, crossSeamPage T.chart D D.domain k ⊆ V →
        crossSeamPage T.chart D D.domain (k + 2) ⊆ V → OA ∩ D.domain ⊆ V := by
      intro V hk hk2 y hy
      obtain ⟨i, hi, hyi⟩ := hOAsub y hy
      rcases hAonly i hi with rfl | rfl
      · exact hk hyi
      · exact hk2 hyi
    rcases hAone k hAk with h1 | h1 <;> rcases hAone (k + 2) hAk2 with h2 | h2
    · exact (false_of_isOpen_inter_subset hOA ha₀OA hU₂b (hAU₂ ha₀A)
        (fun y hy => hboth U₁ h1 h2 ⟨hy.1, hU₂D hy.2⟩) hinter₁₂.subset hAint).elim
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact (false_of_isOpen_inter_subset hOA ha₀OA hU₁b (hAU₁ ha₀A)
        (fun y hy => hboth U₂ h1 h2 ⟨hy.1, hU₁D hy.2⟩)
        (fun y hy => hinter₁₂.subset ⟨hy.2, hy.1⟩) hAint).elim
  have hplC : (crossSeamPage T.chart D D.domain (k + 1) ⊆ U₂ ∧
      crossSeamPage T.chart D D.domain (k + 3) ⊆ U₃) ∨
      (crossSeamPage T.chart D D.domain (k + 1) ⊆ U₃ ∧
        crossSeamPage T.chart D D.domain (k + 3) ⊆ U₂) := by
    have hboth : ∀ V, crossSeamPage T.chart D D.domain (k + 1) ⊆ V →
        crossSeamPage T.chart D D.domain (k + 3) ⊆ V → OC ∩ D.domain ⊆ V := by
      intro V hk hk2 y hy
      obtain ⟨i, hi, hyi⟩ := hOCsub y hy
      rcases hConly i hi with rfl | rfl
      · exact hk hyi
      · exact hk2 hyi
    rcases hCone (k + 1) hCk1 with h1 | h1 <;> rcases hCone (k + 3) hCk3 with h2 | h2
    · exact (false_of_isOpen_inter_subset hOC hc₀OC hU₃b (hCU₃ hc₀C)
        (fun y hy => hboth U₂ h1 h2 ⟨hy.1, hU₃D hy.2⟩) hinter₂₃.subset hCint).elim
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact (false_of_isOpen_inter_subset hOC hc₀OC hU₂b (hCU₂ hc₀C)
        (fun y hy => hboth U₃ h1 h2 ⟨hy.1, hU₂D hy.2⟩)
        (fun y hy => hinter₂₃.subset ⟨hy.2, hy.1⟩) hCint).elim
  have hhc : ContinuousOn h P' := hh.isPiecewiseAffineOn.continuousOn
  have hhP' : ∀ x ∈ P', h x ∈ P ∪ Q := fun x hx => by
    rw [← hHdomain]
    exact hh.bijOn.mapsTo hx
  have hA'Q : A' ⊆ Q := by
    rw [hA'def]
    rintro _ ⟨y, hy, rfl⟩
    exact Function.invFunOn_mem (hf₂.bijOn.surjOn (hAU₂ hy))
  have hf₂A' : ∀ x ∈ A', f₂ x ∈ A := by
    rw [hA'def]
    rintro _ ⟨y, hy, rfl⟩
    rw [Function.invFunOn_eq (hf₂.bijOn.surjOn (hAU₂ hy))]
    exact hy
  have hA'P : Disjoint A' P :=
    disjoint_left.mpr fun x hx hxP => disjoint_left.mp hA'seam hx ⟨hxP, hA'Q hx⟩
  have hJSA' : ∀ x ∈ P' ∩ Q', h x ∈ A' := fun x hx => by
    rw [← hhseam]
    exact ⟨x, hx, rfl⟩
  have hGL : ∀ x ∈ P', h x ∈ P → G x = D (f₁ (h x)) := fun x hx hxP =>
    (hGH hx).trans (hH₁ hxP)
  have hGM : ∀ x ∈ P', h x ∈ Q → G x = D (f₂ (h x)) := fun x hx hxQ =>
    (hGH hx).trans (hH₂ hxQ)
  have hGR : ∀ x ∈ Q', G x = D (f₃ x) := fun x hx => hG₃ hx
  have hJG : G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCore) = (P' ∩ h ⁻¹' (P ∩ Q)) ∪ (P' ∩ Q') := by
    rw [hcore]
    apply Subset.antisymm
    · rintro x ⟨hxG, hxc⟩
      have hmemAC : ∀ y ∈ D.domain, D y ∈ hD.singularSet.branchCarrier c → y ∈ A ∪ C :=
        fun y hy hyc => by
          rw [← hpre]
          exact ⟨hy, hyc⟩
      rw [hGdomain] at hxG
      rcases hxG with hxP' | hxQ'
      · rcases hhP' x hxP' with hxP | hxQ
        · have hm := hmemAC _ (hU₁D (hf₁.bijOn.mapsTo hxP))
            (by rw [← hGL x hxP' hxP]; exact hxc)
          rcases hm with hmA | hmC
          · rw [← hf₁seam] at hmA
            obtain ⟨u, hu, hue⟩ := hmA
            have hux := hf₁.bijOn.injOn hu.1 hxP hue
            rw [hux] at hu
            exact Or.inl ⟨hxP', hu⟩
          · exact absurd (hCU₃ hmC) (disjoint_left.mp hdisj₁₃ (hf₁.bijOn.mapsTo hxP))
        · have hm := hmemAC _ (hU₂D (hf₂.bijOn.mapsTo hxQ))
            (by rw [← hGM x hxP' hxQ]; exact hxc)
          rcases hm with hmA | hmC
          · have hxA' : h x ∈ A' := by
              rw [hA'def]
              exact ⟨f₂ (h x), hmA, hf₂.bijOn.injOn.leftInvOn_invFunOn hxQ⟩
            rw [← hhseam] at hxA'
            obtain ⟨u, hu, hue⟩ := hxA'
            have hux := hh.bijOn.injOn hu.1 hxP' hue
            rw [hux] at hu
            exact Or.inr hu
          · rw [← hf₂seam] at hmC
            obtain ⟨u, hu, hue⟩ := hmC
            have hux := hf₂.bijOn.injOn hu.2 hxQ hue
            rw [hux] at hu
            exact Or.inl ⟨hxP', hu⟩
      · have hm := hmemAC _ (hU₃D (hf₃.bijOn.mapsTo hxQ')) (by rw [← hGR x hxQ']; exact hxc)
        rcases hm with hmA | hmC
        · exact absurd (hf₃.bijOn.mapsTo hxQ') (disjoint_left.mp hdisj₁₃ (hAU₁ hmA))
        · rw [← hf₃seam] at hmC
          obtain ⟨u, hu, hue⟩ := hmC
          have hux := hf₃.bijOn.injOn hu.2 hxQ' hue
          rw [hux] at hu
          exact Or.inr hu
    · rintro x (⟨hxP', hxPQ⟩ | ⟨hxP', hxQ'⟩)
      · refine ⟨by rw [hGdomain]; exact Or.inl hxP', ?_⟩
        rw [mem_preimage, hGL x hxP' hxPQ.1]
        exact hAcar _ (by rw [← hf₁seam]; exact ⟨h x, hxPQ, rfl⟩)
      · refine ⟨by rw [hGdomain]; exact Or.inr hxQ', ?_⟩
        rw [mem_preimage, hGR x hxQ']
        exact hCcar _ (by rw [← hf₃seam]; exact ⟨x, ⟨hxP', hxQ'⟩, rfl⟩)
  have hJFc : IsClosed (P' ∩ h ⁻¹' (P ∩ Q)) :=
    hhc.preimage_isClosed_of_isClosed hP'c (hPc.inter hQc)
  have hJSc : IsClosed (P' ∩ Q') := hP'c.inter hQ'c
  have hJFS : Disjoint (P' ∩ h ⁻¹' (P ∩ Q)) (P' ∩ Q') :=
    disjoint_left.mpr fun x hxF hxS => disjoint_left.mp hA'seam (hJSA' x hxS) hxF.2
  have hinjF : InjOn (⇑G) (P' ∩ h ⁻¹' (P ∩ Q)) := by
    intro x hx y hy hxy
    rw [hGL x hx.1 hx.2.1, hGL y hy.1 hy.2.1] at hxy
    have hxA : f₁ (h x) ∈ A := by
      rw [← hf₁seam]
      exact ⟨h x, hx.2, rfl⟩
    have hyA : f₁ (h y) ∈ A := by
      rw [← hf₁seam]
      exact ⟨h y, hy.2, rfl⟩
    exact hh.bijOn.injOn hx.1 hy.1 (hf₁.bijOn.injOn hx.2.1 hy.2.1 (hinjA hxA hyA hxy))
  have hinjS : InjOn (⇑G) (P' ∩ Q') := by
    intro x hx y hy hxy
    rw [hGR x hx.2, hGR y hy.2] at hxy
    have hxC : f₃ x ∈ C := by
      rw [← hf₃seam]
      exact ⟨x, hx, rfl⟩
    have hyC : f₃ y ∈ C := by
      rw [← hf₃seam]
      exact ⟨y, hy, rfl⟩
    exact hf₃.bijOn.injOn hx.2 hy.2 (hinjC hxC hyC hxy)
  have hsurjF : T.chart '' spliceCore ⊆ ⇑G '' (P' ∩ h ⁻¹' (P ∩ Q)) := by
    intro y hy
    obtain ⟨a', ha', rfl⟩ := hsurjA hy
    rw [← hf₁seam] at ha'
    obtain ⟨u, hu, rfl⟩ := ha'
    have huH : u ∈ H.domain := by
      rw [hHdomain]
      exact Or.inl hu.1
    obtain ⟨x, hx, rfl⟩ := hh.bijOn.surjOn huH
    exact ⟨x, ⟨hx, hu⟩, hGL x hx hu.1⟩
  have hsurjS : T.chart '' spliceCore ⊆ ⇑G '' (P' ∩ Q') := by
    intro y hy
    obtain ⟨c', hc', rfl⟩ := hsurjC hy
    rw [← hf₃seam] at hc'
    obtain ⟨x, hx, rfl⟩ := hc'
    exact ⟨x, hx, hGR x hx.2⟩
  have huniqG : ∀ x ∈ G.domain, ∀ y ∈ G.domain, G x = G y →
      G x ∈ T.chart '' (crossingFigure \ spliceCore) → x = y := by
    intro x hx y hy hxy hm
    by_contra hne
    apply hnotcore _ hm
    rw [← hdps, ← hGdps]
    exact ⟨⟨x, hx, y, hy, hne, rfl, hxy.symm⟩, hfigcyl hm⟩
  have hDG : ⇑D '' D.domain ⊆ ⇑G '' G.domain := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← hdomains] at hx
    rcases hx with (hx | hx) | hx
    · rw [← hf₁.bijOn.image_eq] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      have huH : u ∈ H.domain := by
        rw [hHdomain]
        exact Or.inl hu
      obtain ⟨z, hz, rfl⟩ := hh.bijOn.surjOn huH
      exact ⟨z, by rw [hGdomain]; exact Or.inl hz, hGL z hz hu⟩
    · rw [← hf₂.bijOn.image_eq] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      have huH : u ∈ H.domain := by
        rw [hHdomain]
        exact Or.inr hu
      obtain ⟨z, hz, rfl⟩ := hh.bijOn.surjOn huH
      exact ⟨z, by rw [hGdomain]; exact Or.inl hz, hGM z hz hu⟩
    · rw [← hf₃.bijOn.image_eq] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      exact ⟨z, by rw [hGdomain]; exact Or.inr hz, hGR z hz⟩
  have himageG : ∀ x ∈ G.domain, G x ∈ T.chart '' spliceCylinder →
      G x ∈ T.chart '' crossingFigure := fun x hx hfx => by
    rw [hfig]
    exact ⟨hGim ⟨x, hx, rfl⟩, hfx⟩
  have hsurjG : T.chart '' crossingFigure ⊆ ⇑G '' G.domain := by
    rw [hfig]
    exact inter_subset_left.trans hDG
  have hfrontG : ∀ x ∈ frontier G.domain, G x ∈ BdM := by
    intro x hx
    have hm : G x ∈ ⇑D '' frontier D.domain := by
      rw [← hGfr]
      exact ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hm
    rw [← hyx]
    have hyB : y ∈ D.domain ∩ ⇑D ⁻¹' BdM := by
      rw [hD.preimage_boundary_eq_frontier]
      exact hy
    exact hyB.2
  have hbdG : ∀ x ∈ G.domain, G x ∈ BdM → G x ∈ T.chart '' (crossingFigure \ spliceCore) →
      x ∈ frontier G.domain := by
    intro x hx hxB hxf
    have hrange : G x ∈ Set.range D.boundary := by
      rw [← hD.image_inter_boundary]
      exact ⟨hGim ⟨x, hx, rfl⟩, hxB⟩
    obtain ⟨⟨y, hy⟩, hyx⟩ := hrange
    have hm : G x ∈ ⇑G '' frontier G.domain := by
      rw [hGfr]
      exact ⟨y, hy, hyx⟩
    obtain ⟨x', hx', hx'x⟩ := hm
    have hxx' := huniqG x' (G.frontier_subset_domain hx') x hx hx'x (by rw [hx'x]; exact hxf)
    rw [← hxx']
    exact hx'
  have hhuG : ∀ i, ∀ x ∈ G.domain, ∀ y ∈ G.domain, G x = G y →
      G x ∈ T.chart '' crossOpenSheetOf i → x = y := fun i x hx y hy hxy hm =>
    huniqG x hx y hy hxy (image_mono (crossOpenSheetOf_subset_sdiff i) hm)
  have hsuG : ∀ i, T.chart '' crossOpenSheetOf i ⊆ ⇑G '' G.domain := fun i =>
    (image_mono ((crossOpenSheetOf_subset_sdiff i).trans sdiff_subset)).trans hsurjG
  have hVLc : IsClosed (P' ∩ h ⁻¹' P) := hhc.preimage_isClosed_of_isClosed hP'c hPc
  have hVMc : IsClosed (P' ∩ h ⁻¹' Q) := hhc.preimage_isClosed_of_isClosed hP'c hQc
  have hLR : Disjoint (P' ∩ h ⁻¹' P) Q' :=
    disjoint_left.mpr fun x hxL hxR => disjoint_left.mp hA'P (hJSA' x ⟨hxL.1, hxR⟩) hxL.2
  have hplaceG : ∀ i, crossSeamPage T.chart G G.domain i ⊆ P' ∩ h ⁻¹' P ∨
      crossSeamPage T.chart G G.domain i ⊆ P' ∩ h ⁻¹' Q ∨
        crossSeamPage T.chart G G.domain i ⊆ Q' := fun i =>
    crossSeamPage_subset_of_three_closed hcc hci hGdom hGc hJG (hhuG i) (hsuG i) hVLc hVMc hQ'c
      (by
        rw [hGdomain]
        rintro x (hx | hx)
        · rcases hhP' x hx with h1 | h2
          · exact Or.inl (Or.inl ⟨hx, h1⟩)
          · exact Or.inl (Or.inr ⟨hx, h2⟩)
        · exact Or.inr hx)
      (fun x hx => Or.inl ⟨hx.1.1, hx.1.2, hx.2.2⟩) (fun x hx => Or.inr ⟨hx.1.1, hx.2⟩) hLR
  have hcorr : ∀ i, (crossSeamPage T.chart G G.domain i ⊆ P' ∩ h ⁻¹' P →
        crossSeamPage T.chart D D.domain i ⊆ U₁) ∧
      (crossSeamPage T.chart G G.domain i ⊆ P' ∩ h ⁻¹' Q →
        crossSeamPage T.chart D D.domain i ⊆ U₂) ∧
      (crossSeamPage T.chart G G.domain i ⊆ Q' → crossSeamPage T.chart D D.domain i ⊆ U₃) := by
    intro i
    obtain ⟨z, hzG, hzW⟩ := nonempty_inter_preimage_crossOpenSheetOf (hsuG i)
    have hzZ : z ∈ crossSeamPage T.chart G G.domain i := subset_closure ⟨hzG, hzW⟩
    have hPi : ∀ y ∈ D.domain, D y = G z → y ∈ D.domain ∩ ⇑D ⁻¹' (T.chart '' crossOpenSheetOf i) :=
      fun y hy hyz => ⟨hy, by rw [mem_preimage, hyz]; exact hzW⟩
    refine ⟨fun hsub => ?_, fun hsub => ?_, fun hsub => ?_⟩
    · have hzL := hsub hzZ
      have hy := hf₁.bijOn.mapsTo hzL.2
      exact (hpick i _ (hPi _ (hU₁D hy) (hGL z hzL.1 hzL.2).symm)).1 hy
    · have hzM := hsub hzZ
      have hy := hf₂.bijOn.mapsTo hzM.2
      exact (hpick i _ (hPi _ (hU₂D hy) (hGM z hzM.1 hzM.2).symm)).2.1 hy
    · have hzR := hsub hzZ
      have hy := hf₃.bijOn.mapsTo hzR
      exact (hpick i _ (hPi _ (hU₃D hy) (hGR z hzR).symm)).2.2 hy
  have hclassG := fun i => crossSeamPage_class hcc hci hGdom hGc hJG hJFc hJSc hJFS hinjF hinjS
    hsurjF hsurjS (hhuG i) (hsuG i)
  obtain ⟨zF, hzF, -⟩ := hsurjF ⟨_, hmidcore, rfl⟩
  obtain ⟨zS, hzS, -⟩ := hsurjS ⟨_, hmidcore, rfl⟩
  have hUU : ∀ i {V W : Set (EuclideanSpace ℝ (Fin 2))}, V ∩ W ⊆ A ∪ C →
      crossSeamPage T.chart D D.domain i ⊆ V → crossSeamPage T.chart D D.domain i ⊆ W →
      False := by
    intro i V W hVW hV hW
    obtain ⟨x, hx⟩ := nonempty_inter_preimage_crossOpenSheetOf (hsuD i)
    exact disjoint_left.mp (disjoint_inter_preimage_crossOpenSheetOf hci hJD i) hx
      (hVW ⟨hV (subset_closure hx), hW (subset_closure hx)⟩)
  have h12 : U₁ ∩ U₂ ⊆ A ∪ C := hinter₁₂.subset.trans subset_union_left
  have h23 : U₂ ∩ U₃ ⊆ A ∪ C := hinter₂₃.subset.trans subset_union_right
  have h13 : U₁ ∩ U₃ ⊆ A ∪ C := by rw [hdisj₁₃.inter_eq]; exact empty_subset _
  have hFM : ∀ i, crossSeamPage T.chart G G.domain i ⊆ P' ∩ h ⁻¹' Q →
      (fun x => f₂ (h x)) '' crossSeamPage T.chart G G.domain i ⊆
        crossSeamPage T.chart D D.domain i := by
    intro i hsub
    have hcont : ContinuousOn (fun x => f₂ (h x)) (crossSeamPage T.chart G G.domain i) :=
      (hf₂.isPiecewiseAffineOn.continuousOn.comp (hhc.mono inter_subset_left)
        fun x hx => hx.2).mono hsub
    refine (hcont.image_closure).trans (closure_mono ?_)
    rintro _ ⟨x, hx, rfl⟩
    have hxM := hsub (subset_closure hx)
    refine ⟨hU₂D (hf₂.bijOn.mapsTo hxM.2), ?_⟩
    rw [mem_preimage, ← hGM x hxM.1 hxM.2]
    exact hx.2
  have hG1 : ∀ i, crossSeamPage T.chart D D.domain i ⊆ U₁ →
      P' ∩ h ⁻¹' (P ∩ Q) ⊆ crossSeamPage T.chart G G.domain i := by
    intro i hi
    have hL : crossSeamPage T.chart G G.domain i ⊆ P' ∩ h ⁻¹' P := by
      rcases hplaceG i with h1 | h2 | h3
      · exact h1
      · exact (hUU i h12 hi ((hcorr i).2.1 h2)).elim
      · exact (hUU i h13 hi ((hcorr i).2.2 h3)).elim
    rcases hclassG i with ⟨hs, -⟩ | ⟨hs, -⟩
    · exact hs
    · exact (disjoint_left.mp hLR (hL (hs hzS)) hzS.2).elim
  have hG2 : ∀ i, crossSeamPage T.chart D D.domain i ⊆ U₃ →
      P' ∩ Q' ⊆ crossSeamPage T.chart G G.domain i := by
    intro i hi
    have hR : crossSeamPage T.chart G G.domain i ⊆ Q' := by
      rcases hplaceG i with h1 | h2 | h3
      · exact (hUU i h13 ((hcorr i).1 h1) hi).elim
      · exact (hUU i h23 ((hcorr i).2.1 h2) hi).elim
      · exact h3
    rcases hclassG i with ⟨hs, -⟩ | ⟨hs, -⟩
    · exact (disjoint_left.mp hLR ⟨hzF.1, hzF.2.1⟩ (hR (hs hzF))).elim
    · exact hs
  have hMid : ∀ i, crossSeamPage T.chart D D.domain i ⊆ U₂ →
      crossSeamPage T.chart G G.domain i ⊆ P' ∩ h ⁻¹' Q := by
    intro i hi
    rcases hplaceG i with h1 | h2 | h3
    · exact (hUU i h12 ((hcorr i).1 h1) hi).elim
    · exact h2
    · exact (hUU i h23 hi ((hcorr i).2.2 h3)).elim
  have hG3 : ∀ i, A ⊆ crossSeamPage T.chart D D.domain i →
      crossSeamPage T.chart D D.domain i ⊆ U₂ → P' ∩ Q' ⊆ crossSeamPage T.chart G G.domain i := by
    intro i hAi hi
    rcases hclassG i with ⟨hs, -⟩ | ⟨hs, -⟩
    · have hC' : f₂ (h zF) ∈ C := by
        rw [← hf₂seam]
        exact ⟨h zF, hzF.2, rfl⟩
      have hmem := hFM i (hMid i hi) ⟨zF, hs hzF, rfl⟩
      rcases hclassD i with ⟨-, hd⟩ | ⟨-, hd⟩
      · exact absurd hmem (disjoint_left.mp hd hC')
      · obtain ⟨x, hx⟩ := hA.nonempty
        exact absurd (hAi hx) (disjoint_left.mp hd hx)
    · exact hs
  have hG4 : ∀ i, C ⊆ crossSeamPage T.chart D D.domain i →
      crossSeamPage T.chart D D.domain i ⊆ U₂ →
        P' ∩ h ⁻¹' (P ∩ Q) ⊆ crossSeamPage T.chart G G.domain i := by
    intro i hCi hi
    rcases hclassG i with ⟨hs, -⟩ | ⟨hs, -⟩
    · exact hs
    · have hA'' : f₂ (h zS) ∈ A := hf₂A' _ (hJSA' zS hzS)
      have hmem := hFM i (hMid i hi) ⟨zS, hs hzS, rfl⟩
      rcases hclassD i with ⟨-, hd⟩ | ⟨-, hd⟩
      · obtain ⟨x, hx⟩ := hC.nonempty
        exact absurd (hCi hx) (disjoint_left.mp hd hx)
      · exact absurd hmem (disjoint_left.mp hd hA'')
  obtain ⟨α, γ, hα, hγ, hFα, hFγ, hSα, hSγ⟩ : ∃ α γ : Fin 4, (α = k ∨ α = k + 2) ∧
      (γ = k + 1 ∨ γ = k + 3) ∧
      P' ∩ h ⁻¹' (P ∩ Q) ⊆ crossSeamPage T.chart G G.domain α ∧
      P' ∩ h ⁻¹' (P ∩ Q) ⊆ crossSeamPage T.chart G G.domain γ ∧
      P' ∩ Q' ⊆ crossSeamPage T.chart G G.domain (α + 2) ∧
      P' ∩ Q' ⊆ crossSeamPage T.chart G G.domain (γ + 2) := by
    have e22 : k + 2 + 2 = k := by
      have key : ∀ x : Fin 4, x + 2 + 2 = x := by decide
      exact key k
    have e12 : k + 1 + 2 = k + 3 := by
      have key : ∀ x : Fin 4, x + 1 + 2 = x + 3 := by decide
      exact key k
    have e32 : k + 3 + 2 = k + 1 := by
      have key : ∀ x : Fin 4, x + 3 + 2 = x + 1 := by decide
      exact key k
    rcases hplA with ⟨hk, hk2⟩ | ⟨hk, hk2⟩ <;> rcases hplC with ⟨hk1, hk3⟩ | ⟨hk1, hk3⟩
    · exact ⟨k, k + 1, Or.inl rfl, Or.inl rfl, hG1 k hk, hG4 (k + 1) hCk1 hk1,
        hG3 (k + 2) hAk2 hk2, by rw [e12]; exact hG2 (k + 3) hk3⟩
    · exact ⟨k, k + 3, Or.inl rfl, Or.inr rfl, hG1 k hk, hG4 (k + 3) hCk3 hk3,
        hG3 (k + 2) hAk2 hk2, by rw [e32]; exact hG2 (k + 1) hk1⟩
    · exact ⟨k + 2, k + 1, Or.inr rfl, Or.inl rfl, hG1 (k + 2) hk2, hG4 (k + 1) hCk1 hk1,
        by rw [e22]; exact hG3 k hAk hk, by rw [e12]; exact hG2 (k + 3) hk3⟩
    · exact ⟨k + 2, k + 3, Or.inr rfl, Or.inr rfl, hG1 (k + 2) hk2, hG4 (k + 3) hCk3 hk3,
        by rw [e22]; exact hG3 k hAk hk, by rw [e32]; exact hG2 (k + 1) hk1⟩
  have hJG' : G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCore) = (P' ∩ Q') ∪ (P' ∩ h ⁻¹' (P ∩ Q)) := by
    rw [hJG, union_comm]
  have hcases : ∀ k α γ : Fin 4, (α = k ∨ α = k + 2) → (γ = k + 1 ∨ γ = k + 3) →
      (α = 0 ∧ γ = 3) ∨ (α = 3 ∧ γ = 0) ∨ (α = 1 ∧ γ = 2) ∨ (α = 2 ∧ γ = 1) ∨
        (α = 0 ∧ γ = 1) ∨ (α = 1 ∧ γ = 0) ∨ (α = 2 ∧ γ = 3) ∨ (α = 3 ∧ γ = 2) := by decide
  rcases hcases k α γ hα hγ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (nonempty_plCrossSeamReading_of_crossSeamPage hchart hcc hci hJG hJFc hJSc hJFS
      hinjF hinjS hsurjF hsurjS huniqG himageG hsurjG htubeBdM hfrontG hbdG hFα hFγ hSγ hSα)
  · exact Or.inl (nonempty_plCrossSeamReading_of_crossSeamPage hchart hcc hci hJG hJFc hJSc hJFS
      hinjF hinjS hsurjF hsurjS huniqG himageG hsurjG htubeBdM hfrontG hbdG hFγ hFα hSα hSγ)
  · exact Or.inl (nonempty_plCrossSeamReading_of_crossSeamPage hchart hcc hci hJG' hJSc hJFc
      hJFS.symm hinjS hinjF hsurjS hsurjF huniqG himageG hsurjG htubeBdM hfrontG hbdG hSγ hSα hFα
      hFγ)
  · exact Or.inl (nonempty_plCrossSeamReading_of_crossSeamPage hchart hcc hci hJG' hJSc hJFc
      hJFS.symm hinjS hinjF hsurjS hsurjF huniqG himageG hsurjG htubeBdM hfrontG hbdG hSα hSγ hFγ
      hFα)
  · exact Or.inr (nonempty_plCrossSeamReading_comp_crossQuarterTurn hchart hcc hci hJG hJFc hJSc
      hJFS hinjF hinjS hsurjF hsurjS huniqG himageG hsurjG htubeBdM hfrontG hbdG hFγ hFα hSα hSγ)
  · exact Or.inr (nonempty_plCrossSeamReading_comp_crossQuarterTurn hchart hcc hci hJG hJFc hJSc
      hJFS hinjF hinjS hsurjF hsurjS huniqG himageG hsurjG htubeBdM hfrontG hbdG hFα hFγ hSγ hSα)
  · exact Or.inr (nonempty_plCrossSeamReading_comp_crossQuarterTurn hchart hcc hci hJG' hJSc
      hJFc hJFS.symm hinjS hinjF hsurjS hsurjF huniqG himageG hsurjG htubeBdM hfrontG hbdG hSγ hSα
      hFα hFγ)
  · exact Or.inr (nonempty_plCrossSeamReading_comp_crossQuarterTurn hchart hcc hci hJG' hJSc
      hJFc hJFS.symm hinjS hinjF hsurjS hsurjF huniqG himageG hsurjG htubeBdM hfrontG hbdG hSα hSγ
      hFγ hFα)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/CrossRegluedCellReading.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchDisjointDescent.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u v w

namespace NormalSingularCellData

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}

theorem branchCarrier_subset_or_disjoint_doublePointSet_sdiff_interior [T2Space M]
    (hD : NormalSingularCellData D BdM B) {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsClosed K) (hfront : Disjoint (frontier K) (doublePointPreimage (⇑D) D.domain))
    (b : hD.singularSet.Branch) :
    hD.singularSet.branchCarrier b ⊆ doublePointSet D (D.domain \ interior K) ∨
      Disjoint (hD.singularSet.branchCarrier b) (doublePointSet D (D.domain \ interior K)) := by
  have hpreD : hD.branchPreimage b ⊆ D.domain := fun _ hx => hx.1
  have hPD : D.domain \ interior K ⊆ D.domain := Set.sdiff_subset
  have hpiece : ∀ V : Set (EuclideanSpace ℝ (Fin 2)), V ⊆ hD.branchPreimage b →
      IsPreconnected V → V ⊆ D.domain \ interior K ∨ Disjoint V (D.domain \ interior K) := by
    intro V hV hVconn
    have hVsplit : V ⊆ interior K ∪ Kᶜ := by
      intro x hx
      by_cases hxK : x ∈ K
      · by_cases hxi : x ∈ interior K
        · exact Or.inl hxi
        · exfalso
          have hxf : x ∈ frontier K := by
            rw [hK.frontier_eq]
            exact ⟨hxK, hxi⟩
          exact Set.disjoint_left.mp hfront hxf
            (hD.branchPreimage_subset_doublePointPreimage b (hV hx))
      · exact Or.inr hxK
    rcases hVconn.subset_or_subset isOpen_interior hK.isOpen_compl
        (Set.disjoint_left.mpr fun x hxi hxc => hxc (interior_subset hxi)) hVsplit with
      h | h
    · exact Or.inr (Set.disjoint_left.mpr fun x hx hxP => hxP.2 (h hx))
    · exact Or.inl fun x hx => ⟨hpreD (hV hx), fun hxi => h hx (interior_subset hxi)⟩
  rcases hD.branchProjection_connected_or_two_components b with hconn | hcomp
  · have hpreconn : IsPreconnected (hD.branchPreimage b) :=
      (isConnected_iff_connectedSpace.mpr hconn).isPreconnected
    rcases hpiece (hD.branchPreimage b) Subset.rfl hpreconn with h | h
    · exact Or.inl (hD.branchCarrier_subset_doublePointSet_of_branchPreimage_subset b h)
    · exact Or.inr (hD.disjoint_branchCarrier_doublePointSet_of_subset_image b hpreD hPD
        (hD.branchCarrier_subset_image_branchPreimage b) h)
  · obtain ⟨x, y, -, hunivcc, ⟨e₁, he₁⟩, e₂, he₂⟩ := hcomp
    have hcomponent : ∀ (z : hD.branchPreimage b)
        (e : connectedComponent z ≃ₜ (hD.singularSet.branchComplex b).space),
        (∀ w : connectedComponent z, e w = hD.branchProjection b w) →
        hD.singularSet.branchCarrier b ⊆ D '' (Subtype.val '' connectedComponent z) := by
      intro z e he w hw
      obtain ⟨t, ht, htw⟩ := (hD.singularSet.branchPieceIn b).bijOn.surjOn hw
      obtain ⟨v, hv⟩ : ∃ v : connectedComponent z, e v = ⟨t, ht⟩ :=
        ⟨e.symm ⟨t, ht⟩, e.apply_symm_apply _⟩
      have hproj : hD.branchProjection b (v : hD.branchPreimage b) = ⟨t, ht⟩ :=
        (he v).symm.trans hv
      have hcoord : hD.branchCoordinate b
          ((v : hD.branchPreimage b) : EuclideanSpace ℝ (Fin 2)) = t :=
        congrArg Subtype.val hproj
      have hmem : ((v : hD.branchPreimage b) : EuclideanSpace ℝ (Fin 2)) ∈
          hD.branchPreimage b := (v : hD.branchPreimage b).2
      refine ⟨((v : hD.branchPreimage b) : EuclideanSpace ℝ (Fin 2)),
        ⟨(v : hD.branchPreimage b), v.2, rfl⟩, ?_⟩
      calc D ((v : hD.branchPreimage b) : EuclideanSpace ℝ (Fin 2))
          = (hD.singularSet.branchPieceIn b).map
              (hD.branchCoordinate b
                ((v : hD.branchPreimage b) : EuclideanSpace ℝ (Fin 2))) :=
            (hD.branchPieceIn_map_branchCoordinate b hmem).symm
        _ = (hD.singularSet.branchPieceIn b).map t := by rw [hcoord]
        _ = w := htw
    have hsubcc : ∀ z : hD.branchPreimage b,
        Subtype.val '' connectedComponent z ⊆ hD.branchPreimage b := by
      rintro z - ⟨w, -, rfl⟩
      exact w.2
    have hconncc : ∀ z : hD.branchPreimage b,
        IsPreconnected (Subtype.val '' connectedComponent z) := fun z =>
      isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
    have hunioncc : Subtype.val '' connectedComponent x ∪ Subtype.val '' connectedComponent y =
        hD.branchPreimage b := by
      rw [← Set.image_union, hunivcc]
      simp
    rcases hpiece _ (hsubcc x) (hconncc x) with hx' | hx'
    · rcases hpiece _ (hsubcc y) (hconncc y) with hy' | hy'
      · refine Or.inl (hD.branchCarrier_subset_doublePointSet_of_branchPreimage_subset b ?_)
        rw [← hunioncc]
        exact Set.union_subset hx' hy'
      · exact Or.inr (hD.disjoint_branchCarrier_doublePointSet_of_subset_image b
          ((hsubcc y).trans hpreD) hPD (hcomponent y e₂ he₂) hy')
    · exact Or.inr (hD.disjoint_branchCarrier_doublePointSet_of_subset_image b
        ((hsubcc x).trans hpreD) hPD (hcomponent x e₁ he₁) hx')

open Classical in
theorem exists_descendingSurgery_of_adaptedCleanCap [T2Space M]
    (hD : NormalSingularCellData D BdM B)
    {c : hD.singularSet.Branch} (hc : ¬hD.singularSet.IsBoundaryBranch c)
    {J T Q E E' : Set (EuclideanSpace ℝ (Fin 2))}
    {k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hJ : IsPLSphere 1 J) (hT : IsPLSphere 1 T) (hJT : Disjoint J T)
    (hpre : hD.branchPreimage c = J ∪ T)
    (hQ : IsPLBall 2 Q) (hQsub : Q ⊆ interior D.domain) (hfrontQ : frontier Q = J)
    (hclean : doublePointPreimage (⇑D) D.domain ∩ Q = J) (hinj : InjOn (⇑D) Q)
    (hE : IsPLBall 2 E) (hfrontE : frontier E = T)
    (hk : IsPLHomeomorphOn k E Q) (hkT : k '' T = J) (hkcompat : EqOn (⇑D) (⇑D ∘ k) T)
    (hdisjoint : Disjoint Q E)
    {C : Set M} (hside : IsPLBoundarySide D C BdM)
    (hbuffer : ∀ z ∈ Set.range D.boundary, B ∈ 𝓝[BdM] z)
    (Δ : SingularTwoCell M)
    (hE' : IsPLBall 2 E') (hEE' : E ⊆ interior E') (hE'int : E' ⊆ interior D.domain)
    (hQE' : Disjoint Q E') (hE'clean : (E' \ E) ∩ doublePointPreimage (⇑D) D.domain = ∅)
    (hΔdom : Δ.domain = E') (hΔinj : InjOn (⇑Δ) E')
    (hΔside : ⇑Δ '' E' ⊆ interior (C \ BdM)) (hΔbd : EqOn (⇑Δ) (⇑D) (frontier E'))
    (hΔmeet : ⇑Δ '' E' ∩ ⇑D '' D.domain = ⇑D '' frontier E')
    {Θ : Type v} [TopologicalSpace Θ] {Y : Type w} {ρ : M → Y} {γ : Θ → Y}
    (e : Θ ≃ₜ frontier D.domain) (hloop : ∀ θ, ρ (⇑D (e θ)) = γ θ) :
    ∃ Sg : hD.DescendingSurgery, MapsTo (⇑Sg.cell) Sg.cell.domain C ∧
      (∀ z ∈ Set.range Sg.cell.boundary, B ∈ 𝓝[BdM] z) ∧
        ∃ e' : Θ ≃ₜ frontier Sg.cell.domain, ∀ θ, ρ (⇑Sg.cell (e' θ)) = γ θ := by
  let _ := hc
  let _ := hJ
  let _ := hT
  let _ := hJT
  let _ := hQsub
  let _ := hclean
  let _ := hk
  let _ := hkT
  let _ := hkcompat
  let _ := hdisjoint
  let _ := hQE'
  have hDclosed : IsClosed D.domain := D.isPLBall_domain.isPolyhedron.isCompact.isClosed
  have hQclosed : IsClosed Q := hQ.isPolyhedron.isCompact.isClosed
  have hEclosed : IsClosed E := hE.isPolyhedron.isCompact.isClosed
  have hE'closed : IsClosed E' := hE'.isPolyhedron.isCompact.isClosed
  have hE'D : E' ⊆ D.domain := hE'int.trans interior_subset
  have hJQ : J ⊆ Q := by
    rw [← hfrontQ]
    exact hQclosed.frontier_subset
  have hTint : T ⊆ interior E' := by
    rw [← hfrontE]
    exact hEclosed.frontier_subset.trans hEE'
  have hfrontE' : ∀ x ∈ E', x ∉ interior E' → x ∈ frontier E' := by
    intro x hx hxi
    rw [hE'closed.frontier_eq]
    exact ⟨hx, hxi⟩
  have hfront : Disjoint (frontier E') (doublePointPreimage (⇑D) D.domain) := by
    refine Set.disjoint_left.mpr fun x hx hxd => ?_
    have hmem : x ∈ (E' \ E) ∩ doublePointPreimage (⇑D) D.domain :=
      ⟨⟨hE'closed.frontier_subset hx, fun hxE => hx.2 (hEE' hxE)⟩, hxd⟩
    rw [hE'clean] at hmem
    exact hmem
  have hOpoly : IsPolyhedron (D.domain \ interior E') :=
    D.isPLBall_domain.isPolyhedron.sdiff_interior_of_isPLBall hE'
  have hOclosed : IsClosed (D.domain \ interior E') := hDclosed.sdiff isOpen_interior
  have hseam : E' ∩ (D.domain \ interior E') = frontier E' := by
    refine Subset.antisymm (fun x hx => hfrontE' x hx.1 hx.2.2) fun x hx => ?_
    have hxE' : x ∈ E' := hE'closed.frontier_subset hx
    exact ⟨hxE', hE'D hxE', hx.2⟩
  have hcover : E' ∪ (D.domain \ interior E') = D.domain := by
    refine Subset.antisymm (union_subset hE'D Set.sdiff_subset) fun x hx => ?_
    by_cases hxi : x ∈ interior E'
    · exact Or.inl (interior_subset hxi)
    · exact Or.inr ⟨hx, hxi⟩
  have hΔPL : IsPLOn 2 3 (⇑Δ) E' := by
    rw [← hΔdom]
    exact Δ.isPLOn
  have hΔcont : ContinuousOn (⇑Δ) E' := by
    rw [← hΔdom]
    exact Δ.continuousOn
  have hDPL : IsPLOn 2 3 (⇑D) (D.domain \ interior E') :=
    D.isPLOn.mono_of_isPolyhedron hOpoly Set.sdiff_subset
  have hagree : EqOn (⇑Δ) (⇑D) (E' ∩ (D.domain \ interior E')) := by
    rw [hseam]
    exact hΔbd
  have hPL : IsPLOn 2 3 (E'.piecewise (⇑Δ) (⇑D)) D.domain := by
    have h := IsPLOn.piecewise_of_isClosed hΔPL hDPL hE'closed hOclosed hagree
    rwa [hcover] at h
  obtain ⟨G, hGdom, hGE', hGout⟩ : ∃ G : SingularTwoCell M, G.domain = D.domain ∧
      (∀ x ∈ E', ⇑G x = ⇑Δ x) ∧ ∀ x, x ∉ E' → ⇑G x = ⇑D x :=
    ⟨⟨D.domain, D.isPLBall_domain, E'.piecewise (⇑Δ) (⇑D), hPL⟩, rfl,
      fun x hx => Set.piecewise_eq_of_mem _ _ _ hx,
      fun x hx => Set.piecewise_eq_of_notMem _ _ _ hx⟩
  have hGO : ∀ x ∈ D.domain \ interior E', ⇑G x = ⇑D x := by
    intro x hx
    by_cases hxE' : x ∈ E'
    · rw [hGE' x hxE']
      exact hΔbd (hfrontE' x hxE' hx.2)
    · exact hGout x hxE'
  have hGcont : ContinuousOn (⇑G) D.domain := by
    rw [← hGdom]
    exact G.continuousOn
  have hmix : ∀ x ∈ interior E', ∀ y ∈ D.domain, ⇑Δ x ≠ ⇑D y := by
    intro x hx y hy hxy
    have hmem : ⇑Δ x ∈ ⇑Δ '' E' ∩ ⇑D '' D.domain :=
      ⟨⟨x, interior_subset hx, rfl⟩, ⟨y, hy, hxy.symm⟩⟩
    rw [hΔmeet] at hmem
    obtain ⟨z, hz, hzx⟩ := hmem
    have hzx' : z = x :=
      hΔinj (hE'closed.frontier_subset hz) (interior_subset hx) ((hΔbd hz).trans hzx)
    exact hz.2 (hzx' ▸ hx)
  have hdps : doublePointSet (⇑G) G.domain = doublePointSet (⇑D) (D.domain \ interior E') := by
    ext y
    constructor
    · rintro ⟨u, hu, v, hv, huv, huy, hvy⟩
      rw [hGdom] at hu hv
      by_cases hui : u ∈ interior E' <;> by_cases hvi : v ∈ interior E'
      · exact absurd (hΔinj (interior_subset hui) (interior_subset hvi)
          ((hGE' u (interior_subset hui)).symm.trans
            (huy.trans (hvy.symm.trans (hGE' v (interior_subset hvi)))))) huv
      · exact absurd ((hGE' u (interior_subset hui)).symm.trans
          (huy.trans (hvy.symm.trans (hGO v ⟨hv, hvi⟩)))) (hmix u hui v hv)
      · exact absurd ((hGE' v (interior_subset hvi)).symm.trans
          (hvy.trans (huy.symm.trans (hGO u ⟨hu, hui⟩)))) (hmix v hvi u hu)
      · exact ⟨u, ⟨hu, hui⟩, v, ⟨hv, hvi⟩, huv, (hGO u ⟨hu, hui⟩).symm.trans huy,
          (hGO v ⟨hv, hvi⟩).symm.trans hvy⟩
    · rintro ⟨u, hu, v, hv, huv, huy, hvy⟩
      have hu' : u ∈ G.domain := by
        rw [hGdom]
        exact hu.1
      have hv' : v ∈ G.domain := by
        rw [hGdom]
        exact hv.1
      exact ⟨u, hu', v, hv', huv, (hGO u hu).trans huy, (hGO v hv).trans hvy⟩
  have hdsub : doublePointSet (⇑G) G.domain ⊆ doublePointSet (⇑D) D.domain := by
    rw [hdps]
    rintro z ⟨u, hu, v, hv, huv, huz, hvz⟩
    exact ⟨u, hu.1, v, hv.1, huv, huz, hvz⟩
  have hdoubleOut : ∀ u ∈ D.domain \ interior E', ∀ v ∈ D.domain \ interior E', u ≠ v →
      ⇑D u = ⇑D v → u ∉ E' := by
    intro u hu v hv huv huv' huE'
    exact Set.disjoint_left.mp hfront (hfrontE' u huE' hu.2)
      ⟨hu.1, u, hu.1, v, hv.1, huv, rfl, huv'.symm⟩
  have hfibreOut : ∀ y ∈ doublePointSet (⇑G) G.domain,
      D.domain ∩ ⇑D ⁻¹' {y} ⊆ D.domain \ E' := by
    intro y hy
    rw [hdps] at hy
    obtain ⟨u, hu, v, hv, huv, huy, hvy⟩ := hy
    have hfib := fiber_eq_pair_of_encard_le_two (⇑D) D.domain hu.1 hv.1 huv huy hvy
      (hD.fiber_le_two y)
    rw [hfib]
    rintro w (rfl | rfl)
    · exact ⟨hu.1, hdoubleOut w hu v hv huv (huy.trans hvy.symm)⟩
    · exact ⟨hv.1, hdoubleOut w hv u hu (Ne.symm huv) (hvy.trans huy.symm)⟩
  have hΔnot : ∀ y ∈ doublePointSet (⇑G) G.domain, y ∉ ⇑Δ '' E' := by
    intro y hy hyΔ
    have hyD : y ∈ ⇑D '' D.domain := by
      have hy' := hy
      rw [hdps] at hy'
      obtain ⟨u, hu, -, -, -, huy, -⟩ := hy'
      exact ⟨u, hu.1, huy⟩
    have hmem : y ∈ ⇑Δ '' E' ∩ ⇑D '' D.domain := ⟨hyΔ, hyD⟩
    rw [hΔmeet] at hmem
    obtain ⟨z, hz, hzy⟩ := hmem
    have hzE' : z ∈ E' := hE'closed.frontier_subset hz
    exact (hfibreOut y hy ⟨hE'D hzE', hzy⟩).2 hzE'
  have hΔclosed : IsClosed (⇑Δ '' E') :=
    (hE'.isPolyhedron.isCompact.image_of_continuousOn hΔcont).isClosed
  have hfibreEq : ∀ y ∈ doublePointSet (⇑G) G.domain,
      ∀ᶠ z in 𝓝 y, D.domain ∩ ⇑D ⁻¹' {z} = D.domain ∩ ⇑G ⁻¹' {z} := by
    intro y hy
    obtain ⟨a, b, hab, hfib⟩ := hD.exists_fiber_eq_pair (hdsub hy)
    have hsub := hfibreOut y hy
    rw [hfib] at hsub
    have ha : a ∈ D.domain \ E' := hsub (Or.inl rfl)
    have hb : b ∈ D.domain \ E' := hsub (Or.inr rfl)
    have hnhdsa : D.domain \ E' ∈ 𝓝[D.domain] a :=
      Filter.inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (hE'closed.isOpen_compl.mem_nhds ha.2))
    have hnhdsb : D.domain \ E' ∈ 𝓝[D.domain] b :=
      Filter.inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (hE'closed.isOpen_compl.mem_nhds hb.2))
    filter_upwards [eventually_preimage_subset_union_of_fiber_eq_pair (⇑D)
      D.isPLBall_domain.isPolyhedron.isCompact D.continuousOn hfib hnhdsa hnhdsb,
      hΔclosed.isOpen_compl.mem_nhds (hΔnot y hy)] with z hz hzΔ
    have hzout : D.domain ∩ ⇑D ⁻¹' {z} ⊆ D.domain \ E' := fun w hw => (hz hw).elim id id
    refine Subset.antisymm (fun w hw => ⟨hw.1, ?_⟩) fun w hw => ⟨hw.1, ?_⟩
    · change ⇑G w = z
      rw [hGout w (hzout hw).2]
      exact hw.2
    · have hwz : ⇑G w = z := hw.2
      have hwE' : w ∉ E' := fun hwE' => hzΔ ⟨w, hwE', (hGE' w hwE').symm.trans hwz⟩
      change ⇑D w = z
      rw [← hGout w hwE']
      exact hwz
  have hinjtransfer : ∀ U : Set (EuclideanSpace ℝ (Fin 2)), U ⊆ D.domain → InjOn (⇑D) U →
      InjOn (⇑G) U := by
    intro U hUD hU x hx y hy hxy
    by_cases hxi : x ∈ interior E' <;> by_cases hyi : y ∈ interior E'
    · exact hΔinj (interior_subset hxi) (interior_subset hyi)
        ((hGE' x (interior_subset hxi)).symm.trans (hxy.trans (hGE' y (interior_subset hyi))))
    · exact absurd ((hGE' x (interior_subset hxi)).symm.trans
        (hxy.trans (hGO y ⟨hUD hy, hyi⟩))) (hmix x hxi y (hUD hy))
    · exact absurd ((hGE' y (interior_subset hyi)).symm.trans
        (hxy.symm.trans (hGO x ⟨hUD hx, hxi⟩))) (hmix y hyi x (hUD hx))
    · exact hU hx hy ((hGO x ⟨hUD hx, hxi⟩).symm.trans (hxy.trans (hGO y ⟨hUD hy, hyi⟩)))
  have hloc : ∀ x ∈ G.domain, ∃ W ∈ 𝓝[G.domain] x, InjOn (⇑G) W := by
    rw [hGdom]
    intro x hx
    obtain ⟨U, hU, hUinj⟩ := hD.locallyInjective x hx
    exact ⟨U ∩ D.domain, Filter.inter_mem hU self_mem_nhdsWithin,
      hinjtransfer _ inter_subset_right (hUinj.mono inter_subset_left)⟩
  have hfibre : ∀ y : M, (G.domain ∩ ⇑G ⁻¹' {y}).encard ≤ 2 := by
    intro y
    rw [hGdom]
    by_cases hyΔ : y ∈ ⇑Δ '' E'
    · obtain ⟨x₀, hx₀, hx₀y⟩ := hyΔ
      have hsub : D.domain ∩ ⇑G ⁻¹' {y} ⊆ {x₀} := by
        rintro w ⟨hwD, hwy⟩
        have hwy' : ⇑G w = y := hwy
        by_cases hwE' : w ∈ E'
        · exact hΔinj hwE' hx₀ ((hGE' w hwE').symm.trans (hwy'.trans hx₀y.symm))
        · exfalso
          have hDw : ⇑D w = y := (hGout w hwE').symm.trans hwy'
          have hmem : y ∈ ⇑Δ '' E' ∩ ⇑D '' D.domain := ⟨⟨x₀, hx₀, hx₀y⟩, ⟨w, hwD, hDw⟩⟩
          rw [hΔmeet] at hmem
          obtain ⟨z, hz, hzy⟩ := hmem
          have hzE' : z ∈ E' := hE'closed.frontier_subset hz
          have hzw : z ≠ w := fun h => hwE' (h ▸ hzE')
          exact Set.disjoint_left.mp hfront hz
            ⟨hE'D hzE', z, hE'D hzE', w, hwD, hzw, rfl, hDw.trans hzy.symm⟩
      calc (D.domain ∩ ⇑G ⁻¹' {y}).encard
          ≤ ({x₀} : Set (EuclideanSpace ℝ (Fin 2))).encard := Set.encard_mono hsub
        _ = 1 := Set.encard_singleton x₀
        _ ≤ 2 := by norm_num
    · have hsub : D.domain ∩ ⇑G ⁻¹' {y} ⊆ D.domain ∩ ⇑D ⁻¹' {y} := by
        rintro w ⟨hwD, hwy⟩
        have hwy' : ⇑G w = y := hwy
        have hwE' : w ∉ E' := fun hwE' => hyΔ ⟨w, hwE', (hGE' w hwE').symm.trans hwy'⟩
        exact ⟨hwD, (hGout w hwE').symm.trans hwy'⟩
      exact (Set.encard_mono hsub).trans (hD.fiber_le_two y)
  have hfrontsub : frontier D.domain ⊆ D.domain \ E' := by
    intro x hx
    have hxD : x ∈ D.domain := D.frontier_subset_domain hx
    exact ⟨hxD, fun hxE' => (mem_interior_iff_notMem_frontier hxD).mp (hE'int hxE') hx⟩
  have hoff : EqOn (⇑G) (⇑D) (D.domain \ E') := fun x hx => hGout x hx.2
  have hrangeim : ∀ H : SingularTwoCell M, Set.range H.boundary = ⇑H '' frontier H.domain := by
    intro H
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨x, x.property, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hrange : Set.range G.boundary = Set.range D.boundary := by
    rw [hrangeim G, hrangeim D, hGdom]
    exact Set.image_congr fun x hx => hoff (hfrontsub hx)
  have himage : ⇑G '' G.domain ⊆ ⇑D '' D.domain ∪ ⇑Δ '' E' := by
    rw [hGdom]
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxE' : x ∈ E'
    · exact Or.inr ⟨x, hxE', (hGE' x hxE').symm⟩
    · exact Or.inl ⟨x, hx, (hGout x hxE').symm⟩
  have hΔBd : Disjoint (⇑Δ '' E') BdM :=
    Set.disjoint_left.mpr fun y hy hyB => (interior_subset (hΔside hy)).2 hyB
  have hrangeB : Set.range G.boundary ⊆ B := by
    rw [hrange]
    exact hD.boundary_image_subset
  have hinterBd : ⇑G '' G.domain ∩ BdM = Set.range G.boundary := by
    refine Subset.antisymm (fun y hy => ?_) fun y hy => ⟨?_, ?_⟩
    · rcases himage hy.1 with hyD | hyΔ
      · rw [hrange, ← hD.image_inter_boundary]
        exact ⟨hyD, hy.2⟩
      · exact absurd hy.2 (Set.disjoint_left.mp hΔBd hyΔ)
    · rw [hrangeim G] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, G.frontier_subset_domain hx, rfl⟩
    · have hyD : y ∈ ⇑D '' D.domain ∩ BdM := by
        rw [hD.image_inter_boundary, ← hrange]
        exact hy
      exact hyD.2
  have hmiss : Disjoint (doublePointSet (⇑G) G.domain) (hD.singularSet.branchCarrier c) := by
    rw [hdps]
    refine Set.disjoint_left.mpr fun y hy hycar => ?_
    obtain ⟨u, hu, v, hv, huv, huy, hvy⟩ := hy
    have hpreJ : ∀ w ∈ D.domain \ interior E', ⇑D w = y → w ∈ J := by
      intro w hw hwy
      have hwcar : ⇑D w ∈ hD.singularSet.branchCarrier c := by
        rw [hwy]
        exact hycar
      have hwpre : w ∈ hD.branchPreimage c := ⟨hw.1, hwcar⟩
      rw [hpre] at hwpre
      exact hwpre.resolve_right fun hwT => hw.2 (hTint hwT)
    exact huv (hinj (hJQ (hpreJ u hu huy)) (hJQ (hpreJ v hv hvy)) (huy.trans hvy.symm))
  have hcross : ∀ y ∈ doublePointSet (⇑G) G.domain,
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (⇑e ∘ ⇑G) (G.domain ∩ ⇑G ⁻¹' e.source)
          (⇑e '' (e.source ∩ BdM)) (e y) := by
    intro y hy
    obtain ⟨e, he, hye, hcr⟩ := hD.crossing y (hdsub hy)
    refine ⟨e, he, hye, ?_⟩
    rw [hGdom]
    exact HasPLNormalDoubleCrossingAt.of_eventually_eq_fiber
      (e.continuousOn.comp (hGcont.mono inter_subset_left) fun _ hx => hx.2)
      (eventually_eq_inter_fiber_comp_openPartialHomeomorph e D.domain hye (hfibreEq y hy)) hcr
  have hcompact : IsCompact (doublePointSet (⇑G) G.domain) :=
    isCompact_doublePointSet_of_isLocallyInjective
      G.isPLBall_domain.isPolyhedron.isCompact G.continuousOn
      (Covering.isLocallyInjective_domRestrict_iff.mpr hloc)
  have hSclosed : IsClosed (⇑D '' frontier E') :=
    ((hE'.isPolyhedron.isCompact.of_isClosed_subset isClosed_frontier
      hE'closed.frontier_subset).image_of_continuousOn
        (D.continuousOn.mono (hE'closed.frontier_subset.trans hE'D))).isClosed
  have hSdisj : Disjoint (doublePointSet (⇑D) (D.domain \ interior E'))
      (⇑D '' frontier E') := by
    refine Set.disjoint_left.mpr fun y hy hyS => ?_
    have hyG : y ∈ doublePointSet (⇑G) G.domain := by
      rw [hdps]
      exact hy
    obtain ⟨z, hz, hzy⟩ := hyS
    have hzE' : z ∈ E' := hE'closed.frontier_subset hz
    exact (hfibreOut y hyG ⟨hE'D hzE', hzy⟩).2 hzE'
  have hopenO := doublePointSet_mem_nhdsWithin_of_pullback (r := id)
    (O := D.domain \ interior E') (Q := D.domain \ interior E') (S := ⇑D '' frontier E')
    D.isPLBall_domain.isPolyhedron.isCompact D.continuousOn hD.fiber_le_two
    (fun x hx => hx.1) (fun _ _ => rfl) (injOn_id _) (fun _ hx => hx)
    (fun x hx hxS => by
      have hxE' : x ∉ E' := fun hxE' => hxS ⟨x, hfrontE' x hxE' hx.2, rfl⟩
      exact Filter.mem_of_superset
        (Filter.inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (hE'closed.isOpen_compl.mem_nhds hxE')))
        fun w hw => ⟨hw.1, fun hwi => hw.2 (interior_subset hwi)⟩)
    (fun x hx _ => ⟨x, hx, rfl⟩) hSclosed hSdisj
  have hopenin : ∀ y ∈ doublePointSet (⇑G) G.domain,
      doublePointSet (⇑G) G.domain ∈ 𝓝[doublePointSet (⇑D) D.domain] y := by
    rw [hdps]
    exact hopenO
  let hG : NormalSingularCellData G BdM B :=
    { locallyInjective := hloc
      fiber_le_two := hfibre
      boundary_image_subset := hrangeB
      image_inter_boundary := hinterBd
      singularSet := Classical.choice
        (hD.singularSet.restrict_to_clopen_doublePointSet hdsub hcompact hopenin)
      crossing := hcross }
  have hwhole : ∀ a : hD.singularSet.Branch,
      hD.singularSet.branchCarrier a ⊆ doublePointSet (⇑G) G.domain ∨
        Disjoint (hD.singularSet.branchCarrier a) (doublePointSet (⇑G) G.domain) := by
    intro a
    rw [hdps]
    exact hD.branchCarrier_subset_or_disjoint_doublePointSet_sdiff_interior hE'closed hfront a
  refine ⟨DescendingSurgery.ofBranchInjection hD hG
    (hD.singularSet.branchOrigin hG.singularSet hdsub)
    (hD.singularSet.injective_branchOrigin_of_subset_or_disjoint hG.singularSet hdsub hwhole)
    (hD.singularSet.branchOrigin_ne hG.singularSet hdsub hmiss), ?_, ?_, ?_⟩
  · change MapsTo (⇑G) G.domain C
    rw [hGdom]
    intro x hx
    by_cases hxE' : x ∈ E'
    · rw [hGE' x hxE']
      exact (interior_subset (hΔside ⟨x, hxE', rfl⟩)).1
    · rw [hGout x hxE']
      exact hside.1 ⟨x, hx, rfl⟩
  · intro z hz
    exact hbuffer z (hrange.subset hz)
  · change ∃ e' : Θ ≃ₜ frontier G.domain, ∀ θ, ρ (⇑G (e' θ)) = γ θ
    refine ⟨e.trans (Homeomorph.setCongr (congrArg frontier hGdom).symm), fun θ => ?_⟩
    change ρ (⇑G ((e θ : frontier D.domain) : EuclideanSpace ℝ (Fin 2))) = γ θ
    rw [hoff (hfrontsub (e θ).property)]
    exact hloop θ

end NormalSingularCellData

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchDisjointDescent.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundaryCaseFromTube.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u v w

namespace NormalSingularCellData

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}

private theorem exists_resolved_surgery_with_boundaryWordWitness
    [T2Space M] {U : Set M} {hD : NormalSingularCellData D BdM B}
    {c : hD.singularSet.Branch}
    (T : CrossSeamTubeData hD c U) {G cell : SingularTwoCell M}
    {coord : EuclideanSpace ℝ (Fin 2) → Bool × ((ℝ × ℝ) × ℝ)}
    (hdomain : cell.domain = G.domain)
    (hcoord : BijOn coord (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)) bentSource)
    (hreglued : EqOn G (T.chart ∘ crossSeamInclude ∘ coord)
      (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)))
    (hresolved : EqOn cell (T.chart ∘ crossSeamResolve ∘ coord)
      (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)))
    (hcompl : EqOn cell G (G.domain \ ⇑G ⁻¹' (T.chart '' spliceCylinder)))
    (hG : hD.IsCrossRegluedCell c G)
    (hendDisks : T.chart '' spliceEndDisks ⊆ B)
    (hends : ∀ x ∈ G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder),
      x ∈ frontier G.domain ↔ (coord x).2.2 = 0 ∨ (coord x).2.2 = 1)
    (htubeBdM : T.chart '' spliceCylinder ∩ BdM ⊆ T.chart '' spliceEndDisks)
    (hBdM : B ⊆ BdM)
    {W : Set M} (hside : MapsTo (⇑D) D.domain W)
    (htubeW : T.chart '' spliceCylinder ⊆ W)
    (hbufferD : ∀ z ∈ Set.range D.boundary, B ∈ 𝓝[BdM] z)
    (hendBuffer : ∀ z ∈ T.chart '' spliceEndDisks, B ∈ 𝓝[BdM] z)
    {X : Type v} [TopologicalSpace X] {ρ : X → M}
    (hρ : IsEmbedding ρ) (hrange : B ⊆ Set.range ρ) {word : freeLoop X}
    (Wraw : BoundaryWordWitness G ρ word)
    {Ω₁ Ω₂ : Set loopCircle} (hΩ₁ : IsClosed Ω₁) (hΩ₂ : IsClosed Ω₂)
    (hcover : Ω₁ ∪ Ω₂ = univ)
    (hcocont : ContinuousOn (fun θ => coord ↑(Wraw.param θ)) Ω₁)
    (hΩ₁tube : ∀ θ ∈ Ω₁, ⇑G ↑(Wraw.param θ) ∈ T.chart '' spliceCylinder)
    (hΩ₁max : ∀ θ, ⇑G ↑(Wraw.param θ) ∈ T.chart '' spliceCylinder → θ ∈ Ω₁)
    (hlateral : ∀ θ ∈ Ω₁ ∩ Ω₂, (coord ↑(Wraw.param θ)).2.1 ∈ spliceSquareBoundary) :
    ∃ Sg : hD.DescendingSurgery,
      MapsTo (⇑Sg.cell) Sg.cell.domain W ∧
      (∀ z ∈ Set.range Sg.cell.boundary, B ∈ 𝓝[BdM] z) ∧
      Nonempty (BoundaryWordWitness Sg.cell ρ word) := by
  classical
  have hGD : doublePointSet G G.domain \ T.chart '' spliceCylinder =
      doublePointSet D D.domain \ T.chart '' spliceCylinder := by
    rw [hD.doublePointSet_eq_of_isCrossRegluedCell hG]
  let Rdata : CrossSeamRegluedData T G :=
    { cell := cell, domain_eq := hdomain, coord := coord, bijOn_coord := hcoord,
      reglued_eq := hreglued, resolved_eq := hresolved, eqOn_compl := hcompl }
  have hdouble : doublePointSet cell cell.domain =
      doublePointSet D D.domain \ hD.singularSet.branchCarrier c :=
    Rdata.doublePointSet_cell_eq hGD
  have hcell : NormalSingularCellData cell BdM B :=
    Rdata.normalOfTube hGD (hD.locallyInjective_of_isCrossRegluedCell hG)
      (hD.fiber_le_two_of_isCrossRegluedCell hG)
      (hD.range_boundary_subset_of_isCrossRegluedCell hG)
      (hD.image_inter_boundary_of_isCrossRegluedCell hG)
      (hD.crossing_outside_of_isCrossRegluedCell hG T.branchCarrier_subset_tube) hendDisks
      hends htubeBdM hBdM
  have hdom : ∀ θ : loopCircle, (Wraw.param θ : EuclideanSpace ℝ (Fin 2)) ∈ G.domain :=
    fun θ => G.frontier_subset_domain (Wraw.param θ).2
  have hmem₁ : ∀ θ ∈ Ω₁, (Wraw.param θ : EuclideanSpace ℝ (Fin 2)) ∈
      G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder) :=
    fun θ hθ => ⟨hdom θ, hΩ₁tube θ hθ⟩
  have hrest : ∀ θ ∈ Ω₂, ⇑cell ↑(Wraw.param θ) = ⇑G ↑(Wraw.param θ) := by
    intro θ hθ
    by_cases hcyl : ⇑G ↑(Wraw.param θ) ∈ T.chart '' spliceCylinder
    · have hmem : (Wraw.param θ : EuclideanSpace ℝ (Fin 2)) ∈
          G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder) := ⟨hdom θ, hcyl⟩
      have hq : coord ↑(Wraw.param θ) ∈ bentSource := hcoord.mapsTo hmem
      have hlat := hlateral θ ⟨hΩ₁max θ hcyl, hθ⟩
      have hmodel : crossSeamResolve (coord ↑(Wraw.param θ)) =
          crossSeamInclude (coord ↑(Wraw.param θ)) :=
        ((crossSeamResolveHomotopy_one _).symm.trans
            (crossSeamResolveHomotopy_eq_of_mem_lateral 1 hq hlat)).trans
          ((crossSeamResolveHomotopy_eq_of_mem_lateral 0 hq hlat).symm.trans
            (crossSeamResolveHomotopy_zero _))
      exact (hresolved hmem).trans ((congrArg T.chart hmodel).trans (hreglued hmem).symm)
    · exact hcompl ⟨hdom θ, hcyl⟩
  have hdisk : T.chart '' spliceEndDisks ⊆ Set.range ρ := Subset.trans hendDisks hrange
  obtain ⟨Wcross⟩ := exists_boundaryWordWitness_of_crossSeamBoundary (cell := cell) hρ hdomain
    T.isTube.continuousOn_chart Wraw hΩ₁ hΩ₂ hcover
    (co := fun θ => coord ↑(Wraw.param θ)) hcocont (fun θ hθ => hcoord.mapsTo (hmem₁ θ hθ))
    (fun θ hθ => hreglued (hmem₁ θ hθ)) (fun θ hθ => hresolved (hmem₁ θ hθ)) hrest hlateral
    (fun θ hθ => (hends _ (hmem₁ θ hθ)).mp (Wraw.param θ).2) hdisk
  have hcellside : MapsTo (⇑cell) cell.domain W := by
    intro z hz
    have hzG : z ∈ G.domain := hdomain ▸ hz
    by_cases hzTube : G z ∈ T.chart '' spliceCylinder
    · exact htubeW (Rdata.mapsTo_cell_tube ⟨hzG, hzTube⟩)
    · obtain ⟨y, hy, heq⟩ := hD.image_subset_of_isCrossRegluedCell hG
        ⟨z, hzG, (hcompl ⟨hzG, hzTube⟩).symm⟩
      exact heq ▸ hside hy
  have hcellbuffer : ∀ z ∈ Set.range cell.boundary, B ∈ 𝓝[BdM] z := by
    rintro z ⟨t, rfl⟩
    have htcell : (t : EuclideanSpace ℝ (Fin 2)) ∈ cell.domain :=
      cell.frontier_subset_domain t.property
    have htG : (t : EuclideanSpace ℝ (Fin 2)) ∈ G.domain := hdomain ▸ htcell
    have htBd : cell t ∈ BdM := hBdM (hcell.boundary_image_subset ⟨t, rfl⟩)
    by_cases htTube : G t ∈ T.chart '' spliceCylinder
    · exact hendBuffer _ (htubeBdM ⟨Rdata.mapsTo_cell_tube ⟨htG, htTube⟩, htBd⟩)
    · apply hbufferD
      apply hD.image_inter_boundary.subset
      exact ⟨hD.image_subset_of_isCrossRegluedCell hG
        ⟨t, htG, (hcompl ⟨htG, htTube⟩).symm⟩, htBd⟩
  let Sg := (crossSeamResolutionDataOfTube (T := T) (G := G) Rdata hcell
    (hD.image_subset_of_isCrossRegluedCell hG) hGD
    (hD.deletedBranchEquiv hcell c hdouble)
    (fun b => hD.branchCarrier_deletedBranchEquiv hcell c hdouble b)).toDescendingSurgery
  exact ⟨Sg, hcellside, hcellbuffer, ⟨Wcross⟩⟩

theorem exists_descendingSurgery_side_buffer_of_crossSeamTube_reversing
    [T2Space M] {U : Set M} {hD : NormalSingularCellData D BdM B}
    {c : hD.singularSet.Branch}
    (T : CrossSeamTubeData hD c U) {G cell : SingularTwoCell M}
    {coord : EuclideanSpace ℝ (Fin 2) → Bool × ((ℝ × ℝ) × ℝ)}
    (hdomain : cell.domain = G.domain)
    (hcoord : BijOn coord (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)) bentSource)
    (hreglued : EqOn G (T.chart ∘ crossSeamInclude ∘ coord)
      (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)))
    (hresolved : EqOn cell (T.chart ∘ crossSeamResolve ∘ coord)
      (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)))
    (hcompl : EqOn cell G (G.domain \ ⇑G ⁻¹' (T.chart '' spliceCylinder)))
    (hG : hD.IsCrossRegluedCell c G)
    (hendDisks : T.chart '' spliceEndDisks ⊆ B)
    (hends : ∀ x ∈ G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder),
      x ∈ frontier G.domain ↔ (coord x).2.2 = 0 ∨ (coord x).2.2 = 1)
    (htubeBdM : T.chart '' spliceCylinder ∩ BdM ⊆ T.chart '' spliceEndDisks)
    (hBdM : B ⊆ BdM)
    {W : Set M} (hside : MapsTo (⇑D) D.domain W)
    (htubeW : T.chart '' spliceCylinder ⊆ W)
    (hbufferD : ∀ z ∈ Set.range D.boundary, B ∈ 𝓝[BdM] z)
    (hendBuffer : ∀ z ∈ T.chart '' spliceEndDisks, B ∈ 𝓝[BdM] z)
    {Gd : SingularTwoCell M} (hGd : hD.IsBoundarySurgeryCell c Gd)
    {Q : Type w} [TopologicalSpace Q] {p' q' u' v' : Q}
    (σ₀ : Path p' q') (τ₀ : Path q' u') (υ₀ : Path u' v') (φ₀ : Path v' p')
    (ev : loopCircle → Q)
    (hev : ∀ θ, ev θ = pathToCircle (σ₀.trans (τ₀.trans (υ₀.trans φ₀))) θ)
    {X : Type v} [TopologicalSpace X] [PathConnectedSpace X] {f : Q → X} {x a b : X}
    {σ υ : Path a b} {τ φ : Path b a}
    (hσ : ∀ t, σ t = f (σ₀ t)) (hτ : ∀ t, τ t = f (τ₀ t)) (hυ : ∀ t, υ t = f (υ₀ t))
    (hφ : ∀ t, φ t = f (φ₀ t)) (γ : freeLoop X) (hγ : ∀ θ, γ θ = f (ev θ))
    {N : Subgroup (FundamentalGroup X x)} [N.Normal] (hγN : ¬loopClassMeets γ x N)
    {ρ : X → M} (hρ : IsEmbedding ρ) (hrange : B ⊆ Set.range ρ)
    (Wdirect : BoundaryWordWitness Gd ρ (pathToCircle (σ.trans υ.symm)))
    (Wraw : BoundaryWordWitness G ρ (pathToCircle (σ.trans (φ.trans (υ.trans τ)))))
    {Ω₁ Ω₂ : Set loopCircle} (hΩ₁ : IsClosed Ω₁) (hΩ₂ : IsClosed Ω₂)
    (hcover : Ω₁ ∪ Ω₂ = univ)
    (hcocont : ContinuousOn (fun θ => coord ↑(Wraw.param θ)) Ω₁)
    (hΩ₁tube : ∀ θ ∈ Ω₁, ⇑G ↑(Wraw.param θ) ∈ T.chart '' spliceCylinder)
    (hΩ₁max : ∀ θ, ⇑G ↑(Wraw.param θ) ∈ T.chart '' spliceCylinder → θ ∈ Ω₁)
    (hlateral : ∀ θ ∈ Ω₁ ∩ Ω₂, (coord ↑(Wraw.param θ)).2.1 ∈ spliceSquareBoundary) :
    ∃ (Sg : hD.DescendingSurgery) (e : loopCircle ≃ₜ frontier Sg.cell.domain)
      (δ : freeLoop X),
      MapsTo (⇑Sg.cell) Sg.cell.domain W ∧
      (∀ z ∈ Set.range Sg.cell.boundary, B ∈ 𝓝[BdM] z) ∧
      (∀ θ, ρ (δ θ) = Sg.cell (e θ)) ∧ ¬loopClassMeets δ x N := by
  classical
  obtain ⟨hnormal⟩ := hD.nonempty_normalSingularCellData_of_isBoundarySurgeryCell hGd
  obtain ⟨origin, hinj, hmiss⟩ := hD.exists_branchOrigin_of_isBoundarySurgeryCell hGd hnormal
  have hdirectSide : MapsTo (⇑Gd) Gd.domain W := by
    intro z hz
    obtain ⟨y, hy, heq⟩ := hD.image_subset_of_isBoundarySurgeryCell hGd ⟨z, hz, rfl⟩
    exact heq ▸ hside hy
  have hdirectBuffer : ∀ z ∈ Set.range Gd.boundary, B ∈ 𝓝[BdM] z := by
    intro z hz
    have hzd := hnormal.image_inter_boundary.symm.subset hz
    exact hbufferD z (hD.image_inter_boundary.subset
      ⟨hD.image_subset_of_isBoundarySurgeryCell hGd hzd.1, hzd.2⟩)
  obtain ⟨Sg, hSgside, hSgbuffer, ⟨Wcross⟩⟩ :=
    exists_resolved_surgery_with_boundaryWordWitness T hdomain hcoord hreglued hresolved
      hcompl hG hendDisks hends htubeBdM hBdM hside htubeW hbufferD hendBuffer
      hρ hrange Wraw hΩ₁ hΩ₂ hcover hcocont hΩ₁tube hΩ₁max hlateral
  rcases not_loopClassMeets_or_not_loopClassMeets_of_four_boundary_arcs_reversing σ₀ τ₀ υ₀ φ₀
    ev hev (PathConnectedSpace.somePath x a) (PathConnectedSpace.somePath a b)
    hσ hτ hυ hφ γ hγ N hγN with hdir | hcross
  · exact ⟨DescendingSurgery.ofBranchInjection hD hnormal origin hinj hmiss,
      Wdirect.param, Wdirect.loop, hdirectSide, hdirectBuffer, Wdirect.realizes,
      fun h => hdir ((Wdirect.loopClassMeets_iff x N).mp h)⟩
  · exact ⟨Sg, Wcross.param, Wcross.loop, hSgside, hSgbuffer, Wcross.realizes,
      fun h => hcross ((Wcross.loopClassMeets_iff x N).mp h)⟩

theorem exists_descendingSurgery_side_buffer_of_crossSeamTube_preserving
    [T2Space M] {U : Set M} {hD : NormalSingularCellData D BdM B}
    {c : hD.singularSet.Branch}
    (T : CrossSeamTubeData hD c U) {G cell : SingularTwoCell M}
    {coord : EuclideanSpace ℝ (Fin 2) → Bool × ((ℝ × ℝ) × ℝ)}
    (hdomain : cell.domain = G.domain)
    (hcoord : BijOn coord (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)) bentSource)
    (hreglued : EqOn G (T.chart ∘ crossSeamInclude ∘ coord)
      (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)))
    (hresolved : EqOn cell (T.chart ∘ crossSeamResolve ∘ coord)
      (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)))
    (hcompl : EqOn cell G (G.domain \ ⇑G ⁻¹' (T.chart '' spliceCylinder)))
    (hG : hD.IsCrossRegluedCell c G)
    (hendDisks : T.chart '' spliceEndDisks ⊆ B)
    (hends : ∀ x ∈ G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder),
      x ∈ frontier G.domain ↔ (coord x).2.2 = 0 ∨ (coord x).2.2 = 1)
    (htubeBdM : T.chart '' spliceCylinder ∩ BdM ⊆ T.chart '' spliceEndDisks)
    (hBdM : B ⊆ BdM)
    {W : Set M} (hside : MapsTo (⇑D) D.domain W)
    (htubeW : T.chart '' spliceCylinder ⊆ W)
    (hbufferD : ∀ z ∈ Set.range D.boundary, B ∈ 𝓝[BdM] z)
    (hendBuffer : ∀ z ∈ T.chart '' spliceEndDisks, B ∈ 𝓝[BdM] z)
    {Gd : SingularTwoCell M} (hGd : hD.IsBoundarySurgeryCell c Gd)
    {Q : Type w} [TopologicalSpace Q] {p' q' u' v' : Q}
    (σ₀ : Path p' q') (τ₀ : Path q' u') (υ₀ : Path u' v') (φ₀ : Path v' p')
    (ev : loopCircle → Q)
    (hev : ∀ θ, ev θ = pathToCircle (σ₀.trans (τ₀.trans (υ₀.trans φ₀))) θ)
    {X : Type v} [TopologicalSpace X] [PathConnectedSpace X] {f : Q → X} {x a b : X}
    {σ : Path a b} {τ : Path b b} {υ : Path b a} {φ : Path a a}
    (hσ : ∀ t, σ t = f (σ₀ t)) (hτ : ∀ t, τ t = f (τ₀ t)) (hυ : ∀ t, υ t = f (υ₀ t))
    (hφ : ∀ t, φ t = f (φ₀ t)) (γ : freeLoop X) (hγ : ∀ θ, γ θ = f (ev θ))
    {N : Subgroup (FundamentalGroup X x)} [N.Normal] (hγN : ¬loopClassMeets γ x N)
    {ρ : X → M} (hρ : IsEmbedding ρ) (hrange : B ⊆ Set.range ρ)
    (Wdirect : BoundaryWordWitness Gd ρ (pathToCircle (σ.trans υ)))
    (Wraw : BoundaryWordWitness G ρ
      (pathToCircle (σ.trans (τ.symm.trans (υ.trans φ.symm)))))
    {Ω₁ Ω₂ : Set loopCircle} (hΩ₁ : IsClosed Ω₁) (hΩ₂ : IsClosed Ω₂)
    (hcover : Ω₁ ∪ Ω₂ = univ)
    (hcocont : ContinuousOn (fun θ => coord ↑(Wraw.param θ)) Ω₁)
    (hΩ₁tube : ∀ θ ∈ Ω₁, ⇑G ↑(Wraw.param θ) ∈ T.chart '' spliceCylinder)
    (hΩ₁max : ∀ θ, ⇑G ↑(Wraw.param θ) ∈ T.chart '' spliceCylinder → θ ∈ Ω₁)
    (hlateral : ∀ θ ∈ Ω₁ ∩ Ω₂, (coord ↑(Wraw.param θ)).2.1 ∈ spliceSquareBoundary) :
    ∃ (Sg : hD.DescendingSurgery) (e : loopCircle ≃ₜ frontier Sg.cell.domain)
      (δ : freeLoop X),
      MapsTo (⇑Sg.cell) Sg.cell.domain W ∧
      (∀ z ∈ Set.range Sg.cell.boundary, B ∈ 𝓝[BdM] z) ∧
      (∀ θ, ρ (δ θ) = Sg.cell (e θ)) ∧ ¬loopClassMeets δ x N := by
  classical
  obtain ⟨hnormal⟩ := hD.nonempty_normalSingularCellData_of_isBoundarySurgeryCell hGd
  obtain ⟨origin, hinj, hmiss⟩ := hD.exists_branchOrigin_of_isBoundarySurgeryCell hGd hnormal
  have hdirectSide : MapsTo (⇑Gd) Gd.domain W := by
    intro z hz
    obtain ⟨y, hy, heq⟩ := hD.image_subset_of_isBoundarySurgeryCell hGd ⟨z, hz, rfl⟩
    exact heq ▸ hside hy
  have hdirectBuffer : ∀ z ∈ Set.range Gd.boundary, B ∈ 𝓝[BdM] z := by
    intro z hz
    have hzd := hnormal.image_inter_boundary.symm.subset hz
    exact hbufferD z (hD.image_inter_boundary.subset
      ⟨hD.image_subset_of_isBoundarySurgeryCell hGd hzd.1, hzd.2⟩)
  obtain ⟨Sg, hSgside, hSgbuffer, ⟨Wcross⟩⟩ :=
    exists_resolved_surgery_with_boundaryWordWitness T hdomain hcoord hreglued hresolved
      hcompl hG hendDisks hends htubeBdM hBdM hside htubeW hbufferD hendBuffer
      hρ hrange Wraw hΩ₁ hΩ₂ hcover hcocont hΩ₁tube hΩ₁max hlateral
  rcases not_loopClassMeets_or_not_loopClassMeets_of_four_boundary_arcs_preserving σ₀ τ₀ υ₀ φ₀
    ev hev (PathConnectedSpace.somePath x a) (PathConnectedSpace.somePath a b)
    hσ hτ hυ hφ γ hγ N hγN with hdir | hcross
  · exact ⟨DescendingSurgery.ofBranchInjection hD hnormal origin hinj hmiss,
      Wdirect.param, Wdirect.loop, hdirectSide, hdirectBuffer, Wdirect.realizes,
      fun h => hdir ((Wdirect.loopClassMeets_iff x N).mp h)⟩
  · exact ⟨Sg, Wcross.param, Wcross.loop, hSgside, hSgbuffer, Wcross.realizes,
      fun h => hcross ((Wcross.loopClassMeets_iff x N).mp h)⟩

end NormalSingularCellData

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundaryCaseFromTube.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundaryCaseFromReading.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem PLCrossSeamReading.exists_boundary_cover
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {chart : (ℝ × ℝ) × ℝ → M} {G : SingularTwoCell M}
    (R : PLCrossSeamReading chart G) (ec : loopCircle ≃ₜ frontier G.domain) :
    ∃ Ω₁ Ω₂ : Set loopCircle,
      IsClosed Ω₁ ∧ IsClosed Ω₂ ∧ Ω₁ ∪ Ω₂ = univ ∧
        ContinuousOn (fun θ => R.coord ↑(ec θ)) Ω₁ ∧
          (∀ θ ∈ Ω₁, ⇑G ↑(ec θ) ∈ chart '' spliceCylinder) ∧
            (∀ θ, ⇑G ↑(ec θ) ∈ chart '' spliceCylinder → θ ∈ Ω₁) ∧
              (∀ θ ∈ Ω₁ ∩ Ω₂, (R.coord ↑(ec θ)).2.1 ∈ spliceSquareBoundary) := by
  let e : loopCircle → EuclideanSpace ℝ (Fin 2) :=
    fun θ => ((ec θ : frontier G.domain) : EuclideanSpace ℝ (Fin 2))
  let Ω₁ : Set loopCircle := e ⁻¹' R.tubeSource
  let Ω₂ : Set loopCircle := closure Ω₁ᶜ
  have he : Continuous e := continuous_subtype_val.comp ec.continuous
  have hΩ₁ : IsClosed Ω₁ := R.isPolyhedron_source.isClosed.preimage he
  have hΩ₂ : IsClosed Ω₂ := isClosed_closure
  have hcover : Ω₁ ∪ Ω₂ = univ := by
    apply eq_univ_of_forall
    intro θ
    by_cases hθ : θ ∈ Ω₁
    · exact Or.inl hθ
    · exact Or.inr (subset_closure hθ)
  have hΩ₁tube : ∀ θ ∈ Ω₁, ⇑G ↑(ec θ) ∈ chart '' spliceCylinder := by
    intro θ hθ
    have hx : e θ ∈ R.tubeSource := hθ
    rw [R.tubeSource_eq] at hx
    exact hx.2
  have hΩ₁max : ∀ θ, ⇑G ↑(ec θ) ∈ chart '' spliceCylinder → θ ∈ Ω₁ := by
    intro θ hθ
    have hdom : e θ ∈ G.domain := G.frontier_subset_domain (ec θ).property
    have hx : e θ ∈ R.tubeSource := by
      rw [R.tubeSource_eq]
      exact ⟨hdom, hθ⟩
    exact hx
  have hpos : ContinuousOn R.coord R.sourcePos := by
    have h₂ : ContinuousOn (fun x => (R.coord x).2) R.sourcePos :=
      R.isPLHomeomorphOn_pos.isPiecewiseAffineOn.continuousOn
    have hpair : ContinuousOn (fun x => (true, (R.coord x).2)) R.sourcePos :=
      continuousOn_const.prodMk h₂
    exact hpair.congr fun x hx => Prod.ext (R.coord_fst_pos x hx) rfl
  have hneg : ContinuousOn R.coord R.sourceNeg := by
    have h₂ : ContinuousOn (fun x => (R.coord x).2) R.sourceNeg :=
      R.isPLHomeomorphOn_neg.isPiecewiseAffineOn.continuousOn
    have hpair : ContinuousOn (fun x => (false, (R.coord x).2)) R.sourceNeg :=
      continuousOn_const.prodMk h₂
    exact hpair.congr fun x hx => Prod.ext (R.coord_fst_neg x hx) rfl
  have hcoord : ContinuousOn R.coord R.tubeSource := by
    exact hpos.union_of_isClosed hneg R.isPolyhedron_sourcePos.isClosed
      R.isPolyhedron_sourceNeg.isClosed
  have hcocont : ContinuousOn (fun θ => R.coord ↑(ec θ)) Ω₁ := by
    have hmap : MapsTo e Ω₁ R.tubeSource := fun θ hθ => hθ
    simpa [Function.comp_def] using hcoord.comp he.continuousOn hmap
  have hface : closure (G.domain \ R.tubeSource) ⊆ R.face := by
    apply closure_minimal
    · intro x hx
      have hxdom : x ∈ R.tubeSource ∪ R.face := by
        rw [R.tubeSource_union_face]
        exact hx.1
      rcases hxdom with hxtube | hxface
      · exact (hx.2 hxtube).elim
      · exact hxface
    · exact R.isPolyhedron_face.isClosed
  have hfrontier : ∀ θ ∈ Ω₂, e θ ∈ closure (frontier G.domain \ R.tubeSource) := by
    intro θ hθ
    rw [mem_closure_iff] at hθ
    rw [mem_closure_iff]
    intro o ho hxo
    have hopen : IsOpen (e ⁻¹' o) := ho.preimage he
    have hθo : θ ∈ e ⁻¹' o := hxo
    obtain ⟨θ', hθ'o, hθ'not⟩ := hθ (e ⁻¹' o) hopen hθo
    refine ⟨e θ', hθ'o, ?_⟩
    exact ⟨(ec θ').property, hθ'not⟩
  have hlateral : ∀ θ ∈ Ω₁ ∩ Ω₂, (R.coord ↑(ec θ)).2.1 ∈ spliceSquareBoundary := by
    intro θ hθ
    have hxtube : e θ ∈ R.tubeSource := hθ.1
    have hsub : frontier G.domain \ R.tubeSource ⊆ G.domain \ R.tubeSource := by
      intro x hx
      exact ⟨G.frontier_subset_domain hx.1, hx.2⟩
    have hxf : e θ ∈ closure (G.domain \ R.tubeSource) :=
      closure_mono hsub (hfrontier θ hθ.2)
    have hxface : e θ ∈ R.face := hface hxf
    have hwall := R.overlap_lateral (e θ) ⟨hxtube, hxface⟩
    exact hwall.1
  exact ⟨Ω₁, Ω₂, hΩ₁, hΩ₂, hcover, hcocont, hΩ₁tube, hΩ₁max, hlateral⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundaryCaseFromReading.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/DescentStepOrientable.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u v w

theorem not_branchPreimage_eq_of_isOrientable
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (L : Geometry.SimplicialComplex ℝ F) [Finite L.faces]
    (hL : IsCombinatorialManifold 3 L) (hor : IsOrientable 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ {D : SingularTwoCell L.space} {BdM B : Set L.space}
      (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch},
      ¬hD.singularSet.IsBoundaryBranch c →
      ∀ {J : Set (EuclideanSpace ℝ (Fin 2))}, IsPLSphere 1 J →
        hD.branchPreimage c = J → False := by
  exact NormalSingularCellData.not_branchPreimage_eq_of_isOrientable L hL hor

namespace NormalSingularCellData

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}

theorem exists_descendingSurgery_of_disjoint_innermost_cleanDisk [T2Space M]
    [HasGroupoid M (plGroupoid 3)]
    (hD : NormalSingularCellData D BdM B)
    {c : hD.singularSet.Branch} (hc : ¬hD.singularSet.IsBoundaryBranch c)
    {J T Q E : Set (EuclideanSpace ℝ (Fin 2))}
    {k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hJ : IsPLSphere 1 J) (hT : IsPLSphere 1 T) (hJT : Disjoint J T)
    (hpre : hD.branchPreimage c = J ∪ T)
    (hQ : IsPLBall 2 Q) (hQsub : Q ⊆ interior D.domain) (hfrontQ : frontier Q = J)
    (hclean : doublePointPreimage (⇑D) D.domain ∩ Q = J) (hinj : InjOn (⇑D) Q)
    (hE : IsPLBall 2 E) (hfrontE : frontier E = T)
    (hk : IsPLHomeomorphOn k E Q) (hkT : k '' T = J) (hkcompat : EqOn (⇑D) (⇑D ∘ k) T)
    (hdisjoint : Disjoint Q E)
    {C : Set M} (hside : IsPLBoundarySide D C BdM)
    (hbuffer : ∀ z ∈ Set.range D.boundary, B ∈ 𝓝[BdM] z)
    {Θ : Type v} [TopologicalSpace Θ] {Y : Type w} {ρ : M → Y} {γ : Θ → Y}
    (e : Θ ≃ₜ frontier D.domain) (hloop : ∀ θ, ρ (⇑D (e θ)) = γ θ) :
    ∃ Sg : hD.DescendingSurgery, MapsTo (⇑Sg.cell) Sg.cell.domain C ∧
      (∀ z ∈ Set.range Sg.cell.boundary, B ∈ 𝓝[BdM] z) ∧
        ∃ e' : Θ ≃ₜ frontier Sg.cell.domain, ∀ θ, ρ (⇑Sg.cell (e' θ)) = γ θ := by
  have hQopen : Q ⊆ D.domain \ frontier D.domain := fun z hz =>
    ⟨interior_subset (hQsub hz), fun hfr =>
      (mem_frontier_iff_notMem_interior (interior_subset (hQsub hz))).mp hfr (hQsub hz)⟩
  have hQV : ⇑D '' Q ⊆ interior (C \ BdM) :=
    (Set.image_mono hQopen).trans
      (hside.image_sdiff_frontier_subset_interior_sdiff hD.preimage_boundary_eq_frontier)
  obtain ⟨E', Δ, hE', hEE', hE'int, hQE', hE'clean, hΔdom, hΔinj, hΔside, hΔbd, hΔmeet⟩ :=
    hD.exists_adaptedCleanCap_of_disjoint_innermost_cleanDisk hc hJ hT hJT hpre hQ hQsub
      hfrontQ hclean hinj hE hfrontE hk hkT hkcompat hdisjoint isOpen_interior hQV
      (Set.disjoint_left.mpr fun _ hz hzBd => (interior_subset hz).2 hzBd)
  exact hD.exists_descendingSurgery_of_adaptedCleanCap hc hJ hT hJT hpre hQ hQsub hfrontQ
    hclean hinj hE hfrontE hk hkT hkcompat hdisjoint hside hbuffer Δ hE' hEE' hE'int hQE'
    hE'clean hΔdom hΔinj hΔside hΔbd hΔmeet e hloop

end NormalSingularCellData

def crossSeamTubeDataQuarterTurn {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {D : SingularTwoCell M} {BdM B U : Set M}
    {hD : NormalSingularCellData D BdM B} {c : hD.singularSet.Branch}
    (T : CrossSeamTubeData hD c U) : CrossSeamTubeData hD c U where
  chart := T.chart ∘ crossQuarterTurn
  isTube :=
    { isOpen_tube := T.isTube.isOpen_tube
      continuousOn_chart := T.isTube.continuousOn_chart.comp
        continuous_crossQuarterTurn.continuousOn mapsTo_crossQuarterTurn_spliceCylinder
      injOn_chart := T.isTube.injOn_chart.comp injective_crossQuarterTurn.injOn
        mapsTo_crossQuarterTurn_spliceCylinder
      image_subset_tube := by
        rw [Set.image_comp, image_crossQuarterTurn_spliceCylinder]
        exact T.isTube.image_subset_tube
      image_spliceCore := by
        rw [Set.image_comp, image_crossQuarterTurn_spliceCore]
        exact T.isTube.image_spliceCore
      image_crossingFigure := by
        rw [Set.image_comp, image_crossQuarterTurn_crossingFigure, Set.image_comp,
          image_crossQuarterTurn_spliceCylinder]
        exact T.isTube.image_crossingFigure
      double_inter_tube := T.isTube.double_inter_tube }

theorem crossSeamTubeDataQuarterTurn_chart {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {D : SingularTwoCell M} {BdM B U : Set M}
    {hD : NormalSingularCellData D BdM B} {c : hD.singularSet.Branch}
    (T : CrossSeamTubeData hD c U) :
    (crossSeamTubeDataQuarterTurn T).chart = T.chart ∘ crossQuarterTurn := rfl

theorem image_crossSeamTubeDataQuarterTurn_spliceCylinder {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {D : SingularTwoCell M} {BdM B U : Set M}
    {hD : NormalSingularCellData D BdM B} {c : hD.singularSet.Branch}
    (T : CrossSeamTubeData hD c U) :
    (crossSeamTubeDataQuarterTurn T).chart '' spliceCylinder = T.chart '' spliceCylinder := by
  rw [crossSeamTubeDataQuarterTurn_chart, Set.image_comp, image_crossQuarterTurn_spliceCylinder]

theorem image_crossSeamTubeDataQuarterTurn_spliceEndDisks {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {D : SingularTwoCell M} {BdM B U : Set M}
    {hD : NormalSingularCellData D BdM B} {c : hD.singularSet.Branch}
    (T : CrossSeamTubeData hD c U) :
    (crossSeamTubeDataQuarterTurn T).chart '' spliceEndDisks = T.chart '' spliceEndDisks := by
  rw [crossSeamTubeDataQuarterTurn_chart, Set.image_comp, image_crossQuarterTurn_spliceEndDisks]

namespace NormalSingularCellData

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}

theorem exists_descendingSurgery_of_crossSeamReading [T2Space M] {U W : Set M}
    {hD : NormalSingularCellData D BdM B} {c : hD.singularSet.Branch}
    (T : CrossSeamTubeData hD c U) (Ct : PLSeamTubeChart M T.chart)
    {G : SingularTwoCell M} (R : PLCrossSeamReading T.chart G)
    (hG : hD.IsCrossRegluedCell c G)
    (hendDisks : T.chart '' spliceEndDisks ⊆ B)
    (htubeBdM : T.chart '' spliceCylinder ∩ BdM ⊆ T.chart '' spliceEndDisks)
    (hBdM : B ⊆ BdM)
    (hside : MapsTo (⇑D) D.domain W)
    (htubeW : T.chart '' spliceCylinder ⊆ W)
    (hbufferD : ∀ z ∈ Set.range D.boundary, B ∈ 𝓝[BdM] z)
    (hendBuffer : ∀ z ∈ T.chart '' spliceEndDisks, B ∈ 𝓝[BdM] z)
    {Gd : SingularTwoCell M} (hGd : hD.IsBoundarySurgeryCell c Gd)
    {Θ : Type w} [TopologicalSpace Θ] {p' q' u' v' : Θ}
    (σ₀ : Path p' q') (τ₀ : Path q' u') (υ₀ : Path u' v') (φ₀ : Path v' p')
    (ev : loopCircle → Θ)
    (hev : ∀ θ, ev θ = pathToCircle (σ₀.trans (τ₀.trans (υ₀.trans φ₀))) θ)
    {X : Type v} [TopologicalSpace X] [PathConnectedSpace X] (f : Θ → X) {x : X}
    (γ : freeLoop X) (hγ : ∀ θ, γ θ = f (ev θ))
    {N : Subgroup (FundamentalGroup X x)} [N.Normal] (hγN : ¬loopClassMeets γ x N)
    {ρ : X → M} (hρ : IsEmbedding ρ) (hrange : B ⊆ Set.range ρ)
    (hcase :
      (∃ (a b : X) (σ υ : Path a b) (τ φ : Path b a),
          (∀ t, σ t = f (σ₀ t)) ∧ (∀ t, τ t = f (τ₀ t)) ∧
          (∀ t, υ t = f (υ₀ t)) ∧ (∀ t, φ t = f (φ₀ t)) ∧
          Nonempty (BoundaryWordWitness Gd ρ (pathToCircle (σ.trans υ.symm))) ∧
          Nonempty (BoundaryWordWitness G ρ
            (pathToCircle (σ.trans (φ.trans (υ.trans τ)))))) ∨
        (∃ (a b : X) (σ : Path a b) (τ : Path b b) (υ : Path b a) (φ : Path a a),
          (∀ t, σ t = f (σ₀ t)) ∧ (∀ t, τ t = f (τ₀ t)) ∧
          (∀ t, υ t = f (υ₀ t)) ∧ (∀ t, φ t = f (φ₀ t)) ∧
          Nonempty (BoundaryWordWitness Gd ρ (pathToCircle (σ.trans υ))) ∧
          Nonempty (BoundaryWordWitness G ρ
            (pathToCircle (σ.trans (τ.symm.trans (υ.trans φ.symm))))))) :
    ∃ (Sg : hD.DescendingSurgery) (e : loopCircle ≃ₜ frontier Sg.cell.domain)
      (δ : freeLoop X),
      MapsTo (⇑Sg.cell) Sg.cell.domain W ∧
      (∀ z ∈ Set.range Sg.cell.boundary, B ∈ 𝓝[BdM] z) ∧
      (∀ θ, ρ (δ θ) = Sg.cell (e θ)) ∧ ¬loopClassMeets δ x N := by
  have hends : ∀ z ∈ G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder),
      z ∈ frontier G.domain ↔ (R.coord z).2.2 = 0 ∨ (R.coord z).2.2 = 1 := by
    intro z hz
    have hz' : z ∈ R.tubeSource := by
      rw [R.tubeSource_eq]
      exact hz
    exact R.boundary_iff_end z hz'
  have hdomainR : (R.resolvedCell Ct).domain = G.domain := rfl
  have hcoordR : BijOn R.coord (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder))
      bentSource := by
    rw [← R.tubeSource_eq]
    exact R.bijOn_coord
  have hregluedR : EqOn (⇑G) (T.chart ∘ crossSeamInclude ∘ R.coord)
      (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)) := by
    rw [← R.tubeSource_eq]
    exact R.reglued_eq
  have hresolvedR : EqOn (⇑(R.resolvedCell Ct)) (T.chart ∘ crossSeamResolve ∘ R.coord)
      (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)) := by
    rw [← R.tubeSource_eq]
    intro z hz
    exact R.resolvedCell_apply_of_mem Ct hz
  have hcomplR : EqOn (⇑(R.resolvedCell Ct)) (⇑G)
      (G.domain \ ⇑G ⁻¹' (T.chart '' spliceCylinder)) := by
    intro z hz
    refine R.resolvedCell_apply_of_notMem Ct fun hzs => ?_
    rw [R.tubeSource_eq] at hzs
    exact hz.2 hzs.2
  rcases hcase with ⟨a, b, σ, υ, τ, φ, hσ, hτ, hυ, hφ, ⟨Wd⟩, ⟨Wr⟩⟩ |
    ⟨a, b, σ, τ, υ, φ, hσ, hτ, hυ, hφ, ⟨Wd⟩, ⟨Wr⟩⟩
  · obtain ⟨Ω₁, Ω₂, hΩ₁, hΩ₂, hcover, hcocont, hΩ₁tube, hΩ₁max, hlateral⟩ :=
      R.exists_boundary_cover Wr.param
    exact exists_descendingSurgery_side_buffer_of_crossSeamTube_reversing T hdomainR hcoordR
      hregluedR hresolvedR hcomplR hG hendDisks hends htubeBdM hBdM hside htubeW hbufferD
      hendBuffer hGd σ₀ τ₀ υ₀ φ₀ ev hev hσ hτ hυ hφ γ hγ hγN hρ hrange Wd Wr hΩ₁ hΩ₂ hcover
      hcocont hΩ₁tube hΩ₁max hlateral
  · obtain ⟨Ω₁, Ω₂, hΩ₁, hΩ₂, hcover, hcocont, hΩ₁tube, hΩ₁max, hlateral⟩ :=
      R.exists_boundary_cover Wr.param
    exact exists_descendingSurgery_side_buffer_of_crossSeamTube_preserving T hdomainR hcoordR
      hregluedR hresolvedR hcomplR hG hendDisks hends htubeBdM hBdM hside htubeW hbufferD
      hendBuffer hGd σ₀ τ₀ υ₀ φ₀ ev hev hσ hτ hυ hφ γ hγ hγN hρ hrange Wd Wr hΩ₁ hΩ₂ hcover
      hcocont hΩ₁tube hΩ₁max hlateral

end NormalSingularCellData

open Classical in
theorem descentStepOrientableStatement : DescentStepOrientableStatement := by
  classical
  intro E _ _ _ S hor K
  let _ : Finite K.faces := S.manifoldComplex_faces_finite.to_subtype
  let _ := combinatorialChartedSpace (double 3 K)
    (isCombinatorialManifold_double_succ_succ K S.isManifold)
  let _ := combinatorialChartedSpace_hasGroupoid (double 3 K)
    (isCombinatorialManifold_double_succ_succ K S.isManifold)
  intro ι C Bd B D₀ hD₀ hcomplexity hmapC hbuffer hloop
  obtain ⟨cD, δ, hδ, hδN⟩ := hloop
  have hsideC : IsPLBoundarySide D₀ C Bd :=
    isPLBoundarySide_double_of_normal K S.isManifold hD₀ hmapC
  by_cases hclosed : ∃ b : hD₀.singularSet.Branch, ¬hD₀.singularSet.IsBoundaryBranch b
  · obtain ⟨c, J, Q, hc, hJ, hQ, hQsub, hfrontQ, hclean, hsplit⟩ :=
      hD₀.exists_innermost_cleanDisk_replacement_of_exists_not_boundaryBranch hclosed
    rcases hsplit with hsingle | ⟨T, Ed, k, hT, hJT, hpre, hinj, hE, hfrontE, hk, hkT,
      hkcompat, hdich⟩
    · exact absurd hsingle (fun h =>
        not_branchPreimage_eq_of_isOrientable (double 3 K)
          (isCombinatorialManifold_double_succ_succ K S.isManifold)
          (S.isOrientable_double_manifoldComplex hor) hD₀ hc hJ h)
    · rcases hdich with hnested | hdisjoint
      · obtain ⟨Sg, hSgC, hSgB, e', he'⟩ :=
          hD₀.exists_descendingSurgery_of_nested_innermost_cleanDisk hc hJ hT hJT hpre hQ
            hfrontQ hclean hinj hE hfrontE hk hkT hkcompat hnested hmapC hbuffer cD hδ
        exact ⟨Sg, hSgC, hSgB, e', δ, he', hδN⟩
      · obtain ⟨Sg, hSgC, hSgB, e', he'⟩ :=
          hD₀.exists_descendingSurgery_of_disjoint_innermost_cleanDisk hc hJ hT hJT hpre hQ
            hQsub hfrontQ hclean hinj hE hfrontE hk hkT hkcompat hdisjoint hsideC hbuffer cD hδ
        exact ⟨Sg, hSgC, hSgB, e', δ, he', hδN⟩
  · have hallBoundary : ∀ b : hD₀.singularSet.Branch, hD₀.singularSet.IsBoundaryBranch b :=
      fun b => not_not.mp fun h => hclosed ⟨b, h⟩
    obtain ⟨c⟩ := hD₀.singularSet.nonempty_branch_of_complexity_ne_zero hcomplexity
    have hc : hD₀.singularSet.IsBoundaryBranch c := hallBoundary c
    obtain ⟨_, Tt, ⟨Ct⟩, htubeC, htubeBd, hendBuffer⟩ :=
      isPLBoundaryTubeProducer_double K S.isManifold D₀ Bd B C hD₀ c hc hsideC hbuffer
    have hendSub : Tt.chart '' spliceEndDisks ⊆ Bd := by
      rw [← htubeBd]
      exact fun z hz => hz.2
    have hendDisks : Tt.chart '' spliceEndDisks ⊆ B := fun z hz =>
      mem_of_mem_nhdsWithin (hendSub hz) (hendBuffer z hz)
    have hBBd : B ⊆ Bd := by
      rintro z ⟨y, hy, hzy⟩
      exact ⟨y, derivedNeighborhood_space_subset S.boundaryComplex S.loopComplex hy, hzy⟩
    obtain ⟨Acut, Ccut, p, q, r, s, gid, D₁, D₂, D₃, hcut⟩ :=
      hD₀.exists_isBoundaryBranchCut_of_boundaryBranch hc
    obtain ⟨ρ, fr, hρ, hρrange, hfr, hρι, hfrρ⟩ :=
      S.exists_boundaryNeighborhood_realization hD₀.boundary_image_subset
    obtain ⟨p', q', u', v', σ₀, τ₀, υ₀, φ₀, ev, Gd, G, hGd, hG, hev, hcase⟩ :=
      hD₀.exists_boundaryWordWitnesses_of_cut hcut hρ hρrange fr hfr hfrρ
    have hδf : ∀ θ, δ θ = fr (cD θ) := by
      intro θ
      apply hρ.injective
      rw [hfrρ (cD θ)]
      apply Subtype.ext
      rw [hρι (δ θ)]
      exact (hδ θ).symm
    have hcont : Continuous fun θ => fr (ev θ) := hfr.comp ev.continuous
    have hγN : ¬loopClassMeets
        (⟨fun θ => fr (ev θ), hcont⟩ : freeLoop S.boundaryNeighborhoodSpace)
        S.basepoint S.normalSubgroup := by
      have hγcomp : (⟨fun θ => fr (ev θ), hcont⟩ : freeLoop S.boundaryNeighborhoodSpace) =
          δ.comp ⟨ev.trans cD.symm, (ev.trans cD.symm).continuous⟩ :=
        ContinuousMap.ext fun θ => by
          change fr (ev θ) = δ (cD.symm (ev θ))
          rw [hδf (cD.symm (ev θ))]
          exact congrArg fr (cD.apply_symm_apply (ev θ)).symm
      rw [hγcomp]
      exact fun hmeet =>
        hδN ((loopClassMeets_comp_circleHomeomorph_iff δ (ev.trans cD.symm) _ _).mp hmeet)
    have := S.normal
    rcases exists_plCrossSeamReading_of_isCrossRegluedCell Tt Ct htubeBd hG with hR | hR
    · obtain ⟨R⟩ := hR
      obtain ⟨Sg, e', δ', hSgC, hSgB, hSge, hSgN⟩ :=
        NormalSingularCellData.exists_descendingSurgery_of_crossSeamReading Tt Ct R hG
          hendDisks htubeBd.subset hBBd hmapC htubeC hbuffer hendBuffer hGd σ₀ τ₀ υ₀ φ₀
          (fun θ => ev θ) hev fr ⟨fun θ => fr (ev θ), hcont⟩ (fun _ => rfl) hγN hρ hρrange
          hcase
      refine ⟨Sg, hSgC, hSgB, e', δ', fun θ => ?_, hSgN⟩
      rw [← hSge θ]
      exact hρι (δ' θ)
    · obtain ⟨R⟩ := hR
      obtain ⟨Ct'⟩ := nonempty_plSeamTubeChart_comp_crossQuarterTurn Ct
      have Rt : PLCrossSeamReading (crossSeamTubeDataQuarterTurn Tt).chart G := R
      have Ctt : PLSeamTubeChart _ (crossSeamTubeDataQuarterTurn Tt).chart := Ct'
      have hcyl : (crossSeamTubeDataQuarterTurn Tt).chart '' spliceCylinder =
          Tt.chart '' spliceCylinder :=
        image_crossSeamTubeDataQuarterTurn_spliceCylinder Tt
      have hend : (crossSeamTubeDataQuarterTurn Tt).chart '' spliceEndDisks =
          Tt.chart '' spliceEndDisks :=
        image_crossSeamTubeDataQuarterTurn_spliceEndDisks Tt
      have hendDisks' : (crossSeamTubeDataQuarterTurn Tt).chart '' spliceEndDisks ⊆ B := by
        rw [hend]
        exact hendDisks
      have htubeBd' : (crossSeamTubeDataQuarterTurn Tt).chart '' spliceCylinder ∩ Bd ⊆
          (crossSeamTubeDataQuarterTurn Tt).chart '' spliceEndDisks := by
        rw [hcyl, hend]
        exact htubeBd.subset
      have htubeC' : (crossSeamTubeDataQuarterTurn Tt).chart '' spliceCylinder ⊆ C := by
        rw [hcyl]
        exact htubeC
      have hendBuffer' : ∀ z ∈ (crossSeamTubeDataQuarterTurn Tt).chart '' spliceEndDisks,
          B ∈ 𝓝[Bd] z := by
        rw [hend]
        exact hendBuffer
      obtain ⟨Sg, e', δ', hSgC, hSgB, hSge, hSgN⟩ :=
        NormalSingularCellData.exists_descendingSurgery_of_crossSeamReading
          (crossSeamTubeDataQuarterTurn Tt) Ctt Rt hG hendDisks' htubeBd' hBBd hmapC htubeC'
          hbuffer hendBuffer' hGd σ₀ τ₀ υ₀ φ₀ (fun θ => ev θ) hev fr
          ⟨fun θ => fr (ev θ), hcont⟩ (fun _ => rfl) hγN hρ hρrange hcase
      refine ⟨Sg, hSgC, hSgB, e', δ', fun θ => ?_, hSgN⟩
      rw [← hSge θ]
      exact hρι (δ' θ)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/DescentStepOrientable.lean ======
