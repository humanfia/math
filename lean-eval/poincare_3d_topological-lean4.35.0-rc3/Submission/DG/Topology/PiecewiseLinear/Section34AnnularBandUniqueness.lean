-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularFillingTrace.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularBandTargetTrace.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularBandUniqueness.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34EssentialCirclePair
import Submission.DG.Topology.PiecewiseLinear.BallUnionFrontier
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingGenerators
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingAnnularBand
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingEssentialTrace
import Submission.DG.Topology.PiecewiseLinear.Section34AnnularBandComponents

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularFillingTrace.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem inter_eq_band_of_end_caps {M : Type*} [TopologicalSpace M]
    {S C F D₀ D₁ J₀ J₁ : Set M} (hFS : F ⊆ S) (hFC : F ⊆ C)
    (hD₀S : D₀ ⊆ S) (hD₁S : D₁ ⊆ S) (hcover : S ⊆ D₀ ∪ D₁ ∪ F)
    (hconn₀ : IsPreconnected (D₀ \ J₀)) (hconn₁ : IsPreconnected (D₁ \ J₁))
    (hF₀ : F ∩ D₀ = J₀) (hF₁ : F ∩ D₁ = J₁)
    (hout₀ : (D₀ \ C).Nonempty) (hout₁ : (D₁ \ C).Nonempty)
    (hfront : frontier C ∩ S ⊆ F) : S ∩ C = F := by
  have hcap {D J : Set M} (hDS : D ⊆ S) (hconn : IsPreconnected (D \ J))
      (hF : F ∩ D = J) (hout : (D \ C).Nonempty) : D ∩ C ⊆ F := by
    intro x hx
    by_contra hxF
    have hxJ : x ∉ J := fun hxJ => hxF (hF.superset hxJ).1
    have havoid : Disjoint (D \ J) (frontier C) := by
      refine disjoint_left.mpr fun z hz hzfront => ?_
      exact hz.2 (hF.subset ⟨hfront ⟨hzfront, hDS hz.1⟩, hz.1⟩)
    have hsub := IsPreconnected.subset_of_disjoint_frontier hconn
      ⟨x, ⟨hx.1, hxJ⟩, hx.2⟩ havoid
    obtain ⟨y, hyD, hyC⟩ := hout
    have hyJ : y ∉ J := fun hyJ => hyC (hFC (hF.superset hyJ).1)
    exact hyC (hsub ⟨hyD, hyJ⟩)
  apply Subset.antisymm
  · intro x hx
    rcases hcover hx.1 with (hx₀ | hx₁) | hxF
    · exact hcap hD₀S hconn₀ hF₀ hout₀ ⟨hx₀, hx.2⟩
    · exact hcap hD₁S hconn₁ hF₁ hout₁ ⟨hx₁, hx.2⟩
    · exact hxF
  · exact subset_inter hFS hFC


theorem subset_or_inter_eq_of_connected_interior {M : Type*} [TopologicalSpace M]
    {A C F : Set M} (hA : IsClosed A) (hreg : closure (interior C) = C)
    (hconn : IsPreconnected (interior C)) (hmeet : frontier A ∩ C = F)
    (hF : F ⊆ frontier C) : C ⊆ A ∨ C ∩ A = F := by
  have havoid : Disjoint (interior C) (frontier A) := by
    refine disjoint_left.mpr fun x hx hxA => ?_
    exact (hF (hmeet.subset ⟨hxA, interior_subset hx⟩)).2 hx
  have hcover : interior C ⊆ interior A ∪ Aᶜ := by
    intro x hx
    by_cases hxA : x ∈ interior A
    · exact Or.inl hxA
    · exact Or.inr fun hmem => disjoint_left.mp havoid hx ⟨subset_closure hmem, hxA⟩
  rcases hconn.subset_or_subset isOpen_interior hA.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) hcover with hin | hout
  · exact Or.inl (hreg ▸ closure_minimal (hin.trans interior_subset) hA)
  · have hCA : C ⊆ closure Aᶜ := hreg ▸ closure_mono hout
    refine Or.inr (Subset.antisymm ?_ ?_)
    · intro x hx
      have hxnot : x ∉ interior A := by
        have h := hCA hx.1
        rwa [closure_compl] at h
      exact hmeet.subset ⟨⟨subset_closure hx.2, hxnot⟩, hx.1⟩
    · intro x hx
      have h := hmeet.superset hx
      exact ⟨h.2, hA.frontier_subset h.1⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLSphere.exists_annular_band_with_filling_trace
    {S A A₀ A₁ J L : Set E} (hS : IsPLSphere 2 S)
    (hA : IsAnnulusOn A A₀ A₁) (hAS : A ⊆ S)
    (hJ : IsPLSphere 1 J) (hL : IsPLSphere 1 L)
    (hJA : J ⊆ A) (hLA : L ⊆ A) (hJL : Disjoint J L)
    (hJend : Disjoint J (A₀ ∪ A₁)) (hLend : Disjoint L (A₀ ∪ A₁))
    (hJess : ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ A ∧
        r '' stdSimplexBoundary 2 = J)
    (hLess : ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ A ∧
        r '' stdSimplexBoundary 2 = L) :
    ∃ φ : (Fin 3 → ℝ) × ℝ → E,
      IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∧
      φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ A ∧
      φ '' (stdSimplexBoundary 2 ×ˢ {0}) = J ∧
      φ '' (stdSimplexBoundary 2 ×ˢ {1}) = L ∧
      ∀ C : Set E, φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ C →
        frontier C ∩ S ⊆ φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) →
        Disjoint C (A₀ ∪ A₁) → S ∩ C = φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨D₀, D₁, r₀, r₁, φ, hr₀, hr₁, hb₀, hb₁, hD₀S, hD₁S, -, hends,
    hφ, hφA, hzero, hone, hF₀, hF₁, hcover⟩ :=
    hS.exists_annular_band_with_end_caps hA hAS hJ hL hJA hLA hJL hJend hLend hJess hLess
  refine ⟨φ, hφ, hφA, hzero, hone, ?_⟩
  intro C hFC hfront hdis
  have hconn₀ : IsPreconnected (D₀ \ J) := by
    rw [← hb₀]
    exact hr₀.isConnected_sdiff_image_stdSimplexBoundary.isPreconnected
  have hconn₁ : IsPreconnected (D₁ \ L) := by
    rw [← hb₁]
    exact hr₁.isConnected_sdiff_image_stdSimplexBoundary.isPreconnected
  have hout : (D₀ \ C).Nonempty ∧ (D₁ \ C).Nonempty := by
    obtain ⟨x, hx⟩ := hA.ends_nonempty.1
    obtain ⟨y, hy⟩ := hA.ends_nonempty.2
    have hxC : x ∉ C := fun hxC => disjoint_left.mp hdis hxC (Or.inl hx)
    have hyC : y ∉ C := fun hyC => disjoint_left.mp hdis hyC (Or.inr hy)
    rcases hends with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · exact ⟨⟨x, h₀ hx, hxC⟩, ⟨y, h₁ hy, hyC⟩⟩
    · exact ⟨⟨y, h₀ hy, hyC⟩, ⟨x, h₁ hx, hxC⟩⟩
  exact inter_eq_band_of_end_caps (hφA.trans hAS) hFC hD₀S hD₁S hcover
    hconn₀ hconn₁ hF₀ hF₁ hout.1 hout.2 hfront

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularFillingTrace.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularBandTargetTrace.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.exists_annular_band_with_filling_trace {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B A A₀ A₁ J L : Set M} (hS : IsPLCellOn 3 S B) (hA : IsAnnulusOn A A₀ A₁)
    (hAB : A ⊆ B) (hJ : IsPolyhedralSphere (n := 3) 1 J)
    (hL : IsPolyhedralSphere (n := 3) 1 L) (hJA : J ⊆ A) (hLA : L ⊆ A)
    (hJL : Disjoint J L) (hJend : Disjoint J (A₀ ∪ A₁))
    (hLend : Disjoint L (A₀ ∪ A₁))
    (hJess : ¬ ∃ D : Set M, IsPLCellOn 2 D J ∧ D ⊆ A)
    (hLess : ¬ ∃ D : Set M, IsPLCellOn 2 D L ∧ D ⊆ A) :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → M)
      (φ : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)),
      IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧
      IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∧
      φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ P ∧
      (u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ A ∧
      (u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {0}) = J ∧
      (u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {1}) = L ∧
      ∀ C : Set M, (u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ C →
        frontier C ∩ B ⊆ (u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) →
        Disjoint C (A₀ ∪ A₁) →
          B ∩ C = (u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨P, r, u, hr, hu, -, hB⟩ := hS
  have hP : IsPLBall 3 P := ⟨r, hr⟩
  have hfront : frontier P ⊆ P := hP.isPolyhedron.isClosed.frontier_subset
  rw [hr.image_stdSimplexBoundary_eq_frontier] at hB
  have hAP : A ⊆ u '' P := hAB.trans (hB ▸ image_mono hfront)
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
  have hback (X : Set M) (hXA : X ⊆ A) : u '' (τ '' X) = X := by
    rw [image_image]
    exact (image_congr fun x hx => hright (hAP (hXA hx))).trans (image_id' X)
  have hdisj {X Y : Set M} (hXA : X ⊆ A) (hYA : Y ⊆ A) (hXY : Disjoint X Y) :
      Disjoint (τ '' X) (τ '' Y) := by
    refine disjoint_left.mpr ?_
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have heq := hτi (hAP (hXA hx)) (hAP (hYA hy)) hxy.symm
    exact disjoint_left.mp hXY hx (heq ▸ hy)
  have hess {X : Set M} (hXA : X ⊆ A)
      (hXess : ¬ ∃ D : Set M, IsPLCellOn 2 D X ∧ D ⊆ A) :
      ¬ ∃ (D : Set (EuclideanSpace ℝ (Fin 3)))
        (q : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
        IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ τ '' A ∧
          q '' stdSimplexBoundary 2 = τ '' X := by
    rintro ⟨D, q, hq, hDA, hqb⟩
    have hDP := (hDA.trans hA'S).trans hfront
    have hpoly : IsPolyhedron D := IsPLBall.isPolyhedron ⟨q, hq⟩
    have huD : IsPLHomeomorphInto 3 u D :=
      (hu.isPLOn.mono_of_isPolyhedron hpoly hDP).isPLHomeomorphInto_model
        hpoly.isCompact (hu.injOn.mono hDP)
    have hc := (isPLCellOn_id_of_isPLBall hq).image huD
    rw [hqb, hback X hXA] at hc
    exact hXess ⟨u '' D, hc, hback A Subset.rfl ▸ image_mono hDA⟩
  have hendA := union_subset hA.first_subset hA.second_subset
  obtain ⟨D₀, D₁, r₀, r₁, φ, hr₀, hr₁, hb₀, hb₁, hD₀S, hD₁S, -, hends,
    hφ, hφA, hφ₀, hφ₁, hF₀, hF₁, hcover⟩ :=
    hP.isPLSphere_frontier.exists_annular_band_with_end_caps hA' hA'S
      (hu.isPLSphere_invFunOn_image hJ (hJA.trans hAP))
      (hu.isPLSphere_invFunOn_image hL (hLA.trans hAP))
      (image_mono hJA) (image_mono hLA) (hdisj hJA hLA hJL)
      (by rw [← image_union]; exact hdisj hJA hendA hJend)
      (by rw [← image_union]; exact hdisj hLA hendA hLend)
      (hess hJA hJess) (hess hLA hLess)
  have hφP := (hφA.trans hA'S).trans hfront
  have hbandA : (u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ A := by
    rw [image_comp]
    exact hback A Subset.rfl ▸ image_mono hφA
  refine ⟨P, u, φ, hP, hu, hφ, hφP, hbandA, ?_, ?_, ?_⟩
  · rw [image_comp, hφ₀, hback J hJA]
  · rw [image_comp, hφ₁, hback L hLA]
  intro C hFC hCfront hCends
  have hcell {D : Set (EuclideanSpace ℝ (Fin 3))} {X : Set M}
      {q : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)}
      (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D) (hDS : D ⊆ frontier P)
      (hXA : X ⊆ A) (hqb : q '' stdSimplexBoundary 2 = τ '' X) :
      IsPLCellOn 2 (u '' D) X := by
    have hpoly : IsPolyhedron D := IsPLBall.isPolyhedron ⟨q, hq⟩
    have huD : IsPLHomeomorphInto 3 u D :=
      (hu.isPLOn.mono_of_isPolyhedron hpoly (hDS.trans hfront)).isPLHomeomorphInto_model
        hpoly.isCompact (hu.injOn.mono (hDS.trans hfront))
    have hc := (isPLCellOn_id_of_isPLBall hq).image huD
    rwa [hqb, hback X hXA] at hc
  have hD₀B : u '' D₀ ⊆ B := by rw [hB]; exact image_mono hD₀S
  have hD₁B : u '' D₁ ⊆ B := by rw [hB]; exact image_mono hD₁S
  have hcover' : B ⊆ u '' D₀ ∪ u '' D₁ ∪
      (u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := by
    rw [hB, image_comp, ← image_union, ← image_union]
    exact image_mono hcover
  have hmeet₀ : ((u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∩ u '' D₀ = J := by
    rw [image_comp, ← hu.injOn.image_inter hφP (hD₀S.trans hfront), hF₀, hback J hJA]
  have hmeet₁ : ((u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∩ u '' D₁ = L := by
    rw [image_comp, ← hu.injOn.image_inter hφP (hD₁S.trans hfront), hF₁, hback L hLA]
  have htransfer {X : Set M} {D : Set (EuclideanSpace ℝ (Fin 3))}
      (hXA : X ⊆ A) (hXD : τ '' X ⊆ D) : X ⊆ u '' D :=
    hback X hXA ▸ image_mono hXD
  have hout : (u '' D₀ \ C).Nonempty ∧ (u '' D₁ \ C).Nonempty := by
    obtain ⟨x, hx⟩ := hA.ends_nonempty.1
    obtain ⟨y, hy⟩ := hA.ends_nonempty.2
    have hxC : x ∉ C := fun hxC => disjoint_left.mp hCends hxC (Or.inl hx)
    have hyC : y ∉ C := fun hyC => disjoint_left.mp hCends hyC (Or.inr hy)
    rcases hends with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · exact ⟨⟨x, htransfer hA.first_subset h₀ hx, hxC⟩,
        ⟨y, htransfer hA.second_subset h₁ hy, hyC⟩⟩
    · exact ⟨⟨y, htransfer hA.second_subset h₀ hy, hyC⟩,
        ⟨x, htransfer hA.first_subset h₁ hx, hxC⟩⟩
  exact inter_eq_band_of_end_caps (hbandA.trans hAB) hFC hD₀B hD₁B hcover'
    (hcell hr₀ hD₀S hJA hb₀).isConnected_sdiff_boundary.isPreconnected
    (hcell hr₁ hD₁S hLA hb₁).isConnected_sdiff_boundary.isPreconnected
    hmeet₀ hmeet₁ hout.1 hout.2 hCfront

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularBandTargetTrace.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularBandUniqueness.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsAnnulusOn.exists_continuous_lateral_parametrization {M : Type*}
    [TopologicalSpace M] {A A₀ A₁ : Set M} (hA : IsAnnulusOn A A₀ A₁) :
    ∃ f : (Fin 3 → ℝ) × ℝ → M,
      ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∧
      InjOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∧
      f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) = A ∧
      f '' (stdSimplexBoundary 2 ×ˢ {0}) = A₀ ∧
      f '' (stdSimplexBoundary 2 ×ˢ {1}) = A₁ := by
  classical
  obtain ⟨e, he₀, he₁⟩ := isAnnulusOn_stdSimplex_lateral
  obtain ⟨φ, hφ₀, hφ₁⟩ := hA
  let ψ := e.symm.trans φ
  obtain ⟨a, -⟩ := (IsAnnulusOn.isConnected ⟨φ, hφ₀, hφ₁⟩).nonempty
  let f : (Fin 3 → ℝ) × ℝ → M := Function.extend Subtype.val
    (fun p => (ψ p).val) (fun _ => a)
  have hfe (p : stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) :
      f p.val = (ψ p).val :=
    Function.Injective.extend_apply Subtype.val_injective _ _ p
  have hfc : ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp ψ.continuous using 1
    funext p
    exact hfe p
  have hfi : InjOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    have hp := ψ.injective (Subtype.ext ((hfe ⟨x, hx⟩).symm.trans
      (hxy.trans (hfe ⟨y, hy⟩))))
    exact congrArg Subtype.val hp
  have hfull : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) = A := by
    apply Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      rw [hfe ⟨p, hp⟩]
      exact (ψ ⟨p, hp⟩).property
    · intro x hx
      refine ⟨(ψ.symm ⟨x, hx⟩).val, (ψ.symm ⟨x, hx⟩).property, ?_⟩
      rw [hfe, ψ.apply_symm_apply]
  have hlevel (X : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × unitInterval)) :
      f '' (Subtype.val '' (e '' X)) = Subtype.val '' (φ '' X) := by
    rw [image_image, image_image, image_image]
    apply image_congr
    intro p _
    rw [hfe]
    change (φ (e.symm (e p))).val = (φ p).val
    rw [e.symm_apply_apply]
  exact ⟨f, hfc, hfi, hfull, he₀.symm ▸ (hlevel _).trans hφ₀.symm,
    he₁.symm ▸ (hlevel _).trans hφ₁.symm⟩

private theorem lateral_band_eq_of_disjoint_caps {M : Type*}
    [TopologicalSpace M] [T2Space M] {B J K D₀ D₁ : Set M}
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B]
    {f g : (Fin 3 → ℝ) × ℝ → M}
    (hf : ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfi : InjOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hgi : InjOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfB : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ B)
    (hgB : g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ B)
    (hf₀ : f '' (stdSimplexBoundary 2 ×ˢ {0}) = J)
    (hf₁ : f '' (stdSimplexBoundary 2 ×ˢ {1}) = K)
    (hg₀ : g '' (stdSimplexBoundary 2 ×ˢ {0}) = J)
    (hg₁ : g '' (stdSimplexBoundary 2 ×ˢ {1}) = K)
    (hD₀ : IsClosed D₀) (hD₁ : IsClosed D₁) (hdis : Disjoint D₀ D₁)
    (hcover : B ⊆ D₀ ∪ D₁ ∪ g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hcap₀ : (g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∩ D₀ = J)
    (hcap₁ : (g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∩ D₁ = K) :
    f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) =
      g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := by
  let D := f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
  let F := g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
  let O := f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)
  let V := g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)
  change D = F
  have hO : O = D \ (J ∪ K) := by
    dsimp only [O, D]
    rw [image_lateral_open_eq_sdiff_ends hfi, hf₀, hf₁]
  have hV : V = F \ (J ∪ K) := by
    dsimp only [V, F]
    rw [image_lateral_open_eq_sdiff_ends hgi, hg₀, hg₁]
  have hclO : closure O = D := closure_image_lateral_open hf
  have hclV : closure V = F := closure_image_lateral_open hg
  have hconn := (isConnected_stdSimplexBoundary 0).prod
    (isConnected_Ioo (zero_lt_one : (0 : ℝ) < 1))
  have hOc : IsConnected O := hconn.image f (hf.mono (prod_mono_right Ioo_subset_Icc_self))
  have hVc : IsConnected V := hconn.image g (hg.mono (prod_mono_right Ioo_subset_Icc_self))
  have hannD := isAnnulusOn_stdSimplex_lateral.image_of_continuousOn_injOn hf hfi
  have hannF := isAnnulusOn_stdSimplex_lateral.image_of_continuousOn_injOn hg hgi
  rw [hf₀, hf₁] at hannD
  rw [hg₀, hg₁] at hannF
  have hFc : IsClosed F := hannF.isCompact.isClosed
  have hOF : O ⊆ F := by
    have hside₀ : O ⊆ D₁ ∪ F := by
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp hOc.isPreconnected D₀ (D₁ ∪ F)
        hD₀ (hD₁.union hFc) (by
          intro x hx
          rcases hcover (hfB (hO.subset hx).1) with (hx₀ | hx₁) | hxF
          · exact Or.inl hx₀
          · exact Or.inr (Or.inl hx₁)
          · exact Or.inr (Or.inr hxF))
        (by
          apply disjoint_iff_inter_eq_empty.mp
          refine disjoint_left.mpr fun x hx hxcap => ?_
          rw [hO] at hx
          rcases hxcap.2 with hx₁ | hxF
          · exact disjoint_left.mp hdis hxcap.1 hx₁
          · exact hx.2 (Or.inl (hcap₀.subset ⟨hxF, hxcap.1⟩))) with h | h
      · have hDsub : D ⊆ D₀ := hclO ▸ closure_minimal h hD₀
        obtain ⟨x, hx⟩ := hannD.ends_nonempty.2
        exact (disjoint_left.mp hdis (hDsub (hannD.second_subset hx))
          (hcap₁.superset hx).2).elim
      · exact h
    have hside₁ : O ⊆ D₀ ∪ F := by
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp hOc.isPreconnected D₁ (D₀ ∪ F)
        hD₁ (hD₀.union hFc) (by
          intro x hx
          rcases hcover (hfB (hO.subset hx).1) with (hx₀ | hx₁) | hxF
          · exact Or.inr (Or.inl hx₀)
          · exact Or.inl hx₁
          · exact Or.inr (Or.inr hxF))
        (by
          apply disjoint_iff_inter_eq_empty.mp
          refine disjoint_left.mpr fun x hx hxcap => ?_
          rw [hO] at hx
          rcases hxcap.2 with hx₀ | hxF
          · exact disjoint_left.mp hdis hx₀ hxcap.1
          · exact hx.2 (Or.inr (hcap₁.subset ⟨hxF, hxcap.1⟩))) with h | h
      · have hDsub : D ⊆ D₁ := hclO ▸ closure_minimal h hD₁
        obtain ⟨x, hx⟩ := hannD.ends_nonempty.1
        exact (disjoint_left.mp hdis (hcap₀.superset hx).2
          (hDsub (hannD.first_subset hx))).elim
      · exact h
    intro x hx
    rcases hside₀ hx with hx₁ | hxF
    · rcases hside₁ hx with hx₀ | hxF
      · exact (disjoint_left.mp hdis hx₀ hx₁).elim
      · exact hxF
    · exact hxF
  have hDF : D ⊆ F := hclO ▸ closure_minimal hOF hFc
  have hVD : V ⊆ D := by
    apply hannD.subset_of_isPreconnected_of_disjoint_boundary_within hfB
      (fun _ hx => hgB (hV.subset hx).1) hVc.isPreconnected
    · obtain ⟨x, hx⟩ := hOc.nonempty
      have hxD := (hO.subset hx).1
      exact ⟨x, hV.superset ⟨hDF hxD, (hO.subset hx).2⟩, hxD⟩
    · rw [hV]
      exact disjoint_sdiff_left
  exact Subset.antisymm hDF (hclV ▸ closure_minimal hVD hannD.isCompact.isClosed)

theorem IsPLSphere.image_lateral_eq_of_same_ends {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S A A₀ A₁ J K : Set E}
    (hS : IsPLSphere 2 S) (hA : IsAnnulusOn A A₀ A₁) (hAS : A ⊆ S)
    (hJ : IsPLSphere 1 J) (hK : IsPLSphere 1 K) (hJA : J ⊆ A) (hKA : K ⊆ A)
    (hJK : Disjoint J K) (hJend : Disjoint J (A₀ ∪ A₁))
    (hKend : Disjoint K (A₀ ∪ A₁))
    (hJess : ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ A ∧
        r '' stdSimplexBoundary 2 = J)
    (hKess : ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ A ∧
        r '' stdSimplexBoundary 2 = K)
    {f g : (Fin 3 → ℝ) × ℝ → E}
    (hf : ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfi : InjOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hgi : InjOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfA : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ A)
    (hgA : g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ A)
    (hf₀ : f '' (stdSimplexBoundary 2 ×ˢ {0}) = J)
    (hf₁ : f '' (stdSimplexBoundary 2 ×ˢ {1}) = K)
    (hg₀ : g '' (stdSimplexBoundary 2 ×ˢ {0}) = J)
    (hg₁ : g '' (stdSimplexBoundary 2 ×ˢ {1}) = K) :
    f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) =
      g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨D₀, D₁, r₀, r₁, φ, hr₀, hr₁, -, -, -, -, hdis, -, hφ, hφA,
    hφ₀, hφ₁, hcap₀, hcap₁, hcover⟩ :=
    hS.exists_annular_band_with_end_caps hA hAS hJ hK hJA hKA hJK hJend hKend hJess hKess
  obtain ⟨hc⟩ := hS.nonempty_chartedSpace_two
  let _ := hc
  have h₀ := (IsPLBall.isPolyhedron ⟨r₀, hr₀⟩).isClosed
  have h₁ := (IsPLBall.isPolyhedron ⟨r₁, hr₁⟩).isClosed
  have hcompare {k : (Fin 3 → ℝ) × ℝ → E}
      (hk : ContinuousOn k (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
      (hki : InjOn k (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
      (hkA : k '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ A)
      (hk₀ : k '' (stdSimplexBoundary 2 ×ˢ {0}) = J)
      (hk₁ : k '' (stdSimplexBoundary 2 ×ˢ {1}) = K) :
      k '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) =
        φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) :=
    lateral_band_eq_of_disjoint_caps hk hki hφ.isPiecewiseAffineOn.continuousOn
      hφ.bijOn.injOn (hkA.trans hAS) (hφA.trans hAS) hk₀ hk₁ hφ₀ hφ₁
      h₀ h₁ hdis hcover hcap₀ hcap₁
  exact (hcompare hf hfi hfA hf₀ hf₁).trans (hcompare hg hgi hgA hg₀ hg₁).symm

theorem IsPLCellOn.image_lateral_eq_of_same_ends {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B A A₀ A₁ J L : Set M} (hS : IsPLCellOn 3 S B) (hA : IsAnnulusOn A A₀ A₁)
    (hAB : A ⊆ B) (hJ : IsPolyhedralSphere (n := 3) 1 J)
    (hL : IsPolyhedralSphere (n := 3) 1 L) (hJA : J ⊆ A) (hLA : L ⊆ A)
    (hJL : Disjoint J L) (hJend : Disjoint J (A₀ ∪ A₁))
    (hLend : Disjoint L (A₀ ∪ A₁))
    (hJess : ¬ ∃ D : Set M, IsPLCellOn 2 D J ∧ D ⊆ A)
    (hLess : ¬ ∃ D : Set M, IsPLCellOn 2 D L ∧ D ⊆ A)
    {f g : (Fin 3 → ℝ) × ℝ → M}
    (hf : ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfi : InjOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hgi : InjOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfA : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ A)
    (hgA : g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ A)
    (hf₀ : f '' (stdSimplexBoundary 2 ×ˢ {0}) = J)
    (hf₁ : f '' (stdSimplexBoundary 2 ×ˢ {1}) = L)
    (hg₀ : g '' (stdSimplexBoundary 2 ×ˢ {0}) = J)
    (hg₁ : g '' (stdSimplexBoundary 2 ×ˢ {1}) = L) :
    f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) =
      g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨P, r, u, hr, hu, -, hB⟩ := hS
  have hP : IsPLBall 3 P := ⟨r, hr⟩
  have hfront : frontier P ⊆ P := hP.isPolyhedron.isClosed.frontier_subset
  rw [hr.image_stdSimplexBoundary_eq_frontier] at hB
  have hAP : A ⊆ u '' P := hAB.trans (hB ▸ image_mono hfront)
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
  have hback (X : Set M) (hXA : X ⊆ A) : u '' (τ '' X) = X := by
    rw [image_image]
    exact (image_congr fun x hx => hright (hAP (hXA hx))).trans (image_id' X)
  have hdisj {X Y : Set M} (hXA : X ⊆ A) (hYA : Y ⊆ A) (hXY : Disjoint X Y) :
      Disjoint (τ '' X) (τ '' Y) := by
    refine disjoint_left.mpr ?_
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have heq := hτi (hAP (hXA hx)) (hAP (hYA hy)) hxy.symm
    exact disjoint_left.mp hXY hx (heq ▸ hy)
  have hess {X : Set M} (hXA : X ⊆ A)
      (hXess : ¬ ∃ D : Set M, IsPLCellOn 2 D X ∧ D ⊆ A) :
      ¬ ∃ (D : Set (EuclideanSpace ℝ (Fin 3)))
        (q : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
        IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ τ '' A ∧
          q '' stdSimplexBoundary 2 = τ '' X := by
    rintro ⟨D, q, hq, hDA, hqb⟩
    have hDP := (hDA.trans hA'S).trans hfront
    have hpoly : IsPolyhedron D := IsPLBall.isPolyhedron ⟨q, hq⟩
    have huD : IsPLHomeomorphInto 3 u D :=
      (hu.isPLOn.mono_of_isPolyhedron hpoly hDP).isPLHomeomorphInto_model
        hpoly.isCompact (hu.injOn.mono hDP)
    have hc := (isPLCellOn_id_of_isPLBall hq).image huD
    rw [hqb, hback X hXA] at hc
    exact hXess ⟨u '' D, hc, hback A Subset.rfl ▸ image_mono hDA⟩
  have hendA := union_subset hA.first_subset hA.second_subset
  have hfmap : MapsTo f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) (u '' P) :=
    fun x hx => hAP (hfA ⟨x, hx, rfl⟩)
  have hgmap : MapsTo g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) (u '' P) :=
    fun x hx => hAP (hgA ⟨x, hx, rfl⟩)
  have heq := hP.isPLSphere_frontier.image_lateral_eq_of_same_ends hA' hA'S
    (hu.isPLSphere_invFunOn_image hJ (hJA.trans hAP))
    (hu.isPLSphere_invFunOn_image hL (hLA.trans hAP))
    (image_mono hJA) (image_mono hLA) (hdisj hJA hLA hJL)
    (by rw [← image_union]; exact hdisj hJA hendA hJend)
    (by rw [← image_union]; exact hdisj hLA hendA hLend)
    (hess hJA hJess) (hess hLA hLess)
    (hτc.comp hf hfmap) (fun x hx y hy hxy => hfi hx hy (hτi (hfmap hx) (hfmap hy) hxy))
    (hτc.comp hg hgmap) (fun x hx y hy hxy => hgi hx hy (hτi (hgmap hx) (hgmap hy) hxy))
    (by rw [image_comp]; exact image_mono hfA)
    (by rw [image_comp]; exact image_mono hgA)
    (by rw [image_comp, hf₀]) (by rw [image_comp, hf₁])
    (by rw [image_comp, hg₀]) (by rw [image_comp, hg₁])
  rw [image_comp, image_comp] at heq
  have hout := congrArg (fun X => u '' X) heq
  rwa [hback _ hfA, hback _ hgA] at hout

theorem IsPLCellOn.annulus_eq_of_same_essential_ends {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B A A₀ A₁ J L D F : Set M} (hS : IsPLCellOn 3 S B)
    (hA : IsAnnulusOn A A₀ A₁) (hAB : A ⊆ B)
    (hJ : IsPolyhedralSphere (n := 3) 1 J) (hL : IsPolyhedralSphere (n := 3) 1 L)
    (hJA : J ⊆ A) (hLA : L ⊆ A) (hJL : Disjoint J L)
    (hJend : Disjoint J (A₀ ∪ A₁)) (hLend : Disjoint L (A₀ ∪ A₁))
    (hJess : ¬ ∃ D : Set M, IsPLCellOn 2 D J ∧ D ⊆ A)
    (hLess : ¬ ∃ D : Set M, IsPLCellOn 2 D L ∧ D ⊆ A)
    (hD : IsAnnulusOn D J L) (hF : IsAnnulusOn F J L) (hDA : D ⊆ A) (hFA : F ⊆ A) :
    D = F := by
  obtain ⟨f, hf, hfi, hfD, hf₀, hf₁⟩ := hD.exists_continuous_lateral_parametrization
  obtain ⟨g, hg, hgi, hgF, hg₀, hg₁⟩ := hF.exists_continuous_lateral_parametrization
  rw [← hfD, ← hgF]
  exact hS.image_lateral_eq_of_same_ends hA hAB hJ hL hJA hLA hJL hJend hLend
    hJess hLess hf hfi hg hgi (hfD ▸ hDA) (hgF ▸ hFA) hf₀ hf₁ hg₀ hg₁

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularBandUniqueness.lean ======
