-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/LocalDegree/ChartParityGerm.lean, DifferentialGeometry/Topology/LocalDegree/ChartComparison.lean, DifferentialGeometry/Topology/PiecewiseLinear/PLHomeomorphIntoInverse.lean, DifferentialGeometry/Topology/PiecewiseLinear/PLCellMapInterior.lean, DifferentialGeometry/Topology/PiecewiseLinear/PLCellPairMap.lean, DifferentialGeometry/Topology/PiecewiseLinear/PLCellDiskExtension.lean, DifferentialGeometry/Topology/PiecewiseLinear/PLCellPairExtension.lean, DifferentialGeometry/Topology/PiecewiseLinear/PLCellPairComparison.lean, DifferentialGeometry/Topology/PiecewiseLinear/CellPairRelativeOrientation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.LocalDegree.ChartParityTransport
import Submission.DG.Topology.PiecewiseLinear.Transition361
import Submission.DG.Topology.PiecewiseLinear.PLCellOnBoundary
import Submission.DG.Topology.Manifold.EmbeddingLocalHomeomorph
import Submission.DG.Topology.PiecewiseLinear.LabelledCellAssembly
import Submission.DG.Topology.PiecewiseLinear.PLCellOn
import Submission.DG.Topology.PiecewiseLinear.PLCellPullback
import Submission.DG.Topology.PiecewiseLinear.SphericalDiskExtension
import Submission.DG.Topology.PiecewiseLinear.BallGluing
import Submission.DG.Topology.PiecewiseLinear.IsPLHomeomorphIntoMonoOfIsPLCellOn
import Submission.DG.Topology.PiecewiseLinear.PLCellRelativeOrientation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/LocalDegree/ChartParityGerm.lean ======
section


open Filter
open scoped Topology Manifold

namespace DifferentialGeometry.LocalDegree

variable {d : ℕ} {M : Type*} [TopologicalSpace M]

local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

theorem chartOrientationParity_right_congr
    (a b c : OpenPartialHomeomorph M E) (x : M)
    (ha : x ∈ a.source) (hb : x ∈ b.source) (hc : x ∈ c.source)
    (hbc : b =ᶠ[𝓝 x] c) :
    chartOrientationParity a b x ha hb = chartOrientationParity a c x ha hc := by
  have ht : Tendsto a.symm (𝓝 (a x)) (𝓝 x) := by
    simpa only [a.left_inv ha] using
      (a.continuousOn_symm.continuousAt (a.open_target.mem_nhds (a.map_source ha))).tendsto
  have heq : (a.symm ≫ₕ b) =ᶠ[𝓝 (a x)] (a.symm ≫ₕ c) := hbc.comp_tendsto ht
  unfold chartOrientationParity
  exact embeddingOrientationParity_congr (a.symm ≫ₕ b).open_source (a.symm ≫ₕ c).open_source
    (a.symm ≫ₕ b).continuousOn (a.symm ≫ₕ b).injOn
    (a.symm ≫ₕ c).continuousOn (a.symm ≫ₕ c).injOn _ _ heq

theorem chartOrientationParity_congr
    (a b a' b' : OpenPartialHomeomorph M E) (x : M)
    (ha : x ∈ a.source) (hb : x ∈ b.source)
    (ha' : x ∈ a'.source) (hb' : x ∈ b'.source)
    (haa' : a =ᶠ[𝓝 x] a') (hbb' : b =ᶠ[𝓝 x] b') :
    chartOrientationParity a b x ha hb = chartOrientationParity a' b' x ha' hb' := by
  calc
    chartOrientationParity a b x ha hb = chartOrientationParity b a x hb ha :=
      chartOrientationParity_symm a b x ha hb
    _ = chartOrientationParity b a' x hb ha' :=
      chartOrientationParity_right_congr b a a' x hb ha ha' haa'
    _ = chartOrientationParity a' b x ha' hb := chartOrientationParity_symm b a' x hb ha'
    _ = chartOrientationParity a' b' x ha' hb' :=
      chartOrientationParity_right_congr a' b b' x ha' hb hb' hbb'

end DifferentialGeometry.LocalDegree
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/ChartParityGerm.lean ======

-- ====== begin DifferentialGeometry/Topology/LocalDegree/ChartComparison.lean ======
section


open Filter
open scoped Topology Manifold

namespace DifferentialGeometry.LocalDegree

variable {d : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

theorem chartOrientationParity_comparison
    (H T₁ T₂ : OpenPartialHomeomorph M N) (K : OpenPartialHomeomorph N N)
    (c : OpenPartialHomeomorph N E) (x : M)
    (hxH : x ∈ H.source) (hx₁ : x ∈ T₁.source) (hx₂ : x ∈ T₂.source)
    (hxK : T₂ x ∈ K.source)
    (hcH : H x ∈ c.source) (hc₁ : T₁ x ∈ c.source) (hc₂ : T₂ x ∈ c.source)
    (hcomp : (K ∘ T₂) =ᶠ[𝓝 x] T₁) :
    chartOrientationParity c (K ≫ₕ c) (T₂ x) hc₂
        ⟨hxK, by
          change (K ∘ T₂) x ∈ c.source
          rw [hcomp.self_of_nhds]
          exact hc₁⟩ =
      chartOrientationParity (H ≫ₕ c) (T₁ ≫ₕ c) x ⟨hxH, hcH⟩ ⟨hx₁, hc₁⟩ +
        chartOrientationParity (H ≫ₕ c) (T₂ ≫ₕ c) x ⟨hxH, hcH⟩ ⟨hx₂, hc₂⟩ := by
  have hcK : K (T₂ x) ∈ c.source := by
    change (K ∘ T₂) x ∈ c.source
    rw [hcomp.self_of_nhds]
    exact hc₁
  have hpull := chartOrientationParity_pullback T₂ c (K ≫ₕ c) x hx₂ hc₂ ⟨hxK, hcK⟩
  have heq : (T₂ ≫ₕ (K ≫ₕ c)) =ᶠ[𝓝 x] (T₁ ≫ₕ c) := by
    filter_upwards [hcomp] with y hy
    exact congrArg c hy
  have hchange := chartOrientationParity_right_congr (T₂ ≫ₕ c) (T₂ ≫ₕ (K ≫ₕ c))
    (T₁ ≫ₕ c) x ⟨hx₂, hc₂⟩ ⟨hx₂, hxK, hcK⟩ ⟨hx₁, hc₁⟩ heq
  have hadd := chartOrientationParity_add (H ≫ₕ c) (T₂ ≫ₕ c) (T₁ ≫ₕ c) x
    ⟨hxH, hcH⟩ ⟨hx₂, hc₂⟩ ⟨hx₁, hc₁⟩
  have hsum := congrArg
    (fun z => chartOrientationParity (H ≫ₕ c) (T₂ ≫ₕ c) x ⟨hxH, hcH⟩ ⟨hx₂, hc₂⟩ + z) hadd
  have hz : ∀ s : ZMod 2, s + s = 0 := by decide
  rw [← add_assoc, hz, zero_add] at hsum
  exact hpull.symm.trans (hchange.trans (hsum.trans (add_comm _ _)))

end DifferentialGeometry.LocalDegree
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/ChartComparison.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLHomeomorphIntoInverse.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [Nonempty M]

theorem IsPLHomeomorphInto.invFunOn {f : M → N} {P : Set M}
    (hf : IsPLHomeomorphInto n f P) :
    IsPLHomeomorphInto n (Function.invFunOn f P) (f '' P) := by
  have hi := hf.injOn.bijOn_image.invOn_invFunOn
  have hbij : BijOn (Function.invFunOn f P) (f '' P) P := hi.symm.bijOn
    hf.injOn.bijOn_image.surjOn.mapsTo_invFunOn hf.injOn.bijOn_image.mapsTo
  refine ⟨hf.isPLOn_inverse hi.1, hbij.injOn, ?_⟩
  intro y hy
  refine ⟨f, ?_, hi.2⟩
  rw [hbij.image_eq] at hy ⊢
  exact hf.isPLOn y hy

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLHomeomorphIntoInverse.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLCellMapInterior.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
  [TopologicalSpace N] [ChartedSpace E3 N]

theorem IsPLHomeomorphInto.image_interior_of_cell
    {P PB : Set M} {f : M → N} (hf : IsPLHomeomorphInto 3 f P)
    (hP : IsPLCellOn 3 P PB) : f '' interior P = interior (f '' P) := by
  rw [← hP.sdiff_boundary_eq_interior, hf.injOn.image_sdiff_subset hP.boundary_subset]
  exact (hP.image hf).sdiff_boundary_eq_interior

theorem IsPLCellOn.exists_openPartialHomeomorph_of_map
    {P PB : Set M} (hP : IsPLCellOn 3 P PB) {f : M → N}
    (hf : IsPLHomeomorphInto 3 f P) :
    ∃ F : OpenPartialHomeomorph M N,
      F.source = interior P ∧ F.target = interior (f '' P) ∧ ∀ x, F x = f x := by
  have : Nonempty M := ⟨hP.nonempty.choose⟩
  obtain ⟨F, hFs, hFt, hF⟩ := exists_openPartialHomeomorph_of_continuousOn_injOn
    (E := E3) isOpen_interior (hf.continuousOn.mono interior_subset)
      (hf.injOn.mono interior_subset)
  exact ⟨F, hFs, hFt.trans (hf.image_interior_of_cell hP), hF⟩

omit [TopologicalSpace N] [ChartedSpace E3 N] in
theorem IsPLCellOn.exists_interior_chart {P PB : Set M} (hP : IsPLCellOn 3 P PB) :
    ∃ c : OpenPartialHomeomorph M E3, c.source = interior P := by
  obtain ⟨A, r, u, hr, hu, hP, -⟩ := hP
  obtain ⟨F, -, hFt, -⟩ :=
    (isPLCellOn_id_of_isPLBall hr).exists_openPartialHomeomorph_of_map hu
  refine ⟨F.symm, ?_⟩
  change F.target = interior P
  simpa only [hP] using hFt

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLCellMapInterior.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLCellPairMap.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {M₁ M₂ : Type*} [TopologicalSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]

theorem exists_isPLHomeomorphInto_cells {d : ℕ}
    {P PB : Set M₁} {Q QB : Set M₂}
    (hP : IsPLCellOn d P PB) (hQ : IsPLCellOn d Q QB) :
    ∃ f : M₁ → M₂, IsPLHomeomorphInto 3 f P ∧
      f '' P = Q ∧ f '' PB = QB := by
  classical
  obtain ⟨A, r, u, hr, hu, rfl, rfl⟩ := hP
  obtain ⟨B, s, v, hs, hv, rfl, rfl⟩ := hQ
  let H := s ∘ Function.invFunOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin (d + 1)))
  have hH : IsPLHomeomorphOn H A B := hr.symm.trans hs
  obtain ⟨hf, hfim⟩ := exists_isPLHomeomorphInto_of_isPLHomeomorphOn hu hv hH
  refine ⟨v ∘ H ∘ Function.invFunOn u A, hf, hfim, ?_⟩
  have hbsub : stdSimplexBoundary d ⊆ Convexity.StdSimplex.coordinateSet ℝ (Fin (d + 1)) :=
    fun _ hx => hx.1
  have hAsub : r '' stdSimplexBoundary d ⊆ A := by
    rw [← hr.image_eq]
    exact image_mono hbsub
  have hrinv : Function.invFunOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin (d + 1))) ''
      (r '' stdSimplexBoundary d) = stdSimplexBoundary d := by
    rw [← image_comp]
    have h : EqOn (Function.invFunOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin (d + 1))) ∘ r)
        id (stdSimplexBoundary d) :=
      fun x hx => hr.bijOn.invOn_invFunOn.1 (hbsub hx)
    exact h.image_eq.trans (image_id _)
  have huinv : Function.invFunOn u A '' (u '' (r '' stdSimplexBoundary d)) =
      r '' stdSimplexBoundary d := by
    rw [← image_comp]
    have h : EqOn (Function.invFunOn u A ∘ u) id (r '' stdSimplexBoundary d) :=
      fun x hx => hu.injOn.leftInvOn_invFunOn (hAsub hx)
    exact h.image_eq.trans (image_id _)
  calc
    (v ∘ H ∘ Function.invFunOn u A) '' (u '' (r '' stdSimplexBoundary d))
        = v '' (H '' (Function.invFunOn u A '' (u '' (r '' stdSimplexBoundary d)))) := by
            rw [image_comp, image_comp]
    _ = v '' (H '' (r '' stdSimplexBoundary d)) := by rw [huinv]
    _ = v '' (s '' stdSimplexBoundary d) := by
      congr 1
      change (s ∘ Function.invFunOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin (d + 1)))) ''
        (r '' stdSimplexBoundary d) = _
      rw [image_comp, hrinv]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLCellPairMap.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLCellDiskExtension.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem exists_isPLHomeomorphOn_extension_of_frontier_disk
    {P Q D D' : Set E3} (hP : IsPLBall 3 P) (hQ : IsPLBall 3 Q)
    (hD : IsPLBall 2 D) (hDP : D ⊆ frontier P)
    {g : E3 → E3} (hg : IsPLHomeomorphOn g D D') (hD'Q : D' ⊆ frontier Q) :
    ∃ F : E3 → E3, IsPLHomeomorphOn F P Q ∧ EqOn F g D := by
  let _ : DecidableEq E3 := Classical.decEq _
  obtain ⟨K, hKfin, hKP⟩ := hP.isPolyhedron.exists_simplicialComplex
  obtain ⟨L, hLfin, hLQ⟩ := hQ.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  let _ : Finite L.faces := hLfin.to_subtype
  have hK : IsPLBall 3 K.space := hKP.symm ▸ hP
  have hL : IsPLBall 3 L.space := hLQ.symm ▸ hQ
  have hDK : D ⊆ (boundaryComplex 3 K).space := by
    rw [← frontier_space_eq_boundaryComplex_space hK.isCombinatorialManifoldWithBoundary, hKP]
    exact hDP
  have hD'L : D' ⊆ (boundaryComplex 3 L).space := by
    rw [← frontier_space_eq_boundaryComplex_space hL.isCombinatorialManifoldWithBoundary, hLQ]
    exact hD'Q
  obtain ⟨F, hF, hFg⟩ :=
    exists_isPLHomeomorphOn_eqOn_disk_of_boundaryComplex K L hK hL hD hDK hg hD'L
  exact ⟨F, by rwa [hKP, hLQ] at hF, hFg⟩

variable {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [TopologicalSpace M₂] [ChartedSpace E3 M₂]

theorem exists_isPLHomeomorphInto_extension_of_boundary_disk
    {P PB : Set M₁} {Q QB : Set M₂} {D J : Set M₁}
    (hP : IsPLCellOn 3 P PB) (hQ : IsPLCellOn 3 Q QB)
    (hD : IsPLCellOn 2 D J) (hDP : D ⊆ PB)
    {g : M₁ → M₂} (hg : IsPLHomeomorphInto 3 g D) (hgD : g '' D ⊆ QB) :
    ∃ F : M₁ → M₂, IsPLHomeomorphInto 3 F P ∧ F '' P = Q ∧ EqOn F g D := by
  have hDP' := hDP.trans hP.boundary_subset
  have hgD' := hgD.trans hQ.boundary_subset
  obtain ⟨A, r, u, hr, hu, rfl, rfl⟩ := hP
  obtain ⟨B, s, v, hs, hv, rfl, rfl⟩ := hQ
  let DA := Function.invFunOn u A '' D
  let DB := Function.invFunOn v B '' (g '' D)
  have huinv := hu.injOn.bijOn_image.invOn_invFunOn
  have hvinv := hv.injOn.bijOn_image.invOn_invFunOn
  have hDAA : DA ⊆ A := by
    rintro _ ⟨x, hx, rfl⟩
    exact hu.injOn.bijOn_image.surjOn.mapsTo_invFunOn (hDP' hx)
  have hDBB : DB ⊆ B := by
    rintro _ ⟨x, hx, rfl⟩
    exact hv.injOn.bijOn_image.surjOn.mapsTo_invFunOn (hgD' hx)
  have huDA : u '' DA = D := by
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rwa [huinv.2 (hDP' hx)]
    · intro x hx
      exact ⟨Function.invFunOn u A x, ⟨x, hx, rfl⟩, huinv.2 (hDP' hx)⟩
  have hvDB : v '' DB = g '' D := by
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rwa [hvinv.2 (hgD' hx)]
    · intro x hx
      exact ⟨Function.invFunOn v B x, ⟨x, hx, rfl⟩, hvinv.2 (hgD' hx)⟩
  obtain ⟨a, ha, -⟩ := hD.exists_isPLHomeomorphOn_invFunOn hu hDP'
  obtain ⟨b, hb, -⟩ := (hD.image hg).exists_isPLHomeomorphOn_invFunOn hv hgD'
  have hDA : IsPLBall 2 DA := ⟨a, ha⟩
  have hDB : IsPLBall 2 DB := ⟨b, hb⟩
  have hDAfr : DA ⊆ frontier A := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hDP hx
    have hzA : z ∈ A := by
      obtain ⟨t, ht, rfl⟩ := hz
      exact hr.bijOn.mapsTo ht.1
    rw [huinv.1 hzA]
    exact (IsPLHomeomorphOn.image_stdSimplexBoundary (n := 2) hr) ▸ hz
  have hDBfr : DB ⊆ frontier B := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hgD hx
    have hzB : z ∈ B := by
      obtain ⟨t, ht, rfl⟩ := hz
      exact hs.bijOn.mapsTo ht.1
    rw [hvinv.1 hzB]
    exact (IsPLHomeomorphOn.image_stdSimplexBoundary (n := 2) hs) ▸ hz
  have hψ : IsPLHomeomorphOn (Function.invFunOn v B ∘ g ∘ u) DA DB :=
    isPLHomeomorphOn_conj hu hv hDA.isPolyhedron hDAA hDA.nonempty
      hDB.isPolyhedron hDBB hg (huDA ▸ Subset.rfl) (by rw [huDA, hvDB])
  obtain ⟨H, hH, hHψ⟩ := exists_isPLHomeomorphOn_extension_of_frontier_disk
    (show IsPLBall 3 A from ⟨r, hr⟩) (show IsPLBall 3 B from ⟨s, hs⟩)
    hDA hDAfr hψ hDBfr
  obtain ⟨hF, hFim⟩ := exists_isPLHomeomorphInto_of_isPLHomeomorphOn hu hv hH
  refine ⟨_, hF, hFim, fun x hx => ?_⟩
  change v (H (Function.invFunOn u A x)) = g x
  rw [hHψ (show Function.invFunOn u A x ∈ DA from ⟨x, hx, rfl⟩)]
  simp only [Function.comp_apply, huinv.2 (hDP' hx)]
  exact hvinv.2 (hgD' ⟨x, hx, rfl⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLCellDiskExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLCellPairExtension.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

section Pasting

variable {n : ℕ} {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

theorem exists_isPLHomeomorphInto_union_of_closed_pieces
    {P Q : Set M} {P' Q' : Set N} {f g : M → N}
    (hP : IsClosed P) (hQ : IsClosed Q) (hP' : IsClosed P') (hQ' : IsClosed Q')
    (hf : IsPLHomeomorphInto n f P) (hfim : f '' P = P')
    (hg : IsPLHomeomorphInto n g Q) (hgim : g '' Q = Q')
    (hfg : EqOn f g (P ∩ Q)) (hmeet : f '' (P ∩ Q) = P' ∩ Q') :
    ∃ F : M → N, IsPLHomeomorphInto n F (P ∪ Q) ∧
      EqOn F f P ∧ EqOn F g Q ∧ F '' (P ∪ Q) = P' ∪ Q' := by
  obtain ⟨F, hF, hFf, hFg, hFim⟩ :=
    exists_isPLHomeomorphInto_union_of_locallyFinite_pieces
      (S := fun _ : Unit => Q) (T := fun _ : Unit => Q')
      (f := fun _ : Unit => g) hP hP' (fun _ => hQ) (fun _ => hQ') hf hfim
      (fun _ => hg) (fun _ => hgim) (fun _ => hfg) (fun _ => hmeet)
      (fun _ _ _ _ => rfl) (fun _ _ => by simpa only [inter_self] using hgim)
      (fun _ _ => ⟨univ, Filter.univ_mem, Set.toFinite _⟩)
      (fun _ _ => ⟨univ, Filter.univ_mem, Set.toFinite _⟩)
  exact ⟨F, by simpa only [iUnion_const] using hF, hFf, hFg (),
    by simpa only [iUnion_const] using hFim⟩

end Pasting

variable {M₁ M₂ : Type*} [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace E3 M₁]
  [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace E3 M₂]

theorem exists_isPLHomeomorphInto_cell_pair_of_disk_map
    {P PB Q QB D J : Set M₁} {P' PB' Q' QB' : Set M₂}
    (hP : IsPLCellOn 3 P PB) (hQ : IsPLCellOn 3 Q QB)
    (hP' : IsPLCellOn 3 P' PB') (hQ' : IsPLCellOn 3 Q' QB')
    (hD : IsPLCellOn 2 D J) (hPQ : P ∩ Q = D)
    (hDP : D ⊆ PB) (hDQ : D ⊆ QB)
    {g : M₁ → M₂} (hg : IsPLHomeomorphInto 3 g D)
    (himage : g '' D = P' ∩ Q')
    (hDP' : P' ∩ Q' ⊆ PB') (hDQ' : P' ∩ Q' ⊆ QB') :
    ∃ F : M₁ → M₂, IsPLHomeomorphInto 3 F (P ∪ Q) ∧
      F '' P = P' ∧ F '' Q = Q' ∧ EqOn F g D := by
  obtain ⟨f₁, hf₁, hf₁im, hf₁g⟩ := exists_isPLHomeomorphInto_extension_of_boundary_disk
    hP hP' hD hDP hg (himage ▸ hDP')
  obtain ⟨f₂, hf₂, hf₂im, hf₂g⟩ := exists_isPLHomeomorphInto_extension_of_boundary_disk
    hQ hQ' hD hDQ hg (himage ▸ hDQ')
  have hfg : EqOn f₁ f₂ (P ∩ Q) := hPQ ▸ hf₁g.trans hf₂g.symm
  have hmeet : f₁ '' (P ∩ Q) = P' ∩ Q' := by rw [hPQ, hf₁g.image_eq, himage]
  obtain ⟨F, hF, hF₁, hF₂, -⟩ := exists_isPLHomeomorphInto_union_of_closed_pieces
    hP.isCompact.isClosed hQ.isCompact.isClosed hP'.isCompact.isClosed hQ'.isCompact.isClosed
    hf₁ hf₁im hf₂ hf₂im hfg hmeet
  exact ⟨F, hF, hF₁.image_eq.trans hf₁im, hF₂.image_eq.trans hf₂im,
    (hF₁.mono (hDP.trans hP.boundary_subset)).trans hf₁g⟩

omit [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace E3 M₂] in
theorem exists_isPLHomeomorphInto_ball_pair_of_cell_pair
    {C₁ B₁ C₂ B₂ D J : Set M₁}
    (h₁ : IsPLCellOn 3 C₁ B₁) (h₂ : IsPLCellOn 3 C₂ B₂)
    (hD : IsPLCellOn 2 D J) (hmeet : C₁ ∩ C₂ = D)
    (hD₁ : D ⊆ B₁) (hD₂ : D ⊆ B₂) :
    ∃ P Q : Set E3, IsPLBall 3 P ∧ IsPLBall 3 Q ∧ IsPLBall 3 (P ∪ Q) ∧
      IsPLBall 2 (P ∩ Q) ∧ P ∩ Q ⊆ frontier P ∧ P ∩ Q ⊆ frontier Q ∧
      ∃ F : E3 → M₁, IsPLHomeomorphInto 3 F (P ∪ Q) ∧
        F '' P = C₁ ∧ F '' Q = C₂ ∧ F '' (P ∩ Q) = D := by
  obtain ⟨P, Q, hP, hQ, hPQ, hI, hIP, hIQ⟩ := exists_isPLBall_pair_with_disk_inter
  obtain ⟨r, hr⟩ := hP
  obtain ⟨s, hs⟩ := hQ
  obtain ⟨t, ht⟩ := hI
  have hPc := isPLCellOn_id_of_isPLBall hr
  have hQc := isPLCellOn_id_of_isPLBall hs
  have hIc := isPLCellOn_id_of_isPLBall ht
  have hIP' : P ∩ Q ⊆ r '' stdSimplexBoundary 3 := by
    rw [IsPLHomeomorphOn.image_stdSimplexBoundary (n := 2) hr]
    exact hIP
  have hIQ' : P ∩ Q ⊆ s '' stdSimplexBoundary 3 := by
    rw [IsPLHomeomorphOn.image_stdSimplexBoundary (n := 2) hs]
    exact hIQ
  obtain ⟨g, hg, hgim, -⟩ := exists_isPLHomeomorphInto_cells hIc hD
  obtain ⟨F, hF, hFP, hFQ, hFg⟩ := exists_isPLHomeomorphInto_cell_pair_of_disk_map
    hPc hQc h₁ h₂ hIc rfl hIP' hIQ' hg (hgim.trans hmeet.symm)
    (hmeet ▸ hD₁) (hmeet ▸ hD₂)
  exact ⟨P, Q, ⟨r, hr⟩, ⟨s, hs⟩, hPQ, ⟨t, ht⟩, hIP, hIQ, F, hF, hFP, hFQ,
    hFg.image_eq.trans hgim⟩

universe u

theorem exists_isPLHomeomorphInto_cell_pair_extension
    {N₁ N₂ : Type u} [TopologicalSpace N₁] [T2Space N₁] [ChartedSpace E3 N₁]
    [MetricSpace N₂] [ChartedSpace E3 N₂]
    {P PB Q QB D J : Set N₁} {P' PB' Q' QB' : Set N₂}
    (hP : IsPLCellOn 3 P PB) (hQ : IsPLCellOn 3 Q QB)
    (hP' : IsPLCellOn 3 P' PB') (hQ' : IsPLCellOn 3 Q' QB')
    (hD : IsPLCellOn 2 D J) (hPQ : P ∩ Q = D) (hDQ : D ⊆ QB)
    {f : N₁ → N₂} (hf : IsPLHomeomorphInto 3 f P) (hfim : f '' P = P')
    (himage : f '' D = P' ∩ Q') (hDQ' : P' ∩ Q' ⊆ QB') :
    ∃ F : N₁ → N₂, IsPLHomeomorphInto 3 F (P ∪ Q) ∧
      EqOn F f P ∧ F '' P = P' ∧ F '' Q = Q' := by
  have hDP : D ⊆ P := hPQ ▸ inter_subset_left
  have hfD := hf.mono_of_isPLCellOn hD hDP
  obtain ⟨g, hg, hgim, hgf⟩ := exists_isPLHomeomorphInto_extension_of_boundary_disk
    hQ hQ' hD hDQ hfD (himage ▸ hDQ')
  have hfg : EqOn f g (P ∩ Q) := hPQ ▸ hgf.symm
  have hmeet : f '' (P ∩ Q) = P' ∩ Q' := by rw [hPQ, himage]
  obtain ⟨F, hF, hFf, hFg, -⟩ := exists_isPLHomeomorphInto_union_of_closed_pieces
    hP.isCompact.isClosed hQ.isCompact.isClosed hP'.isCompact.isClosed hQ'.isCompact.isClosed
    hf hfim hg hgim hfg hmeet
  exact ⟨F, hF, hFf, hFf.image_eq.trans hfim, hFg.image_eq.trans hgim⟩
omit [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace E3 M₂] in
theorem isPLCellOn_union_of_inter_eq_disk
    {C₁ B₁ C₂ B₂ D J : Set M₁}
    (h₁ : IsPLCellOn 3 C₁ B₁) (h₂ : IsPLCellOn 3 C₂ B₂)
    (hD : IsPLCellOn 2 D J) (hmeet : C₁ ∩ C₂ = D)
    (hD₁ : D ⊆ B₁) (hD₂ : D ⊆ B₂) :
    IsPLCellOn 3 (C₁ ∪ C₂) (frontier (C₁ ∪ C₂)) := by
  obtain ⟨P, Q, -, -, hPQ, -, -, -, F, hF, hFP, hFQ, -⟩ :=
    exists_isPLHomeomorphInto_ball_pair_of_cell_pair h₁ h₂ hD hmeet hD₁ hD₂
  obtain ⟨r, hr⟩ := hPQ
  have hc := (isPLCellOn_id_of_isPLBall hr).image hF
  rw [image_union, hFP, hFQ] at hc
  exact hc.boundary_eq_frontier ▸ hc
end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLCellPairExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLCellPairComparison.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {M N : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
  [MetricSpace N] [ChartedSpace E3 N]

theorem exists_comparison_map_of_cell_pair
    {P PB Q QB D J : Set M} {P' PB' Q' QB' D' : Set N}
    (hP : IsPLCellOn 3 P PB) (hQ : IsPLCellOn 3 Q QB)
    (hP' : IsPLCellOn 3 P' PB') (hQ' : IsPLCellOn 3 Q' QB')
    (hD : IsPLCellOn 2 D J) (hPQ : P ∩ Q = D) (hP'Q' : P' ∩ Q' = D')
    (hDP : D ⊆ PB) (hDQ : D ⊆ QB) (hDP' : D' ⊆ PB') (hDQ' : D' ⊆ QB')
    {f g : M → N} (hf : IsPLHomeomorphInto 3 f P) (hfim : f '' P = P')
    (hg : IsPLHomeomorphInto 3 g Q) (hgim : g '' Q = Q')
    (hfD : f '' D = D') (hgD : g '' D = D') :
    ∃ (T₁ T₂ : M → N) (K : N → N),
      IsPLHomeomorphInto 3 T₁ (P ∪ Q) ∧ IsPLHomeomorphInto 3 T₂ (P ∪ Q) ∧
      T₁ '' P = P' ∧ T₁ '' Q = Q' ∧ T₂ '' P = P' ∧ T₂ '' Q = Q' ∧
      EqOn T₁ f P ∧ EqOn T₂ g Q ∧
      IsPLHomeomorphInto 3 K (P' ∪ Q') ∧ K '' (P' ∪ Q') = P' ∪ Q' ∧
      K '' P' = P' ∧ K '' Q' = Q' ∧
      (∀ x ∈ P ∪ Q, K (T₂ x) = T₁ x) ∧ EqOn (K ∘ g) f D := by
  have : Nonempty M := ⟨hP.nonempty.choose⟩
  obtain ⟨T₁, hT₁, hT₁f, hT₁P, hT₁Q⟩ :=
    exists_isPLHomeomorphInto_cell_pair_extension hP hQ hP' hQ' hD hPQ hDQ hf hfim
      (hfD.trans hP'Q'.symm) (by rw [hP'Q']; exact hDQ')
  obtain ⟨T₂, hT₂, hT₂g, hT₂Q, hT₂P⟩ :=
    exists_isPLHomeomorphInto_cell_pair_extension hQ hP hQ' hP' hD
      (by rw [inter_comm]; exact hPQ) hDP hg hgim
      (by rw [inter_comm, hP'Q']; exact hgD) (by rw [inter_comm, hP'Q']; exact hDP')
  rw [union_comm Q P] at hT₂
  have hT₁im : T₁ '' (P ∪ Q) = P' ∪ Q' := by rw [image_union, hT₁P, hT₁Q]
  have hT₂im : T₂ '' (P ∪ Q) = P' ∪ Q' := by rw [image_union, hT₂P, hT₂Q]
  let I := Function.invFunOn T₂ (P ∪ Q)
  have hI : IsPLHomeomorphInto 3 I (P' ∪ Q') := hT₂im ▸ hT₂.invFunOn
  have hIbij : BijOn I (P' ∪ Q') (P ∪ Q) := by
    rw [← hT₂im]
    exact hT₂.injOn.bijOn_image.invOn_invFunOn.symm.bijOn
      hT₂.injOn.bijOn_image.surjOn.mapsTo_invFunOn hT₂.injOn.bijOn_image.mapsTo
  let K := T₁ ∘ I
  have hK : IsPLHomeomorphInto 3 K (P' ∪ Q') :=
    hI.comp_of_image_eq (by rw [hIbij.image_eq]; exact hT₁)
  have hKim : K '' (P' ∪ Q') = P' ∪ Q' := by
    rw [image_comp, hIbij.image_eq, hT₁im]
  have hIP : I '' P' = P := by
    rw [← hT₂P, ← image_comp]
    have hEq : EqOn (I ∘ T₂) id P := fun x hx =>
      hT₂.injOn.leftInvOn_invFunOn (Or.inl hx)
    exact hEq.image_eq.trans (image_id P)
  have hIQ : I '' Q' = Q := by
    rw [← hT₂Q, ← image_comp]
    have hEq : EqOn (I ∘ T₂) id Q := fun x hx =>
      hT₂.injOn.leftInvOn_invFunOn (Or.inr hx)
    exact hEq.image_eq.trans (image_id Q)
  have hKP : K '' P' = P' := by rw [image_comp, hIP, hT₁P]
  have hKQ : K '' Q' = Q' := by rw [image_comp, hIQ, hT₁Q]
  have hKT (x : M) (hx : x ∈ P ∪ Q) : K (T₂ x) = T₁ x := by
    change T₁ (Function.invFunOn T₂ (P ∪ Q) (T₂ x)) = T₁ x
    rw [hT₂.injOn.leftInvOn_invFunOn hx]
  refine ⟨T₁, T₂, K, hT₁, hT₂, hT₁P, hT₁Q, hT₂P, hT₂Q,
    hT₁f, hT₂g, hK, hKim, hKP, hKQ, hKT, ?_⟩
  intro x hx
  have hxP := hDP.trans hP.boundary_subset hx
  have hxQ := hDQ.trans hQ.boundary_subset hx
  have hEq := hKT x (Or.inl hxP)
  rw [hT₂g hxQ, hT₁f hxP] at hEq
  exact hEq

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLCellPairComparison.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CellPairRelativeOrientation.lean ======
section


open Set Filter
open scoped Topology Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.LocalDegree

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem relative_parity_eq_of_open_restriction
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {A W : Set M} (hA : IsPreconnected A) (hW : IsOpen W) (hne : W.Nonempty) (hWA : W ⊆ A)
    (H T R F : OpenPartialHomeomorph M N) (c : OpenPartialHomeomorph N E3)
    (hAH : A ⊆ H.source) (hAT : A ⊆ T.source)
    (hHc : MapsTo H A c.source) (hTc : MapsTo T A c.source)
    (hWR : W ⊆ R.source) (hWF : W ⊆ F.source)
    (hHR : EqOn H R W) (hTF : EqOn T F W) {σ : ZMod 2}
    (hσ : ∀ x (hxR : x ∈ R.source) (hxF : x ∈ F.source)
      (hRc : R x ∈ c.source) (hFc : F x ∈ c.source),
      chartOrientationParity (R ≫ₕ c) (F ≫ₕ c) x ⟨hxR, hRc⟩ ⟨hxF, hFc⟩ = σ) :
    ∀ x (hx : x ∈ A), chartOrientationParity (H ≫ₕ c) (T ≫ₕ c) x
      ⟨hAH hx, hHc hx⟩ ⟨hAT hx, hTc hx⟩ = σ := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hRc : R x₀ ∈ c.source := (hHR hx₀) ▸ hHc (hWA hx₀)
  have hFc : F x₀ ∈ c.source := (hTF hx₀) ▸ hTc (hWA hx₀)
  have hHRg : (H ≫ₕ c) =ᶠ[𝓝 x₀] (R ≫ₕ c) := by
    filter_upwards [hW.mem_nhds hx₀] with y hy
    exact congrArg c (hHR hy)
  have hTFg : (T ≫ₕ c) =ᶠ[𝓝 x₀] (F ≫ₕ c) := by
    filter_upwards [hW.mem_nhds hx₀] with y hy
    exact congrArg c (hTF hy)
  have hg := chartOrientationParity_congr (H ≫ₕ c) (T ≫ₕ c) (R ≫ₕ c) (F ≫ₕ c) x₀
    ⟨hAH (hWA hx₀), hHc (hWA hx₀)⟩ ⟨hAT (hWA hx₀), hTc (hWA hx₀)⟩
    ⟨hWR hx₀, hRc⟩ ⟨hWF hx₀, hFc⟩ hHRg hTFg
  intro x hx
  exact (chartOrientationParity_eq_of_isPreconnected (H ≫ₕ c) (T ≫ₕ c) hA
    (fun _ hy => ⟨hAH hy, hHc hy⟩) (fun _ hy => ⟨hAT hy, hTc hy⟩) hx (hWA hx₀)).trans
      (hg.trans (hσ x₀ (hWR hx₀) (hWF hx₀) hRc hFc))

variable {M N : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
  [MetricSpace N] [ChartedSpace E3 N]

theorem exists_comparison_map_with_orientation_of_cell_pair
    {P PB Q QB D J : Set M} {P' PB' Q' QB' D' : Set N}
    (hP : IsPLCellOn 3 P PB) (hQ : IsPLCellOn 3 Q QB)
    (hP' : IsPLCellOn 3 P' PB') (hQ' : IsPLCellOn 3 Q' QB')
    (hD : IsPLCellOn 2 D J) (hPQ : P ∩ Q = D) (hP'Q' : P' ∩ Q' = D')
    (hDP : D ⊆ PB) (hDQ : D ⊆ QB) (hDP' : D' ⊆ PB') (hDQ' : D' ⊆ QB')
    {f g h : M → N} (hf : IsPLHomeomorphInto 3 f P) (hfim : f '' P = P')
    (hg : IsPLHomeomorphInto 3 g Q) (hgim : g '' Q = Q')
    (hfD : f '' D = D') (hgD : g '' D = D')
    (hh : ContinuousOn h (P ∪ Q)) (hhi : InjOn h (P ∪ Q))
    (HP FP HQ FQ : OpenPartialHomeomorph M N)
    (hHPs : HP.source = interior P) (hFPs : FP.source = interior P)
    (hHQs : HQ.source = interior Q) (hFQs : FQ.source = interior Q)
    (hHP : ∀ x, HP x = h x) (hFP : ∀ x, FP x = f x)
    (hHQ : ∀ x, HQ x = h x) (hFQ : ∀ x, FQ x = g x)
    (c : OpenPartialHomeomorph N E3) (hcH : h '' (P ∪ Q) ⊆ c.source)
    (hcT : P' ∪ Q' ⊆ c.source) {σP σQ : ZMod 2}
    (hσP : ∀ x (hxH : x ∈ HP.source) (hxF : x ∈ FP.source)
      (hxc : HP x ∈ c.source) (hxfc : FP x ∈ c.source),
      chartOrientationParity (HP ≫ₕ c) (FP ≫ₕ c) x ⟨hxH, hxc⟩ ⟨hxF, hxfc⟩ = σP)
    (hσQ : ∀ x (hxH : x ∈ HQ.source) (hxF : x ∈ FQ.source)
      (hxc : HQ x ∈ c.source) (hxfc : FQ x ∈ c.source),
      chartOrientationParity (HQ ≫ₕ c) (FQ ≫ₕ c) x ⟨hxH, hxc⟩ ⟨hxF, hxfc⟩ = σQ) :
    ∃ (K : N → N) (L : OpenPartialHomeomorph N N),
      IsPLHomeomorphInto 3 K (P' ∪ Q') ∧ K '' (P' ∪ Q') = P' ∪ Q' ∧
      K '' P' = P' ∧ K '' Q' = Q' ∧ EqOn (K ∘ g) f D ∧
      L.source = interior (P' ∪ Q') ∧ L.target = interior (P' ∪ Q') ∧
      (∀ y, L y = K y) ∧
      ∀ y (hy : y ∈ L.source) (hyc : y ∈ c.source) (hLyc : L y ∈ c.source),
        chartOrientationParity c (L ≫ₕ c) y hyc ⟨hy, hLyc⟩ = σP + σQ := by
  have : Nonempty M := ⟨hP.nonempty.choose⟩
  obtain ⟨T₁, T₂, K, hT₁, hT₂, hT₁P, hT₁Q, hT₂P, hT₂Q, hT₁f, hT₂g,
    hK, hKim, hKP, hKQ, hKT, hKgf⟩ := exists_comparison_map_of_cell_pair
      hP hQ hP' hQ' hD hPQ hP'Q' hDP hDQ hDP' hDQ' hf hfim hg hgim hfD hgD
  have hS := isPLCellOn_union_of_inter_eq_disk hP hQ hD hPQ hDP hDQ
  have hD' := hD.image (hf.mono_of_isPLCellOn hD (hDP.trans hP.boundary_subset))
  rw [hfD] at hD'
  have hS' := isPLCellOn_union_of_inter_eq_disk hP' hQ' hD' hP'Q' hDP' hDQ'
  have hT₁im : T₁ '' (P ∪ Q) = P' ∪ Q' := by rw [image_union, hT₁P, hT₁Q]
  have hT₂im : T₂ '' (P ∪ Q) = P' ∪ Q' := by rw [image_union, hT₂P, hT₂Q]
  obtain ⟨H, hHs, -, hH⟩ := exists_openPartialHomeomorph_of_continuousOn_injOn
    (E := E3) isOpen_interior (hh.mono interior_subset) (hhi.mono interior_subset)
  obtain ⟨T₁o, hT₁s, hT₁t, hT₁v⟩ := hS.exists_openPartialHomeomorph_of_map hT₁
  obtain ⟨T₂o, hT₂s, hT₂t, hT₂v⟩ := hS.exists_openPartialHomeomorph_of_map hT₂
  obtain ⟨L, hLs, hLt, hL⟩ := hS'.exists_openPartialHomeomorph_of_map hK
  rw [hT₁im] at hT₁t
  rw [hT₂im] at hT₂t
  rw [hKim] at hLt
  have hAH : interior (P ∪ Q) ⊆ H.source := hHs ▸ Subset.rfl
  have hAT₁ : interior (P ∪ Q) ⊆ T₁o.source := hT₁s ▸ Subset.rfl
  have hAT₂ : interior (P ∪ Q) ⊆ T₂o.source := hT₂s ▸ Subset.rfl
  have hHc : MapsTo H (interior (P ∪ Q)) c.source := by
    intro x hx
    rw [hH]
    exact hcH ⟨x, interior_subset hx, rfl⟩
  have hT₁c : MapsTo T₁o (interior (P ∪ Q)) c.source := by
    intro x hx
    exact hcT (interior_subset (hT₁t ▸ T₁o.map_source (hAT₁ hx)))
  have hT₂c : MapsTo T₂o (interior (P ∪ Q)) c.source := by
    intro x hx
    exact hcT (interior_subset (hT₂t ▸ T₂o.map_source (hAT₂ hx)))
  have hPsign := relative_parity_eq_of_open_restriction hS.isConnected_interior.isPreconnected
    isOpen_interior hP.isConnected_interior.nonempty (interior_mono subset_union_left)
    H T₁o HP FP c hAH hAT₁ hHc hT₁c (hHPs ▸ Subset.rfl) (hFPs ▸ Subset.rfl)
    (fun x _ => (hH x).trans (hHP x).symm)
    (fun x hx => (hT₁v x).trans ((hT₁f (interior_subset hx)).trans (hFP x).symm)) hσP
  have hQsign := relative_parity_eq_of_open_restriction hS.isConnected_interior.isPreconnected
    isOpen_interior hQ.isConnected_interior.nonempty (interior_mono subset_union_right)
    H T₂o HQ FQ c hAH hAT₂ hHc hT₂c (hHQs ▸ Subset.rfl) (hFQs ▸ Subset.rfl)
    (fun x _ => (hH x).trans (hHQ x).symm)
    (fun x hx => (hT₂v x).trans ((hT₂g (interior_subset hx)).trans (hFQ x).symm)) hσQ
  obtain ⟨x, hx⟩ := hS.isConnected_interior.nonempty
  have hxL : T₂o x ∈ L.source := hLs ▸ (hT₂t ▸ T₂o.map_source (hAT₂ hx))
  have hcomp : (L ∘ T₂o) =ᶠ[𝓝 x] T₁o := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    change L (T₂o y) = T₁o y
    rw [hT₂v, hL, hT₁v]
    exact hKT y (interior_subset hy)
  have hcmp := chartOrientationParity_comparison H T₁o T₂o L c x
    (hAH hx) (hAT₁ hx) (hAT₂ hx) hxL (hHc hx) (hT₁c hx) (hT₂c hx) hcomp
  rw [hPsign x hx, hQsign x hx] at hcmp
  have hAL : interior (P' ∪ Q') ⊆ L.source := hLs ▸ Subset.rfl
  have hAc : interior (P' ∪ Q') ⊆ c.source := interior_subset.trans hcT
  have hALc : MapsTo L (interior (P' ∪ Q')) c.source := fun _ hy =>
    hcT (interior_subset (hLt ▸ L.map_source (hAL hy)))
  refine ⟨K, L, hK, hKim, hKP, hKQ, hKgf, hLs, hLt, hL, ?_⟩
  intro y hy hyc hLyc
  have hy' : y ∈ interior (P' ∪ Q') := hLs ▸ hy
  have hx' : T₂o x ∈ interior (P' ∪ Q') := hLs ▸ hxL
  exact (chartOrientationParity_eq_of_isPreconnected c (L ≫ₕ c)
    hS'.isConnected_interior.isPreconnected hAc (fun _ ht => ⟨hAL ht, hALc ht⟩)
    hy' hx').trans hcmp

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CellPairRelativeOrientation.lean ======
