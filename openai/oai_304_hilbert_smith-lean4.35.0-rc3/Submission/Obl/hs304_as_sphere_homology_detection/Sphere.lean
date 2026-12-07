module

public import Mathlib
import Submission.Seed.HSPort.hs_newman.Degree
import all Submission.Obl.hs304_as_sphere_homology_detection.Affine
import all Submission.Obl.hs304_as_sphere_homology_detection.Singular
import all Submission.Obl.hs304_as_sphere_homology_detection.Cocycles
import all Submission.Obl.hs304_as_sphere_homology_detection.Straightening
import all Submission.Obl.hs304_as_sphere_homology_detection.Carrier
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1

namespace Submission.Obl.hs304_as_sphere_homology_detection

open Set Mathoverflow1973
open SingularMayerVietoris

noncomputable section

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin (n + 2))
abbrev StandardSphere (n : ℕ) := Metric.sphere (0 : Ambient n) 1

def cap (n : ℕ) (x : StandardSphere n) : Set (StandardSphere n) := Metric.ball x 1

def sphereSmallChains (n k : ℕ) : Submodule ℤ (Chains (StandardSphere n) k) :=
  Submodule.span ℤ (chainSimplex (StandardSphere n) k ''
    {σ : C(Simplex k, StandardSphere n) | ∃ x, range σ ⊆ cap n x})

theorem cap_simplex_safe {n k : ℕ} (σ : C(Simplex k, StandardSphere n))
    (x : StandardSphere n) (hσ : range σ ⊆ cap n x) :
    simplexSafe (sphereInclusion.comp σ) := by
  apply safe_of_ball (sphereInclusion x)
  intro t
  have hx : ‖(x : Ambient n)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using x.property
  change dist (σ t : Ambient n) (x : Ambient n) < ‖(x : Ambient n)‖
  rw [hx]
  exact hσ (mem_range_self t)

theorem sphereSmallChains_good (n k : ℕ) (w : Chains (StandardSphere n) k)
    (hw : w ∈ sphereSmallChains n k) :
    mapChain sphereInclusion k w ∈ goodChains k := by
  have h : sphereSmallChains n k ≤
      (goodChains k).comap (mapChain (sphereInclusion (E := Ambient n)) k) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, ⟨x, hσ⟩, rfl⟩
    change mapChain sphereInclusion k (chainSimplex (StandardSphere n) k σ) ∈ goodChains k
    rw [mapChain, chainSimplex, FirstHurewicz.inducedChain_simplex]
    exact simplex_mem_good _ (cap_simplex_safe σ x hσ)
  exact h hw

theorem exists_punctured_orientation (n : ℕ) :
    ∃ F : Chains (Punctured (Ambient n)) (n + 1) →ₗ[ℤ] ℚ,
      (∀ b : Chains (Punctured (Ambient n)) (n + 2),
        F (boundary (Punctured (Ambient n)) (n + 1) b) = 0) ∧
      ∀ z : ModuleHomology.Cycle (chainComplex (StandardSphere n)) (n + 1),
        F (mapChain sphereInclusion (n + 1) z.val) =
          (Submission.Seed.HSPort.hs_newman.sphereHomologyCoordinate n
            (ModuleHomology.cycleClass (chainComplex (StandardSphere n)) (n + 1) z) : ℚ) := by
  let φ : SingularHomology (StandardSphere n) (n + 1) →ₗ[ℤ] ℚ :=
    (Int.castAddHom ℚ).toIntLinearMap.comp
      (Submission.Seed.HSPort.hs_newman.sphereHomologyCoordinate n).toLinearMap
  obtain ⟨F, hF, hbound⟩ := exists_cocycle_extension (chainComplex (Punctured (Ambient n)))
    (n + 1) (φ.comp (singularHomologyMap radial (n + 1)))
  refine ⟨F, hbound, ?_⟩
  intro z
  have he := hF (ModuleHomology.mapCycles
    (FirstHurewicz.singularChainMap sphereInclusion) (n + 1) z)
  rw [ModuleHomology.mapCycles_val, ← ModuleHomology.homologyMap_cycleClass] at he
  change F (mapChain sphereInclusion (n + 1) z.val) =
    φ (singularHomologyMap radial (n + 1)
      (singularHomologyMap sphereInclusion (n + 1)
        (ModuleHomology.cycleClass (chainComplex (StandardSphere n)) (n + 1) z))) at he
  have hcomp : (radial (E := Ambient n)).comp sphereInclusion =
      ContinuousMap.id (StandardSphere n) := by
    apply ContinuousMap.ext
    intro x
    exact radial_sphereInclusion x
  have hmaps := PeriodTorusHigherHomology.singularHomologyMap_comp
    (sphereInclusion (E := Ambient n)) radial (n + 1)
  rw [hcomp, PeriodTorusHigherHomology.singularHomologyMap_id] at hmaps
  have hpoint := LinearMap.congr_fun hmaps
    (ModuleHomology.cycleClass (chainComplex (StandardSphere n)) (n + 1) z)
  change ModuleHomology.cycleClass (chainComplex (StandardSphere n)) (n + 1) z =
    singularHomologyMap radial (n + 1) (singularHomologyMap sphereInclusion (n + 1)
      (ModuleHomology.cycleClass (chainComplex (StandardSphere n)) (n + 1) z)) at hpoint
  rw [← hpoint] at he
  exact he

theorem sphere_vertexEval_straightening (n k : ℕ)
    (F : Chains (Punctured (Ambient n)) k →ₗ[ℤ] ℚ)
    (w : Chains (StandardSphere n) k) (hw : w ∈ sphereSmallChains n k) :
    vertexEval k (fun v => vertexCochain k F (sphereInclusion ∘ v)) w =
      F (straighten k (mapChain sphereInclusion k w)) := by
  let L : Chains (StandardSphere n) k →ₗ[ℤ] ℚ :=
    vertexEval k (fun v => vertexCochain k F (sphereInclusion ∘ v)) -
      F.comp ((straighten k).comp (mapChain sphereInclusion k))
  have h : sphereSmallChains n k ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, ⟨x, hσ⟩, rfl⟩
    change vertexEval k (fun v => vertexCochain k F (sphereInclusion ∘ v))
        (chainSimplex (StandardSphere n) k σ) -
      F (straighten k (mapChain sphereInclusion k (chainSimplex (StandardSphere n) k σ))) = 0
    rw [sub_eq_zero, vertexEval_simplex, mapChain, chainSimplex,
      FirstHurewicz.inducedChain_simplex, straighten_simplex,
      straightSimplex_of_safe _ (cap_simplex_safe σ x hσ)]
    have hv : Safe (fun i => (sphereInclusion (σ (vertex k i)) : Ambient n)) := by
      exact Safe.comp (show Safe (fun t => ((sphereInclusion.comp σ) t : Ambient n)) from
        cap_simplex_safe σ x hσ) (vertex k)
    exact vertexCochain_of_safe k F _ hv
  exact sub_eq_zero.mp (h hw)

/-- A local rational orientation cocycle detects small integral cycles. -/
theorem sphere_cocycle (n : ℕ) :
    ∃ c : (Fin (n + 2) → StandardSphere n) → ℚ,
      LocallyZero (coboundary (n + 2) c) ∧
      ∀ w : Chains (StandardSphere n) (n + 1),
        ((chainComplex (StandardSphere n)).d (n + 1) n).hom w = 0 →
        w ∈ sphereSmallChains n (n + 1) → vertexEval (n + 1) c w = 0 →
        ∃ b : Chains (StandardSphere n) (n + 2), boundary (StandardSphere n) (n + 1) b = w := by
  obtain ⟨F, hbound, horient⟩ := exists_punctured_orientation n
  let c : (Fin (n + 2) → StandardSphere n) → ℚ :=
    fun v => vertexCochain (n + 1) F (sphereInclusion ∘ v)
  refine ⟨c, ?_, ?_⟩
  · have hlocal := vertexCochain_cocycle (n + 1) F hbound
    intro x
    obtain ⟨U, hU, hx, hz⟩ := hlocal (sphereInclusion x)
    refine ⟨sphereInclusion ⁻¹' U, hU.preimage sphereInclusion.continuous, hx, ?_⟩
    intro v hv
    exact hz (sphereInclusion ∘ v) hv
  · intro w hcycle hsmall heval
    let z := ModuleHomology.mkCycle (chainComplex (StandardSphere n)) (n + 1) w hcycle
    have hmapcycle : ((chainComplex (Punctured (Ambient n))).d (n + 1) n).hom
        (mapChain sphereInclusion (n + 1) w) = 0 := by
      rw [mapChain, ← FirstHurewicz.inducedChain_boundary, hcycle, map_zero]
    have hstraight := cocycle_straightening (n + 1) F hbound
      (mapChain sphereInclusion (n + 1) w) (sphereSmallChains_good n (n + 1) w hsmall) hmapcycle
    have hcompare := sphere_vertexEval_straightening n (n + 1) F w hsmall
    have hzero : F (mapChain sphereInclusion (n + 1) w) = 0 :=
      hstraight.trans (hcompare.symm.trans heval)
    have hcoord : Submission.Seed.HSPort.hs_newman.sphereHomologyCoordinate n
        (ModuleHomology.cycleClass (chainComplex (StandardSphere n)) (n + 1) z) = 0 := by
      apply Int.cast_injective (α := ℚ)
      exact (horient z).symm.trans hzero
    have hclass : ModuleHomology.cycleClass (chainComplex (StandardSphere n)) (n + 1) z = 0 := by
      apply (Submission.Seed.HSPort.hs_newman.sphereHomologyCoordinate n).injective
      simpa only [map_zero] using hcoord
    exact (ModuleHomology.cycleClass_eq_zero_iff (chainComplex (StandardSphere n)) (n + 1) z).mp
      hclass

end

end Submission.Obl.hs304_as_sphere_homology_detection
