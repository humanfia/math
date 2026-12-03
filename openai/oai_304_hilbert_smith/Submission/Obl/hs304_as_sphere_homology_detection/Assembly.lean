module

public import Mathlib
public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
public import Submission.Obl.hs304_as_sphere_homology_detection.ASEval
import all Submission.Obl.hs304_as_sphere_homology_detection.Sphere
import all Submission.Obl.hs304_as_sphere_homology_detection.ASEval
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris

namespace Submission.Obl.hs304_as_sphere_homology_detection

open Mathoverflow1973

noncomputable section

/-- The native singular-set indices and the barycentric-coordinate simplices
generate the same small-chain module. -/
public theorem smallChains_eq_native_span {X : Type} [TopologicalSpace X]
    (U : X → Set X) (n : ℕ) :
    smallChains U n = Submodule.span ℤ
      ((fun t : (TopCat.toSSet.obj (TopCat.of X)).obj
          (Opposite.op (SimplexCategory.mk n)) =>
        (@SSet.ιChainComplex (ModuleCat.{0} ℤ) inferInstance inferInstance inferInstance
          (TopCat.toSSet.obj (TopCat.of X)) (ModuleCat.of ℤ ℤ) n t) 1) ''
        {t | ∃ x : X, Set.range (((TopCat.of X).toSSetObjEquiv
          (Opposite.op (SimplexCategory.mk n))) t) ⊆ U x}) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨σ, ⟨x, hσ⟩, rfl⟩
    apply Submodule.subset_span
    refine ⟨FirstHurewicz.simplexIndex X n σ, ⟨x, ?_⟩, rfl⟩
    rintro _ ⟨t, rfl⟩
    change σ (FirstHurewicz.toSimplex n t) ∈ U x
    exact hσ ⟨_, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨s, ⟨x, hs⟩, rfl⟩
    change ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
      (R := ModuleCat.of ℤ ℤ) s) 1 ∈ smallChains U n
    let σ := (FirstHurewicz.simplexIndexEquiv X n).symm s
    have hσ : Set.range σ ⊆ U x := by
      rintro _ ⟨t, rfl⟩
      exact hs ⟨FirstHurewicz.ofSimplex n t, rfl⟩
    have hw : FirstHurewicz.simplexChain X n σ ∈ smallChains U n :=
      Submodule.subset_span ⟨σ, ⟨x, hσ⟩, rfl⟩
    simpa only [FirstHurewicz.simplexChain, FirstHurewicz.simplexIndex, σ,
      Equiv.apply_symm_apply] using hw

private theorem asEval_sub (n : ℕ) {X : Type} [TopologicalSpace X]
    (f h : (Fin (n + 1) → X) → ℚ) :
    asEval n (f - h) = asEval n f - asEval n h := by
  apply FirstHurewicz.chainMap_ext X n
  intro σ
  simp only [LinearMap.sub_apply, asEval_simplex, Pi.sub_apply]

/-- The remaining two chain principles assemble the already proved sphere cocycle. -/
public theorem detection_of_chain_principles
    (rationalization : ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
      (d : ℕ) (g : C(X, Y)),
      (∀ z : FirstHurewicz.Chains X d,
        ((FirstHurewicz.singularComplex X).d d (d - 1)).hom z = 0 →
        ∃ b : FirstHurewicz.Chains Y (d + 1),
          ((FirstHurewicz.singularComplex Y).d (d + 1) d).hom b =
            ((((AlgebraicTopology.singularChainComplexFunctor.{0, 0, 1} (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom g)).f d).hom z) →
      ((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) d).obj
        (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom g) = 0)
    (small_representatives : ∀ (X : Type) [TopologicalSpace X] (U : X → Set X),
      (∀ x, IsOpen (U x)) → (∀ x, x ∈ U x) →
      ∀ (d : ℕ) (z : FirstHurewicz.Chains X d),
        ((FirstHurewicz.singularComplex X).d d (d - 1)).hom z = 0 →
        ∃ w : FirstHurewicz.Chains X d, w ∈ smallChains U d ∧
          ∃ b : FirstHurewicz.Chains X (d + 1),
            ((FirstHurewicz.singularComplex X).d (d + 1) d).hom b = z - w) :
    ∀ (d : ℕ), 1 ≤ d →
      ∃ c : (Fin (d + 1) → ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) → ℚ,
        (∀ x : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1),
          ∃ U : Set (↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)),
            IsOpen U ∧ x ∈ U ∧
            ∀ v : Fin (d + 2) → ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1),
              (∀ i, v i ∈ U) →
              (∑ i : Fin (d + 2), (-1 : ℚ) ^ i.val * c (v ∘ i.succAbove)) = 0) ∧
        ∀ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)),
          Set.Finite K.faces →
          ∀ g : C(↥K.space, ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)),
            (∃ u : (Fin d → ↥K.space) → ℚ,
              ∀ x : ↥K.space, ∃ U : Set ↥K.space, IsOpen U ∧ x ∈ U ∧
                ∀ v : Fin (d + 1) → ↥K.space, (∀ i, v i ∈ U) →
                  c (g ∘ v) -
                    (∑ i : Fin (d + 1), (-1 : ℚ) ^ i.val * u (v ∘ i.succAbove)) = 0) →
            ((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) d).obj
              (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom g) = 0 := by
  classical
  intro d hd
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨c, hc, hdetect⟩ := sphere_cocycle n
  refine ⟨c, hc, ?_⟩
  intro N K hK g hexact
  obtain ⟨u, hu⟩ := hexact
  choose W hW hxW heq using hu
  let U : ↥K.space → Set ↥K.space := fun x => W x ∩ g ⁻¹' Metric.ball (g x) 1
  have hUopen : ∀ x, IsOpen (U x) :=
    fun x => (hW x).inter (Metric.isOpen_ball.preimage g.continuous)
  have hxU : ∀ x, x ∈ U x :=
    fun x => ⟨hxW x, Metric.mem_ball_self (by norm_num)⟩
  apply rationalization ↥K.space (StandardSphere n) (n + 1) g
  intro z hz
  obtain ⟨w, hwsmall, b, hb⟩ := small_representatives ↥K.space U hUopen hxU (n + 1) z hz
  have hz' : ((FirstHurewicz.singularComplex ↥K.space).d (n + 1) n).hom z = 0 := by
    have hn : n + 1 - 1 = n := by omega
    rw [hn] at hz
    exact hz
  have hwcycle : ((FirstHurewicz.singularComplex ↥K.space).d (n + 1) n).hom w = 0 := by
    have hbb : ((FirstHurewicz.singularComplex ↥K.space).d (n + 1) n).hom
        (((FirstHurewicz.singularComplex ↥K.space).d (n + 2) (n + 1)).hom b) = 0 :=
      congrArg (fun f => ModuleCat.Hom.hom f b)
        ((FirstHurewicz.singularComplex ↥K.space).d_comp_d (n + 2) (n + 1) n)
    rw [hb, map_sub, hz', zero_sub, neg_eq_zero] at hbb
    exact hbb
  have heval : asEval (n + 1) (fun v => c (g ∘ v)) w = 0 := by
    have hlocal := asEval_eq_zero_of_mem_smallChains U (n + 1)
      ((fun v => c (g ∘ v)) - asCoboundary u)
      (fun x v hv => heq x v (fun i => (hv i).1)) w hwsmall
    rw [asEval_sub] at hlocal
    rw [LinearMap.sub_apply, asEval_coboundary, hwcycle, map_zero, sub_zero] at hlocal
    exact hlocal
  have hmapsmall : FirstHurewicz.inducedChain g (n + 1) w ∈
      sphereSmallChains n (n + 1) := by
    apply singularChainMap_mem_smallChains g U (fun x => Metric.ball x 1) ?_ (n + 1) w hwsmall
    intro x
    exact ⟨g x, by rintro _ ⟨y, hy, rfl⟩; exact hy.2⟩
  have hmapcycle : ((chainComplex (StandardSphere n)).d (n + 1) n).hom
      (FirstHurewicz.inducedChain g (n + 1) w) = 0 := by
    rw [← FirstHurewicz.inducedChain_boundary, hwcycle, map_zero]
  have hmapval : vertexEval (n + 1) c (FirstHurewicz.inducedChain g (n + 1) w) = 0 := by
    exact (asEval_comp (n + 1) g c w).symm.trans heval
  obtain ⟨a, ha⟩ := hdetect _ hmapcycle hmapsmall hmapval
  refine ⟨a + FirstHurewicz.inducedChain g (n + 2) b, ?_⟩
  rw [map_add, ← FirstHurewicz.inducedChain_boundary, ha, hb, map_sub]
  abel

end

end Submission.Obl.hs304_as_sphere_homology_detection
