module

public import Submission.Obl.Piccirillo__normalSectionOfZeroFraming.MayerVietoris
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.HomologyTheory.FirstHurewicz1

/-! The logarithmic increment of a nonvanishing complex path descends to
singular homology. On a triangle, one logarithm computes all three increments. -/

open Set Function Topology
open scoped ContinuousMap
open Mathoverflow1973 Mathoverflow1973.FirstHurewicz Mathoverflow1973.SingularMayerVietoris

public noncomputable section
namespace Submission.Obl.Piccirillo__normalSectionOfZeroFraming

private theorem log_on_simplex {n : ℕ} (σ : C(Simplex n, Punct ℂ)) :
    ∃ F : C(Simplex n, ℂ), ∀ x, (F x).exp = (σ x).val := by
  let a : Simplex n := SimplexSet.vertex (S := ℝ) 0
  let hconv := SimplexSet.convex ℝ (Fin (n+1))
  let _ : ContractibleSpace (Simplex n) := hconv.contractibleSpace ⟨a.val, a.property⟩
  let _ : LocallyPathConnectedSpace (Simplex n) := hconv.locallyPathConnectedSpace
  obtain ⟨F, ⟨_, hF⟩, _⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts σ a
    (σ a).val.log (Subtype.ext (Complex.exp_log (σ a).property))
  exact ⟨F, fun x => congrArg Subtype.val (congrFun hF x)⟩

private def edgeIncrement (σ : C(Simplex 1, Punct ℂ)) : ℂ :=
  let F := (log_on_simplex σ).choose
  F (SimplexSet.vertex (S := ℝ) 1) - F (SimplexSet.vertex (S := ℝ) 0)

private theorem edgeIncrement_eq (σ : C(Simplex 1, Punct ℂ)) (L : C(Simplex 1, ℂ))
    (hL : ∀ s, (L s).exp = (σ s).val) :
    edgeIncrement σ = L (SimplexSet.vertex (S := ℝ) 1) - L (SimplexSet.vertex (S := ℝ) 0) := by
  let F := (log_on_simplex σ).choose
  have hF := (log_on_simplex σ).choose_spec
  let _ : PreconnectedSpace (Simplex 1) := isPreconnected_iff_preconnectedSpace.mp (SimplexSet.convex ℝ (Fin 2)).isPreconnected
  have h := Complex.isCoveringMap_exp.const_of_comp (F.continuous.sub L.continuous)
    (fun a b => Subtype.ext (by
      change (F a - L a).exp = (F b - L b).exp
      simp only [Complex.exp_sub, show ∀ a, (F a).exp = (σ a).val from hF, hL,
        div_self (σ _).property]))
    (SimplexSet.vertex (S := ℝ) 1) (SimplexSet.vertex (S := ℝ) 0)
  change F _ - F _ = _
  change F _ - L _ = F _ - L _ at h
  linear_combination h

private def logCochain : Chains (Punct ℂ) 1 →ₗ[ℤ] ℂ :=
  chainLift _ 1 edgeIncrement

private theorem logCochain_boundary (c : Chains (Punct ℂ) 2) :
    logCochain (boundaryTwo _ c) = 0 := by
  suffices H : logCochain.comp (boundaryTwo _) = 0 from LinearMap.congr_fun H c
  apply chainMap_ext _ 2
  intro σ
  obtain ⟨L,hL⟩ := log_on_simplex σ
  have face (i : Fin 3) (j : Fin 2) :
      simplexFace 1 i (SimplexSet.vertex (S := ℝ) j) = SimplexSet.vertex (S := ℝ) (i.succAbove j) := by
    rw [simplexFace_apply, SimplexSet.map_vertex]
  have h (i : Fin 3) := edgeIncrement_eq (σ.comp (simplexFace 1 i)) (L.comp (simplexFace 1 i))
    (fun s => hL _)
  simp only [ContinuousMap.comp_apply, face] at h
  simp only [LinearMap.comp_apply, boundaryTwo_simplex, map_add, map_sub, logCochain,
    chainLift_simplex, LinearMap.zero_apply, h]
  change (L (SimplexSet.vertex (S := ℝ) 2) - L (SimplexSet.vertex (S := ℝ) 1)) -
      (L (SimplexSet.vertex (S := ℝ) 2) - L (SimplexSet.vertex (S := ℝ) 0)) +
      (L (SimplexSet.vertex (S := ℝ) 1) - L (SimplexSet.vertex (S := ℝ) 0)) = 0
  abel

private theorem increment_path {X : Type} [TopologicalSpace X] (f : C(X, Punct ℂ))
    {x y : X} (p : Path x y) (L : C(unitInterval, ℂ)) (hL : ∀ t, (L t).exp = (f (p t)).val) :
    logCochain (inducedChain f 1 (pathChain p)) = L 1 - L 0 := by
  rw [pathChain, inducedChain_simplex, logCochain, chainLift_simplex]
  let h : C(Simplex 1, unitInterval) := ⟨SimplexSet.homeomorphUnitInterval, SimplexSet.homeomorphUnitInterval.continuous⟩
  have H := edgeIncrement_eq (f.comp (pathSimplex p)) (L.comp h) (fun s => hL (h s))
  exact H

/-- A map to the punctured plane whose first homology map vanishes admits a logarithm. -/
theorem logarithm_of_homology_zero {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (f : C(X, Punct ℂ)) (hf : singularHomologyMap f 1 = 0) :
    ∃ L : C(X, ℂ), ∀ x, (L x).exp = (f x).val := by
  let a : X := Classical.choice inferInstance
  let l := (f a).val.log
  let π (z : ℂ) : Punct ℂ := ⟨z.exp, z.exp_ne_zero⟩
  have hπ : IsCoveringMap π := Complex.isCoveringMap_exp
  have ha : π l = f a := Subtype.ext (Complex.exp_log (f a).property)
  suffices ex : ∃! F : C(X, ℂ), F a = l ∧ π ∘ F = f by
    obtain ⟨F, ⟨_, hF⟩, _⟩ := ex
    exact ⟨F, fun x => congrArg Subtype.val (congrFun hF x)⟩
  apply hπ.isLocalHomeomorph.existsUnique_continuousMap_lifts f a l ha
  · intro γ hγ
    obtain ⟨L, hL, h0⟩ := hπ.exists_path_lifts (f.comp γ) l (by simpa [hγ] using ha.symm)
    exact ⟨L, h0, hL⟩
  intro γ γ' L L' hγ hγ' h0 h0' hL hL' h1
  let p : Path a (γ 1) := ⟨γ, hγ, rfl⟩
  let q : Path a (γ 1) := ⟨γ', hγ', h1.symm⟩
  let c := mkCycle1 X (pathChain p - pathChain q) (by simp [boundaryOne_pathChain])
  let A := homologyDescOfChain _ logCochain logCochain_boundary
  have hc : inducedHomology f (cycleClass X c) = 0 := LinearMap.congr_fun hf _
  have h := congrArg A hc
  rw [map_zero, inducedHomology_cycleClass] at h
  change homologyDescOfChain _ _ _ _ = _ at h
  rw [homologyDescOfChain_cycleClass, inducedCycles_val] at h
  change logCochain (inducedChain f 1 (pathChain p - pathChain q)) = 0 at h
  rw [map_sub, map_sub, increment_path f p L (fun t => congrArg Subtype.val (congrFun hL t)),
    increment_path f q L' (fun t => congrArg Subtype.val (congrFun hL' t)), h0, h0'] at h
  exact sub_left_inj.mp (sub_eq_zero.mp h)

end Submission.Obl.Piccirillo__normalSectionOfZeroFraming
