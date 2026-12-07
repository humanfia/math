import Submission.P2M.Context_413eb49ec4844754a6c26edcb6e490ec
import Submission.Theorems.Thm_Geometry_Equichordal_boundary_germ_eq_strong_leaf
import Submission.Theorems.Thm_Geometry_Equichordal_exists_symmetric_fixed_line_fibre
import Submission.Theorems.Thm_Geometry_Equichordal_boundary_eventually_pi_eq
import Submission.Theorems.Thm_Geometry_Equichordal_exists_circle_local_param
import Submission.Theorems.Thm_Geometry_Equichordal_map_nhds_eq_of_continuous_locally_injective_real
                                                                     
                                                                          
                                                                  
                                                                  
                                                                                         

open LeanEval.Geometry.Equichordal
open Geometry.Equichordal
open Topology Filter Metric Set

private def xCoord (p : Plane) : ℝ := p 0
private def yCoord (p : Plane) : ℝ := p 1

private theorem realifyPoint_complexifyPoint (p : Plane) :
    realifyPoint (complexifyPoint p) = p := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i <;> simp [realifyPoint, complexifyPoint]

private noncomputable def complexifyPointCLM : Plane →L[ℝ] AffinePoint :=
  (Complex.ofRealCLM.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap)).prod
    (Complex.ofRealCLM.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap))

private theorem complexifyPointCLM_apply (p : Plane) :
    complexifyPointCLM p = complexifyPoint p := by
  ext <;> simp [complexifyPointCLM, complexifyPoint]

private structure BoundaryCircleParam (C : Set Plane) (p : Plane) where
  q : ℝ → Plane
  continuous : Continuous q
  center : q 0 = p
  map_nhds : Filter.map q (𝓝 0) = 𝓝[C] p
  locally_injective : ∃ U ∈ 𝓝 (0 : ℝ), Set.InjOn q U

private theorem boundary_circle_param (C : Set Plane) (p : Plane)
    (hp : p ∈ C) (hcircle : Nonempty (C ≃ₜ Circle)) :
    Nonempty (BoundaryCircleParam C p) := by
  obtain ⟨q, hc, h0, hm, hi⟩ := exists_circle_local_param C p hp hcircle
  exact ⟨⟨q, hc, h0, hm, hi⟩⟩

theorem _root_.P2M_Sol_d167ed9b8d7f444eab325e8444ce1208.solution
    (D : FixedLineHornData) (R : HornRetraction D)
    (C : Set Plane) (hclosed : IsClosed C)
    (hcircle : Nonempty (C ≃ₜ Circle))
    (p : Plane) (x : ℂ) (hp : p ∈ C)
    (hpaxis : complexifyPoint p = (x,0))
    (hxreal : x.im = 0) (hxinner : x.re ∈ D.inner)
    (hrealInvariant : ∀ q ∈ C, complexifyPoint q ∈ R.horn →
      ∃ q' ∈ C, D.T (complexifyPoint q) = complexifyPoint q' ∧
        complexifyPoint q' ∈ R.horn)
    (haxisUnique : C ∩ complexifyPoint ⁻¹'
      (R.horn ∩ ({z | z.2 = 0} : Set AffinePoint)) = {p}) :
    ∃ A : FixedLineFibreData D R x,
      StrongBoundaryGermAt D R C p x ∧
      ∀ᶠ t : ℝ in 𝓝 0, realifyPoint (A.Γ (t : ℂ)) ∈ C := by
  obtain ⟨A, hAReflection⟩ := exists_symmetric_fixed_line_fibre D R x hxreal hxinner
  let Q : BoundaryCircleParam C p :=
    Classical.choice (boundary_circle_param C p hp hcircle)
  let yCLM : Plane →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  have hyCLM (q : Plane) : yCLM q = yCoord q := by
    simp [yCLM, yCoord]
  let η : ℝ → ℝ := fun s ↦ yCoord (Q.q s)
  have hηCont : Continuous η := by
    have heq : (yCLM : Plane → ℝ) = yCoord := funext hyCLM
    change Continuous (yCoord ∘ Q.q)
    rw [← heq]
    exact yCLM.continuous.comp Q.continuous
  have hQComplexTendsto : Tendsto (fun s ↦ complexifyPoint (Q.q s))
      (nhds 0) (nhds (x, 0)) := by
    have hcomp : Continuous (fun s ↦ complexifyPoint (Q.q s)) := by
      have heq : (complexifyPointCLM : Plane → AffinePoint) =
          complexifyPoint := funext complexifyPointCLM_apply
      rw [← heq]
      exact complexifyPointCLM.continuous.comp Q.continuous
    have ht : Tendsto (fun s ↦ complexifyPoint (Q.q s))
        (nhds (0 : ℝ)) (nhds (complexifyPoint (Q.q 0))) :=
      hcomp.continuousAt
    simpa only [Q.center, hpaxis] using ht
  have hpi := boundary_eventually_pi_eq D R C hclosed p x hpaxis
    hxreal hxinner hrealInvariant haxisUnique
  rw [← Q.map_nhds, Filter.eventually_map] at hpi
  have hlocal := hQComplexTendsto.eventually A.local_inverse
  have hΓηQ : ∀ᶠ s in nhds (0 : ℝ),
      A.Γ (η s : ℂ) = complexifyPoint (Q.q s) := by
    filter_upwards [hpi, hlocal] with s hs hloc
    apply hloc.mp
    simpa using congrArg Prod.fst hs
  have hη0 : η 0 = 0 := by
    have hy : (yCoord p : ℂ) = 0 := congrArg Prod.snd hpaxis
    have hyr : yCoord p = 0 := Complex.ofReal_injective hy
    simp [η, Q.center, hyr]
  have hηLocalInjective : ∃ U ∈ nhds (0 : ℝ), Set.InjOn η U := by
    obtain ⟨U, hU, hUinj⟩ := Q.locally_injective
    let V : Set ℝ := {s | A.Γ (η s : ℂ) = complexifyPoint (Q.q s)}
    have hV : V ∈ nhds (0 : ℝ) := hΓηQ
    refine ⟨U ∩ V, inter_mem hU hV, ?_⟩
    intro s hs t ht hst
    apply hUinj hs.1 ht.1
    have hc : complexifyPoint (Q.q s) = complexifyPoint (Q.q t) := by
      rw [← hs.2, ← ht.2, hst]
    calc
      Q.q s = realifyPoint (complexifyPoint (Q.q s)) :=
        (realifyPoint_complexifyPoint _).symm
      _ = realifyPoint (complexifyPoint (Q.q t)) :=
        congrArg realifyPoint hc
      _ = Q.q t := realifyPoint_complexifyPoint _
  have hηMap : Filter.map η (nhds 0) = nhds 0 := by
    rw [map_nhds_eq_of_continuous_locally_injective_real hηCont hηLocalInjective, hη0]
  let γ : ℝ → Plane := fun t ↦ realifyPoint (A.Γ (t : ℂ))
  have hγηQ : ∀ᶠ s in nhds (0 : ℝ), γ (η s) = Q.q s := by
    filter_upwards [hΓηQ] with s hs
    dsimp [γ]
    rw [hs, realifyPoint_complexifyPoint]
  have hγMap : Filter.map γ (nhds 0) = nhdsWithin p C := by
    calc
      Filter.map γ (nhds 0) = Filter.map γ (Filter.map η (nhds 0)) := by
        rw [hηMap]
      _ = Filter.map (γ ∘ η) (nhds 0) := by rw [Filter.map_map]
      _ = Filter.map Q.q (nhds 0) := Filter.map_congr hγηQ
      _ = nhdsWithin p C := Q.map_nhds
  have hγmem : ∀ᶠ t : ℝ in nhds 0, γ t ∈ C := by
    change C ∈ Filter.map γ (nhds 0)
    rw [hγMap]
    exact self_mem_nhdsWithin
  exact ⟨A, boundary_germ_eq_strong_leaf D R C hclosed hcircle p x hp hpaxis
    hxreal hxinner hrealInvariant haxisUnique, hγmem⟩

