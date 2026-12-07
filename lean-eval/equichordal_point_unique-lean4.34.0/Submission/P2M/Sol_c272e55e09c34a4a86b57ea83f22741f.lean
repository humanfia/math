import Submission.P2M.Context_cabe33ef85a44ca18d7f63028371ad8e
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryGerms
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.OpenPartialHomeomorph.Basic
                                                         
                                                       
                                                   

open LeanEval.Geometry.Equichordal
open Geometry.Equichordal
open Topology Filter Metric Set

theorem _root_.P2M_Sol_c272e55e09c34a4a86b57ea83f22741f.solution
    (D : FixedLineHornData) (R : HornRetraction D)
    (C : Set Plane) (p : Plane) (x : ℂ)
    (h : StrongBoundaryGermAt D R C p x) :
    ∀ᶠ q in nhdsWithin p C,
      complexifyPoint q ∈ {z | z ∈ R.horn ∧ R.π z = (x, 0)} := by
  rcases h with ⟨ε, hε, γ, Γ, _hγAnalytic, _hγ0,
    _hΓAnalytic, _hΓ0, hγmap, hreal, hΓmap, _hreflection⟩
  let fibre : Set AffinePoint := {z | z ∈ R.horn ∧ R.π z = (x, 0)}
  have hΓmem : ∀ᶠ t : ℂ in nhds 0, Γ t ∈ fibre := by
    change fibre ∈ Filter.map Γ (nhds 0)
    rw [hΓmap]
    exact self_mem_nhdsWithin
  have hΓmemReal : ∀ᶠ t : ℝ in nhds 0, Γ t ∈ fibre :=
    Complex.continuous_ofReal.continuousAt.eventually hΓmem
  have hDisk : ∀ᶠ t : ℝ in nhds 0, (t : ℂ) ∈ Metric.ball 0 ε :=
    Complex.continuous_ofReal.continuousAt.eventually
      (Metric.ball_mem_nhds 0 hε)
  have hγmem : ∀ᶠ t : ℝ in nhds 0,
      complexifyPoint (γ t) ∈ fibre := by
    filter_upwards [hΓmemReal, hDisk] with t ht htdisk
    rw [← hreal t htdisk]
    exact ht
  have hmapped : ∀ᶠ q in Filter.map γ (nhds 0),
      complexifyPoint q ∈ fibre := hγmem
  rw [hγmap] at hmapped
  exact hmapped


