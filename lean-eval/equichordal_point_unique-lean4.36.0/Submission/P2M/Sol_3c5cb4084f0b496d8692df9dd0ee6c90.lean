import Submission.P2M.Context_749bbbdd0ecf4c33b4d2bbda57a68661
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryGerms
import Mathlib.Tactic
                                                         
                     

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Filter Topology Set

private theorem realifyPoint_complexifyPoint (q : Plane) :
    realifyPoint (complexifyPoint q) = q := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i <;> simp [realifyPoint, complexifyPoint]

theorem _root_.P2M_Sol_3c5cb4084f0b496d8692df9dd0ee6c90.solution (D : FixedLineHornData) (R : HornRetraction D)
    (C : Set Plane) (p : Plane) (x : ℂ)
    (hpaxis : complexifyPoint p = (x, 0))
    (A : FixedLineFibreData D R x)
    (hreal : ∀ᶠ t : ℝ in 𝓝 0, realifyPoint (A.Γ (t : ℂ)) ∈ C) :
    ∀ᶠ q in 𝓝 p, complexifyPoint q ∈ R.horn →
      Tendsto (fun n : ℕ => (D.T^[n]) (complexifyPoint q)) atTop (𝓝 (x, 0)) →
      q ∈ C := by
  have hc : Continuous complexifyPoint := by
    unfold complexifyPoint
    fun_prop
  have ht : Tendsto complexifyPoint (𝓝 p) (𝓝 (x, 0)) := by
    simpa only [hpaxis] using (hc.continuousAt (x := p)).tendsto
  have hp2 : p 1 = 0 := by
    apply Complex.ofReal_injective
    exact congrArg Prod.snd hpaxis
  have hy : Tendsto (fun q : Plane => q 1) (𝓝 p) (𝓝 0) := by
    have h : Continuous (fun q : Plane => q 1) := by fun_prop
    simpa only [hp2] using (h.continuousAt (x := p)).tendsto
  filter_upwards [ht.eventually A.local_inverse, hy.eventually hreal] with q hq hrealq
  intro hhorn hlimit
  have hpi : R.π (complexifyPoint q) = (x, 0) :=
    tendsto_nhds_unique (R.iterate_limit _ hhorn) hlimit
  have hgraph : A.Γ (complexifyPoint q).2 = complexifyPoint q :=
    hq.mp (congrArg Prod.fst hpi)
  change realifyPoint (A.Γ (complexifyPoint q).2) ∈ C at hrealq
  rwa [hgraph, realifyPoint_complexifyPoint] at hrealq

