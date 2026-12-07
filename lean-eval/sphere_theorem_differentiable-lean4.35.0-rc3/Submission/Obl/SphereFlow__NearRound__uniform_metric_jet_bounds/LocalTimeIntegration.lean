import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.ExponentialModule
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.Scalar

open Set Filter
open scoped Topology ContDiff

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Shi
open LocAlg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def cylinderSet (U K : Set E) : Set (Ioi (0 : ℝ) ×ˢ U) := {p | p.1.2 ∈ K}

noncomputable def cylinderBounded (U K : Set E) : Subalgebra ℝ (smoothAlg (Ioi (0 : ℝ) ×ˢ U)) :=
  cvtBd _ (cylinderSet U K)

noncomputable def cylinderDecaying (U K : Set E) : Submodule ℝ (smoothAlg (Ioi (0 : ℝ) ×ˢ U)) :=
  exponentialModule _ (cylinderSet U K) (fun p => p.1.1) (fun p _ => (show 0 < p.1.1 from p.2.1).le)

lemma cylinder_bounded_mul_decaying (U K : Set E)
    (f g : smoothAlg (Ioi (0 : ℝ) ×ˢ U))
    (hf : f ∈ cylinderBounded U K) (hg : g ∈ cylinderDecaying U K) :
    f*g ∈ cylinderDecaying U K :=
  bounded_mul_exponential _ _ _ _ hf hg

/-- Compact spatial sets bound the initial slice; exponential time derivatives
then give a bound throughout the positive-time cylinder. -/
theorem cylinder_time_integration {U K : Set E} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (f : smoothAlg (Ioi (0 : ℝ) ×ˢ U))
    (hf : dDer (isOpen_Ioi.prod hU) ((1 : ℝ),(0 : E)) f ∈ cylinderDecaying U K) :
    f ∈ cylinderBounded U K := by
  let V := Ioi (0 : ℝ) ×ˢ U
  let F := extU V (f : V → ℝ)
  have hV : IsOpen V := isOpen_Ioi.prod hU
  obtain ⟨B,δ,hB,hδ,hb⟩ := hf
  have hFc : ContinuousOn F V := (mem_smoothAlg.mp f.2).continuousOn
  have hc₁ : ContinuousOn (fun z => F (1,z)) K :=
    hFc.comp (continuousOn_const.prodMk continuousOn_id) (fun z hz => ⟨by norm_num,hKU hz⟩)
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc₁
  have hd (z : E) (hz : z ∈ K) (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun s => F (s,z)) (fderiv ℝ F (t,z) (1,0)) t := by
    have hh := smooth_differentiableAt hV f.2 (show (t,z) ∈ V from ⟨ht,hKU hz⟩)
    exact hh.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
  have hb' (z : E) (hz : z ∈ K) (t : ℝ) (ht : 0 < t) :
      |fderiv ℝ F (t,z) (1,0)| ≤ B*Real.exp (-δ*t) :=
    hb ⟨(t,z),ht,hKU hz⟩ hz
  refine ⟨C+B/δ,?_⟩
  intro p hp
  have he := bounded_on_positive_of_exponential_derivative hB hδ (hd p.1.2 hp) (hb' p.1.2 hp)
    p.1.1 p.2.1
  have heq : F p.1 = (f : V → ℝ) p := extU_coe _ p
  rw [heq] at he
  exact he.trans (add_le_add (by simpa only [Real.norm_eq_abs] using hC p.1.2 hp) le_rfl)

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
