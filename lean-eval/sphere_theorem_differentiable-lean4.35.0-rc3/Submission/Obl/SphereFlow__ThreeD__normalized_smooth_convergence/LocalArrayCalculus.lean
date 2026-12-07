import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.LocalScalarCalculus
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.MixedDerivatives
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CoordinateArrayJets
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.JetTensorIndices

/-! Smooth coordinate arrays associated with elements of a local smooth algebra. -/

open Set Filter Finset
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {κ : Type*} [Fintype κ] {Ω : Set X}

noncomputable def localArray (F : κ → LocAlg.smoothAlg Ω) : X → κ → ℝ :=
  fun x a => LocAlg.extU Ω (F a).val x

lemma localArray_eval (F : κ → LocAlg.smoothAlg Ω) (x : Ω) (a : κ) :
    localArray F x a = ScalarChart.evalAt Ω x (F a) := LocAlg.extU_coe _ _

lemma localArray_contDiffOn (F : κ → LocAlg.smoothAlg Ω) : ContDiffOn ℝ ∞ (localArray F) Ω :=
  contDiffOn_pi.mpr fun a => (F a).property

lemma localArray_fderiv_apply (hΩ : IsOpen Ω) (F : κ → LocAlg.smoothAlg Ω)
    (x : Ω) (v : X) (a : κ) :
    fderiv ℝ (localArray F) x v a = ScalarChart.evalAt Ω x (LocAlg.dDer hΩ v (F a)) := by
  unfold localArray
  rw [fderiv_pi (fun a => LocAlg.smooth_differentiableAt hΩ (F a).property x.2)]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a T : ℝ} {U : Set E}

lemma localArray_space_derivative (hU : IsOpen U)
    (F : κ → LocAlg.smoothAlg (Ioo a T ×ˢ U)) {t : ℝ} (ht : t ∈ Ioo a T)
    {x : E} (hx : x ∈ U) (v : E) (p : κ) :
    fderiv ℝ (fun y => localArray F (t,y)) x v p =
      ScalarChart.evalAt (Ioo a T ×ˢ U) ⟨(t,x), ht, hx⟩
        (LocAlg.dDer (isOpen_Ioo.prod hU) ((0 : ℝ),v) (F p)) := by
  have hp : (t,x) ∈ Ioo a T ×ˢ U := ⟨ht,hx⟩
  have hf := ((localArray_contDiffOn F).contDiffAt
    ((isOpen_Ioo.prod hU).mem_nhds hp)).differentiableAt (by simp)
  rw [← EndpointJet.spacePartial_eq_fderiv_slice hf]
  change fderiv ℝ (localArray F) (t,x) ((0 : ℝ),v) p = _
  exact localArray_fderiv_apply (isOpen_Ioo.prod hU) F ⟨(t,x),ht,hx⟩ _ p

lemma localArray_time_derivative (hU : IsOpen U)
    (F : κ → LocAlg.smoothAlg (Ioo a T ×ˢ U)) {t : ℝ} (ht : t ∈ Ioo a T)
    {x : E} (hx : x ∈ U) :
    HasDerivAt (fun s => localArray F (s,x))
      (localArray (fun p => LocAlg.dDer (isOpen_Ioo.prod hU) ((1 : ℝ),(0 : E)) (F p)) (t,x)) t := by
  have hp : (t,x) ∈ Ioo a T ×ˢ U := ⟨ht,hx⟩
  have hf := ((localArray_contDiffOn F).contDiffAt
    ((isOpen_Ioo.prod hU).mem_nhds hp)).differentiableAt (by simp)
  have he : EndpointJet.timePartial (localArray F) (t,x) =
      localArray (fun p => LocAlg.dDer (isOpen_Ioo.prod hU) ((1 : ℝ),(0 : E)) (F p)) (t,x) := by
    funext p
    exact (localArray_fderiv_apply (isOpen_Ioo.prod hU) F ⟨(t,x),ht,hx⟩ _ p).trans
      (localArray_eval (fun p => LocAlg.dDer (isOpen_Ioo.prod hU) ((1 : ℝ),(0 : E)) (F p))
        ⟨(t,x),ht,hx⟩ p).symm
  exact he ▸ EndpointJet.hasDerivAt_timeSlice hf

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
