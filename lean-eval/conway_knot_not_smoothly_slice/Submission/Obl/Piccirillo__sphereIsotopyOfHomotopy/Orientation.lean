module
public import Mathlib
import LeanPool.JacobianDiffgeo.ProjectiveLine.Charts
public import Submission.Obl.Piccirillo__normalSectionOfZeroFraming.Logarithm
import all Submission.Obl.Piccirillo__normalSectionOfZeroFraming.Logarithm
import all Submission.Obl.Piccirillo__normalSectionOfZeroFraming.MayerVietoris
import all LeanPool.HopfProblem.HomologyTheory.FirstHurewicz1
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
import all LeanPool.HopfProblem.CuspFibre.CuspCentralHomology2

/-! The deck increment for a lift through the exponential is the logarithmic
increment on a meridian. Mayer–Vietoris detects it on the compactification. -/

open Set Topology Mathoverflow1973
open SingularMayerVietoris FirstHurewicz
open Submission.Obl.Piccirillo__normalSectionOfZeroFraming
open scoped OnePoint ContinuousMap

public noncomputable section
namespace Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy

-- The overlap identification is adapted from LeanPool.HopfProblem,
-- Recognition/Smale11.lean, by Boris Alexeev (Apache 2.0).
private def overlapChart :
    Punct ℂ ≃ₜ ↥(RS.P1.invChart.source ∩ RS.P1.coeChart.source) := by
  let S := RS.P1.invChart.source ∩ RS.P1.coeChart.source
  have hsub : S ⊆ range (OnePoint.some : ℂ → _) := by
    intro x hx
    exact OnePoint.ne_infty_iff_exists.mp hx.2
  have hpre : (OnePoint.some : ℂ → _) ⁻¹' S = {x : ℂ | x ≠ 0} := by
    ext x
    change ((x : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ) ∧ (x : OnePoint ℂ) ≠ ∞) ↔ x ≠ 0
    simp
  exact (Homeomorph.setCongr hpre.symm).trans
    (OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphOfSubsetRange hsub)

/-- Naturality on the intersection of the two punctured sphere charts. -/
private theorem puncture_homology (f : ℂ ≃ₜ ℂ) (h0 : f 0 = 0)
    (hf : (f.onePointCongr : C(OnePoint ℂ, OnePoint ℂ)).Homotopic (.id _))
    (a : SingularHomology (Punct ℂ) 1) :
    singularHomologyMap (punctMap (f : C(ℂ, ℂ)) (fun x hx =>
      (f.injective.ne hx).trans_eq (by rw [h0]))) 1 a = a := by
  let U := RS.P1.invChart.source
  let V := RS.P1.coeChart.source
  let : ContractibleSpace U :=
    (RS.P1.invChart.toHomeomorphSourceTarget.trans (Homeomorph.Set.univ ℂ)).contractibleSpace
  let : ContractibleSpace V :=
    (RS.P1.coeChart.toHomeomorphSourceTarget.trans (Homeomorph.Set.univ ℂ)).contractibleSpace
  let f' : C(OnePoint ℂ, OnePoint ℂ) := f.onePointCongr
  have hu : MapsTo f' U U := by
    intro x hx he
    apply hx
    apply f.onePointCongr.injective
    exact he.trans (congrArg OnePoint.some h0).symm
  have hv : MapsTo f' V V := fun x hx he => hx (f.onePointCongr.injective he)
  let j := intersectionRestriction f' U V U V hu hv
  let e : Punct ℂ ≃ₜ ↥(U ∩ V) := overlapChart
  let g := punctMap (f : C(ℂ, ℂ)) (fun x hx => by simpa [h0] using f.injective.ne hx)
  have comm : (e : C(Punct ℂ, ↥(U ∩ V))).comp g = j.comp (e : C(Punct ℂ, ↥(U ∩ V))) := by apply ContinuousMap.ext; intro x; rfl
  have hopen := RS.P1.invChart.open_source
  have vopen := RS.P1.coeChart.open_source
  have cover : U ∪ V = univ := by
    apply eq_univ_of_forall
    intro x
    induction x using OnePoint.rec with
    | infty => exact Or.inl (OnePoint.infty_ne_coe 0)
    | coe x => exact Or.inr (OnePoint.coe_ne_infty x)
  have fixed (y : SingularHomology ↥(U ∩ V) 1) : singularHomologyMap j 1 y = y := by
    obtain ⟨b, rfl⟩ := CuspCentralHomology.contractibleCoverConnecting_surjective U V
      hopen vopen cover 0 y
    have hn := connectingHomomorphism_naturality_apply f' U V U V hu hv hopen vopen cover
      hopen vopen cover 1 b
    have hid : singularHomologyMap f' 2 b = b := by
      exact (LinearMap.congr_fun (PeriodTorusHigherHomology.homotopic_homologyMap hf 2) b).trans
        (LinearMap.congr_fun (PeriodTorusHigherHomology.singularHomologyMap_id _ 2) b)
    exact hn.trans (congrArg _ hid)
  apply (PeriodTorusHigherHomology.homotopyEquivHomologyEquiv e.toHomotopyEquiv 1).injective
  simp only [PeriodTorusHigherHomology.homotopyEquivHomologyEquiv_apply]
  change (singularHomologyMap e.toHomotopyEquiv.toFun 1) ((singularHomologyMap g 1) a) = _
  calc
    _ = singularHomologyMap ((e : C(Punct ℂ, ↥(U ∩ V))).comp g) 1 a :=
      (LinearMap.congr_fun (PeriodTorusHigherHomology.singularHomologyMap_comp g (e : C(Punct ℂ, ↥(U ∩ V))) 1) a).symm
    _ = singularHomologyMap (j.comp (e : C(Punct ℂ, ↥(U ∩ V)))) 1 a :=
      congrArg (fun k => singularHomologyMap k 1 a) comm
    _ = _ := (LinearMap.congr_fun (PeriodTorusHigherHomology.singularHomologyMap_comp (e : C(Punct ℂ, ↥(U ∩ V))) j 1) a).trans
      (fixed _)

/-- Every lift of the centered map has the positive deck shift. -/
theorem expLift_shift (f : ℂ ≃ₜ ℂ) (h0 : f 0 = 0)
    (hf : (f.onePointCongr : C(OnePoint ℂ, OnePoint ℂ)).Homotopic (.id _))
    (F : ℂ ≃ₜ ℂ) (hF : ∀ z, (F z).exp = f z.exp) (z : ℂ) :
    F (z + 2 * Real.pi * Complex.I) = F z + 2 * Real.pi * Complex.I := by
  let w : ℂ := 2 * Real.pi * Complex.I
  let L : C(unitInterval, ℂ) := ⟨fun t => z + (t : ℝ) • w, by fun_prop⟩
  let b : Punct ℂ := ⟨z.exp, z.exp_ne_zero⟩
  let p : Path b b := {
    toFun := fun t => ⟨(L t).exp, Complex.exp_ne_zero _⟩
    continuous_toFun := by fun_prop
    source' := Subtype.ext (by simp [L,b])
    target' := Subtype.ext (by simp [L,b,w,Complex.exp_add]) }
  let g := punctMap (f : C(ℂ, ℂ)) (fun x hx => by simpa [h0] using f.injective.ne hx)
  let c := mkCycle1 (Punct ℂ) (pathChain p) (by simp [boundaryOne_pathChain])
  have hc : inducedHomology g (cycleClass _ c) = inducedHomology (.id _) (cycleClass _ c) := by
    change singularHomologyMap g 1 _ = singularHomologyMap (.id _) 1 _
    rw [PeriodTorusHigherHomology.singularHomologyMap_id]
    exact puncture_homology f h0 hf _
  let A := homologyDescOfChain _ logCochain logCochain_boundary
  have h := congrArg A hc
  rw [inducedHomology_cycleClass, inducedHomology_cycleClass] at h
  change homologyDescOfChain _ _ _ _ = homologyDescOfChain _ _ _ _ at h
  rw [homologyDescOfChain_cycleClass, homologyDescOfChain_cycleClass,
    inducedCycles_val, inducedCycles_val] at h
  change logCochain (inducedChain g 1 (pathChain p)) =
    logCochain (inducedChain (.id _) 1 (pathChain p)) at h
  rw [increment_path g p ((F : C(ℂ, ℂ)).comp L) (fun t => hF (L t)),
    increment_path (.id _) p L (fun _ => rfl)] at h
  simpa [L,w,sub_eq_iff_eq_add,add_comm,add_left_comm,add_assoc] using h

end Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy
