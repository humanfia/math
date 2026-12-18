import Submission.Lib.CliffordAngularProfile
import Submission.Obl.Clifford__gaussianJacobiLimit.Variation
import Submission.Obl.Clifford__angularPerturbation.Transfer.Multiplier
import Submission.Obl.Clifford__angularPerturbation.Transfer.Factor

/-! # From the signed profile equation to the angular graph on the moving strip

The implicit equation supplies the height at the zero. Its divided
difference factors the entire defining function in the half-space.
-/
open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordJacobi Submission.Lib.CliffordJets
open Submission.Lib.CliffordPolynomial (embed lift)
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordImplicit (Triple Block)
open Submission.Lib.CliffordAngularProfile (change change_angular smooth_change)
open Submission.Lib
open Submission.Obl.Clifford__gaussianJacobiLimit (from_section)
open Submission.Obl.Clifford__radialParametrizations (secPoint pointMem)
open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__angularPerturbation.Transfer

def args (x : X) : Triple := (dot x x, x 4, CliffordGraph.L x)
def mult (A : Function2) (B : Block) (e : ℝ) (p : Point) :=
  factor A B e (args (normalize p))

theorem mult_smooth {A : Function2} {B : Block}
    (ha : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ B) (e : ℝ) (x : X) :
    ContDiffAt ℝ ∞ (mult A B e) (embed x) := by
  have h : ContDiff ℝ ∞ args :=
    CliffordAngular.Mode.radius_smooth.prodMk
      (((show ContDiff ℝ ∞ (fun x : X => x 4) by fun_prop)).prodMk CliffordAngular.Mode.bX_smooth)
  exact ((factor_smooth ha hb e).comp h).contDiffAt.comp (embed x)
    (normalize_smooth (pos_embed x))

theorem factor_profile {A G : Function2} {B : Block} {e : ℝ} {V : Profile}
    (hv : Variation V) (hb : ContDiff ℝ ∞ B)
    (he : ∀ x : X, dot x x ≤ 1 → V (embed x) = B (dot x x,x 4,CliffordGraph.L x))
    (hi : ∀ r t, A (r,t) = G (r,t) - e * B (r,t,A (r,t)))
    (p : Point) (hs : 0 ≤ p.2) (hp : p ≠ 0) :
    (CliffordGraph.profile (change G) + e • V) p = (mult A B e * lift (surface A)) p := by
  have h₁ : dot (normalize p) (normalize p) ≤ 1 :=
    pointMem (x := p.1) (s := p.2) hs hp
  have h₂ : V p = radius p * V (embed (normalize p)) :=
    from_section hv.2.1 (x := p.1) (s := p.2) hs hp
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,CliffordGraph.profile_eq _ hs hp,
    change_angular,h₂,he _ h₁]
  let x := normalize p
  change -(radius p * (G (dot x x,x 4) - CliffordGraph.L x)) +
      e * (radius p * B (dot x x,x 4,CliffordGraph.L x)) =
      factor A B e (dot x x,x 4,CliffordGraph.L x) *
        (radius p * (A (dot x x,x 4) - CliffordGraph.L x))
  rw [mul_left_comm (factor _ _ _ _), factor_mul hb hi]
  ring

theorem transfer (G A : Function2) (V : Profile) (B : ℝ × ℝ × ℝ → ℝ) (e l : ℝ)
    (hg : ContDiff ℝ ∞ G) (ha : ContDiff ℝ ∞ A) (hv : Variation V) (hb : ContDiff ℝ ∞ B)
    (he : ∀ x : X, dot x x ≤ 1 → V (embed x) = B (dot x x,x 4,CliffordGraph.L x))
    (hsmall : ∀ p, |e| * ‖iteratedFDeriv ℝ 1 B p‖ < 1)
    (hi : ∀ r t, A (r,t) = G (r,t) - e * B (r,t,A (r,t)))
    (hw : Solves l (CliffordGraph.profile (fun z => -G (z.1 + z.2^2, z.2)) + e • V)) :
    ∀ r t, r ≤ 1 → |A (r,t)| ≤ r-t^2 → value l (jet A (r,t)) r t (A (r,t)) = 0 := by
  apply (equation_iff ha l).mp
  intro x hx hz
  have hp : embed x ≠ 0 := secPoint x
  have hs : 0 ≤ (embed x).2 := sub_nonneg.mpr hx
  have hh : ContDiffAt ℝ ∞ (CliffordGraph.profile (change G) + e • V) (embed x) :=
    (CliffordGraph.profile_smooth hp (smooth_change hg)).add
      (((regular_near hv.1 hp).self_of_nhds).const_smul e)
  have hm := mult_smooth ha hb e x
  have hf := (lift_near (smooth ha) x).self_of_nhds
  have hz' : lift (surface A) (embed x) = 0 := (lift_embed _ _).trans hz
  have hn : mult A B e (embed x) ≠ 0 := by
    have hq : A (dot x x,x 4) = CliffordGraph.L x := sub_eq_zero.mp hz
    rw [mult,normalize_embed,args,← hq]
    exact factor_ne hsmall A _ _
  have heq := factor_profile hv hb he hi
  have hzero : (CliffordGraph.profile (change G) + e • V) (embed x) = 0 := by
    rw [heq _ hs hp,Pi.mul_apply,hz',mul_zero]
  have he₀ : equation l (CliffordGraph.profile (change G) + e • V) (embed x) = 0 :=
    hw _ hs hp hzero
  rw [equation_closed l hh (show ContDiffAt ℝ ∞ (mult A B e * lift (surface A)) _ from hm.mul hf)
    hs (fun p h => heq p h.le (point_ne h)),equation_mul l hm hf hz'] at he₀
  exact (mul_eq_zero.mp he₀).resolve_left (pow_ne_zero 3 hn)

end Submission.Obl.Clifford__angularPerturbation.Transfer
