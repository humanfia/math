import Submission.Obl.Clifford__gaussianDriveClosed.Transfer
import Submission.Obl.Clifford__prescribedClosed
import Submission.Obl.Clifford__prescribedLocalStep.Differences
import Submission.Obl.Clifford__stripUniformJets.Divide
import Submission.Obl.Clifford__triangleFirstBound.Slope

/-! Estimates on the actual domains, and their pullback by the divided equation. -/
open Filter Set
open scoped ContDiff Topology
open Submission.Lib
open Submission.Lib.CliffordAngular.Angular (Function2 dt)
open Submission.Lib.CliffordTriangle.Triangle (time chart target time_deriv chart_surjective time_mono)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStrip (strip)
open Submission.Lib.CliffordAngularProfile
open Submission.Obl.Clifford__stripUniformJets (Plane JB)
open Submission.Obl.Clifford__stripUniformJets.Divide (divide)
open Submission.Obl.Clifford__stripUniformJets.Sol (norm_tri norm_phys)
open Submission.Obl.Clifford__triangleFirstBound (quotient quotient_mul quotient_smooth)

noncomputable section
namespace Submission.Obl.Clifford__gaussianDriveClosed.Sheet

variable {ι : Type} {n : ℕ} {w : ι → Plane} {s : ι → Sheet}

/-- Apply the implicit jet estimate using the one-variable derivative
in the last coordinate. This will be used in both directions. -/
theorem root_jets {H : ι → Plane × ℝ → ℝ} {u : ι → Function2} {c : ℝ}
    (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (hh : ∀ i, ContDiff ℝ ∞ (H i))
    (he : ∀ i y, H i (y,u i y) = 0) (hc : 0 < c)
    (hd : ∀ i, ∃ d, c ≤ d ∧ HasDerivAt (fun x => H i (w i,x)) d (u i (w i)))
    (hb : JB n (fun i => (w i,u i (w i))) H)
    (hx : ∃ C : ℝ, ∀ i, ‖(w i,u i (w i))‖ ≤ C) : JB n w u := by
  obtain ⟨C,hC⟩ := hx
  refine JB.implicit (H := H) ⟨C,fun i => (norm_fst_le _).trans (hC i)⟩
    (fun i => (hu i).contDiffAt) ⟨C,fun i => (norm_snd_le _).trans (hC i)⟩
    (fun i => Eventually.of_forall fun _ => (hh i).contDiffAt)
    (fun i => Eventually.of_forall fun _ => (hu i).contDiffAt)
    (fun i => Eventually.of_forall (he i)) hc ?_ hb
  intro i
  obtain ⟨d,hle,hd⟩ := hd i
  have hd' := ((hh i).differentiable (by simp) (w i,u i (w i))).hasFDerivAt.comp_hasDerivAt _
    ((hasDerivAt_const (u i (w i)) (w i)).prodMk (hasDerivAt_id' _))
  exact (hle.trans (hd.unique hd').le).trans (le_abs_self _)

/-- Invert the time coordinate, with all derivatives through order three
controlled by the original triangle bounds. -/
theorem inverse_jets (hw : ∀ i, w i ∈ strip (s i).G) :
    JB 3 w (fun i => (s i).Y) := by
  let u := fun i y => ((s i).Y y).2
  let x := fun i => (w i, u i (w i))
  let L := fun z : Plane × ℝ => (z.1.1, z.2)
  let H := fun i (z : Plane × ℝ) => time (s i).A (L z) - z.1.2
  have hy (i) (y : Plane) : L (y, u i y) = (s i).Y y ∧ H i (y,u i y) = 0 := by
    obtain ⟨p,rfl⟩ := chart_surjective (s i).reg y
    dsimp only [u, H, L]
    rw [(s i).inv]
    exact ⟨rfl, sub_self _⟩
  have hp (i) : L (x i) ∈ domain := by
    rw [show L (x i) = _ from (hy i (w i)).1]
    obtain ⟨p,hp,he⟩ := (s i).covers (hw i)
    rwa [← he, (s i).inv]
  have hx : ∃ C : ℝ, ∀ i, ‖x i‖ ≤ C := by
    refine ⟨1,fun i => ?_⟩
    rw [Prod.norm_def]
    exact max_le (norm_phys (hw i)) ((norm_snd_le (L (x i))).trans (norm_tri (hp i)))
  have hj := JB.ident 3 hx
  have hl := hj.post (u := L) (by unfold L; fun_prop)
  have ha : JB 3 (fun i => L (x i)) (fun i => (s i).A) :=
    ⟨fun i => (s i).reg.smooth.contDiffAt,
     fun j hj => ⟨10^9,fun i => (s i).bound j hj _ (hp i)⟩⟩
  have hH : JB 3 x H :=
    (hj.pair (hl.thenJ ha)).post
      (u := fun a : (Plane × ℝ) × ℝ => a.1.2 * a.2 - a.1.1.2) (by fun_prop)
  have hu : JB 3 w u := by
    refine root_jets (fun i => (s i).invSm.snd) ?_ (fun i y => (hy i y).2)
      (by norm_num : (0:ℝ) < 1/100) ?_ hH hx
    · intro i
      exact ((CliffordTriangle.Triangle.time_smooth (s i).reg).comp
        (show ContDiff ℝ ∞ L by unfold L; fun_prop)).sub contDiff_fst.snd
    · intro i
      exact ⟨_,(s i).slope _ (hp i),
        (time_deriv (s i).reg (w i).1 (u i (w i))).sub_const (w i).2⟩
  have hw' : JB 3 w (fun _ => id) :=
    JB.ident 3 ⟨1,fun i => norm_phys (hw i)⟩
  exact ((hw'.pair hu).post (u := L) (by unfold L; fun_prop)).congr fun i =>
    Eventually.of_forall fun y => (hy i y).1


/-- Uniform bounds are required only at physical graph points. -/
theorem graph_low :
    ∃ B : ℝ, ∀ S : Sheet, ∀ z ∈ CliffordGraph.domain (change S.G),
      ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (change S.G) z‖ ≤ B := by
  let I := Σ S : Sheet, CliffordGraph.domain (change S.G)
  let S := fun i : I => i.1
  let z := fun i : I => i.2.val
  let y := fun i : I => total (z i)
  have hz : JB 3 z (fun _ => id) := JB.ident 3 ⟨1, fun i =>
    Submission.Obl.Clifford__prescribedLocalStep.Differences.norm_le i.2.property⟩
  have hy (i) : y i ∈ strip (S i).G := (change_domain _ _).mp i.2.property
  have hY := inverse_jets (s := S) hy
  have hA : JB 3 (fun i => (S i).Y (y i)) (fun i => (S i).A) := by
    refine ⟨fun i => (S i).reg.smooth.contDiffAt, fun j hj => ⟨10^9,fun i => ?_⟩⟩
    obtain ⟨p,hp,he⟩ := (S i).covers (hy i)
    rw [← he, (S i).inv]
    exact (S i).bound j hj p hp
  have hu := hY.pair (hY.thenJ hA)
  have hG : JB 3 y (fun i => (S i).G) := by
    refine (hu.post (u := fun v : Plane × ℝ => v.1.2 * (1-v.1.1*v.2^2))
      (by fun_prop)).congr fun i => Eventually.of_forall fun w => ?_
    obtain ⟨p,rfl⟩ := chart_surjective (S i).reg w
    simp only [Function.comp_apply, (S i).inv, (S i).eqn, target]
  have h := ((hz.post smooth_total).thenJ hG).post (u := fun a : ℝ => -a) (by fun_prop)
  obtain ⟨B,_,hB⟩ := h.together
  exact ⟨B,fun S z h j hj => hB j hj ⟨S,z,h⟩⟩

variable {f : Function2} {t : ι → ℝ}

/-- Use the prescribed-graph estimates at the fixed Gaussian scale, and
undo the change from the block radius to the total radius. -/
theorem graph_high (hf : CliffordStrip.Signed f)
    (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1)
    (hs : ∀ i, CliffordGraph.Prescribed (change f) (t i) (change (s i).G))
    (hw : ∀ i, w i ∈ strip (s i).G) (n : ℕ) :
    JB n w (fun i => (s i).G) := by
  let back := fun w : Plane => (w.1-w.2^2,w.2)
  obtain ⟨B,hB⟩ := graph_low
  have hg : JB n (fun i => back (w i)) (fun i => change (s i).G) := by
    refine ⟨fun i => (s i).smoothOdd.1.contDiffAt,fun j _ => ?_⟩
    obtain ⟨C,hC⟩ := Submission.Obl.Clifford__prescribedClosed.estimates (change f)
      (1/10^24) B ⟨smooth_change hf.smooth,change_turn hf⟩ (by norm_num) j
    refine ⟨C,fun i => hC (t i) (ht i) _ (s i).smoothOdd (s i).guard
      (hB (s i)) (hs i) _ ((change_domain _ _).mpr ?_)⟩
    simpa only [back, total, sub_add_cancel] using hw i
  have hb : JB n w (fun _ => back) := (JB.ident (p := w) n
    ⟨1,fun i => norm_phys (hw i)⟩).post (u := back) (by unfold back; fun_prop)
  exact ((hb.thenJ hg).post (u := fun a : ℝ => -a) (by fun_prop)).congr fun i =>
    Eventually.of_forall fun v => congrFun (change_angular (s i).G) v


variable (S : Sheet)

/-- Every segment used to divide by the signed coordinate stays within
the same graph domain. -/
theorem segment_mem {p : Plane} (hp : p ∈ domain) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    (p.1, a * time S.A p) ∈ strip S.G := by
  let T := fun q => time S.A (p.1,q)
  have hm : StrictMono T := time_mono S.reg p.1
  have hI (q : ℝ) (hq : |q| ≤ p.1) : T q ∈ Icc (T (-p.1)) (T p.1) :=
    ⟨hm.monotone (abs_le.mp hq).1, hm.monotone (abs_le.mp hq).2⟩
  have h0 : 0 ∈ Icc (T (-p.1)) (T p.1) := by
    have hr := (abs_nonneg _).trans hp.1
    simpa only [T,time,zero_mul] using hI 0 (by rwa [abs_zero])
  have hh := (convex_Icc _ _).smul_mem_of_zero_mem h0 (hI p.2 hp.1) ha
  obtain ⟨⟨r,q⟩,he⟩ := chart_surjective S.reg (p.1, a * time S.A p)
  have hr : r = p.1 := congrArg Prod.fst he
  subst r
  have hq : T q = a • T p.2 := congrArg Prod.snd he
  rw [← he]
  apply S.chart_mem
  rw [← hq] at hh
  exact ⟨abs_le.mpr ⟨hm.le_iff_le.mp hh.1,hm.le_iff_le.mp hh.2⟩,hp.2⟩

/-- Equation for the amplitude after division by q. -/
def constraint (z : Plane × ℝ) :=
  z.2 * quotient S.G (z.1.1,z.1.2*z.2) + z.1.1 * z.2^2 - 1

theorem constraint_sm : ContDiff ℝ ∞ S.constraint := by
  have h := quotient_smooth S.signed.smooth
  unfold constraint
  fun_prop

theorem constraint_zero (p : Plane) : S.constraint (p,S.A p) = 0 := by
  have h (r q : ℝ) (hq : q ≠ 0) : S.constraint ((r,q), S.A (r,q)) = 0 := by
    apply mul_left_cancel₀ hq
    have he := (quotient_mul S.signed r (q*S.A (r,q))).trans (S.eqn (r,q))
    simp only [constraint, target] at he ⊢
    linear_combination he
  rcases p with ⟨r,q⟩
  by_cases hq : q = 0
  · subst q
    have hc : Continuous (fun x => S.constraint ((r,x), S.A (r,x))) :=
      S.constraint_sm.continuous.comp ((continuous_const.prodMk continuous_id).prodMk
        (S.reg.smooth.continuous.comp (continuous_const.prodMk continuous_id)))
    exact tendsto_nhds_unique_of_eventuallyEq
      ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) tendsto_const_nhds
      (show ∀ᶠ x in 𝓝[≠] (0:ℝ), S.constraint ((r,x), S.A (r,x)) = 0 from
        (by filter_upwards [self_mem_nhdsWithin] with x hx using h r x hx))
  exact h r q hq

theorem constraint_deriv (p : Plane) :
    HasDerivAt (fun a => S.constraint (p,a))
      (dt S.G (chart S.A p) + 2*p.1*S.A p) (S.A p) := by
  let a := S.A p
  let y := p.2 * a
  have hJ := CliffordAngularCenter.axis_dt (quotient_smooth S.signed.smooth) p.1 y
  have hg := CliffordAngularCenter.axis_dt S.signed.smooth p.1 y
  rw [show (fun t => S.G (p.1,t)) = fun t => t * quotient S.G (p.1,t)
    from funext fun t => (quotient_mul S.signed _ _).symm] at hg
  have hd := hg.unique ((hasDerivAt_id' y).mul hJ)
  have ha := hasDerivAt_id' a
  have h := ((ha.mul (hJ.comp a (h := fun b => p.2*b) (ha.const_mul p.2))).add
    ((ha.pow 2).const_mul p.1)).sub_const 1
  change HasDerivAt _ (dt S.G (p.1,y) + 2*p.1*a) a
  rw [hd]
  convert h using 1 <;> try rfl
  simp only [y,Function.comp_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring


/-- At order n division uses the graph bound of order n+1. The lower
bound on the derivative in the amplitude then gives the original jets. -/
theorem amplitude_jets (hf : CliffordStrip.Signed f)
    (ht : ∀ i, t i ∈ Icc (0:ℝ) 1)
    (hs : ∀ i, CliffordGraph.Prescribed (change f) (t i) (change (s i).G))
    (hw : ∀ i, w i ∈ domain) (n : ℕ) :
    JB n w (fun i => (s i).A) := by
  have hq : JB n (fun i => chart (s i).A (w i)) (fun i => quotient (s i).G) := by
    refine divide (g := fun i => (s i).G)
      (fun i => quotient_smooth (s i).signed.smooth)
      (fun i v => quotient_mul (s i).signed _ _)
      (fun i => norm_phys ((s i).chart_mem (hw i))) ?_
    exact graph_high (s := fun i : ι × Icc (0:ℝ) 1 => s i.1) hf
      (fun i => ht i.1) (fun i => hs i.1)
      (fun i => (s i.1).segment_mem (hw i.1) i.2.property) (n+1)
  let x := fun i => (w i, (s i).A (w i))
  have hx : ∃ C : ℝ, ∀ i, ‖x i‖ ≤ C := by
    refine ⟨10^9,fun i => ?_⟩
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact max_le ((norm_tri (hw i)).trans (by norm_num)) ((s i).abs_A (hw i))
  refine root_jets (fun i => (s i).reg.smooth) (fun i => (s i).constraint_sm)
    (fun i => (s i).constraint_zero) (by norm_num : (0:ℝ) < 1/(2*10^9))
    (fun i => ⟨_,(s i).root_lower (hw i),(s i).constraint_deriv _⟩) ?_ hx
  have h := JB.ident n hx
  have he := h.post (u := fun z : Plane × ℝ => (z.1.1,z.1.2*z.2)) (by fun_prop)
  exact (h.pair (he.thenJ hq)).post
    (u := fun z : (Plane × ℝ) × ℝ => z.1.2 * z.2 + z.1.1.1 * z.1.2^2 - 1) (by fun_prop)

end Submission.Obl.Clifford__gaussianDriveClosed.Sheet
