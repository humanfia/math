-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/RecoveredKnot.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.KnotCircleData

/-! Transfer of the returned smooth boundary knot to the original core. The
physical inverse framing supplies both smooth coordinate functions, even when
the disk used a different boundary parametrization. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Metric Topology LeanEval.KnotTheory
open Submission.Lib.KnotTrace (IsZeroFraming)
open Submission.Lib.MeridianModels (Tube)
open Submission.Lib.KnotMotion (SmoothMotion)
open scoped ContDiff

theorem motion_in_solid_of_angular_class {J K : Knot} {t : Tube} (ht : IsZeroFraming J t)
    {a : ℝ} (ha : 0 < a) (h2 : a < 2) (g : C(Circle,R3)) (hg : Injective g)
    (expParam : ∀ x : ℝ, g (Circle.exp x) = K.curve x)
    (u : C(Circle,Circle)) (k : ℤˣ) (L : C(Circle,ℝ))
    (angle : ∀ z, u z = z^(k:ℤ)*Circle.exp (L z))
    (position : ∀ z, ∃ w : ℂ, ‖w‖ = a ∧ g z = framedEval t ((u z:ℂ),w)) :
    SmoothMotionIn (framedSolid t a) (range K.curve) (range J.curve) := by
  obtain ⟨q,inv⟩ := framedEval_inverse ht
  let W (z : Circle) := (q (g z)).2
  have data (z : Circle) : (q (g z)).1 = (u z:ℂ) ∧ ‖W z‖ = a ∧
      g z = framedEval t ((u z:ℂ),W z) ∧ ContDiffAt ℝ ∞ q (g z) := by
    obtain ⟨w,nw,eq⟩ := position z
    obtain ⟨read,sm⟩ := inv ((u z:ℂ),w) (Circle.norm_coe _) (nw.trans_lt h2)
    rw [← eq] at read sm
    have wEq : W z = w := congrArg Prod.snd read
    exact ⟨congrArg Prod.fst read,(congrArg norm wEq).trans nw,wEq.symm ▸ eq,sm⟩
  have cw : Continuous W := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact ((data z).2.2.2.continuousAt.comp (f := g) (x := z) g.continuous.continuousAt).snd
  have cf : Continuous (fun z : Circle => a⁻¹ • W z) := (continuous_const (y := a⁻¹)).smul cw
  let v : C(Circle,Circle) := ⟨fun z => ⟨a⁻¹ • W z,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),(data z).2.1,inv_mul_cancel₀ ha.ne'])⟩,
    continuous_induced_rng.mpr cf⟩
  have wval (z : Circle) : a • (v z:ℂ) = W z := smul_inv_smul₀ ha.ne' _
  have ss : ContDiff ℝ ∞ (fun x : ℝ => q (g (Circle.exp x))) := by
    have e : (fun x : ℝ => g (Circle.exp x)) = K.curve := funext expParam
    have sk : ContDiff ℝ ∞ (fun x : ℝ => g (Circle.exp x)) := e.symm ▸ K.smooth
    exact contDiff_iff_contDiffAt.mpr (fun x => (data (Circle.exp x)).2.2.2.comp x sk.contDiffAt)
  have su : ContDiff ℝ ∞ (fun x : ℝ => (u (Circle.exp x):ℂ)) :=
    (show (fun x : ℝ => (q (g (Circle.exp x))).1) = (fun x : ℝ => (u (Circle.exp x):ℂ)) from
      funext (fun x => (data (Circle.exp x)).1)) ▸ ss.fst
  have sv : ContDiff ℝ ∞ (fun x : ℝ => (v (Circle.exp x):ℂ)) := by
    change ContDiff ℝ ∞ (fun x : ℝ => a⁻¹ • (q (g (Circle.exp x))).2)
    exact (contDiff_const (c := a⁻¹)).smul ss.snd
  have hi : Injective (fun z => (z^(k:ℤ)*Circle.exp (L z),v z)) := by
    intro x y h
    have ux : u x = u y := (angle x).trans ((congrArg (fun p : Circle × Circle => p.1) h).trans (angle y).symm)
    have vx : v x = v y := congrArg (fun p : Circle × Circle => p.2) h
    have wy : W x = W y := (wval x).symm.trans ((congrArg (fun p : Circle => a • (p:ℂ)) vx).trans (wval y))
    have points : ((u x:ℂ),W x) = ((u y:ℂ),W y) :=
      Prod.ext (congrArg (fun p : Circle => (p:ℂ)) ux) wy
    exact hg ((data x).2.2.1.trans ((congrArg (framedEval t) points).trans (data y).2.2.1.symm))
  apply smooth_motion_in_framed_solid ht ha h2 k L v (smooth_angular_log u k L angle su) sv hi
  intro x
  let z := Circle.exp x
  let pack (p : Circle × ℂ) := ((p.1:ℂ),p.2)
  have start : shellPosition a k L v (0,x) = ((u z:ℂ),W z) :=
    ((shellPosition_model a k L v 0 x).trans (congrArg pack (shellMotion_start a k L v z))).trans
      (Prod.ext (congrArg (fun p : Circle => (p:ℂ)) (angle z).symm) (wval z))
  exact (congrArg (framedEval t) start).trans ((data z).2.2.1.symm.trans (expParam x))

theorem knot_motion_of_angular_class {J K : Knot} {t : Tube} (ht : IsZeroFraming J t)
    {a : ℝ} (ha : 0 < a) (h2 : a < 2) (g : C(Circle,R3)) (hg : Injective g)
    (expParam : ∀ x : ℝ, g (Circle.exp x) = K.curve x)
    (u : C(Circle,Circle)) (k : ℤˣ) (L : C(Circle,ℝ))
    (angle : ∀ z, u z = z^(k:ℤ)*Circle.exp (L z))
    (position : ∀ z, ∃ w : ℂ, ‖w‖ = a ∧ g z = framedEval t ((u z:ℂ),w)) :
    SmoothMotion (range K.curve) (range J.curve) :=
  (motion_in_solid_of_angular_class ht ha h2 g hg expParam u k L angle position).smoothMotion

/-- Every smooth knot that parametrizes the rim of a returned essential
embedded disk in a framed longitudinal window is smoothly isotopic to the
original smooth knot, without choosing its boundary orientation. -/
theorem motion_in_solid_of_recovered_rim {J K : Knot} {t : Tube} (ht : IsZeroFraming J t)
    {a : ℝ} (ha : 0 < a) (h2 : a < 2) {I : Set ℝ} [OrdConnected I] {O S : Set R3}
    (A : C(Circle × I,R3)) (hA : IsEmbedding A) (win : O ∩ S = range A)
    (position : ∀ p : Circle × I, ∃ w : ℂ, ‖w‖ = a ∧ A p = framedEval t ((p.1:ℂ),w))
    (d : C(RoundDisk,R3)) (hd : Injective d) (into : range d ⊆ O)
    (rim : ∀ z, d (roundRim z) ∈ S)
    (essential : ¬ ∃ f : C(RoundDisk,S), ∀ w, ‖w.val‖ = 1 → (f w).val = d w)
    (same : range (fun z : Circle => d (roundRim z)) = range K.curve) :
    SmoothMotionIn (framedSolid t a) (range K.curve) (range J.curve) := by
  obtain ⟨c,k,L,_,val,angle⟩ := embedded_disk_longitude_degree A hA win d hd into rim essential
  obtain ⟨g,hg,expParam⟩ := knot_circle_model K
  let b : C(Circle,R3) := ⟨fun z => d (roundRim z),d.continuous.comp roundRim_closedEmbedding.continuous⟩
  have images : range g = range b :=
    (Circle.exp_surjective.range_comp g).symm.trans ((congrArg range (funext expParam)).trans same.symm)
  obtain ⟨e,matchRim⟩ := circle_reparam_of_range g b hg (hd.comp roundRim_closedEmbedding.injective) images
  let u := ContinuousMap.fst.comp c
  obtain ⟨n,B,deg⟩ := unit_log_reparam u k L angle e
  apply motion_in_solid_of_angular_class ht ha h2 g hg expParam (u.comp ⟨e,e.continuous⟩) n B deg
  intro z
  obtain ⟨w,nw,eq⟩ := position (c (e z))
  exact ⟨w,nw,(matchRim z).symm.trans ((val (e z)).symm.trans eq)⟩

theorem smooth_motion_of_recovered_rim {J K : Knot} {t : Tube} (ht : IsZeroFraming J t)
    {a : ℝ} (ha : 0 < a) (h2 : a < 2) {I : Set ℝ} [OrdConnected I] {O S : Set R3}
    (A : C(Circle × I,R3)) (hA : IsEmbedding A) (win : O ∩ S = range A)
    (position : ∀ p : Circle × I, ∃ w : ℂ, ‖w‖ = a ∧ A p = framedEval t ((p.1:ℂ),w))
    (d : C(RoundDisk,R3)) (hd : Injective d) (into : range d ⊆ O)
    (rim : ∀ z, d (roundRim z) ∈ S)
    (essential : ¬ ∃ f : C(RoundDisk,S), ∀ w, ‖w.val‖ = 1 → (f w).val = d w)
    (same : range (fun z : Circle => d (roundRim z)) = range K.curve) :
    SmoothMotion (range K.curve) (range J.curve) :=
  (motion_in_solid_of_recovered_rim ht ha h2 A hA win position d hd into rim essential same).smoothMotion

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
