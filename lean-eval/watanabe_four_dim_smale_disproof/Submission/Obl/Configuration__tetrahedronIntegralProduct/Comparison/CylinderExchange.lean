-- Adapted from o003/x0014, dec2234, Submission/Obl/Disk__nontrivialFundamentalGroup/CylinderExchange.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.EndTransport

/-!
# Exchange symmetry and time reparametrization on the polar cylinder

Reversing an edge takes the first endpoint to the other endpoint and negates
the polar direction. This polynomial map is an involution on all ambient polar
coordinates. Averaging a cylinder correction with its pullback under the
involution makes it symmetric while preserving its homogeneous traces.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CylinderExchange

open Set Filter Topology NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Submission.Obl.Configuration__existsClutchingPropagator
open scoped ContDiff

noncomputable section

abbrev Pairs := ℝ × PairChart
abbrev Polars := ℝ × PolarChart

def coordinates (z : Pairs) : Polars := (z.1,LocalPropagator.polarCoords z.2)
def exchangePair (z : Pairs) : Pairs := (z.1,exchange z.2)
def reversePolar (z : PolarChart) : PolarChart := (z.1,z.2.1+z.2.2.1 • z.2.2.2,z.2.2.1,-z.2.2.2)
def exchangePolar (z : Polars) : Polars := (z.1,reversePolar z.2)
def reparam {X : Type*} (h : ℝ → ℝ) (z : ℝ × X) : ℝ × X := (h z.1,z.2)

theorem smooth_coords {z : Pairs} (hd : z.2.2.1 ≠ z.2.2.2) : ContDiffAt ℝ ∞ coordinates z :=
  contDiffAt_fst.prodMk ((LocalPropagator.smooth_polarCoords hd).comp z contDiffAt_snd)

theorem smooth_exchangePair : ContDiff ℝ ∞ exchangePair :=
  contDiff_fst.prodMk (smooth_exchange.comp contDiff_snd)
theorem smooth_reversePolar : ContDiff ℝ ∞ reversePolar := by unfold reversePolar; fun_prop
theorem smooth_exchangePolar : ContDiff ℝ ∞ exchangePolar :=
  contDiff_fst.prodMk (smooth_reversePolar.comp contDiff_snd)

theorem smooth_reparam {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (reparam (X := X) h) :=
  (hh.comp contDiff_fst).prodMk contDiff_snd

theorem reverse_valid {z : PolarChart} (hz : CanonicalPolar.Valid z) :
    CanonicalPolar.Valid (reversePolar z) := ⟨hz.1,hz.2.1,neg_ne_zero.mpr hz.2.2⟩

theorem exchange_coordinates : exchangePolar ∘ coordinates = coordinates ∘ exchangePair := by
  funext z
  change (z.1,reversePolar (LocalPropagator.polarCoords z.2)) =
    (z.1,LocalPropagator.polarCoords (exchange z.2))
  simp only [reversePolar,LocalPropagator.polarCoords,exchange,Prod.swap,norm_smul_normalize,add_sub_cancel]
  rw [norm_sub_rev z.2.2.2 z.2.2.1, ← normalize_neg,neg_sub]

theorem exchange_twice : exchangePolar ∘ exchangePolar = id := by
  funext z
  simp [exchangePolar,reversePolar,smul_neg]

variable {W X Y Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem pull_commute {f : W → X} {g : X → Z} {j : W → Y} {l : Y → Z} (a : ThreeForm Z) {w : W}
    (he : g ∘ f = l ∘ j) (hf : ContDiffAt ℝ ∞ f w) (hg : ContDiffAt ℝ ∞ g (f w))
    (hj : ContDiffAt ℝ ∞ j w) (hl : ContDiffAt ℝ ∞ l (j w)) :
    pull f (pull g a) w = pull j (pull l a) w := by
  rw [AngularPullback.pull_comp _ (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp)),
    AngularPullback.pull_comp _ (hj.differentiableAt (by simp)) (hl.differentiableAt (by simp)),he]

/-- Symmetrize the end correction after reparametrizing its time. -/
def timed {p : SmoothLoop} (u v : Propagator p) (h : ℝ → ℝ) : ThreeForm Polars :=
  pull (reparam h) (EndTransport.form u v)

def sym (a : ThreeForm Polars) (z : Polars) := (1/2:ℝ) • (a z + pull exchangePolar a z)

theorem sym_exchange (a : ThreeForm Polars) (z : Polars) : pull exchangePolar (sym a) z = sym a z := by
  unfold sym
  rw [pull_smul,pull_add,AngularPullback.pull_comp _ (smooth_exchangePolar.differentiable (by simp) _)
    (smooth_exchangePolar.differentiable (by simp) _),exchange_twice,pull_id]
  exact congrArg ((1/2:ℝ) • ·) (add_comm ..)

theorem pair_sym_exchange (a : ThreeForm Polars) {z : Pairs} (hd : z.2.2.1 ≠ z.2.2.2) :
    pull exchangePair (ClutchingCylinder.pairForm (sym a)) z = ClutchingCylinder.pairForm (sym a) z := by
  change pull exchangePair (pull coordinates (sym a)) z = _
  have h := pull_commute (sym a) (w := z) exchange_coordinates.symm
    smooth_exchangePair.contDiffAt (smooth_coords (z := exchangePair z) hd.symm) (smooth_coords hd) smooth_exchangePolar.contDiffAt
  exact h.trans (pull_eq_of_value coordinates (sym_exchange a (coordinates z)))

variable {p : SmoothLoop}

theorem timed_regular (u v : Propagator p) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {z : Polars}
    (hz : CanonicalPolar.Valid z.2) : ContDiffAt ℝ ∞ (timed u v h) z ∧ extDeriv (timed u v h) z = 0 := by
  obtain ⟨hs,hd⟩ := EndTransport.form_regular u v (z := reparam h z) hz
  exact ⟨AngularPullback.contDiffAt_pull (smooth_reparam hh).contDiffAt hs,
    closed_pull (smooth_reparam hh).contDiffAt hs hd⟩

theorem sym_regular (a : ThreeForm Polars) (ha : ∀ z : Polars, CanonicalPolar.Valid z.2 →
    ContDiffAt ℝ ∞ a z ∧ extDeriv a z = 0) {z : Polars} (hz : CanonicalPolar.Valid z.2) :
    ContDiffAt ℝ ∞ (sym a) z ∧ extDeriv (sym a) z = 0 := by
  obtain ⟨hs,hd⟩ := ha z hz
  obtain ⟨hr,hdr⟩ := ha (exchangePolar z) (reverse_valid hz)
  have ht := AngularPullback.contDiffAt_pull smooth_exchangePolar.contDiffAt hr
  refine ⟨(contDiffAt_const (c := (1/2:ℝ))).smul (hs.add ht),?_⟩
  unfold sym
  refine (extDeriv_fun_smul (x := z) (1/2:ℝ) (fun w ↦ a w + pull exchangePolar a w)).trans ?_
  rw [extDeriv_fun_add (hs.differentiableAt (by simp)) (ht.differentiableAt (by simp)),
    hd,closed_pull smooth_exchangePolar.contDiffAt hr hdr,add_zero,smul_zero]

theorem coords_valid {z : Pairs} (hq : z.2.1 ∈ square) (hd : z.2.2.1 ≠ z.2.2.2) :
    CanonicalPolar.Valid (coordinates z).2 := ⟨hq,norm_nonneg _,(normalize_eq_zero_iff _).not.mpr (sub_ne_zero.mpr hd.symm)⟩

theorem timed_pair_far (u v : Propagator p) (h : ℝ → ℝ) {z : Pairs} (hq : z.2.1 ∈ square)
    (hd : z.2.2.1 ≠ z.2.2.2) (hR : EndTransport.radiusBound u v < ExteriorModel.extent z.2) :
    timed u v h (coordinates z) = 0 := Prism.pull_eq_zero (EndTransport.form_far u v (h z.1) hq hd hR)

theorem sym_pair_far (u v : Propagator p) (h : ℝ → ℝ) {z : Pairs} (hq : z.2.1 ∈ square)
    (hd : z.2.2.1 ≠ z.2.2.2) (hR : EndTransport.radiusBound u v < ExteriorModel.extent z.2) :
    ClutchingCylinder.pairForm (sym (timed u v h)) z = 0 := by
  have hs : EndTransport.radiusBound u v < ExteriorModel.extent (exchangePair z).2 := by
    simpa only [ExteriorModel.extent,exchangePair,exchange,Prod.swap,max_comm ‖z.2.2.2‖ ‖z.2.2.1‖] using hR
  have hr : timed u v h (exchangePolar (coordinates z)) = 0 := by
    rw [show exchangePolar (coordinates z) = coordinates (exchangePair z) from congrFun exchange_coordinates z]
    exact timed_pair_far u v h hq hd.symm hs
  apply Prism.pull_eq_zero (f := coordinates)
  change (1/2:ℝ) • (timed u v h (coordinates z) + Prism.pull exchangePolar (timed u v h) (coordinates z)) = 0
  rw [timed_pair_far u v h hq hd hR,Prism.pull_eq_zero hr,add_zero,smul_zero]

theorem timed_collision (u v : Propagator p) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    {w : Pairs} (hq : w.2.1 ∈ square) (hu : w.2.2.2 ≠ 0) :
    pull EndTransport.cylCollision (timed u v h) w = 0 := by
  have he : reparam h ∘ EndTransport.cylCollision = EndTransport.cylCollision ∘ reparam h := rfl
  exact (pull_commute _ he EndTransport.smooth_cylCollision.contDiffAt (smooth_reparam hh).contDiffAt
    (smooth_reparam hh).contDiffAt EndTransport.smooth_cylCollision.contDiffAt).trans
    (Prism.pull_eq_zero (EndTransport.form_collision u v (w := reparam h w) hq hu))

theorem timed_side (u v : Propagator p) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (i : Fin 4)
    {w : ℝ × CanonicalPolar.SidePolar} (ht : w.2.1 ∈ Icc 0 1) (hr : 0 ≤ w.2.2.2.1) (hu : w.2.2.2.2 ≠ 0) :
    pull (EndTransport.cylSide i) (timed u v h) w = 0 := by
  have he : reparam h ∘ EndTransport.cylSide i = EndTransport.cylSide i ∘ reparam h := rfl
  exact (pull_commute _ he (EndTransport.smooth_cylSide i).contDiffAt (smooth_reparam hh).contDiffAt
    (smooth_reparam hh).contDiffAt (EndTransport.smooth_cylSide i).contDiffAt).trans
    (Prism.pull_eq_zero (EndTransport.form_side u v i (w := reparam h w) ht hr hu))

def negateDirection (w : Pairs) : Pairs := (w.1,w.2.1,w.2.2.1,-w.2.2.2)
def reverseSide (w : ℝ × CanonicalPolar.SidePolar) : ℝ × CanonicalPolar.SidePolar :=
  (w.1,w.2.1,w.2.2.1+w.2.2.2.1 • w.2.2.2.2,w.2.2.2.1,-w.2.2.2.2)

theorem smooth_negateDirection : ContDiff ℝ ∞ negateDirection := by unfold negateDirection; fun_prop
theorem smooth_reverseSide : ContDiff ℝ ∞ reverseSide := by unfold reverseSide; fun_prop

theorem sym_collision_raw (u v : Propagator p) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    {w : Pairs} (hq : w.2.1 ∈ square) (hu : w.2.2.2 ≠ 0) :
    pull EndTransport.cylCollision (sym (timed u v h)) w = 0 := by
  have he : exchangePolar ∘ EndTransport.cylCollision = EndTransport.cylCollision ∘ negateDirection := by
    funext z; simp [exchangePolar,EndTransport.cylCollision,CanonicalPolar.collision,reversePolar,negateDirection]
  unfold sym
  rw [pull_smul,pull_add,timed_collision u v hh hq hu,
    pull_commute _ he EndTransport.smooth_cylCollision.contDiffAt smooth_exchangePolar.contDiffAt
      smooth_negateDirection.contDiffAt EndTransport.smooth_cylCollision.contDiffAt,
    show pull negateDirection (pull EndTransport.cylCollision (timed u v h)) w = 0 from
      Prism.pull_eq_zero (timed_collision u v hh (w := negateDirection w) hq (neg_ne_zero.mpr hu)),
    zero_add,smul_zero]

theorem sym_side_raw (u v : Propagator p) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (i : Fin 4)
    {w : ℝ × CanonicalPolar.SidePolar} (ht : w.2.1 ∈ Icc 0 1) (hr : 0 ≤ w.2.2.2.1) (hu : w.2.2.2.2 ≠ 0) :
    pull (EndTransport.cylSide i) (sym (timed u v h)) w = 0 := by
  have he : exchangePolar ∘ EndTransport.cylSide i = EndTransport.cylSide i ∘ reverseSide := rfl
  unfold sym
  rw [pull_smul,pull_add,timed_side u v hh i ht hr hu,
    pull_commute _ he (EndTransport.smooth_cylSide i).contDiffAt smooth_exchangePolar.contDiffAt
      smooth_reverseSide.contDiffAt (EndTransport.smooth_cylSide i).contDiffAt,
    show pull reverseSide (pull (EndTransport.cylSide i) (timed u v h)) w = 0 from
      Prism.pull_eq_zero (timed_side u v hh i (w := reverseSide w) ht hr (neg_ne_zero.mpr hu)),
    zero_add,smul_zero]

def normDirection (z : Pairs) : Pairs := (z.1,z.2.1,z.2.2.1,normalize z.2.2.2)
def collisionMap (z : Pairs) : Polars := (z.1,z.2.1,z.2.2.1,0,normalize z.2.2.2)

theorem sym_collision (u v : Propagator p) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    {w : Pairs} (hq : w.2.1 ∈ square) (hu : w.2.2.2 ≠ 0) :
    pull collisionMap (sym (timed u v h)) w = 0 := by
  have hn := (AngularPullback.smooth_normalize hu).comp w (f := fun z : Pairs ↦ z.2.2.2) (by fun_prop)
  have hs : ContDiffAt ℝ ∞ normDirection w := by unfold normDirection; fun_prop
  change pull (EndTransport.cylCollision ∘ normDirection) _ w = 0
  rw [← AngularPullback.pull_comp _ (hs.differentiableAt (by simp)) (EndTransport.smooth_cylCollision.differentiable (by simp) _)]
  exact Prism.pull_eq_zero (sym_collision_raw u v hh (w := normDirection w) hq ((normalize_eq_zero_iff _).not.mpr hu))

def sideMap (i : Fin 4) (w : ℝ × ℝ × E × E) : Pairs := (w.1,PairFormRegion.side i w.2)
def sideCoords (w : ℝ × ℝ × E × E) : ℝ × CanonicalPolar.SidePolar :=
  (w.1,w.2.1,w.2.2.1,‖w.2.2.2-w.2.2.1‖,normalize (w.2.2.2-w.2.2.1))

theorem smooth_sideMap (i : Fin 4) : ContDiff ℝ ∞ (sideMap i) :=
  contDiff_fst.prodMk ((PairPrimitives.smooth_side i).comp contDiff_snd)

theorem smooth_sideCoords {w : ℝ × ℝ × E × E} (hd : w.2.2.1 ≠ w.2.2.2) : ContDiffAt ℝ ∞ sideCoords w := by
  have h : ContDiff ℝ ∞ (fun z : ℝ × ℝ × E × E ↦ z.2.2.2-z.2.2.1) := by fun_prop
  have hn := (AngularPullback.smooth_normalize (sub_ne_zero.mpr hd.symm)).comp w h.contDiffAt
  have hr := h.contDiffAt.norm ℝ (sub_ne_zero.mpr hd.symm)
  unfold sideCoords
  fun_prop

theorem sym_side (u v : Propagator p) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (i : Fin 4)
    {w : ℝ × ℝ × E × E} (ht : w.2.1 ∈ Icc 0 1) (hd : w.2.2.1 ≠ w.2.2.2) :
    pull (sideMap i) (ClutchingCylinder.pairForm (sym (timed u v h))) w = 0 := by
  have he : coordinates ∘ sideMap i = EndTransport.cylSide i ∘ sideCoords := rfl
  change pull (sideMap i) (pull coordinates _) w = 0
  rw [pull_commute _ he (smooth_sideMap i).contDiffAt (smooth_coords (z := sideMap i w) hd)
    (smooth_sideCoords hd) (EndTransport.smooth_cylSide i).contDiffAt]
  exact Prism.pull_eq_zero (sym_side_raw u v hh i (w := sideCoords w) ht (norm_nonneg _)
    ((normalize_eq_zero_iff _).not.mpr (sub_ne_zero.mpr hd.symm)))

def endCoords (b : ℝ) (z : PairChart) : Polars := (b,LocalPropagator.polarCoords z)
def endValue (b : ℝ) (a : ThreeForm Polars) : ThreeForm PairChart := pull (endCoords b) a

theorem smooth_endCoords (b : ℝ) {z : PairChart} (hd : z.2.1 ≠ z.2.2) : ContDiffAt ℝ ∞ (endCoords b) z :=
  contDiffAt_const.prodMk (LocalPropagator.smooth_polarCoords hd)

theorem endValue_eq (b : ℝ) (a : ThreeForm Polars) {z : PairChart} (hd : z.2.1 ≠ z.2.2) :
    pull (Prod.mk b) (ClutchingCylinder.pairForm a) z = endValue b a z :=
  AngularPullback.pull_comp a (hasFDerivAt_prodMk_right b z).differentiableAt ((smooth_coords (z := (b,z)) hd).differentiableAt (by simp))

theorem endValue_sym (b : ℝ) (a : ThreeForm Polars) {z : PairChart} (hd : z.2.1 ≠ z.2.2) :
    endValue b (sym a) z = (1/2:ℝ) • (endValue b a z + pull exchange (endValue b a) z) := by
  have he : exchangePolar ∘ endCoords b = endCoords b ∘ exchange := funext fun w ↦ congrFun exchange_coordinates (b,w)
  unfold endValue sym
  rw [pull_smul,pull_add,pull_commute _ he (smooth_endCoords b hd) smooth_exchangePolar.contDiffAt
    smooth_exchange.contDiffAt (smooth_endCoords b (z := exchange z) hd.symm)]

theorem timed_start_value (u v : Propagator p) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {b : ℝ} (hb : h b = 0)
    {z : PairChart} (hq : z.1 ∈ square) (hd : z.2.1 ≠ z.2.2) :
    endValue b (timed u v h) z = interior u.form z - interior v.form z := by
  let j := reparam h ∘ endCoords b
  have hs : ContDiffAt ℝ ∞ j z := (smooth_reparam hh).contDiffAt.comp z (smooth_endCoords b hd)
  change pull (endCoords b) (pull (reparam h) _) z = _
  rw [AngularPullback.pull_comp _ ((smooth_endCoords b hd).differentiableAt (by simp))
    ((smooth_reparam hh).differentiable (by simp) _)]
  change pull j _ z = _
  rw [pull_eq_of_value j (EndTransport.form_start u v (z := j z) hb (coords_valid (z := (b,z)) hq hd)),
    AngularPullback.pull_comp _ (hs.differentiableAt (by simp)) differentiableAt_snd]
  change pull LocalPropagator.polarCoords (fun x ↦ CanonicalPolar.canonical u.form x - CanonicalPolar.canonical v.form x) z = _
  rw [pull_sub]
  exact congrArg₂ (· - ·) (CanonicalPolar.interior_canonical u.form hd) (CanonicalPolar.interior_canonical v.form hd)

theorem timed_finish_value (u v : Propagator p) {h : ℝ → ℝ} {b : ℝ} (hb : h b = 1) (z : PairChart) :
    endValue b (timed u v h) z = 0 :=
  Prism.pull_eq_zero (Prism.pull_eq_zero (EndTransport.form_finish u v (z := reparam h (endCoords b z)) hb))

theorem sym_start_value (u v : Propagator p) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {b : ℝ} (hb : h b = 0)
    {z : PairChart} (hq : z.1 ∈ square) (hd : z.2.1 ≠ z.2.2) :
    endValue b (sym (timed u v h)) z = interior u.form z - interior v.form z := by
  rw [endValue_sym b _ hd,timed_start_value u v hh hb hq hd,
    pull_eq_of_value exchange (β := fun x ↦ interior u.form x - interior v.form x)
      (timed_start_value u v hh hb (z := exchange z) hq hd.symm),pull_sub,
    show pull exchange (interior u.form) z = _ from u.symmetric z hq hd,
    show pull exchange (interior v.form) z = _ from v.symmetric z hq hd]
  module

theorem sym_finish_value (u v : Propagator p) {h : ℝ → ℝ} {b : ℝ} (hb : h b = 1)
    {z : PairChart} (hd : z.2.1 ≠ z.2.2) : endValue b (sym (timed u v h)) z = 0 := by
  rw [endValue_sym b _ hd,timed_finish_value u v hb,
    show pull exchange (endValue b (timed u v h)) z = 0 from Prism.pull_eq_zero (timed_finish_value u v hb (exchange z)),
    add_zero,smul_zero]

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CylinderExchange
