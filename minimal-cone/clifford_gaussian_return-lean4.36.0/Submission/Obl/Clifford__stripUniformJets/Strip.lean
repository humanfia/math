import Submission.Obl.Clifford__stripUniformJets.Maximum
import Submission.Lib.CliffordWindowChart

/-! # Smooth triangle charts

Extend the amplitude while preserving its germ on the triangle. The physical
region is exactly its image under (r,q) ↦ (r,qA). The slope margin controls
the inverse chart and hence the first three derivatives of the angular graph.
-/

open CliffordGaussianReturn Filter Set
open scoped Topology ContDiff
open Submission.Lib Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordSamples (Word partials basis coord)
open Submission.Lib.CliffordJacobi (space timeDir dir dir_dir)
open Submission.Lib.CliffordRim Submission.Lib.CliffordRimJets Submission.Lib.CliffordCollarForm
open Submission.Obl.Clifford__collarJetBounds
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__stripUniformJets
open CliffordAngular.Angular CliffordTriangle.Triangle
open CliffordStripTrials (Low)
open CliffordStationary (mass)
open CliffordPolynomial (lift)
open CliffordPolynomial (embed)
variable {c M l : ℝ} {ι : Type}

abbrev Tri := CliffordStripTrials.domain
abbrev Plane := ℝ × ℝ

def Phys (G : Function2) (w : Plane) : Prop := w.1 ≤ 1 ∧ |G w| ≤ w.1 - w.2^2

structure Sol (c M : ℝ) where
  l : ℝ
  A : Function2
  G : Function2
  Y : Plane → Plane
  data : Data A
  lower : ∀ p ∈ Tri, c ≤ A p
  slope : ∀ p ∈ Tri, c ≤ dt (time A) p
  upper : ∀ p ∈ Tri, |p.2| * A p ^ 2 ≤ 1 - c
  bounds : ∀ j : ℕ, j ≤ 3 → ∀ p ∈ Tri, ‖iteratedFDeriv ℝ j A p‖ ≤ M
  sg : ContDiff ℝ ∞ G
  sy : ContDiff ℝ ∞ Y
  inv : ∀ z, Y (chart A z) = z
  he : ∀ z, G (chart A z) = target A z
  sol : Equation l A

namespace Sol

theorem make {A : Function2} (hc : 0 < c) (ha : ContDiff ℝ ∞ A) (h : Low c M l A) :
    ∃ s : Sol c M, s.l = l ∧ ∀ p ∈ Tri, s.A =ᶠ[𝓝 p] A := by
  have hh : CliffordWindowChart.LocalChart A :=
    ⟨fun _ _ => Eventually.of_forall fun _ => ha.contDiffAt,h.margins.even,
      fun p hp => hc.trans_le (h.margins.slope p hp)⟩
  obtain ⟨B,hb,he⟩ := hh.extend fun r q hq hr =>
    (h.margins.upper (r,q) ⟨hq,hr⟩).trans_lt (sub_lt_self _ hc)
  obtain ⟨G,hg,hg'⟩ := exists_G hb
  obtain ⟨Y,hy,hy'⟩ := inverse_chart hb
  refine ⟨⟨l,B,G,Y,hb,?_,?_,?_,?_,hg,hy,hy',hg',CliffordWindowChart.equation_germ he
    h.equation⟩,rfl,he⟩
  · intro p hp; rw [(he p hp).eq_of_nhds]; exact h.margins.lower p hp
  · intro p hp
    have ht : time B =ᶠ[𝓝 p] time A := by
      filter_upwards [he p hp] with y hy using congrArg (y.2 * ·) hy
    rw [dt,ht.fderiv_eq]
    exact h.margins.slope p hp
  · intro p hp; rw [(he p hp).eq_of_nhds]; exact h.margins.upper p hp
  · intro j hj p hp; rw [((he p hp).iteratedFDeriv ℝ j).eq_of_nhds]; exact h.bounds j hj p hp

variable (s : Sol c M) {w p : Plane}

theorem phys (hp : p ∈ Tri) : Phys s.G (chart s.A p) :=
  ⟨hp.2,(domain s.data s.he _ _ hp.2).mpr hp.1⟩

theorem right (w : Plane) : chart s.A (s.Y w) = w := by
  obtain ⟨p,rfl⟩ := chart_surjective s.data w
  rw [s.inv]

theorem pre (hw : Phys s.G w) : s.Y w ∈ Tri := by
  obtain ⟨⟨r,q⟩,rfl⟩ := chart_surjective s.data w
  rw [s.inv]
  exact ⟨(domain s.data s.he r q hw.1).mp hw.2,hw.1⟩

theorem first (w : Plane) : (s.Y w).1 = w.1 := by
  have h := congrArg Prod.fst (s.right w)
  exact h

theorem timeY (w : Plane) : time s.A (w.1,(s.Y w).2) = w.2 := by
  rw [← s.first w,Prod.mk.eta]
  exact congrArg Prod.snd (s.right w)

theorem atY (w : Plane) : s.G w = target s.A (s.Y w) :=
  (congrArg _ (s.right w).symm).trans (s.he _)

theorem norm_tri (hp : p ∈ Tri) : ‖p‖ ≤ 1 := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ((abs_nonneg _).trans hp.1)]
  exact max_le hp.2 (hp.1.trans hp.2)

theorem norm_phys {G : Function2} (hw : Phys G w) : ‖w‖ ≤ 1 := by
  have hs : w.2^2 ≤ w.1 := by linarith [hw.2,abs_nonneg (G w)]
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ((sq_nonneg _).trans hs)]
  exact max_le hw.1 (abs_le.mpr (by constructor <;> nlinarith [hw.1]))

variable {a : ι → Sol c M} {q : ι → Plane} (hq : ∀ i, q i ∈ Tri)
include hq

theorem A_low : JB 3 q (fun i => (a i).A) :=
  ⟨fun i => (a i).data.smooth.contDiffAt,fun j hj =>
    ⟨M,fun i => (a i).bounds j hj _ (hq i)⟩⟩

theorem time_low : JB 3 q (fun i => time (a i).A) :=
  ((JB.ident (p := q) 3 ⟨1,fun i => norm_tri (hq i)⟩).pair (A_low (a := a) hq)).post
    (u := fun z : Plane × ℝ => z.1.2 * z.2) (by fun_prop)

theorem target_low : JB 3 q (fun i => target (a i).A) :=
  ((JB.ident (p := q) 3 ⟨1,fun i => norm_tri (hq i)⟩).pair (A_low (a := a) hq)).post
    (u := fun z : Plane × ℝ => z.1.2 * (1-z.1.1*z.2^2)) (by fun_prop)

omit hq

def relation (s : Sol c M) (z : Plane × ℝ) := time s.A (z.1.1,z.2) - z.1.2

theorem relation_sm : ContDiff ℝ ∞ s.relation :=
  ((time_smooth s.data).comp (contDiff_fst.fst.prodMk contDiff_snd)).sub contDiff_fst.snd

theorem relation_diff (w : Plane) :
    fderiv ℝ s.relation (w,(s.Y w).2) (0,1) = dt (time s.A) (s.Y w) := by
  let z := (w,(s.Y w).2)
  let L : Plane × ℝ →L[ℝ] Plane :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane ℝ))).prod
      (ContinuousLinearMap.snd ℝ Plane ℝ)
  let R := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane ℝ)
  have h := (((time_smooth s.data).differentiable (by simp) (L z)).hasFDerivAt.comp z
    L.hasFDerivAt).sub R.hasFDerivAt
  rw [show fderiv ℝ s.relation _ = _ from h.fderiv]
  change fderiv ℝ (time s.A) (w.1,(s.Y w).2) (0,1) - 0 = _
  rw [sub_zero,← s.first w,Prod.mk.eta]
  rfl

variable {w : ι → Plane} (hc : 0 < c) (hw : ∀ i, Phys (a i).G (w i))
include hc hw

theorem Y_low : JB 3 w (fun i => (a i).Y) := by
  have hq := fun i => (a i).pre (hw i)
  let u := fun i y => ((a i).Y y).2
  have hb : ∃ B : ℝ, ∀ i, ‖w i‖ ≤ B := ⟨1, fun i => norm_phys (hw i)⟩
  have hv : ∃ B : ℝ, ∀ i, ‖u i (w i)‖ ≤ B :=
    ⟨1,fun i => (norm_snd_le ((a i).Y (w i))).trans (norm_tri (hq i))⟩
  have hu : JB 3 w u := by
    refine JB.implicit (H := fun i => (a i).relation) hb
      (fun i => (a i).sy.snd.contDiffAt) hv
      (fun i => Eventually.of_forall fun _ => (a i).relation_sm.contDiffAt)
      (fun i => Eventually.of_forall fun _ => (a i).sy.snd.contDiffAt)
      (fun i => Eventually.of_forall fun y => sub_eq_zero.mpr ((a i).timeY y)) hc ?_ ?_
    · intro i
      rw [(a i).relation_diff]
      exact ((a i).slope _ (hq i)).trans (le_abs_self _)
    let z := fun i => (w i,u i (w i))
    have hz : JB 3 z (fun _ => id) := JB.ident 3 ⟨1,fun i => by
      rw [Prod.norm_def]
      exact max_le (norm_phys (hw i)) ((norm_snd_le ((a i).Y (w i))).trans (norm_tri (hq i)))⟩
    let L := fun z : Plane × ℝ => (z.1.1,z.2)
    have he : (fun i => L (z i)) = fun i => (a i).Y (w i) :=
      funext fun i => Prod.ext ((a i).first (w i)).symm rfl
    have ht := time_low (a := a) hq
    rw [← he] at ht
    exact (((hz.post (u := L) (by unfold L; fun_prop)).thenJ ht).pair hz).post
      (u := fun x : ℝ × Plane × ℝ => x.1 - x.2.1.2) (by fun_prop)
  refine (((JB.ident 3 hb).post (u := Prod.fst) contDiff_fst).pair hu).congr fun i =>
    Eventually.of_forall fun y => Prod.ext ((a i).first y).symm rfl

theorem G_low : JB 3 w (fun i => (a i).G) := by
  have ht := target_low (a := a) fun i => (a i).pre (hw i)
  exact ((Y_low hc hw).thenJ ht).congr fun i =>
    Eventually.of_forall fun y => ((a i).atY y).symm

omit hc hw
theorem slope_bound (c M : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ s : Sol c M, ∀ p ∈ Tri, dt (time s.A) p ≤ B := by
  let ι := Sol c M × Tri
  have hb := time_low (q := fun a : ι => a.2.val) (a := fun a : ι => a.1)
    (fun a => a.2.property)
  obtain ⟨B,hB⟩ := (hb.diff.post (u := fun f : Plane →L[ℝ] ℝ => f (0,1)) (by fun_prop)).val
  refine ⟨max 1 B,le_max_left ..,fun s p hp => ?_⟩
  have h := hB (s,⟨p,hp⟩)
  rw [Real.norm_eq_abs] at h
  exact (le_abs_self _).trans (h.trans (le_max_right ..))

end Sol
end Submission.Obl.Clifford__stripUniformJets
