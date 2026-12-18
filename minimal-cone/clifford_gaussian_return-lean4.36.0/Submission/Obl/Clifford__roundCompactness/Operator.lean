import Submission.Obl.Clifford__roundCompactness.Extract

/-! The rescaled equation and its linearization. The patch controls the
coefficients. Strict differentiability controls the rescaled lower order
term when both the amplitude and the point vary. -/

open Filter hiding principal
open CliffordGaussianReturn
open Submission.Lib.CliffordRound Submission.Lib.CliffordSobolev
open Submission.Lib.CliffordRotations
open scoped Topology ContDiff
noncomputable section

namespace Submission.Obl.Clifford__roundCompactness

open Asymptotics in
theorem differenceQuotient {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → ℝ} {c d : ℕ → V} {x y : V} {a : ℕ → ℝ}
    (hF : ContDiffAt ℝ ∞ F x) (hc : Tendsto c atTop (𝓝 x)) (hd : Tendsto d atTop (𝓝 y))
    (ha : Tendsto a atTop (𝓝[>] (0 : ℝ))) :
    Tendsto (fun i => (a i)⁻¹ * (F (c i + a i • d i) - F (c i))) atTop
      (𝓝 (fderiv ℝ F x y)) := by
  have hs := hF.hasStrictFDerivAt (hF.differentiableAt (by simp)).hasFDerivAt (by simp)
  have he : Tendsto (fun i => c i + a i • d i) atTop (𝓝 x) := by
    simpa using hc.add ((ha.mono_right nhdsWithin_le_nhds).smul hd)
  have h := hs.isLittleO.comp_tendsto (he.prodMk_nhds hc)
  simp only [Function.comp_def,add_sub_cancel_left,map_smul,smul_eq_mul] at h
  have hb : (fun i => a i • d i) =O[atTop] a := by
    simpa using (isBigO_refl a atTop).smul (hd.isBigO_one ℝ)
  have ht := (h.trans_isBigO hb).tendsto_div_nhds_zero
  have hl := ht.add (((fderiv ℝ F x).continuous.tendsto _).comp hd)
  rw [zero_add] at hl
  apply hl.congr'
  filter_upwards [ha.eventually self_mem_nhdsWithin] with i hi
  have hn : a i ≠ 0 := (show 0 < a i from hi).ne'
  simp only [Function.comp_apply]
  field_simp
  ring

variable {k : ℕ} {Q : Operator k} {P : Patch Q} {a b : ℝ} {u v : Fn k}

def InPatch (P : Patch Q) (a b : ℝ) (u : Fn k) : Prop :=
  ∀ p ∈ shell k, input a b u p ∈ P.K

theorem inPatch (ha : 0 < a) (ha' : a ≤ P.radius) (hb : |b| ≤ a) (hu : UnitBall u) :
    InPatch P a b u := by
  have h : Data P (fun _ : Unit => a) (fun _ => b) (fun _ => u) :=
    ⟨fun _ => ha, fun _ => ha', fun _ => hb, fun _ => hu⟩
  exact h.increment.end_mem ()

theorem center_mem (P : Patch Q) {p : Pt k} (hp : p ∈ shell k) : center p ∈ P.K := by
  simpa using P.mem p hp 0 (by simpa using P.pos.le)

theorem zeroPatch (P : Patch Q) (u : Fn k) : InPatch P 0 0 u := by
  intro p hp
  simpa [input] using center_mem P hp

def scaled (Q : Operator k) (a b : ℝ) (u : Fn k) : Fn k :=
  principal (matrix Q a b u) u + lower Q a b u

def tangent (Q : Operator k) (a b : ℝ) (u v : Fn k) : Fn k :=
  principal (matrix Q a b u) v + drift Q a b u v

theorem variation_smooth (hu : Angular.smooth u) (b : ℝ) (p : Pt k) (hp : p ∈ shell k) :
    ContDiffAt ℝ ∞ (variation b u) p :=
  contDiffAt_const.prodMk (contDiffAt_const.prodMk
    ((hu p hp).prodMk (contDiffAt_pi.mpr fun j => hu.rot j p hp)))

theorem input_smooth (hu : Angular.smooth u) (a b : ℝ) (p : Pt k) (hp : p ∈ shell k) :
    ContDiffAt ℝ ∞ (input a b u) p :=
  (show ContDiffAt ℝ ∞ (center (k := k)) p by unfold center; fun_prop).add
    ((contDiffAt_const (c := a)).fun_smul (variation_smooth hu b p hp))

theorem InPatch.principal (h : InPatch P a b u) (hu : Angular.smooth u)
    (hv : Angular.smooth v) : Angular.smooth (principal (matrix Q a b u) v) :=
  principal_sm (fun i j p hp => (A_entry P i j _ (h p hp)).comp p
    (input_smooth hu a b p hp)) hv

theorem InPatch.scaled (h : InPatch P a b u) (hu : Angular.smooth u) :
    ContinuousOn (scaled Q a b u) (shell k) := by
  intro p hp
  have h1 := (P.safe _ (h p hp)).2.1.comp p (input_smooth hu a b p hp)
  have h0 := (P.safe _ (center_mem P hp)).2.1.comp p
    (show ContDiffAt ℝ ∞ (center (k := k)) p by unfold center; fun_prop)
  have hl : ContDiffAt ℝ ∞ (lower Q a b u) p :=
    (contDiffAt_const (c := a⁻¹)).smul (h1.sub h0)
  exact (((h.principal hu hu) p hp).add hl).continuousAt.continuousWithinAt

theorem InPatch.tangent (h : InPatch P a b u) (hu : Angular.smooth u)
    (hv : Angular.smooth v) : ContinuousOn (tangent Q a b u v) (shell k) := by
  have along_sm {G : Args k → ℝ} (hG : ∀ z ∈ P.K, ContDiffAt ℝ ∞ G z) :
      Angular.smooth (along G a b u v) := by
    intro p hp
    exact (((hG _ (h p hp)).fderiv_right (by simp)).comp p
      (input_smooth hu a b p hp)).clm_apply (variation_smooth hv 0 p hp)
  have hA := smooth_sum fun i => smooth_sum fun j =>
    smooth_mul (along_sm (G := entry Q i j) (A_entry P i j))
      (smooth_scale a ((hu.rot j).rot i))
  have hB := along_sm (G := Q.B) fun z hz => (P.safe z hz).2.1
  intro p hp
  exact (((h.principal hu hv) p hp).add ((hA p hp).add (hB p hp))).continuousAt.continuousWithinAt

variable {U V : ℕ → Fn k} {A B : ℕ → ℝ}
  {s : ℕ → ℕ} {p : Pt k} {x : ℕ → Pt k}

theorem WordLimit.variationLimit (hu : WordLimit U u) (hb : Tendsto B atTop (𝓝 b))
    (hs : Tendsto s atTop atTop) (hp : p ∈ shell k)
    (hx : ∀ i, x i ∈ shell k) (hx' : Tendsto x atTop (𝓝 p)) :
    Tendsto (fun i => variation (B (s i)) (U (s i)) (x i)) atTop (𝓝 (variation b u p)) := by
  have ht : Tendsto (fun i => fun j => rot j (U (s i)) (x i)) atTop
      (𝓝 (fun j => rot j u p)) :=
    tendsto_pi_nhds.mpr fun j => hu [j] s hs p hp x hx hx'
  exact (hb.comp hs).prodMk_nhds (tendsto_const_nhds.prodMk_nhds
    ((hu [] s hs p hp x hx hx').prodMk_nhds ht))

theorem centerLimit (hx' : Tendsto x atTop (𝓝 p)) :
    Tendsto (fun i => center (x i)) atTop (𝓝 (center p)) :=
  (show Continuous (center (k := k)) by unfold center; fun_prop).continuousAt.tendsto.comp hx'

theorem WordLimit.inputLimit (hu : WordLimit U u) (ha : Tendsto A atTop (𝓝 a))
    (hb : Tendsto B atTop (𝓝 b)) (hs : Tendsto s atTop atTop) (hp : p ∈ shell k)
    (hx : ∀ i, x i ∈ shell k) (hx' : Tendsto x atTop (𝓝 p)) :
    Tendsto (fun i => input (A (s i)) (B (s i)) (U (s i)) (x i)) atTop
      (𝓝 (input a b u p)) :=
  (centerLimit hx').add ((ha.comp hs).smul (hu.variationLimit hb hs hp hx hx'))

theorem principalLimit (h : InPatch P a b u) (hu : WordLimit U u) (hv : WordLimit V v)
    (ha : Tendsto A atTop (𝓝 a)) (hb : Tendsto B atTop (𝓝 b)) :
    Moving (fun i => principal (matrix Q (A i) (B i) (U i)) (V i))
      (principal (matrix Q a b u) v) := by
  intro s hs p hp x hx hx'
  have hin := hu.inputLimit ha hb hs hp hx hx'
  simp only [principal, Finset.sum_apply, Pi.mul_apply]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  exact ((A_entry P i j _ (h p hp)).continuousAt.tendsto.comp hin).mul
    (hv [i,j] s hs p hp x hx hx')

theorem tangentLimit (h : InPatch P a b u) (hu : WordLimit U u) (hv : WordLimit V v)
    (ha : Tendsto A atTop (𝓝 a)) (hb : Tendsto B atTop (𝓝 b)) :
    Moving (fun i => tangent Q (A i) (B i) (U i) (V i)) (tangent Q a b u v) := by
  intro s hs p hp x hx hx'
  have hin := hu.inputLimit ha hb hs hp hx hx'
  have hd {G : Args k → ℝ} (hG : ContDiffAt ℝ ∞ G (input a b u p)) :
      Tendsto (fun i => along G (A (s i)) (B (s i)) (U (s i)) (V (s i)) (x i)) atTop
        (𝓝 (along G a b u v p)) := by
    have ht : ContinuousAt (fderiv ℝ G) (input a b u p) :=
      (hG.fderiv_right (m := ∞) (by simp)).continuousAt
    have hev : Continuous (fun z : (Args k →L[ℝ] ℝ) × Args k => z.1 z.2) := by fun_prop
    exact (hev.tendsto _).comp ((ht.tendsto.comp hin).prodMk_nhds (hv.variationLimit (B := fun _ => 0)
      tendsto_const_nhds hs hp hx hx'))
  have hpr := principalLimit h hu hv ha hb s hs p hp x hx hx'
  simp only [tangent, drift, Pi.add_apply, Finset.sum_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  refine hpr.add (Tendsto.add ?_ (hd (P.safe _ (h p hp)).2.1))
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  exact (hd (G := entry Q i j) (A_entry P i j _ (h p hp))).mul
    ((ha.comp hs).mul (hu [i,j] s hs p hp x hx hx'))

theorem scaledFixedLimit (h : InPatch P a b u) (hu : WordLimit U u) :
    Moving (fun i => scaled Q a b (U i)) (scaled Q a b u) := by
  intro s hs p hp x hx hx'
  have hin := hu.inputLimit (A := fun _ => a) (B := fun _ => b)
    tendsto_const_nhds tendsto_const_nhds hs hp hx hx'
  have hpr := principalLimit (A := fun _ => a) (B := fun _ => b) h hu hu
    tendsto_const_nhds tendsto_const_nhds s hs p hp x hx hx'
  have h1 := (P.safe _ (h p hp)).2.1.continuousAt.tendsto.comp hin
  have h0 := (P.safe _ (center_mem P hp)).2.1.continuousAt.tendsto.comp (centerLimit hx')
  exact hpr.add ((tendsto_const_nhds (x := a⁻¹)).smul (h1.sub h0))

theorem scaledZeroLimit (P : Patch Q) (hu : WordLimit U u)
    (ha : Tendsto A atTop (𝓝[>] (0 : ℝ))) (hb : Tendsto B atTop (𝓝 0)) :
    Moving (fun i => scaled Q (A i) (B i) (U i)) (tangent Q 0 0 u u) := by
  intro s hs p hp x hx hx'
  have hpr := principalLimit (zeroPatch P u) hu hu (ha.mono_right nhdsWithin_le_nhds)
    hb s hs p hp x hx hx'
  have hd := differenceQuotient (P.safe _ (center_mem P hp)).2.1 (centerLimit hx')
    (hu.variationLimit hb hs hp hx hx') (ha.comp hs)
  have h0 : drift Q 0 0 u u p = fderiv ℝ Q.B (center p) (variation 0 u p) := by
    simp [drift,along,input]
  rw [tangent,Pi.add_apply,h0]
  exact hpr.add hd

end Submission.Obl.Clifford__roundCompactness
