import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordStripDrive
import Submission.Obl.Clifford__gaussianDriveClosed.Bounds
import Submission.Obl.Clifford__stripDriveClosed
import Submission.Obl.Clifford__stripCompactness.Assembly

/-!
# Closedness at Gaussian scale

Use the signed graph estimates to bound all amplitude derivatives on the
triangle. A single ultrafilter gives a smooth even limit of the extensions.
Since the jets there agree with the original jets on the closed triangle,
both the prescribed equation and the distance to the reference pass to the limit.
-/

open Set Filter
open scoped Topology ContDiff
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordAngular.Angular (Function2)
open Submission.Obl.Clifford__stripSelection (TwoLimit)
open Submission.Obl.Clifford__stripCompactness
open Submission.Obl.Clifford__stripDriveClosed (tendsto_defect allowance_nonneg)

namespace Submission.Obl.Clifford__gaussianDriveClosed

/-- All witnesses for one reference share a common bound at each order
after even extension from the triangle. -/
theorem extension_bounds {a f : Function2} (R : Reference 1 a f)
    {A : ℕ → Function2} {τ : ℕ → ℝ} (ht : ∀ i, τ i ∈ Icc (0:ℝ) 1)
    (ha : ∀ i, Amplitude (A i)) (hn : ∀ i, Near a (A i) (1 - τ i))
    (hs : ∀ i, Solves 1 f (τ i) (A i)) (n : ℕ) :
    ∃ B : ℝ, ∀ i x, ‖iteratedFDeriv ℝ n (Ext (A i)) x‖ ≤ B := by
  have room (i : ℕ) := R.room (A i) (ha i) (by
    intro j hj p hp
    exact (hn i j hj p hp).trans (mul_le_mul_of_nonneg_right
      (sub_le_self _ (ht i).1) (allowance_nonneg j)))
  choose S he hG using fun i => Sheet.of_witness (ha i) (room i).1 (room i).2 (hs i)
  have hb := Sheet.amplitude_jets (s := fun v : ℕ × domain => S v.1)
    (f := f) ⟨R.smooth,R.odd⟩ (fun v => ht v.1) (fun v => hG v.1)
    (w := fun v => v.2.val) (fun v => v.2.property) n
  obtain ⟨B,_,hB⟩ := hb.together
  obtain ⟨C,_,hC⟩ := Ext_bound n
  refine ⟨C * B,fun i => hC _ (ha i).1 B ?_ n le_rfl⟩
  intro j hj p hp
  rw [← ((he i p hp).iteratedFDeriv ℝ j).eq_of_nhds]
  exact hB j hj (i,⟨p,hp⟩)

/-- A limit along an ultrafilter preserves all jets on the triangle. -/
theorem amplitude_limit (u : Ultrafilter ℕ) {A : ℕ → Function2} (ha : ∀ i, Amplitude (A i))
    (hb : ∀ n : ℕ, ∃ B : ℝ, ∀ i x, ‖iteratedFDeriv ℝ n (Ext (A i)) x‖ ≤ B) :
    ∃ F, Amplitude F ∧ ∀ j : ℕ, ∀ p ∈ domain,
      Tendsto (fun i => iteratedFDeriv ℝ j (A i) p) u (𝓝 (iteratedFDeriv ℝ j F p)) := by
  let P := fun i => Ext (A i)
  have hP : ∀ i, ContDiff ℝ ∞ (P i) := fun i => Ext_smooth (ha i).1
  obtain ⟨F,hF,hlim⟩ := smooth_limit u hP fun j => by
    obtain ⟨B,hB⟩ := hb j
    exact ⟨B,Eventually.of_forall hB⟩
  have htwo (x) : TwoLimit (u : Filter ℕ) P F (fun _ => x) x :=
    ⟨Eventually.of_forall fun i => ((hP i).of_le two_le_infty).contDiffAt,
      (hF.of_le two_le_infty).contDiffAt,fun j _ => tlu_tendsto_at (hlim j) x⟩
  refine ⟨F,⟨hF,fun r q => ?_⟩,fun j p hp => ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (htwo (r,-q)).value (htwo (r,q)).value
      (Eventually.of_forall fun i => Ext_even (A i) r q)
  · exact (tlu_tendsto_at (hlim j) p).congr' (Eventually.of_forall fun i =>
      eqOn_iteratedFDeriv (hP i) (ha i).1 (fun _ hx => Ext_eq (ha i).2 hx) j hp)

end Submission.Obl.Clifford__gaussianDriveClosed

open Submission.Obl.Clifford__gaussianDriveClosed

theorem Submission.Clifford.gaussianDriveClosed : ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference 1 a f → IsClosed (Submission.Lib.CliffordStripDrive.reachable 1 a f) := by
  intro a f R
  apply IsSeqClosed.isClosed
  intro τ t hτ ht
  have hI : ∀ i, τ i ∈ Icc (0:ℝ) 1 := fun i => (hτ i).1
  choose A ha hn hs using fun i => (hτ i).2
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hu : Tendsto τ u (𝓝 t) := ht.mono_left (Ultrafilter.of_le _)
  obtain ⟨F,hF,hlim⟩ := amplitude_limit u ha (extension_bounds R hI ha hn hs)
  refine ⟨isClosed_Icc.mem_of_tendsto ht (Eventually.of_forall hI),F,hF,?_,?_⟩
  · intro j hj p hp
    exact le_of_tendsto_of_tendsto' ((hlim j p hp).sub_const _).norm
      ((hu.const_sub 1).mul_const (allowance j)) (fun i => hn i j hj p hp)
  · intro p hp
    have h : TwoLimit (u : Filter ℕ) A F (fun _ => p) p :=
      ⟨Eventually.of_forall fun i => ((ha i).1.of_le two_le_infty).contDiffAt,
        (hF.1.of_le two_le_infty).contDiffAt,fun j _ => hlim j p hp⟩
    exact tendsto_nhds_unique_of_eventuallyEq
      (tendsto_defect 1 R.smooth.continuous ((abs_nonneg _).trans hp.1) hu h)
      tendsto_const_nhds (Eventually.of_forall fun i => hs i p hp)
