import Submission.Obl.Weinstein__genericGradedActionBranches.Coupling

/-! # Rational regularity by translation in the contact direction -/

noncomputable section

namespace Submission.Obl.Weinstein__genericGradedActionBranches

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.FramedWeitzenbock
open Filter MeasureTheory Set
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  (f : Frame I M)

private theorem smooth_iterDeriv {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v) (js : List (Fin 3)) :
    ContMDiff I 𝓘(ℝ) ∞ (f.iterDeriv js v) := by
  induction js with
  | nil => exact hv
  | cons j js ih => exact frame_deriv_smooth f ih j

private theorem iterDeriv_add_smul {u v : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v) (k : ℝ) (js : List (Fin 3)) :
    f.iterDeriv js (fun y => u y + k * v y) =
      fun x => f.iterDeriv js u x + k * f.iterDeriv js v x := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    funext x
    have hs := smooth_iterDeriv f hv js
    have hk : ContMDiff I 𝓘(ℝ) ∞ (fun y => k * f.iterDeriv js v y) := contMDiff_const.mul hs
    simp only [Frame.iterDeriv, ih, frame_deriv_add f (smooth_iterDeriv f hu js) hk]
    exact congrArg (_ + ·) (deriv_const_smul (f := f) k hs j x)

/-- Every smooth one-form on a compact framed manifold has a finite bound in the
frozen fourth-order seminorm. -/
theorem exists_small_bound [CompleteSpace E] [CompactSpace M] (a : OneForm I (M := M)) :
    ∃ B : ℝ, 0 < B ∧ f.Small a B := by
  let W := {js : List (Fin 3) // js.length ≤ 4}
  let : Finite W := List.finite_length_le (Fin 3) 4
  have hb (i : Fin 3 × W) : ∃ B : ℝ, ∀ x, |f.iterDeriv i.2.1 (fun y => f.components a y i.1) x| ≤ B := by
    have hc := (smooth_iterDeriv f (Submission.Lib.ReebFlow.contMDiff_oneForm_apply a
      (f.vec i.1)) i.2.1).continuous.abs
    obtain ⟨B, hB⟩ := (isCompact_range hc).bddAbove
    exact ⟨B, fun x => hB (mem_range_self x)⟩
  choose B hB using hb
  obtain ⟨C, hC⟩ := Finite.exists_le B
  exact ⟨max 1 C, zero_lt_one.trans_le (le_max_left ..), fun j js hj x =>
    ((hB (j,⟨js,hj⟩) x).trans (hC _)).trans (le_max_right ..)⟩

theorem small_add_smul [CompleteSpace E] {a h : OneForm I (M := M)} {A B : ℝ}
    (ha : f.Small a A) (hh : f.Small h B) (k : ℝ) :
    f.Small (h + k • a) (B + |k| * A) := by
  intro j js hjs x
  change |f.iterDeriv js (fun y => f.components h y j + k * f.components a y j) x| ≤ _
  rw [iterDeriv_add_smul f (u := fun y => f.components h y j) (v := fun y => f.components a y j)
    (Submission.Lib.ReebFlow.contMDiff_oneForm_apply h (f.vec j))
    (Submission.Lib.ReebFlow.contMDiff_oneForm_apply a (f.vec j)) k js]
  exact (abs_add_le ..).trans <| add_le_add (hh j js hjs x)
    ((abs_mul ..).le.trans <| mul_le_mul_of_nonneg_left (ha j js hjs x) (abs_nonneg _))

variable [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

def RegularIrreducibles (h : OneForm I (M := M)) (r : ℝ) : Prop :=
  ∀ u : Configuration I M, Solves g h r u → u.spinor ≠ 0 → inGap g r u 1 0

/-- Countably many translated parameters simultaneously avoid a null set. -/
theorem exists_regular_shift {P : ℝ → Prop} (hp : ∀ᵐ r : ℝ, P r) {l b : ℝ} (hlb : l < b) :
    ∃ t ∈ Ioo l b, ∀ q : ℚ, P ((q : ℝ) + t) := by
  have hq (q : ℚ) : ∀ᵐ t : ℝ, P ((q : ℝ) + t) :=
    (measurePreserving_add_left volume (q : ℝ)).quasiMeasurePreserving.ae hp
  exact Measure.exists_mem_of_measure_ne_zero_of_ae (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hlb)).ne'
    (ae_restrict_of_ae (ae_all_iff.2 hq))

/-- It suffices that almost every real scale above one is regular for a single
perturbation in the smaller ball. Translating that perturbation makes every required
rational fiber regular. The translation can be chosen arbitrarily small. -/
theorem rational_regular_of_ae [CompleteSpace E] [CompactSpace M]
    {h : OneForm I (M := M)} {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hsmall : g.frame.Small h (ε/2)) (hreg : ∀ᵐ r : ℝ, 1 < r → RegularIrreducibles g h r) :
    ∃ t ∈ Ioo 0 η, g.frame.Small (h + (-(t/2)) • a) ε ∧
      ∀ q : ℚ, 1 < (q : ℝ) → RegularIrreducibles g (h + (-(t/2)) • a) q := by
  obtain ⟨B, hB, hb⟩ := exists_small_bound g.frame a
  obtain ⟨t, ht, hgood⟩ := exists_regular_shift hreg (lt_min hη (div_pos hε hB))
  obtain ⟨ht0, ht'⟩ := ht
  have htB := (lt_div_iff₀ hB).mp (ht'.trans_le (min_le_right ..))
  refine ⟨t, ⟨ht0, ht'.trans_le (min_le_left ..)⟩, ?_, ?_⟩
  · intro j js hj x
    apply (small_add_smul g.frame hb hsmall (-(t/2)) j js hj x).trans
    rw [abs_neg, abs_of_pos (half_pos ht0)]
    nlinarith
  · intro q hq w hw hne
    let r := (q : ℝ) + t
    have hr : 1 < r := lt_add_of_lt_of_nonneg hq ht0.le
    have hq0 : 0 < (q : ℝ) := zero_lt_one.trans hq
    have hr0 : 0 < r := zero_lt_one.trans hr
    have hshift : h + (-(t/2)) • a + ((r - q)/2) • a = h := by
      have hk : (r - q)/2 = t/2 := by dsimp [r]; ring
      rw [hk]
      ext x v
      change h x v + (-(t/2)) * a x v + (t/2) * a x v = h x v
      ring
    have hw' := solves_rescale g hq0 hr0 hw
    rw [hshift] at hw'
    exact (inGap_rescale g hq0 hr0 w 1 0).mp
      (hgood q hr _ hw' (spinor_rescale_ne hq0 hr0 hne))

end Submission.Obl.Weinstein__genericGradedActionBranches
