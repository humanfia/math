-- The two finite-matrix lemmas below are adapted from o058/x0167,
-- PerturbedIndex.lean at 8aee451. The common-gauge estimates build on o060/x0158.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialGaugeStability
import Submission.Obl.Weinstein__stationaryWindowActionConcentration.RelativeCut
import Submission.Obl.Weinstein__gradedMonopoleTubeCompactness.Gauge

/-! A single perturbation tolerance in the graph of the endpoint controls the full index
on the entire smooth gauge orbit. The path and its spectral cutoffs may vary with the gauge. -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.CoulombGrading

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.EndpointGrade
open Filter Set Module DiscreteSpectral MorseIndex
open scoped ContDiff Manifold Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private def relativeTolerance (w γ : ℝ) : ℝ := min (1/2) (γ/(4*(1+|w|)))

private theorem relativeTolerance_pos (w : ℝ) {γ : ℝ} (hγ : 0 < γ) : 0 < relativeTolerance w γ :=
  lt_min (by norm_num) (by positivity)

/-- A uniform lower bound on the shifted matrix gives stability of its negative
count under graph-relative perturbations, with a tolerance independent of dimension. -/
private theorem below_stable [FiniteDimensional ℝ V] {B S : End ℝ V}
    (hB : B.IsSymmetric) (hS : S.IsSymmetric) {w γ : ℝ} (hγ : 0 < γ)
    (lower : ∀ v, γ*‖v‖ ≤ ‖B v-w•v‖)
    (small : ∀ v, ‖S v-B v‖ ≤ relativeTolerance w γ * (‖v‖+‖B v‖)) :
    below S w = below B w := by
  let U := S-B
  let H (t : ℝ) := B+t•U
  let J := LinearMap.toContinuousLinearMap U
  let G := LinearMap.toContinuousLinearMap B
  have line (s t : ℝ) (v : V) : H s v - H t v = (s-t) • U v := by
    dsimp only [H, LinearMap.add_apply, LinearMap.smul_apply]
    rw [sub_smul]
    abel
  have zero : H 0 = B := by simp [H]
  have one : H 1 = S := by simp [H,U]
  have symm (t : ℝ) : (H t).IsSymmetric := hB.add ((hS.sub hB).smul (c := t) rfl)
  have cont : ContinuousDifference H := by
    intro s ε hε
    have hlim : ∀ᶠ t in 𝓝 s, |t-s| *‖J‖ < ε :=
      (show Continuous (fun t : ℝ => |t-s| *‖J‖) by fun_prop).continuousAt.eventually_lt continuousAt_const
        (by simpa using hε)
    filter_upwards [hlim] with t ht v
    rw [line, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |t-s| *(‖J‖*‖v‖) := mul_le_mul_of_nonneg_left (J.le_opNorm v) (abs_nonneg _)
      _ ≤ ε*‖v‖ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)
  have bound (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (v : V) : ‖H t v‖ ≤ (‖G‖+‖J‖)*‖v‖ := by
    have hnorm : ‖t • U v‖ ≤ ‖J‖ * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (J.le_opNorm v)
    change ‖B v+t•U v‖ ≤ _
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (G.le_opNorm v) hnorm)
  let κ := relativeTolerance w γ
  have hκ := (relativeTolerance_pos w hγ).le
  have half : κ ≤ 1/2 := min_le_left ..
  have hscale : κ*(1+|w|) ≤ γ/4 := by
    have ha := (le_div_iff₀ (show 0 < 4*(1+|w|) by positivity)).mp
      (min_le_right (1/2 : ℝ) (γ/(4*(1+|w|))))
    change κ*(4*(1+|w|)) ≤ γ at ha
    linarith
  have gap (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Gap (H t) w := by
    intro v hv
    by_contra hne
    have herr : ‖H t v-B v‖ ≤ κ*(‖v‖+‖B v‖) := by
      rw [← zero, line, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, zero]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (small v)
    rw [hv, norm_sub_rev] at herr
    have hab := norm_add_le (B v-w•v) (w•v)
    rw [sub_add_cancel, norm_smul, Real.norm_eq_abs] at hab
    nlinarith only [herr, mul_le_mul_of_nonneg_left hab hκ,
      mul_le_mul_of_nonneg_right hscale (norm_nonneg v),
      mul_le_mul_of_nonneg_right half (norm_nonneg (B v-w•v)), lower v,
      mul_pos hγ (norm_pos_iff.mpr hne)]
  simpa only [one, zero] using (constant_below symm cont zero_le_one bound gap).symm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {h : OneForm I (M := M)} {r : ℝ} {u : Configuration I M} (sol : Solves g h r u)

local notation "D" => reference g
local notation "A" => operator g (And.left sol) r 1

/-- The two strict finite counts at isolated cuts delimit the full grading window. -/
private theorem counts_at_isolated_cuts {w : ℝ} (hw : 0 < w)
    (gaps : ∀ e, e ≠ 0 → |e| ≤ w → Gap A e) {j : ℤ} (grade : HasGrading g r u j) :
    ∀ᶠ n : ℕ in atTop,
      below (compress D n (D).op) 0 - below (compress D n A) w =
        j - (finrank ℝ (LinearMap.ker A) : ℤ) ∧
      below (compress D n (D).op) 0 - below (compress D n A) (-w) = j := by
  classical
  let path := operator g sol.1 r
  have symm (t : ℝ) := operator_symmetric g sol.1 r t
  let b (t : ℝ) := (hessian_resolution_of_weak_eigen g sol.1 r t
    (fun e _ hv => weakEigen_smooth_rep g r u t e sol.1 hv)).some
  have hp := gaps w hw.ne' (abs_of_pos hw).le
  have hm := gaps (-w) (neg_ne_zero.mpr hw.ne') (by rw [abs_neg,abs_of_pos hw])
  have posband : band A (Ico 0 w) = LinearMap.ker A :=
    isolated_band_eq_ker gaps ⟨le_rfl,hw⟩ (fun t ht => by rw [abs_of_nonneg ht.1]; exact ht.2.le)
  have bothband : band A (Ico (-w) w) = LinearMap.ker A :=
    isolated_band_eq_ker gaps ⟨neg_nonpos.mpr hw.le,hw⟩ (fun t ht => abs_le.mpr ⟨ht.1,ht.2.le⟩)
  obtain ⟨P,hpP⟩ := (hasGrading_iff_windowIndex g r u j).mp grade
  let Q : SpectralWindows.Cover 0 1 (fun t s => 0 < s ∧ Gap (path t) s) :=
    ⟨P.n,P.node,P.width,P.first,P.last,P.mono,fun i t ht =>
      ⟨(P.gaps i t ht).1,(gap_iff g sol.1 r t _).mpr (P.gaps i t ht).2.1⟩⟩
  have index : Q.index (fun t s => finrank ℝ (band (path t) (Ico 0 s))) = j := by
    rw [hpP]
    unfold SpectralWindows.Cover.index
    apply Finset.sum_congr rfl
    intro i _
    change (finrank ℝ (band (path _) _) : ℤ) - (finrank ℝ (band (path _) _) : ℤ) =
      (windowRank g r u _ _ : ℤ) - (windowRank g r u _ _ : ℤ)
    rw [VariationHilbert.band_rank g sol.1 r,VariationHilbert.band_rank g sol.1 r]
    rfl
  obtain ⟨L,hL,bound⟩ := path_bound g sol
  filter_upwards [eventual_index_at_cut D path (TrialColumns.reference_eq g sol.1 r) symm
    (fun t => ⟨b t⟩) (path_continuous_difference g sol.1 r) (zero_le_one.trans hL) bound hw.le hp Q,
    eventually_band_rank D (zero_le_one.trans hL) (bound 1 ⟨zero_le_one,le_rfl⟩)
      (symm 1) (b 1) (neg_lt_self hw) hm hp] with n atpos both
  have atneg := below_split (symmetric_compress D n (symm 1)) (neg_le_self hw.le)
  rw [index] at atpos
  change j = _ - _ + (finrank ℝ (band A (Ico 0 w)) : ℤ) at atpos
  rw [posband] at atpos
  rw [both,bothband] at atneg
  dsimp only [path] at atpos atneg
  omega

/-- The allowed error is uniform with respect to smooth unitary gauge transformations. -/
theorem full_orbit_window {j : ℤ} (grade : HasGrading g r u j) :
    ∃ κ > (0 : ℝ), ∀ {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (unit : ∀ x, q x * star (q x) = 1),
      let sq := solves_gaugeChange g hq unit sol
      let B := operator g (And.left sq) r 1
      ∀ᶠ n : ℕ in atTop, ∀ U : End ℝ (space D n), U.IsSymmetric →
        (∀ v, ‖U v - compress D n B v‖ ≤ κ*(‖v‖+‖compress D n B v‖)) →
        let d := below (compress D n (D).op) 0 - below U 0
        j - (finrank ℝ (LinearMap.ker B) : ℤ) ≤ d ∧ d ≤ j := by
  let b := (hessian_resolution_of_weak_eigen g sol.1 r 1
    (fun e _ hv => weakEigen_smooth_rep g r u 1 e sol.1 hv)).some
  have symm := operator_symmetric g sol.1 r 1
  obtain ⟨w,hw,_,gaps⟩ := isolating_width b symm
  obtain ⟨p,hp,plus⟩ := b.gap_lower symm (gaps w hw.ne' (abs_of_pos hw).le)
  obtain ⟨m,hm,minus⟩ := b.gap_lower symm (gaps (-w) (neg_ne_zero.mpr hw.ne') (by rw [abs_neg,abs_of_pos hw]))
  let κ := min (relativeTolerance w (p/2)) (relativeTolerance (-w) (m/2))
  refine ⟨κ,lt_min (relativeTolerance_pos _ (half_pos hp)) (relativeTolerance_pos _ (half_pos hm)),?_⟩
  intro q hq unit
  let sq := solves_gaugeChange g hq unit sol
  let B := operator g sq.1 r 1
  let T := TrialGauge.tests g hq unit
  have conj (v : Domain g) : B (T v) = T (A v) := TrialGauge.conjugate g hq unit sol.1 r v
  have cov (s : ℝ) (v : Domain g) : B (T v) - s • T v = T (A v - s • v) := by
    rw [conj,map_sub,map_smul]
  have gap (s : ℝ) (hs : s ≠ 0) (ws : |s| ≤ w) : Gap B s := by
    intro v ev
    obtain ⟨x,rfl⟩ := T.surjective v
    have eigen : A x = s • x := T.injective
      ((conj x).symm.trans (ev.trans (T.map_smul s x).symm))
    rw [gaps s hs ws x eigen,map_zero]
  have lower (s b : ℝ) (base : ∀ x, b*‖x‖ ≤ ‖A x-s • x‖) (v : Domain g) : b*‖v‖ ≤ ‖B v-s • v‖ := by
    obtain ⟨x,rfl⟩ := T.surjective v
    rw [cov,T.norm_map,T.norm_map]
    exact base x
  have gr := (Submission.Obl.Weinstein__gradedMonopoleTubeCompactness.grading_gauge_invariant g hq unit
    r u sol.1 j).mpr grade
  obtain ⟨L,hL,bound⟩ := path_bound g sq
  have cut := gap_on_large_cutoffs D B (zero_le_one.trans hL) (bound 1 ⟨zero_le_one,le_rfl⟩)
  filter_upwards [cut w hp (lower w p plus),cut (-w) hm (lower (-w) m minus),
    counts_at_isolated_cuts g sq hw gap gr] with n lp lm count U hU near
  have extend {k : ℝ} (h : κ ≤ k) (v : space D n) := (near v).trans
    (mul_le_mul_of_nonneg_right h (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hB := symmetric_compress D n (operator_symmetric g sq.1 r 1)
  have up := below_stable hB hU (half_pos hp) lp (extend (min_le_left ..))
  have down := below_stable hB hU (half_pos hm) lm (extend (min_le_right ..))
  have lo := below_split hU hw.le
  have hi := below_split hU (neg_nonpos.mpr hw.le)
  obtain ⟨count₁,count₂⟩ := count
  let ref := below (compress D n (D).op) 0
  change ref - below (compress D n B) w = j - (finrank ℝ B.ker : ℤ) at count₁
  change ref - below (compress D n B) (-w) = j at count₂
  change j - (finrank ℝ B.ker : ℤ) ≤ ref - below U 0 ∧ ref - below U 0 ≤ j
  change below U w = below (compress D n B) w at up
  change below U (-w) = below (compress D n B) (-w) at down
  rw [← up] at count₁
  rw [← down] at count₂
  have upper_cut : below U 0 ≤ below U w := lo.ge.trans' (le_add_of_nonneg_right (Int.natCast_nonneg _))
  have lower_cut : below U (-w) ≤ below U 0 := hi.ge.trans' (le_add_of_nonneg_right (Int.natCast_nonneg _))
  exact ⟨count₁.symm.trans_le (sub_le_sub_left upper_cut ref),
    (sub_le_sub_left lower_cut ref).trans_eq count₂⟩

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.CoulombGrading
