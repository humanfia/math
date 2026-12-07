-- Adapted from this LOT tree, o008/x0023 at cdadef8, HessianTransport.lean.
import Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
import Submission.Obl.Weinstein__hessianSpectralWindows.SpectralPaths
import Submission.Obl.Weinstein__hessianSpectralWindows.GaugeGrading

/-! # Physical operator perturbations and the frozen spectral windows -/

noncomputable section

namespace Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.ReebFlow (contMDiff_oneForm_apply)
open SpectralBands
open Submission.Obl.Weinstein__framedPrimitivePairing (framed_volume_finite)
open Set MeasureTheory Metric Filter
open scoped ContDiff Manifold Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)

variable [CompactSpace M] [BorelSpace M]

theorem band_map (r t : ℝ) (J : Set ℝ) :
    (DiscreteSpectral.band (operator g hu r t) J).map (field g) = band g r u t J := by
  rw [DiscreteSpectral.band,band,Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨w,⟨e,he,hw⟩,rfl⟩
    exact ⟨e,he,(mem_eigenspace_iff g hu r t e w).mp (Module.End.mem_eigenspace_iff.mpr hw)⟩
  · rintro ⟨e,he,hv⟩
    let w := ofSmooth g hv.1
    exact ⟨w,⟨e,he,Module.End.mem_eigenspace_iff.mp ((mem_eigenspace_iff g hu r t e w).mpr hv)⟩,rfl⟩

theorem band_rank (r t : ℝ) (J : Set ℝ) : Module.finrank ℝ (DiscreteSpectral.band (operator g hu r t) J) =
    Module.finrank ℝ (band g r u t J) := by
  rw [← band_map g hu]
  exact (Submodule.equivMapOfInjective _ (field_injective g) _).finrank_eq

theorem gap_iff (r t e : ℝ) :
    DiscreteSpectral.Gap (operator g hu r t) e ↔ inGap g r u t e := by
  constructor
  · intro h v hv
    let w := ofSmooth g hv.1
    have eqn := Module.End.mem_eigenspace_iff.mp ((mem_eigenspace_iff g hu r t e w).mpr hv)
    exact congrArg (field g) (h w eqn)
  · intro h v hv
    exact (field_injective g) (h _ ((mem_eigenspace_iff g hu r t e v).mp (Module.End.mem_eigenspace_iff.mpr hv)))

/-- A fiberwise operator bound in the coordinate norm gives an L² bound with
one universal constant converting that norm to the physical variation metric. -/
theorem norm_le_of_field_bound {v w : Domain g} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ x, ‖field g v x‖ ≤ D*‖field g w x‖) :
    ‖v‖ ≤ Real.sqrt ‖HessianEnergy.pair‖ * D * ‖w‖ := by
  let P := Real.sqrt ‖HessianEnergy.pair‖
  have P₀ : 0 ≤ P := Real.sqrt_nonneg _
  have Psq : P^2 = ‖HessianEnergy.pair‖ := Real.sq_sqrt (norm_nonneg HessianEnergy.pair)
  have ht (x : M) : fiberPair (field g v x) (field g v x) ≤
      (P*D)^2 * fiberPair (field g w x) (field g w x) := by
    let X := field g v x
    let Y := field g w x
    simp only [fiberPair_apply, ← HessianEnergy.pair_value]
    change HessianEnergy.pair X X ≤ (P*D)^2 * HessianEnergy.pair Y Y
    have fe := (le_abs_self _).trans (HessianEnergy.pair_bound X X)
    have sq := pow_le_pow_left₀ (norm_nonneg X) (h x) 2
    calc
      _ ≤ ‖HessianEnergy.pair‖ * ‖X‖^2 := fe.trans_eq (by ring)
      _ ≤ ‖HessianEnergy.pair‖ * (D*‖Y‖)^2 := mul_le_mul_of_nonneg_left sq (norm_nonneg HessianEnergy.pair)
      _ = (P*D)^2 * ‖Y‖^2 := by rw [mul_pow,mul_pow,Psq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (HessianEnergy.norm_sq_le_pair Y) (sq_nonneg _)
  let : IsFiniteMeasure g.vol := framed_volume_finite g
  have hi (z : Domain g) : Integrable (fun x => fiberPair (field g z x) (field g z x)) g.vol :=
    ((fiberPair.continuous.comp (field_smooth g z).continuous).clm_apply (field_smooth g z).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have estimate := integral_mono (hi v) ((hi w).const_mul ((P*D)^2)) ht
  rw [integral_const_mul,← norm_sq_eq,← norm_sq_eq,← mul_pow] at estimate
  exact le_of_sq_le_sq estimate (by positivity)

/-- The parameter-dependent part of the actual unbounded Hessian is bounded
on physical L², uniformly Lipschitz along each affine path. -/
theorem operator_path_lipschitz (r : ℝ) :
    ∃ L ≥ (1 : ℝ), ∀ t s : ℝ, ∀ v : Domain g,
      ‖operator g hu r t v - operator g hu r s v‖ ≤ L*|t-s| *‖v‖ := by
  obtain ⟨C,hC,est⟩ := hessian_path_bound g
  let Z (x : M) := (g.frame.components u.potential x,Real.sqrt (2*r) • u.spinor x)
  have hz : Continuous Z := (continuous_pi fun j => (contMDiff_oneForm_apply u.potential
    (g.frame.vec j)).continuous).prodMk (hu.continuous.const_smul (Real.sqrt (2*r)))
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hz.continuousOn
  let U := max 1 B
  have U₀ : 0 ≤ U := zero_le_one.trans (le_max_left ..)
  let P := Real.sqrt ‖HessianEnergy.pair‖
  refine ⟨max 1 (P*C*U),le_max_left ..,?_⟩
  intro t s v
  have D₀ : 0 ≤ |t-s| *C*U := by positivity
  have q := norm_le_of_field_bound g (v := operator g hu r t v - operator g hu r s v) (w := v) D₀
    (fun x => (est r u t s (field g v) x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((hB x (mem_univ x)).trans (le_max_right ..)) (by positivity)) (norm_nonneg _)))
  apply q.trans
  change P*(|t-s| *C*U)*‖v‖ ≤ _
  have p := mul_le_mul_of_nonneg_right (le_max_right 1 (P*C*U)) (mul_nonneg (abs_nonneg (t-s)) (norm_nonneg v))
  linarith only [p]

variable [T2Space M]

/-- Finite dimensionality of a band on the smooth Hilbert domain gives the
same property for the frozen pointwise function-space span. -/
theorem finite_of_resolution (r t : ℝ) (b : DiscreteSpectral.Resolution (operator g hu r t))
    {J : Set ℝ} {R : ℝ} (hb : ∀ e ∈ J, |e| ≤ R) : FiniteDimensional ℝ (band g r u t J) := by
  let := b.finite_band (operator_symmetric g hu r t) hb
  rw [← band_map g hu]
  exact Module.Finite.equiv (Submodule.equivMapOfInjective _ (field_injective g) _)

/-- Constancy of the signed difference of positive cutoff ranks along a path
requires gaps only at the positive endpoints of the band. -/
theorem positive_rank_transport (r t : ℝ → ℝ) (u : ℝ → Configuration I M)
    (hu : ∀ x, ContMDiff I 𝓘(ℝ,Spinor) ∞ (u x).spinor)
    (res : ∀ x, Nonempty (DiscreteSpectral.Resolution (operator g (hu x) (r x) (t x))))
    (hparam : DiscreteSpectral.ContinuousDifference (fun x => operator g (hu x) (r x) (t x)))
    {a b w v : ℝ} (hab : a ≤ b) (hw : 0 < w) (hv : 0 < v)
    (hg : ∀ x ∈ Icc a b, inGap g (r x) (u x) (t x) w ∧ inGap g (r x) (u x) (t x) v) :
    (windowRank g (r b) (u b) (t b) w : ℤ) - windowRank g (r a) (u a) (t a) w =
      windowRank g (r b) (u b) (t b) v - windowRank g (r a) (u a) (t a) v := by
  let A (x : ℝ) := operator g (hu x) (r x) (t x)
  have finite (x w v : ℝ) : FiniteDimensional ℝ (band g (r x) (u x) (t x) (Ico w v)) := by
    apply finite_of_resolution g (hu x) _ _ (res x).some (R := |w|+|v|)
    intro e he
    exact abs_le.mpr ⟨by linarith only [he.1,neg_abs_le w,abs_nonneg v],
      by linarith only [he.2,le_abs_self v,abs_nonneg w]⟩
  have aux (w v : ℝ) (hw : 0 < w) (hwv : w < v)
      (h : ∀ x ∈ Icc a b, inGap g (r x) (u x) (t x) w ∧
        inGap g (r x) (u x) (t x) v) :
      (windowRank g (r b) (u b) (t b) w : ℤ) - windowRank g (r a) (u a) (t a) w =
        windowRank g (r b) (u b) (t b) v - windowRank g (r a) (u a) (t a) v := by
    let low : Icc a b := ⟨a,left_mem_Icc.mpr hab⟩
    let high : Icc a b := ⟨b,right_mem_Icc.mpr hab⟩
    let : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    have rank := DiscreteSpectral.constant_rank (A := A ∘ ((↑) : Icc a b → ℝ))
      (fun x => operator_symmetric g (hu x) _ _) (fun x => res x) (hparam.comp continuous_subtype_val) hwv
      (fun x => ⟨(gap_iff g (hu x) _ _ w).mpr (h x x.property).1,
        (gap_iff g (hu x) _ _ v).mpr (h x x.property).2⟩) low high
    change Module.finrank ℝ (DiscreteSpectral.band (A a) _) = Module.finrank ℝ (DiscreteSpectral.band (A b) _) at rank
    dsimp only [A] at rank
    rw [band_rank,band_rank] at rank
    let := finite a 0 w
    let := finite b 0 w
    let := finite a w v
    let := finite b w v
    rw [windowRank_split g (r b) (u b) (t b) hw.le hwv.le,windowRank_split g (r a) (u a) (t a) hw.le hwv.le,rank]
    push_cast
    abel
  rcases lt_trichotomy w v with h | h | h
  · exact aux w v hw h hg
  · subst v; rfl
  · exact (aux v w hv h (fun x hx => (hg x hx).symm)).symm

/-- For a real-parameter family of actual Hessians with complete discrete smooth
eigenbases, norm continuity of the zeroth-order differences gives cutoff independence. -/
theorem compatible_of_resolution (r t : ℝ → ℝ) (u : ℝ → Configuration I M)
    (hu : ∀ x, ContMDiff I 𝓘(ℝ,Spinor) ∞ (u x).spinor)
    (res : ∀ x, Nonempty (DiscreteSpectral.Resolution (operator g (hu x) (r x) (t x))))
    (hparam : DiscreteSpectral.ContinuousDifference (fun x => operator g (hu x) (r x) (t x))) :
    SpectralWindows.Compatible (fun x => SpectralWindows.hessianGap g (r x) (u x) (t x))
      (fun x w => windowRank g (r x) (u x) (t x) w) := by
  intro a b w v hab hg
  have he := hg a (left_mem_Icc.mpr hab)
  exact positive_rank_transport g r t u hu res hparam hab he.1.1 he.2.1
    (fun x hx => ⟨(hg x hx).1.2.1,(hg x hx).2.2.1⟩)

omit [T2Space M] in
/-- The actual affine path of a fixed smooth configuration has locally bounded
differences in the operator norm on the dense smooth domain. -/
theorem path_continuous_difference (r : ℝ) :
    DiscreteSpectral.ContinuousDifference (operator g hu r) := by
  obtain ⟨L,hL,est⟩ := operator_path_lipschitz g hu r
  intro x ε he
  have hL₀ := zero_lt_one.trans_le hL
  filter_upwards [Metric.ball_mem_nhds x (div_pos he hL₀)] with y hy
  intro v
  have bd := (le_div_iff₀ hL₀).mp (show |y-x| ≤ ε/L from (mem_ball.mp hy).le)
  exact (est y x v).trans (mul_le_mul_of_nonneg_right (by linarith only [bd]) (norm_nonneg v))

/-- A complete discrete smooth eigenbasis suffices for uniqueness of the
integer grading defined by the original finite-window formula. -/
theorem grading_unique_of_resolution (r : ℝ)
    (res : ∀ t, Nonempty (DiscreteSpectral.Resolution (operator g hu r t))) {d d' : ℤ}
    (hd : HasGrading g r u d) (hd' : HasGrading g r u d') : d = d' :=
  SpectralWindows.grading_unique g r u
    (compatible_of_resolution g (fun _ => r) id (fun _ => u) (fun _ => hu) res
      (path_continuous_difference g hu r)) hd hd'

end Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
