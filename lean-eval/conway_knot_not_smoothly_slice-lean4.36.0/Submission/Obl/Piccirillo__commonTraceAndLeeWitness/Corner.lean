import Mathlib
import ChallengeDeps

namespace Submission.Obl.Piccirillo__commonTraceAndLeeWitness

open LeanEval.KnotTheory Set Filter Function
open scoped Topology ContDiff NNReal

noncomputable section

private theorem continuous_fixed_points {P E : Type*} [TopologicalSpace P]
    [MetricSpace E] [Nonempty E] [CompleteSpace E] {K : ℝ≥0}
    (f : P → E → E) (hc : ∀ x, Continuous (fun p => f p x))
    (hf : ∀ p, ContractingWith K (f p)) :
    Continuous (fun p => (hf p).fixedPoint (f p)) := by
  let g := fun p => (hf p).fixedPoint (f p)
  change Continuous g
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hp : f p (g p) = g p := (hf p).fixedPoint_isFixedPt
  have hlim : Tendsto (fun q => dist (g p) (f q (g p)) / (1 - K))
      (𝓝 p) (𝓝 0) := by
    have h := (((continuous_const (y := g p)).dist (hc (g p))).div_const (1 - (K : ℝ))).continuousAt
        (x := p)
    simpa [hp] using h.tendsto
  apply squeeze_zero (fun _ => dist_nonneg) _ hlim
  intro q
  rw [dist_comm]
  exact (hf q).dist_fixedPoint_le (g p)

/-- A translation in a fixed direction in the kernel of a height coordinate.
The height selects the translation distance. A spatial cutoff confines the motion.
The inverse is obtained one height level at a time by contraction. -/
theorem exists_shear_isotopy
    (c d : R3) (L : R3 →L[ℝ] ℝ) (hd : L d = 0)
    (ψ : R3 → ℝ) (hψ : LipschitzWith 1 ψ)
    (a : ℝ → ℝ → ℝ) (ha : Continuous (uncurry a))
    (hsmall : ∀ t s, ‖a t s • d‖ ≤ 1 / 2)
    (ha0 : ∀ s, a 0 s = 0) :
    ∃ H : TopAmbientIsotopy, ∀ t x,
      H.H t x = x + ψ x • (a t (L (x - c)) • d) := by
  let v (t : ℝ) (x : R3) := a t (L (x - c)) • d
  have hv : Continuous (uncurry v) :=
    (ha.comp (continuous_fst.prodMk
      (L.continuous.comp (continuous_snd.sub continuous_const)))).smul continuous_const
  have hv0 (t : ℝ) (x : R3) : L (v t x) = 0 := by simp [v, hd]
  let F (p : ℝ × R3) (z : R3) := p.2 - ψ z • v p.1 p.2
  have hF (p : ℝ × R3) : ContractingWith (1 / 2 : ℝ≥0) (F p) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (p.2 - ψ x • _) (p.2 - ψ y • _) ≤ _
    rw [dist_sub_left, dist_eq_norm, ← sub_smul, norm_smul, dist_eq_norm]
    have h := hψ.dist_le_mul x y
    rw [dist_eq_norm, NNReal.coe_one, one_mul, dist_eq_norm] at h
    have hs := hsmall p.1 (L (p.2 - c))
    calc
      _ ≤ ‖x - y‖ * (1 / 2) := mul_le_mul h hs (norm_nonneg _) (norm_nonneg _)
      _ = _ := by push_cast; ring
  let g (p : ℝ × R3) := (hF p).fixedPoint (F p)
  have hg (p : ℝ × R3) : g p = p.2 - ψ (g p) • v p.1 p.2 :=
    (hF p).fixedPoint_isFixedPt.symm
  have gcont : Continuous g := continuous_fixed_points F
    (fun z => continuous_snd.sub ((continuous_const (y := ψ z)).smul hv)) hF
  refine ⟨{
    H := fun t x => x + ψ x • v t x
    Hinv := fun t x => g (t, x)
    continuous := continuous_snd.add ((hψ.continuous.comp continuous_snd).smul hv)
    continuous_inv := gcont
    inv_left := ?_
    inv_right := ?_
    start := ?_
  }, fun _ _ => rfl⟩
  · intro t x
    apply ((hF (t, x + ψ x • v t x)).fixedPoint_unique (x := x) ?_).symm
    change x + ψ x • v t x - ψ x • v t (x + ψ x • v t x) = x
    have hv' : v t (x + ψ x • v t x) = v t x := by
      simp only [v, map_sub, map_add, map_smul, hd, smul_zero, add_zero]
    rw [hv', add_sub_cancel_right]
  · intro t x
    have he : L (g (t, x) - c) = L (x - c) := by
      conv_lhs => rw [hg (t, x)]
      simp only [map_sub, map_smul, hv0, smul_zero, sub_zero]
    have he' : v t (g (t, x)) = v t x := by simp only [v, he]
    rw [he']
    exact (eq_sub_iff_add_eq.mp (hg (t, x)))
  · ext1 x
    simp [v, ha0]

/-- A one-Lipschitz spatial cutoff, constant on the ball of radius r and zero
off the ball of radius 2r. -/
def cornerCutoff (c : R3) (r : ℝ) (x : R3) : ℝ := min r (max (2 * r - dist x c) 0)

private theorem lipschitz_cornerCutoff (c : R3) (r : ℝ) :
    LipschitzWith 1 (cornerCutoff c r) := by
  have h : LipschitzWith 1 (fun x : R3 => 2 * r - dist x c) := by
    apply LipschitzWith.mk_one
    intro x y
    rw [dist_sub_left]
    exact dist_dist_dist_le_left x y c
  exact (h.max_const 0).const_min r

/-- The union of the two incident directed edge rays, parametrized through their common vertex. -/
def corner (c a b : R3) (s : ℝ) : R3 :=
  c + s • a + max s 0 • (b - a)

theorem corner_of_nonpos (c a b : R3) {s : ℝ} (hs : s ≤ 0) :
    corner c a b s = c + s • a := by simp [corner, max_eq_right hs]

theorem corner_of_nonneg (c a b : R3) {s : ℝ} (hs : 0 ≤ s) :
    corner c a b s = c + s • b := by simp only [corner, max_eq_left hs, smul_sub]; abel

private theorem contDiff_rounded_ramp (β : ContDiffBump (0 : ℝ)) :
    ContDiff ℝ ∞ (fun s : ℝ => (1 - β s) * max s 0) := by
  apply contDiff_iff_contDiffAt.mpr
  intro s
  rcases lt_trichotomy s 0 with h | rfl | h
  · apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with z hz
    simp [max_eq_right (le_of_lt (mem_Iio.mp hz))]
  · apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
    filter_upwards [β.eventuallyEq_one] with z hz
    simp [show β z = 1 from hz]
  · apply (((contDiffAt_const (c := (1 : ℝ))).sub β.contDiffAt).mul contDiffAt_id).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with z hz
    simp [max_eq_left (le_of_lt (mem_Ioi.mp hz))]

/-- Rounding a corner by a compactly supported topological ambient isotopy.
Both oriented edge velocities have height derivative one. Preserving that
height during rounding certifies that the new smooth curve is immersed. -/
theorem round_corner (c a b : R3) (L : R3 →L[ℝ] ℝ) (hLa : L a = 1) (hLb : L b = 1)
    {R : ℝ} (hR : 0 < R) :
    ∃ (H : TopAmbientIsotopy) (f : ℝ → R3),
      (∀ t x, R ≤ dist x c → H.H t x = x) ∧
      (∀ s, H.H 1 (corner c a b s) = f s) ∧
      ContDiff ℝ ∞ f ∧ ∀ s, deriv f s ≠ 0 := by
  let r := R / 2
  have hr : 0 < r := half_pos hR
  let M := 1 + ‖a‖ + ‖b - a‖
  have hM : 0 < M := by dsimp [M]; positivity
  let ε := r / (2 * M)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hbound : ε * M = r / 2 := by dsimp [ε]; field_simp
  let β : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  let τ (t : ℝ) := min 1 (max t 0)
  let coeff (t s : ℝ) := -τ t * β s * max s 0 / r
  have hβ (s : ℝ) (hs : ε ≤ |s|) : β s = 0 :=
    β.zero_of_le_dist (by simpa [Real.dist_eq] using hs)
  have hsmall (t s : ℝ) : ‖coeff t s • (b - a)‖ ≤ 1 / 2 := by
    by_cases hs : ε ≤ |s|
    · simp [coeff, hβ s hs]
    have hτ : 0 ≤ τ t := le_min (by norm_num) (le_max_right ..)
    have ht : τ t ≤ 1 := min_le_left .. 
    have hmax : max s 0 ≤ ε := max_le ((le_abs_self s).trans (le_of_not_ge hs)) hε.le
    rw [norm_smul, Real.norm_eq_abs]
    simp only [coeff, abs_div, abs_mul, abs_neg, abs_of_nonneg hτ, abs_of_nonneg β.nonneg,
      abs_of_nonneg (le_max_right s 0), abs_of_pos hr]
    rw [div_mul_eq_mul_div, div_le_iff₀ hr]
    calc
      _ ≤ 1 * 1 * ε * M := by
        have hb0 := β.nonneg' s
        have hb1 : β s ≤ 1 := β.le_one
        have hnorm : ‖b - a‖ ≤ M := by dsimp [M]; linarith [norm_nonneg a]
        gcongr
      _ = _ := by linarith [hbound]
  obtain ⟨H, hH⟩ := exists_shear_isotopy c (b - a) L (by simp [hLa, hLb])
    (cornerCutoff c r) (lipschitz_cornerCutoff c r) coeff
    (by have hc := β.continuous; unfold coeff uncurry τ; fun_prop) hsmall
    (by intro s; simp [coeff, τ])
  let f (s : ℝ) := c + s • a + ((1 - β s) * max s 0) • (b - a)
  have hf : ContDiff ℝ ∞ f := (contDiff_const.add (contDiff_id.smul contDiff_const)).add
    ((contDiff_rounded_ramp β).smul contDiff_const)
  refine ⟨H, f, ?_, ?_, hf, ?_⟩
  · intro t x hx
    rw [hH]
    have hz : 2 * r - dist x c ≤ 0 := by dsimp [r]; linarith
    simp [cornerCutoff, max_eq_right hz, min_eq_right hr.le]
  · intro s
    have hLc : L (corner c a b s - c) = s := by
      simp [corner, hLa, hLb, smul_eq_mul]
    rw [hH, hLc]
    by_cases hs : ε ≤ |s|
    · simp [coeff, hβ s hs, f, corner]
    have hcut : cornerCutoff c r (corner c a b s) = r := by
      have hdist : dist (corner c a b s) c ≤ r := by
        rw [dist_eq_norm, corner, show c + s • a + max s 0 • (b - a) - c =
          s • a + max s 0 • (b - a) by abel]
        calc
          _ ≤ ‖s • a‖ + ‖max s 0 • (b - a)‖ := norm_add_le .. 
          _ ≤ ε * ‖a‖ + ε * ‖b - a‖ := by
            simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_right s 0)]
            gcongr
            · exact le_of_not_ge hs
            · exact max_le ((le_abs_self s).trans (le_of_not_ge hs)) hε.le
          _ ≤ ε * M := by dsimp [M]; nlinarith
          _ ≤ r := by rw [hbound]; linarith
      exact min_eq_left ((by linarith : r ≤ 2 * r - dist (corner c a b s) c).trans
        (le_max_left ..))
    rw [hcut]
    simp only [coeff, τ, zero_le_one, max_eq_left, min_self, smul_smul, f, corner]
    rw [show r * (-1 * β s * max s 0 / r) = -(β s * max s 0) by field_simp]
    module
  · intro s hz
    have hproj : (fun z => L (f z)) = (fun z => L c + z) := by
      funext z
      simp [f, hLa, hLb, smul_eq_mul]
    have hder := L.hasFDerivAt.comp_hasDerivAt s
      ((hf.differentiable (by decide)).differentiableAt (x := s)).hasDerivAt
    have he : HasDerivAt (fun z => L c + z) (L (deriv f s)) s := by
      rw [← hproj]
      exact hder
    have hbad := he.unique ((hasDerivAt_id s).const_add (L c))
    simp [hz] at hbad

end
end Submission.Obl.Piccirillo__commonTraceAndLeeWitness
