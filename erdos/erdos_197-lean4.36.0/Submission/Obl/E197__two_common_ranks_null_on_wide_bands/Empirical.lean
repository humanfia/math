import Submission.Lib.RankedDilation
import Submission.Lib.RankInheritance

/-!
# Empirical rank-bin errors

The realization identity is weak convergence of finite empirical measures.
A closed rank-bin failure window with small limiting mass therefore controls
the count of bad entries in every fixed affine slice of a bounded real band.
-/

open Filter MeasureTheory Set
open scoped Topology ENNReal
open Submission.Lib.RankedDilation Submission.Lib.RankInheritance

namespace Submission.Obl.E197__two_common_ranks_null_on_wide_bands
noncomputable section

local instance (P : Law) (c : Bool) (I : Set ℝ) : IsFiniteMeasure (bandRanks P c I) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

def sample (e : Bool → ℕ → ℕ) (m : Model) (j : ℕ) (u : Bool × ℕ) : Entry :=
  let n := e u.1 u.2
  (((n : ℝ) / m.scale j, n • m.frequency j), u.1, rankAt (e u.1) (m.scale j) u.2)

private def sampleWeight (e : Bool → ℕ → ℕ) (m : Model) (j : ℕ) (u : Bool × ℕ) : ℝ :=
  Real.exp (-(sample e m j u).1.1) / m.scale j

private def empirical (e : Bool → ℕ → ℕ) (m : Model) (j : ℕ) : Measure Entry :=
  Measure.sum fun u ↦ ENNReal.ofReal (sampleWeight e m j u) • Measure.dirac (sample e m j u)

private theorem injective_entry {e : Bool → ℕ → ℕ} (ha : AvoidingPartition e) :
    Function.Injective (fun u : Bool × ℕ ↦ e u.1 u.2) := by
  rintro ⟨_ | _, i⟩ ⟨_ | _, k⟩ h
  · exact congrArg (Prod.mk false) (ha.1.1 false h)
  · exact (Set.disjoint_left.mp ha.1.2.1 ⟨i,rfl⟩ ⟨k,h.symm⟩).elim
  · exact (Set.disjoint_left.mp ha.1.2.1 ⟨k,rfl⟩ ⟨i,h⟩).elim
  · exact congrArg (Prod.mk true) (ha.1.1 true h)

private theorem empirical_finite {e : Bool → ℕ → ℕ} (ha : AvoidingPartition e)
    (m : Model) (j : ℕ) (hj : 0 < m.scale j) : IsFiniteMeasure (empirical e m j) := by
  have hs := (Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos (inv_pos.mpr hj))).comp_injective
    (injective_entry ha)
  have hsum : Summable (sampleWeight e m j) := by
    change Summable (fun u : Bool × ℕ ↦ Real.exp (-((e u.1 u.2 : ℝ) / m.scale j)) / m.scale j)
    simpa only [Function.comp_def, div_eq_mul_inv, mul_neg] using
      hs.div_const (m.scale j)
  refine ⟨?_⟩
  simpa only [empirical, Measure.sum_apply _ MeasurableSet.univ, smul_apply,
    smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _), mul_one] using hsum.tsum_ofReal_lt_top

private def empiricalRow {e : Bool → ℕ → ℕ} (ha : AvoidingPartition e)
    (m : Model) (j : ℕ) (hj : 0 < m.scale j) : FiniteMeasure Entry :=
  ⟨empirical e m j, empirical_finite ha m j hj⟩

private theorem empirical_tendsto {e : Bool → ℕ → ℕ} {m : Model} (ha : AvoidingPartition e)
    (hm : m.Realizes e) :
    Tendsto (fun j ↦ empiricalRow ha m j (hm.1 j))
      atTop (𝓝 (m.law.toFiniteMeasure : FiniteMeasure Entry)) := by
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ ?_
  have hs := hm.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hm
  change Tendsto (fun j ↦ ∫ u, f u ∂empirical e m j) atTop _
  have hi (j : ℕ) : (∫ u, f u ∂empirical e m j) =
      (∑' u, Real.exp (-(sample e m j u).1.1) * f (sample e m j u)) / m.scale j := by
    rw [empirical, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)]
    simp only [sampleWeight, Real.exp_nonneg, div_nonneg _ (hs j).le, ENNReal.toReal_ofReal,
      smul_eq_mul, div_mul_eq_mul_div, tsum_div_const]
  simpa only [hi, sample, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure] using h f

/-- Uniform in the choice of the finite family of indices at each scale. -/
theorem eventually_count_samples_lt {e : Bool → ℕ → ℕ} {m : Model} (ha : AvoidingPartition e)
    (hm : m.Realizes e) {F : Set Entry} (hF : IsClosed F) {ε : ℝ}
    (hsmall : (m.law : Measure Entry).real F < ε) (b : ℝ) :
    ∀ᶠ j in atTop, ∀ K : Finset (Bool × ℕ),
      (∀ u ∈ K, sample e m j u ∈ F ∧ (sample e m j u).1.1 ≤ b) →
      (K.card : ℝ) / m.scale j < Real.exp b * ε := by
  have hweak := FiniteMeasure.limsup_measure_closed_le_of_tendsto (empirical_tendsto ha hm) hF
  have hsmall' : (m.law : Measure Entry) F < ENNReal.ofReal ε :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr hsmall
  filter_upwards [eventually_lt_of_limsup_lt (hweak.trans_lt hsmall')] with j hj
  intro K hK
  have hs := hm.1 j
  have hsum : ENNReal.ofReal ((K.card : ℝ) * (Real.exp (-b) / m.scale j)) ≤
      (empirical e m j) F := by
    rw [empirical, Measure.sum_apply _ hF.measurableSet]
    apply le_trans _ (sum_le_tsum K)
    calc
      _ = ∑ _u ∈ K, ENNReal.ofReal (Real.exp (-b) / m.scale j) := by
        rw [Finset.sum_const,nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
      _ ≤ _ := Finset.sum_le_sum fun u hu ↦ by
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (hK u hu).1, mul_one]
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
          (Real.exp_le_exp.mpr (neg_le_neg (hK u hu).2)) hs.le)
  have hj' : empirical e m j F < ENNReal.ofReal ε := hj
  have h := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp (hsum.trans_lt hj')
  rw [Real.exp_neg] at h
  calc
    (K.card : ℝ) / m.scale j =
        Real.exp b * (K.card * ((Real.exp b)⁻¹ / m.scale j)) := by
      field_simp [(Real.exp_pos b).ne', hs.ne']
    _ < _ := mul_lt_mul_of_pos_left h (Real.exp_pos _)

/-- Mass of a bin failure on a cell comes only from the complement of its good type. -/
theorem rank_error_le {P : Law} {H : Measure Phase} {I : Set ℝ} (hI : MeasurableSet I)
    (c : Bool) {cell T : Set Phase} (hcell : MeasurableSet cell) (hT : MeasurableSet T)
    {bin : Set ℝ} (hbin : MeasurableSet bin)
    (hphase : Measure.map (fun u : Entry ↦ u.1.2) P = H)
    (hgood : ∀ p ∈ T, ∀ᵐ r ∂(bandRanks P c I).condKernel p, r ∈ bin) :
    (P : Measure Entry) {u | u.1.1 ∈ I ∧ u.2.1 = c ∧ u.1.2 ∈ cell ∧ u.2.2 ∉ bin}
      ≤ H (cell \ T) := by
  have hgood' := (ae_band_iff (P := P) (c := c) (Q := fun pr ↦ pr.1 ∈ T → pr.2 ∈ bin)
    ((measurable_fst hT).imp (measurable_snd hbin)) hI).mpr
      (Eventually.of_forall fun p ↦ by
        by_cases ht : p ∈ T
        · exact (hgood p ht).mono (fun r hr _ ↦ hr)
        · exact Eventually.of_forall fun _ h ↦ (ht h).elim)
  rw [← hphase, Measure.map_apply measurable_fst.snd (hcell.diff hT)]
  apply measure_mono_ae
  filter_upwards [hgood'] with u hu h
  exact ⟨h.2.2.1, fun ht ↦ h.2.2.2 (hu ⟨h.1,h.2.1⟩ ht)⟩

/-- The empirical ordinary coordinate records the exact residue of the sampled value. -/
theorem sample_residue {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Realizes e)
    {M : ℕ} (hM : 0 < M) (j : ℕ) (u : Bool × ℕ) :
    (sample e m j u).1.2 (m.ordinaryCoordinate (M-1)) =
      (((((e u.1 u.2 : ℕ) : ZMod M).val : ℝ) / M : ℝ) : AddCircle (1 : ℝ)) := by
  let : NeZero M := ⟨hM.ne'⟩
  obtain ⟨-, -, -, -, -, -, -, -, ho, -⟩ := hm
  have heq : (((M-1 : ℕ) : ℝ)+1) = M := by exact_mod_cast Nat.sub_add_cancel hM
  change (e u.1 u.2) • (m.frequency j (m.ordinaryCoordinate (M-1))) = _
  have hone := ZMod.toAddCircle_natCast (N := M) 1
  simp only [Nat.cast_one] at hone
  rw [ho, heq, ← ZMod.toAddCircle_apply, ← hone, ← map_nsmul, nsmul_one]

/-- Fixed integer offsets disappear uniformly on the divided input interval.
The lower bound on its length is uniform in the residue. -/
theorem eventually_affine_window {N : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    (hp : ∀ j, 0 < N j) {M : ℕ} (hM : 0 < M) {s v : ℤ} (hs : 1 ≤ s ∧ s ≤ 4)
    {L U δ : ℝ} (hL : 0 < L) (hU : L < U) (hδ : 0 < δ) :
    ∀ᶠ j in atTop, let T := N j / M
      (U-L)*T/2 ≤ ((⌈U*T⌉ - ⌈L*T⌉ : ℤ) : ℝ) ∧
      ∀ i ∈ Set.Ico ⌈L*T⌉ ⌈U*T⌉, ((s * M * i + v : ℤ) : ℝ) / N j ∈
        Icc (L-δ) (4*U+δ) := by
  have hM' : (0:ℝ) < M := Nat.cast_pos.mpr hM
  have hT : Tendsto (fun j ↦ N j / (M:ℝ)) atTop atTop :=
    hN.atTop_div_const hM'
  have hoff : Tendsto (fun j ↦ (v:ℝ) / N j) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := (v:ℝ))).mul (tendsto_inv_atTop_zero.comp hN)
  filter_upwards [hT.eventually_gt_atTop (2/(U-L)),
    hoff.eventually_const_lt (show -δ < 0 by linarith),
    hoff.eventually_lt_const hδ] with j hlarge hv₁ hv₂
  dsimp only
  let T := N j/(M:ℝ)
  have ht : 0 < T := div_pos (hp _) hM'
  have hwide : 2 < T*(U-L) := (div_lt_iff₀ (sub_pos.mpr hU)).mp hlarge
  constructor
  · change (U-L)*T/2 ≤ ((⌈U*T⌉-⌈L*T⌉ : ℤ) : ℝ)
    rw [Int.cast_sub]
    linarith [Int.le_ceil (U*T), Int.ceil_lt_add_one (L*T)]
  · intro i hi
    have hi₁ : L*T ≤ i := Int.ceil_le.mp hi.1
    have hi₂ : (i:ℝ) < U*T := Int.lt_ceil.mp hi.2
    have hr := (le_div_iff₀ ht).mpr hi₁
    have hr' := (div_lt_iff₀ ht).mpr hi₂
    have he : ((s*M*i+v : ℤ) : ℝ)/N j = (s:ℝ)*(i/T)+(v:ℝ)/N j := by
      push_cast
      dsimp only [T]
      field_simp [hM'.ne',(hp j).ne']
    rw [he]
    have hlo : (1:ℝ) ≤ s := by exact_mod_cast hs.1
    have hhi : (s:ℝ) ≤ 4 := by exact_mod_cast hs.2
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right hlo (show 0 ≤ (i:ℝ)/T by linarith)]
    · nlinarith [mul_le_mul_of_nonneg_right hhi (show 0 ≤ (i:ℝ)/T by linarith)]

end
end Submission.Obl.E197__two_common_ranks_null_on_wide_bands
