-- Adapted from this LOT tree, o060 at f6e9829, MovingPhase.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.PhaseHyperplanes
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.QuadraticIndexStability

/-! # Uniformity of the negative index when the phase hyperplane varies -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MovingPhase

open Set Filter Module GaugeInertia MorseIndex CoulombGrading.PhaseHyperplanes
open scoped Topology RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

abbrev slice (K : Submodule ℝ V) (q : V) := K ⊓ ((innerₛₗ ℝ) q).ker

local instance (K : Submodule ℝ V) [FiniteDimensional ℝ K] (q : V) : FiniteDimensional ℝ (slice K q) :=
  Submodule.finiteDimensional_of_le (show slice K q ≤ K from inf_le_left)

private theorem form_change (A : End ℝ V) (sym : A.IsSymmetric) (v w : V) (a d L : ℝ)
    (hd : 0 ≤ d) (ha : |a| ≤ d*‖v‖) (hw : ‖A w‖ ≤ L) :
    |⟪A (v-a • w),v-a • w⟫ - ⟪A v,v⟫| ≤ (2*d+d^2*‖w‖)*L*‖v‖^2 := by
  have eqn : ⟪A (v-a • w),v-a • w⟫ - ⟪A v,v⟫ =
      (-2*a)*⟪A w,v⟫ + a^2*⟪A w,w⟫ := by
    simp only [map_sub,map_smul,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
    rw [sym v w,real_inner_comm v (A w)]
    ring
  have iv := (abs_real_inner_le_norm (A w) v).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg v))
  have iw := (abs_real_inner_le_norm (A w) w).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg w))
  have sq : a^2 ≤ (d*‖v‖)^2 := by
    rw [← sq_abs a]
    exact pow_le_pow_left₀ (abs_nonneg a) ha _
  calc
    _ = |(-2*a)*⟪A w,v⟫ + a^2*⟪A w,w⟫| := congrArg abs eqn
    _ ≤ |(-2*a)*⟪A w,v⟫| + |a^2*⟪A w,w⟫| := abs_add_le ..
    _ = 2*|a| *|⟪A w,v⟫| + a^2*|⟪A w,w⟫| := by rw [abs_mul,abs_mul,abs_mul]; norm_num
    _ ≤ 2*(d*‖v‖)*(L*‖v‖) + (d*‖v‖)^2*(L*‖w‖) :=
      add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) iv (abs_nonneg _) (by positivity))
        (mul_le_mul sq iw (abs_nonneg _) (sq_nonneg _))
    _ = _ := by ring

private theorem same_count (p q w : V) (nz : ⟪q,w⟫ ≠ 0) (pn : ⟪p,w⟫ ≠ 0)
    (γ L : ℝ) (hγ : 0 < γ)
    (hp : let d := |⟪p,w⟫|⁻¹ * ‖p-q‖; (2*d+d^2*‖w‖)*L < γ/2)
    (K : Submodule ℝ V) [FiniteDimensional ℝ K] (hw : w ∈ K)
    (A : End ℝ V) (sym : A.IsSymmetric) (hAw : ‖A w‖ ≤ L)
    (gap : ∀ v : slice K q, γ*‖v‖ ≤ ‖compression A (slice K q) v‖) :
    below (compression A (slice K p)) 0 = below (compression A (slice K q)) 0 := by
  let d := |⟪p,w⟫|⁻¹ * ‖p-q‖
  let f := (innerₛₗ ℝ) q
  let k := (innerₛₗ ℝ) p
  let e : slice K q ≃ₗ[ℝ] slice K p := sliceEquiv K w hw f k nz pn
  apply below_of_quadratic_close (compression_symmetric A _ sym) (compression_symmetric A _ sym) e hγ gap
  intro v
  let a := ⟪p,w⟫⁻¹*⟪p,(v:V)⟫
  have form : ((e v : slice K p) : V) = (v:V)-a • w := sliceEquiv_apply K w hw f k nz pn v
  have prod : |⟪p,(v:V)⟫| ≤ ‖p-q‖ * ‖(v:V)‖ := by
    have h := abs_real_inner_le_norm (p-q) (v:V)
    rwa [inner_sub_left,show ⟪q,(v:V)⟫ = 0 from v.property.2,sub_zero] at h
  have ha : |a| ≤ d * ‖(v:V)‖ := by
    dsimp only [a,d]
    rw [abs_mul,abs_inv,mul_assoc]
    exact mul_le_mul_of_nonneg_left prod (inv_nonneg.mpr (abs_nonneg _))
  change |⟪(slice K p).orthogonalProjectionOnto (A (e v)), e v⟫ -
    ⟪(slice K q).orthogonalProjectionOnto (A v),v⟫| ≤ _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,form]
  exact (form_change A sym v w a d L (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (norm_nonneg _))
    ha hAw).trans (mul_le_mul_of_nonneg_right hp.le (sq_nonneg _))


/-- A single neighborhood of the reference phase works for every finite
window containing the same transverse vector. Only the Hessian on that
one vector and the inverse gap of the reference hyperplane enter the bound. -/
theorem nearby (q w : V) (nz : ⟪q,w⟫ ≠ 0) (γ L : ℝ) (hγ : 0 < γ) (_hL : 0 ≤ L) :
    ∀ᶠ p in 𝓝 q, ∀ (K : Submodule ℝ V) [FiniteDimensional ℝ K], w ∈ K →
      ∀ A : End ℝ V, A.IsSymmetric → ‖A w‖ ≤ L →
        (∀ v : slice K q, γ*‖v‖ ≤ ‖compression A (slice K q) v‖) →
        below (compression A (slice K p)) 0 = below (compression A (slice K q)) 0 := by
  let d := fun p : V => |⟪p,w⟫|⁻¹ * ‖p-q‖
  have d0 : d q = 0 := by simp [d]
  have pair : Continuous (fun p : V => ⟪p,w⟫) := continuous_id.inner continuous_const
  have cd : ContinuousAt d q := (pair.abs.continuousAt.inv₀ (abs_ne_zero.mpr nz)).mul
    (continuous_id.sub continuous_const).norm.continuousAt
  have cf : ContinuousAt (fun p => (2*d p+(d p)^2*‖w‖)*L) q :=
    ((continuousAt_const.mul cd).add ((cd.pow 2).mul continuousAt_const)).mul continuousAt_const
  have small : ∀ᶠ p in 𝓝 q, (2*d p+(d p)^2*‖w‖)*L < γ/2 := cf
    (Iio_mem_nhds (show (2*d q+(d q)^2*‖w‖)*L < γ/2 by simpa [d0] using half_pos hγ))
  filter_upwards [pair.continuousAt.eventually_ne nz,small] with p pn hp
  exact fun K _ hw A sym hAw gap => same_count p q w nz pn γ L hγ hp K hw A sym hAw gap

/-- A radius uniform over different normals and test vectors when their
transversality, lengths, the Hessian on the test, and the spectral gap are controlled. -/
theorem uniform (m B γ L : ℝ) (hm : 0 < m) (_hB : 0 ≤ B) (hγ : 0 < γ) (hL : 0 ≤ L) :
    ∃ ε > (0:ℝ), ∀ (K : Submodule ℝ V) [FiniteDimensional ℝ K] (p q w : V),
      w ∈ K → m ≤ |⟪q,w⟫| → ‖w‖ ≤ B → ‖p-q‖ ≤ ε →
      ∀ A : End ℝ V, A.IsSymmetric → ‖A w‖ ≤ L →
      (∀ v : slice K q, γ*‖v‖ ≤ ‖compression A (slice K q) v‖) →
      below (compression A (slice K p)) 0 = below (compression A (slice K q)) 0 := by
  let f := fun t : ℝ => (2*((m/2)⁻¹*t)+((m/2)⁻¹*t)^2*B)*L
  have near : ∀ᶠ t in 𝓝 (0:ℝ), f t < γ/2 ∧ t*B < m/2 := by
    have cf : Continuous f := by dsimp only [f]; fun_prop
    have cb : Continuous (fun t : ℝ => t*B) := continuous_id.mul continuous_const
    apply Filter.Eventually.and (cf.continuousAt.eventually_lt continuousAt_const (by simpa [f] using half_pos hγ))
    exact cb.continuousAt.eventually_lt continuousAt_const (by simpa using half_pos hm)
  obtain ⟨ε,hε,ok⟩ := Metric.eventually_nhds_iff.mp near
  refine ⟨ε/2,half_pos hε,?_⟩
  intro K _ p q w mem base length angle A sym test gap
  obtain ⟨hs,hd⟩ := ok (y := ‖p-q‖) (by
    rw [Real.dist_0_eq_abs,abs_norm]; exact angle.trans_lt (half_lt_self hε))
  have inner := abs_real_inner_le_norm (p-q) w
  rw [inner_sub_left] at inner
  have loss := inner.trans (mul_le_mul_of_nonneg_left length (norm_nonneg _))
  have bal := abs_sub_abs_le_abs_sub ⟪q,w⟫ ⟪p,w⟫
  rw [abs_sub_comm] at bal
  have den : m/2 ≤ |⟪p,w⟫| := by linarith only [base,hd,loss,bal]
  have pos := (half_pos hm).trans_le den
  have dn := mul_le_mul_of_nonneg_right ((inv_le_inv₀ pos (half_pos hm)).mpr den) (norm_nonneg (p-q))
  apply same_count p q w (abs_pos.mp (hm.trans_le base)) (abs_pos.mp pos) γ L hγ _ K mem A sym test gap
  dsimp only
  refine lt_of_le_of_lt ?_ hs
  dsimp only [f]
  have hdn : 0 ≤ |⟪p,w⟫|⁻¹ * ‖p-q‖ := by positivity
  apply mul_le_mul_of_nonneg_right _ hL
  exact add_le_add (mul_le_mul_of_nonneg_left dn (by norm_num))
    (mul_le_mul (pow_le_pow_left₀ hdn dn _) length (norm_nonneg _) (sq_nonneg _))


end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MovingPhase
