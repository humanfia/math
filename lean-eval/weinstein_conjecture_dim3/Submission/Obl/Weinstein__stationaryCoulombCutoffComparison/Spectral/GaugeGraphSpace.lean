-- Adapted from this LOT tree, o060 at f6e9829, GaugeGraphSpace.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialGaugeProjection
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TransverseGraph
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.GaugeCoordinateBounds

/-! # A uniform physical graph estimate after compression to a moving Coulomb slice -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.GaugeGraph

open Filter Module MorseIndex GaugeInertia
open scoped Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (D : Reference V)

/-- For every smooth test, its cutoff approximations converge in the graph norm
of any bounded perturbation of the reference. -/
theorem project_test (A : End ℝ V) {M : ℝ} (hM : 0 ≤ M) (bound : ∀ v, ‖A v-D.op v‖ ≤ M*‖v‖)
    (z : V) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ‖A ((space D n).starProjection z)-A z‖ ≤ ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((‖D.op (D.op z)‖+M*‖D.op z‖)/ε)
  filter_upwards [eventually_ge_atTop (max 1 N)] with n hn
  let P := (space D n).starProjection
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one ((le_max_left ..).trans hn)
  have hn' : (‖D.op (D.op z)‖+M*‖D.op z‖)/ε ≤ (n:ℝ) :=
    hN.le.trans (by exact_mod_cast (le_max_right 1 N).trans hn)
  have t₁ := tail_bound D n z
  have t₂ := tail_bound D n (D.op z)
  have ab := norm_le_norm_sub_add (A (z-P z)) (D.op (z-P z))
  have bv := bound (z-P z)
  have dq : D.op (z-P z) = D.op z-P (D.op z) := by rw [map_sub,project_reference]
  rw [dq] at ab bv
  have err : ‖A (z-P z)‖ ≤ ‖D.op z-P (D.op z)‖ + M*‖z-P z‖ := by linarith only [ab,bv]
  rw [norm_sub_rev (A (P z)) (A z),← map_sub]
  apply le_of_mul_le_mul_left _ hn₀
  calc
    _ ≤ n*(‖D.op z-P (D.op z)‖ + M*‖z-P z‖) := mul_le_mul_of_nonneg_left err hn₀.le
    _ = n*‖D.op z-P (D.op z)‖ + M*(n*‖z-P z‖) := by ring
    _ ≤ ‖D.op (D.op z)‖+M*‖D.op z‖ := add_le_add t₂ (mul_le_mul_of_nonneg_left t₁ hM)
    _ ≤ _ := (div_le_iff₀ he).mp hn'

private def cut (W : Submodule ℝ V) [FiniteDimensional ℝ W] (A : End ℝ V) : End ℝ V :=
  W.starProjection.toLinearMap.comp (A.comp W.starProjection.toLinearMap)

private theorem cut_symmetric (W : Submodule ℝ V) [FiniteDimensional ℝ W] (A : End ℝ V)
    (hA : A.IsSymmetric) : (cut W A).IsSymmetric := by
  intro v w
  change ⟪W.starProjection (A (W.starProjection v)),w⟫ = ⟪v,W.starProjection (A (W.starProjection w))⟫
  rw [W.inner_starProjection_left_eq_right,hA,← W.inner_starProjection_left_eq_right]

private theorem cut_difference (W : Submodule ℝ V) [FiniteDimensional ℝ W] (A B : End ℝ V) {L : ℝ}
    (hL : 0 ≤ L) (ab : ∀ v, ‖A v-B v‖ ≤ L*‖v‖) (v : V) :
    ‖cut W A v - cut W B v‖ ≤ L*‖v‖ := by
  let P := W.starProjection
  change ‖P (A (P v))-P (B (P v))‖ ≤ _
  rw [← map_sub]
  exact (W.norm_starProjection_apply_le _).trans ((ab _).trans
    (mul_le_mul_of_nonneg_left (W.norm_starProjection_apply_le _) hL))

private theorem compress_cut (W T : Submodule ℝ V) [FiniteDimensional ℝ W] [FiniteDimensional ℝ T]
    (incl : T ≤ W) (A : End ℝ V) : compression (cut W A) T = compression A T := by
  ext1 v
  change T.orthogonalProjectionOnto (W.starProjection (A (W.starProjection (v:V)))) = _
  rw [Submodule.starProjection_eq_self_iff.mpr (incl v.property),
    Submodule.orthogonalProjectionOnto_starProjection_of_le incl]
  rfl

/-- The constants only involve the norm of the phase and its derivative in the
adapted reference, and the distance from the endpoint to that reference.
Both raw-reference bounds determine only the cutoff threshold. -/
theorem transverse_graph (A Q S : End ℝ V) (q : V) (hq : q ≠ 0) (hQ : Q.IsSymmetric)
    {B H J : ℝ} (hB : 0 ≤ B) (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (close : ∀ v, ‖A v-Q v‖ ≤ B*‖v‖) (roughA : ∀ v, ‖A v-D.op v‖ ≤ H*‖v‖)
    (roughQ : ∀ v, ‖Q v-D.op v‖ ≤ J*‖v‖)
    (projectedPhase : ∀ n, (spatialSpace D S n).starProjection q = (space D n).starProjection q)
    (invariant : ∀ n v, v ∈ spatialSpace D S n → (space D n).starProjection (Q v) ∈ spatialSpace D S n) :
    ∀ᶠ n : ℕ in atTop, ∀ v : transverseSpace D S q n, ‖(v:V)‖+‖A v‖ ≤
      2*‖compression A (transverseSpace D S q n) v‖ +
        2*(1+2*B+(‖Q q‖+1)/(‖q‖/2))*‖v‖ := by
  let m := ‖q‖/2
  have hm : 0 < m := half_pos (norm_pos_iff.mpr hq)
  filter_upwards [comparable_graph_norms D A hH roughA,phase_lower D q hq,project_test D Q hJ roughQ q
    (ε := 1) zero_lt_one] with n full phase tail v
  let W := space D n
  let K := spatialSpace D S n
  let T := transverseSpace D S q n
  have kw : K ≤ W := inf_le_left
  have tw : T ≤ W := inf_le_left.trans kw
  have inv (a : V) (ha : a ∈ K) : cut W Q a ∈ K := by
    change W.starProjection (Q (W.starProjection a)) ∈ K
    rw [Submodule.starProjection_eq_self_iff.mpr (kw ha)]
    exact invariant n a ha
  have proj : m ≤ ‖K.starProjection q‖ := by rw [projectedPhase]; exact phase
  have co := CoulombGap.transverse_graph_bound (cut W Q) (cut W A) (cut_symmetric W Q hQ) q K T
    inv (mem_transverseSpace D S q n) (cut_difference W A Q hB close) hm proj v
  have val : ‖cut W Q q‖ ≤ ‖Q q‖+1 := by
    change ‖W.starProjection (Q (W.starProjection q))‖ ≤ _
    apply (W.norm_starProjection_apply_le _).trans
    change ‖Q (W.starProjection q)-Q q‖ ≤ 1 at tail
    linarith only [tail,norm_le_norm_sub_add (Q (W.starProjection q)) (Q q)]
  have coef := div_le_div_of_nonneg_right val hm.le
  have err := cut_difference W A Q hB close (v:V)
  have tri := norm_le_norm_sub_add (cut W A (v:V)) (cut W Q (v:V))
  have eqv : cut W A (v:V) = W.starProjection (A v) := by
    change W.starProjection (A (W.starProjection (v:V))) = _
    rw [Submodule.starProjection_eq_self_iff.mpr (tw v.property)]
  rw [compress_cut W T tw A] at co
  have raw := full (⟨v,tw v.property⟩ : W)
  change ‖(v:V)‖+‖A v‖ ≤ 2*(‖(v:V)‖+‖W.starProjection (A v)‖) at raw
  rw [← eqv] at raw
  change ‖(v:V)‖+‖A v‖ ≤ 2*‖compression A T v‖+2*(1+2*B+(‖Q q‖+1)/m)*‖(v:V)‖
  change ‖cut W Q (v:V)‖ ≤ ‖compression A T v‖ + (B+‖cut W Q q‖/m)*‖(v:V)‖ at co
  linarith only [raw,co,err,tri,mul_le_mul_of_nonneg_right coef (norm_nonneg (v:V))]

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.GaugeGraph
