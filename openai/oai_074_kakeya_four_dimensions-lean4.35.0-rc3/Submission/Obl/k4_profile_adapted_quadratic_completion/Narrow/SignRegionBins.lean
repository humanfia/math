import Submission.Obl.k4_sign_projection.RootSampling
import Submission.Obl.k4_critical_conditional_row_preparation.NativeJointCap
import Submission.Obl.k4_wide_velocity_lists_scalar_preparation.DeepGeometry

/-!
An actual finite family of mesh bins meeting a univariate sign region is
bounded by its length plus its uniformly many boundary-root bins. Isolated
points and zero polynomials are included, and no coefficient bounds occur.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set

noncomputable section

def realFloorBin (β : ℝ) (j : ℤ) : Set ℝ := {x | ⌊x / β⌋ = j}

theorem measurableSet_realFloorBin {β : ℝ} (hβ : 0 < β) (j : ℤ) :
    MeasurableSet (realFloorBin β j) := by
  rw [realFloorBin, Submission.Obl.k4_critical_conditional_row_preparation.floor_bin_eq_Ico β j hβ]
  exact measurableSet_Ico

theorem volume_realFloorBin {β : ℝ} (hβ : 0 < β) (j : ℤ) :
    volume (realFloorBin β j) = ENNReal.ofReal β := by
  rw [realFloorBin, Submission.Obl.k4_critical_conditional_row_preparation.floor_bin_eq_Ico β j hβ,
    Real.volume_Ico, show ((j : ℝ) + 1) * β - (j : ℝ) * β = β by ring]

/-- Every occupied root-free bin lies ENTIRELY in the same sign region.
Therefore its whole length is paid by the original region's measure. -/
theorem polynomial_sign_region_finite_bins_bound
    (n D : ℕ) (p : Fin n → Polynomial ℝ) (hp : ∀ i, (p i).natDegree ≤ D)
    (B : Set (Fin n → SignType)) {β : ℝ} (hβ : 0 < β) (F : Finset ℤ)
    (hocc : ∀ j ∈ F, ∃ x : ℝ,
      (fun i => SignType.sign ((p i).eval x)) ∈ B ∧ ⌊x / β⌋ = j) :
    (F.card : ENNReal) * ENNReal.ofReal β ≤
      volume {x : ℝ | (fun i => SignType.sign ((p i).eval x)) ∈ B} +
        ((n * D : ℕ) : ENNReal) * ENNReal.ofReal β := by
  classical
  let roots : Finset ℝ := Finset.univ.biUnion (fun i : Fin n => (p i).roots.toFinset)
  let bad : Finset ℤ := roots.image (fun x => ⌊x / β⌋)
  let good : Finset ℤ := F \ bad
  let A : Set ℝ := {x | (fun i => SignType.sign ((p i).eval x)) ∈ B}
  have hrootsCard : roots.card ≤ n * D := by
    calc
      roots.card ≤ ∑ i : Fin n, (p i).roots.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin n, D := Finset.sum_le_sum fun i _ =>
        ((p i).roots.toFinset_card_le.trans (Polynomial.card_roots' _)).trans (hp i)
      _ = n * D := by simp
  have hbadCard : bad.card ≤ n * D := (Finset.card_image_le).trans hrootsCard
  have hwhole (j : ℤ) (hj : j ∈ good) : realFloorBin β j ⊆ A := by
    have hjF := (Finset.mem_sdiff.mp hj).1
    have hjbad := (Finset.mem_sdiff.mp hj).2
    obtain ⟨x₀, hx₀, hx₀j⟩ := hocc j hjF
    intro x hx
    have hsign : (fun i => SignType.sign ((p i).eval x)) =
        (fun i => SignType.sign ((p i).eval x₀)) := by
      funext i
      by_cases hpi : p i = 0
      · simp [hpi]
      · have hnz : ∀ y ∈ realFloorBin β j, (p i).eval y ≠ 0 := by
          intro y hy hzero
          have hyroots : y ∈ roots := Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_univ _, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpi).mpr hzero)⟩
          exact hjbad (Finset.mem_image.mpr ⟨y, hyroots, hy⟩)
        have hconn : (realFloorBin β j).OrdConnected := by
          rw [realFloorBin,
            Submission.Obl.k4_critical_conditional_row_preparation.floor_bin_eq_Ico β j hβ]
          exact ordConnected_Ico
        exact Submission.Obl.k4_sign_projection.sign_eval_eq_of_no_roots hconn hnz hx hx₀j
    change (fun i => SignType.sign ((p i).eval x)) ∈ B
    rwa [hsign]
  have hdisj : (good : Set ℤ).PairwiseDisjoint (realFloorBin β) := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    exact hij (hxi.symm.trans hxj)
  have hmass : (good.card : ENNReal) * ENNReal.ofReal β ≤ volume A := by
    calc
      (good.card : ENNReal) * ENNReal.ofReal β =
          ∑ j ∈ good, volume (realFloorBin β j) := by
        simp only [volume_realFloorBin hβ, Finset.sum_const, nsmul_eq_mul]
      _ = volume (⋃ j ∈ good, realFloorBin β j) :=
        (measure_biUnion_finset hdisj (fun j _ => measurableSet_realFloorBin hβ j)).symm
      _ ≤ volume A := by
        apply measure_mono
        intro x hx
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
        exact hwhole j hj hxj
  have hcard : F.card ≤ good.card + bad.card := by
    have heq := Finset.card_sdiff_add_card_inter F bad
    have hi := Finset.card_le_card (Finset.inter_subset_right : F ∩ bad ⊆ bad)
    dsimp [good]
    omega
  have hcast : (F.card : ENNReal) ≤ (good.card : ENNReal) + (bad.card : ENNReal) := by
    exact_mod_cast hcard
  calc
    (F.card : ENNReal) * ENNReal.ofReal β ≤
        ((good.card : ENNReal) + (bad.card : ENNReal)) * ENNReal.ofReal β :=
      mul_le_mul_left hcast _
    _ = (good.card : ENNReal) * ENNReal.ofReal β +
        (bad.card : ENNReal) * ENNReal.ofReal β := add_mul _ _ _
    _ ≤ volume A + (bad.card : ENNReal) * ENNReal.ofReal β := add_le_add hmass le_rfl
    _ ≤ volume A + ((n * D : ℕ) : ENNReal) * ENNReal.ofReal β := by
      gcongr

theorem floor_half_bin_center {β : ℝ} (hβ : 0 < β) (j : ℤ) :
    ⌊(((j : ℝ) + 1 / 2) * β) / β⌋ = j := by
  rw [mul_div_cancel_right₀ _ hβ.ne']
  apply Int.floor_eq_iff.mpr
  constructor <;> norm_num

/-- Codes whose centers are within ONE bin width of an actual sign-region
value cost only the accepted three neighboring bins. This includes the
whole-bin atlas fit error without assuming actual values equal bin centers. -/
theorem polynomial_sign_region_nearby_codes_bound
    (n D : ℕ) (p : Fin n → Polynomial ℝ) (hp : ∀ i, (p i).natDegree ≤ D)
    (B : Set (Fin n → SignType)) {β : ℝ} (hβ : 0 < β) (F : Finset ℤ)
    (hocc : ∀ j ∈ F, ∃ x : ℝ,
      (fun i => SignType.sign ((p i).eval x)) ∈ B ∧
        |((j : ℝ) + 1 / 2) * β - x| ≤ β) :
    (F.card : ENNReal) * ENNReal.ofReal β ≤
      3 * (volume {x : ℝ | (fun i => SignType.sign ((p i).eval x)) ∈ B} +
        ((n * D : ℕ) : ENNReal) * ENNReal.ofReal β) := by
  classical
  choose x hx hnear using hocc
  let value : ℤ → ℝ := fun j => if hj : j ∈ F then x j hj else 0
  have hx' (j : ℤ) (hj : j ∈ F) :
      (fun i => SignType.sign ((p i).eval (value j))) ∈ B ∧
        |((j : ℝ) + 1 / 2) * β - value j| ≤ β := by
    simpa only [value, dif_pos hj] using And.intro (hx j hj) (hnear j hj)
  let I : Finset ℤ := F.image (fun j => ⌊value j / β⌋)
  have hI : (I.card : ENNReal) * ENNReal.ofReal β ≤
      volume {x : ℝ | (fun i => SignType.sign ((p i).eval x)) ∈ B} +
        ((n * D : ℕ) : ENNReal) * ENNReal.ofReal β := by
    apply polynomial_sign_region_finite_bins_bound n D p hp B hβ I
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    exact ⟨value k, (hx' k hk).1, rfl⟩
  have hsub : F ⊆ I.biUnion (fun k => Finset.Icc (k - 1) (k + 1)) := by
    intro j hj
    apply Finset.mem_biUnion.mpr
    refine ⟨⌊value j / β⌋, Finset.mem_image.mpr ⟨j, hj, rfl⟩, ?_⟩
    have h := Submission.Obl.k4_wide_velocity_lists_scalar_preparation.floor_mem_three
      hβ (hx' j hj).2
    rwa [floor_half_bin_center hβ j] at h
  have hcard : F.card ≤ 3 * I.card := by
    calc
      F.card ≤ (I.biUnion (fun k => Finset.Icc (k - 1) (k + 1))).card := Finset.card_le_card hsub
      _ ≤ ∑ k ∈ I, (Finset.Icc (k - 1) (k + 1)).card := Finset.card_biUnion_le
      _ = ∑ _k ∈ I, 3 := by
        apply Finset.sum_congr rfl
        intro k _
        norm_num [Int.card_Icc]
        omega
      _ = 3 * I.card := by simp [Nat.mul_comm]
  have hcast : (F.card : ENNReal) ≤ 3 * (I.card : ENNReal) := by exact_mod_cast hcard
  calc
    (F.card : ENNReal) * ENNReal.ofReal β ≤ (3 * (I.card : ENNReal)) * ENNReal.ofReal β :=
      mul_le_mul_left hcast _
    _ = 3 * ((I.card : ENNReal) * ENNReal.ofReal β) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_right hI _

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
