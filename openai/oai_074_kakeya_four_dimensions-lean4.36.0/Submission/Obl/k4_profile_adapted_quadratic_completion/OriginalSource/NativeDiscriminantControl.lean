/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/NativeDiscriminantControl.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/NativeDiscriminantControl.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeDiscriminant
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.UnitBaseEncoding
import Submission.Lib.K4PolynomialRemezThree.Comparison
import Submission.Lib.K4ChartLifting.Normalize

/-! Discriminant control in the exact unit coordinates of an original packet. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set MvPolynomial
open Submission.Lib.K4ChartLifting
open Submission.Obl.k4_dyadic_crop_affine_laws.Framework
open Submission.Obl.k4_clean_cover_graph_atlas
open scoped ENNReal

noncomputable section

def originalUnitBaseEncoding {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.frame b).det ≠ 0) (hκ : 0 < p.κ) : Base ≃ᵐ (Fin 3 → ℝ) :=
  (originalBaseEncoding p b hQ).trans (unitBaseEncoding p.κ hκ)

def cubeSubstitution (κ : ℝ) (j : Fin 3) : MvPolynomial (Fin 3) ℝ :=
  C (2 * κ) * X j - C κ

/-- The forward affine map from the unit cube to the actual original base. -/
def originalUnitSubstitution {W : ℕ} (p : OriginalPath W) (b : Fin p.C) :
    Fin 3 → MvPolynomial (Fin 3) ℝ :=
  let t := C ((p.bin b : ℝ) / (2 : ℝ) ^ p.T (p.lev b)) +
    C (((2 : ℝ) ^ p.T (p.lev b))⁻¹) * cubeSubstitution p.κ 0
  ![t,
    C (p.center b 0) + C (p.velocity b 0) * t +
      C (p.frame b 0 0) * cubeSubstitution p.κ 1 +
      C (p.frame b 0 1) * cubeSubstitution p.κ 2,
    C (p.center b 1) + C (p.velocity b 1) * t +
      C (p.frame b 1 0) * cubeSubstitution p.κ 1 +
      C (p.frame b 1 1) * cubeSubstitution p.κ 2]

theorem originalUnitSubstitution_degree {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (j : Fin 3) : (originalUnitSubstitution p b j).totalDegree ≤ 1 := by
  have hc (i : Fin 3) : (cubeSubstitution p.κ i).totalDegree ≤ 1 :=
    deg1_sub (deg1_C_mul _ (deg1_X _)) (deg1_C _)
  have ht : (C ((p.bin b : ℝ) / (2 : ℝ) ^ p.T (p.lev b)) +
      C (((2 : ℝ) ^ p.T (p.lev b))⁻¹) * cubeSubstitution p.κ 0).totalDegree ≤ 1 :=
    deg1_add (deg1_C _) (deg1_C_mul _ (hc _))
  fin_cases j
  · exact ht
  · exact deg1_add (deg1_add (deg1_add (deg1_C _) (deg1_C_mul _ ht))
      (deg1_C_mul _ (hc _))) (deg1_C_mul _ (hc _))
  · exact deg1_add (deg1_add (deg1_add (deg1_C _) (deg1_C_mul _ ht))
      (deg1_C_mul _ (hc _))) (deg1_C_mul _ (hc _))

theorem eval_originalUnitSubstitution {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.frame b).det ≠ 0) (hκ : 0 < p.κ) (x : Fin 3 → ℝ) :
    (fun j => eval x (originalUnitSubstitution p b j)) =
      (fun j => (originalUnitBaseEncoding p b hQ hκ).symm x j) := by
  ext j
  change _ = ((originalBaseEncoding p b hQ).symm
    ((unitBaseEncoding p.κ hκ).symm x)) j
  rw [unitBaseEncoding_symm_apply]
  change _ = (chartBaseEquiv _ _ _ _ _ _ _ _) j
  rw [chartBaseEquiv_apply]
  fin_cases j <;> simp [originalUnitSubstitution,cubeSubstitution] <;> ring

def unitNativeDiscriminant {W : ℕ} (p : OriginalPath W) (b : Fin p.C) (B : ℝ) :
    MvPolynomial (Fin 3) ℝ :=
  bind₁ (originalUnitSubstitution p b) (nativeDiscriminant (p.test b) B)

theorem unitNativeDiscriminant_degree {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hP : (p.test b).totalDegree ≤ 2) (B : ℝ) :
    (unitNativeDiscriminant p b B).totalDegree ≤ 2 :=
  (totalDegree_bind₁_le_of_le_one _ (originalUnitSubstitution_degree p b) _).trans
    (nativeDiscriminant_degree _ hP _)

theorem eval_unitNativeDiscriminant {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.frame b).det ≠ 0) (hκ : 0 < p.κ) (B : ℝ) (z : Incidence) :
    eval (originalUnitBaseEncoding p b hQ hκ (basePoint z)) (unitNativeDiscriminant p b B) =
      eval (point z.1 z.2 ∘ Fin.castSucc) (nativeDiscriminant (p.test b) B) := by
  rw [unitNativeDiscriminant,eval_bind₁',eval_originalUnitSubstitution p b hQ hκ,
    MeasurableEquiv.symm_apply_apply]
  apply congrArg (fun x : Fin 3 → ℝ => eval x (nativeDiscriminant (p.test b) B))
  funext j
  fin_cases j <;> rfl

def unitPacketBaseFactor (Nk loss τ κ : ℝ) : ENNReal :=
  packetBaseFactor Nk loss τ κ * ENNReal.ofReal ((2 * κ) ^ 3)

section Original

variable {d : ProblemData} {S η : ℝ} (hd : d.Valid S η) {k : ℕ}
    {m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df qd : ℕ} {α e : ℝ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df qd α e H)
    {τ : ℝ} {U : Finset ℝ} {loss : ℝ}

include hp in
theorem original_counted_unit_base_mem (b : Fin p.C) (z : Incidence)
    (hz : z ∈ p.counted b) :
    originalUnitBaseEncoding p b (hp.chart b).1
      (zero_lt_one.trans_le hp.one_le_slack) (basePoint z) ∈ Icc (0 : Fin 3 → ℝ) 1 := by
  simp only [originalUnitBaseEncoding,MeasurableEquiv.coe_trans,Function.comp_apply]
  exact unitBaseEncoding_mem_unit p.κ (zero_lt_one.trans_le hp.one_le_slack)
    (original_counted_normalized_base_mem hp b z hz)

include hd hp ha in
/-- The exact original full-reference cap after the unit-cube change. -/
theorem PreparedDensitySource.unit_packet_cap (hloss : 0 < loss)
    (q : PreparedDensitySource d k p a H m α S τ
      (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss) U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α))
    (hrL : p.r (p.lev b.1) ≤ d.L) :
    (q.packetLaw b.2 b.1).map (originalUnitBaseEncoding p b.1 (hp.chart b.1).1
      (zero_lt_one.trans_le hp.one_le_slack) ∘ basePoint) ≤
      (unitPacketBaseFactor (d.N k) loss τ p.κ *
        originalReference p (d.ω k) (d.ν k) b.1) • volume := by
  have hh := unit_base_cap p.κ (zero_lt_one.trans_le hp.one_le_slack) _ _
    (q.normalized_packet_cap hd hp ha hloss b hrL)
  rw [Measure.map_map (unitBaseEncoding p.κ _).measurable
    ((originalBaseEncoding p b.1 (hp.chart b.1).1).measurable.comp measurable_obsBase)] at hh
  simpa only [originalUnitBaseEncoding,MeasurableEquiv.coe_trans,Function.comp_assoc,
    unitPacketBaseFactor,mul_assoc,mul_comm,mul_left_comm] using hh

include hd hp ha in
/-- Positive prepared mass forces original unit-base volume. -/
theorem PreparedDensitySource.unit_packet_volume_floor (hloss : 0 < loss)
    (q : PreparedDensitySource d k p a H m α S τ
      (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss) U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α))
    (hrL : p.r (p.lev b.1) ≤ d.L) (hb : q.packetLaw b.2 b.1 univ ≠ 0)
    (V : Set (Fin 3 → ℝ)) (hV : MeasurableSet V)
    (hsupp : ∀ᵐ z ∂q.packetLaw b.2 b.1,
      originalUnitBaseEncoding p b.1 (hp.chart b.1).1
        (zero_lt_one.trans_le hp.one_le_slack) (basePoint z) ∈ V) :
    densityFloorCutoff (d.N k) p.κ α m ≤
      unitPacketBaseFactor (d.N k) loss τ p.κ * volume V := by
  let u := unitBaseEncoding p.κ (zero_lt_one.trans_le hp.one_le_slack)
  have hh := q.normalized_packet_volume_floor hd hp ha hloss b hrL hb
    (u ⁻¹' V) (hV.preimage u.measurable) hsupp
  have hvol : volume (u ⁻¹' V) = ENNReal.ofReal ((2 * p.κ) ^ 3) * volume V := by
    rw [← Measure.map_apply u.measurable hV]
    rw [unitBaseEncoding_map_volume]
    rfl
  rw [hvol] at hh
  simpa only [unitPacketBaseFactor,mul_assoc] using hh

end Original

/-- A uniform coefficient constant for the ACTUAL native discriminant.
The numerical volume budget is the only additional scalar condition. -/
theorem exists_prepared_discriminant_coefficient_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ProblemData} {S η : ℝ} (hd : d.Valid S η) {k : ℕ}
      {m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
      (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
      {a : AtlasData p} {Ξ : ℝ} {Mf Df qd : ℕ} {α e : ℝ}
      {H : Fin (d.W k) → Set Incidence}
      (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df qd α e H)
      {τ loss v : ℝ} {U : Finset ℝ}, 0 < loss → 0 < v → v ≤ 1 →
      (q : PreparedDensitySource d k p a H m α S τ
        (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss) U) →
      (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α)) →
      p.r (p.lev b.1) ≤ d.L → q.packetLaw b.2 b.1 univ ≠ 0 →
      ENNReal.ofReal v * unitPacketBaseFactor (d.N k) loss τ p.κ ≤
        densityFloorCutoff (d.N k) p.κ α m →
      ∀ n, |(unitNativeDiscriminant p b.1 (d.B k (p.world b.1))).coeff n| ≤
        C * (96 / v) ^ 6 * (3 * p.κ ^ 2) := by
  obtain ⟨C,hC,hremez⟩ :=
    Submission.Lib.K4PolynomialRemezThree.exists_coefficient_bound_from_base_mass 2
  refine ⟨C,hC,?_⟩
  intro d S η hd k m Mp Dp p κ₁ δ₀ σp s hp a Ξ Mf Df qd α e H ha τ loss v U
    hloss hv hv1 q b hrL hb hbudget n
  let P := unitNativeDiscriminant p b.1 (d.B k (p.world b.1))
  let V : Set (Fin 3 → ℝ) := Icc (0 : Fin 3 → ℝ) 1 ∩ {x | |eval x P| ≤ 3 * p.κ ^ 2}
  have hV : MeasurableSet V := isClosed_Icc.measurableSet.inter
    (measurableSet_le P.continuous_eval.measurable.abs measurable_const)
  obtain ⟨M,D,hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  have hB : 0 < d.B k (p.world b.1) := ((hdata k).2.2.2.1 _).2.1
  have hsupp : ∀ᵐ z ∂q.packetLaw b.2 b.1,
      originalUnitBaseEncoding p b.1 (hp.chart b.1).1
        (zero_lt_one.trans_le hp.one_le_slack) (basePoint z) ∈ V := by
    filter_upwards [ae_restrict_mem (hp.counted_measurable b.1)] with z hz
    refine ⟨original_counted_unit_base_mem hp b.1 z hz,?_⟩
    change |eval (originalUnitBaseEncoding p b.1 (hp.chart b.1).1
      (zero_lt_one.trans_le hp.one_le_slack) (basePoint z))
      (unitNativeDiscriminant p b.1 (d.B k (p.world b.1)))| ≤ 3 * p.κ ^ 2
    rw [eval_unitNativeDiscriminant p b.1 (hp.chart b.1).1
      (zero_lt_one.trans_le hp.one_le_slack) (d.B k (p.world b.1)) z]
    have hh := hp.counted_support b.1 z hz
    exact original_native_discriminant_bound hp b.1 hB z.1 hh.2.1 z.2 hh.2.2.1
  have hvolume := q.unit_packet_volume_floor hd hp ha hloss b hrL hb V hV hsupp
  have hfactor : unitPacketBaseFactor (d.N k) loss τ p.κ ≠ 0 := by
    unfold unitPacketBaseFactor packetBaseFactor
    apply mul_ne_zero
    · apply mul_ne_zero
      · apply mul_ne_zero
        · exact ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by linarith only [hd.1 k]) _))
        · exact ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
      · exact ne_of_gt (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hp.one_le_slack))
    · exact ne_of_gt (ENNReal.ofReal_pos.mpr (by have := hp.one_le_slack; positivity))
  have htop : unitPacketBaseFactor (d.N k) loss τ p.κ ≠ ⊤ := by
    unfold unitPacketBaseFactor packetBaseFactor
    finiteness
  have hvol : ENNReal.ofReal v ≤ volume V := by
    apply (ENNReal.mul_le_mul_iff_left hfactor htop).mp
    simpa only [mul_comm] using hbudget.trans hvolume
  have hP := unitNativeDiscriminant_degree p b.1 (hp.chart b.1).2.2.2.2.1
    (d.B k (p.world b.1))
  have hh := hremez P hP V v (3 * p.κ ^ 2) hv hv1 (by positivity)
    Set.inter_subset_left hvol (fun _ hx => hx.2) n
  norm_num only [Nat.cast_ofNat,mul_add,mul_one,Nat.mul_succ,Nat.mul_zero] at hh
  exact hh

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
