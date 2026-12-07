/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/Filling/Broad/BaseVelocityBreadth.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/Filling/Broad/BaseVelocityBreadth.lean.
   Concrete original-law construction; no completion end theorem is used. -/
-- Adapted from this LOT tree, o267, session x1028, commit 4316121bf6f0e665480e4dc793a0b157f9e74aeb,
-- file Submission/Obl/k4_original_potential_reference_completion/Broad/BaseVelocityBreadth.lean. Existing attributions are retained below.
/- Adapted from this LOT tree, obligation o204, session x0706, branch x0706, commit
   7d685445d6f7737c24b290b9e94f6556b575e750, file Submission/Obl/k4_uniform_sampled_isotropic_branches/BaseVelocityBreadth.lean
   (namespace renamed to Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.Broad; Native.* read as x0945's adapted Narrowing.*).
   The attributions that file carries are kept below. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Norming.Renewal.GradientBreadth
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.Broad.AffineBaseCells
import Submission.Obl.k4_adapted_oscillation_tests.Glue

/-!
Planar velocity-strip caps imply breadth of the actual unit directions
(1,V)/||(1,V)|| in three dimensions, under the SAME original law.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.Broad

open Set MeasureTheory
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Norming.Renewal
open scoped ENNReal NNReal

noncomputable section

/-- An affine velocity strip cap controls every hyperplane event of the
actual normalized base directions. No later restriction inherits breadth
without this same-law test. -/
theorem original_base_velocity_hyperplane_cap
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (V : Ω → EuclideanSpace ℝ (Fin 2)) (hV : Measurable V)
    {δ B : ℝ} {threshold : ENNReal} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hB : 1 ≤ B)
    (hspeed : ∀ ω, ‖V ω‖ ≤ B)
    (hstrip : ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 → ∀ c : ℝ,
      μ (V ⁻¹' Submission.Lib.K4VelocityStrips.affineStrip n c δ) ≤ threshold)
    (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) :
    μ {ω | |inner ℝ n (unitBaseDirection (WithLp.toLp 2 ![1, V ω 0, V ω 1]))| <
      δ / (30 * B ^ 2)} ≤ threshold := by
  classical
  let d : Ω → EuclideanSpace ℝ (Fin 3) := fun ω => WithLp.toLp 2 ![1, V ω 0, V ω 1]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![n 1, n 2]
  let ρ := δ / (30 * B ^ 2)
  let R := δ / (10 * B)
  let S : Set Ω := {ω | |inner ℝ n (unitBaseDirection (d ω))| < ρ}
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hnorm (z : EuclideanSpace ℝ (Fin 3)) : ‖z‖ ≤ ∑ j, |z j| := by
    exact Submission.Obl.k4_adapted_oscillation_tests.norm_apply_le_sum_abs
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) (fun j => by simp) z
  have hdne (ω : Ω) : d ω ≠ 0 := by
    intro hz
    have hh := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) hz
    norm_num [d] at hh
  have hnormd (ω : Ω) : ‖d ω‖ ≤ 3 * B := by
    have h₀ := (PiLp.norm_apply_le (V ω) 0).trans (hspeed ω)
    have h₁ := (PiLp.norm_apply_le (V ω) 1).trans (hspeed ω)
    simp only [Real.norm_eq_abs] at h₀ h₁
    calc
      ‖d ω‖ ≤ 1 + |V ω 0| + |V ω 1| := by
        simpa [d, Fin.sum_univ_three] using hnorm (d ω)
      _ ≤ 3 * B := by linarith
  have hformula (ω : Ω) : n 0 + inner ℝ (V ω) b = inner ℝ n (d ω) := by
    simp [d, b, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_three,
      mul_comm, add_assoc]
  by_contra hfail
  have hmass : threshold < μ S := lt_of_not_ge hfail
  have htest (ω : Ω) (hω : ω ∈ S) : |n 0 + inner ℝ (V ω) b| ≤ R := by
    rw [hformula]
    have hrec : ‖d ω‖ • unitBaseDirection (d ω) = d ω := by
      simp only [unitBaseDirection, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hdne ω)), one_smul]
    have hinner : inner ℝ n (d ω) = ‖d ω‖ * inner ℝ n (unitBaseDirection (d ω)) := by
      calc
        _ = inner ℝ n (‖d ω‖ • unitBaseDirection (d ω)) := congrArg (inner ℝ n) hrec.symm
        _ = _ := real_inner_smul_right _ _ _
    rw [hinner, abs_mul, abs_of_nonneg (norm_nonneg _)]
    calc
      _ ≤ (3 * B) * ρ := mul_le_mul (hnormd ω) (le_of_lt hω) (abs_nonneg _) (by positivity)
      _ = R := by dsimp [ρ, R]; field_simp; ring
  obtain ⟨hb, ha⟩ := gradient_row_bound_from_directional_tests μ V hV S hδ hR
    (zero_le_one.trans hB) hstrip hmass (fun ω _ => hspeed ω) htest
  have hn₁ : |n 1| ≤ ‖b‖ := by simpa [b, Real.norm_eq_abs] using PiLp.norm_apply_le b 0
  have hn₂ : |n 2| ≤ ‖b‖ := by simpa [b, Real.norm_eq_abs] using PiLp.norm_apply_le b 1
  have hnrow : 1 ≤ |n 0| + 2 * ‖b‖ := by
    have hh := hnorm n
    rw [hn] at hh
    simp only [Fin.sum_univ_three] at hh
    linarith
  have hbound : 1 ≤ R + (B + 2) * (R / δ) := by nlinarith
  have hid : R + (B + 2) * (R / δ) = (δ + B + 2) / (10 * B) := by
    dsimp [R]
    field_simp
    ring
  rw [hid] at hbound
  have hsmall : (δ + B + 2) / (10 * B) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  linarith


/-- Original velocity strip caps give proper-subspace breadth of the
actual three-dimensional unit base directions. The relative half-mass
floor is measured under the SAME original law. -/
theorem original_base_direction_breadth_of_velocity_strips
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (V : Ω → EuclideanSpace ℝ (Fin 2)) (hV : Measurable V)
    {δ B : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hB : 1 ≤ B)
    (hspeed : ∀ ω, ‖V ω‖ ≤ B)
    (hstrip : ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 → ∀ c : ℝ,
      μ (V ⁻¹' Submission.Lib.K4VelocityStrips.affineStrip n c δ) ≤ μ univ / 2) :
    ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)), Module.finrank ℝ W < 3 →
      (1 / 2 : ℝ) * μ.real univ ≤ μ.real {ω |
        δ / (30 * B ^ 2) ≤ Metric.infDist
          (unitBaseDirection (WithLp.toLp 2 ![1, V ω 0, V ω 1])) (W : Set _)} := by
  classical
  let d : Ω → EuclideanSpace ℝ (Fin 3) := fun ω => WithLp.toLp 2 ![1, V ω 0, V ω 1]
  let e : Ω → EuclideanSpace ℝ (Fin 3) := fun ω => unitBaseDirection (d ω)
  let ρ := δ / (30 * B ^ 2)
  have hd : Measurable d := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp
    apply measurable_pi_iff.mpr
    intro j
    fin_cases j <;> fun_prop
  have he : Measurable e := hd.norm.inv.smul hd
  intro W hW
  have hWtop : W ≠ ⊤ := by
    intro hw
    rw [hw] at hW
    simp at hW
  have hWorth : Wᗮ ≠ ⊥ := fun hw => hWtop (Submodule.orthogonal_eq_bot_iff.mp hw)
  obtain ⟨n₀, hn₀, hn₀ne⟩ := (Submodule.ne_bot_iff (Wᗮ)).mp hWorth
  let n := unitBaseDirection n₀
  have hn : ‖n‖ = 1 := norm_unitBaseDirection hn₀ne
  have hnorth : n ∈ Wᗮ := Wᗮ.smul_mem _ hn₀
  have hinner (x : EuclideanSpace ℝ (Fin 3)) : |inner ℝ n x| ≤ Metric.infDist x (W : Set _) := by
    apply (Metric.le_infDist ⟨0, W.zero_mem⟩).mpr
    intro y hy
    have hzero : inner ℝ n y = 0 := Submodule.inner_left_of_mem_orthogonal hy hnorth
    calc
      |inner ℝ n x| = |inner ℝ n (x - y)| := by rw [inner_sub_right, hzero, sub_zero]
      _ ≤ ‖n‖ * ‖x - y‖ := abs_real_inner_le_norm _ _
      _ = dist x y := by rw [hn, one_mul, dist_eq_norm]
  let Near : Set Ω := {ω | Metric.infDist (e ω) (W : Set _) < ρ}
  have hNear : MeasurableSet Near :=
    measurableSet_lt ((Metric.continuous_infDist_pt _).measurable.comp he) measurable_const
  have hnearCap : μ Near ≤ μ univ / 2 := by
    have hsub : Near ⊆ {ω | |inner ℝ n (e ω)| < ρ} :=
      fun ω hω => (hinner (e ω)).trans_lt hω
    exact (measure_mono hsub).trans
      (original_base_velocity_hyperplane_cap μ V hV hδ hδ1 hB hspeed hstrip n hn)
  have hrealCap := ENNReal.toReal_mono
    (ENNReal.div_ne_top (measure_ne_top μ univ) (by norm_num)) hnearCap
  rw [ENNReal.toReal_div] at hrealCap
  norm_num only [ENNReal.toReal_ofNat] at hrealCap
  change μ.real Near ≤ μ.real univ / 2 at hrealCap
  have hmass := congrArg ENNReal.toReal (measure_add_measure_compl (μ := μ) hNear)
  rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hmass
  change μ.real Near + μ.real Nearᶜ = μ.real univ at hmass
  have hfar : {ω | ρ ≤ Metric.infDist (e ω) (W : Set _)} = Nearᶜ := by
    ext ω
    simp only [Near, mem_compl_iff, mem_ofPred_eq, not_lt]
  change (1 / 2 : ℝ) * μ.real univ ≤ μ.real {ω | ρ ≤ Metric.infDist (e ω) (W : Set _)}
  rw [hfar]
  linarith


/-- Actual original affine cells with planar velocity strip caps satisfy
the mass-free MK3 base-filling bound. No proper-subspace or determinant
moment hypothesis is supplied: both are derived from these strip caps. -/
theorem original_affine_base_filling_of_velocity_strips
    {X : Type*} [MeasurableSpace X] {m : ℕ}
    (inc : Measure (X × ℝ)) [IsFiniteMeasure inc]
    (S : Fin m → Set (X × ℝ)) (hS : ∀ i, MeasurableSet (S i))
    (hdisjointS : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hcover : inc (⋃ i, S i)ᶜ = 0)
    (K mesh : ℝ≥0) (hK : 0 < K) (hmesh : 0 < mesh)
    (hceiling : inc ≤ K • (inc.map Prod.fst).prod volume)
    (a : X → EuclideanSpace ℝ (Fin 3)) (ha : Measurable a) (hatime : ∀ l, a l 0 = 0)
    {Ba : ℝ} (hBa : ∀ l, ‖a l‖ ≤ Ba)
    (V : X → EuclideanSpace ℝ (Fin 2)) (hV : Measurable V)
    (labels : Fin m → Fin 3 → ℤ) (hlabels : Function.Injective labels)
    (hcode : ∀ i p, p ∈ S i → ∀ j,
      ⌊(a p.1 + p.2 • WithLp.toLp 2 ![1, V p.1 0, V p.1 1]) j / (mesh : ℝ)⌋ = labels i j)
    {C δ B : ℝ} (hC : 0 ≤ C)
    (hMK : Submission.Lib.K4ContinuousKakeya.FiniteMK 3 C)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hB : 1 ≤ B)
    (hspeed : ∀ l, ‖V l‖ ≤ B) (hpositive : 0 < inc.real univ)
    (hstrip : ∀ i, ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 → ∀ c : ℝ,
      (inc.restrict (S i)) ((fun p => V p.1) ⁻¹'
        Submission.Lib.K4VelocityStrips.affineStrip n c δ) ≤ (inc.restrict (S i)) univ / 2) :
    (δ / (120 * B ^ 2)) ^ 3 / 2 ≤
      (m : ℝ) * (8 * C * (4 : ℝ) ^ 3) ^ 2 * ((K : ℝ) * (mesh : ℝ)) ^ 3 := by
  let d : X → EuclideanSpace ℝ (Fin 3) := fun l => WithLp.toLp 2 ![1, V l 0, V l 1]
  have hd : Measurable d := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp
    apply measurable_pi_iff.mpr
    intro j
    fin_cases j <;> fun_prop
  have hρ : 0 < δ / (30 * B ^ 2) := by have := zero_lt_one.trans_le hB; positivity
  have hbroad (i : Fin m) := original_base_direction_breadth_of_velocity_strips
    (inc.restrict (S i)) (fun p => V p.1) (hV.comp measurable_fst)
    hδ hδ1 hB (fun p => hspeed p.1) (hstrip i)
  have hh := original_affine_base_filling inc S hS hdisjointS hcover K mesh hK hmesh hceiling
    a d ha hd hatime (fun _ => rfl) hBa labels hlabels hcode hC hMK
    hρ (by norm_num : (0 : ℝ) < 1 / 2) hpositive hbroad
  have hid : (((1 / 2 : ℝ) * (δ / (30 * B ^ 2))) / 2) ^ 3 / 2 =
      (δ / (120 * B ^ 2)) ^ 3 / 2 := by
    field_simp
    ring
  rw [hid] at hh
  exact hh

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.Broad
