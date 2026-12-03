/- Adapted from: here:o289
   Session x1051, checked commits 45170c911 and b7d45ad82.
   Source: Submission/Obl/k4_profile_adapted_potential_completion/.
   Only the geometric atlas upgrade is exported; no completion theorem is assumed. -/
import Submission.Lib.K4PotentialAtlasUpgrade.CoherentRefinementNumerics
/-! An actual coherent strip source upgrades the potential atlas. The
old physical potential, original packet labels and original laws persist. -/

noncomputable section

namespace Submission.Lib.K4PotentialAtlasUpgrade.CoherentAtlasUpgrade

open Set MeasureTheory Quadratic
open CoherentAtlasRefinement CoherentRefinementMenus CoherentStripAtlas
open Submission.Lib.K4PotentialStripAtlas.Narrowing
open Submission.Lib.K4VelocityStrips
open scoped ENNReal RealInnerProductSpace

section Actual

variable {W m Mp Dp Mf Df q : ℕ} {p : OriginalPath W}
    {N L κ₁ δ₀ σ gain α e : ℝ} {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Geometry N Mp Dp B E)
    {a : AtlasData p} {H : Fin W → Set Incidence}
    (ha : a.Valid N L ω ν E B m s gain Mf Df q α e H)

include hp ha in
theorem single_source_mass {r β : ℝ} (hr : 0 < r)
    (n : Fin a.n → Plane) (offset : Fin a.n → ℝ) (hn : ∀ v, ‖n v‖ = 1)
    (hκ : 0 ≤ N ^ α) (hH : ∀ w, MeasurableSet (H w))
    (source : Fin a.n → Set Incidence)
    (hsource : ∀ v, source v ⊆ a.counted v ∩ H (p.world (a.original v)))
    (hstrip : ∀ v z, z ∈ source v →
      packetVelocity (((2 : ℝ) ^ p.T a.level)⁻¹) (a.frame v) (a.velocity v) z.1 ∈
        affineStrip (n v) (offset v) r) :
    let d := singleRefinement (N ^ α) r n offset
    (∑ v, ENNReal.ofReal (ω (p.world (a.original v))) *
      ((ν (p.world (a.original v))).prod volume) (source v)) ≤
    ∑ i : Fin (Fintype.card d.Label),
      ENNReal.ofReal (ω (p.world ((refinementAtlas hp ha d β (N ^ α)).original i))) *
        ((ν (p.world ((refinementAtlas hp ha d β (N ^ α)).original i))).prod volume)
          ((refinementAtlas hp ha d β (N ^ α)).counted i ∩
            H (p.world ((refinementAtlas hp ha d β (N ^ α)).original i))) := by
  let d := singleRefinement (N ^ α) r n offset
  have hbins := (singleRefinement_bins hκ hr n offset).1
  have hh := refinement_mass_identity hp ha d β hr (fun v _ => hn v) hbins hH
  apply le_trans _ hh.symm.le
  apply Finset.sum_le_sum
  intro v _
  apply mul_le_mul' le_rfl (measure_mono ?_)
  intro z hz
  refine ⟨⟨(hsource v hz).1, Set.mem_iUnion.mpr ?_⟩, (hsource v hz).2⟩
  refine ⟨⟨0, by simp [d, singleRefinement]⟩, ?_⟩
  simpa only [d, singleRefinement, Nat.cast_one, one_mul, CoherentNativeAtlas.parent] using hstrip v z hz

set_option maxHeartbeats 800000 in
include hp ha in
/-- A retained original source in one coherent strip per old fragment
gives a genuine higher-gain atlas, with all deep menus constructed.
The polynomial format exponent is fixed independently of alpha. -/
theorem single_refinement_valid (hN : 2 ≤ N) (hL : 0 < L)
    (hB : ∀ w, 0 ≤ B w) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hκ : p.κ ≤ N ^ α) (hκ4 : 4 ≤ N ^ α)
    (β : ℝ) (hβ : a.gain ≤ β) (hβgain : β ≤ gain)
    (n : Fin a.n → Plane) (offset : Fin a.n → ℝ) (hn : ∀ v, ‖n v‖ = 1)
    (hoff : ∀ v, |offset v| ≤ 4 * N ^ α +
      N ^ (-(β - a.gain) * L) / (2 * N ^ α))
    (hH : ∀ w, MeasurableSet (H w))
    (source : Fin a.n → Set Incidence)
    (hsource : ∀ v, source v ⊆ a.counted v ∩ H (p.world (a.original v)))
    (hstrip : ∀ v z, z ∈ source v →
      packetVelocity (((2 : ℝ) ^ p.T a.level)⁻¹) (a.frame v) (a.velocity v) z.1 ∈
        affineStrip (n v) (offset v) (N ^ (-(β - a.gain) * L) / (2 * N ^ α)))
    (hmass : ENNReal.ofReal (N ^ (-(4 * α)) * p.κ⁻¹ / 16) ≤
      ∑ v, ENNReal.ofReal (ω (p.world (a.original v))) *
        ((ν (p.world (a.original v))).prod volume) (source v)) :
    let r := N ^ (-(β - a.gain) * L) / (2 * N ^ α)
    let d := singleRefinement (N ^ α) r n offset
    (refinementAtlas hp ha d β (N ^ α)).Valid N L ω ν E B m s gain
      (outputExponent Mf (⌈gain * L⌉₊ + 2)) (max Df 1) q (4 * α) e H := by
  classical
  let r := N ^ (-(β - a.gain) * L) / (2 * N ^ α)
  let d := singleRefinement (N ^ α) r n offset
  let a' := refinementAtlas hp ha d β (N ^ α)
  change a'.Valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hN1 : 1 ≤ N := by linarith
  have hNpos : 0 < N := by linarith
  have hNlt : 1 < N := by linarith
  have hκ1 : 1 ≤ N ^ α := by linarith
  have hκpos : 0 < N ^ α := Real.rpow_pos_of_pos hNpos _
  have hκorig : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hκN : N ^ α ≤ N := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 hα1
  have hdelta : 0 ≤ (β - a.gain) * L := mul_nonneg (sub_nonneg.mpr hβ) hL.le
  obtain ⟨hr₀, hr1₀, hrinv₀, hfactor₀⟩ := full_gain_radius_budgets hN hκ1 hκN hdelta
  have hr : 0 < r := by simpa only [r, neg_mul] using hr₀
  have hr1 : r ≤ 1 := by simpa only [r, neg_mul] using hr1₀
  have hrinv : r⁻¹ ≤ N ^ (⌈(β - a.gain) * L⌉₊ + 2) := by
    simpa only [r, neg_mul] using hrinv₀
  have hfactor' : 2 * N ^ α * r = N ^ (-((β - a.gain) * L)) := by
    simpa only [r, neg_mul] using hfactor₀
  have hremaining : (β - a.gain) * L ≤ gain * L := by
    nlinarith [ha.2.2.2.1]
  have hrinv' : r⁻¹ ≤ N ^ (⌈gain * L⌉₊ + 2) := hrinv.trans
    (pow_le_pow_right₀ hN1 (Nat.add_le_add_right (Nat.ceil_mono hremaining) 2))
  obtain ⟨hM, hκκ, hκ', hmult, hcenter, hframe, hsize, hfmt, hcard⟩ :=
    single_strip_power_budgets hN hκ1 hκN hr hr1 Mf (⌈gain * L⌉₊ + 2) hrinv'
      (fourfold_slack hNpos.le hκ4)
  obtain ⟨he, hn', hen⟩ := singleRefinement_axes (κ := N ^ α) (r := r) (β := offset) hn
  obtain ⟨hbin, hbin'⟩ := singleRefinement_bins hκpos.le hr n offset
  have hne : Nonempty (Fin a.n) := by
    by_contra hempty
    haveI : IsEmpty (Fin a.n) := ⟨fun v => hempty ⟨v⟩⟩
    have hf := ha.2.2.2.2.2.2.2.2.2.2
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hf
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (by positivity))) hf
  let v₀ := Classical.choice hne
  have hclock : (2 : ℝ) ^ p.T a.level ≤ N ^ (Mf + 1) := by
    calc
      _ ≤ N ^ α * N ^ Mf := StripParent.time_scale_le (CoherentNativeAtlas.parent_valid hp ha v₀)
      _ ≤ N * N ^ Mf := mul_le_mul_of_nonneg_right hκN (by positivity)
      _ = _ := by rw [pow_add, pow_one]; ring
  have hoff' (v : Fin a.n) (j : Fin d.count) :
      (d.bins : ℝ) * d.radius + 2 * |d.offset v j| ≤ 12 * N ^ α := by
    change (⌈N ^ α / r⌉₊ : ℝ) * r + 2 * |offset v| ≤ 12 * N ^ α
    have hb := hoff v
    change (⌈N ^ α / r⌉₊ : ℝ) * r ≤ N ^ α + r at hbin'
    nlinarith
  have hfactor : N ^ α * (1 + (d.normalBudget : ℝ)) * d.radius =
      N ^ (-((β - a.gain) * L)) := by
    simp only [d, singleRefinement, Nat.cast_one, one_add_one_eq_two]
    calc
      _ = 2 * N ^ α * r := by ring
      _ = _ := hfactor'
  have hgain : Submission.Lib.K4PotentialStripAtlas.DeterminantWindow.gain N
      (N ^ α * (1 + (d.normalBudget : ℝ)) * d.radius) = (β - a.gain) * L := by
    rw [hfactor]
    have hh := Submission.Lib.K4PotentialStripAtlas.DeterminantWindow.gain_bounds
      (lo := (β - a.gain) * L) (hi := (β - a.gain) * L) hNlt
      (Real.rpow_pos_of_pos hNpos _) le_rfl le_rfl
    exact le_antisymm hh.2 hh.1
  have hβeq : a.gain + Submission.Lib.K4PotentialStripAtlas.DeterminantWindow.gain N
      (N ^ α * (1 + (d.normalBudget : ℝ)) * d.radius) / L = β := by
    rw [hgain]
    field_simp <;> ring
  have hdet (i : Fin (Fintype.card d.Label)) := refinement_determinant_window hp ha d
    (N ^ α) hNlt hL.ne' hκpos hr he hn' hen i
  simp only [hβeq] at hdet
  refine ⟨ha.1, ha.2.1, ha.2.2.1, lt_of_lt_of_le ha.2.2.2.1 hβ, hβgain,
    ?_, refinement_disjoint hp ha d β (N ^ α), ?_, ?_, ?_, ?_⟩
  · change (Fintype.card d.Label : ℝ) ≤ _
    rw [d.label_card, Fintype.card_fin]
    simp only [d, singleRefinement, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, one_mul]
    exact (mul_le_mul_of_nonneg_right ha.2.2.2.2.2.1 (by positivity)).trans hcard
  · intro w o
    have hh := refinement_list_bound hp ha d β (N ^ α) hr w o
    have hh' : ((a'.lists w o).card : ℝ) ≤ ((a.lists w o).card : ℝ) * 3 := by
      exact_mod_cast (show (a'.lists w o).card ≤ (a.lists w o).card * 3 by
        simpa only [a', d, singleRefinement, Nat.reduceMul, Nat.reduceAdd] using hh)
    exact hh'.trans ((mul_le_mul_of_nonneg_right (ha.2.2.2.2.2.2.2.1 w o) (by norm_num)).trans
      (by simpa only [mul_comm] using hmult))
  · intro i
    have hold := ha.2.2.2.2.2.2.2.2.1 (label d i).1
    refine ⟨hold.1, ?_, (refinement_assignment_subset hp ha d β (N ^ α) i).trans hold.2.2.1,
      (refinement_counted_subset hp ha d β (N ^ α) i).trans hold.2.2.2.1,
      ?_, (hdet i).2, refinement_potential_degree hp ha d β (N ^ α) i, ?_, ?_⟩
    · apply refinement_chart hp ha d β (4 * α) hN1 hM hκ1 hκκ hκ' hB hr he hn' hen
        (N ^ (Mf + 1)) (12 * N ^ α) (one_le_pow₀ hN1) (by linarith) hclock
        (pow_le_pow_right₀ hN1 (by omega)) hoff' hcenter
        (by simpa only [d, singleRefinement, Nat.cast_one, one_add_one_eq_two] using hframe)
        (by simpa only [d, singleRefinement, Nat.cast_one, one_add_one_eq_two] using hsize)
      simpa only [d, singleRefinement, Nat.cast_one, mul_one, one_mul, one_add_one_eq_two,
        add_assoc, show (2 : ℝ) + 2 = 4 by norm_num] using hfmt
    · exact (Real.rpow_le_rpow_of_exponent_le hN1
        (by linarith : -(p.nw a.level + β * L + 4 * α) ≤
          -(p.nw a.level + β * L + α))).trans (hdet i).1
    · intro x
      exact (refinement_potential_coeff hp ha d β (N ^ α) i x).trans (pow_le_pow_right₀ hN1 hM)
    · intro l hl t ht
      have hh := refinement_own_fit hp ha d β (N ^ α) i l hl t ht
      exact hh.trans (mul_le_mul_of_nonneg_right hκκ
        (Submission.Lib.K4XInterface.gδ_pos _ _).le)
  · intro b hi hb
    exact single_refinement_deep_bound hp ha hN1 hL.le hα hκ hκ4 β hβ n offset hn b ⟨hi, hb⟩
  · exact hmass.trans (single_source_mass hp ha hr n offset hn hκpos.le hH source hsource hstrip)

open Classical in
def sourceOffset (source : Fin a.n → Set Incidence) (offset : Fin a.n → ℝ) (v : Fin a.n) : ℝ :=
  if (source v).Nonempty then offset v else 0

include hp ha in
theorem source_offset_bound {r : ℝ} (hr : 0 < r) (hκ1 : 1 ≤ N ^ α)
    (n : Fin a.n → Plane) (offset : Fin a.n → ℝ) (hn : ∀ v, ‖n v‖ = 1)
    (source : Fin a.n → Set Incidence) (hsource : ∀ v, source v ⊆ a.counted v)
    (hstrip : ∀ v z, z ∈ source v →
      packetVelocity (((2 : ℝ) ^ p.T a.level)⁻¹) (a.frame v) (a.velocity v) z.1 ∈
        affineStrip (n v) (offset v) r) (v : Fin a.n) :
    |sourceOffset source offset v| ≤ 4 * N ^ α + r := by
  classical
  by_cases hv : (source v).Nonempty
  · simp only [sourceOffset, if_pos hv]
    obtain ⟨z, hz⟩ := hv
    have hold := CoherentNativeAtlas.parent_valid hp ha v
    exact strip_offset_bound_at_line _ hold hκ1 (hn v) z.1
      (hold.2.2.2.2.2.2.2.2.2.2.1 z (hsource v hz)).2.1 (hstrip v z hz)
  · simp only [sourceOffset, if_neg hv, abs_zero]
    positivity

include hp ha in
/-- The practical constructor needs only a retained original source
and its coherent velocity strip. Inactive offsets are set to zero, so
no extra coefficient or offset hypothesis is required. -/
theorem upgrade_of_coherent_source (hN : 2 ≤ N) (hL : 0 < L)
    (hB : ∀ w, 0 ≤ B w) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hκ : p.κ ≤ N ^ α) (hκ4 : 4 ≤ N ^ α)
    (β : ℝ) (hβ : a.gain ≤ β) (hβgain : β ≤ gain)
    (n : Fin a.n → Plane) (offset : Fin a.n → ℝ) (hn : ∀ v, ‖n v‖ = 1)
    (hH : ∀ w, MeasurableSet (H w))
    (source : Fin a.n → Set Incidence)
    (hsource : ∀ v, source v ⊆ a.counted v ∩ H (p.world (a.original v)))
    (hstrip : ∀ v z, z ∈ source v →
      packetVelocity (((2 : ℝ) ^ p.T a.level)⁻¹) (a.frame v) (a.velocity v) z.1 ∈
        affineStrip (n v) (offset v) (N ^ (-(β - a.gain) * L) / (2 * N ^ α)))
    (hmass : ENNReal.ofReal (N ^ (-(4 * α)) * p.κ⁻¹ / 16) ≤
      ∑ v, ENNReal.ofReal (ω (p.world (a.original v))) *
        ((ν (p.world (a.original v))).prod volume) (source v)) :
    ∃ a' : AtlasData p, a'.level = a.level ∧ a'.gain = β ∧
      a'.Valid N L ω ν E B m s gain (outputExponent Mf (⌈gain * L⌉₊ + 2))
        (max Df 1) q (4 * α) e H ∧
      ∃ old : Fin a'.n → Fin a.n,
        (∀ i, a'.original i = a.original (old i)) ∧
        (∀ i, a'.potential i = a.potential (old i)) ∧
        (∀ i, a'.assigned i ⊆ a.assigned (old i)) ∧
        ∀ i, a'.counted i ⊆ a.counted (old i) := by
  classical
  have hNpos : 0 < N := by linarith
  have hr : 0 < N ^ (-(β - a.gain) * L) / (2 * N ^ α) := by positivity
  let off := sourceOffset source offset
  have hstr : ∀ v z, z ∈ source v →
      packetVelocity (((2 : ℝ) ^ p.T a.level)⁻¹) (a.frame v) (a.velocity v) z.1 ∈
        affineStrip (n v) (off v) (N ^ (-(β - a.gain) * L) / (2 * N ^ α)) := by
    intro v z hz
    simpa only [off, sourceOffset, if_pos (show (source v).Nonempty from ⟨z, hz⟩)] using hstrip v z hz
  have hv := single_refinement_valid hp ha hN hL hB hα hα1 hκ hκ4 β hβ hβgain n off hn
    (source_offset_bound hp ha hr (by linarith) n offset hn source
      (fun v z hz => (hsource v hz).1) hstrip) hH source hsource hstr hmass
  let d := singleRefinement (N ^ α) (N ^ (-(β - a.gain) * L) / (2 * N ^ α)) n off
  refine ⟨refinementAtlas hp ha d β (N ^ α), rfl, rfl, hv, fun i => (label d i).1,
    fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · exact refinement_assignment_subset hp ha d β (N ^ α)
  · exact refinement_counted_subset hp ha d β (N ^ α)

end Actual

end Submission.Lib.K4PotentialAtlasUpgrade.CoherentAtlasUpgrade
