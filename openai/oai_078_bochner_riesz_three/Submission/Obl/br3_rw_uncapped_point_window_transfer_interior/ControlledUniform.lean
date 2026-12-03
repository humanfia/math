/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/ControlledUniform.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.SaturationB
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ControlledB
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PrefixConversion

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior

open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)

/-- Dimension changes in an all-level point-prefix bound cost twice the
change in the allowance. Separation supplies the endpoint for arbitrarily
fine binary levels. -/
theorem BinaryPrefixes.shift_dimension {ρ ψ ψ' d d' ν : ℝ} {P : Finset Plane}
    (hρ : 0 < ρ) (hsmall : ρ < 1 / 8) (hd : 0 ≤ d) (hν : 0 ≤ ν)
    (hd' : d' ≤ d + ν) (hψ : ψ' + 2 * ν ≤ ψ)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y)
    (h : BinaryPrefixes ρ ψ' d' P) : BinaryPrefixes ρ ψ d P := by
  classical
  have hρ1 : ρ < 1 := by linarith
  obtain ⟨n, -, hfine, hprev⟩ :=
    Submission.Obl.br3_rw_regularize.exists_block_scale 1 (by norm_num) ρ hρ (by linarith)
  have hsmall' : ρ < 1 / (4 * (2 : ℝ) ^ (1 : ℕ)) := by
    norm_num at hsmall ⊢
    exact hsmall
  have hfinite (j : ℕ) (hj : j ≤ n) :
      ((P.image (blockGrid 1 j)).card : ℝ) ≤ ρ ^ (-ψ) * ((2 : ℝ) ^ j) ^ d := by
    have hbase : (2 : ℝ) ^ j ≤ ρ ^ (-2 : ℝ) := by
      simpa only [Nat.one_mul] using grid_base_le_inv_sq hρ hρ1 hfine hprev hsmall' hj
    exact (h j).trans (prefix_factor_shift hρ hρ1.le
      (one_le_pow₀ (by norm_num)) hbase hν hd' hψ)
  have hcard : (P.image (blockGrid 1 n)).card = P.card :=
    Finset.card_image_of_injOn
      (Submission.Obl.br3_rw_regularize.blockGrid_injective 1 n ρ hρ hfine P hsep)
  intro j
  by_cases hj : j ≤ n
  · exact hfinite j hj
  · have hnj : n ≤ j := by omega
    calc
      ((P.image (blockGrid 1 j)).card : ℝ) ≤ P.card :=
        Nat.cast_le.mpr Finset.card_image_le
      _ ≤ ρ ^ (-ψ) * ((2 : ℝ) ^ n) ^ d := by
        simpa only [hcard] using hfinite n le_rfl
      _ ≤ ρ ^ (-ψ) * ((2 : ℝ) ^ j) ^ d :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ (by norm_num) hnj) hd)
          (by positivity)

/-- A controlled estimate with its common constants displayed, with no
sparsity, exact populations, or block-size parameter. -/
def ControlledBAt (s d b ψ η D c : ℝ) : Prop := by
  classical
  exact ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
    ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      Cfg ρ η s d P m T → BinaryPrefixes ρ ψ d P →
        c * ρ ^ (-b) * m ≤ ((P.biUnion T).card : ℝ)

theorem ControlledBAt.mono {s d b ψ η D c b' ψ' η' D' c' : ℝ}
    (h : ControlledBAt s d b ψ η D c)
    (hψ : ψ' ≤ ψ) (hη : η' ≤ η) (hb : b' ≤ b)
    (hD : D' ≤ D) (hc : c' ≤ c) (hc0 : 0 ≤ c) :
    ControlledBAt s d b' ψ' η' D' c' := by
  classical
  intro ρ hρ hρD hρ1 P m T hcfg hprefix
  have hcfg' : Cfg ρ η s d P m T :=
    hcfg.shift_dimensions hρ hη (by linarith) (by linarith)
  have hprefix' : BinaryPrefixes ρ ψ d P := by
    intro j
    exact (hprefix j).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)) (by positivity))
  have hp : ρ ^ (-b') ≤ ρ ^ (-b) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hc hp (by positivity) hc0)
    (Nat.cast_nonneg m)).trans
      (h ρ hρ (hρD.trans_le hD) hρ1 P m T hcfg' hprefix')

/-- A positive B gain yields controlled estimates on a neighborhood with
one common allowance, tolerance, cutoff and coefficient. In particular the
chosen dimension may follow the configuration and its scale. -/
theorem B.locally_controlled {s d γ e : ℝ} (he : 0 < e)
    (h : B s d ((d + s) / 2 - γ + e))
    (hs : 0 < s) (hs2 : s ≤ 2) (hd : 0 < d) (hd2 : d ≤ 2) :
    ∃ ν ψ η D c : ℝ, 0 < ν ∧ 0 < ψ ∧ 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ s' d' : ℝ, |s' - s| < ν → |d' - d| < ν →
        ControlledBAt s' d' ((d' + s') / 2 - γ + e / 2) ψ η D c := by
  classical
  obtain ⟨ψ, η, D, c, hψ, hη, hD, hc, hbound⟩ :=
    h.controlled_estimate hs hs2 hd hd2 (show 0 < e / 4 by positivity)
  let ν : ℝ := min (η / 4) (min (ψ / 8) (e / 8))
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hνη : ν ≤ η / 4 := min_le_left _ _
  have hνψ : ν ≤ ψ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hνe : ν ≤ e / 8 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ν, ψ / 2, η / 2, min D (1 / 8), c,
    hν, by positivity, by positivity, lt_min hD (by norm_num), hc, ?_⟩
  intro s' d' hs' hd' ρ hρ hρD hρ1 P m T hcfg hprefix
  have hslo := (abs_lt.mp hs').1
  have hshi := (abs_lt.mp hs').2
  have hdlo := (abs_lt.mp hd').1
  have hdhi := (abs_lt.mp hd').2
  have hcfg' : Cfg ρ η s d P m T :=
    hcfg.shift_dimensions hρ (by linarith) (by linarith) (by linarith)
  have hprefix' : BinaryPrefixes ρ ψ d P :=
    hprefix.shift_dimension hρ (hρD.trans_le (min_le_right _ _)) hd.le hν.le
      (by linarith) (by linarith) hcfg.2.2.1
  have hp : ρ ^ (-((d' + s') / 2 - γ + e / 2)) ≤
      ρ ^ (-((d + s) / 2 - γ + e) + e / 4) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hc.le)
    (Nat.cast_nonneg m)).trans
      (hbound ρ hρ (hρD.trans_le (min_le_left _ _)) hρ1 P m T hcfg' hprefix')

/-- Controlled B gains are uniform on every compact set of valid dimensions.
Unlike pointwise removal of regularity, the selected dimension may follow
the mesh and the configuration. -/
theorem uniform_controlledB_on_compact {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hne : K.Nonempty) (γ : ℝ)
    (hvalid : ∀ z ∈ K, 0 < z.1 ∧ z.1 ≤ 2 ∧ 0 < z.2 ∧ z.2 ≤ 2)
    (hgain : ∀ z ∈ K, ∃ e : ℝ, 0 < e ∧ B z.1 z.2 ((z.2 + z.1) / 2 - γ + e)) :
    ∃ e ψ η D c : ℝ, 0 < e ∧ 0 < ψ ∧ 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ z ∈ K, ControlledBAt z.1 z.2 ((z.2 + z.1) / 2 - γ + e) ψ η D c := by
  classical
  have hlocal (z : K) : ∃ e ν ψ η D c : ℝ,
      0 < e ∧ 0 < ν ∧ 0 < ψ ∧ 0 < η ∧ 0 < D ∧ 0 < c ∧
        ∀ s' d' : ℝ, |s' - z.val.1| < ν → |d' - z.val.2| < ν →
          ControlledBAt s' d' ((d' + s') / 2 - γ + e) ψ η D c := by
    obtain ⟨e, he, hB⟩ := hgain z z.property
    obtain ⟨hs, hs2, hd, hd2⟩ := hvalid z z.property
    obtain ⟨ν, ψ, η, D, c, hν, hψ, hη, hD, hc, hbound⟩ :=
      hB.locally_controlled he hs hs2 hd hd2
    exact ⟨e / 2, ν, ψ, η, D, c, by positivity, hν, hψ, hη, hD, hc, hbound⟩
  choose e ν ψ η D c he hν hψ hη hD hc hlocal using hlocal
  obtain ⟨F, hcover⟩ := hK.elim_finite_subcover
    (fun z : K => Metric.ball z.val (ν z)) (fun _ => Metric.isOpen_ball) (by
      intro z hz
      exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, by simpa using hν ⟨z, hz⟩⟩)
  have hF : F.Nonempty := by
    obtain ⟨z, hz⟩ := hne
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp (hcover hz)
    obtain ⟨hwF, _⟩ := Set.mem_iUnion.mp hw
    exact ⟨w, hwF⟩
  let e₀ := F.inf' hF e
  let ψ₀ := F.inf' hF ψ
  let η₀ := F.inf' hF η
  let D₀ := F.inf' hF D
  let c₀ := F.inf' hF c
  refine ⟨e₀, ψ₀, η₀, D₀, c₀,
    (Finset.lt_inf'_iff _).mpr (fun z _ => he z),
    (Finset.lt_inf'_iff _).mpr (fun z _ => hψ z),
    (Finset.lt_inf'_iff _).mpr (fun z _ => hη z),
    (Finset.lt_inf'_iff _).mpr (fun z _ => hD z),
    (Finset.lt_inf'_iff _).mpr (fun z _ => hc z), ?_⟩
  intro z hz
  obtain ⟨w, hw⟩ := Set.mem_iUnion.mp (hcover hz)
  obtain ⟨hwF, hnear⟩ := Set.mem_iUnion.mp hw
  have hcoords : |z.1 - w.val.1| < ν w ∧ |z.2 - w.val.2| < ν w := by
    simpa only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff] using hnear
  exact (hlocal w z.1 z.2 hcoords.1 hcoords.2).mono
    (Finset.inf'_le _ hwF) (Finset.inf'_le _ hwF)
    (by have hh : e₀ ≤ e w := Finset.inf'_le _ hwF; linarith)
    (Finset.inf'_le _ hwF) (Finset.inf'_le _ hwF) (hc w).le

/-- Fixed-slope specialization, uniform over the full closed interval of
possible point-window dimensions. -/
theorem uniform_controlledB_on_interval {s a b γ : ℝ}
    (hs : 0 < s) (hs2 : s ≤ 2) (ha : 0 < a) (hab : a ≤ b) (hb2 : b ≤ 2)
    (hgain : ∀ v ∈ Set.Icc a b, ∃ e : ℝ, 0 < e ∧ B s v ((v + s) / 2 - γ + e)) :
    ∃ e ψ η D c : ℝ, 0 < e ∧ 0 < ψ ∧ 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ v ∈ Set.Icc a b, ControlledBAt s v ((v + s) / 2 - γ + e) ψ η D c := by
  let K : Set (ℝ × ℝ) := (fun v : ℝ => (s, v)) '' Set.Icc a b
  have hK : IsCompact K := isCompact_Icc.image (continuous_const.prodMk continuous_id)
  have hne : K.Nonempty := ⟨(s, a), ⟨a, ⟨le_rfl, hab⟩, rfl⟩⟩
  have hvalid : ∀ z ∈ K, 0 < z.1 ∧ z.1 ≤ 2 ∧ 0 < z.2 ∧ z.2 ≤ 2 := by
    rintro z ⟨v, hv, rfl⟩
    exact ⟨hs, hs2, ha.trans_le hv.1, hv.2.trans hb2⟩
  have hgain' : ∀ z ∈ K, ∃ e : ℝ, 0 < e ∧ B z.1 z.2 ((z.2 + z.1) / 2 - γ + e) := by
    rintro z ⟨v, hv, rfl⟩
    exact hgain v hv
  obtain ⟨e, ψ, η, D, c, he, hψ, hη, hD, hc, hbound⟩ :=
    uniform_controlledB_on_compact hK hne γ hvalid hgain'
  exact ⟨e, ψ, η, D, c, he, hψ, hη, hD, hc,
    fun v hv => hbound (s, v) ⟨v, hv, rfl⟩⟩

/-- The complete uniform controlled B input for a marked actual window.
All constants precede the original block size, the selected point dimension,
and the configuration. -/
theorem uniform_controlledB_fixed_slope {κ γ s : ℝ} (hκ : 0 < κ) (hγ : 0 < γ)
    (hs : κ ≤ s) (hs1 : s ≤ 1 - κ) (hγs : 2 * γ ≤ s)
    (hinterval : s + κ ≤ 2 - s)
    (hepsilon : ∃ e : ℝ, 0 < e ∧ ∀ s d : ℝ,
      κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
        Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.IncidenceBound
          s d (s + e))
    (hendpoint : ∀ s : ℝ, 0 < s → s < 1 →
      Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.IncidenceBound
        s (2 - s) 1)
    (hgain : ∀ s d : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d < 2 - s →
      γ < (d - s) / 2 → γ ≤ s / 2 →
        ∃ e : ℝ, 0 < e ∧ B s d ((d + s) / 2 - γ + e)) :
    ∃ ν e ψ η D c : ℝ, 0 < ν ∧ 0 < e ∧ 0 < ψ ∧ 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ v : ℝ, s + κ - ν ≤ v → v ≤ 2 - s + ν →
        ControlledBAt s v ((v + s) / 2 - γ + e) ψ η D c := by
  obtain ⟨ν₀, e₀, ψ₀, η₀, hν₀, he₀, hψ₀, hη₀, hfamily⟩ :=
    uniform_B_fixed_slope hκ hγ hs hs1 hγs hinterval hepsilon hendpoint hgain
  let ν : ℝ := min ν₀ (κ / 4)
  have hν : 0 < ν := lt_min hν₀ (by positivity)
  have hν₀' : ν ≤ ν₀ := min_le_left _ _
  have hνκ : ν ≤ κ / 4 := min_le_right _ _
  have hs0 : 0 < s := hκ.trans_le hs
  have hs2 : s ≤ 2 := by linarith only [hs1, hκ]
  have ha : 0 < s + κ - ν := by linarith only [hs, hνκ, hκ]
  have hab : s + κ - ν ≤ 2 - s + ν := by linarith only [hinterval, hν]
  have hb2 : 2 - s + ν ≤ 2 := by linarith only [hs, hνκ, hκ]
  have hB : ∀ v ∈ Set.Icc (s + κ - ν) (2 - s + ν),
      ∃ e : ℝ, 0 < e ∧ B s v ((v + s) / 2 - γ + e) := by
    intro v hv
    refine ⟨e₀, he₀, ψ₀, η₀, hψ₀, hη₀, ?_⟩
    intro N hN
    obtain ⟨D, c, hD, hc, hbound⟩ := hfamily N hN
    exact ⟨D, c, hD, hc, hbound v (by linarith only [hv.1, hν₀'])
      (by linarith only [hv.2, hν₀'])⟩
  obtain ⟨e, ψ, η, D, c, he, hψ, hη, hD, hc, hbound⟩ :=
    uniform_controlledB_on_interval hs0 hs2 ha hab hb2 hB
  exact ⟨ν, e, ψ, η, D, c, hν, he, hψ, hη, hD, hc,
    fun v hlo hhi => hbound v ⟨hlo, hhi⟩⟩

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
