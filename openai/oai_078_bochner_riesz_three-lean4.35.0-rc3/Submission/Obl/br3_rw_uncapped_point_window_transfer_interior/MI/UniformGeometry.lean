/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/MI/UniformGeometry.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.ProfileWindow
import Submission.Obl.br3_bourgain_subset_projection.SumProduct00

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (ExactProfile mesh mesh_pos)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection
open scoped Classical

/-- A positive proportion of the original depth gives the relative-scale
inequality used by the uniform geometric budget. -/
theorem wmesh_le_rpow_of_relative_length {N n a b : ℕ} {ρ ℓ : ℝ}
    (hρ : 0 < ρ) (hℓ : 0 ≤ ℓ) (hscale : mesh N n ≤ ρ)
    (hlength : ℓ * n ≤ (b - a : ℕ)) : wmesh N a b ≤ ρ ^ ℓ := by
  have hlog := Real.log_le_log (mesh_pos N n) hscale
  rw [Submission.Obl.br3_rw_multiscale_of_expansion.log_mesh] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hℓ
  have hA : 0 ≤ (N : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hlen := mul_le_mul_of_nonneg_left hlength hA
  have hmesh : mesh N (b - a) ≤ ρ ^ ℓ := by
    apply (Real.log_le_log_iff (mesh_pos _ _) (Real.rpow_pos_of_pos hρ _)).mp
    rw [Submission.Obl.br3_rw_multiscale_of_expansion.log_mesh, Real.log_rpow hρ]
    nlinarith only [hmul, hlen]
  apply le_trans ?_ hmesh
  dsimp [wmesh]
  linarith [mesh_pos N (b - a)]

/-- Reserving at most three terminal blocks loses only a factor two in a
long window's relative length once the coarse horizon is at least three. -/
theorem wmesh_le_rpow_of_reserved_length {N n H a b : ℕ} {ρ ℓ : ℝ}
    (hρ : 0 < ρ) (hℓ : 0 ≤ ℓ) (hH : 3 ≤ H) (hnH : n ≤ H + 3)
    (hscale : mesh N n ≤ ρ) (hlength : ℓ * H ≤ (b - a : ℕ)) :
    wmesh N a b ≤ ρ ^ (ℓ / 2) := by
  apply wmesh_le_rpow_of_relative_length hρ (by positivity) hscale
  have hnH' : (n : ℝ) ≤ H + 3 := by exact_mod_cast hnH
  have hH' : (3 : ℝ) ≤ H := by exact_mod_cast hH
  have hcompare := mul_le_mul_of_nonneg_left (show (n : ℝ) ≤ 2 * H by linarith) hℓ
  nlinarith only [hcompare, hlength]

/-- All constants of the actual window geometry cost an arbitrarily small
power of the relative mesh. The original tolerance and the chord error are
chosen before the block size, uniformly over both window dimensions. -/
theorem exists_window_geometry_budget_fixed_error {ζ ψ : ℝ}
    (hζ : 0 < ζ) (hψ : 0 < ψ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ℓ : ℝ, 0 < ℓ →
      ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, ∃ D : ℝ, 0 < D ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 → ∀ a b : ℕ,
        wmesh N a b ≤ ρ ^ ℓ → ∀ s v : ℝ, s ≤ 1 → v ≤ 2 →
          9 * (mesh N (b - a)) ^ (-ε) * (16 * (2 : ℝ) ^ N) ^ v ≤
              (wmesh N a b) ^ (-ζ) ∧
            ρ ^ (-η) * (48 : ℝ) ^ s ≤ (wmesh N a b) ^ (-ζ) ∧
            (wmesh N a b) ^ (-ε) * ((2 : ℝ) ^ N) ^ v ≤
              (wmesh N a b) ^ (-ψ) := by
  let ε := min (ζ / 4) (ψ / 4)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεζ : ε ≤ ζ / 4 := min_le_left _ _
  have hεψ : ε ≤ ψ / 4 := min_le_right _ _
  refine ⟨ε, hε, ?_⟩
  intro ℓ hℓ
  let η := ℓ * ζ / 4
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨η, hη, ?_⟩
  intro N
  let C : ℝ := max (9 * (16 * (2 : ℝ) ^ N) ^ (2 : ℕ))
    (max 48 (((2 : ℝ) ^ N) ^ (2 : ℕ)))
  obtain ⟨D, hD, -, hbound⟩ :=
    Submission.Obl.br3_bourgain_subset_projection.Counting.exists_power_bound C
      (mul_pos hℓ hε)
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρD hρ1 a b hwindow s v hs hv
  have hσ : 0 < wmesh N a b := wmesh_pos _ _ _
  have hσ1 : wmesh N a b < 1 := hwindow.trans_lt
    (Real.rpow_lt_one hρ.le hρ1 hℓ)
  have hscale (t : ℝ) (ht : 0 ≤ t) :
      ρ ^ (-(ℓ * t)) ≤ (wmesh N a b) ^ (-t) := by
    calc
      _ = (ρ ^ ℓ) ^ (-t) := by rw [← Real.rpow_mul hρ.le]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hσ hwindow (neg_nonpos.mpr ht)
  have hC : C ≤ (wmesh N a b) ^ (-ε) :=
    (hbound ρ hρ hρD.le).trans (hscale ε hε.le)
  have hbase : 1 ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
  have hpbase : 1 ≤ 16 * (2 : ℝ) ^ N := by linarith
  have hpointC : 9 * (16 * (2 : ℝ) ^ N) ^ v ≤ C := by
    calc
      _ ≤ 9 * (16 * (2 : ℝ) ^ N) ^ (2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hpbase hv) (by norm_num)
      _ = 9 * (16 * (2 : ℝ) ^ N) ^ (2 : ℕ) := by rw [Real.rpow_two]
      _ ≤ C := le_max_left _ _
  have hlineC : (48 : ℝ) ^ s ≤ C := by
    calc
      _ ≤ (48 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hs
      _ = 48 := Real.rpow_one _
      _ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hblockC : ((2 : ℝ) ^ N) ^ v ≤ C := by
    calc
      _ ≤ ((2 : ℝ) ^ N) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase hv
      _ = ((2 : ℝ) ^ N) ^ (2 : ℕ) := by rw [Real.rpow_two]
      _ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hmeshs : wmesh N a b ≤ mesh N (b - a) := by
    dsimp [wmesh]
    linarith [mesh_pos N (b - a)]
  have herror : (mesh N (b - a)) ^ (-ε) ≤ (wmesh N a b) ^ (-ε) :=
    Real.rpow_le_rpow_of_nonpos hσ hmeshs (by linarith)
  have htwice (t : ℝ) (ht : 2 * ε ≤ t) :
      (wmesh N a b) ^ (-ε) * (wmesh N a b) ^ (-ε) ≤
        (wmesh N a b) ^ (-t) := by
    rw [← Real.rpow_add hσ]
    exact Real.rpow_le_rpow_of_exponent_ge hσ hσ1.le (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = (mesh N (b - a)) ^ (-ε) * (9 * (16 * (2 : ℝ) ^ N) ^ v) := by ring
      _ ≤ (wmesh N a b) ^ (-ε) * (wmesh N a b) ^ (-ε) :=
        mul_le_mul herror (hpointC.trans hC) (by positivity) (by positivity)
      _ ≤ _ := htwice ζ (by linarith)
  · have hρtol : ρ ^ (-η) ≤ (wmesh N a b) ^ (-(ζ / 4)) := by
      simpa only [η, mul_div_assoc] using hscale (ζ / 4) (by positivity)
    calc
      _ ≤ (wmesh N a b) ^ (-(ζ / 4)) * (wmesh N a b) ^ (-ε) :=
        mul_le_mul hρtol (hlineC.trans hC) (by positivity) (by positivity)
      _ = (wmesh N a b) ^ (-(ζ / 4) + -ε) := (Real.rpow_add hσ _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hσ hσ1.le (by linarith)
  · exact (mul_le_mul_of_nonneg_left (hblockC.trans hC) (by positivity)).trans
      (htwice ψ (by linarith))

/-- The fixed-error budget specialised to a chosen positive length fraction. -/
theorem exists_window_geometry_budget {ℓ ζ ψ : ℝ}
    (hℓ : 0 < ℓ) (hζ : 0 < ζ) (hψ : 0 < ψ) :
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ ∀ N : ℕ, ∃ D : ℝ, 0 < D ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 → ∀ a b : ℕ,
        wmesh N a b ≤ ρ ^ ℓ → ∀ s v : ℝ, s ≤ 1 → v ≤ 2 →
          9 * (mesh N (b - a)) ^ (-ε) * (16 * (2 : ℝ) ^ N) ^ v ≤
              (wmesh N a b) ^ (-ζ) ∧
            ρ ^ (-η) * (48 : ℝ) ^ s ≤ (wmesh N a b) ^ (-ζ) ∧
            (wmesh N a b) ^ (-ε) * ((2 : ℝ) ^ N) ^ v ≤
              (wmesh N a b) ^ (-ψ) := by
  obtain ⟨ε, hε, hbudget⟩ := exists_window_geometry_budget_fixed_error hζ hψ
  obtain ⟨η, hη, hdata⟩ := hbudget ℓ hℓ
  exact ⟨ε, η, hε, hη, hdata⟩

/-- Uniform actual B-window data. The input loss and profile error precede
`N`; no cardinality cap on the original points or pencils is needed. -/
theorem exists_uniform_chord_window_data_fixed_error {ζ ψ : ℝ}
    (hζ : 0 < ζ) (hψ : 0 < ψ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ℓ : ℝ, 0 < ℓ →
      ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N →
      ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
        ∀ n R a b : ℕ, a < b → b ≤ n → ρ ≤ mesh N b → wmesh N a b ≤ ρ ^ ℓ →
          ∀ (s d₀ : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
            0 ≤ s → s ≤ 1 → Cfg ρ η s d₀ P m T →
            ∀ _hp : ExactProfile n (2 ^ (2 * N)) R P (blockGrid N),
              ChordControlled (gridLogProfile N P) ε a b →
              0 ≤ chordSlope (gridLogProfile N P) a b →
              chordSlope (gridLogProfile N P) a b ≤ 2 →
              ∀ x₀ ∈ P,
                WCfg (wmesh N a b) ((wmesh N a b) ^ (-ζ)) 8 s
                  (chordSlope (gridLogProfile N P) a b) (wY N a b P x₀)
                  (wSp N a b P T x₀) (wν N a b P T m x₀) ∧
                ∀ Q : Finset Plane, Q ⊆ wY N a b P x₀ →
                  BinaryPrefixes (wmesh N a b) ψ (chordSlope (gridLogProfile N P) a b) Q := by
  obtain ⟨ε, hε, hbudget⟩ := exists_window_geometry_budget_fixed_error hζ hψ
  refine ⟨ε, hε, ?_⟩
  intro ℓ hℓ
  obtain ⟨η, hη, hdata⟩ := hbudget ℓ hℓ
  refine ⟨η, hη, ?_⟩
  intro N hN
  obtain ⟨D, hD, hbud⟩ := hdata N
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρD hρ1 n R a b hab hbn hρmesh hwindow s d₀ P m T hs hs1 hcfg hp
    hchord hv hv2 x₀ hx₀
  obtain ⟨hpoint, hline, hprefix⟩ := hbud ρ hρ hρD hρ1 a b hwindow s
    (chordSlope (gridLogProfile N P) a b) hs1 hv2
  refine ⟨window_wcfg_of_chord_controlled hN hab hbn hρ hρ1 hη.le hρmesh hs
    hε.le hcfg hp hchord hv hpoint hline hx₀, ?_⟩
  exact fun Q hQ => wY_binary_prefixes_of_chord_controlled hN hab hbn hcfg.1 hp
    hε.le hchord hv hprefix hx₀ Q hQ

/-- The uniform chord data after fixing a length fraction. -/
theorem exists_uniform_chord_window_data {ℓ ζ ψ : ℝ}
    (hℓ : 0 < ℓ) (hζ : 0 < ζ) (hψ : 0 < ψ) :
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ ∀ N : ℕ, 0 < N →
      ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
        ∀ n R a b : ℕ, a < b → b ≤ n → ρ ≤ mesh N b → wmesh N a b ≤ ρ ^ ℓ →
          ∀ (s d₀ : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
            0 ≤ s → s ≤ 1 → Cfg ρ η s d₀ P m T →
            ∀ _hp : ExactProfile n (2 ^ (2 * N)) R P (blockGrid N),
              ChordControlled (gridLogProfile N P) ε a b →
              0 ≤ chordSlope (gridLogProfile N P) a b →
              chordSlope (gridLogProfile N P) a b ≤ 2 →
              ∀ x₀ ∈ P,
                WCfg (wmesh N a b) ((wmesh N a b) ^ (-ζ)) 8 s
                  (chordSlope (gridLogProfile N P) a b) (wY N a b P x₀)
                  (wSp N a b P T x₀) (wν N a b P T m x₀) ∧
                ∀ Q : Finset Plane, Q ⊆ wY N a b P x₀ →
                  BinaryPrefixes (wmesh N a b) ψ (chordSlope (gridLogProfile N P) a b) Q := by
  obtain ⟨ε, hε, hdata⟩ := exists_uniform_chord_window_data_fixed_error hζ hψ
  obtain ⟨η, hη, hbudget⟩ := hdata ℓ hℓ
  exact ⟨ε, η, hε, hη, hbudget⟩

/-- The same pre-block-size tolerance suffices for all superlinear R
windows, uniformly in the selected dimension from zero to two. -/
theorem exists_uniform_superlinear_window_wcfg {ℓ ζ : ℝ}
    (hℓ : 0 < ℓ) (hζ : 0 < ζ) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N →
      ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
        ∀ n R a b : ℕ, a ≤ b → b ≤ n → ρ ≤ mesh N b → wmesh N a b ≤ ρ ^ ℓ →
          ∀ (s d₀ v : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
            0 ≤ s → s ≤ 1 → 0 ≤ v → v ≤ 2 → Cfg ρ η s d₀ P m T →
            ∀ _hp : ExactProfile n (2 ^ (2 * N)) R P (blockGrid N),
              (∀ k : ℕ, a ≤ k → k ≤ b →
                v * ((k : ℝ) - a) ≤ gridLogProfile N P k - gridLogProfile N P a) →
              ∀ x₀ ∈ P,
                WCfg (wmesh N a b) ((wmesh N a b) ^ (-ζ)) 8 s v
                  (wY N a b P x₀) (wSp N a b P T x₀) (wν N a b P T m x₀) := by
  obtain ⟨ε, η, hε, hη, hbudget⟩ := exists_window_geometry_budget hℓ hζ zero_lt_one
  refine ⟨η, hη, ?_⟩
  intro N hN
  obtain ⟨D, hD, hbud⟩ := hbudget N
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρD hρ1 n R a b hab hbn hρmesh hwindow s d₀ v P m T hs hs1 hv hv2
    hcfg hp hlower x₀ hx₀
  obtain ⟨hpoint, hline, -⟩ := hbud ρ hρ hρD hρ1 a b hwindow s v hs1 hv2
  have hmesh1 : mesh N (b - a) ≤ 1 := by
    simpa only [mesh, Nat.mul_zero, pow_zero, div_one] using
      Submission.Obl.br3_rw_multiscale_of_expansion.mesh_mono N (Nat.zero_le (b - a))
  have herror : 1 ≤ (mesh N (b - a)) ^ (-ε) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (mesh_pos _ _) hmesh1 (by linarith)
  refine window_wcfg_of_superlinear hN hab hbn hρ hρ1 hη.le hρmesh hs hv
    ?_ hline hcfg hp hlower hx₀
  simpa only [mul_one] using (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left herror (by norm_num : (0 : ℝ) ≤ 9)) (by positivity)).trans
      hpoint

/-- Half the prefix allowance pays the factor eight needed when the
incidence width is absorbed into the scale of the B estimate. -/
theorem binaryPrefixes_eight_of_half {σ ψ v : ℝ} {Q : Finset Plane}
    (hσ : 0 < σ) (hψ : 0 ≤ ψ) (hsmall : σ ≤ 1 / 64)
    (hprefix : BinaryPrefixes σ (ψ / 2) v Q) : BinaryPrefixes (8 * σ) ψ v Q := by
  have h8σ : 0 < 8 * σ := by positivity
  have hlog : Real.log σ ≤ -2 * Real.log 8 := by
    have hh := Real.log_le_log hσ hsmall
    rw [one_div, Real.log_inv, show (64 : ℝ) = (8 : ℝ) ^ 2 by norm_num,
      Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    simpa only [neg_mul] using hh
  have hbudget : σ ^ (-(ψ / 2)) ≤ (8 * σ) ^ (-ψ) := by
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hσ _)
      (Real.rpow_pos_of_pos h8σ _)).mp
    rw [Real.log_rpow hσ, Real.log_rpow h8σ, Real.log_mul (by norm_num) hσ.ne']
    have hmul := mul_le_mul_of_nonneg_left hlog hψ
    nlinarith only [hmul]
  intro j
  exact (hprefix j).trans (mul_le_mul_of_nonneg_right hbudget (by positivity))

/-- The uniform B-window data at the scale actually used by the thick
incidence adapter: geometry stays at `σ`, and its hereditary point-prefix
condition is stated at `8σ`. -/
theorem exists_uniform_thick_chord_window_data_fixed_error {ζ ψ : ℝ}
    (hζ : 0 < ζ) (hψ : 0 < ψ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ℓ : ℝ, 0 < ℓ →
      ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N →
      ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
        ∀ n R a b : ℕ, a < b → b ≤ n → ρ ≤ mesh N b → wmesh N a b ≤ ρ ^ ℓ →
          ∀ (s d₀ : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
            0 ≤ s → s ≤ 1 → Cfg ρ η s d₀ P m T →
            ∀ _hp : ExactProfile n (2 ^ (2 * N)) R P (blockGrid N),
              ChordControlled (gridLogProfile N P) ε a b →
              0 ≤ chordSlope (gridLogProfile N P) a b →
              chordSlope (gridLogProfile N P) a b ≤ 2 →
              ∀ x₀ ∈ P,
                WCfg (wmesh N a b) ((wmesh N a b) ^ (-ζ)) 8 s
                  (chordSlope (gridLogProfile N P) a b) (wY N a b P x₀)
                  (wSp N a b P T x₀) (wν N a b P T m x₀) ∧
                ∀ Q : Finset Plane, Q ⊆ wY N a b P x₀ →
                  BinaryPrefixes (8 * wmesh N a b) ψ
                    (chordSlope (gridLogProfile N P) a b) Q := by
  obtain ⟨ε, hε, hdata⟩ := exists_uniform_chord_window_data_fixed_error hζ
    (show 0 < ψ / 2 by positivity)
  refine ⟨ε, hε, ?_⟩
  intro ℓ hℓ
  obtain ⟨η, hη, hbudget⟩ := hdata ℓ hℓ
  refine ⟨η, hη, ?_⟩
  intro N hN
  obtain ⟨D₀, hD₀, hwindow⟩ := hbudget N hN
  let D := min D₀ ((1 / 64 : ℝ) ^ (ℓ⁻¹))
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρD hρ1 n R a b hab hbn hρmesh hscale s d₀ P m T hs hs1 hcfg hp
    hchord hv hv2 x₀ hx₀
  obtain ⟨hW, hprefix⟩ := hwindow ρ hρ (hρD.trans_le (min_le_left _ _)) hρ1
    n R a b hab hbn hρmesh hscale s d₀ P m T hs hs1 hcfg hp hchord hv hv2 x₀ hx₀
  have hρsmall : ρ < (1 / 64 : ℝ) ^ (ℓ⁻¹) := hρD.trans_le (min_le_right _ _)
  have hsmall : wmesh N a b ≤ 1 / 64 := by
    apply hscale.trans
    calc
      ρ ^ ℓ ≤ (((1 / 64 : ℝ) ^ (ℓ⁻¹)) ^ ℓ) :=
        Real.rpow_le_rpow hρ.le hρsmall.le hℓ.le
      _ = 1 / 64 := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 64),
          inv_mul_cancel₀ hℓ.ne', Real.rpow_one]
  exact ⟨hW, fun Q hQ => binaryPrefixes_eight_of_half (wmesh_pos _ _ _) hψ.le
    hsmall (hprefix Q hQ)⟩

/-- Thick-window data specialised to a fixed positive length fraction. -/
theorem exists_uniform_thick_chord_window_data {ℓ ζ ψ : ℝ}
    (hℓ : 0 < ℓ) (hζ : 0 < ζ) (hψ : 0 < ψ) :
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ ∀ N : ℕ, 0 < N →
      ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
        ∀ n R a b : ℕ, a < b → b ≤ n → ρ ≤ mesh N b → wmesh N a b ≤ ρ ^ ℓ →
          ∀ (s d₀ : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
            0 ≤ s → s ≤ 1 → Cfg ρ η s d₀ P m T →
            ∀ _hp : ExactProfile n (2 ^ (2 * N)) R P (blockGrid N),
              ChordControlled (gridLogProfile N P) ε a b →
              0 ≤ chordSlope (gridLogProfile N P) a b →
              chordSlope (gridLogProfile N P) a b ≤ 2 →
              ∀ x₀ ∈ P,
                WCfg (wmesh N a b) ((wmesh N a b) ^ (-ζ)) 8 s
                  (chordSlope (gridLogProfile N P) a b) (wY N a b P x₀)
                  (wSp N a b P T x₀) (wν N a b P T m x₀) ∧
                ∀ Q : Finset Plane, Q ⊆ wY N a b P x₀ →
                  BinaryPrefixes (8 * wmesh N a b) ψ
                    (chordSlope (gridLogProfile N P) a b) Q := by
  obtain ⟨ε, hε, hdata⟩ := exists_uniform_thick_chord_window_data_fixed_error hζ hψ
  obtain ⟨η, hη, hbudget⟩ := hdata ℓ hℓ
  exact ⟨ε, η, hε, hη, hbudget⟩

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
