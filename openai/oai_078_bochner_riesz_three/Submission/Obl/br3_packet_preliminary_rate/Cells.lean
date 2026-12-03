import Submission.Obl.br3_packet_preliminary_rate.BoxBessel
import Submission.Obl.br3_mixed_packet_decay_and_tails
import Submission.Obl.br3_reference_phase_root_fourier_frame.ZetaInverse

/-!
# Coarse cells, contributors and the coarse mass bound

The sites of a packet system are grouped into coarse cells: the time box of the site, and the
grid cells of mesh `ρ_t` of its velocity center `W` and of its position transported to the root
time, `Y + (1/2 - c) W`.  The potential contributors of a cell are the root atoms with nonzero
coefficient whose velocity is within `r ρ_t` and whose position is within `(r + 2) ρ_t` of the
cell (sup-norm, in cell units), `r = 2R + 1`.

* A root atom which is not a potential contributor of the cell of a site has disjoint velocity
  support from the site, or a mixed displacement `|Y - X - (c - 1/2) V| ≥ ρ_t`; the accepted
  mixed decay (o108) then bounds its pairing by `C (ρ₀/ρ_t)^(K+1)`.
* Hence the pairing of a site with the whole root synthesis differs from the pairing with the
  contributor superposition by at most `δ Σ |co|`.
* Above an output floor this tail is absorbed, and the Bessel bound of one time box gives
  `Σ_{sites of the cell} m_O ≤ 4 C_B Σ_{contributors} |co|²`.
-/

namespace Submission.Obl.br3_packet_preliminary_rate

open MeasureTheory Finset
open scoped ContDiff

theorem abs_coord_le_norm (x : E2) (j : Fin 2) : |x j| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x j

theorem norm_le_abs_add_abs (x : E2) : ‖x‖ ≤ |x 0| + |x 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by positivity)]
  simp only [Real.norm_eq_abs]
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), sq_abs (x 0), sq_abs (x 1),
    mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1))]

/-- Nearness of a planar point to the grid cell `k` of mesh `h`, in cell units (sup norm). -/
def NearCell (h r : ℝ) (k : ℤ × ℤ) (x : E2) : Prop :=
  |x 0 / h - ((k.1 : ℝ) + 1 / 2)| ≤ r ∧ |x 1 / h - ((k.2 : ℝ) + 1 / 2)| ≤ r

/-- The grid cell of mesh `h` of a planar point. -/
noncomputable def cellIdx (h : ℝ) (x : E2) : ℤ × ℤ := (⌊x 0 / h⌋, ⌊x 1 / h⌋)

theorem nearCell_cellIdx (h : ℝ) (x : E2) : NearCell h (1 / 2) (cellIdx h x) x := by
  constructor
  · rw [abs_le]
    constructor <;> simp only [cellIdx] <;>
      linarith [Int.floor_le (x 0 / h), Int.lt_floor_add_one (x 0 / h)]
  · rw [abs_le]
    constructor <;> simp only [cellIdx] <;>
      linarith [Int.floor_le (x 1 / h), Int.lt_floor_add_one (x 1 / h)]

theorem NearCell.coord_sub_le {h r r' : ℝ} (hh : 0 < h) {k : ℤ × ℤ} {x y : E2}
    (hx : NearCell h r k x) (hy : NearCell h r' k y) (j : Fin 2) :
    |x j - y j| ≤ (r + r') * h := by
  have key : ∀ (a b c : ℝ), |a / h - c| ≤ r → |b / h - c| ≤ r' → |a - b| ≤ (r + r') * h := by
    intro a b c ha hb
    have h1 : |a / h - b / h| ≤ r + r' := by
      calc |a / h - b / h| = |(a / h - c) - (b / h - c)| := by ring_nf
        _ ≤ |a / h - c| + |b / h - c| := abs_sub _ _
        _ ≤ r + r' := add_le_add ha hb
    have h2 : a / h - b / h = (a - b) / h := by ring
    rw [h2, abs_div, abs_of_pos hh, div_le_iff₀ hh] at h1
    exact h1
  fin_cases j
  · exact key _ _ _ hx.1 hy.1
  · exact key _ _ _ hx.2 hy.2

theorem NearCell.exists_coord_far {h r : ℝ} (hh : 0 < h) {k : ℤ × ℤ} {x y : E2}
    (hx : ¬ NearCell h r k x) (hy : NearCell h (1 / 2) k y) :
    ∃ j : Fin 2, (r - 1 / 2) * h < |x j - y j| := by
  have key : ∀ (a b c : ℝ), r < |a / h - c| → |b / h - c| ≤ 1 / 2 →
      (r - 1 / 2) * h < |a - b| := by
    intro a b c ha hb
    have h1 : r - 1 / 2 < |a / h - b / h| := by
      have : |a / h - c| ≤ |a / h - b / h| + |b / h - c| := by
        calc |a / h - c| = |(a / h - b / h) + (b / h - c)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      linarith
    have h2 : a / h - b / h = (a - b) / h := by ring
    rw [h2, abs_div, abs_of_pos hh, lt_div_iff₀ hh] at h1
    exact h1
  unfold NearCell at hx
  rcases not_and_or.mp hx with h0 | h1
  · exact ⟨0, key _ _ _ (lt_of_not_ge h0) hy.1⟩
  · exact ⟨1, key _ _ _ (lt_of_not_ge h1) hy.2⟩

namespace PacketSystem

variable (S : PacketSystem)

/-- The position of a site transported to the root time `1/2`. -/
noncomputable def rootPos (O : Fin S.m) : E2 := S.Y O + ((1 : ℝ) / 2 - S.c O) • S.W O

/-- The coarse cell of a site: its time box, and the grid cells (mesh `ρ_t`) of its velocity
center and of its position transported to the root time. -/
noncomputable def coarse (O : Fin S.m) : ℤ × (ℤ × ℤ) × (ℤ × ℤ) :=
  (S.box (S.c O), cellIdx S.ρt (S.W O), cellIdx S.ρt (S.rootPos O))

open Classical in
/-- The potential contributors of a coarse cell, with velocity radius `r` (cell units). -/
noncomputable def contrib (r : ℝ) (Z : ℤ × (ℤ × ℤ) × (ℤ × ℤ)) : Finset (Fin S.n) :=
  Finset.univ.filter (fun i => S.co i ≠ 0 ∧ NearCell S.ρt r Z.2.1 (S.V i) ∧
    NearCell S.ρt (r + 2) Z.2.2 (S.X i))

theorem mem_contrib {r : ℝ} {Z : ℤ × (ℤ × ℤ) × (ℤ × ℤ)} {i : Fin S.n} :
    i ∈ S.contrib r Z ↔ S.co i ≠ 0 ∧ NearCell S.ρt r Z.2.1 (S.V i) ∧
      NearCell S.ρt (r + 2) Z.2.2 (S.X i) := by
  classical
  unfold contrib
  simp

variable {S} {B : ClassBounds}

/-- The displacement identity behind the contributor test. -/
theorem displacement_eq (O : Fin S.m) (i : Fin S.n) :
    S.Y O - S.X i - (S.c O - 1 / 2) • S.V i =
      (S.rootPos O - S.X i) + (S.c O - 1 / 2) • (S.W O - S.V i) := by
  unfold rootPos
  simp only [smul_sub, sub_smul]
  module

/-- The frozen phase class with a Gevrey-3 envelope is the phase class of the accepted
mixed decay (o108). -/
theorem phaseClass_mixed {a₀ a₁ A₀ σ : ℝ} {A : ℕ → ℝ} {ζ : E2 → E2 → E2}
    {Φ : ℝ → E2 → E2 → ℝ} (h : PhaseClass a₀ a₁ A σ ζ Φ)
    (hA : ∀ k, A k ≤ A₀ ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) :
    Submission.Obl.br3_mixed_packet_decay_and_tails.PhaseClass a₀ a₁ A₀ σ ζ Φ :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun k q => (h.2.2.2.2.2.1 k q).trans (hA k),
    h.2.2.2.2.2.2⟩

theorem pairing_atom_eq_test (O : Fin S.m) (i : Fin S.n) :
    S.pairing O (S.atom i) =
      Submission.Obl.br3_mixed_packet_decay_and_tails.test S.Φ S.lam (S.c O) S.ρt (S.W O) (S.Y O)
        (S.ψ O) (Submission.Obl.br3_mixed_packet_decay_and_tails.modAtom S.Φ S.lam S.ρ0
          (S.V i) (S.X i) 0 (S.η i)) := by
  rw [Submission.Obl.br3_mixed_packet_decay_and_tails.DecayInterface.modAtom_zero]
  rfl

theorem rho0_pos (hS : S.InClass B) : 0 < S.ρ0 :=
  Real.rpow_pos_of_pos (by linarith [hS.2.2.1]) _

theorem rhot_pos (hS : S.InClass B) : 0 < S.ρt :=
  TimeScales.radius_pos (by linarith [hS.2.2.1]) hS.1 S.t

theorem rhot_le_one (hS : S.InClass B) : S.ρt ≤ 1 :=
  TimeScales.radius_le_one (by linarith [hS.2.2.1]) hS.1 hS.2.1 hS.2.2.2.2.2.2.1

theorem rho0_le_rhot (hS : S.InClass B) (ht : 0 ≤ S.t) : S.ρ0 ≤ S.ρt := by
  unfold ρ0 ρt
  have h1 : 1 ≤ S.ε ^ (-(S.t / 2)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hS.1 hS.2.1.le (by linarith)
  have h0 : 0 < S.lam ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith [hS.2.2.1]) _
  nlinarith

/-- **Pairings with non-contributors.** For every order `K` there is a constant `C`, fixed by
the class, such that an atom which is not a potential contributor of the coarse cell of a
site pairs with it at most `C (ρ₀/ρ_t)^(K+1)`. -/
theorem exists_noncontrib_pairing_le (B : ClassBounds) (hB : B.Valid) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : PacketSystem, S.InClass B → 2 ≤ S.lam →
      ∀ (O : Fin S.m) (i : Fin S.n),
      ¬ (NearCell S.ρt (2 * B.R + 1) (S.coarse O).2.1 (S.V i) ∧
          NearCell S.ρt (2 * B.R + 1 + 2) (S.coarse O).2.2 (S.X i)) →
      ‖S.pairing O (S.atom i)‖ ≤ C * (S.ρ0 / S.ρt) ^ (K + 1) := by
  obtain ⟨ha₀, htlo, htH, hHH, hR1, hJ, A₀, hA₀1, hA₀⟩ := hB
  obtain ⟨C₀, hC₀, hdec⟩ :=
    Submission.Obl.br3_mixed_packet_decay_and_tails.DecayInterface.mixed_decay
      B.a₀ A₀ B.R B.R B.R B.M B.M K ha₀ hA₀1 hR1
  refine ⟨C₀ * B.a₀⁻¹ ^ K, by positivity, ?_⟩
  intro S hS hlam O i hnot
  have hρ0 := rho0_pos hS
  have hρt := rhot_pos hS
  have hρt1 := rhot_le_one hS
  have ht0 : 0 ≤ S.t := htlo.le.trans hS.2.2.2.2.2.1
  have hρ0t := rho0_le_rhot hS ht0
  have hR0 : 0 ≤ B.R := by linarith
  obtain ⟨hε, hε1, hlam1, hHlo, hHhi, htlo', htHP, hPhase, hcols, hseps, hη, hcolt, hsept, hψ⟩ := hS
  have hWcell := nearCell_cellIdx S.ρt (S.W O)
  have hPcell := nearCell_cellIdx S.ρt (S.rootPos O)
  have hq0 : 0 ≤ S.ρ0 / S.ρt := div_nonneg hρ0.le hρt.le
  by_cases hv : NearCell S.ρt (2 * B.R + 1) (S.coarse O).2.1 (S.V i)
  · -- velocity near, position far: the mixed displacement is at least `ρ_t`
    have hx : ¬ NearCell S.ρt (2 * B.R + 1 + 2) (S.coarse O).2.2 (S.X i) :=
      fun hx => hnot ⟨hv, hx⟩
    obtain ⟨j, hj⟩ := NearCell.exists_coord_far hρt hx hPcell
    have hvel (j' : Fin 2) : |S.V i j' - S.W O j'| ≤ (2 * B.R + 1 + 1 / 2) * S.ρt :=
      NearCell.coord_sub_le hρt hv hWcell j'
    have hc := (hψ O).1
    have hcabs : |S.c O - 1 / 2| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith [hc.1, hc.2]
    have hD : S.ρt ≤ ‖S.Y O - S.X i - (S.c O - 1 / 2) • S.V i‖ := by
      rw [displacement_eq]
      refine le_trans ?_ (abs_coord_le_norm _ j)
      have hcoord : ((S.rootPos O - S.X i) + (S.c O - 1 / 2) • (S.W O - S.V i)) j =
          (S.rootPos O j - S.X i j) + (S.c O - 1 / 2) * (S.W O j - S.V i j) := by
        simp
      rw [hcoord]
      have h1 : |(S.c O - 1 / 2) * (S.W O j - S.V i j)| ≤ 1 / 2 * ((2 * B.R + 1 + 1 / 2) * S.ρt) := by
        rw [abs_mul]
        apply mul_le_mul hcabs _ (abs_nonneg _) (by norm_num)
        rw [abs_sub_comm]; exact hvel j
      have h2 : |S.rootPos O j - S.X i j| = |S.X i j - S.rootPos O j| := abs_sub_comm _ _
      have h3 := abs_add_le (S.rootPos O j - S.X i j + (S.c O - 1 / 2) * (S.W O j - S.V i j))
        (-((S.c O - 1 / 2) * (S.W O j - S.V i j)))
      simp only [add_neg_cancel_right, abs_neg] at h3
      nlinarith
    have hlow : B.a₀ * S.ρt ≤ ‖S.ζ (S.V i) (S.Y O - S.c O • S.V i) -
        S.ζ (S.V i) (S.X i - (1 / 2 : ℝ) • S.V i) - 0‖ := by
      rw [sub_zero]
      have hge := Submission.Obl.br3_reference_phase_root_fourier_frame.ZetaInverse.norm_sub_ge
        hPhase.2.2.1 hPhase.1 (fun v p u => (hPhase.2.2.2.2.1 v p u).1) (S.V i)
        (S.Y O - S.c O • S.V i) (S.X i - (1 / 2 : ℝ) • S.V i)
      have heq : (S.Y O - S.c O • S.V i) - (S.X i - (1 / 2 : ℝ) • S.V i) =
          S.Y O - S.X i - (S.c O - 1 / 2) • S.V i := by
        simp only [sub_smul]; abel
      rw [heq] at hge
      exact le_trans (mul_le_mul_of_nonneg_left hD ha₀.le) hge
    have hmain := hdec S.lam hlam B.a₁ S.σ S.ζ S.Φ hPhase.1 (phaseClass_mixed hPhase hA₀)
      S.ρ0 rfl (S.c O) S.ρt hc hρ0t hρt1 (S.W O) (S.Y O) (S.V i) (S.X i) 0 (S.ψ O) (S.η i)
      (hψ O).2.1 (hψ O).2.2.1 (hη i).2.1 ⟨(hψ O).2.2.2.1, (hψ O).2.2.2.2.1, (hψ O).2.2.2.2.2⟩
      ⟨(hη i).2.2.1, (hη i).2.2.2.1, (hη i).2.2.2.2⟩
    rw [pairing_atom_eq_test]
    refine hmain.trans ?_
    -- `(1 + s⁻¹ x)⁻¹ ≤ s / (a₀ ρ_t)` when `x ≥ a₀ ρ_t`
    have hinv : (1 + S.ρ0⁻¹ * ‖S.ζ (S.V i) (S.Y O - S.c O • S.V i) -
        S.ζ (S.V i) (S.X i - (1 / 2 : ℝ) • S.V i) - 0‖)⁻¹ ≤ B.a₀⁻¹ * (S.ρ0 / S.ρt) := by
      have hpos : 0 < B.a₀ * S.ρt / S.ρ0 := by positivity
      have hge : B.a₀ * S.ρt / S.ρ0 ≤ 1 + S.ρ0⁻¹ * ‖S.ζ (S.V i) (S.Y O - S.c O • S.V i) -
          S.ζ (S.V i) (S.X i - (1 / 2 : ℝ) • S.V i) - 0‖ := by
        rw [div_eq_inv_mul, mul_comm (S.ρ0⁻¹)]
        have : B.a₀ * S.ρt * S.ρ0⁻¹ ≤ ‖S.ζ (S.V i) (S.Y O - S.c O • S.V i) -
            S.ζ (S.V i) (S.X i - (1 / 2 : ℝ) • S.V i) - 0‖ * S.ρ0⁻¹ :=
          mul_le_mul_of_nonneg_right hlow (inv_nonneg.mpr hρ0.le)
        linarith
      calc (1 + S.ρ0⁻¹ * ‖S.ζ (S.V i) (S.Y O - S.c O • S.V i) -
            S.ζ (S.V i) (S.X i - (1 / 2 : ℝ) • S.V i) - 0‖)⁻¹
          ≤ (B.a₀ * S.ρt / S.ρ0)⁻¹ := inv_anti₀ hpos hge
        _ = B.a₀⁻¹ * (S.ρ0 / S.ρt) := by field_simp
    have hinv0 : 0 ≤ (1 + S.ρ0⁻¹ * ‖S.ζ (S.V i) (S.Y O - S.c O • S.V i) -
        S.ζ (S.V i) (S.X i - (1 / 2 : ℝ) • S.V i) - 0‖)⁻¹ := by positivity
    calc C₀ * (S.ρ0 / S.ρt) * ((1 + S.ρ0⁻¹ * ‖S.ζ (S.V i) (S.Y O - S.c O • S.V i) -
          S.ζ (S.V i) (S.X i - (1 / 2 : ℝ) • S.V i) - 0‖)⁻¹) ^ K
        ≤ C₀ * (S.ρ0 / S.ρt) * (B.a₀⁻¹ * (S.ρ0 / S.ρt)) ^ K := by
          gcongr
      _ = C₀ * B.a₀⁻¹ ^ K * (S.ρ0 / S.ρt) ^ (K + 1) := by ring
  · -- velocity far: the supports are disjoint
    obtain ⟨j, hj⟩ := NearCell.exists_coord_far hρt hv hWcell
    have hfar : B.R * (S.ρ0 + S.ρt) < ‖S.W O - S.V i‖ := by
      have h1 : |S.V i j - S.W O j| ≤ ‖S.W O - S.V i‖ := by
        rw [abs_sub_comm]
        have := abs_coord_le_norm (S.W O - S.V i) j
        simpa using this
      have h2 : B.R * (S.ρ0 + S.ρt) ≤ (2 * B.R + 1 - 1 / 2) * S.ρt := by nlinarith
      linarith
    rw [pairing_atom_eq_zero O i hρ0 hρt (hψ O).2.2.2.2.1 (hη i).2.2.2.1 hfar, norm_zero]
    positivity

theorem continuous_testFactor (hS : S.InClass B) (O : Fin S.m) :
    Continuous (fun v => Complex.exp (Complex.I * ((S.lam * S.Φ (S.c O) (S.Y O) v : ℝ) : ℂ)) *
      S.ψ O (S.ρt⁻¹ • (v - S.W O))) := by
  have hΦ : Continuous (fun v => S.Φ (S.c O) (S.Y O) v) :=
    hS.2.2.2.2.2.2.2.1.2.1.continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hψ : Continuous (S.ψ O) := (hS.2.2.2.2.2.2.2.2.2.2.2.2.2 O).2.2.2.1.continuous
  apply Continuous.mul
  · exact Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul hΦ)))
  · exact hψ.comp (by fun_prop : Continuous fun v : E2 => S.ρt⁻¹ • (v - S.W O))

theorem continuous_atom (hS : S.InClass B) (i : Fin S.n) : Continuous (S.atom i) := by
  have hΦ : Continuous (fun v => S.Φ (1 / 2) (S.X i) v) :=
    hS.2.2.2.2.2.2.2.1.2.1.continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hη : Continuous (S.η i) := (hS.2.2.2.2.2.2.2.2.2.2.1 i).2.2.1.continuous
  unfold atom
  apply Continuous.mul
  · exact continuous_const.mul (hη.comp (by fun_prop : Continuous fun v : E2 => S.ρ0⁻¹ • (v - S.V i)))
  · exact Complex.continuous_exp.comp ((continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul hΦ))).neg)

theorem hasCompactSupport_atom (hS : S.InClass B) (i : Fin S.n) :
    HasCompactSupport (S.atom i) := by
  have hρ0 := rho0_pos hS
  refine HasCompactSupport.intro (isCompact_closedBall (S.V i) (B.R * S.ρ0)) fun v hv => ?_
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hv
  have hz : S.η i (S.ρ0⁻¹ • (v - S.V i)) = 0 := by
    by_contra hne
    have h := (hS.2.2.2.2.2.2.2.2.2.2.1 i).2.2.2.1 _ hne
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ0, inv_mul_le_iff₀ hρ0] at h
    linarith
  simp [atom, hz]

theorem integrable_test_atom (hS : S.InClass B) (O : Fin S.m) (i : Fin S.n) :
    Integrable (fun v => Complex.exp (Complex.I * ((S.lam * S.Φ (S.c O) (S.Y O) v : ℝ) : ℂ)) *
      S.ψ O (S.ρt⁻¹ • (v - S.W O)) * S.atom i v) := by
  have hc : Continuous (fun v => Complex.exp (Complex.I * ((S.lam * S.Φ (S.c O) (S.Y O) v : ℝ) : ℂ)) *
      S.ψ O (S.ρt⁻¹ • (v - S.W O)) * S.atom i v) :=
    (continuous_testFactor hS O).mul (continuous_atom hS i)
  have hs : HasCompactSupport (fun v => Complex.exp (Complex.I * ((S.lam * S.Φ (S.c O) (S.Y O) v : ℝ) : ℂ)) *
      S.ψ O (S.ρt⁻¹ • (v - S.W O)) * S.atom i v) :=
    (hasCompactSupport_atom hS i).mul_left
  exact hc.integrable_of_hasCompactSupport hs

/-- **Tail of the root synthesis.** If every atom outside `T` with nonzero coefficient pairs
with the site at most `δ`, then the pairing with the root synthesis differs from the pairing
with the superposition over `T` by at most `δ Σ |co|`. -/
theorem norm_pairing_input_sub_le (hS : S.InClass B) (O : Fin S.m) (T : Finset (Fin S.n))
    {δ : ℝ} (hδ : 0 ≤ δ) (hfar : ∀ i, i ∉ T → S.co i ≠ 0 → ‖S.pairing O (S.atom i)‖ ≤ δ) :
    ‖S.pairing O S.input - S.pairing O (S.superpos T S.co)‖ ≤ δ * ∑ i, ‖S.co i‖ := by
  classical
  have hint : ∀ U : Finset (Fin S.n), ∀ i ∈ U, Integrable (fun v =>
      Complex.exp (Complex.I * ((S.lam * S.Φ (S.c O) (S.Y O) v : ℝ) : ℂ)) *
        S.ψ O (S.ρt⁻¹ • (v - S.W O)) * S.atom i v) :=
    fun U i _ => integrable_test_atom hS O i
  rw [input_eq_superpos, pairing_superpos O _ _ (hint _), pairing_superpos O _ _ (hint _)]
  have hsplit := Finset.sum_sdiff (f := fun i => S.co i * S.pairing O (S.atom i))
    (Finset.subset_univ T)
  rw [← hsplit, add_sub_cancel_right]
  calc ‖∑ i ∈ Finset.univ \ T, S.co i * S.pairing O (S.atom i)‖
      ≤ ∑ i ∈ Finset.univ \ T, ‖S.co i * S.pairing O (S.atom i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.univ \ T, δ * ‖S.co i‖ := by
        apply Finset.sum_le_sum
        intro i hi
        have hiT : i ∉ T := (Finset.mem_sdiff.mp hi).2
        rw [norm_mul, mul_comm δ]
        by_cases h0 : S.co i = 0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_left (hfar i hiT h0) (norm_nonneg _)
    _ ≤ ∑ i, δ * ‖S.co i‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => mul_nonneg hδ (norm_nonneg _))
    _ = δ * ∑ i, ‖S.co i‖ := by rw [Finset.mul_sum]

theorem sq_sum_norm_le (S : PacketSystem) :
    (∑ i, ‖S.co i‖) ^ 2 ≤ (S.n : ℝ) * ∑ i, ‖S.co i‖ ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin S.n => (1 : ℝ))
    (fun i => ‖S.co i‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  exact hcs

/-- **Coarse mass bound.** For every order `K` there are constants `C, C'`, fixed by the class,
such that whenever the tail bound `C' (ρ₀/ρ_t)^(2K+2) n ≤ θ/4` holds, the masses above the
floor `θ Σ |co|²` of the sites of one coarse cell sum to at most `C` times the coefficient
energy of the potential contributors of the cell. -/
theorem exists_coarse_mass_bound (B : ClassBounds) (hB : B.Valid) (K : ℕ) :
    ∃ C C' : ℝ, 0 ≤ C ∧ 0 ≤ C' ∧ ∀ S : PacketSystem, S.InClass B → 2 ≤ S.lam →
      ∀ θ : ℝ, C' * (S.ρ0 / S.ρt) ^ (2 * (K + 1)) * S.n ≤ θ / 4 →
      ∀ s : Finset (Fin S.m), (∀ O ∈ s, θ * ∑ i, ‖S.co i‖ ^ 2 ≤ S.mass O) →
      ∀ O ∈ s, ∑ O' ∈ s.filter (fun O' => S.coarse O' = S.coarse O), S.mass O' ≤
        C * ∑ i ∈ S.contrib (2 * B.R + 1) (S.coarse O), ‖S.co i‖ ^ 2 := by
  classical
  obtain ⟨CB, hCB, hBessel⟩ := boxBessel_of_valid B hB
  obtain ⟨Cd, hCd, hdec⟩ := exists_noncontrib_pairing_le B hB K
  refine ⟨4 * CB, Cd ^ 2, by positivity, by positivity, ?_⟩
  intro S hS hlam θ hθ s hs O hO
  set Z := S.coarse O with hZ
  set T := S.contrib (2 * B.R + 1) Z with hT
  set δ := Cd * (S.ρ0 / S.ρt) ^ (K + 1) with hδdef
  have hq0 : 0 ≤ S.ρ0 / S.ρt := div_nonneg (rho0_pos hS).le (rhot_pos hS).le
  have hδ : 0 ≤ δ := by positivity
  set E := ∑ i, ‖S.co i‖ ^ 2 with hE
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun i _ => sq_nonneg _
  -- each site of the cell is controlled by its contributor pairing
  have hsite : ∀ O' ∈ s.filter (fun O' => S.coarse O' = Z),
      S.mass O' ≤ 4 * ‖S.pairing O' (S.superpos T S.co)‖ ^ 2 := by
    intro O' hO'
    obtain ⟨hO's, hZ'⟩ := Finset.mem_filter.mp hO'
    have hfar : ∀ i, i ∉ T → S.co i ≠ 0 → ‖S.pairing O' (S.atom i)‖ ≤ δ := by
      intro i hiT hco
      apply hdec S hS hlam O' i
      intro hnear
      apply hiT
      rw [hT, S.mem_contrib, ← hZ']
      exact ⟨hco, hnear⟩
    have htail := norm_pairing_input_sub_le hS O' T hδ hfar
    have htail2 : ‖S.pairing O' S.input - S.pairing O' (S.superpos T S.co)‖ ^ 2 ≤
        S.mass O' / 4 := by
      have h1 : ‖S.pairing O' S.input - S.pairing O' (S.superpos T S.co)‖ ^ 2 ≤
          δ ^ 2 * (∑ i, ‖S.co i‖) ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) htail 2
      have h2 : δ ^ 2 * (∑ i, ‖S.co i‖) ^ 2 ≤ δ ^ 2 * ((S.n : ℝ) * E) :=
        mul_le_mul_of_nonneg_left (sq_sum_norm_le S) (sq_nonneg δ)
      have h3 : δ ^ 2 * ((S.n : ℝ) * E) ≤ θ / 4 * E := by
        have : δ ^ 2 * (S.n : ℝ) = Cd ^ 2 * (S.ρ0 / S.ρt) ^ (2 * (K + 1)) * S.n := by
          rw [hδdef, mul_pow, ← pow_mul, mul_comm (K + 1) 2]
        rw [← mul_assoc, this]
        exact mul_le_mul_of_nonneg_right hθ hE0
      have h4 := hs O' hO's
      nlinarith
    have hm : S.mass O' = ‖S.pairing O' (S.superpos T S.co) +
        (S.pairing O' S.input - S.pairing O' (S.superpos T S.co))‖ ^ 2 := by
      rw [add_sub_cancel]; rfl
    have hpar : ∀ x y : ℂ, ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
      intro x y
      have h := norm_add_le x y
      have h0 : 0 ≤ ‖x + y‖ := norm_nonneg _
      nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg x, norm_nonneg y]
    have := hpar (S.pairing O' (S.superpos T S.co))
      (S.pairing O' S.input - S.pairing O' (S.superpos T S.co))
    rw [← hm] at this
    linarith
  calc ∑ O' ∈ s.filter (fun O' => S.coarse O' = Z), S.mass O'
      ≤ ∑ O' ∈ s.filter (fun O' => S.coarse O' = Z), 4 * ‖S.pairing O' (S.superpos T S.co)‖ ^ 2 :=
        Finset.sum_le_sum hsite
    _ = 4 * ∑ O' ∈ s.filter (fun O' => S.coarse O' = Z), ‖S.pairing O' (S.superpos T S.co)‖ ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ 4 * (CB * ∑ i ∈ T, ‖S.co i‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply hBessel S hS Z.1 _ _ T S.co
        intro O' hO'
        obtain ⟨-, hZ'⟩ := Finset.mem_filter.mp hO'
        have : (S.coarse O').1 = Z.1 := by rw [hZ']
        exact this
    _ = 4 * CB * ∑ i ∈ T, ‖S.co i‖ ^ 2 := by ring

end PacketSystem

end Submission.Obl.br3_packet_preliminary_rate
