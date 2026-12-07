/-
Adapted from this LOT tree, obligation o139, branch x0504 at commit abe84e0,
file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/PacketCoherence.lean (Cut/ files by session x0506, merged by x0504).
Only the namespace and module paths were changed.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.CoherencePieces
import Submission.Obl.br3_packet_preliminary_rate.BoxBessel
import Submission.Obl.br3_packet_preliminary_rate.Scales

/-!
# Packet coherence at the root of a packet system (paper, Lemma 11.5)

For a packet system of the accepted o110 model, its observation sites in ONE time
box, with velocities in one `ρ_t`-patch, and a superposition of root atoms
(natural scale `ρ₀ = λ^{-1/2}`, the local root of a cut):

* (`d = 1`) if the transported site positions lie in a rectangle of tangent width
  `ρ₀` and normal width `σ_t`, the squared tests are at most
  `C · #(normal velocity bins of the atoms) · (ρ₀/ρ_t) · Σ |coeff|²`;
* (`d = 2`) if they lie in a `σ_t`-cell, the same holds with `(ρ₀/ρ_t)^2` and the
  number of occupied isotropic velocity bins.

Both follow from the frozen coherence hypothesis applied at frequency
`ρ₀^{-2} = λ` to the sharp pieces of the superposition, and the accepted
synthesis Bessel estimate. No regularity in the site index is used.
-/

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open MeasureTheory
open scoped BigOperators
open Submission.Obl.br3_packet_preliminary_rate

namespace PacketSystem

variable {S : PacketSystem} {B : ClassBounds}

/-- The atom windows of a system of the class. -/
theorem inClass_atomWindow (hS : S.InClass B) (i : Fin S.n) :
    ‖S.V i‖ ≤ B.R ∧ ‖S.X i‖ ≤ B.R ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (S.η i) ∧
      (∀ v, S.η i v ≠ 0 → ‖v‖ ≤ B.R) ∧ ∀ k v, ‖iteratedFDeriv ℝ k (S.η i) v‖ ≤ B.M k := by
  rcases hS with ⟨-, -, -, -, -, -, -, -, -, -, hη, -⟩
  exact hη i

/-- The phase of a system of the class. -/
theorem inClass_phase (hS : S.InClass B) : PhaseClass B.a₀ B.a₁ B.A S.σ S.ζ S.Φ := by
  rcases hS with ⟨-, -, -, -, -, -, -, hP, -⟩
  exact hP

/-- The site windows and times of a system of the class. -/
theorem inClass_siteWindow (hS : S.InClass B) (O : Fin S.m) :
    S.c O ∈ Set.Icc 0 1 ∧ ‖S.W O‖ ≤ B.R ∧ ‖S.Y O‖ ≤ B.R ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (S.ψ O) ∧ (∀ v, S.ψ O v ≠ 0 → ‖v‖ ≤ B.R) ∧
      ∀ k v, ‖iteratedFDeriv ℝ k (S.ψ O) v‖ ≤ B.M k := by
  rcases hS with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hψ⟩
  exact hψ O

/-- The site colors and separation of a system of the class. -/
theorem inClass_siteSep (hS : S.InClass B) :
    (∀ O, S.scol O < B.J) ∧ (∀ O O', O ≠ O' → S.scol O = S.scol O' →
      S.box (S.c O) = S.box (S.c O') →
      S.ρt ≤ ‖S.W O - S.W O'‖ ∨ S.σt ≤ ‖S.refPos O - S.refPos O'‖) := by
  rcases hS with ⟨-, -, -, -, -, -, -, -, -, -, -, hc, hs, -⟩
  exact ⟨hc, hs⟩

theorem rho0_zpow_neg_two (hS : S.InClass B) : S.ρ0 ^ (-2 : ℤ) = S.lam := by
  have hlam : 0 < S.lam := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.lam_pos hS
  show (S.lam ^ (-(1 : ℝ) / 2)) ^ (-2 : ℤ) = S.lam
  rw [← Real.rpow_intCast, ← Real.rpow_mul hlam.le]
  norm_num

theorem rho0_sq (hS : S.InClass B) : S.ρ0 ^ 2 = S.lam⁻¹ := by
  have hlam : 0 < S.lam := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.lam_pos hS
  show (S.lam ^ (-(1 : ℝ) / 2)) ^ 2 = S.lam⁻¹
  rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
  norm_num [Real.rpow_neg_one]

/-- The position scale is `ρ₀² / ρ_t`. -/
theorem rho0_sq_div_rhot (hS : S.InClass B) : S.ρ0 ^ 2 / S.ρt = S.σt := by
  have hlam : 0 < S.lam := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.lam_pos hS
  have h := TimeScales.position_radius hlam hS.1 S.t
  rw [rho0_sq hS, div_eq_mul_inv, ← mul_inv]
  exact h

/-- The time spread of one box is at most `(ρ₀/ρ_t)²`. -/
theorem abs_sub_boxCenter_le (hS : S.InClass B) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |x - S.boxCenter (S.box x)| ≤ (S.ρ0 / S.ρt) ^ 2 := by
  have hlam : 0 < S.lam := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.lam_pos hS
  have hρt : 0 < S.ρt := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos hS
  have h := TimeScales.box_uncertainty hlam hS.1 S.t hx
  have hpos : 0 < S.lam * S.ρt ^ 2 := by positivity
  change |S.lam * S.ρt ^ 2 * (x - S.boxCenter (S.box x))| ≤ 1 at h
  rw [abs_mul, abs_of_pos hpos] at h
  rw [div_pow, rho0_sq hS, le_div_iff₀ (by positivity)]
  have : |x - S.boxCenter (S.box x)| * (S.lam * S.ρt ^ 2) ≤ 1 := by linarith
  calc |x - S.boxCenter (S.box x)| * S.ρt ^ 2
      = |x - S.boxCenter (S.box x)| * (S.lam * S.ρt ^ 2) * S.lam⁻¹ := by
        field_simp
    _ ≤ 1 * S.lam⁻¹ := by
        apply mul_le_mul_of_nonneg_right this (inv_nonneg.mpr hlam.le)
    _ = S.lam⁻¹ := one_mul _

/-- Pairings of a packet system are the moving tests of `MovingCoherence` at
`s = ρ₀`, `ρ = ρ_t`. -/
theorem pairing_eq_movingTest (hS : S.InClass B) (O : Fin S.m) (f : E2 → ℂ) :
    S.pairing O f = movingTest S.ρ0 S.ρt S.Φ (S.c O) (S.Y O) (S.W O) (S.ψ O) f := by
  unfold Submission.Obl.br3_packet_preliminary_rate.PacketSystem.pairing movingTest
  rw [rho0_zpow_neg_two hS]

/-- The coefficients of a root superposition, extended by zero. -/
noncomputable def extCo (𝒯 : Finset (Fin S.n)) (d : Fin S.n → ℂ) : Fin S.n → ℂ :=
  fun i => if i ∈ 𝒯 then d i else 0

theorem superpos_eq_scaleSynthesis (𝒯 : Finset (Fin S.n)) (d : Fin S.n → ℂ) :
    S.superpos 𝒯 d = scaleSynthesis S.Φ S.lam (1 / 2) S.ρ0 S.V S.X S.η (extCo 𝒯 d) := by
  classical
  funext v
  unfold Submission.Obl.br3_packet_preliminary_rate.PacketSystem.superpos scaleSynthesis
  symm
  calc _ = ∑ i ∈ 𝒯, extCo 𝒯 d i * modelAtom S.Φ S.lam (1 / 2) S.ρ0 (S.V i) (S.X i) (S.η i) v := by
        apply (Finset.sum_subset (Finset.subset_univ 𝒯) _).symm
        intro i _ hn
        simp [extCo, hn]
    _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [extCo, ite_eq_left hi, modelAtom,
          Submission.Obl.br3_packet_preliminary_rate.PacketSystem.atom, Complex.ofReal_inv]

theorem sum_extCo (𝒯 : Finset (Fin S.n)) (d : Fin S.n → ℂ) :
    (∑ i, ‖extCo 𝒯 d i‖ ^ 2) = ∑ i ∈ 𝒯, ‖d i‖ ^ 2 := by
  classical
  calc _ = ∑ i ∈ 𝒯, ‖extCo 𝒯 d i‖ ^ 2 := by
        apply (Finset.sum_subset (Finset.subset_univ 𝒯) _).symm
        intro i _ hn
        simp [extCo, hn]
    _ = _ := Finset.sum_congr rfl fun i hi => by simp [extCo, hi]

theorem memLp_superpos (hS : S.InClass B) (𝒯 : Finset (Fin S.n)) (d : Fin S.n → ℂ) :
    MemLp (S.superpos 𝒯 d) 2 volume := by
  rw [superpos_eq_scaleSynthesis]
  have hη : ∀ i, IsModelWindow B.R B.M (S.η i) := fun i =>
    ⟨(inClass_atomWindow hS i).2.2.1, (inClass_atomWindow hS i).2.2.2.1,
      (inClass_atomWindow hS i).2.2.2.2⟩
  exact memLp_scaleSynthesis (inClass_phase hS).2.2.2.2.2.2 (by constructor <;> norm_num) S.lam
    (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS) S.V S.X S.η
    (extCo 𝒯 d) hη 2

/-- A root superposition vanishes away from the `R ρ₀`-neighborhoods of its atoms. -/
theorem superpos_support (hS : S.InClass B) (𝒯 : Finset (Fin S.n)) (d : Fin S.n → ℂ)
    {v : E2} (hv : S.superpos 𝒯 d v ≠ 0) : ∃ i ∈ 𝒯, ‖v - S.V i‖ ≤ B.R * S.ρ0 := by
  have hρ0 := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS
  by_contra hcon
  push Not at hcon
  apply hv
  unfold Submission.Obl.br3_packet_preliminary_rate.PacketSystem.superpos
  apply Finset.sum_eq_zero
  intro i hi
  have hfar := hcon i hi
  have hη : S.η i (S.ρ0⁻¹ • (v - S.V i)) = 0 := by
    by_contra h
    have h1 := (inClass_atomWindow hS i).2.2.2.1 _ h
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ0)] at h1
    have := (inv_mul_le_iff₀ hρ0).mp h1
    linarith
  simp [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.atom, hη]

/-- `(eLpNorm f 2)² = ∫ ‖f‖²` for square integrable `f`. -/
theorem eLpNorm_two_toReal_sq {f : E2 → ℂ} (hf : MemLp f 2 volume) :
    (eLpNorm f 2 volume).toReal ^ 2 = ∫ v, ‖f v‖ ^ 2 := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  have hnn : 0 ≤ ∫ v, ‖f v‖ ^ (2 : ENNReal).toReal := integral_nonneg fun v => by positivity
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _)]
  norm_num
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by simpa using hnn)]
  norm_num

/-- **Synthesis Bessel** for root superpositions, uniform in the class. -/
theorem exists_superpos_energy (hB : B.Valid) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : PacketSystem, S.InClass B → ∀ (𝒯 : Finset (Fin S.n))
      (d : Fin S.n → ℂ), (∫ v, ‖S.superpos 𝒯 d v‖ ^ 2) ≤ C * ∑ i ∈ 𝒯, ‖d i‖ ^ 2 := by
  have hR : 0 ≤ B.R := le_trans zero_le_one hB.2.2.2.2.1
  obtain ⟨C, hC, hsyn⟩ := SmoothBessel.exists_synthesis B.R B.a₀ B.A B.M hR hB.1 B.J
  refine ⟨C, hC, ?_⟩
  intro S hS 𝒯 d
  rcases hS with ⟨hε, hε1, hlam, hHPlo, hHPhi, htlo, htHP, hPhase,
    hcols, hseps, hη, hcolt, hsept, hψ⟩
  have hS' : S.InClass B := ⟨hε, hε1, hlam, hHPlo, hHPhi, htlo, htHP, hPhase,
    hcols, hseps, hη, hcolt, hsept, hψ⟩
  have hlam0 : 0 < S.lam := by linarith
  have hρ0 : 0 < S.ρ0 := Real.rpow_pos_of_pos hlam0 _
  have hρ01 : S.ρ0 ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hlam.le (by norm_num)
  have hρ0inv : (S.lam * S.ρ0)⁻¹ = S.ρ0 := by
    apply inv_eq_of_mul_eq_one_right
    have hh := TimeScales.uncertainty hlam0 hε 0
    simpa [TimeScales.radius, Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ρ0,
      pow_two, mul_assoc] using hh
  have hphase' : SmoothBessel.Phase B.a₀ B.A S.σ S.ζ S.Φ :=
    ⟨hPhase.2.2.1, fun v p u => (hPhase.2.2.2.2.1 v p u).1,
      hPhase.2.2.2.2.2.1, hPhase.2.2.2.2.2.2⟩
  have hwins (i : Fin S.n) : IsModelWindow B.R B.M (S.η i) :=
    ⟨(hη i).2.2.1, (hη i).2.2.2.1, (hη i).2.2.2.2⟩
  let cols : Fin S.n → Fin B.J := fun i => ⟨S.col i, hcols i⟩
  have hsource : ∀ i j, i ≠ j → cols i = cols j →
      S.ρ0 ≤ ‖S.V i - S.V j‖ ∨ (S.lam * S.ρ0)⁻¹ ≤ ‖S.X i - S.X j‖ := by
    intro i j hij hc
    rw [hρ0inv]
    exact hseps i j hij (congrArg Fin.val hc)
  have h := hsyn S.lam hlam0 S.σ hPhase.1 S.ζ S.Φ hphase' (1 / 2)
    (by constructor <;> norm_num) S.ρ0 hρ0 hρ01 S.n S.V S.X S.η (extCo 𝒯 d) cols hsource hwins
  rw [← superpos_eq_scaleSynthesis, sum_extCo] at h
  rwa [eLpNorm_two_toReal_sq (memLp_superpos hS' 𝒯 d)] at h


/-- **Packet coherence for root superpositions cut into admissible pieces.** -/
theorem exists_packet_coherence (hH1 : MovingCoherence) (hB : B.Valid) (R' : ℝ)
    (hR' : B.R ≤ R') :
    ∃ C : ℝ, 0 < C ∧ ∀ S : PacketSystem, S.InClass B →
      ∀ (k : ℤ) (𝒪 : Finset (Fin S.m)) (𝒯 : Finset (Fin S.n)) (d : Fin S.n → ℂ)
        (U : E2 →ₗᵢ[ℝ] E2) (X : E2) (dd : ℕ), dd ≤ 2 →
      ∀ {ι : Type} [DecidableEq ι] (K : Finset ι) (idx : E2 → ι) (Vc : ι → E2),
      (∀ j ∈ K, MeasurableSet {v | idx v = j}) →
      (∀ v, S.superpos 𝒯 d v ≠ 0 → idx v ∈ K ∧ ‖v - Vc (idx v)‖ ≤ R' * S.ρt ∧
        (dd ≠ 0 → |(U (v - Vc (idx v))) 1| ≤ S.ρ0) ∧ (dd = 2 → ‖v - Vc (idx v)‖ ≤ S.ρ0)) →
      (∀ O ∈ 𝒪, S.box (S.c O) = k ∧ (∀ j ∈ K, ‖S.W O - Vc j‖ ≤ R' * S.ρt) ∧
        (dd ≠ 0 → InRect U X (if dd = 1 then S.ρ0 else S.σt) S.σt (S.refPos O))) →
      (∑ O ∈ 𝒪, ‖S.pairing O (S.superpos 𝒯 d)‖ ^ 2) ≤
        (K.card : ℝ) * (C * (S.ρ0 / S.ρt) ^ dd * ∑ i ∈ 𝒯, ‖d i‖ ^ 2) := by
  classical
  have hR1 : 1 ≤ R' := hB.2.2.2.2.1.trans hR'
  obtain ⟨C₁, hC₁, hcoh⟩ := coherence_of_pieces hH1 R' B.a₀ B.a₁ B.A B.M B.J hR1 hB.1
    hB.2.2.2.2.2.1
  obtain ⟨C₂, hC₂, hsyn⟩ := exists_superpos_energy hB
  refine ⟨C₁ * (C₂ + 1), by positivity, ?_⟩
  intro S hS k 𝒪 𝒯 d U X dd hdd ι _ K idx Vc hmeas hsupp hout
  have hρ0 := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS
  have hρt := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos hS
  have ht0 : 0 ≤ S.t := (hB.2.1.trans_le hS.2.2.2.2.2.1).le
  have hρ0ρt := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_le_rhot hS ht0
  have hρt1 := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_le_one hS
  have hcoef : 0 ≤ ∑ i ∈ 𝒯, ‖d i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hRHS : 0 ≤ (K.card : ℝ) * (C₁ * (C₂ + 1) * (S.ρ0 / S.ρt) ^ dd * ∑ i ∈ 𝒯, ‖d i‖ ^ 2) := by
    positivity
  by_cases h𝒪 : 𝒪 = ∅
  · simp only [h𝒪, Finset.sum_empty]
    exact hRHS
  obtain ⟨O₀, hO₀⟩ := Finset.nonempty_iff_ne_empty.mpr h𝒪
  set c₀ : ℝ := S.boxCenter k with hc₀def
  have hc₀ : c₀ ∈ Set.Icc (0 : ℝ) 1 := by
    change TimeBoxes.center S.nt k ∈ Set.Icc (0 : ℝ) 1
    rw [← (hout O₀ hO₀).1]
    exact TimeBoxes.center_mem S.nt (inClass_siteWindow hS O₀).1
  let e : Fin (Fintype.card {O // O ∈ 𝒪}) ≃ {O // O ∈ 𝒪} :=
    (Fintype.equivFin {O // O ∈ 𝒪}).symm
  have hsep := inClass_siteSep hS
  let χ : Fin (Fintype.card {O // O ∈ 𝒪}) → Fin B.J := fun i => ⟨S.scol (e i).val, hsep.1 _⟩
  have hσ : S.ρ0 ^ 2 / S.ρt = S.σt := rho0_sq_div_rhot hS
  have href : ∀ O ∈ 𝒪, S.Y O + (c₀ - S.c O) • S.W O = S.refPos O := by
    intro O hO
    simp only [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.refPos, c₀,
      (hout O hO).1]
  have hmain := hcoh S.σ S.ζ S.Φ (inClass_phase hS) S.ρ0 S.ρt c₀ U X dd hρ0 hρ0ρt hρt1 hc₀ hdd
    K idx Vc (S.superpos 𝒯 d) (memLp_superpos hS 𝒯 d) hmeas hsupp
    (Fintype.card {O // O ∈ 𝒪}) (fun i => S.c (e i).val) (fun i => S.W (e i).val)
    (fun i => S.Y (e i).val) (fun i => S.ψ (e i).val) χ ?_ ?_
  · -- convert the left side and estimate the energy
    have hL : (∑ i, ‖movingTest S.ρ0 S.ρt S.Φ (S.c (e i).val) (S.Y (e i).val) (S.W (e i).val)
        (S.ψ (e i).val) (S.superpos 𝒯 d)‖ ^ 2) =
        ∑ O ∈ 𝒪, ‖S.pairing O (S.superpos 𝒯 d)‖ ^ 2 := by
      have h1 : ∀ i, movingTest S.ρ0 S.ρt S.Φ (S.c (e i).val) (S.Y (e i).val) (S.W (e i).val)
          (S.ψ (e i).val) (S.superpos 𝒯 d) = S.pairing (e i).val (S.superpos 𝒯 d) := fun i =>
        (pairing_eq_movingTest hS _ _).symm
      simp_rw [h1]
      exact (e.sum_comp (fun O => ‖S.pairing O.val (S.superpos 𝒯 d)‖ ^ 2)).trans
        (Finset.sum_coe_sort 𝒪 (fun O => ‖S.pairing O (S.superpos 𝒯 d)‖ ^ 2))
    rw [hL] at hmain
    refine hmain.trans ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hE := hsyn S hS 𝒯 d
    have hp : 0 ≤ C₁ * (S.ρ0 / S.ρt) ^ dd := by positivity
    calc C₁ * (S.ρ0 / S.ρt) ^ dd * ∫ v, ‖S.superpos 𝒯 d v‖ ^ 2
        ≤ C₁ * (S.ρ0 / S.ρt) ^ dd * (C₂ * ∑ i ∈ 𝒯, ‖d i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hE hp
      _ ≤ C₁ * (S.ρ0 / S.ρt) ^ dd * ((C₂ + 1) * ∑ i ∈ 𝒯, ‖d i‖ ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hp
          nlinarith
      _ = C₁ * (C₂ + 1) * (S.ρ0 / S.ρt) ^ dd * ∑ i ∈ 𝒯, ‖d i‖ ^ 2 := by ring
  · intro i
    have hO := (e i).property
    obtain ⟨hbox, hW, hrect⟩ := hout _ hO
    have hw := inClass_siteWindow hS (e i).val
    refine ⟨hw.1, ?_, hW, ⟨hw.2.2.2.1, fun v hv => (hw.2.2.2.2.1 v hv).trans hR', hw.2.2.2.2.2⟩,
      ?_⟩
    · have := abs_sub_boxCenter_le hS hw.1
      rwa [hbox] at this
    · intro hd0
      have := hrect hd0
      rw [hσ, href _ hO]
      exact this
  · intro i j hij hχ
    have hO := (e i).property
    have hO' := (e j).property
    have hne : (e i).val ≠ (e j).val := fun h => hij (e.injective (Subtype.ext h))
    have hb : S.box (S.c (e i).val) = S.box (S.c (e j).val) :=
      ((hout _ hO).1).trans ((hout _ hO').1).symm
    have h := hsep.2 _ _ hne (congrArg Fin.val hχ) hb
    rw [hσ, href _ hO, href _ hO']
    exact h

/-- The integer interval of strip indices within `N` of a given one. -/
theorem floor_div_mem_Icc {x y r s : ℝ} (hs : 0 < s) (hxy : |x - y| ≤ r * s) :
    ⌊x / s⌋ ∈ Finset.Icc (⌊y / s⌋ - (⌈r⌉₊ + 1 : ℕ)) (⌊y / s⌋ + (⌈r⌉₊ + 1 : ℕ)) := by
  have h1 : |x / s - y / s| ≤ r := by
    rw [← sub_div, abs_div, abs_of_pos hs, div_le_iff₀ hs]
    exact hxy
  have hr' : r ≤ (⌈r⌉₊ : ℝ) := Nat.le_ceil r
  have ha := Int.floor_le (x / s)
  have hb := Int.lt_floor_add_one (x / s)
  have hc := Int.floor_le (y / s)
  have hd := Int.lt_floor_add_one (y / s)
  have hab := abs_le.mp h1
  rw [Finset.mem_Icc]
  constructor
  · have : ((⌊y / s⌋ - (⌈r⌉₊ + 1 : ℕ) : ℤ) : ℝ) < ⌊x / s⌋ + 1 := by
      push_cast
      linarith
    have := Int.cast_lt.mp (show ((⌊y / s⌋ - (⌈r⌉₊ + 1 : ℕ) : ℤ) : ℝ) < ((⌊x / s⌋ + 1 : ℤ) : ℝ) by
      push_cast; linarith)
    omega
  · have := Int.cast_lt.mp (show ((⌊x / s⌋ : ℤ) : ℝ) < ((⌊y / s⌋ + (⌈r⌉₊ + 1 : ℕ) + 1 : ℤ) : ℝ) by
      push_cast; linarith)
    omega

end PacketSystem

end Submission.Obl.br3_critical_packet_forced_root_reduction

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open MeasureTheory
open scoped BigOperators
open Submission.Obl.br3_packet_preliminary_rate

namespace PacketSystem

variable {S : PacketSystem} {B : ClassBounds}

theorem abs_coord_sub_le (U : E2 →ₗᵢ[ℝ] E2) (v w : E2) (j : Fin 2) :
    |(U v) j - (U w) j| ≤ ‖v - w‖ := by
  have h := PiLp.norm_apply_le (U (v - w)) j
  rw [Real.norm_eq_abs, LinearIsometry.norm_map, map_sub] at h
  simpa using h

theorem coord_sub (U : E2 →ₗᵢ[ℝ] E2) (v w : E2) (j : Fin 2) :
    (U (v - w)) j = (U v) j - (U w) j := by
  rw [map_sub]
  rfl

theorem abs_sub_lt_of_floor_eq {x y s : ℝ} (hs : 0 < s) (h : ⌊x / s⌋ = ⌊y / s⌋) :
    |x - y| < s := by
  have ha := Int.floor_le (x / s)
  have hb := Int.lt_floor_add_one (x / s)
  have hc := Int.floor_le (y / s)
  have hd := Int.lt_floor_add_one (y / s)
  rw [h] at ha hb
  have h1 : |x / s - y / s| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at h1
  exact h1

/-- A measurable strip index. -/
theorem measurable_coord_floor (U : E2 →ₗᵢ[ℝ] E2) (j : Fin 2) (s : ℝ) :
    Measurable fun v : E2 => ⌊(U v) j / s⌋ := by
  apply Int.measurable_floor.comp
  apply Continuous.measurable
  have : Continuous fun v : E2 => (U v) j :=
    (PiLp.continuous_apply 2 _ j).comp U.continuous
  fun_prop

/-- **Packet coherence on one normal strip (paper, Lemma 11.5, `d = 1`).** -/
theorem exists_strip_coherence (hH1 : MovingCoherence) (hB : B.Valid) (R₁ : ℝ)
    (hR₁ : 0 ≤ R₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : PacketSystem, S.InClass B →
      ∀ (k : ℤ) (𝒪 : Finset (Fin S.m)) (𝒯 : Finset (Fin S.n)) (d : Fin S.n → ℂ)
        (U : E2 →ₗᵢ[ℝ] E2) (X V₀ : E2),
      (∀ O ∈ 𝒪, S.box (S.c O) = k ∧ ‖S.W O - V₀‖ ≤ R₁ * S.ρt ∧
        InRect U X S.ρ0 S.σt (S.refPos O)) →
      (∀ i ∈ 𝒯, ‖S.V i - V₀‖ ≤ R₁ * S.ρt) →
      (∑ O ∈ 𝒪, ‖S.pairing O (S.superpos 𝒯 d)‖ ^ 2) ≤
        C * ((𝒯.image fun i => ⌊(U (S.V i)) 1 / S.ρ0⌋).card : ℝ) * (S.ρ0 / S.ρt) *
          ∑ i ∈ 𝒯, ‖d i‖ ^ 2 := by
  classical
  have hBR : 0 ≤ B.R := le_trans zero_le_one hB.2.2.2.2.1
  set R' : ℝ := 2 * R₁ + 2 * B.R + 1 with hR'def
  obtain ⟨C, hC, hP⟩ := exists_packet_coherence hH1 hB R' (by linarith)
  set N : ℕ := ⌈B.R⌉₊ + 1 with hNdef
  refine ⟨C * (2 * N + 1), by positivity, ?_⟩
  intro S hS k 𝒪 𝒯 d U X V₀ hout hatoms
  have hρ0 := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS
  have hρt := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos hS
  have ht0 : 0 ≤ S.t := (hB.2.1.trans_le hS.2.2.2.2.2.1).le
  have hρ0ρt := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_le_rhot hS ht0
  set f := S.superpos 𝒯 d with hfdef
  let idx : E2 → ℤ := fun v => ⌊(U v) 1 / S.ρ0⌋
  let bin : Fin S.n → ℤ := fun i => ⌊(U (S.V i)) 1 / S.ρ0⌋
  let K : Finset ℤ := (𝒯.image bin).biUnion fun b => Finset.Icc (b - N) (b + N)
  let Vc : ℤ → E2 := fun j =>
    if h : ∃ v, f v ≠ 0 ∧ idx v = j then h.choose else V₀
  -- support points are close to `V₀`
  have hnear : ∀ v, f v ≠ 0 → ‖v - V₀‖ ≤ (B.R + R₁) * S.ρt := by
    intro v hv
    obtain ⟨i, hi, hvi⟩ := superpos_support hS 𝒯 d hv
    have h1 := hatoms i hi
    calc ‖v - V₀‖ ≤ ‖v - S.V i‖ + ‖S.V i - V₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ B.R * S.ρ0 + R₁ * S.ρt := add_le_add hvi h1
      _ ≤ B.R * S.ρt + R₁ * S.ρt := by nlinarith
      _ = (B.R + R₁) * S.ρt := by ring
  have hVc : ∀ j, ‖Vc j - V₀‖ ≤ (B.R + R₁) * S.ρt := by
    intro j
    simp only [Vc]
    split_ifs with h
    · exact hnear _ h.choose_spec.1
    · simp only [sub_self, norm_zero]; positivity
  have hVc_spec : ∀ v, f v ≠ 0 → f (Vc (idx v)) ≠ 0 ∧ idx (Vc (idx v)) = idx v := by
    intro v hv
    have h : ∃ w, f w ≠ 0 ∧ idx w = idx v := ⟨v, hv, rfl⟩
    simp only [Vc, h, dite_true]
    exact h.choose_spec
  have hmain := hP S hS k 𝒪 𝒯 d U X 1 (by norm_num) K idx Vc ?meas ?supp ?out
  · refine hmain.trans ?_
    have hcard : (K.card : ℝ) ≤ ((𝒯.image bin).card : ℝ) * (2 * N + 1) := by
      have h1 : K.card ≤ ∑ b ∈ 𝒯.image bin, (Finset.Icc (b - N) (b + N)).card :=
        Finset.card_biUnion_le
      have h2 : ∀ b ∈ 𝒯.image bin, (Finset.Icc (b - N) (b + N)).card = 2 * N + 1 := by
        intro b _
        rw [Int.card_Icc]
        omega
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul] at h1
      exact_mod_cast h1
    have hnn : 0 ≤ C * (S.ρ0 / S.ρt) ^ 1 * ∑ i ∈ 𝒯, ‖d i‖ ^ 2 := by positivity
    calc (K.card : ℝ) * (C * (S.ρ0 / S.ρt) ^ 1 * ∑ i ∈ 𝒯, ‖d i‖ ^ 2)
        ≤ ((𝒯.image bin).card * (2 * N + 1) : ℝ) * (C * (S.ρ0 / S.ρt) ^ 1 * ∑ i ∈ 𝒯, ‖d i‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hcard hnn
      _ = _ := by simp only [pow_one, bin]; ring
  case meas =>
    intro j _
    exact (measurable_coord_floor U 1 S.ρ0) (measurableSet_singleton j)
  case supp =>
    intro v hv
    obtain ⟨i, hi, hvi⟩ := superpos_support hS 𝒯 d hv
    obtain ⟨hw1, hw2⟩ := hVc_spec v hv
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply Finset.mem_biUnion.mpr
      refine ⟨bin i, Finset.mem_image_of_mem _ hi, ?_⟩
      have h := floor_div_mem_Icc (x := (U v) 1) (y := (U (S.V i)) 1) (r := B.R) hρ0
        ((abs_coord_sub_le U v (S.V i) 1).trans hvi)
      simpa [idx, bin, hNdef] using h
    · calc ‖v - Vc (idx v)‖ ≤ ‖v - V₀‖ + ‖Vc (idx v) - V₀‖ := by simpa [dist_eq_norm] using dist_triangle_right _ _ V₀
        _ ≤ (B.R + R₁) * S.ρt + (B.R + R₁) * S.ρt := add_le_add (hnear v hv) (hVc _)
        _ ≤ R' * S.ρt := by rw [hR'def]; nlinarith
    · intro _
      rw [coord_sub]
      exact (abs_sub_lt_of_floor_eq hρ0 hw2.symm).le
    · intro h; norm_num at h
  case out =>
    intro O hO
    obtain ⟨hbox, hW, hrect⟩ := hout O hO
    refine ⟨hbox, ?_, ?_⟩
    · intro j _
      calc ‖S.W O - Vc j‖ ≤ ‖S.W O - V₀‖ + ‖Vc j - V₀‖ := by simpa [dist_eq_norm] using dist_triangle_right _ _ V₀
        _ ≤ R₁ * S.ρt + (B.R + R₁) * S.ρt := add_le_add hW (hVc j)
        _ ≤ R' * S.ρt := by rw [hR'def]; nlinarith
    · intro _
      simpa using hrect

theorem floor_half_mem (y s : ℝ) (hs : 0 < s) :
    2 * ⌊y / s⌋ ≤ ⌊y / (s / 2)⌋ ∧ ⌊y / (s / 2)⌋ ≤ 2 * ⌊y / s⌋ + 1 := by
  have ha := Int.floor_le (y / s)
  have hb := Int.lt_floor_add_one (y / s)
  have he : y / (s / 2) = 2 * (y / s) := by field_simp
  rw [he]
  constructor
  · apply Int.le_floor.mpr
    push_cast
    linarith
  · have := Int.floor_le (2 * (y / s))
    have h2 : (⌊2 * (y / s)⌋ : ℝ) < 2 * ⌊y / s⌋ + 2 := by linarith
    have := Int.cast_lt.mp (show ((⌊2 * (y / s)⌋ : ℤ) : ℝ) < ((2 * ⌊y / s⌋ + 2 : ℤ) : ℝ) by
      push_cast; linarith)
    omega

theorem norm_le_of_coords (x : E2) {r : ℝ} (h0 : |x 0| ≤ r) (h1 : |x 1| ≤ r) :
    ‖x‖ ≤ Real.sqrt 2 * r := by
  have hr : 0 ≤ r := (abs_nonneg _).trans h0
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rw [show Real.sqrt 2 * r = Real.sqrt (2 * r ^ 2) by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hr]]
  apply Real.sqrt_le_sqrt
  have h0' : ‖x 0‖ ^ 2 ≤ r ^ 2 := by
    rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
  have h1' : ‖x 1‖ ^ 2 ≤ r ^ 2 := by
    rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  linarith

/-- **Packet coherence on one cell (paper, Lemma 11.5, `d = 2`).** -/
theorem exists_cell_coherence (hH1 : MovingCoherence) (hB : B.Valid) (R₁ : ℝ)
    (hR₁ : 0 ≤ R₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : PacketSystem, S.InClass B →
      ∀ (k : ℤ) (𝒪 : Finset (Fin S.m)) (𝒯 : Finset (Fin S.n)) (d : Fin S.n → ℂ)
        (U : E2 →ₗᵢ[ℝ] E2) (X V₀ : E2),
      (∀ O ∈ 𝒪, S.box (S.c O) = k ∧ ‖S.W O - V₀‖ ≤ R₁ * S.ρt ∧
        InRect U X S.σt S.σt (S.refPos O)) →
      (∀ i ∈ 𝒯, ‖S.V i - V₀‖ ≤ R₁ * S.ρt) →
      (∑ O ∈ 𝒪, ‖S.pairing O (S.superpos 𝒯 d)‖ ^ 2) ≤
        C * ((𝒯.image fun i => (⌊(U (S.V i)) 0 / S.ρ0⌋, ⌊(U (S.V i)) 1 / S.ρ0⌋)).card : ℝ) *
          (S.ρ0 / S.ρt) ^ 2 * ∑ i ∈ 𝒯, ‖d i‖ ^ 2 := by
  classical
  have hBR : 0 ≤ B.R := le_trans zero_le_one hB.2.2.2.2.1
  set R' : ℝ := 2 * R₁ + 2 * B.R + 1 with hR'def
  obtain ⟨C, hC, hP⟩ := exists_packet_coherence hH1 hB R' (by linarith)
  set N : ℕ := ⌈2 * B.R⌉₊ + 1 with hNdef
  refine ⟨C * (2 * N + 2) ^ 2, by positivity, ?_⟩
  intro S hS k 𝒪 𝒯 d U X V₀ hout hatoms
  have hρ0 := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS
  have hρ02 : 0 < S.ρ0 / 2 := by positivity
  have hρt := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos hS
  have ht0 : 0 ≤ S.t := (hB.2.1.trans_le hS.2.2.2.2.2.1).le
  have hρ0ρt := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_le_rhot hS ht0
  set f := S.superpos 𝒯 d with hfdef
  let idx : E2 → ℤ × ℤ := fun v => (⌊(U v) 0 / (S.ρ0 / 2)⌋, ⌊(U v) 1 / (S.ρ0 / 2)⌋)
  let bin : Fin S.n → ℤ × ℤ := fun i => (⌊(U (S.V i)) 0 / S.ρ0⌋, ⌊(U (S.V i)) 1 / S.ρ0⌋)
  let I : ℤ → Finset ℤ := fun b => Finset.Icc (2 * b - N) (2 * b + 1 + N)
  let K : Finset (ℤ × ℤ) := (𝒯.image bin).biUnion fun b => I b.1 ×ˢ I b.2
  let Vc : ℤ × ℤ → E2 := fun j =>
    if h : ∃ v, f v ≠ 0 ∧ idx v = j then h.choose else V₀
  have hnear : ∀ v, f v ≠ 0 → ‖v - V₀‖ ≤ (B.R + R₁) * S.ρt := by
    intro v hv
    obtain ⟨i, hi, hvi⟩ := superpos_support hS 𝒯 d hv
    have h1 := hatoms i hi
    calc ‖v - V₀‖ ≤ ‖v - S.V i‖ + ‖S.V i - V₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ B.R * S.ρ0 + R₁ * S.ρt := add_le_add hvi h1
      _ ≤ B.R * S.ρt + R₁ * S.ρt := by nlinarith
      _ = (B.R + R₁) * S.ρt := by ring
  have hVc : ∀ j, ‖Vc j - V₀‖ ≤ (B.R + R₁) * S.ρt := by
    intro j
    simp only [Vc]
    split_ifs with h
    · exact hnear _ h.choose_spec.1
    · simp only [sub_self, norm_zero]; positivity
  have hVc_spec : ∀ v, f v ≠ 0 → f (Vc (idx v)) ≠ 0 ∧ idx (Vc (idx v)) = idx v := by
    intro v hv
    have h : ∃ w, f w ≠ 0 ∧ idx w = idx v := ⟨v, hv, rfl⟩
    simp only [Vc, h, dite_true]
    exact h.choose_spec
  have hmain := hP S hS k 𝒪 𝒯 d U X 2 (by norm_num) K idx Vc ?meas ?supp ?out
  · refine hmain.trans ?_
    have hcard : (K.card : ℝ) ≤ ((𝒯.image bin).card : ℝ) * (2 * N + 2) ^ 2 := by
      have h1 : K.card ≤ ∑ b ∈ 𝒯.image bin, (I b.1 ×ˢ I b.2).card :=
        Finset.card_biUnion_le
      have hI : ∀ b, (I b).card = 2 * N + 2 := by
        intro b
        simp only [I]
        rw [Int.card_Icc]
        omega
      have h2 : ∀ b ∈ 𝒯.image bin, (I b.1 ×ˢ I b.2).card = (2 * N + 2) ^ 2 := by
        intro b _
        rw [Finset.card_product, hI, hI, sq]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul] at h1
      exact_mod_cast h1
    have hnn : 0 ≤ C * (S.ρ0 / S.ρt) ^ 2 * ∑ i ∈ 𝒯, ‖d i‖ ^ 2 := by positivity
    calc (K.card : ℝ) * (C * (S.ρ0 / S.ρt) ^ 2 * ∑ i ∈ 𝒯, ‖d i‖ ^ 2)
        ≤ ((𝒯.image bin).card * (2 * N + 2) ^ 2 : ℝ) *
            (C * (S.ρ0 / S.ρt) ^ 2 * ∑ i ∈ 𝒯, ‖d i‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hcard hnn
      _ = _ := by simp only [bin]; ring
  case meas =>
    intro j _
    have hm : Measurable idx :=
      (measurable_coord_floor U 0 (S.ρ0 / 2)).prodMk (measurable_coord_floor U 1 (S.ρ0 / 2))
    exact hm (measurableSet_singleton j)
  case supp =>
    intro v hv
    obtain ⟨i, hi, hvi⟩ := superpos_support hS 𝒯 d hv
    obtain ⟨hw1, hw2⟩ := hVc_spec v hv
    have hcl : ∀ j : Fin 2, ⌊(U v) j / (S.ρ0 / 2)⌋ ∈ I ⌊(U (S.V i)) j / S.ρ0⌋ := by
      intro j
      have h := floor_div_mem_Icc (x := (U v) j) (y := (U (S.V i)) j) (r := 2 * B.R) hρ02
        ((abs_coord_sub_le U v (S.V i) j).trans (by linarith))
      have hh := floor_half_mem ((U (S.V i)) j) S.ρ0 hρ0
      simp only [I, Finset.mem_Icc] at h ⊢
      omega
    have hsame : ∀ j : Fin 2, |(U (v - Vc (idx v))) j| ≤ S.ρ0 / 2 := by
      intro j
      rw [coord_sub]
      have heq : ⌊(U v) j / (S.ρ0 / 2)⌋ = ⌊(U (Vc (idx v))) j / (S.ρ0 / 2)⌋ := by
        have := congrArg (fun p : ℤ × ℤ => if j = 0 then p.1 else p.2) hw2
        fin_cases j <;> simpa [idx] using this.symm
      exact (abs_sub_lt_of_floor_eq hρ02 heq).le
    have hnorm : ‖v - Vc (idx v)‖ ≤ S.ρ0 := by
      have h := norm_le_of_coords (U (v - Vc (idx v))) (hsame 0) (hsame 1)
      rw [LinearIsometry.norm_map] at h
      have hs2 : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      calc ‖v - Vc (idx v)‖ ≤ Real.sqrt 2 * (S.ρ0 / 2) := h
        _ ≤ 2 * (S.ρ0 / 2) := mul_le_mul_of_nonneg_right hs2 hρ02.le
        _ = S.ρ0 := by ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply Finset.mem_biUnion.mpr
      refine ⟨bin i, Finset.mem_image_of_mem _ hi, ?_⟩
      exact Finset.mem_product.mpr ⟨hcl 0, hcl 1⟩
    · calc ‖v - Vc (idx v)‖ ≤ S.ρ0 := hnorm
        _ ≤ R' * S.ρt := by rw [hR'def]; nlinarith
    · intro _
      exact (hsame 1).trans (by linarith)
    · intro _
      exact hnorm
  case out =>
    intro O hO
    obtain ⟨hbox, hW, hrect⟩ := hout O hO
    refine ⟨hbox, ?_, ?_⟩
    · intro j _
      calc ‖S.W O - Vc j‖ ≤ ‖S.W O - V₀‖ + ‖Vc j - V₀‖ := by
            simpa [dist_eq_norm] using dist_triangle_right _ _ V₀
        _ ≤ R₁ * S.ρt + (B.R + R₁) * S.ρt := add_le_add hW (hVc j)
        _ ≤ R' * S.ρt := by rw [hR'def]; nlinarith
    · intro _
      simpa using hrect

end PacketSystem

end Submission.Obl.br3_critical_packet_forced_root_reduction
