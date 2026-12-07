-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/P157/CanonicalWindowPruning.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.CanonicalBudget
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.CanonicalWindows
import Submission.Lib.BR3PrefixMass

/-
Ported to o209 by session x0827 from this LOT tree, o157 (parent of o209),
branch x0781 at commit c56162101101, file
Submission/Obl/br3_rw_point_excess_supercritical_window_gain/CanonicalWindowPruning.lean.
Only the module and namespace prefix is renamed (to ...window_gain_narrow.P157);
all original attribution comments below are kept unchanged.
-/
namespace Submission.Obl.br3_ren_wang.SupercriticalChart.P157

open scoped BigOperators
open Finset
open Submission.Lib.BR3Incidence (Nonconcentrated)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
open CanonicalPencils

namespace CanonicalPencils

/-- The canonical representative union has a polynomial bound from the
ORIGINAL point and pencil populations, including the overlap factor. -/
theorem chart_union_card_le {δ R r θ : ℝ} {q : Plane} {P : Finset Plane}
    {F μ : ℕ} {T : Plane → Finset Plane}
    (hδ : 0 < δ) (hR : 0 < R) (hr : 0 < r) (hr1 : r ≤ 1)
    (hscale : R * r = δ) (hq : |q 0| ≤ 1)
    (hbox : ∀ x ∈ P, |q 0 - x 0| ≤ r)
    (hinc : ∀ x ∈ P, ∀ l ∈ T x, |Submission.Lib.BR3Incidence.residual x l| ≤ δ)
    (hF : ∀ x ∈ P, ((T x).image (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R)).card = F)
    (hμ : ∀ x ∈ P, ∀ c ∈ (T x).image (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R),
      ((T x).filter (fun l => Submission.Obl.br3_rw_critical_endpoint.Boot.cell R l = c)).card = μ) :
    (((P.image (localPoint r q)).biUnion
      (chartFamily R r q (fun x => heavyCells δ R q θ μ (T x)))).card : ℝ) ≤
        7 * P.card * F := by
  classical
  calc
    _ ≤ ∑ z ∈ P.image (localPoint r q),
        ((chartFamily R r q (fun x => heavyCells δ R q θ μ (T x)) z).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    _ = ∑ x ∈ P, (((heavyCells δ R q θ μ (T x)).image (canonicalLine R)).card : ℝ) := by
      rw [sum_image (fun x _ y _ hxy => localPoint_injective hr.ne' q hxy)]
      simp only [chartFamily_localPoint hr.ne']
    _ ≤ ∑ _x ∈ P, (7 : ℝ) * F := by
      apply sum_le_sum
      intro x hx
      have hc := canonical_population_caps hδ hR hr.le hr1 hscale hq (hbox x hx)
        (T x) F μ (hinc x hx) (hF x hx) (hμ x hx)
      exact (Nat.cast_le.mpr (card_image_le.trans (card_le_card (filter_subset _ _)))).trans hc.1
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

end CanonicalPencils

/-- Canonical pruning with all scalar and cardinality costs paid at the
original mesh. Its tolerance and discarded power precede the two fixed
source constants; those constants may therefore depend on the block length. -/
theorem RwEstimate.prune_canonical_with_original_budgets {s β b σ ε : ℝ}
    (hR : RwEstimate s β b) (hs : 0 < s) (hs2 : s ≤ 2)
    (hβ : 0 ≤ β) (hβ2 : β ≤ 2) (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ a₀ η : ℝ, 0 < a₀ ∧ 0 < η ∧
      ∀ Cp Cl : ℝ, 1 ≤ Cp → 1 ≤ Cl → ∃ D : ℝ, 0 < D ∧
        ∀ ρ R r : ℝ, 0 < ρ → ρ < D → ρ < 1 →
          0 < R → R ≤ 1 → 0 < r → r ≤ 1 → ρ ≤ R * r → 3 * R / 4 ≤ ρ ^ σ →
        ∀ (q : Plane) (P : Finset Plane) (F μ : ℕ) (T : Plane → Finset Plane),
          |q 0| ≤ 1 → P.Nonempty → 0 < F → 0 < μ →
          (∀ x ∈ P, |x 0 - q 0| ≤ r ∧ |x 1 - q 1| ≤ r) →
          (∀ x ∈ P, (T x).card = F * μ) →
          (∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1) →
          (∀ x ∈ P, ∀ l ∈ T x, |Submission.Lib.BR3Incidence.residual x l| ≤ ρ) →
          (∀ x ∈ P, ((T x).image (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R)).card = F) →
          (∀ x ∈ P, ∀ c ∈ (T x).image (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R),
            ((T x).filter (fun l => Submission.Obl.br3_rw_critical_endpoint.Boot.cell R l = c)).card = μ) →
          Nonconcentrated (3 * R / 4) β (Cp * ρ ^ (-η)) (P.image (localPoint r q)) →
          (∀ x ∈ P, Nonconcentrated (6 * R) s (Cl * ρ ^ (-η)) (T x)) →
          (P.card : ℝ) ≤ ρ ^ (-3 : ℝ) → (F : ℝ) ≤ ρ ^ (-2 : ℝ) →
          ∃ W : Plane → Finset Plane,
            (∀ x ∈ P, W x ⊆ T x) ∧
            (1 - ρ ^ a₀) * (P.card : ℝ) * (F * μ : ℕ) ≤
              ∑ x ∈ P, ((W x).card : ℝ) ∧
            ∀ c : ℤ × ℤ,
              ((P.filter (fun x => c ∈ (W x).image (canonicalCell (R * r) R q))).card : ℝ) ≤
                (3 * R / 4) ^ (b - ε) * P.card := by
  classical
  obtain ⟨a, ηT, ha, hηT, hprune⟩ :=
    hR.prune_canonical_degrees hs hs2 hβ hβ2 (3 / σ) (6 / σ) hε
  obtain ⟨ζ, DL, hζ, hDL, hloss⟩ := exists_canonical_loss_budget ha hηT
  let η := σ * ηT / 8
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨σ * ζ, η, mul_pos hσ hζ, hη, ?_⟩
  intro Cp Cl hCp hCl
  let C := 7 + Cp + Cl * (12 : ℝ) ^ s
  have hC : 7 ≤ C := by
    dsimp [C]
    linarith [mul_nonneg (zero_le_one.trans hCl) (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 12) s)]
  obtain ⟨DT, hDT, hbound⟩ := hprune C hC
  obtain ⟨D₀, hD₀, hsmall⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    hσ (show 0 < 2 / min DT DL by positivity)
  refine ⟨min D₀ (1 / 7), lt_min hD₀ (by norm_num), ?_⟩
  intro ρ R r hρ hρD hρ1 hR0 hR1 hr hr1 hwidth hscale q P F μ T
    hq hP hF hμ hbox hcard hTbox hinc hFcard hpop hpoint hline hPcap hFcap
  let δ := 3 * R / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ < 1 := by dsimp [δ]; linarith
  have hδD : δ < min DT DL := by
    have hh := hsmall ρ hρ (hρD.trans_le (min_le_left _ _))
    have hp : ρ ^ σ ≤ min DT DL / 2 := by
      have hmin : 0 < min DT DL := lt_min hDT hDL
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      have hh' := mul_le_mul_of_nonneg_left hh hmin.le
      field_simp at hh'
      nlinarith
    exact hscale.trans_lt (hp.trans_lt (by have := lt_min hDT hDL; linarith))
  have hηbound : η ≤ σ * (ηT / 4) := by dsimp [η]; nlinarith only [hσ, hηT]
  have hconst : ρ ^ (-η) ≤ δ ^ (-(ηT / 4)) := by
    calc
      _ ≤ ρ ^ (-(σ * (ηT / 4))) :=
        Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (neg_le_neg hηbound)
      _ = (ρ ^ σ) ^ (-(ηT / 4)) := by
        rw [← Real.rpow_mul hρ.le]
        congr 1
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hδ hscale (by linarith)
  have hρpow : 1 ≤ ρ ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1.le (by linarith)
  obtain ⟨hpointBudget, hlineBudget⟩ := canonical_nc_budget hδ hδ1.le hηT.le
    (zero_le_one.trans hCp) (zero_le_one.trans hCl) (s := s)
  have hCpBudget : Cp * ρ ^ (-η) ≤ C * δ ^ (-ηT) :=
    (mul_le_mul_of_nonneg_left hconst (zero_le_one.trans hCp)).trans hpointBudget
  have hClBudget : (Cl * ρ ^ (-η)) * (12 : ℝ) ^ s / δ ^ (ηT / 4) ≤
      C * δ ^ (-ηT) := by
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hconst (zero_le_one.trans hCl)) (by positivity))
      (by positivity)).trans hlineBudget
  have hpower (v : ℝ) (hv : 0 ≤ v) : ρ ^ (-v) ≤ δ ^ (-(v / σ)) := by
    calc
      _ = (ρ ^ σ) ^ (-(v / σ)) := by
        rw [← Real.rpow_mul hρ.le]
        congr 1
        field_simp
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hδ hscale (neg_nonpos.mpr (div_nonneg hv hσ.le))
  have hinc' : ∀ x ∈ P, ∀ l ∈ T x,
      |Submission.Lib.BR3Incidence.residual x l| ≤ R * r :=
    fun x hx l hl => (hinc x hx l hl).trans hwidth
  have hU : (((P.image (localPoint r q)).biUnion
      (chartFamily R r q (fun x => heavyCells (R * r) R q (δ ^ (ηT / 4)) μ (T x)))).card : ℝ) ≤
        δ ^ (-(6 / σ)) := by
    have hc := chart_union_card_le (mul_pos hR0 hr) hR0 hr hr1 rfl hq
      (fun x hx => by simpa only [abs_sub_comm] using (hbox x hx).1) hinc' hFcard hpop
        (θ := δ ^ (ηT / 4))
    have h7ρ : 7 * ρ ≤ 1 := by have := hρD.trans_le (min_le_right _ _); linarith
    calc
      _ ≤ (7 : ℝ) * P.card * F := hc
      _ ≤ 7 * ρ ^ (-3 : ℝ) * ρ ^ (-2 : ℝ) := by gcongr
      _ = (7 * ρ) * ρ ^ (-6 : ℝ) := by
        have he : ρ ^ (-3 : ℝ) * ρ ^ (-2 : ℝ) = ρ * ρ ^ (-6 : ℝ) := by
          calc
            _ = ρ ^ (-5 : ℝ) := by rw [← Real.rpow_add hρ]; norm_num
            _ = _ := by
              simpa only [show (1 : ℝ) + -6 = -5 by norm_num, Real.rpow_one] using
                Real.rpow_add hρ (1 : ℝ) (-6 : ℝ)
        calc _ = 7 * (ρ ^ (-3 : ℝ) * ρ ^ (-2 : ℝ)) := by ring
          _ = _ := by rw [he]; ring
      _ ≤ ρ ^ (-6 : ℝ) := by nlinarith [Real.rpow_nonneg hρ.le (-6 : ℝ)]
      _ ≤ _ := hpower 6 (by norm_num)
  obtain ⟨W, hWT, hkeep, hdegree⟩ := hbound (R * r) R r (δ ^ (ηT / 4))
    (Cp * ρ ^ (-η)) (Cl * ρ ^ (-η)) (mul_pos hR0 hr) hR0 hR1 hr hr1 rfl
    (by positivity) (one_le_mul_of_one_le_of_one_le hCl hρpow)
    (hδD.trans_le (min_le_left _ _)) q P F μ T hq hP hF hμ hbox hcard hTbox hinc'
    hFcard hpop hpoint hline hCpBudget hClBudget (hPcap.trans (hpower 3 (by norm_num))) hU
  refine ⟨W, hWT, ?_, hdegree⟩
  have hsmallLoss := (hloss δ hδ (hδD.trans_le (min_le_right _ _)) hδ1).1
  have hlossρ : 7 * (δ ^ (ηT / 4) + δ ^ a) ≤ ρ ^ (σ * ζ) := by
    exact hsmallLoss.trans ((Real.rpow_le_rpow hδ.le hscale hζ.le).trans_eq
      (Real.rpow_mul hρ.le σ ζ).symm)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (sub_le_sub_left hlossρ 1) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans hkeep

/-- Actual frozen prefix populations supply canonical pruning on every
original parent cell. Both growth hypotheses are used only up to their
legitimate cutoff. No chart nonconcentration hypothesis remains. -/
theorem RwEstimate.prune_canonical_window {s β b σ ε : ℝ}
    (hR : RwEstimate s β b) (hs : 0 < s) (hs2 : s ≤ 2)
    (hβ : 0 ≤ β) (hβ2 : β ≤ 2) (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ a₀ η : ℝ, 0 < a₀ ∧ 0 < η ∧
      ∀ N : ℕ, 0 < N → ∀ B : ℝ, 1 ≤ B → ∃ D : ℝ, 0 < D ∧
        ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
        ∀ (a k : ℕ) (q : ℕ → Plane → Fin 2 → ℤ),
          (∀ j x i, q j x i = ⌊(2 : ℝ) ^ (N * j) * x i⌋) →
          ρ ≤ 1 / (2 : ℝ) ^ (N * (a + k)) →
          3 * (1 / (2 : ℝ) ^ (N * k)) / 4 ≤ ρ ^ σ →
        ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
          0 < m → (∀ x ∈ P, |x 0| ≤ 1) →
          (∀ x ∈ P, (T x).card = m) →
          (∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1) →
          (∀ x ∈ P, ∀ l ∈ T x, |Submission.Lib.BR3Incidence.residual x l| ≤ ρ) →
          (P.card : ℝ) ≤ ρ ^ (-3 : ℝ) → (m : ℝ) ≤ ρ ^ (-2 : ℝ) →
          (∀ j ≤ a + k, ∀ x ∈ P, ∀ y ∈ P,
            (P.filter (fun z => q j z = q j x)).card =
              (P.filter (fun z => q j z = q j y)).card) →
          (∀ j ≤ k, ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
            ((T x).filter (fun z => q j z = q j l)).card =
              ((T y).filter (fun z => q j z = q j l')).card) →
          (∀ j ≤ k, ((2 : ℝ) ^ (N * j)) ^ β * (P.image (q a)).card ≤
            (B * ρ ^ (-η)) * (P.image (q (a + j))).card) →
          (∀ x ∈ P, ∀ j ≤ k, ((2 : ℝ) ^ (N * j)) ^ s ≤
            (B * ρ ^ (-η)) * ((T x).image (q j)).card) →
          ∀ x₀ ∈ P, ∃ W : Plane → Finset Plane,
            (∀ x ∈ P.filter (fun x => q a x = q a x₀), W x ⊆ T x) ∧
            (1 - ρ ^ a₀) * ((P.filter (fun x => q a x = q a x₀)).card : ℝ) * m ≤
              ∑ x ∈ P.filter (fun x => q a x = q a x₀), ((W x).card : ℝ) ∧
            ∀ c : ℤ × ℤ,
              (((P.filter (fun x => q a x = q a x₀)).filter (fun x => c ∈ (W x).image
                (canonicalCell ((1 / (2 : ℝ) ^ (N * k)) * (1 / (2 : ℝ) ^ (N * a)))
                  (1 / (2 : ℝ) ^ (N * k)) x₀))).card : ℝ) ≤
                (3 * (1 / (2 : ℝ) ^ (N * k)) / 4) ^ (b - ε) *
                  (P.filter (fun x => q a x = q a x₀)).card := by
  classical
  obtain ⟨a₀, η, ha₀, hη, hprune⟩ :=
    hR.prune_canonical_with_original_budgets hs hs2 hβ hβ2 hσ hε
  refine ⟨a₀, η, ha₀, hη, ?_⟩
  intro N hN B hB
  let Cp := (36 * B * (2 : ℝ) ^ ((N : ℝ) * β)) * (8 : ℝ) ^ β
  let Cl := 36 * B * (2 : ℝ) ^ ((N : ℝ) * s)
  have hCp : 1 ≤ Cp := by
    have hp := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (mul_nonneg (Nat.cast_nonneg N) hβ)
    have h8 := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 8) hβ
    have hh := one_le_mul_of_one_le_of_one_le hB hp
    have hh' := one_le_mul_of_one_le_of_one_le hh h8
    dsimp only [Cp]
    nlinarith
  have hCl : 1 ≤ Cl := by
    have hp := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (mul_nonneg (Nat.cast_nonneg N) hs.le)
    have hh := one_le_mul_of_one_le_of_one_le hB hp
    dsimp only [Cl]
    nlinarith
  obtain ⟨D, hD, hbound⟩ := hprune Cp Cl hCp hCl
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρD hρ1 a k q hq hwidth hreserve P m T hm hPbox hcard hTbox hinc hPcap hmcap
    hregP hregT hPcount hTcount x₀ hx₀
  let R : ℝ := 1 / (2 : ℝ) ^ (N * k)
  let r : ℝ := 1 / (2 : ℝ) ^ (N * a)
  let S := P.filter (fun x => q a x = q a x₀)
  have hR0 : 0 < R := by dsimp [R]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hR1 : R ≤ 1 := by
    dsimp only [R]
    exact (div_le_one (by positivity : (0 : ℝ) < 2 ^ (N * k))).mpr (one_le_pow₀ (by norm_num))
  have hr1 : r ≤ 1 := by
    dsimp only [r]
    exact (div_le_one (by positivity : (0 : ℝ) < 2 ^ (N * a))).mpr (one_le_pow₀ (by norm_num))
  have hwidth' : ρ ≤ R * r := by
    convert hwidth using 1
    dsimp only [R, r]
    rw [Nat.mul_add, pow_add]
    ring
  have hS : S.Nonempty := ⟨x₀, mem_filter.mpr ⟨hx₀, rfl⟩⟩
  have hSP : S ⊆ P := filter_subset _ _
  have hpair (l : Plane) : Submission.Obl.br3_rw_critical_endpoint.Boot.cell R l =
      (q k l 0, q k l 1) := by
    ext <;> simp only [Submission.Obl.br3_rw_critical_endpoint.Boot.cell, R, hq,
      div_eq_mul_inv, one_mul, inv_inv, mul_comm]
  have hiff (l v : Plane) : Submission.Obl.br3_rw_critical_endpoint.Boot.cell R l =
      Submission.Obl.br3_rw_critical_endpoint.Boot.cell R v ↔ q k l = q k v := by
    rw [hpair, hpair]
    constructor
    · intro hh
      funext i
      fin_cases i
      · exact congrArg Prod.fst hh
      · exact congrArg Prod.snd hh
    · intro hh
      rw [hh]
  have hregBoot : ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
      ((T x).filter (fun z => Submission.Obl.br3_rw_critical_endpoint.Boot.cell R z =
        Submission.Obl.br3_rw_critical_endpoint.Boot.cell R l)).card =
      ((T y).filter (fun z => Submission.Obl.br3_rw_critical_endpoint.Boot.cell R z =
        Submission.Obl.br3_rw_critical_endpoint.Boot.cell R l')).card := by
    intro x hx y hy l hl l' hl'
    simp_rw [hiff]
    exact hregT k le_rfl x hx y hy l hl l' hl'
  obtain ⟨F, μ, hF, hμ, hmul, hFcard, hpop⟩ := Submission.Lib.BR3PrefixMass.common_population
    P T (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R) m ⟨x₀, hx₀⟩ hm hcard hregBoot
  have hρpow : 1 ≤ ρ ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1.le (by linarith)
  have hBρ : 1 ≤ B * ρ ^ (-η) := one_le_mul_of_one_le_of_one_le hB hρpow
  have hpoint : Nonconcentrated (3 * R / 4) β (Cp * ρ ^ (-η))
      (S.image (localPoint r x₀)) := by
    have hh := canonical_point_nc_of_window_counts hN hq hregP hβ hβ2 hBρ hPcount hx₀ x₀
    convert hh using 1 <;> dsimp only [Cp] <;> ring
  have hline : ∀ x ∈ S, Nonconcentrated (6 * R) s (Cl * ρ ^ (-η)) (T x) := by
    intro x hx
    have hxP := hSP hx
    have hTx : (T x).Nonempty := card_pos.mp (by rw [hcard x hxP]; exact hm)
    have hregx : ∀ j ≤ k, ∀ l ∈ T x, ∀ v ∈ T x,
        ((T x).filter (fun z => q j z = q j l)).card =
          ((T x).filter (fun z => q j z = q j v)).card :=
      fun j hj l hl v hv => hregT j hj x hxP x hxP l hl v hv
    have hh := point_nc_of_prefix_levels hN hq hregx hTx hs.le hs2 hBρ (hTcount x hxP)
    convert hh using 1 <;> dsimp only [R, Cl] <;> ring
  have hFcap : (F : ℝ) ≤ ρ ^ (-2 : ℝ) := by
    rw [← hFcard x₀ hx₀]
    exact (Nat.cast_le.mpr card_image_le).trans (by rw [hcard x₀ hx₀]; exact hmcap)
  have hbox : ∀ x ∈ S, |x 0 - x₀ 0| ≤ r ∧ |x 1 - x₀ 1| ≤ r := by
    intro x hx
    have hclose := Coarse.coord_close_of_floor_eq (by positivity : (0 : ℝ) < (2 : ℝ) ^ (N * a))
      (fun z i => hq a z i) (mem_filter.mp hx).2
    exact ⟨(hclose 0).le, (hclose 1).le⟩
  obtain ⟨W, hWT, hkeep, hdegree⟩ := hbound ρ R r hρ hρD hρ1 hR0 hR1 hr hr1 hwidth'
    hreserve x₀ S F μ T (hPbox x₀ hx₀) hS hF hμ hbox
    (fun x hx => (hcard x (hSP hx)).trans hmul.symm)
    (fun x hx => hTbox x (hSP hx)) (fun x hx => hinc x (hSP hx))
    (fun x hx => hFcard x (hSP hx)) (fun x hx => hpop x (hSP hx)) hpoint hline
    ((Nat.cast_le.mpr (card_le_card hSP)).trans hPcap) hFcap
  rw [hmul] at hkeep
  exact ⟨W, hWT, hkeep, hdegree⟩

end Submission.Obl.br3_ren_wang.SupercriticalChart.P157
