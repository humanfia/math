import Submission.Obl.br3_forced_root_gap_rate_improvement.PreparedMass
import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.ShiftedBins

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators Classical
open Submission.Lib.BR3PacketPreparation

namespace PacketSystem

open Submission.Obl.br3_packet_preliminary_rate

/-- Variable-frame, translated-bin strip coherence for literal candidates
at arbitrary query time boxes. The factor two for changing the fine-grid
origin is absorbed into the uniform analytic constant. -/
theorem exists_shifted_query_prepared_candidate_mass_bounds (hH : MovingCoherence)
    (B : ClassBounds) (hB : B.Valid) (R₁ : ℝ) (hR₁ : 0 ≤ R₁) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ S : PacketSystem, S.InClass B →
      ∀ (P : Type) [DecidableEq P] (coarse : Fin S.n → P)
        (frames : P → E2 →ₗᵢ[ℝ] E2) (offset : P → ℝ) (F : Finset (Fin S.n)) (a b : ℕ),
      let fine := fun i => ⌊((frames (coarse i) (S.V i)) 1 + offset (coarse i)) / S.ρ0⌋
      let prepared := FiberSubdivision.subclass 2 F coarse fine a b
      ∀ (Queries : Type) [DecidableEq Queries] (query : Fin S.m → Queries)
        (selected : Queries → P) (cand : Queries → Finset (Fin S.n))
        (patch : Queries → E2) (box : Queries → ℤ) (mass : ℝ), 0 ≤ mass →
      (∀ i ∈ F, ‖S.co i‖ ^ 2 ≤ mass) →
      (∀ q, cand q ⊆ prepared.filter (fun i => coarse i = selected q)) →
      (∀ O, S.box (S.c O) = box (query O) ∧ ‖S.W O - patch (query O)‖ ≤ R₁ * S.ρt) →
      (∀ q i, i ∈ cand q → ‖S.V i - patch q‖ ≤ R₁ * S.ρt) →
      let tm := fun O => ‖S.pairing O (S.superpos (cand (query O)) S.co)‖ ^ 2
      (∀ q, (∑ O ∈ Finset.univ.filter (fun O => query O = q), tm O) ≤
        C * ((cand q).card : ℝ) * mass) ∧
      ∀ O, tm O ≤ C * (2 : ℝ) ^ (b + 1) * (S.ρ0 / S.ρt) *
        ((cand (query O)).card : ℝ) * mass := by
  classical
  obtain ⟨C₀, hC₀, htotal⟩ := boxBessel_of_valid B hB
  obtain ⟨C₁, hC₁, hstrip⟩ := exists_strip_coherence hH hB R₁ hR₁
  let C := max 1 (max C₀ (2 * C₁))
  have hC : 1 ≤ C := le_max_left _ _
  have hC₀C : C₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₁C : 2 * C₁ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro S hS P _ coarse frames offset F a b
  dsimp only
  intro Queries _ query selected cand patch box mass hmass hco hsubset hsites hsources
  let fine := fun i => ⌊((frames (coarse i) (S.V i)) 1 + offset (coarse i)) / S.ρ0⌋
  let tm := fun O => ‖S.pairing O (S.superpos (cand (query O)) S.co)‖ ^ 2
  have henergy (q : Queries) : (∑ i ∈ cand q, ‖S.co i‖ ^ 2) ≤
      ((cand q).card : ℝ) * mass := by
    calc
      _ ≤ ∑ i ∈ cand q, mass := by
        apply Finset.sum_le_sum
        intro i hi
        exact hco i (Finset.mem_filter.mp (Finset.mem_filter.mp (hsubset q hi)).1).1
      _ = _ := by simp
  have hρ₀ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS
  have hρt := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos hS
  have hratio : 0 ≤ S.ρ0 / S.ρt := div_nonneg hρ₀.le hρt.le
  constructor
  · intro q
    have hbessel := htotal S hS (box q) (Finset.univ.filter (fun O => query O = q))
      (fun O hO => by
        simpa only [(Finset.mem_filter.mp hO).2] using (hsites O).1) (cand q) S.co
    have hsum : (∑ O ∈ Finset.univ.filter (fun O => query O = q), tm O) =
        ∑ O ∈ Finset.univ.filter (fun O => query O = q),
          ‖S.pairing O (S.superpos (cand q) S.co)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro O hO
      dsimp only [tm]
      rw [(Finset.mem_filter.mp hO).2]
    rw [hsum]
    calc
      _ ≤ C₀ * ∑ i ∈ cand q, ‖S.co i‖ ^ 2 := hbessel
      _ ≤ C₀ * (((cand q).card : ℝ) * mass) :=
        mul_le_mul_of_nonneg_left (henergy q) hC₀
      _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg (cand q).card) hmass]
  · intro O
    let U := frames (selected (query O))
    have hcard : (((cand (query O)).image fun i =>
        ⌊((U (S.V i)) 1 + offset (selected (query O))) / S.ρ0⌋).card : ℝ) ≤
        (2 : ℝ) ^ (b + 1) := by
      have hbin : (cand (query O)).image (fun i => ⌊((U (S.V i)) 1 + offset (selected (query O))) / S.ρ0⌋) =
          (cand (query O)).image fine := by
        apply Finset.image_congr
        intro i hi
        have hci := (Finset.mem_filter.mp (hsubset (query O) hi)).2
        simp only [fine, U, hci]
      rw [hbin]
      exact_mod_cast subclass_candidate_bin_count F coarse fine a b
        (cand (query O)) (selected (query O)) (hsubset (query O))
    have hcard' : (((cand (query O)).image fun i => ⌊(U (S.V i)) 1 / S.ρ0⌋).card : ℝ) ≤
        2 * (2 : ℝ) ^ (b + 1) := by
      have hh := LocalStrip.card_image_unshifted_le (cand (query O))
        (fun i => (U (S.V i)) 1) (offset (selected (query O))) S.ρ0 hρ₀
      have hh' : (((cand (query O)).image fun i => ⌊(U (S.V i)) 1 / S.ρ0⌋).card : ℝ) ≤
          2 * (((cand (query O)).image fun i =>
            ⌊((U (S.V i)) 1 + offset (selected (query O))) / S.ρ0⌋).card : ℝ) := by
        exact_mod_cast hh
      exact hh'.trans (mul_le_mul_of_nonneg_left hcard (by norm_num))
    have hbound := hstrip S hS (box (query O)) {O} (cand (query O)) S.co U (S.refPos O)
      (patch (query O)) (fun O' hO' => by
        have hO : O' = O := Finset.mem_singleton.mp hO'
        subst O'
        refine ⟨(hsites O).1, (hsites O).2, ?_⟩
        simp only [InRect, sub_self, map_zero, PiLp.zero_apply, abs_zero]
        exact ⟨hρ₀.le,
          (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.sigmat_pos hS).le⟩)
      (hsources (query O))
    simp only [Finset.sum_singleton] at hbound
    calc
      _ ≤ C₁ * _ * (S.ρ0 / S.ρt) * (∑ i ∈ cand (query O), ‖S.co i‖ ^ 2) := hbound
      _ ≤ C₁ * (2 * (2 : ℝ) ^ (b + 1)) * (S.ρ0 / S.ρt) *
          (((cand (query O)).card : ℝ) * mass) := by
        gcongr
        exact henergy (query O)
      _ ≤ _ := by
        have hfactor : 0 ≤ (2 : ℝ) ^ (b + 1) * (S.ρ0 / S.ρt) *
            (((cand (query O)).card : ℝ) * mass) := by positivity
        nlinarith

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
