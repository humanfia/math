import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PacketCoherence
import Submission.Obl.br3_packet_preliminary_rate.BoxBessel
import Submission.Lib.BR3PacketPreparation.FiberSubdivision

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Lib.BR3PacketPreparation

/-- Any candidate subset in one coarse cell uses at most the fine-bin count
of its globally fixed numerical subdivision. The coarse cell stays variable. -/
theorem subclass_candidate_bin_count
    {T P W : Type*} [DecidableEq P] [DecidableEq W]
    (F : Finset T) (coarse : T → P) (fine : T → W) (a b : ℕ)
    (Q : Finset T) (p : P)
    (hQ : Q ⊆ (FiberSubdivision.subclass 2 F coarse fine a b).filter
      (fun i => coarse i = p)) :
    (Q.image fine).card ≤ 2 ^ (b + 1) := by
  classical
  by_cases hne : Q.Nonempty
  · obtain ⟨i, hi⟩ := hne
    obtain ⟨hiS, hip⟩ := Finset.mem_filter.mp (hQ hi)
    have hreg := (FiberSubdivision.subclass_regularity (by norm_num : 1 < 2)
      F coarse fine hiS).2.2
    apply le_trans ?_ hreg.le
    apply Finset.card_le_card
    apply Finset.image_subset_image
    intro j hj
    obtain ⟨hjS, hjp⟩ := Finset.mem_filter.mp (hQ hj)
    exact Finset.mem_filter.mpr ⟨hjS, hjp.trans hip.symm⟩
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.image_empty,
      Finset.card_empty, Nat.zero_le]

namespace PacketSystem

open Submission.Obl.br3_packet_preliminary_rate

/-- Both physical candidate estimates on the accepted packet model. The
total estimate comes from accepted analysis Bessel; the one-site estimate
comes from the moving strip premise and the literal numerical subdivision.
No candidate energy or coherence inequality is an input. -/
theorem exists_query_prepared_candidate_mass_bounds (hH : MovingCoherence)
    (B : ClassBounds) (hB : B.Valid) (R₁ : ℝ) (hR₁ : 0 ≤ R₁) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ S : PacketSystem, S.InClass B →
      ∀ (P : Type) [DecidableEq P] (coarse : Fin S.n → P)
        (frames : P → E2 →ₗᵢ[ℝ] E2) (F : Finset (Fin S.n)) (a b : ℕ),
      let fine := fun i => ⌊(frames (coarse i) (S.V i)) 1 / S.ρ0⌋
      let prepared := FiberSubdivision.subclass 2 F coarse fine a b
      ∀ (Queries : Type) [Fintype Queries] [DecidableEq Queries] (query : Fin S.m → Queries)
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
  let C := max 1 (max C₀ C₁)
  have hC : 1 ≤ C := le_max_left _ _
  have hC₀C : C₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₁C : C₁ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro S hS P _ coarse frames F a b
  dsimp only
  intro Queries _ _ query selected cand patch box mass hmass hco hsubset hsites hsources
  let fine := fun i => ⌊(frames (coarse i) (S.V i)) 1 / S.ρ0⌋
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
    have hcard : (((cand (query O)).image fun i => ⌊(U (S.V i)) 1 / S.ρ0⌋).card : ℝ) ≤
        (2 : ℝ) ^ (b + 1) := by
      have hbin : (cand (query O)).image (fun i => ⌊(U (S.V i)) 1 / S.ρ0⌋) =
          (cand (query O)).image fine := by
        apply Finset.image_congr
        intro i hi
        have hci := (Finset.mem_filter.mp (hsubset (query O) hi)).2
        simp only [fine, U, hci]
      rw [hbin]
      exact_mod_cast subclass_candidate_bin_count F coarse fine a b
        (cand (query O)) (selected (query O)) (hsubset (query O))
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
      _ ≤ C₁ * (2 : ℝ) ^ (b + 1) * (S.ρ0 / S.ρt) *
          (((cand (query O)).card : ℝ) * mass) := by
        gcongr
        exact henergy (query O)
      _ ≤ _ := by
        have hfactor : 0 ≤ (2 : ℝ) ^ (b + 1) * (S.ρ0 / S.ρt) *
            (((cand (query O)).card : ℝ) * mass) := by positivity
        nlinarith

/-- The constant-time-box specialization of the varying-query estimates. -/
theorem exists_prepared_candidate_mass_bounds (hH : MovingCoherence)
    (B : ClassBounds) (hB : B.Valid) (R₁ : ℝ) (hR₁ : 0 ≤ R₁) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ S : PacketSystem, S.InClass B →
      ∀ (P : Type) [DecidableEq P] (coarse : Fin S.n → P)
        (frames : P → E2 →ₗᵢ[ℝ] E2) (F : Finset (Fin S.n)) (a b : ℕ),
      let fine := fun i => ⌊(frames (coarse i) (S.V i)) 1 / S.ρ0⌋
      let prepared := FiberSubdivision.subclass 2 F coarse fine a b
      ∀ (Queries : Type) [Fintype Queries] [DecidableEq Queries] (query : Fin S.m → Queries)
        (selected : Queries → P) (cand : Queries → Finset (Fin S.n))
        (patch : Queries → E2) (box : ℤ) (mass : ℝ), 0 ≤ mass →
      (∀ i ∈ F, ‖S.co i‖ ^ 2 ≤ mass) →
      (∀ q, cand q ⊆ prepared.filter (fun i => coarse i = selected q)) →
      (∀ O, S.box (S.c O) = box ∧ ‖S.W O - patch (query O)‖ ≤ R₁ * S.ρt) →
      (∀ q i, i ∈ cand q → ‖S.V i - patch q‖ ≤ R₁ * S.ρt) →
      let tm := fun O => ‖S.pairing O (S.superpos (cand (query O)) S.co)‖ ^ 2
      (∀ q, (∑ O ∈ Finset.univ.filter (fun O => query O = q), tm O) ≤
        C * ((cand q).card : ℝ) * mass) ∧
      ∀ O, tm O ≤ C * (2 : ℝ) ^ (b + 1) * (S.ρ0 / S.ρt) *
        ((cand (query O)).card : ℝ) * mass := by
  obtain ⟨C, hC, hbound⟩ := exists_query_prepared_candidate_mass_bounds hH B hB R₁ hR₁
  refine ⟨C, hC, ?_⟩
  intro S hS P _ coarse frames F a b
  dsimp only
  intro Queries _ _ query selected cand patch box mass hmass hco hsubset hsites hsources
  exact hbound S hS P coarse frames F a b Queries query selected cand patch (fun _ => box)
    mass hmass hco hsubset hsites hsources

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
