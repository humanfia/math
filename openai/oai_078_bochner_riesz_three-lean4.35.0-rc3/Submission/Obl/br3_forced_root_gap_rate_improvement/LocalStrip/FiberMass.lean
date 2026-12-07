import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.ShiftedMass

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators Classical
open Submission.Lib.BR3PacketPreparation

namespace PacketSystem

open Submission.Obl.br3_packet_preliminary_rate

/-- Physical coherence for an ENTIRE fine position strip, with literal
current query candidates and absolute fine velocity bins. This avoids
summing the one-site estimate over the long tangent side of the strip. -/
theorem exists_prepared_strip_fiber_mass_bounds (hH : MovingCoherence)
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
      ∀ (Z : Type) [DecidableEq Z] (fineQuery : Fin S.m → Z) (parent : Z → Queries)
        (center : Z → E2),
      (∀ O, parent (fineQuery O) = query O) →
      (∀ O, InRect (frames (selected (query O))) (center (fineQuery O))
        S.ρ0 S.σt (S.refPos O)) →
      let tm := fun O => ‖S.pairing O (S.superpos (cand (query O)) S.co)‖ ^ 2
      (∀ q, (∑ O ∈ Finset.univ.filter (fun O => query O = q), tm O) ≤
        C * ((cand q).card : ℝ) * mass) ∧
      ∀ z, (∑ O ∈ Finset.univ.filter (fun O => fineQuery O = z), tm O) ≤
        C * (2 : ℝ) ^ (b + 1) * (S.ρ0 / S.ρt) * ((cand (parent z)).card : ℝ) * mass := by
  obtain ⟨Ca, hCa, hbase⟩ := exists_shifted_query_prepared_candidate_mass_bounds hH B hB R₁ hR₁
  obtain ⟨Cs, hCs, hstrip⟩ := exists_strip_coherence hH hB R₁ hR₁
  let C := max Ca (2 * Cs)
  have hC : 1 ≤ C := hCa.trans (le_max_left _ _)
  have hCaC : Ca ≤ C := le_max_left _ _
  have hCsC : 2 * Cs ≤ C := le_max_right _ _
  refine ⟨C, hC, ?_⟩
  intro S hS P _ coarse frames offset F a b
  dsimp only
  intro Queries _ query selected cand patch box mass hmass hco hsubset hsites hsources
    Z _ fineQuery parent center hparent hrect
  let fine := fun i => ⌊((frames (coarse i) (S.V i)) 1 + offset (coarse i)) / S.ρ0⌋
  let tm := fun O => ‖S.pairing O (S.superpos (cand (query O)) S.co)‖ ^ 2
  have hρ₀ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS
  have hρt := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos hS
  have hratio : 0 ≤ S.ρ0 / S.ρt := div_nonneg hρ₀.le hρt.le
  have henergy (q : Queries) : (∑ i ∈ cand q, ‖S.co i‖ ^ 2) ≤
      ((cand q).card : ℝ) * mass := by
    calc
      _ ≤ ∑ i ∈ cand q, mass := by
        apply Finset.sum_le_sum
        intro i hi
        exact hco i (Finset.mem_filter.mp (Finset.mem_filter.mp (hsubset q hi)).1).1
      _ = _ := by simp
  constructor
  · intro q
    have hh := (hbase S hS P coarse frames offset F a b Queries query selected cand patch box
      mass hmass hco hsubset hsites hsources).1 q
    exact hh.trans (by gcongr)
  · intro z
    let q := parent z
    let U := frames (selected q)
    let obs := Finset.univ.filter (fun O => fineQuery O = z)
    have hquery (O : Fin S.m) (hO : O ∈ obs) : query O = q := by
      have hz := (Finset.mem_filter.mp hO).2
      exact (hparent O).symm.trans (congrArg parent hz)
    have hcardShift : (((cand q).image fun i =>
        ⌊((U (S.V i)) 1 + offset (selected q)) / S.ρ0⌋).card : ℝ) ≤
        (2 : ℝ) ^ (b + 1) := by
      have hbin : (cand q).image (fun i =>
          ⌊((U (S.V i)) 1 + offset (selected q)) / S.ρ0⌋) = (cand q).image fine := by
        apply Finset.image_congr
        intro i hi
        have hci := (Finset.mem_filter.mp (hsubset q hi)).2
        simp only [fine, U, hci]
      rw [hbin]
      exact_mod_cast subclass_candidate_bin_count F coarse fine a b (cand q) (selected q) (hsubset q)
    have hcard : (((cand q).image fun i => ⌊(U (S.V i)) 1 / S.ρ0⌋).card : ℝ) ≤
        2 * (2 : ℝ) ^ (b + 1) := by
      have hh := LocalStrip.card_image_unshifted_le (cand q) (fun i => (U (S.V i)) 1)
        (offset (selected q)) S.ρ0 hρ₀
      have hh' : (((cand q).image fun i => ⌊(U (S.V i)) 1 / S.ρ0⌋).card : ℝ) ≤
          2 * (((cand q).image fun i => ⌊((U (S.V i)) 1 + offset (selected q)) / S.ρ0⌋).card : ℝ) := by
        exact_mod_cast hh
      exact hh'.trans (mul_le_mul_of_nonneg_left hcardShift (by norm_num))
    have hh := hstrip S hS (box q) obs (cand q) S.co U (center z) (patch q)
      (fun O hO => by
        have hq := hquery O hO
        have hz := (Finset.mem_filter.mp hO).2
        refine ⟨?_, ?_, ?_⟩
        · simpa only [hq] using (hsites O).1
        · simpa only [hq] using (hsites O).2
        · simpa only [hq, hz] using hrect O)
      (hsources q)
    have hsum : (∑ O ∈ obs, tm O) =
        ∑ O ∈ obs, ‖S.pairing O (S.superpos (cand q) S.co)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro O hO
      dsimp only [tm]
      rw [hquery O hO]
    rw [hsum]
    calc
      _ ≤ Cs * _ * (S.ρ0 / S.ρt) * (∑ i ∈ cand q, ‖S.co i‖ ^ 2) := hh
      _ ≤ Cs * (2 * (2 : ℝ) ^ (b + 1)) * (S.ρ0 / S.ρt) * (((cand q).card : ℝ) * mass) := by
        gcongr
        exact henergy q
      _ ≤ _ := by
        have hfactor : 0 ≤ (2 : ℝ) ^ (b + 1) * (S.ρ0 / S.ρt) *
            (((cand q).card : ℝ) * mass) := by positivity
        nlinarith

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
