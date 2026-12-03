import Submission.Obl.br3_finite_gevrey_packet_frame.Frame
import Submission.Obl.br3_finite_gevrey_packet_frame.Counting
import Submission.Obl.br3_finite_gevrey_packet_frame.Entry
import Submission.Obl.br3_finite_gevrey_packet_frame.Powers
import Submission.Obl.br3_finite_gevrey_packet_frame.ExteriorTail
import Submission.Obl.br3_finite_gevrey_packet_frame.Truncation

open MeasureTheory Finset
open scoped ContDiff BigOperators

namespace Submission.Obl.br3_finite_gevrey_packet_frame

open Submission.Obl.br3_uniform_reference_root_windows (modVec jetConst)
open Submission.Obl.br3_endpoint_moment_of_finite_synthesis_estimates (sum_equiv_finset)

theorem main (hpartition : ∃ (χ : E2 → ℝ) (K : ℝ), SquarePartition χ K)
    (hMD : MixedDecay) :
    ∀ R a₀ a₁ A P : ℝ, 1 ≤ R → 0 < a₀ → 1 ≤ A → 0 < P → ∀ M : ℕ → ℝ,
    ∃ (D C Q B : ℝ) (J : ℕ), R ≤ D ∧ 1 ≤ D ∧ 0 < C ∧ 0 ≤ Q ∧ 0 ≤ B ∧ 0 < J ∧
    ∀ lam : ℝ, 2 ≤ lam → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
    ∀ (ζ : E2 → E2 → E2) (Φ : ℝ → E2 → E2 → ℝ), PhaseClass a₀ a₁ A σ ζ Φ →
    ∀ s : ℝ, s = lam ^ (-(1 : ℝ) / 2) → ∀ f : E2 → ℂ, MemLp f 2 volume →
    (∀ v, v ∉ Metric.closedBall 0 R → f v = 0) →
    ∃ (n : ℕ) (V X : Fin n → E2) (η : Fin n → E2 → ℂ)
      (co : Fin n → ℂ) (col : Fin n → Fin J),
      (n : ℝ) ≤ C * lam ^ Q ∧
      (∀ i j, i ≠ j → col i = col j → s ≤ ‖V i - V j‖ ∨ s ≤ ‖X i - X j‖) ∧
      (∀ i, ‖V i‖ ≤ D ∧ ‖X i‖ ≤ D ∧
        Win 4 (fun k => D ^ (k + 1) * (k.factorial : ℝ) ^ 5) (η i)) ∧
      (∀ i, Win 100 (fun k => (100 : ℝ) ^ (k + 1) * (k.factorial : ℝ) ^ 10)
        (fun v => star (η i v) / (C : ℂ)) ∧
        co i = (C : ℂ) * test Φ lam (1 / 2) s (V i) (X i)
          (fun v => star (η i v) / (C : ℂ)) f) ∧
      (∑ i, ‖co i‖ ^ 2) ≤ C * (eLpNorm f 2 volume).toReal ^ 2 ∧
      (∀ i, lam ^ (-B) * (eLpNorm f 2 volume).toReal ^ 2 ≤ ‖co i‖ ^ 2) ∧
      ∀ (c ρ : ℝ) (W Y : E2) (ψ : E2 → ℂ), c ∈ Set.Icc (0 : ℝ) 1 →
      s ≤ ρ → ρ ≤ 1 → ‖W‖ ≤ R → ‖Y‖ ≤ R → Win R M ψ →
      ‖test Φ lam c ρ W Y ψ (fun v => f v - ∑ i, co i * atom Φ lam s (V i) (X i) (η i) v)‖ ≤
        C * lam ^ (-P) * (eLpNorm f 2 volume).toReal := by
  classical
  intro R a₀ a₁ A P hR ha₀ hA hP M
  obtain ⟨χ, K, hpart⟩ := hpartition
  obtain ⟨J, hJ, hframe⟩ := exists_frame hpart R a₀ A hR ha₀ hA
  obtain ⟨T, hT, hentry⟩ := exists_frame_entry_bound hMD hpart a₀ A R ha₀ hA hR M
  obtain ⟨D₀, E, hD₀, hE, htail⟩ := exterior_square_tail hMD a₀ A R (R + 2) 2 P
    M (fun k => K ^ (k + 1) * (k.factorial : ℝ) ^ 3) J ha₀ hA hR (by linarith)
  let L : ℝ := K + 2 * ((1 + 2 * D₀) * A ^ 2)
  let D : ℝ := R + 2 + D₀ + K + L + 1
  let N : ℝ := countConstant (R + 2) D₀ J
  let C : ℝ := 1 + N + E + N * T + K * Real.exp L
  have hK0 : 0 ≤ K := by linarith [hpart.1]
  have hL0 : 0 ≤ L := by dsimp [L]; positivity
  have hN : 0 ≤ N := countConstant_nonneg hD₀ J
  have hNT : 0 ≤ N * T := mul_nonneg hN hT
  have hKE : 0 ≤ K * Real.exp L := by positivity
  have hC1 : 1 ≤ C := by dsimp [C]; linarith
  have hCN : N ≤ C := by dsimp [C]; linarith
  have hCnorm : K * Real.exp L + 1 ≤ C := by dsimp [C]; linarith
  have hCerr : E + N * T ≤ C := by dsimp [C]; linarith
  have hRD : R ≤ D := by dsimp [D]; linarith
  have hD1 : 1 ≤ D := by dsimp [D]; linarith
  have hSD : R + 2 ≤ D := by dsimp [D]; linarith
  have hD₀D : D₀ ≤ D := by dsimp [D]; linarith
  have hKD : K ≤ D := by dsimp [D]; linarith
  have hLD : L ≤ D := by dsimp [D]; linarith
  refine ⟨D, C, 2, 2 * (P + 2), J, hRD, hD1, lt_of_lt_of_le zero_lt_one hC1,
    by norm_num, by positivity, hJ, ?_⟩
  intro lam hlam σ hσ ζ Φ hphase s hs f hf hfsupp
  have hlam0 : 0 < lam := by linarith
  have hs0 := (Submission.Obl.br3_uniform_reference_root_windows.rho_facts hlam hs).1
  let F : ℝ := (eLpNorm f 2 volume).toReal
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  obtain ⟨V, X, co, col, hsep, hV, hcoeff, henergy, hweak⟩ :=
    hframe a₁ lam σ hlam hσ ζ Φ hphase s hs f hf hfsupp
  let η : ℕ → E2 → ℂ := fun i => frameEta χ ζ Φ lam s (V i) (X i)
  let a : ℕ → E2 → ℂ := fun i => atom Φ lam s (V i) (X i) (η i)
  have ha : ∀ i, MemLp (a i) 2 volume := fun i =>
    frameEta_atom_memLp hpart.2.1 hpart.2.2.2.1 hphase lam hs0 (V i) (X i)
  have hfinite := finite_bounded_positions V X col hs0 hV hsep D₀
  let I : Finset ℕ := hfinite.toFinset
  have hI (i : ℕ) : i ∈ I ↔ ‖X i‖ ≤ D₀ := hfinite.mem_toFinset
  have hIcount : (I.card : ℝ) ≤ N * lam ^ (2 : ℕ) :=
    bounded_count I V X col hlam hs (by linarith) hD₀
      (fun i _ j _ hij hc => hsep i j hij hc) (fun i _ => hV i) (fun i hi => (hI i).mp hi)
  let τ : ℝ := lam ^ (-(P + 2)) * F
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  let p : Finset ℕ := I.filter (fun i => τ ^ 2 ≤ ‖co i‖ ^ 2)
  let e : Fin p.card ≃ p := p.equivFin.symm
  have hpI : p ⊆ I := filter_subset _ _
  have hpX (i : p) : ‖X i‖ ≤ D₀ := (hI i).mp (hpI i.property)
  refine ⟨p.card, (fun j => V (e j)), (fun j => X (e j)), (fun j => η (e j)),
    (fun j => co (e j)), (fun j => col (e j)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      (p.card : ℝ) ≤ I.card := by exact_mod_cast Finset.card_le_card hpI
      _ ≤ N * lam ^ (2 : ℕ) := hIcount
      _ ≤ C * lam ^ (2 : ℝ) := by rw [Real.rpow_two]; gcongr
  · intro i j hij hc
    apply hsep _ _ _ hc
    intro heq
    exact hij (e.injective (Subtype.ext heq))
  · intro j
    refine ⟨(hV _).trans hSD, (hpX _).trans hD₀D, ?_⟩
    exact frameEta_win hpart hA hphase hlam hs hD₀ hD1 hKD hLD (V (e j)) (X (e j)) (hpX _)
  · intro j
    refine ⟨?_, (hcoeff _).trans (analysis_coefficient_eq Φ lam s (V (e j)) (X (e j))
      (η (e j)) f (ne_of_gt (lt_of_lt_of_le zero_lt_one hC1)))⟩
    apply canonical_of_jets (frameEta_smooth hpart.2.1 hphase lam s _ _)
      (frameEta_support hpart.2.2.2.1 ζ Φ lam s _ _) hK0 hL0 hCnorm
    intro k v
    exact norm_iteratedFDeriv_frameEta_le hpart hA hphase hlam hs hD₀
      (V (e j)) (X (e j)) (hpX _) k v
  · rw [sum_equiv_finset p e (fun i => ‖co i‖ ^ 2)]
    calc
      _ ≤ F ^ 2 := sum_le_hasSum p (fun i _ => sq_nonneg _) henergy
      _ ≤ C * F ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hC1
  · intro j
    have hj := (mem_filter.mp (e j).property).2
    simpa only [τ, floor_power hlam0 P F] using hj
  · intro c ρ W Y ψ hc hsρ hρ1 hW hY hψ
    have hρ0 : 0 < ρ := hs0.trans_le hsρ
    have hk := normalized_testKernel_memLp hphase.1 lam c hρ0 W Y hψ
    let t : ℕ → ℂ := fun i => test Φ lam c ρ W Y ψ (a i)
    have hsum : HasSum (fun i => co i * t i) (test Φ lam c ρ W Y ψ f) := by
      have h := hweak (testKernel Φ lam c ρ W Y ψ) hk
      simpa only [integral_testKernel] using h
    have hco : ∀ q : Finset ℕ, (∑ i ∈ q, ‖co i‖ ^ 2) ≤ F ^ 2 :=
      fun q => sum_le_hasSum q (fun i _ => sq_nonneg _) henergy
    have ht : ∀ i ∈ I, ‖t i‖ ≤ T := fun i _ =>
      hentry lam hlam a₁ σ ζ Φ hσ hphase s hs c ρ W Y (V i) (X i) ψ hc hsρ hρ1 hW hY hψ
    have hext : ∀ q : Finset ℕ, Disjoint q I →
        (∑ i ∈ q, ‖t i‖ ^ 2) ≤ (E * lam ^ (-P)) ^ 2 := by
      intro q hq
      have hXq : ∀ i ∈ q, D₀ < ‖X i‖ := by
        intro i hi
        apply lt_of_not_ge
        intro hxi
        exact disjoint_left.mp hq hi ((hI i).mpr hxi)
      have hb := htail lam hlam a₁ σ ζ Φ hσ hphase s hs c ρ hc hsρ hρ1 W Y
        ψ (fun z => (χ z : ℂ)) hW hY hψ (reference_window_win hpart) q V X col
        (fun i _ j _ hij hc => hsep i j hij hc) (fun i hi => ⟨hV i, hXq i hi⟩)
      apply le_trans (b := ∑ i ∈ q, ‖test Φ lam c ρ W Y ψ
        (modAtom Φ lam s (V i) 0 (modVec ζ (V i) (X i)) (fun z => (χ z : ℂ)))‖ ^ 2) ?_ hb
      apply sum_le_sum
      intro i hi
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      dsimp only [t, a, η]
      have hiatom := funext (frameEta_atom χ ζ Φ lam hs0.ne' (V i) (X i))
      rw [hiatom, test_const_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
    have herr := norm_sub_filtered_sum_le I co t hF (by positivity : 0 ≤ E * lam ^ (-P))
      hT hτ hco (fun q hq => hext q (disjoint_left.mpr (fun i hi hiI => hq i hi hiI))) ht hsum
    rw [test_sub_synthesis W Y ψ f p e co a hf hk ha]
    calc
      _ ≤ F * (E * lam ^ (-P)) + (I.card : ℝ) * τ * T := herr
      _ ≤ F * (E * lam ^ (-P)) + (N * lam ^ (2 : ℕ)) * τ * T := by gcongr
      _ = (E + N * T) * lam ^ (-P) * F := by
        dsimp only [τ]
        have hpow := count_floor_power hlam0 P
        calc
          _ = E * lam ^ (-P) * F + N * T * (lam ^ (2 : ℕ) * lam ^ (-(P + 2))) * F := by ring
          _ = _ := by rw [hpow]; ring
      _ ≤ C * lam ^ (-P) * F := by gcongr

end Submission.Obl.br3_finite_gevrey_packet_frame
