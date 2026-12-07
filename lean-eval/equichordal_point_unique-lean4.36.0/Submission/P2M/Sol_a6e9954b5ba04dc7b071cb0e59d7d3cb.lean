import Submission.P2M.Context_27692ab2bf814deeaad348710ef34cb3
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.List.Count
import Mathlib.Tactic
                                     
                                          
                              
                     

open Set Filter Topology

theorem _root_.P2M_Sol_a6e9954b5ba04dc7b071cb0e59d7d3cb.solution (K : ℕ) (w : ℕ → List Bool) (hK : ∀ n, (w n).count true ≤ K) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ((∃ (u : List Bool) (N : ℕ → ℕ),
          ∀ n, w (σ n) = u ++ List.replicate (N n) false) ∨
       (∃ (u : List Bool) (N : ℕ → ℕ) (v : ℕ → List Bool),
          Tendsto N atTop atTop ∧
          ∀ n, w (σ n) = u ++ List.replicate (N n) false ++ true :: v n)) := by
  classical
  have hhead : ∀ l : List Bool, ∃ (a : ℕ) (v : List Bool),
      l = List.replicate a false ++ v ∧ (v = [] ∨ ∃ t, v = true :: t) := by
    intro l
    induction l with
    | nil => exact ⟨0, [], rfl, Or.inl rfl⟩
    | cons s l ih =>
      cases s
      · obtain ⟨a, v, hv, hshape⟩ := ih
        exact ⟨a + 1, v, by simp [List.replicate_succ, hv], hshape⟩
      · exact ⟨0, true :: l, rfl, Or.inr ⟨l, rfl⟩⟩
  have hnat : ∀ a : ℕ → ℕ, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (Tendsto (a ∘ σ) atTop atTop ∨ ∃ d, ∀ n, a (σ n) = d) := by
    intro a
    by_cases ha : Tendsto a atTop atTop
    · exact ⟨id, strictMono_id, Or.inl ha⟩
    rw [Filter.tendsto_atTop] at ha
    push Not at ha
    obtain ⟨d, hd⟩ := ha
    have hfreq : ∃ᶠ n in atTop, ∃ x ∈ Iic d, a n = x := by
      apply hd.mono
      intro n hn
      exact ⟨a n, (Nat.le_of_lt hn), rfl⟩
    obtain ⟨x, _, hx⟩ := (finite_Iic d).frequently_exists.mp hfreq
    obtain ⟨σ, hσ, heq⟩ := extraction_of_frequently_atTop hx
    exact ⟨σ, hσ, Or.inr ⟨x, heq⟩⟩
  induction K using Nat.strong_induction_on generalizing w with
  | ind K ih =>
    choose a v heq hshape using fun n => hhead (w n)
    by_cases hz : ∃ᶠ n in atTop, v n = []
    · obtain ⟨σ, hσ, hs⟩ := extraction_of_frequently_atTop hz
      refine ⟨σ, hσ, Or.inl ⟨[], a ∘ σ, ?_⟩⟩
      intro n
      simpa [hs n] using heq (σ n)
    · have hn : ∀ᶠ n in atTop, ∃ t, v n = true :: t := by
        filter_upwards [not_frequently.mp hz] with n hn
        exact (hshape n).resolve_left hn
      obtain ⟨τ, hτ, hτv⟩ := extraction_of_eventually_atTop hn
      choose t ht using hτv
      have hword : ∀ n, w (τ n) = List.replicate (a (τ n)) false ++ true :: t n := by
        intro n
        rw [heq, ht]
      have hcount : ∀ n, (t n).count true + 1 ≤ K := by
        intro n
        have h := hK (τ n)
        simpa [hword n, List.count_replicate] using h
      have hKpos : 0 < K := by have := hcount 0; omega
      obtain ⟨η, hη, hcases⟩ := hnat (a ∘ τ)
      rcases hcases with hescape | ⟨d, hd⟩
      · refine ⟨τ ∘ η, hτ.comp hη, Or.inr ⟨[], a ∘ τ ∘ η, t ∘ η, hescape, ?_⟩⟩
        intro n
        simpa using hword (η n)
      · have hrest : ∀ n, (t (η n)).count true ≤ K - 1 := by
          intro n
          have := hcount (η n)
          omega
        obtain ⟨ζ, hζ, hsub⟩ := ih (K - 1) (by omega) (t ∘ η) hrest
        change ∀ n, a (τ (η n)) = d at hd
        let p := List.replicate d false ++ [true]
        have hp : ∀ n, w (τ (η n)) = p ++ t (η n) := by
          intro n
          rw [hword]
          rw [hd n]
          simp [p]
        refine ⟨τ ∘ η ∘ ζ, hτ.comp (hη.comp hζ), ?_⟩
        rcases hsub with ⟨u, N, hu⟩ | ⟨u, N, v, hN, hu⟩
        · refine Or.inl ⟨p ++ u, N, ?_⟩
          simp only [Function.comp_apply] at hu
          intro n
          change w (τ (η (ζ n))) = _
          rw [hp, hu n]
          simp only [List.append_assoc]
        · refine Or.inr ⟨p ++ u, N, v, hN, ?_⟩
          simp only [Function.comp_apply] at hu
          intro n
          change w (τ (η (ζ n))) = _
          rw [hp, hu n]
          simp only [List.append_assoc]

