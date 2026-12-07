import Submission.P2M.Context_0e81a2f9acd8486ea57bc43df1e9f07c
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_converging_endpoint_family_strict_limit
import Submission.Theorems.Thm_Geometry_Equichordal_fanCharacteristicSet_semigroup
import Mathlib.Data.Set.Countable
                                                                                                
                                                                       
                                 

open Geometry.Equichordal Metric Set Filter Topology

theorem _root_.P2M_Sol_55d8dbe4454f41e091be94869994a5c7.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (R : ℝ) (hR : 0 < R) :
    let ν := ((1 - 2 * cfg.b) / (1 + 2 * cfg.b)) *
      ((3 - 2 * cfg.b) / (3 + 2 * cfg.b))
    ∃ r : ℝ, 0 < r ∧ r < R ∧ r < D.r ∧
      ∀ {I : Type*} (S : Set I), ¬ S.Countable → ∀ (N : ℕ)
        (u v : I → ℕ → List Bool) (p : I → ℕ → ℂ × ℂ) (q : I → ℂ × ℂ),
        (∀ z ∈ S, ∀ n, ‖(p z n).1‖ ≤ r ∧ ‖(p z n).2‖ ≤ r) →
        (∀ z ∈ S, Tendsto (p z) atTop (𝓝 (q z))) →
        (∀ z ∈ S, Function.Injective (fun n =>
          (fanWordCore (u z n), fanWordCore (v z n)))) →
        (∀ z ∈ S, ∀ n, ∃ H : CartesianProjectiveHistory (cfg.b : ℂ) N,
          H.val 0 = affineToCP2 (-boundaryFanPhase D (u z n) (p z n).1) ∧
          H.val (Fin.last N) = affineToCP2 (boundaryFanPhase D (v z n) (p z n).2)) →
        ∃ (u₀ v₀ : List Bool) (cu cv : ℝ),
          cu ∈ fanCharacteristicSet cfg.b ∧ cv ∈ fanCharacteristicSet cfg.b ∧
          0 < cu ∧ cu ≤ 1 ∧ 0 < cv ∧ cv ≤ 1 ∧
          0 < cu * cv ∧ cu * cv ≤ ν ∧
          ¬ {z ∈ S | ∃ H : CartesianProjectiveHistory (cfg.b : ℂ) N,
            H.val 0 = affineToCP2 (-boundaryFanPhase D u₀ ((cu : ℂ) * (q z).1)) ∧
            H.val (Fin.last N) =
              affineToCP2 (boundaryFanPhase D v₀ ((cv : ℂ) * (q z).2))}.Countable := by
  classical
  let ν := ((1 - 2 * cfg.b) / (1 + 2 * cfg.b)) *
    ((3 - 2 * cfg.b) / (3 + 2 * cfg.b))
  obtain ⟨r, hr, hrR, hrD, hlimit⟩ := boundaryFanData_converging_endpoint_family_strict_limit cfg D R hR
  refine ⟨r, hr, hrR, hrD, ?_⟩
  intro I S hS N u v p q hsmall hlim hinj hhistory
  have hc : (fanCharacteristicSet cfg.b).Countable :=
    (countable_range (fanWordCharacteristic cfg.b)).mono
      (fun c hc => by obtain ⟨w, _, hw⟩ := hc; exact ⟨w, hw⟩)
  have : Countable (fanCharacteristicSet cfg.b) := hc.to_subtype
  let J := (List Bool × List Bool) ×
    (fanCharacteristicSet cfg.b × fanCharacteristicSet cfg.b)
  let C : J → Set I := fun j =>
    {z | j.2.1.val * j.2.2.val ≤ ν ∧ z ∈ S ∧ ∃ H : CartesianProjectiveHistory (cfg.b : ℂ) N,
      H.val 0 = affineToCP2 (-boundaryFanPhase D j.1.1 ((j.2.1.val : ℂ) * (q z).1)) ∧
      H.val (Fin.last N) =
        affineToCP2 (boundaryFanPhase D j.1.2 ((j.2.2.val : ℂ) * (q z).2))}
  have hcover : S ⊆ ⋃ j, C j := by
    intro z hz
    obtain ⟨a, b, cu, cv, hcu, hcv, _, _, _, _, _, hprod, hh⟩ :=
      hlimit ({z} : Set I) (singleton_nonempty z) N (u z) (v z)
        (fun n _ => p z n) (fun _ => q z)
        (fun n _ _ => hsmall z hz n) (fun _ _ => hlim z hz)
        (hinj z hz) (fun n _ _ => hhistory z hz n)
    exact mem_iUnion.mpr ⟨((a, b), ⟨cu, hcu⟩, ⟨cv, hcv⟩), hprod, hz, hh z (mem_singleton z)⟩
  have hex : ∃ j, ¬ (C j).Countable := by
    by_contra! hn
    exact hS ((countable_iUnion hn).mono hcover)
  obtain ⟨j, hj⟩ := hex
  have hp := (fanCharacteristicSet_semigroup cfg.b cfg.b_pos cfg.b_lt_half).2.1
  have hne : (C j).Nonempty := by
    by_contra h
    exact hj (by rw [not_nonempty_iff_eq_empty.mp h]; exact countable_empty)
  obtain ⟨z, hz⟩ := hne
  refine ⟨j.1.1, j.1.2, j.2.1, j.2.2, j.2.1.property, j.2.2.property,
    (hp _ j.2.1.property).1, (hp _ j.2.1.property).2,
    (hp _ j.2.2.property).1, (hp _ j.2.2.property).2,
    mul_pos (hp _ j.2.1.property).1 (hp _ j.2.2.property).1, hz.1, ?_⟩
  intro h
  exact hj (h.mono (fun x hx => hx.2))

