/-
Adapted from: here:o062
Original proof: o062/x0511, 0eb6e455,
Submission/Obl/k4_scalar_mesh_projection/CellJitterEndpoints.lean.
Uses the original x0511 endpoint simulation in CoreTools.Simulation.
-/

import Submission.Lib.K4ScalarCoreTools.Simulation.SwitchEndpointRecovery

namespace Submission.Lib.K4ScalarCoreAssembly.Switching

open Set MvPolynomial
open Submission.Lib.K4ScalarCoreTools.Simulation.Switching
open Submission.Lib.K4ScalarSwitching.Switching

/-- The actual four-leg endpoint certificate is uniform under a one-cell redraw
of its initial base. Every original segment stays in the half-unit square;
the derived simulation error keeps all perturbed segments in the unit square. -/
theorem exists_actual_endpoint_jitter_constant (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A B : MvPolynomial (Fin 2) ℝ),
      A.totalDegree ≤ D → B.totalDegree ≤ D →
      ∀ (x center : Fin 2 → ℝ) (v w δ : Fin 4 → ℝ) (z : Fin 4 → Fin 2 → ℝ)
        (S : Fin 4 → Polynomial ℝ) (K b p e ξ σ a X₀ c : ℝ),
        0 ≤ K → 0 ≤ b → 0 ≤ p → 0 ≤ e → 0 ≤ ξ →
        4 * (b + ξ) + 4 * p ≤ 1/2 →
        (∀ j, |δ j| ≤ 1) → (∀ j, |w j| ≤ K) → (∀ j, |w j - v j| ≤ p) →
        (∀ u ∈ Icc (-1 : Fin 2 → ℝ) 1, |eval u A| ≤ K ∧ |eval u B| ≤ K) →
        (∀ d, |z 0 d - x d| ≤ b) →
        (∀ j : Fin 3, ∀ d : Fin 2,
          |z j.succ d - (z j.castSucc d + ((![1, w j.castSucc] : Fin 2 → ℝ) d) * δ j.castSucc)| ≤ b) →
        (∀ j, ∀ s ∈ uIcc (0 : ℝ) (δ j),
          (fun d => z j d + ((![1, w j] : Fin 2 → ℝ) d) * s) ∈
            Icc (fun _ => -(1/2) : Fin 2 → ℝ) (fun _ => 1/2) ∧
          |(S j).derivative.eval s -
            (eval (fun d => z j d + ((![1, w j] : Fin 2 → ℝ) d) * s) A +
              w j * eval (fun d => z j d + ((![1, w j] : Fin 2 → ℝ) d) * s) B)| ≤ e) →
        (∀ j : Fin 3, |(S j.succ).eval 0 - (S j.castSucc).eval (δ j.castSucc)| ≤ b) →
        |(S 0).eval 0 - X₀| ≤ b →
        (∀ d, |z 3 d + ((![1, w 3] : Fin 2 → ℝ) d) * δ 3 - center d| ≤ σ) →
        |(S 3).eval (δ 3) - c| ≤ a →
        ∀ x' : Fin 2 → ℝ, (∀ d, |x' d - x d| ≤ ξ) →
        switchedBaseEndpoint x' v δ ∈
          Icc (fun d => center d - (σ + (4 * (b + ξ) + 4 * p)))
            (fun d => center d + (σ + (4 * (b + ξ) + 4 * p))) ∧
          |X₀ + eval δ (brokenHeight A B x' v) - c| ≤
            a + (4 * (e + (1 + K) * (2 * C * K) * (4 * (b + ξ) + 4 * p) + K * p) +
              3 * (b + ξ)) + (b + ξ) := by
  obtain ⟨C,hC,hcover⟩ := exists_actual_endpoint_cover_constant D
  refine ⟨C,hC,?_⟩
  intro A B hA hB x center v w δ z S K b p e ξ σ a X₀ c
    hK hb hp he hξ hsmall hδ hw hv hnorm hstart hswitch hpath hheight hheightStart
    hphysical hfit x' hx'
  have hb' : 0 ≤ b + ξ := add_nonneg hb hξ
  have hstart' (d : Fin 2) : |z 0 d - x' d| ≤ b + ξ := by
    calc
      _ ≤ |z 0 d - x d| + |x d - x' d| := abs_sub_le _ _ _
      _ ≤ b + ξ := add_le_add (hstart d) (by simpa only [abs_sub_comm] using hx' d)
  have hswitch' (j : Fin 3) (d : Fin 2) :
      |z j.succ d - (z j.castSucc d + ((![1, w j.castSucc] : Fin 2 → ℝ) d) * δ j.castSucc)| ≤ b + ξ :=
    (hswitch j d).trans (le_add_of_nonneg_right hξ)
  have hpaths (j : Fin 4) (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) (δ j)) :
      (fun d => z j d + ((![1, w j] : Fin 2 → ℝ) d) * s) ∈ Icc (-1 : Fin 2 → ℝ) 1 ∧
      (fun d => eval (Sum.elim δ (fun _ : Unit => s)) (legPoint x' v j d)) ∈
        Icc (-1 : Fin 2 → ℝ) 1 ∧
      |(S j).derivative.eval s -
        (eval (fun d => z j d + ((![1, w j] : Fin 2 → ℝ) d) * s) A +
          w j * eval (fun d => z j d + ((![1, w j] : Fin 2 → ℝ) d) * s) B)| ≤ e := by
    obtain ⟨ha,hrow⟩ := hpath j s hs
    have hsabs : |s| ≤ 1 := abs_le.mpr
      ⟨(le_min (by norm_num) (abs_le.mp (hδ j)).1).trans hs.1,
        hs.2.trans (max_le (by norm_num) (abs_le.mp (hδ j)).2)⟩
    have hclose (d : Fin 2) :=
      switched_base_error x' v w δ z (b + ξ) p 1 hb' hp hδ hv hstart' hswitch' j d s hsabs
    have hactual : (fun d => z j d + ((![1, w j] : Fin 2 → ℝ) d) * s) ∈
        Icc (-1 : Fin 2 → ℝ) 1 := by
      constructor <;> intro d
      · have h := ha.1 d
        change -(1/2 : ℝ) ≤ _ at h
        change (-1 : ℝ) ≤ _
        linarith
      · have h := ha.2 d
        change _ ≤ (1/2 : ℝ) at h
        change _ ≤ (1 : ℝ)
        linarith
    refine ⟨hactual,?_,hrow⟩
    constructor <;> intro d
    · have h := ha.1 d
      have hd := (abs_le.mp (hclose d)).2
      change -(1/2 : ℝ) ≤ _ at h
      change (-1 : ℝ) ≤ _
      nlinarith
    · have h := ha.2 d
      have hd := (abs_le.mp (hclose d)).1
      change _ ≤ (1/2 : ℝ) at h
      change _ ≤ (1 : ℝ)
      nlinarith
  exact hcover A B hA hB x' center v w δ z S K (b + ξ) p e σ a X₀ c
    hK hb' hp he hδ hw hv hnorm hstart' hswitch' hpaths
    (fun j => (hheight j).trans (le_add_of_nonneg_right hξ))
    (hheightStart.trans (le_add_of_nonneg_right hξ)) hphysical hfit

end Submission.Lib.K4ScalarCoreAssembly.Switching
