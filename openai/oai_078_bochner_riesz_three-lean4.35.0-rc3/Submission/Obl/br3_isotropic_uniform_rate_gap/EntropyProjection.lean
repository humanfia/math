import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsShearer
import Submission.Obl.br3_isotropic_grid_projections.Bounds

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset

/-- A finite image bound on every conditioning fiber gives an entropy bound
with only the logarithm of that ambiguity. -/
theorem obs_entropy_map_bound {Ω X Y Z : Type*} [Fintype Ω]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (Q : Ω → X) (f : X → Y) (g : X → Z) {K : ℝ}
    (hbound : ∀ E : Finset X, ∀ b : Z, (∀ x ∈ E, g x = b) → ((E.image f).card : ℝ) ≤ K) :
    Obs.ent P (fun ω => f (Q ω)) ≤ Obs.ent P (fun ω => g (Q ω)) + Real.log K := by
  classical
  have hc (ω : Ω) (hω : 0 < P ω) :
      (((univ.filter (fun ω' => 0 < P ω' ∧ g (Q ω') = g (Q ω))).image
        (fun ω' => f (Q ω'))).card : ℝ) ≤ K := by
    let E := (univ.filter (fun ω' => 0 < P ω' ∧ g (Q ω') = g (Q ω))).image Q
    have hh := hbound E (g (Q ω)) (by
      intro x hx
      obtain ⟨ω', hω', rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hω').2.2)
    simpa only [E, image_image, Function.comp_def] using hh
  have hcond := Obs.condEnt_le_log_of_card hP (fun ω => f (Q ω)) (fun ω => g (Q ω)) hc
  rw [hP1, mul_one] at hcond
  have hpair := Obs.ent_le_of_factor hP
    (fun ω => (f (Q ω), g (Q ω))) (fun ω => f (Q ω))
    (fun ω ω' h => congrArg Prod.fst h)
  unfold Obs.condEnt at hcond
  linarith

/-- Coordinate Shearer inequality for an integer triple. -/
theorem obs_shearer_coords {Ω A : Type*} [Fintype Ω] [DecidableEq A]
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1) (Q : Ω → Fin 3 → A) :
    2 * Obs.ent P Q ≤ ∑ j : Fin 3,
      Obs.ent P (fun ω => fun k : Fin 2 => Q ω (j.succAbove k)) := by
  have hsh := Obs.shearer3 hP hP1 (fun ω => Q ω 0) (fun ω => Q ω 1) (fun ω => Q ω 2)
  have hfull : Obs.ent P (fun ω => (Q ω 0, Q ω 1, Q ω 2)) = Obs.ent P Q := by
    apply Obs.ent_congr
    intro ω ω'
    simp only [Prod.mk.injEq]
    constructor
    · intro h
      funext j
      fin_cases j
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    · intro h
      exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  have hpair (j : Fin 3) :
      Obs.ent P (fun ω => (Q ω (j.succAbove 0), Q ω (j.succAbove 1))) =
        Obs.ent P (fun ω => fun k : Fin 2 => Q ω (j.succAbove k)) := by
    apply Obs.ent_congr
    intro ω ω'
    simp only [Prod.mk.injEq]
    constructor
    · intro h
      funext k
      fin_cases k
      · exact h.1
      · exact h.2
    · intro h
      exact ⟨congrFun h 0, congrFun h 1⟩
  rw [hfull] at hsh
  have h0 := hpair 0
  have h1 := hpair 1
  have h2 := hpair 2
  change Obs.ent P (fun ω => (Q ω 1, Q ω 2)) = _ at h0
  change Obs.ent P (fun ω => (Q ω 0, Q ω 2)) = _ at h1
  change Obs.ent P (fun ω => (Q ω 0, Q ω 1)) = _ at h2
  rw [h0, h1, h2] at hsh
  simpa only [Fin.sum_univ_three, add_comm, add_left_comm, add_assoc] using hsh

/-- Entropic three-slope projection estimate on actual finite laws. The
accepted grid geometry gives the determinant cost; no uniform weights or
homogenization of the point population are assumed. -/
theorem entropy_three_slopes {Ω : Type*} [Fintype Ω]
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (Q : Ω → Fin 3 → ℤ) (v : Fin 3 → Fin 2 → ℝ)
    (hv : ∀ j k, |v j k| ≤ 2) {D : ℝ} (hD : 0 < D)
    (hdet : D ≤ |Submission.Obl.br3_isotropic_grid_projections.directionDet v|) :
    2 * Obs.ent P Q ≤
      (∑ j : Fin 3, Obs.ent P (fun ω =>
        Submission.Obl.br3_isotropic_grid_projections.interceptGrid v j (Q ω))) +
        6 * Real.log (84 / D) + 3 * Real.log 441 := by
  classical
  let adj := Submission.Obl.br3_isotropic_grid_projections.adjGrid v
  let deleted := Submission.Obl.br3_isotropic_grid_projections.deletedGrid v
  let inter := Submission.Obl.br3_isotropic_grid_projections.interceptGrid v
  have hD24 : D ≤ 24 := hdet.trans
    (Submission.Obl.br3_isotropic_grid_projections.directionDet_bound v hv)
  have hpoint : Obs.ent P Q ≤ Obs.ent P (fun ω => adj (Q ω)) + 3 * Real.log (84 / D) := by
    have hh := obs_entropy_map_bound P hP hP1 Q id adj (K := (84 / D) ^ 3) (by
      intro E b hb
      have he := Submission.Obl.br3_isotropic_grid_projections.card_le_adjugate_image
        v hv hD hdet E
      have hi : E.image adj ⊆ {b} := by
        intro a ha
        obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
        simpa only [mem_singleton] using hb x hx
      have hic : ((E.image adj).card : ℝ) ≤ 1 := by
        exact_mod_cast (card_le_card hi).trans_eq (card_singleton b)
      have hc := mul_le_mul_of_nonneg_left hic (show 0 ≤ (84 / D) ^ 3 by positivity)
      simpa only [image_id, mul_one] using he.trans hc)
    simpa only [id_eq, Real.log_pow, Nat.cast_ofNat] using hh
  have hproj (j : Fin 3) : Obs.ent P (fun ω => deleted j (Q ω)) ≤
      Obs.ent P (fun ω => inter j (Q ω)) + Real.log 441 := by
    apply obs_entropy_map_bound P hP hP1 Q (deleted j) (inter j)
    intro E b hb
    have he := Submission.Obl.br3_isotropic_grid_projections.deletedGrid_image_card v hv j E
    have hi : E.image (inter j) ⊆ {b} := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      simpa only [mem_singleton] using hb x hx
    have hic : ((E.image (inter j)).card : ℝ) ≤ 1 := by
      exact_mod_cast (card_le_card hi).trans_eq (card_singleton b)
    have hc := mul_le_mul_of_nonneg_left hic (by norm_num : (0 : ℝ) ≤ 441)
    simpa only [mul_one] using he.trans hc
  have hsh := obs_shearer_coords P hP hP1 (fun ω => adj (Q ω))
  have hsum := sum_le_sum (s := univ) (fun j _ => hproj j)
  change (∑ j : Fin 3, Obs.ent P (fun ω => deleted j (Q ω))) ≤
    ∑ j : Fin 3, (Obs.ent P (fun ω => inter j (Q ω)) + Real.log 441) at hsum
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  norm_num only [Nat.cast_ofNat] at hsum
  change 2 * Obs.ent P (fun ω => adj (Q ω)) ≤
    ∑ j : Fin 3, Obs.ent P (fun ω => deleted j (Q ω)) at hsh
  change 2 * Obs.ent P Q ≤ (∑ j : Fin 3, Obs.ent P (fun ω => inter j (Q ω))) +
    6 * Real.log (84 / D) + 3 * Real.log 441
  linarith only [hpoint, hsum, hsh]

end Submission.Obl.br3_isotropic_uniform_rate_gap
