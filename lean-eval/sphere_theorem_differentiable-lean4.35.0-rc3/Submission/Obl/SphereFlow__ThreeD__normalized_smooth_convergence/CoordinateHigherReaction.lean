import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ReactionConstants

/-! Uniform reaction estimates for every actual tracefree Ricci derivative. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {R : Type*} [CommRing R] [Algebra ℝ R]

set_option maxHeartbeats 1400000 in
theorem coordinate_higher_reaction_bound
    (d : Fin 3 → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (g P : Fin 3 → Fin 3 → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i j, ∑ k, g i k * P k j = if i = j then 1 else 0)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0)
    (hflow : ∀ i j, dt (g i j) = -2 * ricci (fun a => ⇑(d a)) g P i j)
    (φ : R →ₐ[ℝ] ℝ) (hg0 : ∀ i j, φ (g i j) = if i = j then 1 else 0)
    (hP0 : ∀ i j, φ (P i j) = if i = j then 1 else 0)
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hRc0 : ∀ i j, |φ (ricci (fun a => ⇑(d a)) g P i j)| ≤ a 0)
    (hA0 : ∀ i j, |φ (tracefreeTensor g (ricci (fun a => ⇑(d a)) g P)
      (scal (fun a => ⇑(d a)) g P) i j)| ≤ a 0)
    (hE : ∀ n, 0 < n → Real.sqrt (φ (jetSquare d (covTwoConnection (christ (fun a => ⇑(d a)) g P))
      (christ (fun a => ⇑(d a)) g P) P (prolongedMetric P P)
      (Function.uncurry (tracefreeTensor g (ricci (fun a => ⇑(d a)) g P) (scal (fun a => ⇑(d a)) g P))) n)) ≤ a n)
    (k : ℕ) (p : JetIndex (Fin 3) (Fin 3 × Fin 3) k) :
    let Γ := christ (fun a => ⇑(d a)) g P
    let A := Function.uncurry (tracefreeTensor g (ricci (fun a => ⇑(d a)) g P) (scal (fun a => ⇑(d a)) g P))
    |φ (jetReaction d dt (covTwoConnection Γ) Γ P A k p)| ≤
      reactionCost k * ∑ q ∈ antidiagonal k, a q.1 * a q.2 := by
  let Γ := christ (fun a => ⇑(d a)) g P
  let Rc := ricci (fun a => ⇑(d a)) g P
  let S := scal (fun a => ⇑(d a)) g P
  let A := Function.uncurry (tracefreeTensor g Rc S)
  let good := fun ψ : R →ₐ[ℝ] ℝ =>
    (∀ i j, |ψ (g i j)| ≤ 1) ∧ (∀ i j, |ψ (P i j)| ≤ 1)
  have hφ : good φ := by
    constructor
    · intro i j; rw [hg0]; split_ifs <;> norm_num
    · intro i j; rw [hP0]; split_ifs <;> norm_num
  have hmet := christ_metric_compatible d g P hg hP hgP hPg
  have hPd := christ_inverse_compatible d g P hg hP hgP hPg
  have hbase : jetReaction d dt (covTwoConnection Γ) Γ P A 0 =
      Function.uncurry (tracefreeRawReaction d Γ g P Rc S) := by
    have he := tracefree_evolution_coordinate d dt hd hdt g P hg hP hgP hPg hflow
    funext p
    have hp := congrFun he p
    change dt (A p) - bundleLap d (covTwoConnection Γ) Γ P A p =
      tracefreeRawReaction d Γ g P Rc S p.1 p.2
    change dt (A p) = bundleLap d (covTwoConnection Γ) Γ P A p +
      tracefreeRawReaction d Γ g P Rc S p.1 p.2 at hp
    rw [hp]
    ring
  have hvalue := reactionTerms_value d Γ g P hmet hPd good (fun _ h => h.1) (fun _ h => h.2)
    dt hd hdt (BianchiAux.christ_symm d g P hg) hP Rc S rfl hbase k
  have hsource := reactionSourceTensor_bound d dt hd hdt g P hg hP hgP hPg hflow φ hg0 hP0 a ha hRc0 hA0 hE
  have hb := quadraticValue_graded_bound
    (reactionTerms d Γ g P hmet hPd good (fun _ h => h.1) (fun _ h => h.2) k)
    (reactionSourceTensor d dt Γ g Rc S) φ hφ reactionOffset reactionSourceWeight reactionSourceWeight_nonneg
    a ha hsource (reactionTerms_grade d Γ g P hmet hPd good (fun _ h => h.1) (fun _ h => h.2) k) p
  rw [hvalue, reactionTerms_weight] at hb
  exact hb

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
