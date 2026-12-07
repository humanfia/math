-- From o098/x0227 at 2d2e165.
-- Adapted from o035/x0177, FrobeniusGraphs.lean at 1ce2afd.
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.ModularReduction
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open Polynomial
open scoped Polynomial
noncomputable section
variable (k : Type*) [Field k] (p : ℕ)
/-- Restriction of a plane function to the graph of Frobenius and its transpose.
The coordinates on the two affine lines are respectively the source and the
target of the p-isogeny. -/
def graphRestrictions : k[X][X] →ₐ[k] k[X] × k[X] :=
  (aevalAeval (X : k[X]) (X^p)).prod (aevalAeval (X^p) (X : k[X]))
private theorem fst_graph (z : k[X][X]) :
    (graphRestrictions k p z).1 = z.eval (X^p) := by
  have eq : (aevalAeval (R := k) (X : k[X]) (X^p)).toRingHom = evalRingHom (X^p) := by
    ext <;> simp
  exact DFunLike.congr_fun eq z
private theorem sq_graph (z : k[X][X]) :
    (graphRestrictions k p z).2 = (Bivariate.swap z).eval (X^p) := by
  rw [← fst_graph]
  exact (Bivariate.aevalAeval_swap X (X^p) z).symm
/-- The two factors of the modular equation generate the full relation on the two branches. -/
theorem graphRestrictions_ker (hp : 1 < p) :
    RingHom.ker (graphRestrictions k p).toRingHom =
      Ideal.span {(X - C (X^p)) * (X^p - C X)} := by
  let F : k[X][X] := X - C (X^p)
  let G : k[X][X] := X^p - C X
  have he : Bivariate.swap F = -G := by simp [F, G, C_pow, Bivariate.swap_X, Bivariate.swap_Y]
  have hr : (graphRestrictions k p F).2 ≠ 0 := by
    change aevalAeval (X^p) (X : k[X]) F ≠ 0
    simp only [F, map_sub, aevalAeval_C, aevalAeval_Y, map_pow, aeval_X, ← pow_mul]
    intro h
    have H := congrArg natDegree (sub_eq_zero.mp h)
    rw [natDegree_X, natDegree_X_pow] at H
    exact (one_lt_mul_of_lt_of_le hp hp.le).ne H
  ext z
  rw [Ideal.mem_span_singleton]
  change graphRestrictions k p z = 0 ↔ F*G ∣ z
  constructor
  · intro hz
    have h₁ : F ∣ z := dvd_iff_isRoot.mpr ((fst_graph k p z).symm.trans (congrArg Prod.fst hz))
    obtain ⟨D, hD⟩ := h₁
    have h₂ := congrArg Prod.snd hz
    rw [hD, map_mul] at h₂
    have hd : (graphRestrictions k p D).2 = 0 := (mul_eq_zero.mp h₂).resolve_left hr
    obtain ⟨b, hb⟩ := dvd_iff_isRoot.mpr ((sq_graph k p D).symm.trans hd)
    have hh := congrArg Bivariate.swap hb
    rw [Bivariate.swap_swap_apply, map_mul, show Bivariate.swap (X - C (X^p) : k[X][X]) = -G from he] at hh
    exact ⟨-Bivariate.swap b, by rw [hD, hh]; ring⟩
  · rintro ⟨b, rfl⟩
    rw [map_mul, map_mul]
    apply Prod.ext
    · change (graphRestrictions k p F).1 * _ * _ = 0
      rw [fst_graph]
      simp [F]
    · change _ * (graphRestrictions k p G).2 * _ = 0
      have hg : (graphRestrictions k p G).2 = 0 := by
        change aevalAeval (X^p) (X : k[X]) (X^p - C X) = 0
        simp
      simp [hg]
/-- A pair of polynomials comes from the plane model exactly when their
values agree on the intersection with coordinate algebra k[X]/(X^(p²)−X). -/
theorem mem_graphRestrictions_range (z : k[X] × k[X]) :
    z ∈ (graphRestrictions k p).range ↔ (X - X^(p*p)) ∣ z.2 - z.1.comp (X^p) := by
  let F : k[X][X] := X - C (X^p)
  let D : k[X] := X - X^(p*p)
  have hF : graphRestrictions k p F = (0, D) := by
    apply Prod.ext
    · rw [fst_graph]; simp [F]
    · change aevalAeval (X^p) (X : k[X]) F = D
      simp [F, D, pow_mul]
  have hC (w : k[X]) : graphRestrictions k p (C w) = (w, w.comp (X^p)) := by
    apply Prod.ext
    · rw [fst_graph, eval_C]
    · change aevalAeval (X^p) (X : k[X]) (C w) = w.comp (X^p)
      rw [aevalAeval_C]
      rfl
  have hY (w : k[X]) : (graphRestrictions k p (w.map (C : k →+* k[X]))).2 = w := by
    rw [sq_graph, Bivariate.swap_map_C, eval_C]
  constructor
  · rintro ⟨w, rfl⟩
    let u := (graphRestrictions k p w).1
    have hw : F ∣ w - C u := dvd_iff_isRoot.mpr (by
      change (w - C u).eval (X^p) = 0
      rw [eval_sub, eval_C]; exact sub_eq_zero.mpr (fst_graph k p w).symm)
    obtain ⟨b, hb⟩ := hw
    use (graphRestrictions k p b).2
    have hh := congrArg (fun z => (graphRestrictions k p z).2) hb
    simp only [map_mul, map_sub, hC, hF] at hh
    exact hh
  · rintro ⟨w, hw⟩
    refine ⟨C z.1 + F * w.map C, ?_⟩
    change graphRestrictions k p (C z.1 + F * w.map C) = z
    rw [map_add, hC, map_mul, hF]
    apply Prod.ext
    · simp
    · change z.1.comp (X^p) + D * (graphRestrictions k p (w.map C)).2 = z.2
      rw [hY, ← hw]
      abel
/-- Each intermediate ring in the partial normalization has a gluing ideal
on the second affine line. It contains the equation of the full intersection. -/
theorem intermediate_graph_ring (W : Subring (k[X] × k[X]))
    (hW : (graphRestrictions k p).range.toSubring ≤ W) :
    ∃ I : Ideal k[X], X - X^(p*p) ∈ I ∧
      ∀ z : k[X] × k[X], z ∈ W ↔ z.2 - z.1.comp (X^p) ∈ I := by
  have mem (z : k[X] × k[X]) (hz : (X - X^(p*p)) ∣ z.2 - z.1.comp (X^p)) : z ∈ W :=
    hW ((mem_graphRestrictions_range k p z).mpr hz)
  have left (w : k[X]) : (w, w.comp (X^p)) ∈ W := mem _ (by simp)
  have right (w : k[X]) : ∃ u : k[X], (u, w) ∈ W := by
    have h : graphRestrictions k p (w.map (C : k →+* k[X])) ∈ W := hW ⟨_, rfl⟩
    have he : (graphRestrictions k p (w.map C)).2 = w := by rw [sq_graph, Bivariate.swap_map_C, eval_C]
    refine ⟨(graphRestrictions k p (w.map C)).1, ?_⟩
    exact (congrArg (Prod.mk (graphRestrictions k p (w.map C)).1) he) ▸ h
  let I : Ideal k[X] := {
    carrier := {v | (0, v) ∈ W}
    zero_mem' := W.zero_mem
    add_mem' {a b} ha hb := by
      have h := W.add_mem ha hb
      change (0 + 0, a + b) ∈ W at h
      simpa using h
    smul_mem' r v hv := by
      obtain ⟨u, hu⟩ := right r
      simpa using W.mul_mem hu hv }
  refine ⟨I, mem _ (by simp), fun z => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have H := W.sub_mem h (left z.1)
    change (z.1 - z.1, z.2 - z.1.comp (X^p)) ∈ W at H
    simpa [I] using H
  · have Hz : (0, z.2 - z.1.comp (X^p)) ∈ W := h
    have H := W.add_mem Hz (left z.1)
    simpa using H
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
