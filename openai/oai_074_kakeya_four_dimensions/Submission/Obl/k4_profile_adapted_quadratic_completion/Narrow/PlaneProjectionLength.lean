import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.PlaneSignChoice
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.GraphHeightDerivatives
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.SignGraphVariation

/-!
The actual projection of a bounded-complexity polynomial band intersection
has inverse-Jacobian length. A smooth bounded-sign selector is MANUFACTURED,
and its arbitrary hidden derivative cancels between the two height functions.
All constants precede every coefficient, band location, and derivative scale.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set MvPolynomial

noncomputable section

/-- Projection length for any actual planar sign region on which two
polynomial heights are bounded and their relative Jacobian is large.
No coefficient envelope, root simplicity, or gradient-transfer premise occurs. -/
theorem uniform_plane_projection_length (m d D : ℕ) :
    ∃ M : ℕ, 0 < M ∧
      ∀ (P : Fin m → MvPolynomial (Fin 3) ℝ) (B : Set (Fin m → SignType))
        (Q R : MvPolynomial (Fin 3) ℝ),
      (∀ i, (P i).totalDegree ≤ d) → Q.totalDegree ≤ D → R.totalDegree ≤ D →
      ∀ (eQ eR U V G : ℝ), 0 ≤ U → 0 ≤ V →
      (∀ x w : ℝ, planeSignRelation P B x w →
        |eval ![x, w, 0] Q| ≤ eQ ∧ |eval ![x, w, 0] R| ≤ eR ∧
        |eval ![x, w, 0] (pderiv 1 Q)| ≤ U ∧
        |eval ![x, w, 0] (pderiv 1 R)| ≤ V ∧
        G ≤ |eval ![x, w, 0] (relativePlaneJacobian Q R)|) →
      ENNReal.ofReal G * volume {x : ℝ | ∃ w, planeSignRelation P B x w} ≤
        ENNReal.ofReal U * ((M : ENNReal) * ENNReal.ofReal (2 * eR)) +
        ENNReal.ofReal V * ((M : ENNReal) * ENNReal.ofReal (2 * eQ)) := by
  obtain ⟨C, hC, hchoice⟩ := bounded_plane_sign_choice m d
  obtain ⟨M, hM, hlength⟩ := uniform_sign_graph_two_height_length C C D
  refine ⟨M, hM, ?_⟩
  intro P B Q R hP hQ hR eQ eR U V G hU hV hconditions
  obtain ⟨ψ, S, tests, signs, htests, hS, hsub, hnull, hψ, hsel, hgraph⟩ := hchoice P B hP
  have hdata (x : ℝ) (hx : x ∈ S) :
      |graphHeight Q ψ x| ≤ eQ ∧ |graphHeight R ψ x| ≤ eR ∧
      |graphPartial Q 1 ψ x| ≤ U ∧ |graphPartial R 1 ψ x| ≤ V ∧
      G ≤ |eval (fun i => graphPoint ψ x i) (relativePlaneJacobian Q R)| :=
    hconditions x (ψ x) (hsel x (hsub hx))
  have hlen : ENNReal.ofReal G * volume S ≤
      ENNReal.ofReal U * ((M : ENNReal) * ENNReal.ofReal (2 * eR)) +
      ENNReal.ofReal V * ((M : ENNReal) * ENNReal.ofReal (2 * eQ)) := by
    apply hlength tests signs _ ψ Q R htests hQ hR hgraph S hS.measurableSet hsub
      (fun x hx => contDiffAt_graphHeight Q ψ x (hψ x hx))
      (fun x hx => contDiffAt_graphHeight R ψ x (hψ x hx))
      eQ eR U V G hU hV
      (fun x hx => (hdata x hx).1) (fun x hx => (hdata x hx).2.1)
    intro x hx
    exact two_height_separation_of_relative_jacobian Q R ψ x
      ((hψ x hx).differentiableAt (by norm_num)) U V G
      (hdata x hx).2.2.1 (hdata x hx).2.2.2.1 (hdata x hx).2.2.2.2
  have hvol : volume {x : ℝ | ∃ w, planeSignRelation P B x w} ≤ volume S := by
    calc
      volume {x : ℝ | ∃ w, planeSignRelation P B x w} ≤
          volume (S ∪ ({x : ℝ | ∃ w, planeSignRelation P B x w} \ S)) := by
        apply measure_mono
        intro x hx
        by_cases h : x ∈ S
        · exact Or.inl h
        · exact Or.inr ⟨hx, h⟩
      _ ≤ volume S + volume ({x : ℝ | ∃ w, planeSignRelation P B x w} \ S) :=
        measure_union_le _ _
      _ = volume S := by rw [hnull, add_zero]
  exact (mul_le_mul_right hvol _).trans hlen

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
