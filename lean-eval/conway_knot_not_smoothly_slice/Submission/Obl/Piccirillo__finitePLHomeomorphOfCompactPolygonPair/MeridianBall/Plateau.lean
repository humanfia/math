-- Adapted from this LOT tree, o156 (x0398, x0441), d1a9055, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/Plateau.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.PlanarLevels

open Set Function Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall

noncomputable section

/-- Clip a height to a positive constant on an inner compact set. Only its
values between the two rims need affine formulas. Every smaller value in the
outer triangle agrees with the input height and misses the inner set. -/
theorem plateau_height (p : AffineBasis (Fin 3) ℝ Plane) {C : Set Plane} (cc : IsCompact C)
    (inside : C ⊆ interior (triangle p)) (g : Plane → ℝ) (cg : Continuous g)
    (rim : ∀ x ∈ frontier (triangle p), g x = 0)
    (pos : ∀ x ∈ frontier C, 0 < g x)
    (F : Finset (Plane →ᵃ[ℝ] ℝ)) (hf : ∀ x ∈ triangle p \ interior C, ∃ A ∈ F, g x = A x) :
    ∃ (a : ℝ) (f : Plane → ℝ), a ∈ Ioc 0 (1/4 : ℝ) ∧ Continuous f ∧ Formulas f ∧
      (∀ x, f x ≤ 1) ∧ (∀ x ∉ interior (triangle p), f x = 0) ∧
      ∀ x ∈ triangle p, f x < a → x ∉ C ∧ f x = g x := by
  classical
  let T := triangle p
  have ha : ∃ a ∈ Ioc (0:ℝ) (1/4), ∀ x ∈ frontier C, a ≤ g x := by
    by_cases hn : (frontier C).Nonempty
    · obtain ⟨y,hy,hm⟩ := (cc.of_isClosed_subset isClosed_frontier cc.isClosed.frontier_subset).exists_isMinOn hn cg.continuousOn
      exact ⟨min (1/4) (g y),⟨lt_min (by norm_num) (pos y hy),min_le_left ..⟩,
        fun x hx => (min_le_right ..).trans (hm hx)⟩
    · exact ⟨1/4,⟨by norm_num,le_rfl⟩,fun x hx => (hn ⟨x,hx⟩).elim⟩
  obtain ⟨a,ab,af⟩ := ha
  let f (x : Plane) := if x ∈ C then a else if x ∈ T then min a (g x) else 0
  have atC {x} (hc : x ∈ C) : f x = a := ite_eq_left hc
  have band {x} (hx : x ∈ T \ interior C) : f x = min a (g x) := by
    by_cases hc : x ∈ C
    · exact (atC hc).trans (min_eq_left (af x ⟨subset_closure hc,hx.2⟩)).symm
    · simp [f,hc,hx.1]
  have outer (x) (hx : x ∉ interior T) : f x = 0 := by
    have hc : x ∉ C := fun h => hx (inside h)
    by_cases h : x ∈ T
    · rw [band ⟨h,fun hi => hc (interior_subset hi)⟩,rim x ⟨subset_closure h,hx⟩,min_eq_right ab.1.le]
    · simp [f,hc,h]
  have c : Continuous f := by
    have c₀ : ContinuousOn f C := continuousOn_const.congr (fun _ h => atC h)
    have c₁ : ContinuousOn f (T \ interior C) := (continuous_const.min cg).continuousOn.congr (fun _ hx => band hx)
    have c₂ : ContinuousOn f (interior T)ᶜ := continuousOn_const.congr outer
    have cl₁ : IsClosed (T \ interior C) := (compact_triangle p).isClosed.sdiff isOpen_interior
    have c₃ := (c₀.union_of_isClosed c₁ cc.isClosed cl₁).union_of_isClosed c₂
      (cc.isClosed.union cl₁) isOpen_interior.isClosed_compl
    apply continuousOn_univ.mp (c₃.mono ?_)
    intro x _
    by_cases hi : x ∈ interior T
    · by_cases hc : x ∈ C
      · exact Or.inl (Or.inl hc)
      · exact Or.inl (Or.inr ⟨interior_subset hi,fun h => hc (interior_subset h)⟩)
    · exact Or.inr hi
  let A := insert (AffineMap.const ℝ Plane a) (insert (AffineMap.const ℝ Plane 0) F)
  have zero (x : Plane) (he : f x = 0) : ∃ L ∈ A, f x = L x :=
    ⟨AffineMap.const ℝ Plane 0,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),he⟩
  have top (x : Plane) (he : f x = a) : ∃ L ∈ A, f x = L x :=
    ⟨AffineMap.const ℝ Plane a,Finset.mem_insert_self ..,he⟩
  refine ⟨a,f,ab,c,⟨A,fun x => ?_⟩,fun x => ?_,outer,fun x hx h => ?_⟩
  · by_cases hc : x ∈ C
    · exact top x (atC hc)
    by_cases ht : x ∈ T
    · have hx : x ∈ T \ interior C := ⟨ht,fun hi => hc (interior_subset hi)⟩
      rcases min_choice a (g x) with he|he
      · exact top x ((band hx).trans he)
      · obtain ⟨L,hL,eq⟩ := hf x hx
        exact ⟨L,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hL),((band hx).trans he).trans eq⟩
    · exact zero x (outer x (fun hi => ht (interior_subset hi)))
  · have a1 : a ≤ 1 := ab.2.trans (by norm_num)
    dsimp [f]
    split_ifs <;> first | exact a1 | exact (min_le_left ..).trans a1 | norm_num
  · have hc : x ∉ C := fun m => h.ne (atC m)
    have eq := band ⟨hx,fun hi => hc (interior_subset hi)⟩
    exact ⟨hc,eq.trans ((min_choice a (g x)).resolve_left (fun he => h.ne (eq.trans he)))⟩

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall
