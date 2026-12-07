import Submission.Obl.Piccirillo__leeRankUnusedStrand.BirthCircles

namespace Submission.Obl.Piccirillo__leeRankUnusedStrand.Birth

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank Module
open scoped Classical Matrix

noncomputable section

/-- Tensor a chain with the chosen basis label on the unused component. -/
private def tensorLabel {I J : Type*} (e : I × Bool ≃ J) (l : Bool) (v : I → ℚ) (j : J) : ℚ :=
  if (e.symm j).2 = l then v (e.symm j).1 else 0

private theorem sum_tensorLabel {I J : Type*} [Fintype I] [Fintype J]
    (e : I × Bool ≃ J) (l : Bool) (v : I → ℚ) (f : J → ℚ) :
    ∑ j, f j * tensorLabel e l v j = ∑ i, f (e (i,l)) * v i := by
  rw [← e.sum_comp (fun j => f j * tensorLabel e l v j), Fintype.sum_prod_type]
  cases l <;> simp [tensorLabel]

private def lastFactor (n : ℕ) (l o : Bool) : ℚ :=
  if l && (n + o.toNat) % 2 == 1 then -1 else 1

private theorem character_snoc {n : ℕ} (o : Bool) (f : Fin (n+1) → Bool) :
    character o f = lastFactor n (f (Fin.last n)) o * character o (fun i => f i.castSucc) := by
  delta character
  rw [Fin.prod_univ_castSucc, mul_comm]
  rfl

private theorem filteredRank_tensor {I J : Type} [Fintype I] [Fintype J]
    (e : I × Bool ≃ J) (n : ℕ) (u : Bool) (k : ℤ)
    (q : I → ℤ) (q' : J → ℤ) (A : Matrix Bool I ℚ) (B : Matrix Bool J ℚ)
    (Z : Submodule ℚ (I → ℚ)) (W : Submodule ℚ (J → ℚ))
    (hZ : ∀ v ∈ Z, tensorLabel e u v ∈ W)
    (hq : ∀ i, (if u then -q' (e (i,u)) else q' (e (i,u))) = (if u then -q i else q i) + 1)
    (hrows : ∀ i o, B o (e (i,u)) = lastFactor n u o * A o i) :
    filteredRank q A Z u k ≤ filteredRank q' B W u (k+1) := by
  let S := Z ⊓ (LinearMap.funLeft ℚ ℚ
    (Subtype.val : {i : I // (if u then -q i else q i) < k} → I)).ker
  let T := W ⊓ (LinearMap.funLeft ℚ ℚ
    (Subtype.val : {j : J // (if u then -q' j else q' j) < k+1} → J)).ker
  let F : (Bool → ℚ) →ₗ[ℚ] (Bool → ℚ) :=
    { toFun := fun v o => lastFactor n u o * v o
      map_add' := fun x y => by ext; simp [mul_add]
      map_smul' := fun r x => by ext; simp [mul_left_comm] }
  have hi : Function.Injective F := by
    intro x y h
    funext o
    have he : lastFactor n u o * x o = lastFactor n u o * y o := congrFun h o
    exact mul_left_cancel₀ (by simp [lastFactor]; split <;> norm_num) he
  have hmap : (S.map A.mulVecLin).map F ≤ T.map B.mulVecLin := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨tensorLabel e u v, ⟨hZ v hv.1, ?_⟩, ?_⟩
    · funext j
      obtain ⟨⟨i,l⟩,he⟩ := e.surjective j.val
      have hlow := j.property
      rw [← he] at hlow
      change tensorLabel e u v j.val = 0
      rw [← he]
      by_cases h : l = u
      · subst l
        rw [hq i] at hlow
        have hx := congrFun hv.2 ⟨i, by omega⟩
        exact (show tensorLabel e u v (e (i,u)) = v i by simp [tensorLabel]).trans hx
      · simp [tensorLabel, h]
    · funext o
      change (∑ j, B o j * tensorLabel e u v j) = lastFactor n u o * ∑ i, A o i * v i
      rw [sum_tensorLabel, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [hrows, mul_assoc])
  exact (Submodule.equivMapOfInjective F hi (S.map A.mulVecLin)).finrank_eq.le.trans
    (Submodule.finrank_mono hmap)

variable {d : Diagram} (hd : d.Valid) (j₀ : Crossing d)

local instance (d : Diagram) (i : ℤ) : Fintype (Basis d i) := Fintype.ofFinite _

private theorem cycle_eqs (u : Bool) (v : Chain d 0) :
    v ∈ cycles d u ↔
    ∀ z : Basis d (if u then -1 else 1),
      ∑ a : Basis d 0, (if u then coefficient z.val a.val else coefficient a.val z.val) * v a = 0 := by
  cases u <;> exact funext_iff

private theorem tensor_cycle (u : Bool) (v : Chain d 0) (hv : v ∈ cycles d u) :
    tensorLabel (basisEquiv hd j₀ 0) u v ∈ cycles (addCircle d) u := by
  rw [cycle_eqs] at hv ⊢
  intro z
  obtain ⟨⟨y,t⟩,rfl⟩ := (basisEquiv hd j₀ (if u then -1 else 1)).surjective z
  rw [sum_tensorLabel]
  change (∑ a : Basis d 0, (if u then
    coefficient (extendEnhancement hd j₀ y.val t) (extendEnhancement hd j₀ a.val u) else
    coefficient (extendEnhancement hd j₀ a.val u) (extendEnhancement hd j₀ y.val t)) * v a) = 0
  by_cases h : t = u
  · simpa only [h, coefficient_extend, ite_true] using hv y
  · simp [coefficient_extend, h, Ne.symm h]

private theorem rows_tensor (h : 0 < d.word.length) (a : Basis d 0) (u o : Bool) :
    orientationRows (addCircle d) h o (basisEquiv hd j₀ 0 (a,u)) =
      lastFactor d.strands u o * orientationRows d h o a := by
  let f : Fin (d.strands+1) → Bool := fun k => (extendEnhancement hd j₀ a.val u).2
    (circleOf (d := addCircle d) a.val.1 (⟨0,h⟩,k))
  have hlast : f (Fin.last d.strands) = u := extend_label_last hd j₀ a.val u ⟨0,h⟩
  have hold (i : Fin d.strands) : f i.castSucc = a.val.2 (circleOf a.val.1 (⟨0,h⟩,i)) :=
    extend_label_old hd j₀ a.val u (⟨0,h⟩,i)
  change (if a.val.1 = oriented d then character o f else 0) =
    lastFactor d.strands u o * (if a.val.1 = oriented d then _ else 0)
  by_cases hx : a.val.1 = oriented d
  · simp only [hx, ite_true, character_snoc o f, hlast, hold]
  · simp [hx]

include hd in
theorem rank_addCircle_nonempty (h : 0 < d.word.length) (u : Bool) (k : ℤ) :
    rank d u k ≤ rank (addCircle d) u (k + 1) := by
  let j₀ : Crossing d := ⟨0,h⟩
  delta rank
  rw [dite_eq_left h, dite_eq_left h]
  apply filteredRank_tensor (basisEquiv hd j₀ 0) d.strands
  · exact tensor_cycle hd j₀ u
  · intro i
    have hq := quantumDegree_extend hd j₀ i.val u
    cases u <;> simp_all [basisEquiv]
    omega
  · exact fun i o => rows_tensor hd j₀ h i u o

private def strandLabels (n : ℕ) : (Fin n → Bool) × Bool ≃ (Fin (n+1) → Bool) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => Bool))

include hd in
/-- Tensoring with 1 on ordinary chains and with the X-coordinate on dual
chains raises the signed filtration by one and preserves both evaluations up
to invertible scalars. This includes the crossingless diagram. -/
theorem rank_addCircle (u : Bool) (k : ℤ) :
    rank d u k ≤ rank (addCircle d) u (k + 1) := by
  by_cases h : 0 < d.word.length
  · exact rank_addCircle_nonempty hd h u k
  delta rank
  rw [dite_eq_right h, dite_eq_right h]
  apply filteredRank_tensor (strandLabels d.strands) d.strands
  · exact fun _ _ => trivial
  · intro i
    let q {n : ℕ} (a : Fin n → Bool) : ℤ := (n : ℤ) - 2 * Nat.card {j // a j = true}
    have hq : q (Fin.snoc (α := fun _ => Bool) i u) = q i + 1 - 2 * u.toNat := by
      dsimp only [q]
      rw [count_snoc]
      push_cast
      ring
    change (if u then -q (Fin.snoc (α := fun _ => Bool) i u) else q (Fin.snoc i u)) =
      (if u then -q i else q i) + 1
    rw [hq]
    cases u <;> simp
    omega
  · intro i o
    change character o (Fin.snoc (α := fun _ => Bool) i u) = _
    rw [character_snoc]
    simp

end

end Submission.Obl.Piccirillo__leeRankUnusedStrand.Birth
