import Submission.Lib.PolygonMotion

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory Set

/-- A height separating a countable set of spatial points can be chosen in
any prescribed open set of linear heights. -/
theorem dense_separating_heights {V : Set R3} (hV : V.Countable) :
    Dense {h : R3 →L[ℝ] ℝ | InjOn h V} := by
  classical
  let : Countable V := hV.to_subtype
  let J := {u : V × V // u.1 ≠ u.2}
  let F := R3 →L[ℝ] ℝ
  let x (j : J) : R3 := j.val.1.val - j.val.2.val
  let K (j : J) : Submodule ℝ F := (ContinuousLinearMap.apply ℝ ℝ (x j)).ker
  have proper (j : J) : K j ≠ ⊤ := by
    have nx : x j ≠ 0 := sub_ne_zero.mpr (fun h => j.property (Subtype.ext h))
    obtain ⟨i,hi⟩ : ∃ i : Fin 3, x j i ≠ 0 := by
      by_contra! h
      exact nx (PiLp.ext h)
    intro h
    have hk : (EuclideanSpace.proj (𝕜 := ℝ) i) ∈ K j := h ▸ Submodule.mem_top
    exact hi hk
  have hdense (j : J) : Dense (K j : Set F)ᶜ := by
    rw [dense_iff_closure_eq, closure_compl,
      not_nonempty_iff_eq_empty.mp (fun h => proper j ((K j).eq_top_of_nonempty_interior' h)),
      compl_empty]
  have hopen (j : J) : IsOpen (K j : Set F)ᶜ :=
    (ContinuousLinearMap.apply ℝ ℝ (x j)).isClosed_ker.isOpen_compl
  apply (dense_iInter_of_isOpen hopen hdense).mono
  intro h good p hp q hq e
  by_contra hn
  let j : J := ⟨(⟨p,hp⟩,⟨q,hq⟩),fun u => hn (congrArg Subtype.val u)⟩
  apply Set.mem_iInter.mp good j
  change h (p-q) = 0
  simp [e]

theorem separating_heights_between {V : Set R3} (hV : V.Countable) {a b c : R3}
    {h : R3 →L[ℝ] ℝ} (lo : h a < h c) (hi : h c < h b) :
    ∃ k : R3 →L[ℝ] ℝ, k a < k c ∧ k c < k b ∧ InjOn k V := by
  let U := {k : R3 →L[ℝ] ℝ | k a < k c ∧ k c < k b}
  have ev (x : R3) : Continuous (fun k : R3 →L[ℝ] ℝ => k x) :=
    (ContinuousLinearMap.apply ℝ ℝ x).continuous
  have hopen : IsOpen U := (isOpen_lt (ev a) (ev c)).inter (isOpen_lt (ev c) (ev b))
  obtain ⟨k,hk,ok⟩ := (dense_separating_heights hV).exists_mem_open hopen ⟨h,lo,hi⟩
  exact ⟨k,ok.1,ok.2,hk⟩

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
