import Submission.P2M.Context_fa830975788d48a49c24d48c84a01e13
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Dynamics.FixedPoints.Basic
                                         
                                         

open Filter Topology Set

theorem _root_.P2M_Sol_344eda8b5a114e6eae84af31ec677813.solution {X : Type*} [TopologicalSpace X]
    {C : Set X} (T S : C ≃ₜ C) (R : X → X)
    (hrel : ∀ y : C, ∀ hy : R y.1 ∈ C,
      (S ⟨R y.1, hy⟩).1 = R (T.symm y).1)
    {p : X} (hlocal : ∀ᶠ y in 𝓝[C] p, R y ∈ C)
    (x : C)
    (hx : Tendsto (fun n : ℕ => ((T^[n]) x).1) atTop (𝓝 p)) :
    R x.1 ∈ C := by
  have hwithin : Tendsto (fun n : ℕ => ((T^[n]) x).1) atTop (𝓝[C] p) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hx, Eventually.of_forall fun n => ((T^[n]) x).2⟩
  obtain ⟨n, hn⟩ := (hwithin.eventually hlocal).exists
  let y : C := (T^[n]) x
  let r : C := ⟨R y.1, hn⟩
  have horbit : ∀ k : ℕ, ((S^[k]) r).1 = R ((T.symm^[k]) y).1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      let z : C := (T.symm^[k]) y
      have hz : R z.1 ∈ C := by
        rw [← ih]
        exact ((S^[k]) r).2
      have hpoint : (S^[k]) r = ⟨R z.1, hz⟩ := Subtype.ext ih
      rw [hpoint]
      exact hrel z hz
  have hcancel : (T.symm^[n]) y = x :=
    (Function.LeftInverse.iterate T.symm_apply_apply n) x
  have hback : ((S^[n]) r).1 = R x.1 := by
    rw [horbit, hcancel]
  rw [← hback]
  exact ((S^[n]) r).2

