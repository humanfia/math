import Submission.P2M.Context_1d58e2eaa8364a7caac397a1b8257f41
import Submission.Theorems.Thm_Geometry_Equichordal_strongBoundaryGerm_eventually_mem_fibre
import Mathlib.Tactic
                                                                                
                     

open Geometry.Equichordal LeanEval.Geometry.Equichordal Topology Filter Metric Set

theorem _root_.P2M_Sol_d8645d5c7ce34c928fa39ccb4ac18cde.solution (D : FixedLineHornData) (R : HornRetraction D)
    (C : Set Plane) (p : C) (x : ℂ) (T : C → C)
    (hgerm : StrongBoundaryGermAt D R C p.1 x)
    (hagrees : ∀ q : C, complexifyPoint q.1 ∈ R.horn →
      D.T (complexifyPoint q.1) = complexifyPoint (T q).1) :
    ∀ᶠ q : C in 𝓝 p,
      Tendsto (fun n : ℕ ↦ (T^[n]) q) atTop (𝓝 p) := by
  have hcoordinate : complexifyPoint p.1 = (x, 0) := by
    obtain ⟨ε, hε, γ, Γ, _, hγ, _, hΓ, _, hreal, _, _⟩ := hgerm
    have h := hreal 0 (by simpa using hε)
    simpa only [Complex.ofReal_zero, hγ, hΓ] using h.symm
  have hwithin : Tendsto (Subtype.val : C → Plane) (𝓝 p) (𝓝[C] p.1) := by
    exact tendsto_nhdsWithin_iff.mpr
      ⟨continuous_subtype_val.continuousAt, Eventually.of_forall fun q ↦ q.2⟩
  have hfibre := hwithin.eventually
    (strongBoundaryGerm_eventually_mem_fibre D R C p.1 x hgerm)
  have hrealify : Continuous realifyPoint := by
    unfold realifyPoint
    fun_prop
  have hrealify_complexify : ∀ q : Plane, realifyPoint (complexifyPoint q) = q := by
    intro q
    ext i
    fin_cases i <;> simp [realifyPoint, complexifyPoint]
  filter_upwards [hfibre] with q hq
  have hiterHorn : ∀ n : ℕ,
      (D.T^[n]) (complexifyPoint q.1) ∈ R.horn :=
    fun n ↦ R.forward.iterate n hq.1
  have horbit : ∀ n : ℕ,
      (D.T^[n]) (complexifyPoint q.1) = complexifyPoint ((T^[n]) q).1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        exact hagrees ((T^[n]) q) (by simpa only [← ih] using hiterHorn n)
  have hcomplex := R.iterate_limit (complexifyPoint q.1) hq.1
  rw [hq.2, ← hcoordinate] at hcomplex
  have hreal := hrealify.continuousAt.tendsto.comp hcomplex
  rw [hrealify_complexify] at hreal
  rw [tendsto_subtype_rng]
  refine hreal.congr' (Eventually.of_forall fun n ↦ ?_)
  change realifyPoint ((D.T^[n]) (complexifyPoint q.1)) = ((T^[n]) q).1
  rw [horbit n, hrealify_complexify]

