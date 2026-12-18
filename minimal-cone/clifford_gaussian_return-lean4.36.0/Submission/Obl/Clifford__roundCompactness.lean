import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordRound
import Submission.Obl.Clifford__roundCompactness.Operator
import Submission.Obl.Clifford__roundCompactness.Testing

/-! # Compactness for polynomial projections on the round sphere

Use smooth extraction to pass all fixed polynomial tests to the limit.
The two obstruction tests have the same limit after dividing the
nonlinear equation by the amplitude. -/

open Filter
open Submission.Lib.CliffordRound Submission.Lib.CliffordRotations
open scoped Topology

namespace Submission.Obl.Clifford__roundCompactness

variable {k : ℕ} {Q : Operator k} {P : Patch Q} {a b : ℝ} {M : ℕ → ℝ}

theorem solveFixed (P : Patch Q) (hQ : Regular Q) (ha : 0 < a)
    (ha' : a ≤ P.radius) (hb : |b| ≤ a)
    (h : ∀ᶠ n in atTop, ∃ u : Fn k, Projected Q a b n u ∧ Energy M u) :
    ∃ u : Fn k, UnitBall u ∧ ∀ p ∈ shell k, applyOp Q (a*b) (a • u) p = 0 := by
  obtain ⟨n,hn,ht⟩ := extraction_of_frequently_atTop h.frequently
  choose U hU he using ht
  obtain ⟨s,u,hs,hu,hl⟩ := extractWords (fun i => (hU i).1.1) he
  have hub := hl.unit hu (fun i => (hU _).1)
  have hin := inPatch ha ha' hb hub
  have hm := scaledFixedLimit hin hl
  have hv := hm.vanish (hin.scaled hu)
    (Eventually.of_forall fun i =>
      (inPatch ha ha' hb (hU (s i)).1).scaled (hU _).1.1)
    (hn.comp hs).tendsto_atTop
    (Eventually.of_forall fun i =>
      orthogonal_scale (c := a⁻¹) (hU (s i)).2.2 (normalized hQ ha b _))
  refine ⟨u,hub,fun p hp => (mul_eq_zero_iff_left (inv_ne_zero ha.ne')).mp ?_⟩
  exact (normalized hQ ha b u p hp).symm.trans (hv p hp)

theorem atOrigin (P : Patch Q) {u v : Fn k} (hu : Smooth u) (hv : Smooth v)
    (p : Pt k) (hp : p ∈ shell k) :
    linear Q 0 0 v p = tangent Q 0 0 u v p := by
  simpa only [tangent, zero_mul, zero_smul] using
    linear_eq hu hv 0 0 hp (zeroPatch P u p hp)

/-- At each index choose the test that is available. Both choices
converge to the same linearization at zero. -/
theorem kernelLimit (P : Patch Q) (hQ : Regular Q) {A B : ℕ → ℝ} {n : ℕ → ℕ}
    {U V : ℕ → Fn k} {u v : Fn k}
    (ha : Tendsto A atTop (𝓝[>] (0 : ℝ))) (hn : Tendsto n atTop atTop)
    (hb : ∀ i, |B i| ≤ A i)
    (hp : ∀ i, Projected Q (A i) (B i) (n i) (U i))
    (ht : ∀ i, Test Q (A i) (B i) (n i) (U i) (V i))
    (hu : Smooth u) (hv : Smooth v) (hU : WordLimit U u) (hV : WordLimit V v) :
    ∀ p ∈ shell k, linear Q 0 0 v p = 0 := by
  classical
  have ha0 := ha.mono_right nhdsWithin_le_nhds
  have hb0 : Tendsto B atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero B).mpr (squeeze_zero (fun _ => abs_nonneg _) hb ha0)
  let F (i : ℕ) := if V i = U i then scaled Q (A i) (B i) (V i)
    else tangent Q (A i) (B i) (U i) (V i)
  have hm : Moving F (linear Q 0 0 v) := by
    intro s hs p h x hx hx'
    have h₁ := scaledZeroLimit P hV ha hb0 s hs p h x hx hx'
    have h₂ := tangentLimit (zeroPatch P u) hU hV ha0 hb0 s hs p h x hx hx'
    rw [← atOrigin P hv hv p h] at h₁
    rw [← atOrigin P hu hv p h] at h₂
    simp only [F, ite_apply]
    exact h₁.if' h₂
  have hc : ContinuousOn (linear Q 0 0 v) (shell k) :=
    ((zeroPatch P u).tangent hu hv).congr (fun _ h => atOrigin P hu hv _ h)
  have hgood : ∀ᶠ i in atTop, ContinuousOn (F i) (shell k) ∧ Orthogonal (n i) (F i) := by
    filter_upwards [ha.eventually self_mem_nhdsWithin, ha0.eventually (gt_mem_nhds P.pos)]
      with i hi hi'
    have hi0 : 0 < A i := hi
    have hin := inPatch hi0 hi'.le (hb i) (hp i).1
    have hUi := (hp i).1.1
    have hVi := (ht i).1.1.1
    unfold F
    split
    next he =>
      rw [he]
      exact ⟨hin.scaled hUi, orthogonal_scale (c := (A i)⁻¹) (hp i).2.2
        (normalized hQ hi0 (B i) _)⟩
    next he =>
      refine ⟨hin.tangent hUi hVi, orthogonal_scale (c := 1) ((ht i).2.2.resolve_left he) ?_⟩
      intro p h
      rw [one_mul, linear_eq hUi hVi _ _ h (hin p h)]
      rfl
  exact hm.vanish hc (hgood.mono fun _ hi => hi.1) hn (hgood.mono fun _ hi => hi.2)

end Submission.Obl.Clifford__roundCompactness

open Submission.Obl.Clifford__roundCompactness

theorem Submission.Clifford.roundCompactness : ∀ k : ℕ, 2 ≤ k → ∀ Q : Submission.Lib.CliffordRound.Operator k, Submission.Lib.CliffordRound.Regular Q → (∀ᶠ a in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ b : ℝ, |b| ≤ a → ∀ M : ℕ → ℝ, (∀ᶠ n in Filter.atTop, ∃ u : Submission.Lib.CliffordRound.Fn k, Submission.Lib.CliffordRound.Projected Q a b n u ∧ Submission.Lib.CliffordRound.Energy M u) → ∃ u : Submission.Lib.CliffordRound.Fn k, Submission.Lib.CliffordRound.UnitBall u ∧ ∀ p ∈ Submission.Lib.CliffordRound.shell k, Submission.Lib.CliffordRound.applyOp Q (a*b) (a • u) p = 0) ∧ (∀ (M : ℕ → ℝ) (a b : ℕ → ℝ) (n : ℕ → ℕ) (u v : ℕ → Submission.Lib.CliffordRound.Fn k), Filter.Tendsto a Filter.atTop (nhdsWithin (0 : ℝ) (Set.Ioi 0)) → Filter.Tendsto n Filter.atTop Filter.atTop → (∀ i : ℕ, |b i| ≤ a i ∧ Submission.Lib.CliffordRound.Projected Q (a i) (b i) (n i) (u i) ∧ Submission.Lib.CliffordRound.Test Q (a i) (b i) (n i) (u i) (v i) ∧ Submission.Lib.CliffordRound.Energy M (u i) ∧ Submission.Lib.CliffordRound.Energy M (v i)) → ∃ v' : Submission.Lib.CliffordRound.Fn k, Submission.Lib.CliffordRound.Edge v' ∧ ∀ p ∈ Submission.Lib.CliffordRound.shell k, Submission.Lib.CliffordRound.linear Q 0 0 v' p = 0) := by
  intro k _ Q hQ
  obtain ⟨P⟩ := patch_exists hQ
  constructor
  · filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds P.pos).filter_mono
      nhdsWithin_le_nhds] with a ha ha'
    exact fun b hb M h => solveFixed P hQ ha ha'.le hb h
  · intro M a b n u v ha hn h
    obtain ⟨s,f,hs,hf,hu⟩ := extractWords (u := u) (M := M)
      (fun i => (h i).2.1.1.1) (fun i => (h i).2.2.2.1)
    obtain ⟨t,g,ht,hg,hv⟩ := extractWords (u := v ∘ s) (M := M)
      (fun i => (h _).2.2.1.1.1.1) (fun i => (h _).2.2.2.2)
    have hu' : WordLimit (u ∘ s ∘ t) f :=
      fun I r hr => hu I (t ∘ r) (ht.tendsto_atTop.comp hr)
    have hst := (hs.comp ht).tendsto_atTop
    exact ⟨g,hv.edge hg (fun i => (h _).2.2.1.1), kernelLimit P hQ
      (ha.comp hst) (hn.comp hst) (fun i => (h _).1) (fun i => (h _).2.1)
      (fun i => (h _).2.2.1) hf hg hu' hv⟩
