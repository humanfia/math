import Mathlib

/-! # Stationary values of a real analytic map

At a stationary point, either all Taylor coefficients of positive order vanish, or
some vanishing jet has a nonstationary scalar component. Its level hypersurface
reduces the dimension. Second countability patches these local arguments.
-/

noncomputable section
namespace Submission.Obl.Weinstein__parametricIrreducibleTransversality

open Set Function Filter TopologicalSpace
open scoped Topology ContDiff

universe u

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem locally_constant_of_flat_analytic {f : E → F} {x : E}
    (hf : AnalyticAt ℝ f x) (h : ∀ n : ℕ, n ≠ 0 → iteratedFDeriv ℝ n f x = 0) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  obtain ⟨p, r, hp⟩ := hf
  filter_upwards [Metric.eball_mem_nhds x hp.r_pos] with y hy
  have hz (n : ℕ) (hn : n ≠ 0) : (p n) (fun _ => y-x) = 0 := by
    have e := hp.iteratedFDeriv_eq_sum_of_completeSpace (n := n) (fun _ => y-x)
    rw [h n hn] at e
    have en : n.factorial • (p n) (fun _ => y-x) = 0 := by simpa [Fintype.card_perm] using e.symm
    rw [← Nat.cast_smul_eq_nsmul ℝ] at en
    exact (smul_eq_zero.mp en).resolve_left (by positivity)
  exact ((hp.hasSum_sub hy).unique (hasSum_single (f := fun n => (p n) (fun _ => y-x)) 0 hz)).trans
    (hp.coeff_zero _)

/-- A countable subcover lets us count the values on a set in its relative topology. -/
theorem countable_image_of_locally_countable {X Y : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] {s : Set X} {f : X → Y}
    (h : ∀ x ∈ s, ∃ b : Set Y, b.Countable ∧ ∀ᶠ y in 𝓝[s] x, f y ∈ b) :
    (f '' s).Countable := by
  classical
  choose! b hb hn using h
  obtain ⟨t, ht, htc, hcov⟩ := countable_cover_nhdsWithin (f := fun x => f ⁻¹' b x) hn
  refine (htc.biUnion (fun x hx => hb x (ht hx))).mono ?_
  rintro _ ⟨x,hx,rfl⟩
  rcases mem_iUnion₂.mp (hcov hx) with ⟨z,hz,hxz⟩
  exact mem_iUnion₂.mpr ⟨z,hz,hxz⟩

/-- An analytic submersion at a point gives an analytic parametrization of its level set
on a neighborhood of that point. The parameter runs over the kernel of the derivative. -/
theorem analytic_level_chart [CompleteSpace E] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] {g : E → G} {x : E}
    (hg : ContDiffAt ℝ ω g x) (hs : (fderiv ℝ g x).range = ⊤)
    (hc : (fderiv ℝ g x).ker.ClosedComplemented) :
    ∃ (ψ : (fderiv ℝ g x).ker → E) (p : E → (fderiv ℝ g x).ker),
      ContDiffAt ℝ ω ψ 0 ∧ Continuous p ∧ p x = 0 ∧ ψ 0 = x ∧
      (∀ᶠ y in 𝓝 x, g y = g x → ψ (p y) = y) ∧
      (∀ᶠ v in 𝓝 0, g (ψ v) = g x) := by
  let L := fderiv ℝ g x
  let D := hg.hasStrictFDerivAt_fderiv (by simp)
  let H := D.implicitFunctionDataOfComplemented g L hs hc
  let ψ := D.implicitFunctionOfComplemented g L hs hc (g x)
  let p (y : E) := hc.choose (y-x)
  have hp : Continuous p := hc.choose.continuous.comp (continuous_id.sub continuous_const)
  have hp₀ : p x = 0 := by simp [p]
  have hfull : ContDiffAt ℝ ω H.implicitFunction.uncurry (g x, 0) := by
    have e : H.prodFun H.pt = (g x, 0) := by
      change (g x, hc.choose (x-x)) = _
      simp
    rw [← e]
    apply H.contDiffAt_implicitFunction hg _ (by simp)
    exact hc.choose.contDiff.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const)
  have hpair : ContDiffAt ℝ ω (fun v : L.ker => (g x, v)) 0 :=
    contDiffAt_const.prodMk contDiffAt_id
  refine ⟨ψ, p, hfull.comp 0 hpair, hp, hp₀, D.implicitFunctionOfComplemented_apply_image hs hc, ?_, ?_⟩
  · filter_upwards [D.eq_implicitFunctionOfComplemented hs hc] with y hy he
    rwa [D.implicitToOpenPartialHomeomorphOfComplemented_apply hs hc, he] at hy
  · exact hpair.continuousAt.tendsto.eventually (D.map_implicitFunctionOfComplemented_eq hs hc)

omit [CompleteSpace F] in
/-- Choose a scalar component of the jet of order n with nonzero derivative. -/
private theorem regular_jet_component {f : E → F} {x : E} {n : ℕ}
    (hf : ContDiffAt ℝ ω f x) (hn : iteratedFDeriv ℝ (n+1) f x ≠ 0) :
    ∃ g : E → ℝ, ContDiffAt ℝ ω g x ∧ fderiv ℝ g x ≠ 0 ∧
      ∀ y, iteratedFDeriv ℝ n f y = 0 → g y = 0 := by
  obtain ⟨v, hv⟩ : ∃ v : Fin (n+1) → E, iteratedFDeriv ℝ (n+1) f x v ≠ 0 := by
    by_contra! h
    exact hn (ContinuousMultilinearMap.ext h)
  let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) F (Fin.tail v)
  obtain ⟨l, _, hl⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.mpr hv)
  let T := l.comp A
  let g := T ∘ iteratedFDeriv ℝ n f
  have hd : ContDiffAt ℝ ω (iteratedFDeriv ℝ n f) x := hf.iteratedFDeriv_right (by simp)
  refine ⟨g, T.contDiff.contDiffAt.comp x hd, ?_, fun y hy => by simp [g, hy]⟩
  intro he
  have dh := T.hasFDerivAt.comp x (hd.differentiableAt (by simp)).hasFDerivAt
  have hz := DFunLike.congr_fun (he.symm.trans dh.fderiv) (v 0)
  change 0 = l (iteratedFDeriv ℝ (n+1) f x v) at hz
  rw [hl] at hz
  exact (norm_ne_zero_iff.mpr hv) hz.symm

private theorem countable_stationary_aux (d : ℕ) :
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X],
    Module.finrank ℝ X = d → ∀ (f : X → F) (s : Set X),
    (∀ x ∈ s, ContDiffAt ℝ ω f x ∧ fderiv ℝ f x = 0) → (f '' s).Countable := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro X _ _ _ hdim f s hs
    let flat := {x ∈ s | ∀ n : ℕ, n ≠ 0 → iteratedFDeriv ℝ n f x = 0}
    have hflat : (f '' flat).Countable := by
      apply countable_image_of_locally_countable
      intro x hx
      exact ⟨{f x}, countable_singleton _, eventually_nhdsWithin_of_eventually_nhds
        (locally_constant_of_flat_analytic (hs x hx.1).1.analyticAt hx.2)⟩
    let S (n : ℕ) := {x ∈ s | iteratedFDeriv ℝ n f x = 0 ∧ iteratedFDeriv ℝ (n+1) f x ≠ 0}
    have hS (n : ℕ) : (f '' S n).Countable := by
      apply countable_image_of_locally_countable
      intro x hx
      obtain ⟨g, hg, hne, hg0⟩ := regular_jet_component (hs x hx.1).1 hx.2.2
      let L := fderiv ℝ g x
      have hne' : L.toLinearMap ≠ 0 := fun h => hne (ContinuousLinearMap.coe_injective h)
      have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr (L.toLinearMap.surjective_or_eq_zero.resolve_right hne')
      have hlt : Module.finrank ℝ L.ker < d := hdim ▸ Submodule.finrank_lt (mt LinearMap.ker_eq_top.mp hne')
      let : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
      obtain ⟨ψ, p, hψ, hp, hp₀, _, hcov, _⟩ := analytic_level_chart hg hr
        (Submodule.ClosedComplemented.of_finiteDimensional _)
      let U := {z : L.ker | ψ z ∈ s ∧ ContDiffAt ℝ ω ψ z}
      have hU : ((f ∘ ψ) '' U).Countable := by
        apply ih _ hlt L.ker rfl _ U
        intro z hz
        have h := hs _ hz.1
        refine ⟨h.1.comp z hz.2, ?_⟩
        rw [fderiv_comp z (h.1.differentiableAt (by simp)) (hz.2.differentiableAt (by simp)), h.2]
        rfl
      refine ⟨_, hU, ?_⟩
      have ht : Tendsto p (𝓝 x) (𝓝 0) := hp₀ ▸ hp.continuousAt.tendsto
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hcov,
        eventually_nhdsWithin_of_eventually_nhds (ht.eventually (hψ.eventually (by simp))),
        self_mem_nhdsWithin] with y hcov' hy hys
      have hrep := hcov' ((hg0 y hys.2.1).trans (hg0 x hx.2.1).symm)
      exact ⟨p y, ⟨hrep.symm ▸ hys.1, hy⟩, congrArg f hrep⟩
    refine (hflat.union (countable_iUnion hS)).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    by_cases H : ∀ n : ℕ, n ≠ 0 → iteratedFDeriv ℝ n f x = 0
    · exact Or.inl ⟨x, ⟨hx, H⟩, rfl⟩
    · apply Or.inr
      by_contra h
      apply H
      intro n hn
      induction n with
      | zero => exact (hn rfl).elim
      | succ n ih =>
        cases n with
        | zero =>
          ext v
          simp [iteratedFDeriv_one_apply, (hs _ hx).2]
        | succ n =>
          by_contra hnext
          exact h (mem_iUnion.mpr ⟨n+1, x, ⟨hx, ih (Nat.succ_ne_zero _), hnext⟩, rfl⟩)

/-- A real analytic map from a finite-dimensional space has only countably many
values on its stationary set, even when the range is an infinite-dimensional Banach space. -/
theorem countable_stationary_values [FiniteDimensional ℝ E] {f : E → F} {s : Set E}
    (h : ∀ x ∈ s, ContDiffAt ℝ ω f x ∧ fderiv ℝ f x = 0) : (f '' s).Countable :=
  countable_stationary_aux _ E rfl f s h

end Submission.Obl.Weinstein__parametricIrreducibleTransversality
