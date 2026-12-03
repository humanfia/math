-- Adapted from this LOT tree, o015, session x0043, commit d206a4e,
-- Submission/Obl/hs304_newman_no_small_finite/OneDimension.lean.
import Mathlib

open Set Function Topology Metric

namespace Submission.Obl.hs304_newman_small_prime_orbits

theorem fixed_of_strictMonoOn_periodic_orbit {α : Type*} [LinearOrder α]
    (f : α → α) (S : Set α) (hf : StrictMonoOn f S) (x : α) (q : ℕ)
    (hq : 0 < q) (hperiod : f^[q] x = x) (horbit : ∀ i : ℕ, f^[i] x ∈ S) :
    f x = x := by
  rcases lt_trichotomy x (f x) with h | h | h
  · have hinc : ∀ i : ℕ, f^[i] x < f^[i+1] x := by
      intro i
      induction i with
      | zero => exact h
      | succ i ih =>
        simpa only [iterate_succ_apply'] using hf (horbit i) (horbit (i+1)) ih
    have hmono : StrictMono (fun i : ℕ => f^[i] x) := strictMono_nat_of_lt_succ hinc
    have hh := hmono hq
    simp only [hperiod, iterate_zero, id_eq, lt_self_iff_false] at hh
  · exact h.symm
  · have hdec : ∀ i : ℕ, f^[i+1] x < f^[i] x := by
      intro i
      induction i with
      | zero => exact h
      | succ i ih =>
        simpa only [iterate_succ_apply'] using hf (horbit (i+1)) (horbit i) ih
    have hanti : StrictAnti (fun i : ℕ => f^[i] x) := strictAnti_nat_of_succ_lt hdec
    have hh := hanti hq
    simp only [hperiod, iterate_zero, id_eq, lt_self_iff_false] at hh

/-- The small-orbit theorem on the real line follows from order monotonicity. -/
theorem real_small_periodic_orbits
    (A : Set ℝ) (hball : closedBall (0 : ℝ) 1 ⊆ A)
    (g : A ≃ₜ A) (q : ℕ) (hq : 0 < q) (hperiod : (g : A → A)^[q] = id)
    (hclose : ∀ x : A, x.val ∈ closedBall 0 1 → ∀ i : ℕ,
      dist ((g : A → A)^[i] x).val x.val < 1/8) :
    ∃ U : Set A, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, g x = x := by
  classical
  let f : ℝ → ℝ := fun t => if ht : t ∈ A then (g ⟨t, ht⟩).val else t
  have hf (x : A) : f x.val = (g x).val := by simp [f, x.property]
  have hsem : Semiconj (Subtype.val : A → ℝ) g f := fun x => (hf x).symm
  have hI : Icc (-1 : ℝ) 1 ⊆ A := by
    intro x hx
    apply hball
    simpa [Metric.mem_closedBall, Real.dist_eq, abs_le] using hx
  have hcont : ContinuousOn f A := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : A.domRestrict f = fun x : A => (g x).val := funext hf
    rw [heq]
    exact continuous_subtype_val.comp g.continuous
  have hinj : InjOn f A := by
    intro x hx y hy hxy
    have he : g ⟨x, hx⟩ = g ⟨y, hy⟩ := Subtype.ext ((hf ⟨x, hx⟩).symm.trans (hxy.trans (hf ⟨y, hy⟩)))
    exact congrArg Subtype.val (g.injective he)
  have hm : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hp : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hmclose : dist (f (-1)) (-1) < 1/8 := by
    simpa only [iterate_one, ← hf] using hclose ⟨-1, hI hm⟩ (by norm_num) 1
  have hpclose : dist (f 1) 1 < 1/8 := by
    simpa only [iterate_one, ← hf] using hclose ⟨1, hI hp⟩ (by norm_num) 1
  have horder : f (-1) ≤ f 1 := by
    rw [Real.dist_eq, abs_lt] at hmclose hpclose
    linarith
  have hmono : StrictMonoOn f (Icc (-1 : ℝ) 1) :=
    ContinuousOn.strictMonoOn_of_injOn_Icc (by norm_num) horder
      (hcont.mono hI) (hinj.mono hI)
  have hzero : (0 : ℝ) ∈ A := hball (by norm_num)
  refine ⟨Subtype.val ⁻¹' ball (0 : ℝ) (1/2),
    isOpen_ball.preimage continuous_subtype_val, ⟨⟨0, hzero⟩, by norm_num⟩, ?_⟩
  intro x hx
  have hxsmall : dist x.val 0 < (1/2 : ℝ) := hx
  have hxball : x.val ∈ closedBall 0 1 := by
    rw [Metric.mem_closedBall]
    linarith
  have horbit : ∀ i : ℕ, f^[i] x.val ∈ Icc (-1 : ℝ) 1 := by
    intro i
    have hdist := hclose x hxball i
    have htri := dist_triangle (((g : A → A)^[i] x).val) x.val 0
    have hb : ((g : A → A)^[i] x).val ∈ closedBall (0 : ℝ) 1 := by
      rw [Metric.mem_closedBall]
      linarith
    have he := hsem.iterate_right i x
    rw [← he]
    simpa [Metric.mem_closedBall, Real.dist_eq, abs_le] using hb
  have hper : f^[q] x.val = x.val := by
    rw [← hsem.iterate_right q x, hperiod]
    rfl
  apply Subtype.ext
  rw [← hf]
  exact fixed_of_strictMonoOn_periodic_orbit f _ hmono x.val q hq hper horbit

/-- Transfer the order-theoretic estimate across a real linear isometry. -/
theorem small_orbits_of_isometry_to_real
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ₗᵢ[ℝ] ℝ) (A : Set E) (hball : closedBall (0 : E) 1 ⊆ A)
    (g : A ≃ₜ A) (q : ℕ) (hq : 0 < q) (hperiod : (g : A → A)^[q] = id)
    (hclose : ∀ x : A, x.val ∈ closedBall 0 1 → ∀ i : ℕ,
      dist ((g : A → A)^[i] x).val x.val < 1/8) :
    ∃ U : Set A, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, g x = x := by
  let B := e '' A
  let c : A ≃ₜ B := e.toHomeomorph.image A
  let gB : B ≃ₜ B := c.symm.trans (g.trans c)
  have hcg : Semiconj c g gB := by intro x; simp [gB]
  have hBball : closedBall (0 : ℝ) 1 ⊆ B := by
    intro y hy
    refine ⟨e.symm y, hball ?_, e.apply_symm_apply y⟩
    simpa only [Metric.mem_closedBall, ← e.symm.map_zero, e.symm.dist_map] using hy
  have hBperiod : (gB : B → B)^[q] = id := by
    funext y
    obtain ⟨x, rfl⟩ := c.surjective y
    rw [← hcg.iterate_right q x, hperiod]
    rfl
  have hBclose : ∀ x : B, x.val ∈ closedBall 0 1 → ∀ i : ℕ,
      dist ((gB : B → B)^[i] x).val x.val < 1/8 := by
    intro x hx i
    have hx' : (c.symm x).val ∈ closedBall (0 : E) 1 := by
      change e.symm x.val ∈ closedBall (0 : E) 1
      simpa only [Metric.mem_closedBall, ← e.symm.map_zero, e.symm.dist_map] using hx
    have hit := congrArg Subtype.val (hcg.iterate_right i (c.symm x))
    rw [c.apply_symm_apply] at hit
    calc
      dist ((gB : B → B)^[i] x).val x.val =
          dist (e (((g : A → A)^[i] (c.symm x)).val)) (e ((c.symm x).val)) := by
            rw [← hit]
            change dist _ x.val = dist _ (e (e.symm x.val))
            rw [e.apply_symm_apply]
            rfl
      _ = dist (((g : A → A)^[i] (c.symm x)).val) (c.symm x).val := e.dist_map _ _
      _ < 1/8 := hclose (c.symm x) hx' i
  obtain ⟨U, hU, hUne, hfix⟩ := real_small_periodic_orbits B hBball gB q hq hBperiod hBclose
  refine ⟨c.symm '' U, c.symm.isOpenMap _ hU, hUne.image c.symm, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  apply c.injective
  rw [hcg, c.apply_symm_apply, hfix x hx]

/-- The quantitative Newman estimate in dimension one, with epsilon = 1/8. -/
theorem small_prime_orbits_one :
    ∃ ε : ℝ, 0 < ε ∧
    ∀ (A : Set (EuclideanSpace ℝ (Fin 1))), IsOpen A → closedBall 0 1 ⊆ A →
    ∀ (g : A ≃ₜ A) (q : ℕ), q.Prime → (g : A → A)^[q] = id →
    (∀ x : A, x.val ∈ closedBall 0 1 → ∀ i : ℕ,
      dist ((g : A → A)^[i] x).val x.val < ε) →
    ∃ U : Set A, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, g x = x := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
    { toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv
      norm_map' := by
        intro x
        simp [PiLp.equivOfUnique_apply, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs] }
  refine ⟨1/8, by norm_num, ?_⟩
  intro A _ hball g q hq hperiod hclose
  exact small_orbits_of_isometry_to_real e A hball g q hq.pos hperiod hclose

end Submission.Obl.hs304_newman_small_prime_orbits
