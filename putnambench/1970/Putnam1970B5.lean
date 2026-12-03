import Mathlib

open Metric Set EuclideanGeometry Filter Topology

/--
Let $u_n$ denote the function $u_n(x) = -n$ if $x \leq -n$, $x$ if $-n < x \leq n$, and $n$ otherwise. Let $F$ be a function on the reals. Show that $F$ is continuous if and only if $u_n \circ F$ is continuous for all natural numbers $n$.
-/
theorem putnam_1970_b5
(ramp : ℤ → (ℝ → ℝ))
(ramp_def : ramp = fun (n : ℤ) => (fun (x : ℝ) => if x ≤ -n then (-n : ℝ) else (if -n < x ∧ x ≤ n then x else (n : ℝ))))
(F : ℝ → ℝ)
: Continuous F ↔ (∀ n : ℕ, Continuous ((ramp n) ∘ F)) :=
by
  have ramp_formula (n : ℕ) :
      ramp n = fun x : ℝ => max (-(n : ℝ)) (min x (n : ℝ)) := by
    funext x
    rw [ramp_def]
    simp only [Int.cast_natCast]
    by_cases hxleft : x ≤ -(n : ℝ)
    · have hxmin : min x (n : ℝ) = x := min_eq_left (by
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) by exact_mod_cast Nat.zero_le n])
      simp [hxleft, hxmin]
    · have hxgt : -(n : ℝ) < x := lt_of_not_ge hxleft
      by_cases hxright : x ≤ (n : ℝ)
      · have hmid : -(n : ℝ) < x ∧ x ≤ (n : ℝ) := ⟨hxgt, hxright⟩
        simp [hxleft, hmid, max_eq_right (le_of_lt hxgt)]
      · have hxnotmid : ¬ (-(n : ℝ) < x ∧ x ≤ (n : ℝ)) := by
          intro h
          exact hxright h.2
        have hxge : (n : ℝ) ≤ x := le_of_not_ge hxright
        have hxmin : min x (n : ℝ) = (n : ℝ) := min_eq_right hxge
        simp [hxleft, hxnotmid, hxmin]
  have ramp_continuous (n : ℕ) : Continuous (ramp n) := by
    rw [ramp_formula n]
    exact Continuous.max continuous_const (Continuous.min continuous_id continuous_const)
  have ramp_eq_of_bounds (n : ℕ) {x : ℝ}
      (hx : -(n : ℝ) < x ∧ x ≤ (n : ℝ)) : ramp n x = x := by
    rw [ramp_def]
    simp only [Int.cast_natCast]
    have hxleft : ¬ x ≤ -(n : ℝ) := not_le.mpr hx.1
    simp [hxleft, hx]
  have ramp_eq_of_mem_Ioo (n : ℕ) {x : ℝ}
      (hx : ramp n x ∈ Set.Ioo (-(n : ℝ)) (n : ℝ)) : ramp n x = x := by
    rw [ramp_def] at hx ⊢
    simp only [Int.cast_natCast] at hx ⊢
    by_cases hxleft : x ≤ -(n : ℝ)
    · simpa [hxleft] using hx.1
    · have hxgt : -(n : ℝ) < x := lt_of_not_ge hxleft
      by_cases hxright : x ≤ (n : ℝ)
      · simp [hxleft, hxgt, hxright]
      · have hxnotmid : ¬ (-(n : ℝ) < x ∧ x ≤ (n : ℝ)) := by
          intro h
          exact hxright h.2
        simpa [hxleft, hxnotmid] using hx.2
  constructor
  · intro hF n
    exact (ramp_continuous n).comp hF
  · intro hcomp
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt (|F x|)
    have hbounds : -(n : ℝ) < F x ∧ F x < (n : ℝ) := abs_lt.mp hn
    let g : ℝ → ℝ := (ramp n) ∘ F
    have hg_cont : ContinuousAt g x := (hcomp n).continuousAt
    have hgx : g x = F x := by
      exact ramp_eq_of_bounds n ⟨hbounds.1, le_of_lt hbounds.2⟩
    have hpre : g ⁻¹' Set.Ioo (-(n : ℝ)) (n : ℝ) ∈ 𝓝 x := by
      apply hg_cont.preimage_mem_nhds
      rw [hgx]
      exact isOpen_Ioo.mem_nhds hbounds
    have heq : g =ᶠ[𝓝 x] F := by
      filter_upwards [hpre] with y hy
      exact ramp_eq_of_mem_Ioo n hy
    exact hg_cont.congr heq
