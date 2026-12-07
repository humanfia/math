import Mathlib

open Set

/--
The sequence of integers $u_n$ is bounded and satisfies
\[
u_n = \frac{u_{n-1} + u_{n-2} + u_{n-3}u_{n-4}}{u_{n-1}u_{n-2} + u_{n-3} + u_{n-4}}.
\]
Show that it is periodic for sufficiently large $n$.
-/
theorem putnam_1964_a4
(u : ℕ → ℤ)
(boundedu : ∃ B T : ℤ, ∀ n : ℕ, B ≤ u n ∧ u n ≤ T)
(hu : ∀ n ≥ 4, u n = ((u (n - 1) + u (n - 2) + u (n - 3) * u (n - 4)) : ℝ) / (u (n - 1) * u (n - 2) + u (n - 3) + u (n - 4)) ∧ (u (n - 1) * u (n - 2) + u (n - 3) + u (n - 4)) ≠ 0)
: (∃ N c : ℕ, c > 0 ∧ ∀ n ≥ N, u (n + c) = u n) :=
by
  rcases boundedu with ⟨B, T, hbound⟩
  let S : Set ℤ := Set.Icc B T
  let state : ℕ → Fin 4 → S := fun n k => ⟨u (n + k), hbound (n + k)⟩
  have step_eq {m l : ℕ} (hm : 4 ≤ m) (hl : 4 ≤ l)
      (h1 : u (m - 1) = u (l - 1))
      (h2 : u (m - 2) = u (l - 2))
      (h3 : u (m - 3) = u (l - 3))
      (h4 : u (m - 4) = u (l - 4)) : u m = u l := by
    apply Int.cast_injective (α := ℝ)
    have hmrec := (hu m hm).1
    have hlrec := (hu l hl).1
    rw [hmrec, hlrec]
    simp [h1, h2, h3, h4]
  have repeated_forward {i j : ℕ} (hijlt : i < j) (hstate : state i = state j) :
      ∃ N c : ℕ, c > 0 ∧ ∀ n ≥ N, u (n + c) = u n := by
    let c := j - i
    have hcpos : 0 < c := Nat.sub_pos_of_lt hijlt
    have hbase (r : Fin 4) : u (i + (r : ℕ)) = u (j + (r : ℕ)) := by
      exact congrArg (fun x : S => (x : ℤ)) (congrFun hstate r)
    have hperiod : ∀ k : ℕ, u (i + k + c) = u (i + k) := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
          by_cases hk : k < 4
          · have hidx : i + k + c = j + k := by omega
            simpa [hidx] using (hbase ⟨k, hk⟩).symm
          · have prev (d : ℕ) (hdpos : 0 < d) (hdk : d ≤ k) :
                u (i + k + c - d) = u (i + k - d) := by
              have hprev := ih (k - d) (by omega)
              have hleft : i + k - d + c = i + k + c - d := by omega
              have hright : i + (k - d) = i + k - d := by omega
              simpa [hleft, hright] using hprev
            exact step_eq (m := i + k + c) (l := i + k) (by omega) (by omega)
              (prev 1 (by omega) (by omega))
              (prev 2 (by omega) (by omega))
              (prev 3 (by omega) (by omega))
              (prev 4 (by omega) (by omega))
    refine ⟨i, c, hcpos, ?_⟩
    intro n hn
    rcases Nat.exists_eq_add_of_le hn with ⟨k, rfl⟩
    simpa [Nat.add_assoc] using hperiod k
  obtain ⟨i, j, hne, hstate⟩ := Finite.exists_ne_map_eq_of_infinite state
  rcases Nat.lt_or_gt_of_ne hne with hijlt | hjilt
  · exact repeated_forward hijlt hstate
  · exact repeated_forward hjilt hstate.symm
