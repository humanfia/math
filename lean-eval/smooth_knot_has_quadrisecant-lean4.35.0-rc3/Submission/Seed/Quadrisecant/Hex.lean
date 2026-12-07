import Mathlib

/-!
# Hex lemma (B1a): monochromatic crossing in a triangulated rectangular grid

Ported from our team's earlier recursive run (Humanifa gap26 recursive, 2026-09-27, workspace
`smooth_knot_has_quadrisecant`, `Submission.lean` at commit `4ffad00`, node
`...peripheral_null_disk-a1.lifted_strip_avoidance-a1.finite_rectangular_crossing-a1`, proved,
integrated commit `d4e29aa`; Lean v4.34) to the pins (Lean v4.35.0-rc3, Mathlib 5e0c4e5).
Statement and proof unchanged except for the namespace; the private helpers keep their
names.

Statement (`qsc_strip_finite_rectangular_crossing`): grid `V = Fin (m + 1) × Fin (n + 1)`,
adjacency: `(i,j) ~ (i',j')` iff
`(i'-i, j'-j) ∈ {(±1,0), (0,±1), (1,1), (-1,-1)}` (the triangulation with diagonals `↗`).
For every colouring `C : V → Prop` either a `C`-chain joins column `0` to column `m`, or a
`¬ C`-chain joins row `0` to row `n`.

Proof (signed flux): let `R` = vertices reachable from the left side through `C`, `S` = vertices
reachable from the bottom through `¬ C`. If neither crosses, the signed `R`/`S` flux of each
triangle vanishes, the interior edges cancel, and the boundary sum gives
`r(0,0) + s(0,0) = 0`, while exactly one of them is `1`.
-/

namespace Submission.Seed.Quadrisecant

/-- Colored reachability from a set, allowing a walk with no edges. -/
private def qscReach {X : Type*} (E : X → X → Prop) (P A : X → Prop) (z : X) : Prop :=
  ∃ (q : ℕ) (v : Fin (q + 1) → X), A (v 0) ∧ v (Fin.last q) = z ∧
    (∀ r, P (v r)) ∧ ∀ r : Fin q, E (v r.castSucc) (v r.succ)

private theorem qscReach_start {X : Type*} (E : X → X → Prop) (P A : X → Prop)
    {z : X} (hA : A z) (hP : P z) : qscReach E P A z := by
  refine ⟨0, fun _ => z, hA, rfl, fun _ => hP, ?_⟩
  exact Fin.elim0

private theorem qscReach_mem {X : Type*} {E : X → X → Prop} {P A : X → Prop}
    {z : X} (h : qscReach E P A z) : P z := by
  obtain ⟨q, v, _, rfl, hv, _⟩ := h
  exact hv (Fin.last q)

private theorem qscReach_step {X : Type*} {E : X → X → Prop} {P A : X → Prop}
    {u z : X} (hu : qscReach E P A u) (hE : E u z) (hP : P z) :
    qscReach E P A z := by
  obtain ⟨q, v, hA, hv, hPv, hEv⟩ := hu
  refine ⟨q + 1, Fin.snoc v z, ?_, by simp, ?_, ?_⟩
  · simpa using hA
  · intro r
    refine Fin.lastCases ?_ (fun i => ?_) r
    · simpa using hP
    · simpa using hPv i
  · intro r
    refine Fin.lastCases ?_ (fun i => ?_) r
    · simpa [hv] using hE
    · simpa only [← Fin.castSucc_succ, Fin.snoc_castSucc] using hEv i

private theorem qsc_sum_differences {k : ℕ} (f : Fin (k + 1) → ℤ) :
    (∑ i : Fin k, (f i.succ - f i.castSucc)) = f (Fin.last k) - f 0 := by
  have h₁ := Fin.sum_univ_succ f
  have h₂ := Fin.sum_univ_castSucc f
  rw [Finset.sum_sub_distrib]
  omega

/-- Summing the cell identities cancels all interior edges of a rectangle. -/
private theorem qsc_rectangle_cancellation {m n : ℕ}
    (H : Fin m → Fin (n + 1) → ℤ) (V : Fin (m + 1) → Fin n → ℤ)
    (h : ∀ i j, H i j.succ - H i j.castSucc = V i.succ j - V i.castSucc j) :
    (∑ i, H i 0) + (∑ j, V (Fin.last m) j) =
      (∑ j, V 0 j) + (∑ i, H i (Fin.last n)) := by
  have hs : (∑ i, (H i (Fin.last n) - H i 0)) =
      ∑ j, (V (Fin.last m) j - V 0 j) := by
    calc
      _ = ∑ i, ∑ j : Fin n, (H i j.succ - H i j.castSucc) := by
        apply Finset.sum_congr rfl
        intro i _
        exact (qsc_sum_differences (H i)).symm
      _ = ∑ j, ∑ i : Fin m, (V i.succ j - V i.castSucc j) := by
        simp_rw [h]
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        exact qsc_sum_differences (fun i => V i j)
  simp only [Finset.sum_sub_distrib] at hs
  omega

/-- The signed contribution of an edge between two disjoint reachable sets. -/
private noncomputable def qscFlux {X : Type*} (R S : X → Prop) (u v : X) : ℤ := by
  classical
  exact (if R u then 1 else 0) * (if S v then 1 else 0) -
    (if S u then 1 else 0) * (if R v then 1 else 0)

/-- Same-color reachability across each triangle forces its signed boundary sum to vanish. -/
private theorem qsc_triangle_cancellation {X : Type*} (E : X → X → Prop)
    (C R S : X → Prop) (hsym : ∀ u v, E u v → E v u)
    (hR : ∀ u, R u → C u) (hS : ∀ u, S u → ¬ C u)
    (hRc : ∀ u v, E u v → R u → C v → R v)
    (hSc : ∀ u v, E u v → S u → ¬ C v → S v)
    (a b c : X) (hab : E a b) (hbc : E b c) (hac : E a c) :
    qscFlux R S a b + qscFlux R S b c = qscFlux R S a c := by
  classical
  have hr : ∀ u v, E u v → C u → C v → (R u ↔ R v) :=
    fun u v he hu hv => ⟨fun hr => hRc u v he hr hv,
      fun hr => hRc v u (hsym u v he) hr hu⟩
  have hs : ∀ u v, E u v → ¬ C u → ¬ C v → (S u ↔ S v) :=
    fun u v he hu hv => ⟨fun hs => hSc u v he hs hv,
      fun hs => hSc v u (hsym u v he) hs hu⟩
  have hrab := hr a b hab
  have hrbc := hr b c hbc
  have hrac := hr a c hac
  have hsab := hs a b hab
  have hsbc := hs b c hbc
  have hsac := hs a c hac
  have hnR : ∀ x, ¬ C x → ¬ R x := fun x hn hr => hn (hR x hr)
  have hnS : ∀ x, C x → ¬ S x := fun x hx hs => hS x hs hx
  by_cases ca : C a <;> by_cases cb : C b <;> by_cases cc : C c <;>
    simp_all [qscFlux] <;> split_ifs <;> norm_num

private theorem qscReach_chain {X : Type*} {E : X → X → Prop} {P A Z : X → Prop}
    {z : X} (h : qscReach E P A z) (hz : Z z) (hAZ : ∀ x, A x → ¬ Z x) :
    ∃ (q : ℕ) (v : Fin (q + 1) → X), 0 < q ∧ A (v 0) ∧ Z (v (Fin.last q)) ∧
      (∀ r, P (v r)) ∧ ∀ r : Fin q, E (v r.castSucc) (v r.succ) := by
  obtain ⟨q, v, hA, hv, hP, hE⟩ := h
  refine ⟨q, v, ?_, hA, hv.symm ▸ hz, hP, hE⟩
  by_contra hn
  have hq : q = 0 := by omega
  subst q
  exact hAZ (v 0) hA (by simpa using hv.symm ▸ hz)

/-- On a boundary containing every white vertex in S, the flux is a difference of R indicators. -/
private theorem qsc_flux_boundary {X : Type*} (C R S : X → Prop) (u v : X)
    (hR : ∀ x, R x → C x) (hS : ∀ x, S x → ¬ C x)
    (hu : ¬ C u → S u) (hv : ¬ C v → S v)
    (hc : C u → C v → (R u ↔ R v)) [DecidablePred R] :
    qscFlux R S u v = (if R u then 1 else 0) - (if R v then 1 else 0) := by
  classical
  have hnR : ∀ x, ¬ C x → ¬ R x := fun x hn hr => hn (hR x hr)
  have hnS : ∀ x, C x → ¬ S x := fun x hx hs => hS x hs hx
  by_cases cu : C u <;> by_cases cv : C v <;>
    simp_all [qscFlux]

/- The proof uses black reachability from the left and white reachability from the bottom.
If neither set reaches its opposite side, the signed flux vanishes on the top and right.
Triangle cancellation makes the bottom flux equal the left flux. The two sums telescope to
r (0, 0) and -s (0, 0), so r (0, 0) + s (0, 0) = 0. At the bottom-left corner exactly one
of the black and white reachability indicators is one, giving the contradiction. -/
/-- A black horizontal crossing or a white vertical crossing in the triangulated rectangle. -/
theorem qsc_strip_finite_rectangular_crossing :
    ∀ (m n : ℕ), 0 < m → 0 < n →
      let V := Fin (m + 1) × Fin (n + 1)
      let step : V → V → Prop := fun u v =>
        ((u.1 : ℕ) + 1 = (v.1 : ℕ) ∧ u.2 = v.2) ∨
        (u.1 = v.1 ∧ (u.2 : ℕ) + 1 = (v.2 : ℕ)) ∨
        ((u.1 : ℕ) + 1 = (v.1 : ℕ) ∧ (u.2 : ℕ) + 1 = (v.2 : ℕ))
      let edge : V → V → Prop := fun u v => step u v ∨ step v u
      let chain : (V → Prop) → (V → Prop) → (V → Prop) → Prop := fun C A Z =>
        ∃ (q : ℕ) (v : Fin (q + 1) → V), 0 < q ∧ A (v 0) ∧
          Z (v (Fin.last q)) ∧ (∀ r, C (v r)) ∧
          ∀ r : Fin q, edge (v r.castSucc) (v r.succ)
      ∀ C : V → Prop,
        chain C (fun v => v.1 = 0) (fun v => v.1 = Fin.last m) ∨
        chain (fun v => ¬ C v) (fun v => v.2 = 0) (fun v => v.2 = Fin.last n) := by
  classical
  intro m n hm hn V step edge chain C
  let R := qscReach edge C (fun v : V => v.1 = 0)
  let S := qscReach edge (fun v => ¬ C v) (fun v : V => v.2 = 0)
  have hR : ∀ v, R v → C v := fun _ h => qscReach_mem h
  have hS : ∀ v, S v → ¬ C v :=
    fun _ h => qscReach_mem (P := fun v : V => ¬ C v) h
  have hsym : ∀ u v, edge u v → edge v u := fun _ _ h => h.elim Or.inr Or.inl
  have hRc : ∀ u v, edge u v → R u → C v → R v :=
    fun _ _ he hu hv => qscReach_step hu he hv
  have hSc : ∀ u v, edge u v → S u → ¬ C v → S v :=
    fun _ _ he hu hv => qscReach_step hu he hv
  -- Positive width and height separate the endpoints, excluding a zero-edge witness.
  by_cases hr : ∃ v : V, R v ∧ v.1 = Fin.last m
  · left
    obtain ⟨v, hv, hx⟩ := hr
    apply qscReach_chain (Z := fun v : V => v.1 = Fin.last m) hv hx
    intro u hu hlast
    have heq := congrArg Fin.val (hu.symm.trans hlast)
    simp only [Fin.val_zero, Fin.val_last] at heq
    omega
  by_cases hs : ∃ v : V, S v ∧ v.2 = Fin.last n
  · right
    obtain ⟨v, hv, hy⟩ := hs
    apply qscReach_chain (Z := fun v : V => v.2 = Fin.last n) hv hy
    intro u hu hlast
    have heq := congrArg Fin.val (hu.symm.trans hlast)
    simp only [Fin.val_zero, Fin.val_last] at heq
    omega
  exfalso
  have hright : ∀ j, ¬ R (Fin.last m, j) := fun j hj => hr ⟨_, hj, rfl⟩
  have htop : ∀ i, ¬ S (i, Fin.last n) := fun i hi => hs ⟨_, hi, rfl⟩
  have hleft : ∀ j, C (0, j) → R (0, j) :=
    fun _ hc => qscReach_start edge C _ rfl hc
  have hbottom : ∀ i, ¬ C (i, 0) → S (i, 0) :=
    fun _ hc => qscReach_start edge (fun v => ¬ C v) _ rfl hc
  have hhor : ∀ (i : Fin m) (j : Fin (n + 1)),
      edge (i.castSucc, j) (i.succ, j) := fun _ _ => Or.inl (Or.inl ⟨rfl, rfl⟩)
  have hver : ∀ (i : Fin (m + 1)) (j : Fin n),
      edge (i, j.castSucc) (i, j.succ) := fun _ _ => Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hdiag : ∀ (i : Fin m) (j : Fin n),
      edge (i.castSucc, j.castSucc) (i.succ, j.succ) :=
    fun _ _ => Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))
  let r : V → ℤ := fun u => if R u then 1 else 0
  let s : V → ℤ := fun u => if S u then 1 else 0
  let H := fun (i : Fin m) (j : Fin (n + 1)) =>
    qscFlux R S (i.castSucc, j) (i.succ, j)
  let W := fun (i : Fin (m + 1)) (j : Fin n) =>
    qscFlux R S (i, j.castSucc) (i, j.succ)
  -- The shared diagonal cancels between the two triangles of each grid cell.
  have hcell : ∀ i j, H i j.succ - H i j.castSucc = W i.succ j - W i.castSucc j := by
    intro i j
    have hp := qsc_triangle_cancellation edge C R S hsym hR hS hRc hSc
      _ _ _ (hhor i j.castSucc) (hver i.succ j) (hdiag i j)
    have hq := qsc_triangle_cancellation edge C R S hsym hR hS hRc hSc
      _ _ _ (hver i.castSucc j) (hhor i j.succ) (hdiag i j)
    dsimp [H, W]
    omega
  have hbalance := qsc_rectangle_cancellation H W hcell
  have hb : ∀ i, H i 0 = r (i.castSucc, 0) - r (i.succ, 0) := by
    intro i
    apply qsc_flux_boundary C R S _ _ hR hS (hbottom _) (hbottom _)
    intro hc hd
    exact ⟨fun hu => hRc _ _ (hhor i 0) hu hd,
      fun hv => hRc _ _ (hsym _ _ (hhor i 0)) hv hc⟩
  have hl : ∀ j, W 0 j = s (0, j.succ) - s (0, j.castSucc) := by
    intro j
    have hf := qsc_flux_boundary (fun v => ¬ C v) S R
      (0, j.castSucc) (0, j.succ) hS (fun v hv => not_not_intro (hR v hv))
      (fun hv => hleft _ (not_not.mp hv)) (fun hv => hleft _ (not_not.mp hv))
      (fun hc hd => ⟨fun hu => hSc _ _ (hver 0 j) hu hd,
        fun hv => hSc _ _ (hsym _ _ (hver 0 j)) hv hc⟩)
    dsimp [qscFlux] at hf
    dsimp [W, qscFlux, s]
    omega
  have ht : ∀ i, H i (Fin.last n) = 0 := by
    intro i
    simp [H, qscFlux, htop]
  have hw : ∀ j, W (Fin.last m) j = 0 := by
    intro j
    simp [W, qscFlux, hright]
  have hbs : (∑ i, H i 0) = r (0, 0) - r (Fin.last m, 0) := by
    simp_rw [hb]
    have ht := qsc_sum_differences (fun i => r (i, 0))
    simp only [Finset.sum_sub_distrib] at ht ⊢
    omega
  have hls : (∑ j, W 0 j) = s (0, Fin.last n) - s (0, 0) := by
    simp_rw [hl]
    exact qsc_sum_differences (fun j => s (0, j))
  rw [hbs, hls] at hbalance
  simp only [hw, ht, Finset.sum_const_zero, add_zero] at hbalance
  have hr0 : r (Fin.last m, 0) = 0 := by simp [r, hright]
  have hs0 : s (0, Fin.last n) = 0 := by simp [s, htop]
  have hc : r (0, 0) + s (0, 0) = 1 := by
    by_cases h : C (0, 0)
    · have hnS : ¬ S (0, 0) := fun hs => hS _ hs h
      simp [r, s, hleft _ h, hnS]
    · have hnR : ¬ R (0, 0) := fun hr => h (hR _ hr)
      simp [r, s, hbottom _ h, hnR]
  omega

end Submission.Seed.Quadrisecant
