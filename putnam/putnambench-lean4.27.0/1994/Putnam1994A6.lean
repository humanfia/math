import Mathlib

open Classical

private def putnam1994A6Stabilizes {α : Type*} (u : α → α) (A : Finset α) : Prop :=
  u '' (A : Set α) = (A : Set α)

private def putnam1994A6FinWord {α : Type*} :
    (n : ℕ) → (Fin n → Equiv.Perm α) → (Fin n → Fin 2) → α → α
  | 0, _, _ => id
  | n + 1, f, e =>
      ((f 0 : α → α)^[((e 0 : Fin 2) : ℕ)]) ∘
        putnam1994A6FinWord n (fun i => f i.succ) (Fin.tail e)

private lemma putnam1994A6_stabilizes_comp_perm_iff {α : Type*} (g : Equiv.Perm α)
    (w : α → α) (A : Finset α) (hg : putnam1994A6Stabilizes (g : α → α) A) :
    putnam1994A6Stabilizes ((g : α → α) ∘ w) A ↔ putnam1994A6Stabilizes w A := by
  unfold putnam1994A6Stabilizes at *
  constructor
  · intro h
    apply (EquivLike.injective g).image_injective
    rw [← Set.image_comp, h, hg]
  · intro h
    rw [Set.image_comp, h, hg]

private lemma putnam1994A6_stabilizes_comp {α : Type*} {u v : α → α} {A : Finset α}
    (hu : putnam1994A6Stabilizes u A) (hv : putnam1994A6Stabilizes v A) :
    putnam1994A6Stabilizes (u ∘ v) A := by
  unfold putnam1994A6Stabilizes at *
  rw [Set.image_comp, hv, hu]

private lemma putnam1994A6_stabilizes_left_of_comp {α : Type*} {u v : α → α}
    {A : Finset α} (hv : putnam1994A6Stabilizes v A)
    (huv : putnam1994A6Stabilizes (u ∘ v) A) :
    putnam1994A6Stabilizes u A := by
  unfold putnam1994A6Stabilizes at *
  rw [Set.image_comp, hv] at huv
  exact huv

private lemma putnam1994A6_finWord_cons_zero {α : Type*} {n : ℕ}
    (f : Fin (n + 1) → Equiv.Perm α) (e : Fin n → Fin 2) :
    putnam1994A6FinWord (n + 1) f (Fin.cons 0 e) =
      putnam1994A6FinWord n (fun i => f i.succ) e := by
  funext x
  simp [putnam1994A6FinWord]

private lemma putnam1994A6_finWord_cons_one {α : Type*} {n : ℕ}
    (f : Fin (n + 1) → Equiv.Perm α) (e : Fin n → Fin 2) :
    putnam1994A6FinWord (n + 1) f (Fin.cons 1 e) =
      (f 0 : α → α) ∘ putnam1994A6FinWord n (fun i => f i.succ) e := by
  funext x
  simp [putnam1994A6FinWord]

private lemma putnam1994A6_fin_two_eq_zero_or_one (b : Fin 2) : b = 0 ∨ b = 1 := by
  rcases b with ⟨b, hb⟩
  interval_cases b <;> simp

private lemma putnam1994A6_fin_two_ne_cases {x y : Fin 2} (h : x ≠ y) :
    (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by
  rcases x with ⟨x, hx⟩
  rcases y with ⟨y, hy⟩
  interval_cases x <;> interval_cases y <;> simp at h ⊢

private lemma putnam1994A6_fin_fun_eq_cons_zero {n : ℕ} (e : Fin (n + 1) → Fin 2)
    (h0 : e 0 = 0) :
    e = Fin.cons 0 (Fin.tail e) := by
  funext i
  cases i using Fin.cases
  · simp [h0]
  · rfl

private lemma putnam1994A6_fin_fun_eq_cons_one {n : ℕ} (e : Fin (n + 1) → Fin 2)
    (h1 : e 0 = 1) :
    e = Fin.cons 1 (Fin.tail e) := by
  funext i
  cases i using Fin.cases
  · simp [h1]
  · rfl

private lemma putnam1994A6_good_cons_iff_of_stabilizes {α : Type*} {n : ℕ}
    (f : Fin (n + 1) → Equiv.Perm α) (A : Finset α)
    (hg : putnam1994A6Stabilizes (f 0 : α → α) A) (e : Fin (n + 1) → Fin 2) :
    putnam1994A6Stabilizes (putnam1994A6FinWord (n + 1) f e) A ↔
      putnam1994A6Stabilizes (putnam1994A6FinWord n (fun i => f i.succ) (Fin.tail e)) A := by
  rcases putnam1994A6_fin_two_eq_zero_or_one (e 0) with h0 | h1
  · have he := putnam1994A6_fin_fun_eq_cons_zero e h0
    rw [he]
    simp only [putnam1994A6_finWord_cons_zero, Fin.tail_cons]
  · have he := putnam1994A6_fin_fun_eq_cons_one e h1
    rw [he]
    simp only [putnam1994A6_finWord_cons_one, Fin.tail_cons]
    exact putnam1994A6_stabilizes_comp_perm_iff (f 0)
      (putnam1994A6FinWord n (fun i => f i.succ) (Fin.tail e)) A hg

private def putnam1994A6GoodConsEquiv {α : Type*} {n : ℕ}
    (f : Fin (n + 1) → Equiv.Perm α) (A : Finset α)
    (hg : putnam1994A6Stabilizes (f 0 : α → α) A) :
    {e : Fin (n + 1) → Fin 2 // putnam1994A6Stabilizes (putnam1994A6FinWord (n + 1) f e) A} ≃
      Fin 2 × {e : Fin n → Fin 2 //
        putnam1994A6Stabilizes (putnam1994A6FinWord n (fun i => f i.succ) e) A} where
  toFun e := ⟨e.1 0,
    ⟨Fin.tail e.1, (putnam1994A6_good_cons_iff_of_stabilizes f A hg e.1).mp e.2⟩⟩
  invFun p := ⟨Fin.cons p.1 p.2.1,
    (putnam1994A6_good_cons_iff_of_stabilizes f A hg (Fin.cons p.1 p.2.1)).mpr p.2.2⟩
  left_inv e := by
    apply Subtype.ext
    exact Fin.cons_self_tail e.1
  right_inv p := by
    ext <;> simp

private lemma putnam1994A6_good_cons_tail_injective_of_not_stabilizes {α : Type*} {n : ℕ}
    (f : Fin (n + 1) → Equiv.Perm α) (A : Finset α)
    (hg : ¬ putnam1994A6Stabilizes (f 0 : α → α) A) :
    Function.Injective
      (fun e : {e : Fin (n + 1) → Fin 2 //
          putnam1994A6Stabilizes (putnam1994A6FinWord (n + 1) f e) A} =>
        Fin.tail e.1) := by
  intro e₁ e₂ htail
  change Fin.tail e₁.1 = Fin.tail e₂.1 at htail
  apply Subtype.ext
  have hbit : e₁.1 0 = e₂.1 0 := by
    by_contra hne
    rcases putnam1994A6_fin_two_ne_cases hne with ⟨h10, h21⟩ | ⟨h11, h20⟩
    · have he₁ := putnam1994A6_fin_fun_eq_cons_zero e₁.1 h10
      have he₂ := putnam1994A6_fin_fun_eq_cons_one e₂.1 h21
      have htailgood0 :
          putnam1994A6Stabilizes
            (putnam1994A6FinWord (n + 1) f (Fin.cons 0 (Fin.tail e₁.1))) A := by
        rw [← he₁]
        exact e₁.2
      have htailgood :
          putnam1994A6Stabilizes (putnam1994A6FinWord n (fun i => f i.succ) (Fin.tail e₁.1)) A := by
        rw [← putnam1994A6_finWord_cons_zero f (Fin.tail e₁.1)]
        exact htailgood0
      have hheadtailgood0 :
          putnam1994A6Stabilizes
            (putnam1994A6FinWord (n + 1) f (Fin.cons 1 (Fin.tail e₂.1))) A := by
        rw [← he₂]
        exact e₂.2
      have hheadtailgood2 :
          putnam1994A6Stabilizes
            ((f 0 : α → α) ∘ putnam1994A6FinWord n (fun i => f i.succ) (Fin.tail e₂.1)) A := by
        rw [← putnam1994A6_finWord_cons_one f (Fin.tail e₂.1)]
        exact hheadtailgood0
      have hheadtailgood :
          putnam1994A6Stabilizes
            ((f 0 : α → α) ∘ putnam1994A6FinWord n (fun i => f i.succ) (Fin.tail e₁.1)) A := by
        rw [htail]
        exact hheadtailgood2
      have : putnam1994A6Stabilizes (f 0 : α → α) A :=
        putnam1994A6_stabilizes_left_of_comp htailgood hheadtailgood
      exact hg this
    · have he₁ := putnam1994A6_fin_fun_eq_cons_one e₁.1 h11
      have he₂ := putnam1994A6_fin_fun_eq_cons_zero e₂.1 h20
      have htailgood0 :
          putnam1994A6Stabilizes
            (putnam1994A6FinWord (n + 1) f (Fin.cons 0 (Fin.tail e₂.1))) A := by
        rw [← he₂]
        exact e₂.2
      have htailgood2 :
          putnam1994A6Stabilizes (putnam1994A6FinWord n (fun i => f i.succ) (Fin.tail e₂.1)) A := by
        rw [← putnam1994A6_finWord_cons_zero f (Fin.tail e₂.1)]
        exact htailgood0
      have htailgood :
          putnam1994A6Stabilizes (putnam1994A6FinWord n (fun i => f i.succ) (Fin.tail e₁.1)) A := by
        rw [htail]
        exact htailgood2
      have hheadtailgood0 :
          putnam1994A6Stabilizes
            (putnam1994A6FinWord (n + 1) f (Fin.cons 1 (Fin.tail e₁.1))) A := by
        rw [← he₁]
        exact e₁.2
      have hheadtailgood :
          putnam1994A6Stabilizes
            ((f 0 : α → α) ∘ putnam1994A6FinWord n (fun i => f i.succ) (Fin.tail e₁.1)) A := by
        rw [← putnam1994A6_finWord_cons_one f (Fin.tail e₁.1)]
        exact hheadtailgood0
      have : putnam1994A6Stabilizes (f 0 : α → α) A :=
        putnam1994A6_stabilizes_left_of_comp htailgood hheadtailgood
      exact hg this
  rw [← Fin.cons_self_tail e₁.1, ← Fin.cons_self_tail e₂.1]
  congr

private theorem putnam1994A6_finWord_good_card_le {α : Type*} :
    ∀ (n : ℕ) (f : Fin n → Equiv.Perm α) (A : Finset α),
      (∃ k : Fin n, ¬ putnam1994A6Stabilizes (f k : α → α) A) →
      Fintype.card {e : Fin n → Fin 2 // putnam1994A6Stabilizes (putnam1994A6FinWord n f e) A} ≤
        2 ^ (n - 1)
  | 0, _, _, hnot => by simp at hnot
  | n + 1, f, A, hnot => by
      by_cases hg : putnam1994A6Stabilizes (f 0 : α → α) A
      · have hnot_tail : ∃ k : Fin n, ¬ putnam1994A6Stabilizes (f k.succ : α → α) A := by
          rcases hnot with ⟨k, hk⟩
          cases k using Fin.cases with
          | zero => exact False.elim (hk hg)
          | succ k => exact ⟨k, hk⟩
        have hnpos : 0 < n := by
          rcases hnot_tail with ⟨k, _⟩
          exact Nat.lt_of_le_of_lt (Nat.zero_le k.1) k.2
        calc
          Fintype.card {e : Fin (n + 1) → Fin 2 //
              putnam1994A6Stabilizes (putnam1994A6FinWord (n + 1) f e) A}
              = Fintype.card (Fin 2 × {e : Fin n → Fin 2 //
                  putnam1994A6Stabilizes (putnam1994A6FinWord n (fun i => f i.succ) e) A}) :=
                Fintype.card_congr (putnam1994A6GoodConsEquiv f A hg)
          _ = 2 * Fintype.card {e : Fin n → Fin 2 //
                putnam1994A6Stabilizes (putnam1994A6FinWord n (fun i => f i.succ) e) A} := by
                simp [Fintype.card_prod, Fintype.card_fin]
          _ ≤ 2 * 2 ^ (n - 1) :=
                Nat.mul_le_mul_left 2 (putnam1994A6_finWord_good_card_le n (fun i => f i.succ) A hnot_tail)
          _ = 2 ^ ((n + 1) - 1) := by
                rw [show (n + 1) - 1 = n by omega]
                conv_rhs => rw [← Nat.sub_one_add_one (Nat.ne_of_gt hnpos)]
                rw [pow_succ']
      · calc
          Fintype.card {e : Fin (n + 1) → Fin 2 //
              putnam1994A6Stabilizes (putnam1994A6FinWord (n + 1) f e) A}
              ≤ Fintype.card (Fin n → Fin 2) :=
                Fintype.card_le_of_injective _
                  (putnam1994A6_good_cons_tail_injective_of_not_stabilizes f A hg)
          _ = 2 ^ n := by simp [Fintype.card_fin]
          _ = 2 ^ ((n + 1) - 1) := by simp

private lemma putnam1994A6_finWord_ten (f : Fin 10 → Equiv.Perm ℤ) (e : Fin 10 → Fin 2) :
    putnam1994A6FinWord 10 f e =
      (f 0)^[e 0] ∘ (f 1)^[e 1] ∘ (f 2)^[e 2] ∘ (f 3)^[e 3] ∘ (f 4)^[e 4] ∘
        (f 5)^[e 5] ∘ (f 6)^[e 6] ∘ (f 7)^[e 7] ∘ (f 8)^[e 8] ∘ (f 9)^[e 9] := by
  funext x
  simp [putnam1994A6FinWord, Fin.tail]

private lemma putnam1994A6_mijcomp_stabilizes_of_generators
    (f : Fin 10 → Equiv.Perm ℤ)
    (mijcomp : ℕ → (ℕ → Fin 10) → ℕ → (ℤ → ℤ))
    (hmijcomp : ∀ m ≥ 1, ∀ (i : ℕ → Fin 10) (j : Fin m),
      mijcomp m i j = if (j = m - 1) then (f (i j) : ℤ → ℤ)
        else (f (i j) ∘ mijcomp m i (j + 1)))
    (A : Finset ℤ)
    (hgen : ∀ k : Fin 10, putnam1994A6Stabilizes (f k : ℤ → ℤ) A) :
    ∀ m ≥ 1, ∀ i : ℕ → Fin 10, ∀ j : Fin m,
      putnam1994A6Stabilizes (mijcomp m i j) A := by
  intro m hm i
  cases m with
  | zero => omega
  | succ n =>
      intro j
      induction j using Fin.reverseInduction with
      | last =>
          have hdef := hmijcomp (n + 1) (by omega) i (Fin.last n)
          have hlast : ((Fin.last n : Fin (n + 1)) : ℕ) = (n + 1) - 1 := by simp
          rw [if_pos hlast] at hdef
          rw [hdef]
          exact hgen (i (Fin.last n))
      | cast j ih =>
          have hdef := hmijcomp (n + 1) (by omega) i j.castSucc
          have hne : ¬ (((j.castSucc : Fin (n + 1)) : ℕ) = (n + 1) - 1) := by
            simp
            omega
          rw [if_neg hne] at hdef
          have hsucc_nat : ((j.castSucc : Fin (n + 1)) : ℕ) + 1 = (j.succ : Fin (n + 1)) := by
            simp
          rw [hdef, hsucc_nat]
          exact putnam1994A6_stabilizes_comp (hgen (i j.castSucc)) ih

private lemma putnam1994A6_mijcomp_injective
    (f : Fin 10 → Equiv.Perm ℤ)
    (mijcomp : ℕ → (ℕ → Fin 10) → ℕ → (ℤ → ℤ))
    (hmijcomp : ∀ m ≥ 1, ∀ (i : ℕ → Fin 10) (j : Fin m),
      mijcomp m i j = if (j = m - 1) then (f (i j) : ℤ → ℤ)
        else (f (i j) ∘ mijcomp m i (j + 1))) :
    ∀ m ≥ 1, ∀ i : ℕ → Fin 10, ∀ j : Fin m,
      Function.Injective (mijcomp m i j) := by
  intro m hm i
  cases m with
  | zero => omega
  | succ n =>
      intro j
      induction j using Fin.reverseInduction with
      | last =>
          have hdef := hmijcomp (n + 1) (by omega) i (Fin.last n)
          have hlast : ((Fin.last n : Fin (n + 1)) : ℕ) = (n + 1) - 1 := by simp
          rw [if_pos hlast] at hdef
          rw [hdef]
          exact EquivLike.injective (f (i (Fin.last n)))
      | cast j ih =>
          have hdef := hmijcomp (n + 1) (by omega) i j.castSucc
          have hne : ¬ (((j.castSucc : Fin (n + 1)) : ℕ) = (n + 1) - 1) := by
            simp
            omega
          rw [if_neg hne] at hdef
          have hsucc_nat : ((j.castSucc : Fin (n + 1)) : ℕ) + 1 = (j.succ : Fin (n + 1)) := by
            simp
          rw [hdef, hsucc_nat]
          exact (EquivLike.injective (f (i j.castSucc))).comp ih

private lemma putnam1994A6_exists_generator_not_stabilizes
    (f : Fin 10 → Equiv.Perm ℤ)
    (mijcomp : ℕ → (ℕ → Fin 10) → ℕ → (ℤ → ℤ))
    (hf : ∀ n : ℤ, ∃ m : ℕ, ∃ i : ℕ → Fin 10,
      m ≥ 1 ∧ (mijcomp m i 0) 0 = n)
    (hmijcomp : ∀ m ≥ 1, ∀ (i : ℕ → Fin 10) (j : Fin m),
      mijcomp m i j = if (j = m - 1) then (f (i j) : ℤ → ℤ)
        else (f (i j) ∘ mijcomp m i (j + 1)))
    (A : Finset ℤ) (hA : A.Nonempty) :
    ∃ k : Fin 10, ¬ putnam1994A6Stabilizes (f k : ℤ → ℤ) A := by
  by_contra hnone
  push_neg at hnone
  have hstab := putnam1994A6_mijcomp_stabilizes_of_generators f mijcomp hmijcomp A hnone
  have hinj := putnam1994A6_mijcomp_injective f mijcomp hmijcomp
  rcases hA with ⟨b, hb⟩
  rcases hf b with ⟨m₀, i₀, hm₀, hw₀⟩
  let j₀ : Fin m₀ := ⟨0, by omega⟩
  have hstab₀ : putnam1994A6Stabilizes (mijcomp m₀ i₀ j₀) A := hstab m₀ hm₀ i₀ j₀
  have hinj₀ : Function.Injective (mijcomp m₀ i₀ j₀) := hinj m₀ hm₀ i₀ j₀
  have hb_image : b ∈ (mijcomp m₀ i₀ j₀) '' (A : Set ℤ) := by
    rw [hstab₀]
    exact hb
  rcases hb_image with ⟨x, hxA, hx⟩
  have hx0 : x = 0 := by
    apply hinj₀
    rw [hx, hw₀]
  have hzeroA : (0 : ℤ) ∈ A := by
    simpa [hx0] using hxA
  let N : ℤ := A.max' ⟨b, hb⟩ + 1
  have hNnot : N ∉ A := by
    intro hN
    have hle := Finset.le_max' A N hN
    dsimp [N] at hle
    linarith
  rcases hf N with ⟨m₁, i₁, hm₁, hw₁⟩
  let j₁ : Fin m₁ := ⟨0, by omega⟩
  have hstab₁ : putnam1994A6Stabilizes (mijcomp m₁ i₁ j₁) A := hstab m₁ hm₁ i₁ j₁
  have hNmem : N ∈ (A : Set ℤ) := by
    rw [← hstab₁]
    exact ⟨0, hzeroA, hw₁⟩
  exact hNnot hNmem

-- Note: uses (ℕ → Fin 10) instead of (Fin m → Fin 10)
/--
Let $f_1,\dots,f_{10}$ be bijections of the set of integers such that for each integer $n$, there is some composition $f_{i_1} \circ f_{i_2} \circ \cdots \circ f_{i_m}$ of these functions (allowing repetitions) which maps 0 to $n$. Consider the set of $1024$ functions $\mathcal{F}=\{f_1^{e_1} \circ f_2^{e_2} \circ \cdots \circ f_{10}^{e_{10}}\}$, $e_i=0$ or $1$ for $1 \leq i \leq 10$. ($f_i^0$ is the identity function and $f_i^1=f_i$.) Show that if $A$ is any nonempty finite set of integers, then at most $512$ of the functions in $\mathcal{F}$ map $A$ to itself.
-/
theorem putnam_1994_a6
(f : Fin 10 → Equiv.Perm ℤ)
(mijcomp : ℕ → (ℕ → Fin 10) → ℕ → (ℤ → ℤ))
(F : Finset (ℤ → ℤ))
(hf: ∀ n : ℤ, ∃ m : ℕ, ∃ i : ℕ → Fin 10, m ≥ 1 ∧ (mijcomp m i 0) 0 = n)
(hmijcomp : ∀ m ≥ 1, ∀ (i : ℕ → Fin 10) (j : Fin m), mijcomp m i j = if (j = m - 1) then (f (i j) : ℤ → ℤ) else (f (i j) ∘ mijcomp m i (j + 1)))
(hF : F = {g : ℤ → ℤ | ∃ e : Fin 10 → Fin 2, g = (f 0)^[e 0] ∘ (f 1)^[e 1] ∘ (f 2)^[e 2] ∘ (f 3)^[e 3] ∘ (f 4)^[e 4] ∘ (f 5)^[e 5] ∘ (f 6)^[e 6] ∘ (f 7)^[e 7] ∘ (f 8)^[e 8] ∘ (f 9)^[e 9]})
: ∀ A : Finset ℤ, A.Nonempty → {g ∈ F | g '' A = A}.card ≤ 512 :=
by
  intro A hA
  let S : Finset (ℤ → ℤ) := {g ∈ F | g '' (A : Set ℤ) = (A : Set ℤ)}
  change S.card ≤ 512
  let Good := {e : Fin 10 → Fin 2 //
    putnam1994A6Stabilizes (putnam1994A6FinWord 10 f e) A}
  have hsurj : Set.SurjOn (fun e : Good => putnam1994A6FinWord 10 f e)
      (↑(Finset.univ : Finset Good)) (↑S) := by
    intro g hgS
    have hgmem : g ∈ S := hgS
    simp only [S, Finset.mem_filter] at hgmem
    rcases hgmem with ⟨hgFmem, hgstab⟩
    have hgSet : g ∈ (F : Set (ℤ → ℤ)) := by
      simpa using hgFmem
    rw [hF] at hgSet
    rcases hgSet with ⟨e, he⟩
    let egood : Good := ⟨e, by
      unfold putnam1994A6Stabilizes
      rw [putnam1994A6_finWord_ten f e, ← he]
      exact hgstab⟩
    refine ⟨egood, by simp, ?_⟩
    dsimp [egood]
    rw [putnam1994A6_finWord_ten f e]
    exact he.symm
  have hS_le_good : S.card ≤ Fintype.card Good := by
    calc
      S.card ≤ (Finset.univ : Finset Good).card :=
        Finset.card_le_card_of_surjOn (fun e : Good => putnam1994A6FinWord 10 f e) hsurj
      _ = Fintype.card Good := Finset.card_univ
  have hbad := putnam1994A6_exists_generator_not_stabilizes f mijcomp hf hmijcomp A hA
  have hgood_le : Fintype.card Good ≤ 2 ^ (10 - 1) :=
    putnam1994A6_finWord_good_card_le 10 f A hbad
  exact hS_le_good.trans (by norm_num at hgood_le ⊢; exact hgood_le)
