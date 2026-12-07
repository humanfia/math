import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.p3.deletion`

Deleting a largest element `x` from a valid arrangement `p` and joining its two neighbours
yields a valid arrangement `q` of the remaining elements, and the edge sets are related by
the two identities of the statement.
-/

open Fin.NatCast

namespace Submission.Obl.p3__deletion

/-! ### Index arithmetic for `Fin` -/

lemma val_succAbove {m : ℕ} (i : Fin (m + 1)) (x : Fin m) :
    (i.succAbove x).val = if x.val < i.val then x.val else x.val + 1 := by
  rw [Fin.succAbove]
  by_cases h : x.val < i.val
  · have h' : Fin.castSucc x < i := by
      rw [Fin.lt_def]
      simpa using h
    rw [ite_eq_left h', ite_eq_left h]
    rfl
  · have h' : ¬ Fin.castSucc x < i := by
      rw [Fin.lt_def]
      simpa using h
    rw [ite_eq_right h', ite_eq_right h]
    rfl

lemma val_finRotate {n : ℕ} (hn : 2 ≤ n) (x : Fin n) :
    (finRotate n x).val = if x.val + 1 < n then x.val + 1 else 0 := by
  haveI : NeZero n := ⟨by omega⟩
  rw [finRotate_apply, Fin.val_add_eq_ite]
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  split_ifs with h h' <;> omega

lemma val_finRotate_symm {n : ℕ} (hn : 2 ≤ n) (x : Fin n) :
    ((finRotate n).symm x).val = if x.val = 0 then n - 1 else x.val - 1 := by
  haveI : NeZero n := ⟨by omega⟩
  rw [finRotate_symm_apply]
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [Fin.coe_sub_one]
  by_cases h : x = 0
  · subst h
    simp
  · have hx : x.val ≠ 0 := fun hv => h (Fin.ext hv)
    rw [ite_eq_right h, ite_eq_right hx]

lemma finRotate_ne_self {n : ℕ} (hn : 2 ≤ n) (x : Fin n) : finRotate n x ≠ x := by
  intro h
  have := congrArg Fin.val h
  rw [val_finRotate hn] at this
  split_ifs at this <;> omega

lemma finRotate_ne_symm {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    finRotate n i ≠ (finRotate n).symm i := by
  intro h
  have hn2 : 2 ≤ n := by omega
  have hv := congrArg Fin.val h
  rw [val_finRotate hn2, val_finRotate_symm hn2] at hv
  split_ifs at hv <;> omega

lemma succAbove_surj {m : ℕ} (i : Fin (m + 1)) {k : Fin (m + 1)} (hk : k ≠ i) :
    ∃ j : Fin m, i.succAbove j = k := by
  obtain ⟨j, hj⟩ := (finSuccAboveEquiv i).surjective ⟨k, hk⟩
  exact ⟨j, congrArg Subtype.val hj⟩

lemma succAbove_rot_of_ne {m : ℕ} (hm : 3 ≤ m) (i : Fin (m + 1)) (j : Fin m)
    (h : i.succAbove j ≠ (finRotate (m + 1)).symm i) :
    i.succAbove (finRotate m j) = finRotate (m + 1) (i.succAbove j) := by
  have h2 : 2 ≤ m := by omega
  have h3 : 2 ≤ m + 1 := by omega
  rw [Fin.ext_iff]
  rw [val_succAbove (i := i) (x := finRotate m j), val_finRotate (n := m) h2 j,
      val_finRotate (n := m + 1) h3 (i.succAbove j)]
  have hψj := val_succAbove (i := i) (x := j)
  have hsymm := val_finRotate_symm (n := m + 1) h3 i
  have hv : (i.succAbove j).val ≠ ((finRotate (m + 1)).symm i).val := by
    intro he
    exact h (Fin.ext he)
  rw [hsymm] at hv
  rw [hψj] at *
  split_ifs at * <;> omega

lemma succAbove_rot_of_eq {m : ℕ} (hm : 3 ≤ m) (i : Fin (m + 1)) (j : Fin m)
    (h : i.succAbove j = (finRotate (m + 1)).symm i) :
    i.succAbove (finRotate m j) = finRotate (m + 1) i := by
  have h2 : 2 ≤ m := by omega
  have h3 : 2 ≤ m + 1 := by omega
  rw [Fin.ext_iff]
  rw [val_succAbove (i := i) (x := finRotate m j), val_finRotate (n := m) h2 j,
      val_finRotate (n := m + 1) h3 i]
  have hψj := val_succAbove (i := i) (x := j)
  have hsymm := val_finRotate_symm (n := m + 1) h3 i
  have hv : (i.succAbove j).val = ((finRotate (m + 1)).symm i).val := by
    rw [h]
  rw [hsymm] at hv
  rw [hψj] at *
  split_ifs at * <;> omega

lemma add_natCast_ne_self {N : ℕ} [NeZero N] (hN : 4 ≤ N) (i : Fin N) {c : ℕ} (hc0 : 0 < c)
    (hcN : c < N) : i + (c : Fin N) ≠ i := by
  intro h
  have h1 : (c : Fin N) = 0 := by
    have := congrArg (fun t => t - i) h
    simpa [add_sub_cancel_left] using this
  have h2 := congrArg Fin.val h1
  rw [Fin.val_natCast, Nat.mod_eq_of_lt hcN, Fin.val_zero] at h2
  omega

/-! ### The edge set of the deleted arrangement -/

theorem edge_image_delete {m : ℕ} (hm : 3 ≤ m) (i : Fin (m + 1)) (f : Fin (m + 1) → ℕ)
    (hf : ∀ a b, f a = f b → a = b) :
    (Finset.univ.image
        (fun j : Fin m => ({f (i.succAbove j), f (i.succAbove (finRotate m j))} : Finset ℕ)))
      = ((Finset.univ.image (fun k : Fin (m + 1) => ({f k, f (finRotate (m + 1) k)} : Finset ℕ))).filter
          (fun e : Finset ℕ => f i ∉ e))
        ∪ ({({f (finRotate (m + 1) i), f ((finRotate (m + 1)).symm i)} : Finset ℕ)} :
            Finset (Finset ℕ)) := by
  classical
  have h2 : 2 ≤ m := by omega
  have h3 : 2 ≤ m + 1 := by omega
  ext e
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_union,
    Finset.mem_singleton]
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hj : i.succAbove j = (finRotate (m + 1)).symm i
    · right
      rw [succAbove_rot_of_eq hm i j hj, hj]
      exact Finset.pair_comm _ _
    · left
      constructor
      · exact ⟨i.succAbove j, by rw [succAbove_rot_of_ne hm i j hj]⟩
      · intro hmem
        rw [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact i.succAbove_ne j (hf _ _ h.symm)
        · exact i.succAbove_ne (finRotate m j) (hf _ _ h.symm)
  · rintro (⟨⟨k, hk⟩, hfx⟩ | he)
    · rw [← hk]
      have hkne : k ≠ i := by
        intro h; exact hfx (by rw [← hk, h]; simp)
      have hrkne : finRotate (m + 1) k ≠ i := by
        intro h; exact hfx (by rw [← hk, h]; simp)
      have hki : k ≠ (finRotate (m + 1)).symm i := by
        intro h
        exact hrkne (by rw [h, Equiv.apply_symm_apply])
      obtain ⟨j, hj⟩ := succAbove_surj i hkne
      exact ⟨j, by rw [succAbove_rot_of_ne hm i j (by rw [hj]; exact hki), hj]⟩
    · rw [he]
      have hsne : (finRotate (m + 1)).symm i ≠ i := by
        intro h
        have h2' : finRotate (m + 1) i = i := by
          have := congrArg (finRotate (m + 1)) h
          simpa using this.symm
        exact finRotate_ne_self (by omega) i h2'
      obtain ⟨j, hj⟩ := succAbove_surj i hsne
      exact ⟨j, by rw [succAbove_rot_of_eq hm i j (by rw [hj]), hj]; exact Finset.pair_comm _ _⟩

/-! ### The pair of neighbours is not an edge -/

lemma pair_not_mem_edges {m : ℕ} (hm : 3 ≤ m) (f : Fin (m + 1) → ℕ)
    (hf : ∀ a b, f a = f b → a = b) (i : Fin (m + 1)) :
    ({f (finRotate (m + 1) i), f ((finRotate (m + 1)).symm i)} : Finset ℕ) ∉
      (Finset.univ.image
        (fun k : Fin (m + 1) => ({f k, f (finRotate (m + 1) k)} : Finset ℕ))) := by
  classical
  have hn : 4 ≤ m + 1 := by omega
  have h2 : 2 ≤ m + 1 := by omega
  intro hmem
  rw [Finset.mem_image] at hmem
  obtain ⟨k, -, hk⟩ := hmem
  have hneq : finRotate (m + 1) i ≠ (finRotate (m + 1)).symm i := finRotate_ne_symm hn i
  have hk_ne_rot : f k ≠ f (finRotate (m + 1) k) :=
    fun h => finRotate_ne_self h2 k (hf _ _ h).symm
  have h1 : f k = f (finRotate (m + 1) i) ∨ f k = f ((finRotate (m + 1)).symm i) := by
    have hmem' : f k ∈ ({f (finRotate (m + 1) i), f ((finRotate (m + 1)).symm i)} : Finset ℕ) := by
      rw [← hk]; simp
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem'
  have h2' : f (finRotate (m + 1) k) = f (finRotate (m + 1) i) ∨
      f (finRotate (m + 1) k) = f ((finRotate (m + 1)).symm i) := by
    have hmem' : f (finRotate (m + 1) k) ∈
        ({f (finRotate (m + 1) i), f ((finRotate (m + 1)).symm i)} : Finset ℕ) := by
      rw [← hk]; simp
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem'
  rcases h1 with h1 | h1
  · have hk1 : k = finRotate (m + 1) i := hf _ _ h1
    rcases h2' with h2' | h2'
    · exact hk_ne_rot (h1.trans h2'.symm)
    · -- k = rot i and rot k = symm i : use values
      have hk2 : finRotate (m + 1) k = (finRotate (m + 1)).symm i := hf _ _ h2'
      have hv1 : k.val = (finRotate (m + 1) i).val := by rw [hk1]
      have hv2 : (finRotate (m + 1) k).val = ((finRotate (m + 1)).symm i).val := by rw [hk2]
      rw [val_finRotate h2] at hv1
      rw [val_finRotate h2, val_finRotate_symm h2] at hv2
      rw [hv1] at hv2
      split_ifs at hv2 <;> omega
  · have hk1 : k = (finRotate (m + 1)).symm i := hf _ _ h1
    rcases h2' with h2' | h2'
    · -- k = symm i and rot k = rot i
      have hk2 : finRotate (m + 1) k = finRotate (m + 1) i := hf _ _ h2'
      have hv1 : k.val = ((finRotate (m + 1)).symm i).val := by rw [hk1]
      have hv2 : (finRotate (m + 1) k).val = (finRotate (m + 1) i).val := by rw [hk2]
      rw [val_finRotate_symm h2] at hv1
      rw [val_finRotate h2, val_finRotate h2] at hv2
      rw [hv1] at hv2
      split_ifs at hv2 <;> omega
    · exact hk_ne_rot (h1.trans h2'.symm)

/-! ### The algebra at the maximum -/

lemma add_one_eq_of_prime {k x a b u v : ℕ} (hx : x.Prime)
    (hu : u ^ 2 + u + k = x * a) (hv : v ^ 2 + v + k = x * b)
    (hu_lt : u < x) (hv_lt : v < x) (hune : u ≠ v) :
    u + v + 1 = x := by
  have hx2 : 2 ≤ x := hx.two_le
  have hZ : ((u : ℤ) - v) * ((u : ℤ) + v + 1) = (x : ℤ) * ((a : ℤ) - b) := by
    have h1 : (u : ℤ) ^ 2 + u + k = (x : ℤ) * (a : ℤ) := by exact_mod_cast hu
    have h2 : (v : ℤ) ^ 2 + v + k = (x : ℤ) * (b : ℤ) := by exact_mod_cast hv
    linear_combination h1 - h2
  have hdvdZ : (x : ℤ) ∣ ((u : ℤ) - v) * ((u : ℤ) + v + 1) := ⟨(a : ℤ) - b, hZ⟩
  have hdvd : x ∣ ((u : ℤ) - v).natAbs * (u + v + 1) := by
    have h1 := Int.natCast_dvd.mp hdvdZ
    rw [Int.natAbs_mul] at h1
    have h2 : ((u : ℤ) + v + 1).natAbs = u + v + 1 := by
      have : ((u : ℤ) + v + 1) = ((u + v + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.natAbs_natCast]
    rwa [h2] at h1
  rcases (hx.dvd_mul).mp hdvd with h | h
  · have hlt : ((u : ℤ) - v).natAbs < x := Int.natAbs_coe_sub_coe_lt_of_lt hu_lt hv_lt
    have hzero : ((u : ℤ) - v).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt h hlt
    have huv : u = v := by
      have := Int.natAbs_eq_zero.mp hzero
      omega
    exact absurd huv hune
  · have hpos : 0 < u + v + 1 := by omega
    have hle : u + v + 1 ≤ 2 * x - 1 := by omega
    obtain ⟨c, hc⟩ := h
    have hcpos : 0 < c := by
      rcases Nat.eq_zero_or_pos c with hc0 | hc0
      · rw [hc0, Nat.mul_zero] at hc; omega
      · exact hc0
    have hc1 : c = 1 := by
      rcases Nat.lt_or_ge c 2 with hc2 | hc2
      · omega
      · exfalso
        have hle' : x * 2 ≤ x * c := Nat.mul_le_mul_left x hc2
        nlinarith
    subst hc1
    omega

lemma key_algebra {k x a b u v : ℕ} (hx : x.Prime)
    (hu : u ^ 2 + u + k = x * a) (hv : v ^ 2 + v + k = x * b)
    (hu_lt : u < x) (hv_lt : v < x) (hune : u ≠ v) :
    ∃ z : ℕ, a * b = z ^ 2 + z + k := by
  have hxuv : u + v + 1 = x := add_one_eq_of_prime hx hu hv hu_lt hv_lt hune
  have hxuvZ : (x : ℤ) = (u : ℤ) + v + 1 := by exact_mod_cast hxuv.symm
  have hk : (k : ℤ) = (u : ℤ) * v + ((a : ℤ) - u) * x := by
    have h1 : (k : ℤ) = (x : ℤ) * (a : ℤ) - (u : ℤ) ^ 2 - u := by
      have := hu
      push_cast [← this]
      linarith
    rw [hxuvZ] at h1 ⊢
    rw [h1]; ring
  have hbv : (b : ℤ) - v = (a : ℤ) - u := by
    have h1 : (k : ℤ) = (x : ℤ) * (b : ℤ) - (v : ℤ) ^ 2 - v := by
      have := hv
      push_cast [← this]
      linarith
    rw [hxuvZ] at h1
    rw [h1] at hk
    have hxpos : (0 : ℤ) < (u : ℤ) + v + 1 := by omega
    nlinarith
  have hab : (a : ℤ) * b = (k : ℤ) - ((a : ℤ) - u) + ((a : ℤ) - u) ^ 2 := by
    have hb : (b : ℤ) = v + ((a : ℤ) - u) := by linarith
    have huvZ : (u : ℤ) + v = x - 1 := by linarith
    calc (a : ℤ) * b = (u + ((a : ℤ) - u)) * (v + ((a : ℤ) - u)) := by rw [hb]; ring
      _ = (u : ℤ) * v + ((a : ℤ) - u) * (u + v) + ((a : ℤ) - u) ^ 2 := by ring
      _ = (u : ℤ) * v + ((a : ℤ) - u) * (x - 1) + ((a : ℤ) - u) ^ 2 := by rw [huvZ]
      _ = ((u : ℤ) * v + ((a : ℤ) - u) * x) - ((a : ℤ) - u) + ((a : ℤ) - u) ^ 2 := by ring
      _ = (k : ℤ) - ((a : ℤ) - u) + ((a : ℤ) - u) ^ 2 := by rw [← hk]
  set t : ℤ := (a : ℤ) - u with ht
  by_cases ht1 : 1 ≤ t
  · have ht0 : 0 ≤ t - 1 := by linarith
    refine ⟨(t - 1).toNat, ?_⟩
    have hcast : ((t - 1).toNat : ℤ) = t - 1 := Int.toNat_of_nonneg ht0
    have hz : (a : ℤ) * b = ((t - 1).toNat : ℤ) ^ 2 + ((t - 1).toNat : ℤ) + k := by
      rw [hcast]
      rw [hab]
      ring
    exact_mod_cast hz
  · have ht0 : 0 ≤ -t := by linarith
    refine ⟨(-t).toNat, ?_⟩
    have hcast : ((-t).toNat : ℤ) = -t := Int.toNat_of_nonneg ht0
    have hz : (a : ℤ) * b = ((-t).toNat : ℤ) ^ 2 + ((-t).toNat : ℤ) + k := by
      rw [hcast]
      rw [hab]
      ring
    exact_mod_cast hz

end Submission.Obl.p3__deletion

open Fin.NatCast in
theorem Submission.p3.deletion : ∀ (k : ℕ) (S : Finset ℕ) (p : Fin S.card ≃ ↥S) (i : Fin S.card) (x : ℕ), 4 ≤ S.card → (∀ j, (p j : ℕ) ≤ x) → (p i : ℕ) = x → Nat.Prime x → (∀ j, ∃ y : ℕ, (p j : ℕ) * (p (finRotate S.card j) : ℕ) = y ^ 2 + y + k) → ∃ q : Fin (S.erase x).card ≃ ↥(S.erase x), (∀ j, ∃ y : ℕ, (q j : ℕ) * (q (finRotate (S.erase x).card j) : ℕ) = y ^ 2 + y + k) ∧ (Finset.univ.image (fun j : Fin (S.erase x).card => ({((q j : ℕ)), ((q (finRotate (S.erase x).card j) : ℕ))} : Finset ℕ))) = ((Finset.univ.image (fun j : Fin S.card => ({((p j : ℕ)), ((p (finRotate S.card j) : ℕ))} : Finset ℕ))).filter (fun e : Finset ℕ => x ∉ e)) ∪ ({({((p (finRotate S.card i) : ℕ)), ((p ((finRotate S.card).symm i) : ℕ))} : Finset ℕ)} : Finset (Finset ℕ)) ∧ (Finset.univ.image (fun j : Fin S.card => ({((p j : ℕ)), ((p (finRotate S.card j) : ℕ))} : Finset ℕ))) = ((Finset.univ.image (fun j : Fin (S.erase x).card => ({((q j : ℕ)), ((q (finRotate (S.erase x).card j) : ℕ))} : Finset ℕ))).erase ({((p (finRotate S.card i) : ℕ)), ((p ((finRotate S.card).symm i) : ℕ))} : Finset ℕ)) ∪ ({({x, ((p (finRotate S.card i) : ℕ))} : Finset ℕ), ({x, ((p ((finRotate S.card).symm i) : ℕ))} : Finset ℕ)} : Finset (Finset ℕ)) := by
  intro k S
  generalize hn : S.card = n at ⊢
  intro p i x hcard hmax hpi hprime hcond
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm3 : 3 ≤ m := by omega
  have hxS : x ∈ S := by
    rw [← hpi]
    exact (p i).2
  have hErase : (S.erase x).card = m := by
    have h := Finset.card_erase_of_mem hxS
    rw [hn] at h
    omega
  rw [hErase]
  have hxpos : 0 < x := by
    have := hprime.two_le
    omega
  -- abbreviations
  set A : ℕ := (p (finRotate (m + 1) i) : ℕ) with hA
  set B : ℕ := (p ((finRotate (m + 1)).symm i) : ℕ) with hB
  -- injectivity of the labelled map
  have hf : ∀ a b : Fin (m + 1), (p a : ℕ) = (p b : ℕ) → a = b := by
    intro a b hab
    exact p.injective (Subtype.ext hab)
  -- index facts
  have hrot_ne : finRotate (m + 1) i ≠ i := Submission.Obl.p3__deletion.finRotate_ne_self (by omega) i
  have hsymm_ne : (finRotate (m + 1)).symm i ≠ i := by
    intro h
    have h2 : finRotate (m + 1) i = i := by
      have := congrArg (finRotate (m + 1)) h
      simpa using this.symm
    exact hrot_ne h2
  -- the two labels at the maximum
  obtain ⟨u, hu0⟩ := hcond i
  obtain ⟨v, hv0⟩ := hcond ((finRotate (m + 1)).symm i)
  rw [Equiv.apply_symm_apply] at hv0
  have hu : u ^ 2 + u + k = x * A := by
    rw [← hu0, hpi, hA]
  have hv : v ^ 2 + v + k = x * B := by
    rw [← hv0, hpi, hB, Nat.mul_comm]
  -- bounds
  have hAx : A < x := by
    rw [hA]
    have hle := hmax (finRotate (m + 1) i)
    have hne : (p (finRotate (m + 1) i) : ℕ) ≠ x :=
      fun he => hrot_ne (p.injective (Subtype.ext (he.trans hpi.symm)))
    omega
  have hBx : B < x := by
    rw [hB]
    have hle := hmax ((finRotate (m + 1)).symm i)
    have hne : (p ((finRotate (m + 1)).symm i) : ℕ) ≠ x :=
      fun he => hsymm_ne (p.injective (Subtype.ext (he.trans hpi.symm)))
    omega
  have hu_lt : u < x := by
    rcases lt_or_ge u x with h | h
    · exact h
    · exfalso
      have h1 : x * A < x * x := Nat.mul_lt_mul_of_pos_left hAx hxpos
      have h2 : x * x ≤ u * u := Nat.mul_le_mul h h
      have h3 : u ^ 2 ≤ x * A := by rw [← hu]; omega
      have h4 : u ^ 2 < u ^ 2 := lt_of_lt_of_le (lt_of_le_of_lt h3 h1) (by simpa [pow_two] using h2)
      exact lt_irrefl _ h4
  have hv_lt : v < x := by
    rcases lt_or_ge v x with h | h
    · exact h
    · exfalso
      have h1 : x * B < x * x := Nat.mul_lt_mul_of_pos_left hBx hxpos
      have h2 : x * x ≤ v * v := Nat.mul_le_mul h h
      have h3 : v ^ 2 ≤ x * B := by rw [← hv]; omega
      have h4 : v ^ 2 < v ^ 2 := lt_of_lt_of_le (lt_of_le_of_lt h3 h1) (by simpa [pow_two] using h2)
      exact lt_irrefl _ h4
  have hne : u ≠ v := by
    intro huv
    have h1 : x * A = x * B := by rw [← hu, ← hv, huv]
    have h2 : A = B := Nat.eq_of_mul_eq_mul_left hxpos h1
    rw [hA, hB] at h2
    exact Submission.Obl.p3__deletion.finRotate_ne_symm (by omega) i (p.injective (Subtype.ext h2))
  -- the joined edge has a nonnegative label
  obtain ⟨z, hz⟩ := Submission.Obl.p3__deletion.key_algebra hprime hu hv hu_lt hv_lt hne
  -- build q
  let qfun : Fin m → ↥(S.erase x) := fun j =>
    ⟨p (i.succAbove j), by
      rw [Finset.mem_erase]
      exact ⟨fun h => i.succAbove_ne j (p.injective (Subtype.ext (h.trans hpi.symm))),
        (p (i.succAbove j)).2⟩⟩
  have qinj : Function.Injective qfun := by
    intro a b hab
    have h1 : (qfun a : ℕ) = (qfun b : ℕ) := congrArg Subtype.val hab
    have h1' : (p (i.succAbove a) : ℕ) = (p (i.succAbove b) : ℕ) := h1
    exact Fin.succAbove_right_injective (p := i) (p.injective (Subtype.ext h1'))
  have qsurj : Function.Surjective qfun := by
    intro y
    have hyS : (y : ℕ) ∈ S := (Finset.mem_erase.mp y.2).2
    have hyx : (y : ℕ) ≠ x := (Finset.mem_erase.mp y.2).1
    set k : Fin (m + 1) := p.symm ⟨(y : ℕ), hyS⟩ with hk
    have hpk : p k = ⟨(y : ℕ), hyS⟩ := p.apply_symm_apply _
    have hkne : k ≠ i := by
      intro h
      have h1 : p i = ⟨(y : ℕ), hyS⟩ := by rw [← h]; exact hpk
      have h2 : (p i : ℕ) = (y : ℕ) := congrArg Subtype.val h1
      exact hyx (by rw [← h2, hpi])
    obtain ⟨j, hj⟩ := Submission.Obl.p3__deletion.succAbove_surj i hkne
    refine ⟨j, ?_⟩
    apply Subtype.ext
    show (p (i.succAbove j) : ℕ) = (y : ℕ)
    rw [hj]
    exact congrArg Subtype.val hpk
  let q : Fin m ≃ ↥(S.erase x) := Equiv.ofBijective qfun ⟨qinj, qsurj⟩
  have hqval : ∀ j : Fin m, (q j : ℕ) = (p (i.succAbove j) : ℕ) := fun j => rfl
  -- abbreviations for the edge sets
  set E : Finset (Finset ℕ) :=
    (Finset.univ.image (fun j : Fin (m + 1) =>
      ({((p j : ℕ)), ((p (finRotate (m + 1) j) : ℕ))} : Finset ℕ))) with hE
  set AB : Finset ℕ :=
    ({((p (finRotate (m + 1) i) : ℕ)), ((p ((finRotate (m + 1)).symm i) : ℕ))} : Finset ℕ) with hAB
  refine ⟨q, ?_, ?_, ?_⟩
  · -- q is admissible
    intro j
    by_cases hj : i.succAbove j = (finRotate (m + 1)).symm i
    · refine ⟨z, ?_⟩
      have h1 : (q j : ℕ) = B := by rw [hqval j, hj]
      have h2 : (q (finRotate m j) : ℕ) = A := by
        rw [hqval (finRotate m j), Submission.Obl.p3__deletion.succAbove_rot_of_eq hm3 i j hj]
      rw [h1, h2]
      exact (Nat.mul_comm B A).trans hz
    · obtain ⟨y, hy⟩ := hcond (i.succAbove j)
      refine ⟨y, ?_⟩
      have h2 : (q (finRotate m j) : ℕ) =
          (p (finRotate (m + 1) (i.succAbove j)) : ℕ) := by
        rw [hqval (finRotate m j), Submission.Obl.p3__deletion.succAbove_rot_of_ne hm3 i j hj]
      rw [hqval j, h2]
      exact hy
  · -- first edge-set identity
    have h := Submission.Obl.p3__deletion.edge_image_delete hm3 i (fun k : Fin (m + 1) => (p k : ℕ)) hf
    rw [hpi] at h
    rw [← hE, ← hAB] at h
    exact h
  · -- second edge-set identity
    have hAeq :
        (Finset.univ.image (fun j : Fin m =>
          ({((q j : ℕ)), ((q (finRotate m j) : ℕ))} : Finset ℕ)))
        = E.filter (fun e : Finset ℕ => x ∉ e) ∪ ({AB} : Finset (Finset ℕ)) := by
      have h := Submission.Obl.p3__deletion.edge_image_delete hm3 i (fun k : Fin (m + 1) => (p k : ℕ)) hf
      rw [hpi] at h
      rw [← hE, ← hAB] at h
      exact h
    have hAB_notin : AB ∉ E := by
      rw [hAB, hE]
      exact Submission.Obl.p3__deletion.pair_not_mem_edges hm3 (fun k : Fin (m + 1) => (p k : ℕ)) hf i
    apply Finset.Subset.antisymm
    · intro e he
      rw [hE, Finset.mem_image] at he
      obtain ⟨k, -, rfl⟩ := he
      rw [Finset.mem_union]
      by_cases hk : k = i
      · right
        rw [Finset.mem_insert, Finset.mem_singleton]
        left
        rw [hk, hpi]
      · by_cases hrk : finRotate (m + 1) k = i
        · right
          rw [Finset.mem_insert, Finset.mem_singleton]
          right
          have hk' : k = (finRotate (m + 1)).symm i := by
            have h' : finRotate (m + 1) k = finRotate (m + 1) ((finRotate (m + 1)).symm i) := by
              rw [hrk, Equiv.apply_symm_apply]
            exact (finRotate (m + 1)).injective h'
          rw [hk', Equiv.apply_symm_apply, hpi, hB]
          exact Finset.pair_comm _ _
        · left
          rw [Finset.mem_erase]
          constructor
          · intro heq
            apply hAB_notin
            rw [← heq, hE]
            exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
          · rw [hAeq, Finset.mem_union]
            left
            rw [Finset.mem_filter]
            constructor
            · rw [hE]
              exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
            · intro hmem
              rw [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h | h
              · exact hk (p.injective (Subtype.ext (h.symm.trans hpi.symm)))
              · exact hrk (p.injective (Subtype.ext (h.symm.trans hpi.symm)))
    · intro e he
      rw [Finset.mem_union] at he
      rcases he with he | he
      · rw [Finset.mem_erase] at he
        obtain ⟨hene, heEq⟩ := he
        rw [hAeq, Finset.mem_union] at heEq
        rcases heEq with h | h
        · exact (Finset.mem_filter.mp h).1
        · rw [Finset.mem_singleton] at h
          exact absurd h hene
      · rw [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with he | he
        · rw [he, hE]
          refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
          rw [hpi]
        · rw [he, hE]
          refine Finset.mem_image.mpr ⟨(finRotate (m + 1)).symm i, Finset.mem_univ _, ?_⟩
          rw [Equiv.apply_symm_apply, hpi, hB]
          exact Finset.pair_comm _ _
