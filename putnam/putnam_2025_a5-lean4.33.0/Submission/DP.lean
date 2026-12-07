import Mathlib
import Submission.Alg

set_option autoImplicit false

open Finset

namespace Submission.DP

open Submission.Alg

/-! ## Patterns and the rank distribution of the last value -/

/-- `Pat m w σ` says that the permutation `σ` of `Fin (m+1)` has up/down pattern `w`. -/
def Pat (m : ℕ) (w : Fin m → Bool) (σ : Fin (m + 1) → Fin (m + 1)) : Prop :=
  ∀ i : Fin m, (w i = true ↔ σ i.castSucc < σ i.succ)

instance decidablePat (m : ℕ) (w : Fin m → Bool) (σ : Fin (m + 1) → Fin (m + 1)) :
    Decidable (Pat m w σ) :=
  inferInstanceAs (Decidable (∀ i : Fin m, (w i = true ↔ σ i.castSucc < σ i.succ)))

/-- Number of permutations of `Fin (m+1)` with pattern `w` and last value `k`. -/
noncomputable def cnt (m : ℕ) (w : Fin m → Bool) (k : ℕ) : ℕ :=
  (univ.filter (fun σ : Equiv.Perm (Fin (m + 1)) =>
    Pat m w σ ∧ (σ (Fin.last m)).val = k)).card

/-- Number of permutations of `Fin (m+1)` with pattern `w`. -/
noncomputable def cntAll (m : ℕ) (w : Fin m → Bool) : ℕ :=
  (univ.filter (fun σ : Equiv.Perm (Fin (m + 1)) => Pat m w σ)).card

lemma cnt_eq (m : ℕ) (w : Fin m → Bool) (k : ℕ) :
    cnt m w k = (univ.filter (fun σ : Equiv.Perm (Fin (m + 1)) =>
      Pat m w σ ∧ (σ (Fin.last m)).val = k)).card := rfl

lemma cntAll_eq (m : ℕ) (w : Fin m → Bool) :
    cntAll m w = (univ.filter (fun σ : Equiv.Perm (Fin (m + 1)) => Pat m w σ)).card := rfl

lemma cnt_eq_zero {m : ℕ} {w : Fin m → Bool} {k : ℕ} (hk : m + 1 ≤ k) : cnt m w k = 0 := by
  rw [cnt_eq, card_eq_zero, filter_eq_empty_iff]
  intro σ _
  rintro ⟨_, hv⟩
  exact absurd (σ (Fin.last m)).isLt (by omega)

lemma cnt_fiber {m : ℕ} (w : Fin m → Bool) :
    cntAll m w = ∑ k ∈ range (m + 1), cnt m w k := by
  rw [cntAll_eq,
    card_eq_sum_card_fiberwise
      (f := fun σ : Equiv.Perm (Fin (m + 1)) => (σ (Fin.last m)).val)
      (s := univ.filter fun σ => Pat m w σ) (t := range (m + 1))
      (fun x hx => by
        simp only [mem_coe, mem_filter, mem_univ, true_and, mem_range] at hx ⊢
        exact (x (Fin.last m)).isLt)]
  refine sum_congr rfl fun k _ => ?_
  rw [cnt_eq]
  congr 1
  ext σ
  simp only [mem_filter, mem_univ, true_and]

lemma card_fiber_lt (m : ℕ) (w : Fin m → Bool) (k : ℕ) :
    (univ.filter (fun f : Equiv.Perm (Fin (m + 1)) =>
      Pat m w f ∧ (f (Fin.last m)).val < k)).card = ∑ j ∈ range k, cnt m w j := by
  rw [card_eq_sum_card_fiberwise
    (f := fun f : Equiv.Perm (Fin (m + 1)) => (f (Fin.last m)).val)
    (s := univ.filter fun f => Pat m w f ∧ (f (Fin.last m)).val < k)
    (t := range k)
    (fun x hx => by
      simp only [mem_coe, mem_filter, mem_univ, true_and, mem_range] at hx ⊢
      exact hx.2)]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < k := by simpa using hj
  rw [cnt_eq]
  congr 1
  ext f
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩

lemma card_fiber_ge (m : ℕ) (w : Fin m → Bool) (k : ℕ) :
    (univ.filter (fun f : Equiv.Perm (Fin (m + 1)) =>
      Pat m w f ∧ k ≤ (f (Fin.last m)).val)).card = ∑ j ∈ Ico k (m + 1), cnt m w j := by
  rw [card_eq_sum_card_fiberwise
    (f := fun f : Equiv.Perm (Fin (m + 1)) => (f (Fin.last m)).val)
    (s := univ.filter fun f => Pat m w f ∧ k ≤ (f (Fin.last m)).val)
    (t := Ico k (m + 1))
    (fun x hx => by
      simp only [mem_coe, mem_filter, mem_univ, true_and, mem_Ico] at hx ⊢
      exact ⟨hx.2, (x (Fin.last m)).isLt⟩)]
  refine sum_congr rfl fun j hj => ?_
  have hj' : k ≤ j := (mem_Ico.mp hj).1
  rw [cnt_eq]
  congr 1
  ext f
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩

/-! ## The insertion map -/

lemma succAbove_lt_succAbove_iff {n : ℕ} (k : Fin (n + 1)) (a b : Fin n) :
    k.succAbove a < k.succAbove b ↔ a < b := by
  by_cases ha : a.castSucc < k
  · rw [Fin.succAbove_of_castSucc_lt k a ha]
    by_cases hb : b.castSucc < k
    · rw [Fin.succAbove_of_castSucc_lt k b hb, Fin.castSucc_lt_castSucc_iff]
    · rw [Fin.succAbove_of_le_castSucc k b (not_lt.mp hb)]
      have ha' : a.val < k.val := ha
      have hb' : ¬ (b.val < k.val) := hb
      show a.val < b.val + 1 ↔ a.val < b.val
      omega
  · rw [Fin.succAbove_of_le_castSucc k a (not_lt.mp ha)]
    by_cases hb : b.castSucc < k
    · rw [Fin.succAbove_of_castSucc_lt k b hb]
      have ha' : ¬ (a.val < k.val) := ha
      have hb' : b.val < k.val := hb
      show a.val + 1 < b.val ↔ a.val < b.val
      omega
    · rw [Fin.succAbove_of_le_castSucc k b (not_lt.mp hb), Fin.succ_lt_succ_iff]

/-- Insert the value `k` at the end of the function `f`. -/
def psiFun {m : ℕ} (k : Fin (m + 2)) (f : Fin (m + 1) → Fin (m + 1)) : Fin (m + 2) → Fin (m + 2) :=
  Fin.lastCases k (fun i => k.succAbove (f i))

lemma psiFun_last {m : ℕ} (k : Fin (m + 2)) (f : Fin (m + 1) → Fin (m + 1)) :
    psiFun k f (Fin.last (m + 1)) = k :=
  Fin.lastCases_last

lemma psiFun_castSucc {m : ℕ} (k : Fin (m + 2)) (f : Fin (m + 1) → Fin (m + 1))
    (i : Fin (m + 1)) : psiFun k f i.castSucc = k.succAbove (f i) :=
  Fin.lastCases_castSucc i

lemma psiFun_injective {m : ℕ} (k : Fin (m + 2)) : Function.Injective (psiFun k) := by
  intro f g h
  funext i
  have h1 : k.succAbove (f i) = k.succAbove (g i) := by
    have h2 := congrFun h i.castSucc
    rwa [psiFun_castSucc, psiFun_castSucc] at h2
  exact Fin.succAbove_right_injective h1

lemma psiFun_bijective {m : ℕ} (k : Fin (m + 2)) (f : Equiv.Perm (Fin (m + 1))) :
    Function.Bijective (psiFun k f) := by
  constructor
  · intro x y hxy
    induction x using Fin.lastCases with
    | last =>
      induction y using Fin.lastCases with
      | last => rfl
      | cast y' =>
        exfalso
        have h := hxy
        rw [psiFun_last, psiFun_castSucc] at h
        exact Fin.succAbove_ne k (f y') h.symm
    | cast x' =>
      induction y using Fin.lastCases with
      | last =>
        exfalso
        have h := hxy
        rw [psiFun_last, psiFun_castSucc] at h
        exact Fin.succAbove_ne k (f x') h
      | cast y' =>
        have h := hxy
        rw [psiFun_castSucc, psiFun_castSucc] at h
        rw [f.injective (Fin.succAbove_right_injective h)]
  · intro y
    by_cases hy : y = k
    · exact ⟨Fin.last (m + 1), by rw [psiFun_last, hy]⟩
    · obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq (y := k) (x := y) hy
      exact ⟨(f.symm z).castSucc, by rw [psiFun_castSucc, Equiv.apply_symm_apply, hz]⟩

/-- The permutation obtained by inserting the value `k` at the end of `f`. -/
noncomputable def psi {m : ℕ} (k : Fin (m + 2)) (f : Equiv.Perm (Fin (m + 1))) :
    Equiv.Perm (Fin (m + 2)) :=
  Equiv.ofBijective (psiFun k f) (psiFun_bijective k f)

lemma psi_apply {m : ℕ} (k : Fin (m + 2)) (f : Equiv.Perm (Fin (m + 1))) :
    ⇑(psi k f) = psiFun k f :=
  funext fun a => Equiv.ofBijective_apply _ _ a

lemma psi_castSucc {m : ℕ} (k : Fin (m + 2)) (f : Equiv.Perm (Fin (m + 1))) (i : Fin (m + 1)) :
    psi k f i.castSucc = k.succAbove (f i) := by
  rw [psi_apply]
  exact psiFun_castSucc k f i

lemma psi_last {m : ℕ} (k : Fin (m + 2)) (f : Equiv.Perm (Fin (m + 1))) :
    psi k f (Fin.last (m + 1)) = k := by
  rw [psi_apply]
  exact psiFun_last k f

lemma psi_injective {m : ℕ} (k : Fin (m + 2)) : Function.Injective (psi k) := by
  intro f g h
  have h' : psiFun k (⇑f) = psiFun k (⇑g) := by
    have h2 := congrArg (fun e : Equiv.Perm (Fin (m + 2)) => (⇑e : Fin (m + 2) → Fin (m + 2))) h
    rwa [psi_apply, psi_apply] at h2
  exact Equiv.ext fun i => congrFun (psiFun_injective k h') i

/-! ## The inverse of the insertion map -/

lemma exists_castSucc_of_ne_last {n : ℕ} {z : Fin (n + 1)} (h : z ≠ Fin.last n) :
    ∃ x : Fin n, z = x.castSucc := by
  induction z using Fin.lastCases with
  | last => exact absurd rfl h
  | cast x => exact ⟨x, rfl⟩

/-- Delete the value `k` from `Fin (m+2)`, keeping the order. -/
noncomputable def del {m : ℕ} (k : Fin (m + 2)) (x : Fin (m + 2)) (hx : x ≠ k) : Fin (m + 1) :=
  if h : k = 0 then x.pred (fun h0 => hx (by rw [h0, h]))
  else (k.pred h).predAbove x

lemma succAbove_del {m : ℕ} (k : Fin (m + 2)) (x : Fin (m + 2)) (hx : x ≠ k) :
    k.succAbove (del k x hx) = x := by
  unfold del
  by_cases h : k = 0
  · rw [dif_pos h]
    have hk : k.succAbove = Fin.succ := by rw [h]; exact Fin.succAbove_zero
    rw [hk]
    exact Fin.succ_pred x _
  · rw [dif_neg h]
    have hx' : x ≠ (k.pred h).succ := by rw [Fin.succ_pred k h]; exact hx
    have h2 := Fin.succ_succAbove_predAbove hx'
    rwa [Fin.succ_pred k h] at h2

noncomputable def psiInvFun {m : ℕ} (k : Fin (m + 2)) (σ : Equiv.Perm (Fin (m + 2)))
    (hσ : σ (Fin.last (m + 1)) = k) : Fin (m + 1) → Fin (m + 1) :=
  fun i => del k (σ i.castSucc) (fun h => by
    have h2 : i.castSucc = Fin.last (m + 1) := σ.injective (h.trans hσ.symm)
    exact absurd h2 (ne_of_lt (Fin.castSucc_lt_last i)))

lemma psiFun_psiInvFun {m : ℕ} (k : Fin (m + 2)) (σ : Equiv.Perm (Fin (m + 2)))
    (hσ : σ (Fin.last (m + 1)) = k) : psiFun k (psiInvFun k σ hσ) = ⇑σ := by
  funext x
  induction x using Fin.lastCases with
  | last => rw [psiFun_last]; exact hσ.symm
  | cast i => rw [psiFun_castSucc]; exact succAbove_del k (σ i.castSucc) _

lemma psiInvFun_bijective {m : ℕ} (k : Fin (m + 2)) (σ : Equiv.Perm (Fin (m + 2)))
    (hσ : σ (Fin.last (m + 1)) = k) : Function.Bijective (psiInvFun k σ hσ) := by
  have hspec := psiFun_psiInvFun k σ hσ
  constructor
  · intro a b hab
    refine Fin.castSucc_injective (m + 1) (σ.injective ?_)
    rw [← congrFun hspec a.castSucc, ← congrFun hspec b.castSucc, psiFun_castSucc,
      psiFun_castSucc, hab]
  · intro y
    have hy : σ.symm (k.succAbove y) ≠ Fin.last (m + 1) := by
      intro h
      have h2 : σ (Fin.last (m + 1)) = k.succAbove y := by rw [← h, Equiv.apply_symm_apply]
      rw [hσ] at h2
      exact Fin.succAbove_ne k y h2.symm
    obtain ⟨x, hx⟩ := exists_castSucc_of_ne_last hy
    refine ⟨x, ?_⟩
    have h3 : σ x.castSucc = k.succAbove y := by rw [← hx, Equiv.apply_symm_apply]
    have h4 : k.succAbove (psiInvFun k σ hσ x) = k.succAbove y := by
      rw [← h3]
      exact succAbove_del k (σ x.castSucc) _
    exact Fin.succAbove_right_injective h4

noncomputable def psiInv {m : ℕ} (k : Fin (m + 2)) (σ : Equiv.Perm (Fin (m + 2)))
    (hσ : σ (Fin.last (m + 1)) = k) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (psiInvFun k σ hσ) (psiInvFun_bijective k σ hσ)

lemma psiInv_apply {m : ℕ} (k : Fin (m + 2)) (σ : Equiv.Perm (Fin (m + 2)))
    (hσ : σ (Fin.last (m + 1)) = k) : ⇑(psiInv k σ hσ) = psiInvFun k σ hσ :=
  funext fun a => Equiv.ofBijective_apply _ _ a

lemma psi_psiInv {m : ℕ} (k : Fin (m + 2)) (σ : Equiv.Perm (Fin (m + 2)))
    (hσ : σ (Fin.last (m + 1)) = k) : psi k (psiInv k σ hσ) = σ := by
  refine Equiv.ext fun x => ?_
  rw [psi_apply, psiInv_apply]
  exact congrFun (psiFun_psiInvFun k σ hσ) x

/-- The inverse of `psi`, made independent of the proof of `σ (last) = k`. -/
noncomputable def psiInvOf {m : ℕ} (k : Fin (m + 2)) (σ : Equiv.Perm (Fin (m + 2))) :
    Equiv.Perm (Fin (m + 1)) :=
  if h : σ (Fin.last (m + 1)) = k then psiInv k σ h else 1

lemma psiInvOf_eq {m : ℕ} (k : Fin (m + 2)) (σ : Equiv.Perm (Fin (m + 2)))
    (h : σ (Fin.last (m + 1)) = k) : psiInvOf k σ = psiInv k σ h :=
  dif_pos h

lemma psi_psiInvOf {m : ℕ} (k : Fin (m + 2)) (σ : Equiv.Perm (Fin (m + 2)))
    (h : σ (Fin.last (m + 1)) = k) : psi k (psiInvOf k σ) = σ := by
  rw [psiInvOf_eq k σ h]
  exact psi_psiInv k σ h

/-! ## The pattern transfer -/

lemma pat_psi {m : ℕ} (w : Fin (m + 1) → Bool) (k : Fin (m + 2)) (f : Equiv.Perm (Fin (m + 1))) :
    Pat (m + 1) w (psi k f) ↔
      Pat m (Fin.init w) f ∧ (w (Fin.last m) = true ↔ (f (Fin.last m)).val < k.val) := by
  have key : ∀ i : Fin m,
      (psi k f (i.castSucc.castSucc) < psi k f (i.castSucc.succ) ↔ f i.castSucc < f i.succ) := by
    intro i
    rw [psi_castSucc, show (i.castSucc : Fin (m + 1)).succ = i.succ.castSucc from
      (Fin.castSucc_succ i).symm, psi_castSucc]
    exact succAbove_lt_succAbove_iff k (f i.castSucc) (f i.succ)
  have keylast : (psi k f ((Fin.last m).castSucc) < psi k f ((Fin.last m).succ) ↔
      (f (Fin.last m)).val < k.val) := by
    rw [psi_castSucc, show (Fin.last m).succ = Fin.last (m + 1) from Fin.succ_last m, psi_last,
      Fin.succAbove_lt_iff_castSucc_lt]
    rfl
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · show w i.castSucc = true ↔ f i.castSucc < f i.succ
      rw [← key i]
      exact h i.castSucc
    · rw [← keylast]
      exact h (Fin.last m)
  · rintro ⟨h1, h2⟩ i
    induction i using Fin.lastCases with
    | cast i =>
      rw [key i]
      exact h1 i
    | last =>
      rw [keylast]
      exact h2

/-! ## The counting recursion (peeling the last letter) -/

lemma cnt_succ (m : ℕ) (w : Fin (m + 1) → Bool) (k : ℕ) (hk : k < m + 2) :
    cnt (m + 1) w k
      = (if w (Fin.last m) then Atr else Dtr (m + 1)) (fun j => cnt m (Fin.init w) j) k := by
  set k' : Fin (m + 2) := ⟨k, hk⟩ with hk'
  have hkval : k'.val = k := by rw [hk']
  have hmain : cnt (m + 1) w k
      = (univ.filter (fun f : Equiv.Perm (Fin (m + 1)) =>
          Pat m (Fin.init w) f ∧ (w (Fin.last m) = true ↔ (f (Fin.last m)).val < k))).card := by
    rw [cnt_eq]
    refine card_bij (fun σ _ => psiInvOf k' σ) ?_ ?_ ?_
    · intro σ hσ
      have hσ' := (mem_filter.mp hσ).2
      have hlast : σ (Fin.last (m + 1)) = k' := Fin.ext (by rw [hσ'.2, hkval])
      simp only [mem_filter, mem_univ, true_and]
      rw [psiInvOf_eq k' σ hlast]
      have h := (pat_psi w k' (psiInv k' σ hlast)).mp (by
        rw [psi_psiInv k' σ hlast]
        exact hσ'.1)
      rwa [hkval] at h
    · intro σ₁ h₁ σ₂ h₂ heq
      have h1' := (mem_filter.mp h₁).2
      have h2' := (mem_filter.mp h₂).2
      have hl₁ : σ₁ (Fin.last (m + 1)) = k' := Fin.ext (by rw [h1'.2, hkval])
      have hl₂ : σ₂ (Fin.last (m + 1)) = k' := Fin.ext (by rw [h2'.2, hkval])
      rw [psiInvOf_eq k' σ₁ hl₁, psiInvOf_eq k' σ₂ hl₂] at heq
      have h := congrArg (psi k') heq
      rwa [psi_psiInv k' σ₁ hl₁, psi_psiInv k' σ₂ hl₂] at h
    · intro f hf
      have hf' := (mem_filter.mp hf).2
      refine ⟨psi k' f, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        exact ⟨(pat_psi w k' f).mpr ⟨hf'.1, by rw [hkval]; exact hf'.2⟩,
          by rw [psi_last, hkval]⟩
      · rw [psiInvOf_eq k' (psi k' f) (psi_last k' f)]
        exact psi_injective k' (psi_psiInv k' (psi k' f) (psi_last k' f))
  rw [hmain]
  by_cases hw : w (Fin.last m) = true
  · rw [if_pos hw]
    have h1 : (univ.filter (fun f : Equiv.Perm (Fin (m + 1)) =>
          Pat m (Fin.init w) f ∧ (w (Fin.last m) = true ↔ (f (Fin.last m)).val < k))).card
        = (univ.filter (fun f : Equiv.Perm (Fin (m + 1)) =>
          Pat m (Fin.init w) f ∧ (f (Fin.last m)).val < k)).card := by
      congr 1
      ext f
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨h.1, h.2.mp hw⟩, fun h => ⟨h.1, ⟨fun _ => h.2, fun _ => hw⟩⟩⟩
    rw [h1, card_fiber_lt]
    rfl
  · rw [if_neg hw]
    have h1 : (univ.filter (fun f : Equiv.Perm (Fin (m + 1)) =>
          Pat m (Fin.init w) f ∧ (w (Fin.last m) = true ↔ (f (Fin.last m)).val < k))).card
        = (univ.filter (fun f : Equiv.Perm (Fin (m + 1)) =>
          Pat m (Fin.init w) f ∧ k ≤ (f (Fin.last m)).val)).card := by
      congr 1
      ext f
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by have := mt h2.mpr hw; omega⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, ⟨fun h => absurd h hw, fun _ => by omega⟩⟩
    rw [h1, card_fiber_ge, sum_Ico_eq_sum_range]
    rfl

/-! ## The state transfer peels the last letter -/

lemma E_init (r : ℕ) : ∀ (j : ℕ) (w : Fin (r + 1) → Bool) (e : ℕ → ℕ),
    E (r + 1) w j e = (if w (Fin.last r) then Atr else Dtr (j + r)) (E r (Fin.init w) j e) := by
  induction r with
  | zero =>
    intro j w e
    rw [show E 1 w j e = (if w 0 then Atr else Dtr j) e from rfl]
    rw [show E 0 (Fin.init w) j e = e from rfl]
    rw [show Fin.last 0 = (0 : Fin 1) from rfl, show j + 0 = j from rfl]
  | succ r ih =>
    intro j w e
    have hL : E (r + 2) w j e
        = (if (Fin.tail w) (Fin.last r) then Atr else Dtr ((j + 1) + r))
            (E r (Fin.init (Fin.tail w)) (j + 1) ((if w 0 then Atr else Dtr j) e)) := by
      rw [show E (r + 2) w j e
          = E (r + 1) (Fin.tail w) (j + 1) ((if w 0 then Atr else Dtr j) e) from rfl]
      exact ih (j + 1) (Fin.tail w) ((if w 0 then Atr else Dtr j) e)
    have hR : (if w (Fin.last (r + 1)) then Atr else Dtr (j + (r + 1)))
          (E (r + 1) (Fin.init w) j e)
        = (if w (Fin.last (r + 1)) then Atr else Dtr (j + (r + 1)))
            (E r (Fin.tail (Fin.init w)) (j + 1) ((if (Fin.init w) 0 then Atr else Dtr j) e)) := by
      rw [show E (r + 1) (Fin.init w) j e
          = E r (Fin.tail (Fin.init w)) (j + 1)
              ((if (Fin.init w) 0 then Atr else Dtr j) e) from rfl]
    rw [hL, hR]
    have htail : (Fin.tail w) (Fin.last r) = w (Fin.last (r + 1)) := by
      show w ((Fin.last r).succ) = w (Fin.last (r + 1))
      rw [Fin.succ_last]
    have hlen : (j + 1) + r = j + (r + 1) := by omega
    have hinit : Fin.init (Fin.tail w) = Fin.tail (Fin.init w) := by
      funext i
      show w (i.castSucc.succ) = w (i.succ.castSucc)
      rw [Fin.castSucc_succ]
    rw [htail, hlen, hinit]
    rfl

/-! ## The state transfer computes the rank distribution -/

lemma Atr_congr {N k : ℕ} {f g : ℕ → ℕ} (h : ∀ i, i < N → f i = g i) (_hk : k ≤ N) :
    Atr f k = Atr g k := by
  unfold Atr
  exact sum_congr rfl fun i hi => h i (by simp only [mem_range] at hi; omega)

lemma Dtr_congr {j N k : ℕ} {f g : ℕ → ℕ} (h : ∀ i, i < N → f i = g i) (hj : j ≤ N)
    (_hk : k ≤ N) : Dtr j f k = Dtr j g k := by
  unfold Dtr
  exact sum_congr rfl fun i hi => h (k + i) (by simp only [mem_range] at hi; omega)

lemma E_eq_cnt (m : ℕ) : ∀ (w : Fin m → Bool) (k : ℕ), k < m + 1 →
    E m w 1 (fun _ => 1) k = cnt m w k := by
  induction m with
  | zero =>
    intro w k hk
    have hk0 : k = 0 := by omega
    subst hk0
    rw [show E 0 w 1 (fun _ => 1) 0 = 1 from rfl, cnt_eq]
    have huniv : (univ.filter (fun σ : Equiv.Perm (Fin (0 + 1)) =>
        Pat 0 w σ ∧ (σ (Fin.last 0)).val = 0)) = univ := by
      ext σ
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun _ => trivial, fun _ => ⟨fun i => Fin.elim0 i,
        by have := (σ (Fin.last 0)).isLt; omega⟩⟩
    rw [huniv, card_univ, Fintype.card_perm, Fintype.card_fin]
    norm_num
  | succ m ih =>
    intro w k hk
    rw [E_init m 1 w (fun _ => 1)]
    rw [show 1 + m = m + 1 from by omega]
    by_cases hw : w (Fin.last m) = true
    · rw [if_pos hw]
      have hc : Atr (E m (Fin.init w) 1 (fun _ => 1)) k
          = Atr (fun j => cnt m (Fin.init w) j) k :=
        Atr_congr (N := m + 1) (fun j hj => ih (Fin.init w) j hj) (by omega)
      rw [hc, cnt_succ m w k hk, if_pos hw]
    · rw [if_neg hw]
      have hc : Dtr (m + 1) (E m (Fin.init w) 1 (fun _ => 1)) k
          = Dtr (m + 1) (fun j => cnt m (Fin.init w) j) k :=
        Dtr_congr (N := m + 1) (fun j hj => ih (Fin.init w) j hj) (by omega) (by omega)
      rw [hc, cnt_succ m w k hk, if_neg hw]

end Submission.DP
