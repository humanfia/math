import ChallengeDeps
import Submission.Helpers
open Imo2023P4

namespace Submission

private abbrev Idx : Type := ↥(Finset.Icc 1 2023)

private def F (k : ℕ) : Finset Idx :=
  Finset.univ.filter (fun i : Idx => (i : ℕ) ≤ k)

private def S (x : Idx → ℝ) (k : ℕ) : ℝ := ∑ i ∈ F k, x i

private noncomputable def T (x : Idx → ℝ) (k : ℕ) : ℝ := ∑ i ∈ F k, (1 / x i)

private noncomputable def G (x : Idx → ℝ) (k : ℕ) : ℝ := Real.sqrt (S x k * T x k)

private def nxt (k : ℕ) (hk : k + 1 ≤ 2023) : Idx :=
  ⟨k + 1, by simp only [Finset.mem_Icc]; exact ⟨by omega, hk⟩⟩

private def oneIdx : Idx := ⟨1, by simp [Finset.mem_Icc]⟩

private lemma mem_F {k : ℕ} {i : Idx} : i ∈ F k ↔ (i : ℕ) ≤ k := by
  simp [F]

private lemma F_zero : F 0 = ∅ := by
  ext i
  simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false, not_le]
  exact (Finset.mem_Icc.mp i.2).1

private lemma F_2023 : F 2023 = Finset.univ := by
  ext i
  simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun _ => trivial, fun _ => (Finset.mem_Icc.mp i.2).2⟩

private lemma F_succ {k : ℕ} (hk : k + 1 ≤ 2023) :
    F (k + 1) = insert (nxt k hk) (F k) := by
  ext i
  rw [mem_F, Finset.mem_insert, mem_F]
  constructor
  · intro h
    by_cases hle : (i : ℕ) ≤ k
    · exact Or.inr hle
    · left
      apply Subtype.ext
      have h1 : 1 ≤ (i : ℕ) := (Finset.mem_Icc.mp i.2).1
      show (i : ℕ) = k + 1
      omega
  · rintro (h | h)
    · subst h
      exact le_refl _
    · omega

private lemma one_mem_F {k : ℕ} (hk : 1 ≤ k) : oneIdx ∈ F k := by
  rw [mem_F]
  exact hk

private lemma S_succ {x : Idx → ℝ} {k : ℕ} (hk : k + 1 ≤ 2023) :
    S x (k + 1) = S x k + x (nxt k hk) := by
  have hz : nxt k hk ∉ F k := by
    rw [mem_F]
    show ¬ (k + 1 ≤ k)
    omega
  unfold S
  rw [F_succ hk, Finset.sum_insert hz, add_comm]

private lemma T_succ {x : Idx → ℝ} {k : ℕ} (hk : k + 1 ≤ 2023) :
    T x (k + 1) = T x k + 1 / x (nxt k hk) := by
  have hz : nxt k hk ∉ F k := by
    rw [mem_F]
    show ¬ (k + 1 ≤ k)
    omega
  unfold T
  rw [F_succ hk, Finset.sum_insert hz, add_comm]

private lemma S_nonneg {x : Idx → ℝ} (hxp : ∀ i, 0 < x i) (k : ℕ) : 0 ≤ S x k := by
  unfold S
  exact Finset.sum_nonneg fun i _ => le_of_lt (hxp i)

private lemma T_nonneg {x : Idx → ℝ} (hxp : ∀ i, 0 < x i) (k : ℕ) : 0 ≤ T x k := by
  unfold T
  exact Finset.sum_nonneg fun i _ => le_of_lt (one_div_pos.mpr (hxp i))

private lemma T_pos {x : Idx → ℝ} (hxp : ∀ i, 0 < x i) {k : ℕ} (hk : 1 ≤ k) :
    0 < T x k := by
  have hmem : oneIdx ∈ F k := one_mem_F hk
  have hle : 1 / x oneIdx ≤ T x k := by
    unfold T
    exact Finset.single_le_sum (fun i _ => le_of_lt (one_div_pos.mpr (hxp i))) hmem
  have hpos : 0 < 1 / x oneIdx := one_div_pos.mpr (hxp oneIdx)
  linarith

private lemma a_eq_G {x : Idx → ℝ} (n : Idx) : a x n = G x (n : ℕ) := by
  unfold a G S T F
  rfl

private lemma amgm {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    2 * Real.sqrt (u * v) ≤ u + v := by
  have h2 : 0 ≤ (u - v) ^ 2 := sq_nonneg _
  have hsq : u * v ≤ ((u + v) / 2) ^ 2 := by nlinarith
  have h := (Real.sqrt_le_left (by linarith : (0 : ℝ) ≤ (u + v) / 2)).mpr hsq
  linarith

private lemma amgm_eq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : u + v = 2 * Real.sqrt (u * v)) : u = v := by
  have h2 : 0 ≤ (u - v) ^ 2 := sq_nonneg _
  have hs : Real.sqrt (u * v) ^ 2 = u * v := Real.sq_sqrt (mul_nonneg hu hv)
  have hsq : (u + v) ^ 2 = 4 * (u * v) := by
    rw [h]
    nlinarith [hs]
  have hzero : (u - v) ^ 2 = 0 := by nlinarith
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)

private lemma G_succ_ge {x : Idx → ℝ} (hxp : ∀ i, 0 < x i) {k : ℕ}
    (hk : k + 1 ≤ 2023) : G x k + 1 ≤ G x (k + 1) := by
  have hS := S_succ (x := x) hk
  have hT := T_succ (x := x) hk
  have hSk : 0 ≤ S x k := S_nonneg hxp k
  have hTk : 0 ≤ T x k := T_nonneg hxp k
  have hz : 0 < x (nxt k hk) := hxp _
  have hxz : x (nxt k hk) ≠ 0 := ne_of_gt hz
  have hxS : 0 ≤ S x k / x (nxt k hk) := div_nonneg hSk (le_of_lt hz)
  have hxT : 0 ≤ x (nxt k hk) * T x k := mul_nonneg (le_of_lt hz) hTk
  have hprod : (S x k / x (nxt k hk)) * (x (nxt k hk) * T x k) = S x k * T x k := by
    field_simp
  have ham := amgm hxS hxT
  rw [hprod] at ham
  have hexp : S x (k + 1) * T x (k + 1) =
      S x k * T x k + (S x k / x (nxt k hk) + x (nxt k hk) * T x k) + 1 := by
    rw [hS, hT]
    field_simp
    ring
  have hs : Real.sqrt (S x k * T x k) ^ 2 = S x k * T x k :=
    Real.sq_sqrt (mul_nonneg hSk hTk)
  have hmain : (Real.sqrt (S x k * T x k) + 1) ^ 2 ≤
      S x k * T x k + (S x k / x (nxt k hk) + x (nxt k hk) * T x k) + 1 := by
    nlinarith [hs, ham]
  have hnn : 0 ≤ Real.sqrt (S x k * T x k) + 1 := by positivity
  rw [show G x k = Real.sqrt (S x k * T x k) from rfl,
      show G x (k + 1) = Real.sqrt (S x (k + 1) * T x (k + 1)) from rfl, hexp]
  calc Real.sqrt (S x k * T x k) + 1
      = Real.sqrt ((Real.sqrt (S x k * T x k) + 1) ^ 2) := by rw [Real.sqrt_sq hnn]
    _ ≤ Real.sqrt (S x k * T x k + (S x k / x (nxt k hk) + x (nxt k hk) * T x k) + 1) :=
        Real.sqrt_le_sqrt hmain

private lemma G_succ_eq {x : Idx → ℝ} (hxp : ∀ i, 0 < x i) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k + 1 ≤ 2023) (heq : G x (k + 1) = G x k + 1) :
    (x (nxt k hk)) ^ 2 = S x k / T x k := by
  have hS := S_succ (x := x) hk
  have hT := T_succ (x := x) hk
  have hSk : 0 ≤ S x k := S_nonneg hxp k
  have hTk : 0 ≤ T x k := T_nonneg hxp k
  have hTkpos : 0 < T x k := T_pos hxp hk1
  have hz : 0 < x (nxt k hk) := hxp _
  have hxz : x (nxt k hk) ≠ 0 := ne_of_gt hz
  have hxS : 0 ≤ S x k / x (nxt k hk) := div_nonneg hSk (le_of_lt hz)
  have hxT : 0 ≤ x (nxt k hk) * T x k := mul_nonneg (le_of_lt hz) hTk
  have hprod : (S x k / x (nxt k hk)) * (x (nxt k hk) * T x k) = S x k * T x k := by
    field_simp
  have hexp : S x (k + 1) * T x (k + 1) =
      S x k * T x k + (S x k / x (nxt k hk) + x (nxt k hk) * T x k) + 1 := by
    rw [hS, hT]
    field_simp
    ring
  have hsq1 : G x (k + 1) ^ 2 = S x (k + 1) * T x (k + 1) :=
    Real.sq_sqrt (mul_nonneg (S_nonneg hxp (k + 1)) (T_nonneg hxp (k + 1)))
  have hsq2 : (G x k + 1) ^ 2 = S x k * T x k + 2 * Real.sqrt (S x k * T x k) + 1 := by
    have hs : Real.sqrt (S x k * T x k) ^ 2 = S x k * T x k :=
      Real.sq_sqrt (mul_nonneg hSk hTk)
    rw [show G x k = Real.sqrt (S x k * T x k) from rfl]
    nlinarith [hs]
  have hkey : S x k / x (nxt k hk) + x (nxt k hk) * T x k =
      2 * Real.sqrt (S x k * T x k) := by
    have h1 := hsq1
    rw [heq] at h1
    linarith [h1, hsq2, hexp]
  have hkey' : S x k / x (nxt k hk) + x (nxt k hk) * T x k =
      2 * Real.sqrt ((S x k / x (nxt k hk)) * (x (nxt k hk) * T x k)) := by
    rw [hprod]
    exact hkey
  have huv : S x k / x (nxt k hk) = x (nxt k hk) * T x k :=
    amgm_eq hxS hxT hkey'
  have hSx : S x k = (x (nxt k hk)) ^ 2 * T x k := by
    have h := huv
    rw [div_eq_iff hxz] at h
    calc S x k = x (nxt k hk) * T x k * x (nxt k hk) := h
      _ = (x (nxt k hk)) ^ 2 * T x k := by ring
  rw [hSx]
  field_simp

private lemma ratio_succ {x : Idx → ℝ} (hxp : ∀ i, 0 < x i) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k + 1 ≤ 2023)
    (hx2 : (x (nxt k hk)) ^ 2 = S x k / T x k) :
    S x (k + 1) / T x (k + 1) = (x (nxt k hk)) ^ 2 := by
  have hTpos : 0 < T x k := T_pos hxp hk1
  have hTne : T x k ≠ 0 := ne_of_gt hTpos
  have hz : 0 < x (nxt k hk) := hxp _
  have hxz : x (nxt k hk) ≠ 0 := ne_of_gt hz
  have hSx : S x k = (x (nxt k hk)) ^ 2 * T x k := by
    have h := hx2
    rw [eq_div_iff hTne] at h
    linarith [h]
  have hS := S_succ (x := x) hk
  have hT := T_succ (x := x) hk
  have h2 : T x k + 1 / x (nxt k hk) ≠ 0 := by
    have : 0 < T x k + 1 / x (nxt k hk) := by positivity
    exact ne_of_gt this
  rw [hS, hT, hSx]
  field_simp

private lemma no_two_ones_real {x : Idx → ℝ} (hxp : ∀ i, 0 < x i) (hxi : x.Injective)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ 2023) :
    ¬ (G x (k + 1) = G x k + 1 ∧ G x (k + 2) = G x (k + 1) + 1) := by
  rintro ⟨h1, h2⟩
  have hkA : k + 1 ≤ 2023 := by omega
  have hkB : k + 1 + 1 ≤ 2023 := by omega
  have hx1 : (x (nxt k hkA)) ^ 2 = S x k / T x k := G_succ_eq hxp hk1 hkA h1
  have hx2 : (x (nxt (k + 1) hkB)) ^ 2 = S x (k + 1) / T x (k + 1) :=
    G_succ_eq hxp (by omega : 1 ≤ k + 1) hkB h2
  have hratio : S x (k + 1) / T x (k + 1) = (x (nxt k hkA)) ^ 2 :=
    ratio_succ hxp hk1 hkA hx1
  have hsq : (x (nxt (k + 1) hkB)) ^ 2 = (x (nxt k hkA)) ^ 2 := by
    rw [hx2, hratio]
  have hz1 : 0 < x (nxt k hkA) := hxp _
  have hz2 : 0 < x (nxt (k + 1) hkB) := hxp _
  have hxeq : x (nxt (k + 1) hkB) = x (nxt k hkA) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact h
    · nlinarith [hz1, hz2, h]
  have hsub : nxt (k + 1) hkB = nxt k hkA := hxi hxeq
  have hval := congrArg Subtype.val hsub
  simp only [nxt] at hval
  omega

private lemma F_one : F 1 = {oneIdx} := by
  have h := F_succ (k := 0) (by norm_num : 0 + 1 ≤ 2023)
  rw [F_zero] at h
  simpa [nxt, oneIdx] using h

private lemma G_one {x : Idx → ℝ} (hxp : ∀ i, 0 < x i) : G x 1 = 1 := by
  have hF : F 1 = {oneIdx} := F_one
  have hS : S x 1 = x oneIdx := by
    unfold S
    rw [hF, Finset.sum_singleton]
  have hT : T x 1 = 1 / x oneIdx := by
    unfold T
    rw [hF, Finset.sum_singleton]
  have hxne : x oneIdx ≠ 0 := ne_of_gt (hxp oneIdx)
  have hprod : S x 1 * T x 1 = 1 := by
    rw [hS, hT]
    field_simp
  unfold G
  rw [hprod, Real.sqrt_one]

private noncomputable def C {x : Idx → ℝ}
    (hxa : ∀ i : Idx, ∃ k : ℤ, a x i = k) (k : ℕ) : ℤ :=
  if h : k ∈ Finset.Icc 1 2023 then (hxa ⟨k, h⟩).choose else 0

private noncomputable def D {x : Idx → ℝ}
    (hxa : ∀ i : Idx, ∃ k : ℤ, a x i = k) (k : ℕ) : ℤ :=
  C hxa (k + 1) - C hxa k

private lemma C_eq_G {x : Idx → ℝ} {hxa : ∀ i : Idx, ∃ k : ℤ, a x i = k}
    {k : ℕ} (hk : k ∈ Finset.Icc 1 2023) : (C hxa k : ℝ) = G x k := by
  unfold C
  rw [dite_eq_left hk]
  exact ((hxa ⟨k, hk⟩).choose_spec).symm.trans (a_eq_G ⟨k, hk⟩)

private lemma D_ge_one {x : Idx → ℝ} (hxp : ∀ i, 0 < x i)
    {hxa : ∀ i : Idx, ∃ k : ℤ, a x i = k} {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ 2023) : 1 ≤ D hxa k := by
  have hk_in : k ∈ Finset.Icc 1 2023 := by
    simp only [Finset.mem_Icc]; exact ⟨hk1, by omega⟩
  have hk1_in : k + 1 ∈ Finset.Icc 1 2023 := by
    simp only [Finset.mem_Icc]; exact ⟨by omega, hk2⟩
  have h1 : (C hxa k : ℝ) = G x k := C_eq_G hk_in
  have h2 : (C hxa (k + 1) : ℝ) = G x (k + 1) := C_eq_G hk1_in
  have hg : G x k + 1 ≤ G x (k + 1) := G_succ_ge hxp hk2
  have hr : ((C hxa (k + 1) - C hxa k : ℤ) : ℝ) ≥ 1 := by
    push_cast
    linarith
  exact_mod_cast hr

private lemma D_not_both {x : Idx → ℝ} (hxp : ∀ i, 0 < x i) (hxi : x.Injective)
    {hxa : ∀ i : Idx, ∃ k : ℤ, a x i = k} {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ 2023)
    (h1 : D hxa k = 1) (h2 : D hxa (k + 1) = 1) : False := by
  have h1' : C hxa (k + 1) - C hxa k = 1 := h1
  have h2' : C hxa ((k + 1) + 1) - C hxa (k + 1) = 1 := h2
  have hk_in : k ∈ Finset.Icc 1 2023 := by
    simp only [Finset.mem_Icc]; exact ⟨hk1, by omega⟩
  have hk1_in : k + 1 ∈ Finset.Icc 1 2023 := by
    simp only [Finset.mem_Icc]; exact ⟨by omega, by omega⟩
  have hk2_in : (k + 1) + 1 ∈ Finset.Icc 1 2023 := by
    simp only [Finset.mem_Icc]; exact ⟨by omega, by omega⟩
  have e0 : (C hxa k : ℝ) = G x k := C_eq_G hk_in
  have e1 : (C hxa (k + 1) : ℝ) = G x (k + 1) := C_eq_G hk1_in
  have e2 : (C hxa ((k + 1) + 1) : ℝ) = G x ((k + 1) + 1) := C_eq_G hk2_in
  have he1 : G x (k + 1) = G x k + 1 := by
    have hr : ((C hxa (k + 1) - C hxa k : ℤ) : ℝ) = 1 := by exact_mod_cast h1'
    push_cast at hr
    linarith
  have he2 : G x ((k + 1) + 1) = G x (k + 1) + 1 := by
    have hr : ((C hxa ((k + 1) + 1) - C hxa (k + 1) : ℤ) : ℝ) = 1 := by exact_mod_cast h2'
    push_cast at hr
    linarith
  exact no_two_ones_real hxp hxi hk1 hk2 ⟨he1, he2⟩

theorem imo2023_p4
    (x : Finset.Icc 1 2023 → ℝ)
    (hxp : ∀ i, 0 < x i)
    (hxi : x.Injective)
    (hxa : ∀ i : Finset.Icc 1 2023, ∃ k : ℤ, a x i = k)
    : 3034 ≤ a x ⟨2023, by simp⟩ := by
  have key : ∀ m : ℕ, m ≤ 1011 →
      3 * (m : ℤ) ≤ C (x := x) hxa (2 * m + 1) - C (x := x) hxa 1 := by
    intro m
    induction m with
    | zero =>
        intro _
        simp
    | succ m ih =>
        intro hm
        have hm' : m ≤ 1011 := by omega
        have ih' := ih hm'
        have hstep : (3 : ℤ) ≤
            C (x := x) hxa (2 * m + 1 + 1 + 1) - C (x := x) hxa (2 * m + 1) := by
          have hd1 : 1 ≤ D (x := x) hxa (2 * m + 1) :=
            D_ge_one hxp (by omega) (by omega)
          have hd2 : 1 ≤ D (x := x) hxa (2 * m + 1 + 1) :=
            D_ge_one hxp (by omega) (by omega)
          have hne : ¬ (D (x := x) hxa (2 * m + 1) = 1 ∧
              D (x := x) hxa (2 * m + 1 + 1) = 1) := by
            rintro ⟨e1, e2⟩
            exact D_not_both hxp hxi (k := 2 * m + 1) (by omega) (by omega) e1 e2
          have hDsum : D (x := x) hxa (2 * m + 1) +
              D (x := x) hxa (2 * m + 1 + 1) =
              C (x := x) hxa (2 * m + 1 + 1 + 1) - C (x := x) hxa (2 * m + 1) := by
            unfold D
            ring
          have h3 : (3 : ℤ) ≤ D (x := x) hxa (2 * m + 1) +
              D (x := x) hxa (2 * m + 1 + 1) := by omega
          rw [hDsum] at h3
          exact h3
        rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by omega]
        push_cast at ih' ⊢
        linarith
  have hkey := key 1011 (le_refl 1011)
  norm_num at hkey
  have hC1 : C (x := x) hxa 1 = 1 := by
    have hG1 : G x 1 = 1 := G_one hxp
    have h1 : (C (x := x) hxa 1 : ℝ) = G x 1 :=
      C_eq_G (by simp [Finset.mem_Icc])
    have h2 : (C (x := x) hxa 1 : ℝ) = 1 := by rw [h1, hG1]
    exact_mod_cast h2
  have hC2023 : (3034 : ℤ) ≤ C (x := x) hxa 2023 := by omega
  have hG2023 : (3034 : ℝ) ≤ G x 2023 := by
    have h2 : (C (x := x) hxa 2023 : ℝ) = G x 2023 :=
      C_eq_G (by simp [Finset.mem_Icc])
    have h3 : (3034 : ℝ) ≤ (C (x := x) hxa 2023 : ℝ) := by exact_mod_cast hC2023
    rwa [h2] at h3
  have ha : a x ⟨2023, by simp⟩ = G x 2023 := a_eq_G (x := x) ⟨2023, by simp⟩
  rw [ha]
  exact hG2023

end Submission
