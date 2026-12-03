import Submission.Lib.BR3CollisionGain.CoarseClass

/-!
# The spread-bush gain

Own code of session x0514 (o141 branch x0514).

`spread_gain`: an original configuration at scale `ρ = Δ²` (two-sided in the fibres:
upper `A r^s m`, centred lower `ρ^η r^s m`), with point cells `Q` of mesh `Δ` carrying
retained points `X Q` and retained rows `T' x ⊆ T x` whose retained slope law is
`s'`-nonconcentrated at all scales `[Δ, 1]` (`hcap`), has many lines:

`ρ^η Δ^s m · ca Δ^(-t+α) · ca' (5Δ)^(-t'+α') · ⌊n0/9⌋ / 2592 ≤ #(⋃ T)`,

given incidence lower bounds `ca ρ'^(-t+α) m'` at `(s, d)` (used at scale `Δ` on zoomed
cells) and `ca' ρ'^(-t'+α') m'` at `(s', d)` (used at scale `5Δ` on coarse cells), with
`n0 ≈ m' / (16 J A (2Δ)^s m)` and explicit budgets. With `n0 ≈ Δ^(-s)`, `s' = s + σ` and
`t' = t + σ/2` the bound is `m ρ^(-(t + σ/4))` up to the losses `ρ^η`, `Δ^(α+α')` and the
budget factors.

Proof: per cell, a dyadic class of the retained line-cell counts carrying a `1/J` share
(`count_class`); a common dyadic class size over cells carrying a `1/J` share of the
retained points (`exists_heavy_fiber`), trimmed to the common size `mc`; then `skeleton`
with the zoom count (`zoom_class_bound`), the coarse count (`coarse_class_bound`) and the
balanced count (`balanced_count`).
-/

namespace Submission.Lib.BR3CollisionGain

open Finset
open Submission.Lib.BR3Incidence (Plane residual)
open Submission.Lib.BR3SpreadBush

/-- **The spread-bush gain.** -/
theorem spread_gain {s d s' t t' α α' ηa ηa' ρa ρa' ca ca' : ℝ}
    (hBz : ∀ ρ' : ℝ, 0 < ρ' → ρ' < ρa → ∀ (P' : Finset Plane) (m' : ℕ)
      (T' : Plane → Finset Plane),
      ZCfg ρ' ηa s d P' m' T' → ca * ρ' ^ (-t + α) * m' ≤ ((P'.biUnion T').card : ℝ))
    (hBc : ∀ ρ' : ℝ, 0 < ρ' → ρ' < ρa' → ∀ (P' : Finset Plane) (m' : ℕ)
      (T' : Plane → Finset Plane),
      ZCfg ρ' ηa' s' d P' m' T' → ca' * ρ' ^ (-t' + α') * m' ≤ ((P'.biUnion T').card : ℝ))
    (hca : 0 < ca) (hca' : 0 ≤ ca') (hs : 0 ≤ s) (hs' : 0 ≤ s') (hd0 : 0 ≤ d) (hd2 : d ≤ 2)
    {ρ η Δ A K Λ Ac ω : ℝ} {J n0 m' : ℕ}
    (hρ : 0 < ρ) (hΔ : 0 < Δ) (hΔρ : Δ * Δ = ρ) (hΔa : Δ < ρa) (h5a : 5 * Δ < ρa')
    (hΔsmall : Δ ≤ 1 / 8) (hA : 0 < A)
    (P : Finset Plane) (T : Plane → Finset Plane) (m : ℕ) (hm : 0 < m)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hPsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y)
    (hPnc : ∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ A * r ^ d * P.card)
    (hTcard : ∀ x ∈ P, (T x).card = m)
    (hTbox : ∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    (hTinc : ∀ x ∈ P, ∀ l ∈ T x, |residual x l| ≤ ρ)
    (hTup : ∀ x ∈ P, ∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ A * r ^ s * m)
    (hTlow : ∀ x ∈ P, ∀ l ∈ T x, ∀ r : ℝ, ρ ≤ r → r ≤ 1 →
      ρ ^ η * r ^ s * m ≤ (((T x).filter (fun v => dist v l ≤ r)).card : ℝ))
    (cells : Finset (ℤ × ℤ)) (hcells : cells.Nonempty)
    (X : ℤ × ℤ → Finset Plane) (T' : Plane → Finset Plane)
    (hXP : ∀ Q ∈ cells, X Q ⊆ P) (hXQ : ∀ Q ∈ cells, ∀ x ∈ X Q, pcell Δ x = Q)
    (hXω : ∀ Q ∈ cells, ω ≤ (X Q).card) (hω : 0 < ω)
    (hT'sub : ∀ Q ∈ cells, ∀ x ∈ X Q, T' x ⊆ T x)
    (hT'card : ∀ Q ∈ cells, ∀ x ∈ X Q, m' ≤ (T' x).card) (hm' : 0 < m')
    (hcap : ∀ Q ∈ cells, ∀ (z r : ℝ), Δ ≤ r → r ≤ 1 →
      (∑ x ∈ X Q, (((T' x).filter (fun l => |l 0 - z| ≤ r)).card : ℝ)) ≤
        K * r ^ s' * ∑ x ∈ X Q, ((T' x).card : ℝ))
    (hK : 1 ≤ K)
    (hpop : (P.card : ℝ) ≤ Λ * ∑ Q ∈ cells, ((X Q).card : ℝ))
    (hJ : P.card * m < 2 ^ J)
    (hn0 : (n0 : ℝ) * (16 * J * (A * (2 * Δ) ^ s * m)) ≤ m')
    (hmz : 0 < n0 / 9)
    (hconstS : max A 1 * 9 ^ s * ρ ^ (-η) * Δ ^ (-s) ≤ Δ ^ (-ηa) * ((n0 / 9 : ℕ) : ℝ))
    (hconstP : A * 3 ^ d * Δ ^ d * P.card * 2026 * (16 * J * m) ≤ Δ ^ (-ηa) * (m' * ω))
    (hAc1 : A * Λ * J ≤ Ac) (hAc2 : 8 * J * K * 2 ^ s' ≤ Ac) (hAc3 : 2 ≤ Ac)
    (hloss : 288 * ((J : ℝ) * J) * Ac ≤ (5 * Δ) ^ (-ηa')) :
    ρ ^ η * Δ ^ s * m * (ca * Δ ^ (-t + α)) * (ca' * (5 * Δ) ^ (-t' + α')) *
        ((n0 / 9 : ℕ) : ℝ) / 2592 ≤ ((P.biUnion T).card : ℝ) := by
  classical
  have hΔ1 : Δ ≤ 1 := by linarith
  have hρΔ : ρ ≤ Δ := by rw [← hΔρ]; nlinarith
  -- points of the cells
  have hXne : ∀ Q ∈ cells, (X Q).Nonempty := by
    intro Q hQ
    have : (0 : ℝ) < (X Q).card := lt_of_lt_of_le hω (hXω Q hQ)
    exact card_pos.mp (by exact_mod_cast this)
  have hPne : P.Nonempty := by
    obtain ⟨Q, hQ⟩ := hcells
    obtain ⟨x, hx⟩ := hXne Q hQ
    exact ⟨x, hXP Q hQ hx⟩
  have hJ0 : 0 < J := by
    have h1 : 0 < P.card * m := Nat.mul_pos (card_pos.mpr hPne) hm
    by_contra h
    have : J = 0 := by omega
    rw [this, pow_zero] at hJ
    omega
  -- masses of the cells
  have hMle : ∀ Q ∈ cells, ∑ x ∈ X Q, (T' x).card ≤ P.card * m := by
    intro Q hQ
    calc ∑ x ∈ X Q, (T' x).card ≤ ∑ _x ∈ X Q, m := sum_le_sum (fun x hx => by
          rw [← hTcard x (hXP Q hQ hx)]; exact card_le_card (hT'sub Q hQ x hx))
      _ = (X Q).card * m := by rw [sum_const, smul_eq_mul]
      _ ≤ P.card * m := Nat.mul_le_mul_right _ (card_le_card (hXP Q hQ))
  have hMpos : ∀ Q ∈ cells, 0 < ∑ x ∈ X Q, (T' x).card := by
    intro Q hQ
    obtain ⟨x, hx⟩ := hXne Q hQ
    have h1 : 0 < (T' x).card := lt_of_lt_of_le hm' (hT'card Q hQ x hx)
    exact lt_of_lt_of_le h1 (single_le_sum (f := fun x => (T' x).card) (fun _ _ => Nat.zero_le _) hx)
  -- a dyadic class of line cells in every cell
  have hclass : ∀ Q ∈ cells, ∃ k < J, ∑ x ∈ X Q, (T' x).card ≤
      J * ∑ τ ∈ (retLabels Δ (X Q) T').filter
        (fun τ => Nat.log 2 (retCount Δ (X Q) T' τ) = k), retCount Δ (X Q) T' τ :=
    fun Q hQ => count_class (X Q) T' (lcell Δ) hJ0 ((hMle Q hQ).trans_lt hJ)
  choose! kc hkc hmass using hclass
  obtain ⟨Cl, hCldef⟩ : ∃ Cl : ℤ × ℤ → Finset (ℤ × ℤ), ∀ Q, Cl Q =
      (retLabels Δ (X Q) T').filter (fun τ => Nat.log 2 (retCount Δ (X Q) T' τ) = kc Q) :=
    ⟨_, fun Q => rfl⟩
  have hClD : ∀ Q, Cl Q ⊆ retLabels Δ (X Q) T' := fun Q => (hCldef Q) ▸ filter_subset _ _
  have hlabpos : ∀ Q ∈ cells, ∀ τ ∈ retLabels Δ (X Q) T', 0 < retCount Δ (X Q) T' τ := by
    intro Q _ τ hτ
    obtain ⟨x, hx, hxτ⟩ := mem_biUnion.mp hτ
    obtain ⟨l, hl, hlτ⟩ := mem_image.mp hxτ
    have h1 : 0 < ((T' x).filter (fun l => lcell Δ l = τ)).card :=
      card_pos.mpr ⟨l, mem_filter.mpr ⟨hl, hlτ⟩⟩
    exact lt_of_lt_of_le h1 (single_le_sum
      (f := fun x => ((T' x).filter (fun l => lcell Δ l = τ)).card)
      (fun _ _ => Nat.zero_le _) hx)
  have hClb : ∀ Q ∈ cells, ∀ τ ∈ Cl Q, 2 ^ kc Q ≤ retCount Δ (X Q) T' τ ∧
      retCount Δ (X Q) T' τ < 2 ^ (kc Q + 1) := by
    intro Q hQ τ hτ
    rw [hCldef Q] at hτ
    exact class_bounds _ _ (kc Q) (hlabpos Q hQ) τ hτ
  have hmass' : ∀ Q ∈ cells, ∑ x ∈ X Q, (T' x).card ≤ J * ∑ τ ∈ Cl Q, retCount Δ (X Q) T' τ := by
    intro Q hQ
    rw [hCldef Q]
    exact hmass Q hQ
  have hClne : ∀ Q ∈ cells, (Cl Q).Nonempty := by
    intro Q hQ
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have := hmass' Q hQ
    rw [hne, sum_empty, mul_zero] at this
    have := hMpos Q hQ
    omega
  -- a common dyadic class size
  have hsz : ∀ Q ∈ cells, Nat.log 2 (Cl Q).card < J := by
    intro Q hQ
    have h1 : (Cl Q).card ≤ ∑ x ∈ X Q, (T' x).card :=
      (card_le_card (hClD Q)).trans (card_retLabels_le Δ (X Q) T')
    exact Nat.log_lt_of_lt_pow (card_pos.mpr (hClne Q hQ)).ne'
      (h1.trans_lt ((hMle Q hQ).trans_lt hJ))
  obtain ⟨j, -, hjpop⟩ := exists_heavy_fiber cells (fun Q => Nat.log 2 (Cl Q).card) hJ0 hsz
    (fun Q => ((X Q).card : ℝ))
  obtain ⟨cells', hcells'def⟩ : ∃ c : Finset (ℤ × ℤ),
      c = cells.filter (fun Q => Nat.log 2 (Cl Q).card = j) := ⟨_, rfl⟩
  rw [← hcells'def] at hjpop
  have hc'c : cells' ⊆ cells := by rw [hcells'def]; exact filter_subset _ _
  have hc'j : ∀ Q ∈ cells', Nat.log 2 (Cl Q).card = j := by
    intro Q hQ
    rw [hcells'def] at hQ
    exact (mem_filter.mp hQ).2
  have hmcCl : ∀ Q ∈ cells', 2 ^ j ≤ (Cl Q).card ∧ (Cl Q).card ≤ 2 * 2 ^ j := by
    intro Q hQ
    have hpos := card_pos.mpr (hClne Q (hc'c hQ))
    have h1 := Nat.pow_log_le_self 2 hpos.ne'
    have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Cl Q).card
    rw [hc'j Q hQ] at h1 h2
    rw [pow_succ] at h2
    constructor <;> omega
  have hCex : ∀ Q ∈ cells', ∃ C ⊆ Cl Q, C.card = 2 ^ j :=
    fun Q hQ => exists_subset_card_eq (hmcCl Q hQ).1
  choose! C hCsub hCcard using hCex
  have hsumpos : (0 : ℝ) < ∑ Q ∈ cells, ((X Q).card : ℝ) := by
    obtain ⟨Q, hQ⟩ := hcells
    have h1 : (0 : ℝ) < (X Q).card := lt_of_lt_of_le hω (hXω Q hQ)
    exact lt_of_lt_of_le h1 (single_le_sum (f := fun Q => ((X Q).card : ℝ))
      (fun _ _ => by positivity) hQ)
  have hc'ne : cells'.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, sum_empty, mul_zero] at hjpop
    linarith
  have hΛ : 0 ≤ Λ := by
    by_contra hneg
    push Not at hneg
    have : Λ * ∑ Q ∈ cells, ((X Q).card : ℝ) < 0 := mul_neg_of_neg_of_pos hneg hsumpos
    have : (0 : ℝ) ≤ P.card := by positivity
    linarith
  have hpop' : (P.card : ℝ) ≤ Λ * J * ∑ Q ∈ cells', ((X Q).card : ℝ) := by
    calc (P.card : ℝ) ≤ Λ * ∑ Q ∈ cells, ((X Q).card : ℝ) := hpop
      _ ≤ Λ * (J * ∑ Q ∈ cells', ((X Q).card : ℝ)) := mul_le_mul_of_nonneg_left hjpop hΛ
      _ = Λ * J * ∑ Q ∈ cells', ((X Q).card : ℝ) := by ring
  have hmc : 0 < 2 ^ j := by positivity
  -- the three counts
  have hzoom : ∀ Q ∈ cells', ∀ B ⊆ C Q, (C Q).card ≤ 2 * B.card →
      ca * Δ ^ (-t + α) * ((n0 / 9 : ℕ) : ℝ) ≤ ∑ τ ∈ B, (hcount ρ Δ P T Q τ : ℝ) := by
    intro Q hQ B hBC hhalf
    have hQc := hc'c hQ
    have hsize : (Cl Q).card ≤ 2 * (C Q).card := by rw [hCcard Q hQ]; exact (hmcCl Q hQ).2
    exact zoom_class_bound hBz hρ hΔ hΔρ hΔa hΔsmall hs hA P T m hPbox hPsep hPnc hTcard
      (fun x hx l hl => (hTbox x hx l hl).1) hTinc hTup hTlow hm Q (X Q) (hXP Q hQc)
      (hXQ Q hQc) (hXω Q hQc) hω T' (hT'sub Q hQc) (hT'card Q hQc) hm' (Cl Q) (C Q) B
      (hClb Q hQc) (hmass' Q hQc) (hCsub Q hQ) hsize hBC hhalf hn0 hmz hconstS hconstP
  have hcoarse : ∀ G : ℤ × ℤ → Finset (ℤ × ℤ),
      (∀ Q ∈ cells', G Q ⊆ C Q ∧ (C Q).card ≤ 2 * (G Q).card) →
      ca' * (5 * Δ) ^ (-t' + α') * (((2 ^ j : ℕ) : ℝ) / 2) / 72 ≤
        ((cells'.biUnion G).card : ℝ) := by
    intro G hG
    exact coarse_class_bound hd0 hd2 hs' hBc hca' hρ hρΔ h5a hmc P T m hm hPbox hPnc hA.le
      hTcard hTbox hTinc cells' hc'ne X T' (fun Q hQ => hXP Q (hc'c hQ))
      (fun Q hQ => hXQ Q (hc'c hQ)) (fun Q hQ => hXne Q (hc'c hQ))
      (fun Q hQ => hT'sub Q (hc'c hQ)) (fun Q hQ => hcap Q (hc'c hQ)) hK hpop' hJ Cl C kc
      (fun Q _ => hClD Q) (fun Q hQ => hClb Q (hc'c hQ)) (fun Q hQ => hmass' Q (hc'c hQ))
      (fun Q hQ => (hmcCl Q hQ).2) hCsub hCcard hAc1 hAc2 hAc3 hloss G hG
  have hbal : ∀ (G : ℤ × ℤ → Finset (ℤ × ℤ)) (H0 : ℝ),
      (∀ Q ∈ cells', ∀ τ ∈ G Q, H0 ≤ (hcount ρ Δ P T Q τ : ℝ)) →
      (ρ ^ η * Δ ^ s * m / 18) * H0 * ((cells'.biUnion G).card : ℝ) ≤
        ((P.biUnion T).card : ℝ) :=
    fun G H0 hG => balanced_count hρ hΔ hΔρ.le hρΔ hΔ1 P T m hTinc hTlow cells' id G H0 hG
  have hn9 : (0 : ℝ) < ((n0 / 9 : ℕ) : ℝ) := by exact_mod_cast hmz
  have hZ0 : 0 < ca * Δ ^ (-t + α) * ((n0 / 9 : ℕ) : ℝ) := by
    have := Real.rpow_pos_of_pos hΔ (-t + α)
    positivity
  have hK0 : 0 ≤ ρ ^ η * Δ ^ s * m / 18 := by
    have := Real.rpow_nonneg hρ.le η
    have := Real.rpow_nonneg hΔ.le s
    positivity
  have hsk := skeleton cells' C (fun Q τ => (hcount ρ Δ P T Q τ : ℝ))
    (2 ^ j) hZ0 hK0 hmc hCcard hzoom hcoarse hbal
  have hmcr : ((2 ^ j : ℕ) : ℝ) ≠ 0 := by positivity
  calc ρ ^ η * Δ ^ s * m * (ca * Δ ^ (-t + α)) * (ca' * (5 * Δ) ^ (-t' + α')) *
        ((n0 / 9 : ℕ) : ℝ) / 2592
      = ρ ^ η * Δ ^ s * m / 18 * (ca * Δ ^ (-t + α) * ((n0 / 9 : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ)) *
          (ca' * (5 * Δ) ^ (-t' + α') * (((2 ^ j : ℕ) : ℝ) / 2) / 72) := by
        field_simp
        ring
    _ ≤ ((P.biUnion T).card : ℝ) := hsk

end Submission.Lib.BR3CollisionGain
