import Submission.Lib.BR3SpreadBush
import Submission.Lib.BR3CoarseBudget
import Submission.Lib.BR3CollisionGain.Classes

/-!
# The zoom count for a half of a dyadic label class

Own code of session x0514 (o141 branch x0514).

For one point cell `Q` with retained points `X` and retained rows `T' x ⊆ T x`, a dyadic
class `Cl` of the retained line-cell counts carrying a `1/J` share, a trimmed part
`C ⊆ Cl` (`#Cl ≤ 2 #C`) and any half `B` of `C`, many points of `X` meet many line cells
of `B`; `zoom_half_bound` then bounds `∑_{τ ∈ B} hcount Q τ` from below.
-/

namespace Submission.Lib.BR3CollisionGain

open Finset
open Submission.Lib.BR3Incidence (Plane residual)
open Submission.Lib.BR3SpreadBush

/-- Two lines in one line cell are `2Δ`-close. -/
theorem dist_le_of_lcell_eq {Δ : ℝ} (hΔ : 0 < Δ) {l l' : Plane}
    (h : lcell Δ l = lcell Δ l') : dist l l' ≤ 2 * Δ := by
  have hc := Submission.Lib.BR3CoarseBudget.coord_close_of_cell_eq hΔ
    (x := l) (y := l') (by simpa [lcell, Submission.Lib.BR3CoarseBudget.cell] using h)
  have := Submission.Lib.BR3Incidence.plane_dist_le l l'
  linarith [hc.1, hc.2]

/-- Lines of one fibre in one line cell are few. -/
theorem fibre_cell_card_le {ρ Δ A s : ℝ} {m : ℕ} (hΔ : 0 < Δ) (hρΔ : ρ ≤ 2 * Δ)
    (hΔ1 : 2 * Δ ≤ 1) (T : Finset Plane)
    (hup : ∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      ((T.filter (fun l => dist l z ≤ r)).card : ℝ) ≤ A * r ^ s * m)
    (hA : 0 ≤ A) (τ : ℤ × ℤ) :
    ((T.filter (fun l => lcell Δ l = τ)).card : ℝ) ≤ A * (2 * Δ) ^ s * m := by
  by_cases hne : (T.filter (fun l => lcell Δ l = τ)).Nonempty
  · obtain ⟨l0, hl0⟩ := hne
    have hsub : T.filter (fun l => lcell Δ l = τ) ⊆ T.filter (fun l => dist l l0 ≤ 2 * Δ) := by
      intro l hl
      obtain ⟨hlT, hlτ⟩ := mem_filter.mp hl
      exact mem_filter.mpr ⟨hlT, dist_le_of_lcell_eq hΔ (hlτ.trans (mem_filter.mp hl0).2.symm)⟩
    calc ((T.filter (fun l => lcell Δ l = τ)).card : ℝ)
        ≤ ((T.filter (fun l => dist l l0 ≤ 2 * Δ)).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ A * (2 * Δ) ^ s * m := hup l0 (2 * Δ) hρΔ hΔ1
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
    have : 0 ≤ (2 * Δ) ^ s := Real.rpow_nonneg (by linarith) s
    positivity

/-- The retained lines of one point in a set `B` of line cells, counted by cell. -/
theorem sum_filter_mem_eq {Δ : ℝ} (B : Finset (ℤ × ℤ)) (F : Finset Plane) :
    (F.filter (fun l => lcell Δ l ∈ B)).card =
      ∑ τ ∈ B, (F.filter (fun l => lcell Δ l = τ)).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := lcell Δ) (t := B)]
  · apply sum_congr rfl
    intro τ hτ
    rw [filter_filter]
    congr 1
    apply filter_congr
    intro l _
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hτ, h⟩
  · intro l hl
    exact (mem_filter.mp hl).2

/-- The lines of one fibre in a set of line cells, counted by the distinct cells met. -/
theorem card_filter_mem_le {ρ Δ A s : ℝ} {m : ℕ} (hΔ : 0 < Δ) (hρΔ : ρ ≤ 2 * Δ)
    (hΔ1 : 2 * Δ ≤ 1) (T : Finset Plane)
    (hup : ∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      ((T.filter (fun l => dist l z ≤ r)).card : ℝ) ≤ A * r ^ s * m)
    (hA : 0 ≤ A) (B : Finset (ℤ × ℤ)) :
    ((T.filter (fun l => lcell Δ l ∈ B)).card : ℝ) ≤
      (((T.image (lcell Δ)).filter (fun τ => τ ∈ B)).card : ℝ) * (A * (2 * Δ) ^ s * m) := by
  classical
  set I := (T.image (lcell Δ)).filter (fun τ => τ ∈ B)
  have hsplit : (T.filter (fun l => lcell Δ l ∈ B)).card =
      ∑ τ ∈ I, (T.filter (fun l => lcell Δ l = τ)).card := by
    rw [card_eq_sum_card_fiberwise (f := lcell Δ) (t := I)]
    · apply sum_congr rfl
      intro τ hτ
      rw [filter_filter]
      congr 1
      apply filter_congr
      intro l _
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ (mem_filter.mp hτ).2, h⟩
    · intro l hl
      obtain ⟨hlT, hlB⟩ := mem_filter.mp hl
      exact mem_filter.mpr ⟨mem_image.mpr ⟨l, hlT, rfl⟩, hlB⟩
  rw [hsplit]
  push_cast
  calc ∑ τ ∈ I, ((T.filter (fun l => lcell Δ l = τ)).card : ℝ)
      ≤ ∑ _τ ∈ I, A * (2 * Δ) ^ s * m :=
        sum_le_sum (fun τ _ => fibre_cell_card_le hΔ hρΔ hΔ1 T hup hA τ)
    _ = (I.card : ℝ) * (A * (2 * Δ) ^ s * m) := by rw [sum_const, nsmul_eq_mul]

/-- **Zoom count for a half of a trimmed dyadic class.** -/
theorem zoom_class_bound {s d b α ηa ρa ca : ℝ}
    (hB : ∀ ρ' : ℝ, 0 < ρ' → ρ' < ρa → ∀ (P' : Finset Plane) (m' : ℕ)
      (T' : Plane → Finset Plane),
      ZCfg ρ' ηa s d P' m' T' → ca * ρ' ^ (-b + α) * m' ≤ ((P'.biUnion T').card : ℝ))
    {ρ η Δ A ω : ℝ} {J n0 m' k : ℕ} (hρ : 0 < ρ) (hΔ : 0 < Δ) (hΔρ : Δ * Δ = ρ)
    (hΔa : Δ < ρa) (hΔsmall : Δ ≤ 1 / 8) (hs : 0 ≤ s) (hA : 0 < A)
    (P : Finset Plane) (T : Plane → Finset Plane) (m : ℕ)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hPsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y)
    (hPnc : ∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ A * r ^ d * P.card)
    (hTcard : ∀ x ∈ P, (T x).card = m)
    (hTbox : ∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1)
    (hTinc : ∀ x ∈ P, ∀ l ∈ T x, |residual x l| ≤ ρ)
    (hTup : ∀ x ∈ P, ∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ A * r ^ s * m)
    (hTlow : ∀ x ∈ P, ∀ l ∈ T x, ∀ r : ℝ, ρ ≤ r → r ≤ 1 →
      ρ ^ η * r ^ s * m ≤ (((T x).filter (fun v => dist v l ≤ r)).card : ℝ))
    (hm : 0 < m)
    (Q : ℤ × ℤ) (X : Finset Plane) (hXP : X ⊆ P) (hXQ : ∀ x ∈ X, pcell Δ x = Q)
    (hXω : ω ≤ X.card) (hω : 0 < ω)
    (T' : Plane → Finset Plane) (hT'sub : ∀ x ∈ X, T' x ⊆ T x)
    (hT'card : ∀ x ∈ X, m' ≤ (T' x).card) (hm' : 0 < m')
    (Cl C B : Finset (ℤ × ℤ))
    (hCl : ∀ τ ∈ Cl, 2 ^ k ≤ ∑ x ∈ X, ((T' x).filter (fun l => lcell Δ l = τ)).card ∧
      ∑ x ∈ X, ((T' x).filter (fun l => lcell Δ l = τ)).card < 2 ^ (k + 1))
    (hmass : ∑ x ∈ X, (T' x).card ≤
      J * ∑ τ ∈ Cl, ∑ x ∈ X, ((T' x).filter (fun l => lcell Δ l = τ)).card)
    (hCCl : C ⊆ Cl) (hsize : Cl.card ≤ 2 * C.card) (hBC : B ⊆ C)
    (hhalf : C.card ≤ 2 * B.card)
    (hn0 : (n0 : ℝ) * (16 * J * (A * (2 * Δ) ^ s * m)) ≤ m')
    (hmz : 0 < n0 / 9)
    (hconstS : max A 1 * 9 ^ s * ρ ^ (-η) * Δ ^ (-s) ≤ Δ ^ (-ηa) * ((n0 / 9 : ℕ) : ℝ))
    (hconstP : A * 3 ^ d * Δ ^ d * P.card * 2026 * (16 * J * m) ≤ Δ ^ (-ηa) * (m' * ω)) :
    ca * Δ ^ (-b + α) * ((n0 / 9 : ℕ) : ℝ) ≤ ∑ τ ∈ B, (hcount ρ Δ P T Q τ : ℝ) := by
  classical
  set cnt : ℤ × ℤ → ℕ := fun τ => ∑ x ∈ X, ((T' x).filter (fun l => lcell Δ l = τ)).card
    with hcnt
  set M := ∑ x ∈ X, (T' x).card with hM
  set fB : Plane → ℕ := fun x => ((T' x).filter (fun l => lcell Δ l ∈ B)).card with hfB
  have hΔ1 : Δ ≤ 1 := by linarith
  have hρΔ : ρ ≤ Δ := by rw [← hΔρ]; nlinarith
  have h2ρ : ρ ≤ 2 * Δ := by linarith
  have h2Δ : 2 * Δ ≤ 1 := by linarith
  -- (i) the retained lines into `B`, summed over points, are the class mass of `B`
  have hfsum : ∑ x ∈ X, fB x = ∑ τ ∈ B, cnt τ := by
    simp only [hfB, hcnt]
    rw [sum_comm]
    exact sum_congr rfl (fun x _ => sum_filter_mem_eq B (T' x))
  -- (ii) `M ≤ 8 J ∑_B cnt`
  have hhm := class_half_mass Cl C B cnt k hCl hCCl hsize hBC hhalf
  have hMB : M ≤ J * (8 * ∑ τ ∈ B, cnt τ) := hmass.trans (Nat.mul_le_mul_left _ hhm)
  -- (iii) many points meet `B` often
  have hMlow : X.card * m' ≤ M := by
    calc X.card * m' = ∑ _x ∈ X, m' := by rw [sum_const, smul_eq_mul]
      _ ≤ M := sum_le_sum (fun x hx => hT'card x hx)
  have hJ0 : 0 < J := by
    have hXpos : 0 < X.card := by
      have : (0 : ℝ) < X.card := lt_of_lt_of_le hω hXω
      exact_mod_cast this
    by_contra hJ
    have : J = 0 := by omega
    rw [this, zero_mul] at hMB
    have : 0 < X.card * m' := Nat.mul_pos hXpos hm'
    omega
  set X0 := X.filter (fun x => m' ≤ 16 * J * fB x) with hX0def
  have hfm : ∀ x ∈ X, fB x ≤ m := by
    intro x hx
    calc fB x ≤ (T' x).card := card_filter_le _ _
      _ ≤ (T x).card := card_le_card (hT'sub x hx)
      _ = m := hTcard x (hXP hx)
  have hlow_rest : 16 * J * ∑ x ∈ X.filter (fun x => ¬ m' ≤ 16 * J * fB x), fB x ≤
      X.card * m' := by
    rw [mul_sum]
    calc ∑ x ∈ X.filter (fun x => ¬ m' ≤ 16 * J * fB x), 16 * J * fB x
        ≤ ∑ _x ∈ X.filter (fun x => ¬ m' ≤ 16 * J * fB x), m' :=
          sum_le_sum (fun x hx => by
            have := (mem_filter.mp hx).2
            omega)
      _ = (X.filter (fun x => ¬ m' ≤ 16 * J * fB x)).card * m' := by
          rw [sum_const, smul_eq_mul]
      _ ≤ X.card * m' := Nat.mul_le_mul_right _ (card_filter_le _ _)
  have hsplit := sum_filter_add_sum_filter_not X (fun x => m' ≤ 16 * J * fB x) fB
  have hX0sum : ∑ x ∈ X0, fB x ≤ X0.card * m := by
    calc ∑ x ∈ X0, fB x ≤ ∑ _x ∈ X0, m :=
          sum_le_sum (fun x hx => hfm x (mem_filter.mp hx).1)
      _ = X0.card * m := by rw [sum_const, smul_eq_mul]
  have hkey : X.card * m' ≤ 16 * J * m * X0.card := by
    have e1 : (16 * J * ∑ x ∈ X0, fB x : ℕ) ≤ 16 * J * (X0.card * m) :=
      Nat.mul_le_mul_left _ hX0sum
    have e2 : 16 * J * (∑ x ∈ X0, fB x + ∑ x ∈ X.filter (fun x => ¬ m' ≤ 16 * J * fB x), fB x)
        = 16 * J * ∑ τ ∈ B, cnt τ := by rw [hsplit, hfsum]
    rw [mul_add] at e2
    have e3 : 2 * M ≤ 16 * J * ∑ τ ∈ B, cnt τ := by
      have : J * (8 * ∑ τ ∈ B, cnt τ) * 2 = 16 * J * ∑ τ ∈ B, cnt τ := by ring
      omega
    have e4 : 16 * J * (X0.card * m) = 16 * J * m * X0.card := by ring
    omega
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ0
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hm'r : (0 : ℝ) < m' := by exact_mod_cast hm'
  set ω0 := ω * m' / (16 * J * m) with hω0def
  have hω0 : ω0 ≤ X0.card := by
    have hk : (X.card : ℝ) * m' ≤ 16 * J * m * X0.card := by exact_mod_cast hkey
    rw [hω0def, div_le_iff₀ (by positivity)]
    nlinarith
  have hX0ne : X0.Nonempty := by
    have hω0pos : 0 < ω0 := by rw [hω0def]; positivity
    have : (0 : ℝ) < X0.card := lt_of_lt_of_le hω0pos hω0
    exact card_pos.mp (by exact_mod_cast this)
  -- (iv) each point of `X0` meets at least `n0` cells of `B`
  have hn0' : ∀ x ∈ X0, n0 ≤ (((T x).image (lcell Δ)).filter (fun τ => τ ∈ B)).card := by
    intro x hx
    obtain ⟨hxX, hxm⟩ := mem_filter.mp hx
    have hxP := hXP hxX
    have hfle : (fB x : ℝ) ≤ (((T x).filter (fun l => lcell Δ l ∈ B)).card : ℝ) := by
      exact_mod_cast card_le_card (filter_subset_filter _ (hT'sub x hxX))
    have hcells := card_filter_mem_le hΔ h2ρ h2Δ (T x) (hTup x hxP) hA.le B
    have hm'le : (m' : ℝ) ≤ 16 * J * fB x := by exact_mod_cast hxm
    have hpos : 0 < 16 * J * (A * (2 * Δ) ^ s * m) := by
      have : 0 < (2 * Δ) ^ s := Real.rpow_pos_of_pos (by linarith) s
      positivity
    have h1 : (n0 : ℝ) * (16 * J * (A * (2 * Δ) ^ s * m)) ≤
        ((((T x).image (lcell Δ)).filter (fun τ => τ ∈ B)).card : ℝ) *
          (16 * J * (A * (2 * Δ) ^ s * m)) := by
      calc (n0 : ℝ) * (16 * J * (A * (2 * Δ) ^ s * m)) ≤ m' := hn0
        _ ≤ 16 * J * fB x := hm'le
        _ ≤ 16 * J * ((((T x).image (lcell Δ)).filter (fun τ => τ ∈ B)).card *
              (A * (2 * Δ) ^ s * m)) := by
            apply mul_le_mul_of_nonneg_left (hfle.trans hcells) (by positivity)
        _ = _ := by ring
    have := le_of_mul_le_mul_right h1 hpos
    exact_mod_cast this
  -- (v) the zoom half bound
  have hconstP' : A * 3 ^ d * Δ ^ d * P.card * 2026 ≤ Δ ^ (-ηa) * ω0 := by
    rw [hω0def]
    have hden : (0 : ℝ) < 16 * J * m := by positivity
    rw [show Δ ^ (-ηa) * (ω * m' / (16 * J * m)) = (Δ ^ (-ηa) * (m' * ω)) / (16 * J * m) by
      field_simp]
    rw [le_div_iff₀ hden]
    linarith
  exact zoom_half_bound hB hρ hΔ hΔρ hΔa hΔsmall hs P T m hPbox hPsep hPnc hTcard hTbox
    hTinc hTup hTlow hm Q B X0 hX0ne ((filter_subset _ _).trans hXP)
    (fun x hx => hXQ x (mem_filter.mp hx).1) n0 hn0' hmz ω0 hω0 hconstS hconstP'

end Submission.Lib.BR3CollisionGain
