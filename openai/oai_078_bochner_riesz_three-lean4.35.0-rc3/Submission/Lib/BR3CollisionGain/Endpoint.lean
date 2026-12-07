import Submission.Lib.BR3CollisionGain.CellCaps
import Submission.Lib.BR3CollisionGain.Gain
import Submission.Lib.BR3TwoSided.Repair

/-!
# Low collision at every dyadic level gives a fixed gain

Own code of session x0514 (o141). It assembles:
- x0618's heavy-atom trimming (`exists_trimHeavy_rows`);
- x0620's coarse-cell caps (`retained_cell_nc`), both adapted from o168 in this module;
- `spread_gain`.

`low_collision_gain`: let `P, m, T` be a two-sided configuration
(`BR3TwoSided.Configuration` and both `Lower` bounds) at `ρ = Δ²`. Assume its frozen
collision statistic `W(2^j Δ, Δ / 2^j)` (`conditionalCollision`) is small at every
dyadic level `j ≤ J₀`, in the sense that `∑_j W_j / (c₀ (2^j Δ)^s') ≤ δ ≤ 1/16`. Then
incidence lower bounds at `(s, d)` and `(s', d)` give

`ρ^η Δ^s m · ca Δ^(-t+α) · ca' (5Δ)^(-t'+α') · ⌊n0/9⌋ / 2592 ≤ #(⋃ T)`.

All budgets are explicit.
-/

namespace Submission.Lib.BR3CollisionGain

open Finset
open Submission.Lib.BR3TwoSided (Plane Configuration Lower Upper)
open Submission.Lib.BR3SpreadBush (pcell ZCfg)

theorem spatialLabel_eq_iff_pcell {Δ : ℝ} (x : Plane) (c : ℤ × ℤ) :
    spatialLabel Δ x = ![c.1, c.2] ↔ pcell Δ x = c := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [spatialLabel, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    simp only [pcell]
    rw [h0, h1]
  · intro h
    funext j
    fin_cases j
    · simp only [spatialLabel, ← h, pcell]; rfl
    · simp only [spatialLabel, ← h, pcell]; rfl

/-- **Low collision at every dyadic level gives a fixed gain** (finite form). -/
theorem low_collision_gain {s d s' t t' α α' ηa ηa' ρa ρa' ca ca' : ℝ}
    (hBz : ∀ ρ' : ℝ, 0 < ρ' → ρ' < ρa → ∀ (P' : Finset Plane) (m' : ℕ)
      (T' : Plane → Finset Plane),
      ZCfg ρ' ηa s d P' m' T' → ca * ρ' ^ (-t + α) * m' ≤ ((P'.biUnion T').card : ℝ))
    (hBc : ∀ ρ' : ℝ, 0 < ρ' → ρ' < ρa' → ∀ (P' : Finset Plane) (m' : ℕ)
      (T' : Plane → Finset Plane),
      ZCfg ρ' ηa' s' d P' m' T' → ca' * ρ' ^ (-t' + α') * m' ≤ ((P'.biUnion T').card : ℝ))
    (hca : 0 < ca) (hca' : 0 ≤ ca') (hs : 0 ≤ s) (hss' : s ≤ s') (hd0 : 0 ≤ d) (hd2 : d ≤ 2)
    {ρ η Δ R₀ c₀ δ Ac : ℝ} {J₀ J n0 m' : ℕ}
    (hρ : 0 < ρ) (hΔ : 0 < Δ) (hΔρ : Δ * Δ = ρ) (hΔa : Δ < ρa) (h5a : 5 * Δ < ρa')
    (hΔsmall : Δ ≤ 1 / 8) (hη : 0 ≤ η)
    (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane)
    (hC : Configuration ρ η s d P m T) (hL : Lower ρ η d P)
    (hLT : ∀ x ∈ P, Lower ρ η s (T x))
    (hR₀ : 0 < R₀) (hρR₀ : ρ ≤ R₀) (hR₀1 : R₀ ≤ 1) (hJ₀ : R₀ ≤ 2 ^ J₀ * Δ / 2)
    (hc₀ : 0 < c₀) (hδ : δ ≤ 1 / 16)
    (hbudget : ∑ j ∈ range (J₀ + 1), conditionalCollision P m T (slopeLabel (2 ^ j * Δ))
        (spatialLabel (Δ / 2 ^ j)) / (c₀ * (2 ^ j * Δ) ^ s') ≤ δ)
    (hJ : P.card * m < 2 ^ J)
    (hm' : 0 < m') (hm'm : (m' : ℝ) ≤ m / 2)
    (hn0 : (n0 : ℝ) * (16 * J * (ρ ^ (-η) * (2 * Δ) ^ s * m)) ≤ m')
    (hmz : 0 < n0 / 9)
    (hconstS : ρ ^ (-η) * 9 ^ s * ρ ^ (-η) * Δ ^ (-s) ≤ Δ ^ (-ηa) * ((n0 / 9 : ℕ) : ℝ))
    (hconstP : ρ ^ (-η) * 3 ^ d * 2026 * (16 * J * m) * 72 ≤ Δ ^ (-ηa) * (m' * ρ ^ η))
    (hAc1 : ρ ^ (-η) * 4 * J ≤ Ac)
    (hAc2 : 8 * J * (4 * max (2 * c₀ * 4 ^ s') (8 ^ s * ρ ^ (-η) * R₀ ^ (s - s'))) * 2 ^ s'
      ≤ Ac)
    (hAc3 : 2 ≤ Ac)
    (hloss : 288 * ((J : ℝ) * J) * Ac ≤ (5 * Δ) ^ (-ηa')) :
    ρ ^ η * Δ ^ s * m * (ca * Δ ^ (-t + α)) * (ca' * (5 * Δ) ^ (-t' + α')) *
        ((n0 / 9 : ℕ) : ℝ) / 2592 ≤ ((P.biUnion T).card : ℝ) := by
  classical
  have hC' := hC
  obtain ⟨hPne, hPbox, hPsep, hPU, hm, hT⟩ := hC'
  have hΔ1 : Δ ≤ 1 := by linarith only [hΔsmall]
  have hρΔ : ρ ≤ Δ := by rw [← hΔρ]; nlinarith only [hΔ, hΔ1]
  have hρ1 : ρ ≤ 1 := hρΔ.trans hΔ1
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hTcard : ∀ x ∈ P, (T x).card = m := fun x hx => (hT x hx).1
  have hρη1 : 1 ≤ ρ ^ (-η) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (neg_nonpos.mpr hη)
  -- trimming the heavy atoms of all levels
  obtain ⟨Q, hQP, hQne, hQcard, hQrows⟩ := exists_trimHeavy_rows P m T
    (fun j : ℕ => slopeLabel (2 ^ j * Δ)) (fun j : ℕ => spatialLabel (Δ / 2 ^ j))
    (fun j : ℕ => c₀ * (2 ^ j * Δ) ^ s') (range (J₀ + 1)) hPne hm hTcard
    (fun j _ => by positivity) (by linarith only [hδ] : δ < 1 / 2) hbudget
  obtain ⟨V, hVdef⟩ : ∃ V : Plane → Finset Plane, V = trimHeavy P m T
      (fun j : ℕ => slopeLabel (2 ^ j * Δ)) (fun j : ℕ => spatialLabel (Δ / 2 ^ j))
      (fun j : ℕ => c₀ * (2 ^ j * Δ) ^ s') (range (J₀ + 1)) := ⟨_, rfl⟩
  rw [← hVdef] at hQrows
  -- cells
  obtain ⟨X, hXdef⟩ : ∃ X : ℤ × ℤ → Finset Plane,
      ∀ c, X c = Q.filter (fun x => pcell Δ x = c) := ⟨_, fun c => rfl⟩
  obtain ⟨Pc, hPcdef⟩ : ∃ Pc : ℤ × ℤ → Finset Plane,
      ∀ c, Pc c = P.filter (fun x => pcell Δ x = c) := ⟨_, fun c => rfl⟩
  obtain ⟨ω, hωdef⟩ : ∃ ω : ℝ, ω = ρ ^ η * Δ ^ d * P.card / 72 := ⟨_, rfl⟩
  have hPpos : (0 : ℝ) < P.card := by exact_mod_cast card_pos.mpr hPne
  have hω : 0 < ω := by
    have := Real.rpow_pos_of_pos hρ η
    have := Real.rpow_pos_of_pos hΔ d
    rw [hωdef]; positivity
  obtain ⟨cells, hcellsdef⟩ : ∃ cells : Finset (ℤ × ℤ), cells = (P.image (pcell Δ)).filter
      (fun c => ((Pc c).card : ℝ) ≤ 2 * (X c).card ∧ ω ≤ (X c).card) := ⟨_, rfl⟩
  have hXP : ∀ c, X c ⊆ P := fun c => by rw [hXdef]; exact (filter_subset _ _).trans hQP
  have hXQ : ∀ c, X c ⊆ Q := fun c => by rw [hXdef]; exact filter_subset _ _
  have hXlab : ∀ c, ∀ x ∈ X c, pcell Δ x = c := fun c x hx => by
    rw [hXdef] at hx; exact (mem_filter.mp hx).2
  have hXPc : ∀ c, X c ⊆ Pc c := fun c => by
    rw [hXdef, hPcdef]; exact filter_subset_filter _ hQP
  -- population of the good cells
  have hPsum : (P.card : ℝ) = ∑ c ∈ P.image (pcell Δ), ((Pc c).card : ℝ) := by
    have h := card_eq_sum_card_fiberwise (f := pcell Δ) (s := P) (t := P.image (pcell Δ))
      (fun x hx => mem_image_of_mem _ hx)
    rw [h, Nat.cast_sum]
    exact sum_congr rfl (fun c _ => by rw [hPcdef])
  have hQsum : (Q.card : ℝ) = ∑ c ∈ P.image (pcell Δ), ((X c).card : ℝ) := by
    have h := card_eq_sum_card_fiberwise (f := pcell Δ) (s := Q) (t := P.image (pcell Δ))
      (fun x hx => mem_image_of_mem _ (hQP hx))
    rw [h, Nat.cast_sum]
    exact sum_congr rfl (fun c _ => by rw [hXdef])
  have hocc : ((P.image (pcell Δ)).card : ℝ) * (ρ ^ η * Δ ^ d) ≤ 9 :=
    Submission.Lib.BR3TwoSided.Lower.occupied_cells hL hPne hρ hρΔ hΔ1
  have hrest : ∀ c ∈ (P.image (pcell Δ)).filter
      (fun c => ¬ (((Pc c).card : ℝ) ≤ 2 * (X c).card ∧ ω ≤ (X c).card)),
      ((Pc c).card : ℝ) ≤ 2 * (((Pc c).card : ℝ) - (X c).card) + 2 * ω := by
    intro c hc
    have hn := (mem_filter.mp hc).2
    have hle : ((X c).card : ℝ) ≤ (Pc c).card := by exact_mod_cast card_le_card (hXPc c)
    by_cases h1 : ((Pc c).card : ℝ) ≤ 2 * (X c).card
    · have h2 : ¬ ω ≤ (X c).card := fun h2 => hn ⟨h1, h2⟩
      push Not at h2
      linarith only [h1, h2, hle]
    · push Not at h1
      linarith only [h1, hω]
  have hsplit := sum_filter_add_sum_filter_not (P.image (pcell Δ))
    (fun c => ((Pc c).card : ℝ) ≤ 2 * (X c).card ∧ ω ≤ (X c).card) (fun c => ((Pc c).card : ℝ))
  rw [← hcellsdef] at hsplit
  have hgood : ∑ c ∈ cells, ((Pc c).card : ℝ) ≤ ∑ c ∈ cells, 2 * ((X c).card : ℝ) := by
    apply sum_le_sum
    intro c hc
    rw [hcellsdef] at hc
    exact (mem_filter.mp hc).2.1
  have hbad : ∑ c ∈ (P.image (pcell Δ)).filter
      (fun c => ¬ (((Pc c).card : ℝ) ≤ 2 * (X c).card ∧ ω ≤ (X c).card)), ((Pc c).card : ℝ)
      ≤ 2 * ((P.card : ℝ) - Q.card) + P.card / 4 := by
    calc _ ≤ ∑ c ∈ (P.image (pcell Δ)).filter
          (fun c => ¬ (((Pc c).card : ℝ) ≤ 2 * (X c).card ∧ ω ≤ (X c).card)),
          (2 * (((Pc c).card : ℝ) - (X c).card) + 2 * ω) := sum_le_sum hrest
      _ ≤ ∑ c ∈ P.image (pcell Δ), (2 * (((Pc c).card : ℝ) - (X c).card) + 2 * ω) := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro c _ _
          have hle : ((X c).card : ℝ) ≤ (Pc c).card := by exact_mod_cast card_le_card (hXPc c)
          linarith only [hle, hω]
      _ = 2 * ((P.card : ℝ) - Q.card) + 2 * ω * (P.image (pcell Δ)).card := by
          rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, ← hPsum, ← hQsum, sum_const,
            nsmul_eq_mul]
          ring
      _ ≤ 2 * ((P.card : ℝ) - Q.card) + P.card / 4 := by
          have : 2 * ω * (P.image (pcell Δ)).card = P.card / 36 *
              ((P.image (pcell Δ)).card * (ρ ^ η * Δ ^ d)) := by rw [hωdef]; ring
          rw [this]
          have : (P.card : ℝ) / 36 * ((P.image (pcell Δ)).card * (ρ ^ η * Δ ^ d)) ≤
              P.card / 36 * 9 := mul_le_mul_of_nonneg_left hocc (by positivity)
          linarith only [this]
  have hpop : (P.card : ℝ) ≤ 4 * ∑ c ∈ cells, ((X c).card : ℝ) := by
    have hQ2 : (P.card : ℝ) - Q.card ≤ 2 * δ * P.card := by linarith only [hQcard]
    have h2 : ∑ c ∈ cells, 2 * ((X c).card : ℝ) = 2 * ∑ c ∈ cells, ((X c).card : ℝ) :=
      (mul_sum _ _ _).symm
    have hδP : 4 * δ * (P.card : ℝ) ≤ P.card / 4 := by nlinarith only [hδ, hPpos]
    linarith only [hQ2, h2, hδP, hPsum, hsplit, hgood, hbad]
  have hcellsne : cells.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, sum_empty, mul_zero] at hpop
    linarith only [hpop, hPpos]
  -- caps of the good cells
  obtain ⟨A', hA'def⟩ : ∃ A' : ℝ, A' = max (2 * c₀ * 4 ^ s') (8 ^ s * ρ ^ (-η) * R₀ ^ (s - s')) :=
    ⟨_, rfl⟩
  rw [← hA'def] at hAc2
  have hA'1 : 1 ≤ A' := by
    have h8 : 1 ≤ (8 : ℝ) ^ s := Real.one_le_rpow (by norm_num) hs
    have hR : 1 ≤ R₀ ^ (s - s') :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hR₀ hR₀1 (by linarith only [hss'])
    have : 1 ≤ 8 ^ s * ρ ^ (-η) * R₀ ^ (s - s') := by
      have := mul_le_mul h8 hρη1 zero_le_one (by positivity)
      have := mul_le_mul this hR zero_le_one (by positivity)
      linarith only [this]
    rw [hA'def]
    exact this.trans (le_max_right _ _)
  have hcap : ∀ c ∈ cells, ∀ (z r : ℝ), Δ ≤ r → r ≤ 1 →
      (∑ x ∈ X c, (((V x).filter (fun l => |l 0 - z| ≤ r)).card : ℝ)) ≤
        (4 * A') * r ^ s' * ∑ x ∈ X c, ((V x).card : ℝ) := by
    intro c hc z r hΔr hr1
    have hcm := (mem_filter.mp (hcellsdef ▸ hc)).2
    have hnc := retained_cell_nc hC hρ hs hη hρ1 hΔ hss' hc₀.le hR₀ hρR₀ hJ₀ Q hQP
      ![c.1, c.2] z r hΔr hr1
    rw [← hVdef, ← hA'def] at hnc
    have hfQ : Q.filter (fun x => spatialLabel Δ x = ![c.1, c.2]) = X c := by
      rw [hXdef]; exact filter_congr (fun x _ => spatialLabel_eq_iff_pcell x c)
    have hfP : P.filter (fun x => spatialLabel Δ x = ![c.1, c.2]) = Pc c := by
      rw [hPcdef]; exact filter_congr (fun x _ => spatialLabel_eq_iff_pcell x c)
    rw [hfQ, hfP] at hnc
    have hrows : (X c).card * ((m : ℝ) / 2) ≤ ∑ x ∈ X c, ((V x).card : ℝ) := by
      calc (X c).card * ((m : ℝ) / 2) = ∑ _x ∈ X c, ((m : ℝ) / 2) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ X c, ((V x).card : ℝ) :=
            sum_le_sum (fun x hx => (hQrows x (hXQ c hx)).2.1)
    have hrs : 0 ≤ r ^ s' := Real.rpow_nonneg (by linarith only [hΔr, hΔ]) s'
    calc _ ≤ A' * r ^ s' * ((Pc c).card : ℝ) * m := hnc
      _ ≤ A' * r ^ s' * (2 * (X c).card) * m := by
          apply mul_le_mul_of_nonneg_right _ hmpos.le
          exact mul_le_mul_of_nonneg_left hcm.1 (by positivity)
      _ = (4 * A') * r ^ s' * ((X c).card * ((m : ℝ) / 2)) := by ring
      _ ≤ (4 * A') * r ^ s' * ∑ x ∈ X c, ((V x).card : ℝ) :=
          mul_le_mul_of_nonneg_left hrows (by positivity)
  -- the spread gain
  have hmax : max (ρ ^ (-η)) 1 = ρ ^ (-η) := max_eq_left hρη1
  have hconstS' : max (ρ ^ (-η)) 1 * 9 ^ s * ρ ^ (-η) * Δ ^ (-s) ≤
      Δ ^ (-ηa) * ((n0 / 9 : ℕ) : ℝ) := by rw [hmax]; exact hconstS
  have hconstP' : ρ ^ (-η) * 3 ^ d * Δ ^ d * P.card * 2026 * (16 * J * m) ≤
      Δ ^ (-ηa) * (m' * ω) := by
    have hfac : 0 ≤ Δ ^ d * P.card / 72 := by
      have := Real.rpow_nonneg hΔ.le d
      positivity
    have := mul_le_mul_of_nonneg_right hconstP hfac
    calc ρ ^ (-η) * 3 ^ d * Δ ^ d * P.card * 2026 * (16 * J * m)
        = ρ ^ (-η) * 3 ^ d * 2026 * (16 * J * m) * 72 * (Δ ^ d * P.card / 72) := by ring
      _ ≤ Δ ^ (-ηa) * (m' * ρ ^ η) * (Δ ^ d * P.card / 72) := this
      _ = Δ ^ (-ηa) * (m' * ω) := by rw [hωdef]; ring
  have hK : 1 ≤ 4 * A' := by linarith only [hA'1]
  exact spread_gain hBz hBc hca hca' hs (hs.trans hss') hd0 hd2
    hρ hΔ hΔρ hΔa h5a hΔsmall (by linarith only [hρη1] : (0 : ℝ) < ρ ^ (-η)) P T m hm
    hPbox hPsep hPU hTcard (fun x hx => (hT x hx).2.1)
    (fun x hx l hl => by
      have := (hT x hx).2.2.2.2 l hl
      unfold Submission.Lib.BR3Incidence.residual
      exact this)
    (fun x hx z r h1 h2 => by
      have := (hT x hx).2.2.2.1 z r h1 h2
      rwa [hTcard x hx] at this)
    (fun x hx l hl r h1 h2 => by
      have := hLT x hx l hl r h1 h2
      rwa [hTcard x hx] at this)
    cells hcellsne X V (fun c _ => hXP c) (fun c _ => hXlab c)
    (fun c hc => ((mem_filter.mp (hcellsdef ▸ hc)).2.2)) hω
    (fun c _ x hx => (hQrows x (hXQ c hx)).1)
    (fun c _ x hx => by
      have h1 := (hQrows x (hXQ c hx)).2.1
      have : (m' : ℝ) ≤ (V x).card := hm'm.trans h1
      exact_mod_cast this) hm'
    hcap hK hpop hJ hn0 hmz hconstS' hconstP' hAc1 hAc2 hAc3 hloss

end Submission.Lib.BR3CollisionGain
