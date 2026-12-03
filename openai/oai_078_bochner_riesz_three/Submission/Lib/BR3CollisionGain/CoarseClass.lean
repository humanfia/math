import Submission.Lib.BR3CollisionGain.ZoomClass

/-!
# The coarse count for halves of trimmed dyadic classes

Own code of session x0514 (o141 branch x0514).

For point cells `Q` with retained points `X Q` and retained rows `T' x ⊆ T x` whose
retained slope law is `s'`-nonconcentrated at scales `[Δ, 1]` (`hcap`), the trimmed dyadic
classes `C Q` (common size `mc`) are realized `s'`-nonconcentrated coarse fibres, and
`Submission.Lib.BR3CoarseBudget.coarse_union_bound` bounds the union of any choice of
halves `G Q ⊆ C Q` from below.
-/

namespace Submission.Lib.BR3CollisionGain

open Finset
open Submission.Lib.BR3Incidence (Plane residual)
open Submission.Lib.BR3SpreadBush

/-- Retained incidences of the points `X` with lines in the line cell `τ`. -/
noncomputable def retCount (Δ : ℝ) (X : Finset Plane) (T' : Plane → Finset Plane)
    (τ : ℤ × ℤ) : ℕ :=
  ∑ x ∈ X, ((T' x).filter (fun l => lcell Δ l = τ)).card

/-- The line cells met by the retained rows of the points `X`. -/
noncomputable def retLabels (Δ : ℝ) (X : Finset Plane) (T' : Plane → Finset Plane) :
    Finset (ℤ × ℤ) :=
  X.biUnion (fun x => (T' x).image (lcell Δ))

theorem sum_retCount_eq (Δ : ℝ) (X : Finset Plane) (T' : Plane → Finset Plane)
    (F : Finset (ℤ × ℤ)) :
    ∑ τ ∈ F, retCount Δ X T' τ = ∑ x ∈ X, ((T' x).filter (fun l => lcell Δ l ∈ F)).card := by
  simp only [retCount]
  rw [sum_comm]
  exact sum_congr rfl (fun x _ => (sum_filter_mem_eq F (T' x)).symm)

theorem card_retLabels_le (Δ : ℝ) (X : Finset Plane) (T' : Plane → Finset Plane) :
    (retLabels Δ X T').card ≤ ∑ x ∈ X, (T' x).card :=
  card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le))

/-- **Coarse count for halves of trimmed dyadic classes.** -/
theorem coarse_class_bound {s' d t' α' ηa' ρa' ca' : ℝ} (hd0 : 0 ≤ d) (hd2 : d ≤ 2)
    (hs' : 0 ≤ s')
    (hBc : ∀ ρ' : ℝ, 0 < ρ' → ρ' < ρa' → ∀ (P' : Finset Plane) (m' : ℕ)
      (T' : Plane → Finset Plane),
      ZCfg ρ' ηa' s' d P' m' T' → ca' * ρ' ^ (-t' + α') * m' ≤ ((P'.biUnion T').card : ℝ))
    (hca' : 0 ≤ ca')
    {ρ Δ A K Λ Ac : ℝ} {J mc : ℕ} (hρ : 0 < ρ) (hρΔ : ρ ≤ Δ)
    (h5a : 5 * Δ < ρa') (hmc : 0 < mc)
    (P : Finset Plane) (T : Plane → Finset Plane) (m : ℕ) (hm : 0 < m)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hPnc : ∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ A * r ^ d * P.card)
    (hA : 0 ≤ A)
    (hTcard : ∀ x ∈ P, (T x).card = m)
    (hTbox : ∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    (hTinc : ∀ x ∈ P, ∀ l ∈ T x, |residual x l| ≤ ρ)
    (cells : Finset (ℤ × ℤ)) (hne : cells.Nonempty)
    (X : ℤ × ℤ → Finset Plane) (T' : Plane → Finset Plane)
    (hXP : ∀ Q ∈ cells, X Q ⊆ P) (hXQ : ∀ Q ∈ cells, ∀ x ∈ X Q, pcell Δ x = Q)
    (hXne : ∀ Q ∈ cells, (X Q).Nonempty)
    (hT'sub : ∀ Q ∈ cells, ∀ x ∈ X Q, T' x ⊆ T x)
    (hcap : ∀ Q ∈ cells, ∀ (z r : ℝ), Δ ≤ r → r ≤ 1 →
      (∑ x ∈ X Q, (((T' x).filter (fun l => |l 0 - z| ≤ r)).card : ℝ)) ≤
        K * r ^ s' * ∑ x ∈ X Q, ((T' x).card : ℝ))
    (hK : 1 ≤ K)
    (hpop : (P.card : ℝ) ≤ Λ * J * ∑ Q ∈ cells, ((X Q).card : ℝ))
    (hJ : P.card * m < 2 ^ J)
    (Cl C : ℤ × ℤ → Finset (ℤ × ℤ)) (kc : ℤ × ℤ → ℕ)
    (hClD : ∀ Q ∈ cells, Cl Q ⊆ retLabels Δ (X Q) T')
    (hCl : ∀ Q ∈ cells, ∀ τ ∈ Cl Q, 2 ^ kc Q ≤ retCount Δ (X Q) T' τ ∧
      retCount Δ (X Q) T' τ < 2 ^ (kc Q + 1))
    (hmass : ∀ Q ∈ cells, ∑ x ∈ X Q, (T' x).card ≤ J * ∑ τ ∈ Cl Q, retCount Δ (X Q) T' τ)
    (hClsize : ∀ Q ∈ cells, (Cl Q).card ≤ 2 * mc)
    (hCsub : ∀ Q ∈ cells, C Q ⊆ Cl Q) (hCcard : ∀ Q ∈ cells, (C Q).card = mc)
    (hAc1 : A * Λ * J ≤ Ac) (hAc2 : 8 * J * K * 2 ^ s' ≤ Ac) (hAc3 : 2 ≤ Ac)
    (hloss : 288 * ((J : ℝ) * J) * Ac ≤ (5 * Δ) ^ (-ηa'))
    (G : ℤ × ℤ → Finset (ℤ × ℤ))
    (hG : ∀ Q ∈ cells, G Q ⊆ C Q ∧ (C Q).card ≤ 2 * (G Q).card) :
    ca' * (5 * Δ) ^ (-t' + α') * ((mc : ℝ) / 2) / 72 ≤ ((cells.biUnion G).card : ℝ) := by
  classical
  have hΔ : 0 < Δ := hρ.trans_le hρΔ
  obtain ⟨Pc, hPcdef⟩ : ∃ Pc : Finset Plane, Pc = cells.biUnion X := ⟨_, rfl⟩
  obtain ⟨V, hVdef⟩ : ∃ V : Finset Plane, V = Pc.biUnion T' := ⟨_, rfl⟩
  obtain ⟨Kf, hKfdef⟩ : ∃ Kf : ℤ × ℤ → Finset (ℤ × ℤ),
      ∀ c, Kf c = if c ∈ cells then G c else ∅ := ⟨_, fun c => rfl⟩
  have hPcmem : ∀ x ∈ Pc, ∃ Q ∈ cells, x ∈ X Q := fun x hx => mem_biUnion.mp (hPcdef ▸ hx)
  have hPcmem' : ∀ Q ∈ cells, ∀ x ∈ X Q, x ∈ Pc := fun Q hQ x hx =>
    hPcdef ▸ mem_biUnion.mpr ⟨Q, hQ, hx⟩
  have hVmem' : ∀ Q ∈ cells, ∀ x ∈ X Q, ∀ l ∈ T' x, l ∈ V := fun Q hQ x hx l hl =>
    hVdef ▸ mem_biUnion.mpr ⟨x, hPcmem' Q hQ x hx, hl⟩
  have hcellx : ∀ Q ∈ cells, ∀ x ∈ X Q, Submission.Lib.BR3CoarseBudget.cell Δ x = Q :=
    fun Q hQ x hx => hXQ Q hQ x hx
  have hKfx : ∀ Q ∈ cells, ∀ x ∈ X Q, Kf (Submission.Lib.BR3CoarseBudget.cell Δ x) = G Q := by
    intro Q hQ x hx
    rw [hcellx Q hQ x hx, hKfdef]
    simp only [hQ, ↓reduceIte]
  have hPcP : Pc ⊆ P := by
    intro x hx
    obtain ⟨Q, hQ, hxQ⟩ := hPcmem x hx
    exact hXP Q hQ hxQ
  have hPcne : Pc.Nonempty := by
    obtain ⟨Q, hQ⟩ := hne
    obtain ⟨x, hx⟩ := hXne Q hQ
    exact ⟨x, hPcmem' Q hQ x hx⟩
  have hdisj : ∀ Q ∈ cells, ∀ Q' ∈ cells, Q ≠ Q' → Disjoint (X Q) (X Q') := by
    intro Q hQ Q' hQ' hne'
    rw [disjoint_left]
    intro x hx hx'
    exact hne' ((hXQ Q hQ x hx).symm.trans (hXQ Q' hQ' x hx'))
  have hPccard : (Pc.card : ℝ) = ∑ Q ∈ cells, ((X Q).card : ℝ) := by
    rw [hPcdef, card_biUnion hdisj, Nat.cast_sum]
  have hJ1 : 1 ≤ J := by
    have hP0 : 0 < P.card := card_pos.mpr (hPcne.mono hPcP)
    have : 1 < 2 ^ J := lt_of_le_of_lt (Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_pos hP0 hm).ne') hJ
    by_contra h
    have : J = 0 := by omega
    subst this
    simp at *
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  -- incidence bound of the coarse scale in the `Cfg` form
  have hB' : ∀ ρ' : ℝ, 0 < ρ' → ρ' < ρa' → ∀ (P' : Finset Plane) (m' : ℕ)
      (T'' : Plane → Finset Plane),
      Submission.Lib.BR3CoarseBudget.Cfg ρ' ηa' s' d P' m' T'' →
        ca' * ρ' ^ (-t' + α') * m' ≤ ((P'.biUnion T'').card : ℝ) :=
    fun ρ' h1 h2 P' m' T'' hc =>
      hBc ρ' h1 h2 P' m' T'' ⟨hc.nonempty, hc.box, hc.sep, hc.frost, hc.mpos, hc.fiber⟩
  -- the points
  have hPcbox : ∀ x ∈ Pc, |x 0| ≤ 1 ∧ |x 1| ≤ 1 := fun x hx => hPbox x (hPcP hx)
  have hPclt : Pc.card < 2 ^ J := by
    have h1 : Pc.card ≤ P.card := card_le_card hPcP
    have h2 : P.card ≤ P.card * m := Nat.le_mul_of_pos_right _ hm
    omega
  have hPcfrost : ∀ (z : Plane) (r : ℝ), ρ ≤ r →
      ((Pc.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ Ac * r ^ d * Pc.card := by
    intro z r hr
    have hr0 : 0 < r := hρ.trans_le hr
    have hrd : 0 ≤ r ^ d := Real.rpow_nonneg hr0.le d
    by_cases hr1 : r ≤ 1
    · calc ((Pc.filter (fun x => dist x z ≤ r)).card : ℝ)
          ≤ ((P.filter (fun x => dist x z ≤ r)).card : ℝ) := by
            exact_mod_cast card_le_card (filter_subset_filter _ hPcP)
        _ ≤ A * r ^ d * P.card := hPnc z r hr hr1
        _ ≤ A * r ^ d * (Λ * J * Pc.card) := by
            rw [hPccard]
            exact mul_le_mul_of_nonneg_left hpop (by positivity)
        _ = (A * Λ * J) * r ^ d * Pc.card := by ring
        _ ≤ Ac * r ^ d * Pc.card := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right hAc1 hrd
    · push Not at hr1
      have h1 : 1 ≤ r ^ d := Real.one_le_rpow hr1.le hd0
      calc ((Pc.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ (Pc.card : ℝ) := by
            exact_mod_cast card_filter_le _ _
        _ = 1 * 1 * Pc.card := by ring
        _ ≤ Ac * r ^ d * Pc.card := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul (by linarith) h1 zero_le_one (by linarith)
  -- the lines
  have hVmem : ∀ l ∈ V, ∃ Q ∈ cells, ∃ x ∈ X Q, l ∈ T' x := by
    intro l hl
    obtain ⟨x, hx, hlx⟩ := mem_biUnion.mp (hVdef ▸ hl)
    obtain ⟨Q, hQ, hxQ⟩ := hPcmem x hx
    exact ⟨Q, hQ, x, hxQ, hlx⟩
  have hVbox : ∀ l ∈ V, |l 0| ≤ 1 ∧ |l 1| ≤ 1 := by
    intro l hl
    obtain ⟨Q, hQ, x, hxQ, hlx⟩ := hVmem l hl
    exact hTbox x (hXP Q hQ hxQ) l (hT'sub Q hQ x hxQ hlx)
  -- realized labels
  have hKreal : ∀ x ∈ Pc, ∀ c' ∈ Kf (Submission.Lib.BR3CoarseBudget.cell Δ x),
      ∃ y ∈ Pc, Submission.Lib.BR3CoarseBudget.cell Δ y =
          Submission.Lib.BR3CoarseBudget.cell Δ x ∧
        ∃ l ∈ V, Submission.Lib.BR3CoarseBudget.cell Δ l = c' ∧
          |y 1 - l 0 * y 0 - l 1| ≤ ρ := by
    intro x hx c' hc'
    obtain ⟨Q, hQ, hxQ⟩ := hPcmem x hx
    rw [hKfx Q hQ x hxQ] at hc'
    have hc'D := hClD Q hQ (hCsub Q hQ ((hG Q hQ).1 hc'))
    obtain ⟨y, hyQ, hy⟩ := mem_biUnion.mp hc'D
    obtain ⟨l, hl, hlc⟩ := mem_image.mp hy
    refine ⟨y, hPcmem' Q hQ y hyQ, ?_, l, hVmem' Q hQ y hyQ l hl, hlc, ?_⟩
    · rw [hcellx Q hQ y hyQ, hcellx Q hQ x hxQ]
    · have := hTinc y (hXP Q hQ hyQ) l (hT'sub Q hQ y hyQ hl)
      unfold Submission.Lib.BR3Incidence.residual at this
      exact this
  -- fibre sizes
  have hKcard : ∀ x ∈ Pc, (Kf (Submission.Lib.BR3CoarseBudget.cell Δ x)).card < 2 ^ J ∧
      (mc : ℝ) / 2 ≤ (Kf (Submission.Lib.BR3CoarseBudget.cell Δ x)).card := by
    intro x hx
    obtain ⟨Q, hQ, hxQ⟩ := hPcmem x hx
    rw [hKfx Q hQ x hxQ]
    refine ⟨?_, ?_⟩
    · have h1 : (G Q).card ≤ (retLabels Δ (X Q) T').card :=
        card_le_card (((hG Q hQ).1.trans (hCsub Q hQ)).trans (hClD Q hQ))
      have h2 := card_retLabels_le Δ (X Q) T'
      have h3 : ∑ y ∈ X Q, (T' y).card ≤ (X Q).card * m := by
        calc ∑ y ∈ X Q, (T' y).card ≤ ∑ _y ∈ X Q, m := sum_le_sum (fun y hy => by
              rw [← hTcard y (hXP Q hQ hy)]; exact card_le_card (hT'sub Q hQ y hy))
          _ = (X Q).card * m := by rw [sum_const, smul_eq_mul]
      have h4 : (X Q).card * m ≤ P.card * m := Nat.mul_le_mul_right _ (card_le_card (hXP Q hQ))
      omega
    · have := (hG Q hQ).2
      rw [hCcard Q hQ] at this
      have : (mc : ℝ) ≤ 2 * (G Q).card := by exact_mod_cast this
      linarith
  -- nonconcentration of the labels
  have hKfrost : ∀ x ∈ Pc, ∀ (z : Plane) (r : ℝ), Δ ≤ r →
      (((Kf (Submission.Lib.BR3CoarseBudget.cell Δ x)).filter (fun c' =>
        dist (Submission.Lib.BR3CoarseBudget.cellRep V Δ c') z ≤ r)).card : ℝ) ≤
        Ac * r ^ s' * ((mc : ℝ) / 2) := by
    intro x hx z r hr
    obtain ⟨Q, hQ, hxQ⟩ := hPcmem x hx
    rw [hKfx Q hQ x hxQ]
    obtain ⟨F, hFdef⟩ : ∃ F : Finset (ℤ × ℤ), F = (G Q).filter (fun c' =>
      dist (Submission.Lib.BR3CoarseBudget.cellRep V Δ c') z ≤ r) := ⟨_, rfl⟩
    rw [← hFdef]
    have hFCl : F ⊆ Cl Q := hFdef ▸ (filter_subset _ _).trans ((hG Q hQ).1.trans (hCsub Q hQ))
    have hr0 : 0 < r := hΔ.trans_le hr
    -- (a) labels against mass
    have ha : F.card * 2 ^ kc Q ≤ ∑ τ ∈ F, retCount Δ (X Q) T' τ :=
      class_card_mul_le (Cl Q) F (retCount Δ (X Q) T') (kc Q)
        (fun τ hτ => (hCl Q hQ τ hτ).1) hFCl
    -- (b), (c) the mass of `F` lies in the slope window `|l 0 - z 0| ≤ 2 r`
    have hb : ∑ τ ∈ F, retCount Δ (X Q) T' τ ≤
        ∑ y ∈ X Q, ((T' y).filter (fun l => |l 0 - z 0| ≤ 2 * r)).card := by
      rw [sum_retCount_eq]
      apply sum_le_sum
      intro y hy
      apply card_le_card
      intro l hl
      obtain ⟨hlT, hlF⟩ := mem_filter.mp hl
      refine mem_filter.mpr ⟨hlT, ?_⟩
      have hlV : l ∈ V := hVmem' Q hQ y hy l hlT
      have hrep := Submission.Lib.BR3CoarseBudget.cellRep_spec (V := V) (h := Δ)
        (c := lcell Δ l) ⟨l, hlV, rfl⟩
      have hclose := Submission.Lib.BR3CoarseBudget.coord_close_of_cell_eq hΔ
        (x := l) (y := Submission.Lib.BR3CoarseBudget.cellRep V Δ (lcell Δ l))
        (hrep.2.symm)
      have hdist := (mem_filter.mp (hFdef ▸ hlF)).2
      have h0 := Submission.Lib.BR3CoarseBudget.abs_coord0_le_dist
        (Submission.Lib.BR3CoarseBudget.cellRep V Δ (lcell Δ l)) z
      have e : l 0 - z 0 = (l 0 - Submission.Lib.BR3CoarseBudget.cellRep V Δ (lcell Δ l) 0) +
          (Submission.Lib.BR3CoarseBudget.cellRep V Δ (lcell Δ l) 0 - z 0) := by ring
      rw [e]
      calc _ ≤ |l 0 - Submission.Lib.BR3CoarseBudget.cellRep V Δ (lcell Δ l) 0| +
            |Submission.Lib.BR3CoarseBudget.cellRep V Δ (lcell Δ l) 0 - z 0| := abs_add_le _ _
        _ ≤ 2 * r := by linarith [hclose.1]
    -- (d) the cap
    have hMQ0 : (0 : ℝ) ≤ ∑ y ∈ X Q, ((T' y).card : ℝ) := sum_nonneg (fun _ _ => by positivity)
    have hd : (((∑ y ∈ X Q, ((T' y).filter (fun l => |l 0 - z 0| ≤ 2 * r)).card : ℕ)) : ℝ) ≤
        K * (2 * r) ^ s' * ∑ y ∈ X Q, ((T' y).card : ℝ) := by
      rw [Nat.cast_sum]
      by_cases h2r : 2 * r ≤ 1
      · exact hcap Q hQ (z 0) (2 * r) (by linarith) h2r
      · push Not at h2r
        have h1 : 1 ≤ (2 * r) ^ s' := Real.one_le_rpow h2r.le hs'
        calc ∑ y ∈ X Q, (((T' y).filter (fun l => |l 0 - z 0| ≤ 2 * r)).card : ℝ)
            ≤ ∑ y ∈ X Q, ((T' y).card : ℝ) :=
              sum_le_sum (fun y _ => by exact_mod_cast card_filter_le _ _)
          _ = 1 * 1 * ∑ y ∈ X Q, ((T' y).card : ℝ) := by ring
          _ ≤ K * (2 * r) ^ s' * ∑ y ∈ X Q, ((T' y).card : ℝ) := by
              apply mul_le_mul_of_nonneg_right _ hMQ0
              exact mul_le_mul hK h1 zero_le_one (by linarith)
    -- (e) the total mass of the cell against the class level
    have he : ∑ y ∈ X Q, ((T' y).card : ℝ) ≤ 4 * J * mc * 2 ^ kc Q := by
      have h1 := hmass Q hQ
      have h2 : ∑ τ ∈ Cl Q, retCount Δ (X Q) T' τ ≤ (Cl Q).card * 2 ^ (kc Q + 1) := by
        calc ∑ τ ∈ Cl Q, retCount Δ (X Q) T' τ ≤ ∑ _τ ∈ Cl Q, 2 ^ (kc Q + 1) :=
              sum_le_sum (fun τ hτ => (hCl Q hQ τ hτ).2.le)
          _ = (Cl Q).card * 2 ^ (kc Q + 1) := by rw [sum_const, smul_eq_mul]
      have h3 : ∑ y ∈ X Q, (T' y).card ≤ 4 * J * mc * 2 ^ kc Q := by
        have h4 := hClsize Q hQ
        calc ∑ y ∈ X Q, (T' y).card ≤ J * ((Cl Q).card * 2 ^ (kc Q + 1)) :=
              h1.trans (Nat.mul_le_mul_left _ h2)
          _ ≤ J * ((2 * mc) * 2 ^ (kc Q + 1)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4)
          _ = 4 * J * mc * 2 ^ kc Q := by rw [pow_succ]; ring
      have h5 : (((∑ y ∈ X Q, (T' y).card : ℕ)) : ℝ) ≤ ((4 * J * mc * 2 ^ kc Q : ℕ) : ℝ) := by
        exact_mod_cast h3
      rw [Nat.cast_sum] at h5
      push_cast at h5
      exact h5
    -- (f) conclusion
    have hk0 : (0 : ℝ) < 2 ^ kc Q := by positivity
    have hKr : 0 ≤ K * (2 * r) ^ s' := by
      have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 2 * r) s'
      have : (0 : ℝ) ≤ K := by linarith
      positivity
    have ha' : ((F.card * 2 ^ kc Q : ℕ) : ℝ) ≤ ((∑ τ ∈ F, retCount Δ (X Q) T' τ : ℕ) : ℝ) := by
      exact_mod_cast ha
    have hb' : ((∑ τ ∈ F, retCount Δ (X Q) T' τ : ℕ) : ℝ) ≤
        (((∑ y ∈ X Q, ((T' y).filter (fun l => |l 0 - z 0| ≤ 2 * r)).card : ℕ)) : ℝ) := by
      exact_mod_cast hb
    have hchain : (F.card : ℝ) * 2 ^ kc Q ≤ (K * (2 * r) ^ s' * (4 * J * mc)) * 2 ^ kc Q := by
      have e0 : ((F.card * 2 ^ kc Q : ℕ) : ℝ) = (F.card : ℝ) * 2 ^ kc Q := by push_cast; ring
      rw [← e0]
      calc ((F.card * 2 ^ kc Q : ℕ) : ℝ)
          ≤ (((∑ y ∈ X Q, ((T' y).filter (fun l => |l 0 - z 0| ≤ 2 * r)).card : ℕ)) : ℝ) :=
            ha'.trans hb'
        _ ≤ K * (2 * r) ^ s' * ∑ y ∈ X Q, ((T' y).card : ℝ) := hd
        _ ≤ K * (2 * r) ^ s' * (4 * J * mc * 2 ^ kc Q) := mul_le_mul_of_nonneg_left he hKr
        _ = (K * (2 * r) ^ s' * (4 * J * mc)) * 2 ^ kc Q := by ring
    have hF := le_of_mul_le_mul_right hchain hk0
    have h2r : (2 * r) ^ s' = 2 ^ s' * r ^ s' := Real.mul_rpow (by norm_num) hr0.le
    have hrs : 0 ≤ r ^ s' := Real.rpow_nonneg hr0.le s'
    have hmc0 : (0 : ℝ) ≤ mc := by positivity
    calc (F.card : ℝ) ≤ K * (2 * r) ^ s' * (4 * J * mc) := hF
      _ = (8 * J * K * 2 ^ s') * r ^ s' * ((mc : ℝ) / 2) := by rw [h2r]; ring
      _ ≤ Ac * r ^ s' * ((mc : ℝ) / 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hAc2 hrs
  have hμ : (0 : ℝ) < (mc : ℝ) / 2 := by
    have : (0 : ℝ) < mc := by exact_mod_cast hmc
    linarith
  have hmain := Submission.Lib.BR3CoarseBudget.coarse_union_bound hd2 hB' hca' hρ hρΔ h5a
    (by linarith : (1 : ℝ) ≤ Ac) hμ hJ1 hloss Pc hPcne hPcbox hPclt hPcfrost V hVbox Kf
    hKreal hKcard hKfrost
  have hsub : Pc.biUnion (fun x => Kf (Submission.Lib.BR3CoarseBudget.cell Δ x)) ⊆
      cells.biUnion G := by
    intro c hc
    obtain ⟨x, hx, hcx⟩ := mem_biUnion.mp hc
    obtain ⟨Q, hQ, hxQ⟩ := hPcmem x hx
    rw [hKfx Q hQ x hxQ] at hcx
    exact mem_biUnion.mpr ⟨Q, hQ, hcx⟩
  calc ca' * (5 * Δ) ^ (-t' + α') * ((mc : ℝ) / 2) / 72
      ≤ ((Pc.biUnion (fun x => Kf (Submission.Lib.BR3CoarseBudget.cell Δ x))).card : ℝ) :=
        hmain
    _ ≤ ((cells.biUnion G).card : ℝ) := by exact_mod_cast card_le_card hsub

end Submission.Lib.BR3CollisionGain
