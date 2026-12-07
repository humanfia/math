import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.ZoomInput
import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.CellCaps
import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.Adapted.CoarseUnion
import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.Adapted.SpreadBush.Skeleton
import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.Adapted.SpreadBush.Balanced
import Submission.Lib.BR3TwoSided.Repair

/-!
# The spread-bush gain for one low-collision configuration

Own code (x0698). Assembly of the route-(A) count on ONE two-sided configuration at scale
`ρ = Δ²` whose conditional slope collisions are small on the dyadic grid of splits
(spatial mesh `Δ / 2^j`, slope mesh `2^j Δ`, `j ≤ J`):

1. delete the heavy conditional atoms (x0618 `exists_trimHeavy_rows`);
2. the retained coarse `Δ`-cell laws are `s'`-nonconcentrated (x0620 `retained_cell_nc`);
3. heaviest dyadic bush classes of one size `μ` in populous cells (x0620 `exists_coarse_bush`);
4. any half of every bush has `≳ (5Δ)^(-t'+α') μ` distinct line cells (x0553
   `coarse_union_bound`, rate at `(s',d)`);
5. any half of a bush carries `≳ Δ^(-t+α) n0` occupied height bins (x0514
   `zoom_half_bound`, rate at `(s,d)`), fed by `rich_users`;
6. x0514's balanced count and skeleton combine them.

The output is an explicit lower bound for `#(P.biUnion T)`; all constants are explicit and
all numerical requirements are hypotheses (discharged for small `ρ` elsewhere).
-/

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain

open Finset
open Submission.Lib.BR3Incidence (Plane residual)
open Submission.Obl.br3_rw_critical_endpoint.Boot (cell cellRep)

/-- Cells of the critical-endpoint grid and the frozen spatial labels describe the same
partition. -/
theorem cell_eq_iff_spatialLabel (Δ : ℝ) (x : Plane) (c : ℤ × ℤ) :
    cell Δ x = c ↔ spatialLabel Δ x = ![c.1, c.2] := by
  constructor
  · intro h
    funext j
    fin_cases j
    · simp [spatialLabel, ← h, cell]
    · simp [spatialLabel, ← h, cell]
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [spatialLabel, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    simp only [cell, Prod.ext_iff]
    exact ⟨h0, h1⟩

/-- Centered lower populations leave only a small share of points in sparse cells. -/
theorem sparse_cells_le {ρ η d Δ : ℝ} {P : Finset Plane} (hL : Lower ρ η d P)
    (hP : P.Nonempty) (hρ : 0 < ρ) (hρΔ : ρ ≤ Δ) (hΔ1 : Δ ≤ 1) :
    ∑ c ∈ (P.image (cell Δ)).filter
      (fun c => ((P.filter (fun x => cell Δ x = c)).card : ℝ) < ρ ^ η * Δ ^ d * P.card / 54),
        ((P.filter (fun x => cell Δ x = c)).card : ℝ) ≤ P.card / 6 := by
  classical
  have hocc := Submission.Lib.BR3TwoSided.Lower.occupied_cells (P := P) (h := Δ) hL hP hρ hρΔ hΔ1
  have hpos : 0 < ρ ^ η * Δ ^ d := by
    have : 0 < Δ := hρ.trans_le hρΔ
    positivity
  set N : ℝ := ((P.image (cell Δ)).card : ℝ) with hN
  have hN' : N * (ρ ^ η * Δ ^ d) ≤ 9 := hocc
  set sparse := (P.image (cell Δ)).filter
      (fun c => ((P.filter (fun x => cell Δ x = c)).card : ℝ) < ρ ^ η * Δ ^ d * P.card / 54)
    with hsparse
  calc ∑ c ∈ sparse, ((P.filter (fun x => cell Δ x = c)).card : ℝ)
        ≤ ∑ c ∈ sparse, ρ ^ η * Δ ^ d * P.card / 54 :=
          sum_le_sum (fun c hc => (mem_filter.mp hc).2.le)
    _ ≤ N * (ρ ^ η * Δ ^ d * P.card / 54) := by
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [hN, hsparse]
        exact_mod_cast card_le_card (filter_subset _ _)
    _ = (N * (ρ ^ η * Δ ^ d)) * P.card / 54 := by ring
    _ ≤ 9 * P.card / 54 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul_of_nonneg_right hN' (Nat.cast_nonneg _)
    _ = P.card / 6 := by ring

set_option maxHeartbeats 4000000 in
/-- **The spread-bush gain on one configuration.** Small conditional collisions on the
dyadic grid `j ≤ J` force an explicit lower bound for the number of lines. -/
theorem gain_core
    {ρ η s d s' Δ R₀ δ : ℝ} {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (hC : Configuration ρ η s d P m T) (hLP : Lower ρ η d P)
    (hLT : ∀ x ∈ P, Lower ρ η s (T x))
    (hρ : 0 < ρ) (hΔ : 0 < Δ) (hΔρ : Δ * Δ = ρ) (hΔsmall : Δ ≤ 1 / 8)
    (hs : 0 ≤ s) (hss' : s ≤ s') (hd : 0 ≤ d) (hd2 : d ≤ 2) (hη : 0 ≤ η)
    (J : ℕ) (hR₀ : 0 < R₀) (hρR₀ : ρ ≤ R₀) (hJ : R₀ ≤ 2 ^ J * Δ / 2)
    (hδ : δ ≤ 1 / 8)
    (hbudget : ∑ j ∈ range (J + 1),
      conditionalCollision P m T (slopeLabel (2 ^ j * Δ)) (spatialLabel (Δ / 2 ^ j)) /
        (1 * (2 ^ j * Δ) ^ s') ≤ δ)
    {t α ηz ρz cz : ℝ}
    (hBz : ∀ ρ' : ℝ, 0 < ρ' → ρ' < ρz → ∀ (P' : Finset Plane) (m' : ℕ)
      (T' : Plane → Finset Plane), Adapted.SpreadBush.ZCfg ρ' ηz s d P' m' T' →
        cz * ρ' ^ (-t + α) * m' ≤ ((P'.biUnion T').card : ℝ))
    (hcz : 0 < cz) (hΔz : Δ < ρz)
    {t' α' ηa ρa ca : ℝ}
    (hBa : ∀ ρ' : ℝ, 0 < ρ' → ρ' < ρa → ∀ (P' : Finset Plane) (m' : ℕ)
      (T' : Plane → Finset Plane), Adapted.Coarse.Cfg ρ' ηa s' d P' m' T' →
        ca * ρ' ^ (-t' + α') * m' ≤ ((P'.biUnion T').card : ℝ))
    (hca : 0 < ca) (h5Δ : 5 * Δ < ρa)
    (L : ℕ) (hL : 0 < L) (hLbound : P.card * m < 2 ^ L)
    (hloss : 288 * ((L : ℝ) * L) *
      max (2 * L * ρ ^ (-η))
        (128 * L * max (max (2 * 1 * 4 ^ s') (8 ^ s * ρ ^ (-η) * R₀ ^ (s - s'))) 1 * 2 ^ s')
      ≤ (5 * Δ) ^ (-ηa))
    (n0 : ℕ)
    (hn0 : (n0 : ℝ) ≤ ((m : ℝ) / (2 * (64 * L))) / (ρ ^ (-η) * (2 * Δ) ^ s * m))
    (hn0pos : 0 < n0 / 9)
    (hconstS : max (ρ ^ (-η)) 1 * 9 ^ s * ρ ^ (-η) * Δ ^ (-s) ≤
      Δ ^ (-ηz) * ((n0 / 9 : ℕ) : ℝ))
    (hconstP : ρ ^ (-η) * 3 ^ d * 2026 * (2 * (64 * L)) * 54 ≤ Δ ^ (-ηz) * ρ ^ η) :
    (ρ ^ η * Δ ^ s * m / 18) * (cz * Δ ^ (-t + α) * ((n0 / 9 : ℕ) : ℝ)) *
      (ca * (5 * Δ) ^ (-t' + α') / 144) ≤ ((P.biUnion T).card : ℝ) := by
  classical
  obtain ⟨hPne, hPbox, hPsep, hPU, hm, hT⟩ := hC
  have hCfg : Configuration ρ η s d P m T := ⟨hPne, hPbox, hPsep, hPU, hm, hT⟩
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hρΔ : ρ ≤ Δ := by rw [← hΔρ]; nlinarith
  have hρ2Δ : ρ ≤ 2 * Δ := by linarith
  have hΔ1 : Δ ≤ 1 := by linarith
  have h2Δ1 : 2 * Δ ≤ 1 := by linarith
  have hΔ2 : Δ ≤ 1 / 2 := by linarith
  have hρ1 : ρ ≤ 1 := hρΔ.trans hΔ1
  have hs' : 0 ≤ s' := hs.trans hss'
  ------------------------------------------------------------------
  -- 1. heavy-atom removal on the dyadic grid
  set p : ℕ → Plane → ℤ := fun j => slopeLabel (2 ^ j * Δ) with hp
  set q : ℕ → Plane → Fin 2 → ℤ := fun j => spatialLabel (Δ / 2 ^ j) with hq
  set θ : ℕ → ℝ := fun j => 1 * (2 ^ j * Δ) ^ s' with hθdef
  have hθ : ∀ j ∈ range (J + 1), 0 < θ j := fun j _ => by
    simp only [hθdef]; positivity
  obtain ⟨Q, hQP, hQne, hQret, hVQ⟩ := exists_trimHeavy_rows P m T p q θ (range (J + 1))
    hPne hm (fun x hx => (hT x hx).1) hθ (by linarith) hbudget
  set V := trimHeavy P m T p q θ (range (J + 1)) with hV
  have hVT : ∀ x ∈ Q, V x ⊆ T x := fun x hx => (hVQ x hx).1
  have hVrow : ∀ x ∈ Q, (m : ℝ) / 2 ≤ (V x).card := fun x hx => (hVQ x hx).2.1
  have hVm : ∀ x ∈ Q, (V x).card ≤ m := fun x hx =>
    (card_le_card (hVT x hx)).trans (hT x (hQP hx)).1.le
  ------------------------------------------------------------------
  -- 2. nonconcentration of the retained coarse-cell laws
  set A' : ℝ := max (2 * 1 * 4 ^ s') (8 ^ s * ρ ^ (-η) * R₀ ^ (s - s')) with hA'def
  have hA' : 0 ≤ A' := le_max_of_le_left (by positivity)
  have hNC : ∀ c : ℤ × ℤ, ∀ z r : ℝ, Δ ≤ r → r ≤ 1 →
      (∑ x ∈ Q.filter (fun x => cell Δ x = c),
        (((V x).filter (fun l => |l 0 - z| ≤ r)).card : ℝ)) ≤
        A' * r ^ s' * ((P.filter (fun x => cell Δ x = c)).card : ℝ) * m := by
    intro c z r hΔr hr1
    have h := retained_cell_nc hCfg hρ hs hη hρ1 hΔ hss' (by norm_num : (0 : ℝ) ≤ 1) hR₀ hρR₀
      hJ Q hQP ![c.1, c.2] z r hΔr hr1
    have e1 : Q.filter (fun x => cell Δ x = c) =
        Q.filter (fun x => spatialLabel Δ x = ![c.1, c.2]) :=
      filter_congr (fun x _ => cell_eq_iff_spatialLabel Δ x c)
    have e2 : P.filter (fun x => cell Δ x = c) =
        P.filter (fun x => spatialLabel Δ x = ![c.1, c.2]) :=
      filter_congr (fun x _ => cell_eq_iff_spatialLabel Δ x c)
    rw [e1, e2]
    exact h
  ------------------------------------------------------------------
  -- 3. the coarse bush
  have hQVcard : (Q.biUnion V).card < 2 ^ L := by
    calc (Q.biUnion V).card ≤ ∑ x ∈ Q, (V x).card := card_biUnion_le
      _ ≤ ∑ x ∈ Q, m := sum_le_sum (fun x hx => hVm x hx)
      _ = Q.card * m := by rw [sum_const, smul_eq_mul]
      _ ≤ P.card * m := Nat.mul_le_mul_right _ (card_le_card hQP)
      _ < 2 ^ L := hLbound
  have hpop := sparse_cells_le hLP hPne hρ hρΔ hΔ1
  obtain ⟨P', K, μ, hP'P, hP'ne, hP'card, hμ, hclosed, hfloor, hmass, hreal, hKcard,
      hKfrost⟩ :=
    exists_coarse_bush (Δ := Δ) (s' := s') (A := A') (δ := δ) hΔ hΔ2 hs' hA' hm hQP hδ
      hQret hPne hVrow hVm hNC hL hL hLbound hQVcard (ρ ^ η * Δ ^ d * P.card / 54) hpop
  set cells := P'.image (cell Δ) with hcells
  have hμr : (0 : ℝ) < μ := Nat.cast_pos.mpr hμ
  -- the bush labels are realized by retained lines, so `μ < 2 ^ L`
  have hμL : μ < 2 ^ L := by
    obtain ⟨x₀, hx₀⟩ := hP'ne
    have hsub : K (cell Δ x₀) ⊆ (Q.biUnion V).image (cell Δ) := by
      intro c' hc'
      obtain ⟨y, hyQ, -, l, hl, hlc⟩ := hreal x₀ hx₀ c' hc'
      exact mem_image.mpr ⟨l, mem_biUnion.mpr ⟨y, hyQ, hl⟩, hlc⟩
    rw [← hKcard x₀ hx₀]
    exact (card_le_card hsub).trans_lt (card_image_le.trans_lt hQVcard)
  ------------------------------------------------------------------
  -- 4. the coarse union bound for every half of the bushes
  set A_c : ℝ := max (2 * L * ρ ^ (-η)) (128 * L * max A' 1 * 2 ^ s') with hA_cdef
  have hA_c1 : (1 : ℝ) ≤ A_c := by
    refine le_max_of_le_right ?_
    have h1 : (1 : ℝ) ≤ max A' 1 := le_max_right _ _
    have h2 : (1 : ℝ) ≤ 2 ^ s' := Real.one_le_rpow (by norm_num) hs'
    have h3 : (1 : ℝ) ≤ L * max A' 1 := one_le_mul_of_one_le_of_one_le hLr h1
    nlinarith
  have hP'box : ∀ x ∈ P', |x 0| ≤ 1 ∧ |x 1| ≤ 1 := fun x hx => hPbox x (hP'P hx)
  have hP'lt : P'.card < 2 ^ L := by
    have : P'.card ≤ P.card * m :=
      (card_le_card hP'P).trans (Nat.le_mul_of_pos_right _ hm)
    exact this.trans_lt hLbound
  have hP'frost : ∀ (z : Plane) (r : ℝ), ρ ≤ r →
      ((P'.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ A_c * r ^ d * P'.card := by
    intro z r hρr
    have hr0 : 0 < r := hρ.trans_le hρr
    by_cases hr1 : r ≤ 1
    · have hU := hPU z r hρr hr1
      have hsub : ((P'.filter (fun x => dist x z ≤ r)).card : ℝ) ≤
          ((P.filter (fun x => dist x z ≤ r)).card : ℝ) := by
        exact_mod_cast card_le_card (filter_subset_filter _ hP'P)
      have hLc : (P.card : ℝ) ≤ 2 * L * P'.card := hP'card
      calc ((P'.filter (fun x => dist x z ≤ r)).card : ℝ)
          ≤ ρ ^ (-η) * r ^ d * P.card := hsub.trans hU
        _ ≤ ρ ^ (-η) * r ^ d * (2 * L * P'.card) :=
            mul_le_mul_of_nonneg_left hLc (by positivity)
        _ = (2 * L * ρ ^ (-η)) * r ^ d * P'.card := by ring
        _ ≤ A_c * r ^ d * P'.card := by
            apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · push Not at hr1
      have hrd : (1 : ℝ) ≤ r ^ d := Real.one_le_rpow hr1.le hd
      calc ((P'.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ P'.card := by
            exact_mod_cast card_filter_le _ _
        _ = 1 * 1 * P'.card := by ring
        _ ≤ A_c * r ^ d * P'.card := by
            apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
            exact mul_le_mul hA_c1 hrd zero_le_one (by linarith)
  have hQVbox : ∀ l ∈ Q.biUnion V, |l 0| ≤ 1 ∧ |l 1| ≤ 1 := by
    intro l hl
    obtain ⟨y, hyQ, hly⟩ := mem_biUnion.mp hl
    exact (hT y (hQP hyQ)).2.1 l (hVT y hyQ hly)
  have hcoarse : ∀ G : ℤ × ℤ → Finset (ℤ × ℤ),
      (∀ c ∈ cells, G c ⊆ K c ∧ (K c).card ≤ 2 * (G c).card) →
      ca * (5 * Δ) ^ (-t' + α') * ((μ : ℝ) / 2) / 72 ≤ ((cells.biUnion G).card : ℝ) := by
    intro G hG
    have hGx : ∀ x ∈ P', G (cell Δ x) ⊆ K (cell Δ x) ∧
        (K (cell Δ x)).card ≤ 2 * (G (cell Δ x)).card :=
      fun x hx => hG _ (mem_image_of_mem _ hx)
    have hGreal : ∀ x ∈ P', ∀ c' ∈ G (cell Δ x), ∃ y ∈ P', cell Δ y = cell Δ x ∧
        ∃ l ∈ Q.biUnion V, cell Δ l = c' ∧ |y 1 - l 0 * y 0 - l 1| ≤ ρ := by
      intro x hx c' hc'
      obtain ⟨y, hyQ, hyc, l, hl, hlc⟩ := hreal x hx c' ((hGx x hx).1 hc')
      refine ⟨y, hclosed x hx y (hQP hyQ) hyc, hyc, l, mem_biUnion.mpr ⟨y, hyQ, hl⟩, hlc, ?_⟩
      exact (hT y (hQP hyQ)).2.2.2.2 l (hVT y hyQ hl)
    have hGcard : ∀ x ∈ P', (G (cell Δ x)).card < 2 ^ L ∧
        (μ : ℝ) / 2 ≤ (G (cell Δ x)).card := by
      intro x hx
      obtain ⟨hGK, hKG⟩ := hGx x hx
      refine ⟨(card_le_card hGK).trans_lt (by rw [hKcard x hx]; exact hμL), ?_⟩
      rw [hKcard x hx] at hKG
      have : (μ : ℝ) ≤ 2 * (G (cell Δ x)).card := by exact_mod_cast hKG
      linarith
    have hGfrost : ∀ x ∈ P', ∀ (z : Plane) (r : ℝ), Δ ≤ r →
        (((G (cell Δ x)).filter (fun c' => dist (cellRep (Q.biUnion V) Δ c') z ≤ r)).card : ℝ)
          ≤ A_c * r ^ s' * ((μ : ℝ) / 2) := by
      intro x hx z r hΔr
      have hsub : (((G (cell Δ x)).filter
            (fun c' => dist (cellRep (Q.biUnion V) Δ c') z ≤ r)).card : ℝ) ≤
          (((K (cell Δ x)).filter
            (fun c' => dist (cellRep (Q.biUnion V) Δ c') z ≤ r)).card : ℝ) := by
        exact_mod_cast card_le_card (filter_subset_filter _ (hGx x hx).1)
      have hr0 : 0 < r := hΔ.trans_le hΔr
      calc _ ≤ _ := hsub
        _ ≤ 64 * L * max A' 1 * 2 ^ s' * r ^ s' * μ := hKfrost x hx z r hΔr
        _ = (128 * L * max A' 1 * 2 ^ s') * r ^ s' * ((μ : ℝ) / 2) := by ring
        _ ≤ A_c * r ^ s' * ((μ : ℝ) / 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hb := Adapted.Coarse.coarse_union_bound hd2 hBa hca.le hρ hρΔ h5Δ hA_c1
      (by positivity : (0 : ℝ) < (μ : ℝ) / 2) hL (by simpa [hA_cdef, hA'def] using hloss)
      P' hP'ne hP'box hP'lt hP'frost (Q.biUnion V) hQVbox G hGreal hGcard hGfrost
    have hset : P'.biUnion (fun x => G (cell Δ x)) = cells.biUnion G := by
      rw [hcells, image_biUnion]
    rw [hset] at hb
    exact hb
  ------------------------------------------------------------------
  -- 5. the zoom bound for every half of every bush
  have hTup : ∀ x ∈ P, ∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ s * m := by
    intro x hx z r h1 h2
    have := (hT x hx).2.2.2.1 z r h1 h2
    rwa [(hT x hx).1] at this
  have hTlow : ∀ x ∈ P, ∀ l ∈ T x, ∀ r : ℝ, ρ ≤ r → r ≤ 1 →
      ρ ^ η * r ^ s * m ≤ (((T x).filter (fun v => dist v l ≤ r)).card : ℝ) := by
    intro x hx l hl r h1 h2
    have := hLT x hx l hl r h1 h2
    rwa [(hT x hx).1] at this
  set Z0 : ℝ := cz * Δ ^ (-t + α) * ((n0 / 9 : ℕ) : ℝ) with hZ0def
  set ω0 : ℝ := (ρ ^ η * Δ ^ d * P.card / 54) / (2 * (64 * L)) with hω0def
  have hPpos : (0 : ℝ) < P.card := Nat.cast_pos.mpr hPne.card_pos
  have hconstP' : ρ ^ (-η) * 3 ^ d * Δ ^ d * P.card * 2026 ≤ Δ ^ (-ηz) * ω0 := by
    have hk : 0 ≤ Δ ^ d * P.card / (54 * (2 * (64 * L))) := by positivity
    have h := mul_le_mul_of_nonneg_right hconstP hk
    have hLpos : (0 : ℝ) < L := by linarith
    calc ρ ^ (-η) * 3 ^ d * Δ ^ d * P.card * 2026
        = ρ ^ (-η) * 3 ^ d * 2026 * (2 * (64 * L)) * 54 *
            (Δ ^ d * P.card / (54 * (2 * (64 * L)))) := by field_simp
      _ ≤ Δ ^ (-ηz) * ρ ^ η * (Δ ^ d * P.card / (54 * (2 * (64 * L)))) := h
      _ = Δ ^ (-ηz) * ω0 := by rw [hω0def]; field_simp
  have hzoom : ∀ c ∈ cells, ∀ B ⊆ K c, (K c).card ≤ 2 * B.card →
      Z0 ≤ ∑ τ ∈ B, (Adapted.SpreadBush.hcount ρ Δ P T c τ : ℝ) := by
    intro c hc B hB hKB
    obtain ⟨x₀, hx₀, rfl⟩ := mem_image.mp hc
    set Pc := P.filter (fun y => cell Δ y = cell Δ x₀) with hPc
    set Qc := Q.filter (fun y => cell Δ y = cell Δ x₀) with hQc
    set Sm : ℝ := ∑ y ∈ Qc, (((V y).filter (fun l => cell Δ l ∈ B)).card : ℝ) with hSm
    have hmB : (B.card : ℝ) * Pc.card * m ≤ 32 * L * μ * Sm := hmass x₀ hx₀ B hB
    have hBμ : (μ : ℝ) ≤ 2 * B.card := by
      rw [← hKcard x₀ hx₀]; exact_mod_cast hKB
    have hBpos : (0 : ℝ) < B.card := by linarith
    have hSm0 : 0 ≤ Sm := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    have hmass' : (Pc.card : ℝ) * m ≤ (64 * L) * Sm := by
      have h1 : (B.card : ℝ) * ((Pc.card : ℝ) * m) ≤ (B.card : ℝ) * ((64 * L) * Sm) := by
        have h2 : 32 * (L : ℝ) * μ * Sm ≤ 32 * L * (2 * B.card) * Sm := by
          apply mul_le_mul_of_nonneg_right _ hSm0
          exact mul_le_mul_of_nonneg_left hBμ (by positivity)
        nlinarith
      exact le_of_mul_le_mul_left h1 hBpos
    have hQcPc : Qc ⊆ Pc := filter_subset_filter _ hQP
    have hX0 := rich_users (M := 64 * L) (by positivity) hm hQcPc
      (fun y hy => hVm y (mem_filter.mp hy).1) B hmass'
    set X0 := Qc.filter (fun y => (m : ℝ) / (2 * (64 * L)) ≤
      (((V y).filter (fun l => cell Δ l ∈ B)).card : ℝ)) with hX0def
    have hfl : ρ ^ η * Δ ^ d * P.card / 54 ≤ (Pc.card : ℝ) := hfloor x₀ hx₀
    have hω0 : ω0 ≤ X0.card :=
      (div_le_div_of_nonneg_right hfl (by positivity)).trans hX0
    have hω0pos : 0 < ω0 := by rw [hω0def]; positivity
    have hX0ne : X0.Nonempty := by
      rw [← card_pos]; exact_mod_cast hω0pos.trans_le hω0
    have hX0P : X0 ⊆ P := fun y hy => hQP (mem_filter.mp (mem_filter.mp hy).1).1
    have hX0Q : ∀ y ∈ X0, Adapted.SpreadBush.pcell Δ y = cell Δ x₀ :=
      fun y hy => (mem_filter.mp (mem_filter.mp hy).1).2
    have hn0' : ∀ y ∈ X0, n0 ≤
        (((T y).image (Adapted.SpreadBush.lcell Δ)).filter (fun τ => τ ∈ B)).card := by
      intro y hy
      obtain ⟨hyQc, hyw⟩ := mem_filter.mp hy
      have hyQ := (mem_filter.mp hyQc).1
      have hyP := hQP hyQ
      have hc := many_cells_of_many_lines hρ hΔ hρ2Δ h2Δ1 hm (hT y hyP).1 (hVT y hyQ)
        (hT y hyP).2.2.2.1 B hyw
      have : (n0 : ℝ) ≤ (((T y).image (cell Δ)).filter (fun τ => τ ∈ B)).card := hn0.trans hc
      exact_mod_cast this
    exact Adapted.SpreadBush.zoom_half_bound hBz hρ hΔ hΔρ hΔz hΔsmall hs P T m hPbox hPsep
      hPU (fun x hx => (hT x hx).1) (fun x hx l hl => ((hT x hx).2.1 l hl).1)
      (fun x hx l hl => (hT x hx).2.2.2.2 l hl) hTup hTlow hm (cell Δ x₀) B X0 hX0ne hX0P
      hX0Q n0 hn0' hn0pos ω0 hω0 hconstS hconstP'
  ------------------------------------------------------------------
  -- 6. the balanced count
  set K0 : ℝ := ρ ^ η * Δ ^ s * m / 18 with hK0def
  have hbal : ∀ (G : ℤ × ℤ → Finset (ℤ × ℤ)) (H0 : ℝ),
      (∀ c ∈ cells, ∀ τ ∈ G c, H0 ≤ (Adapted.SpreadBush.hcount ρ Δ P T c τ : ℝ)) →
      K0 * H0 * ((cells.biUnion G).card : ℝ) ≤ ((P.biUnion T).card : ℝ) := by
    intro G H0 hG
    exact Adapted.SpreadBush.balanced_count hρ hΔ hΔρ.le hρΔ hΔ1 P T m
      (fun x hx l hl => (hT x hx).2.2.2.2 l hl) hTlow cells id G H0 hG
  ------------------------------------------------------------------
  -- 7. the skeleton
  have hZ0 : 0 < Z0 := by
    rw [hZ0def]
    have : (0 : ℝ) < ((n0 / 9 : ℕ) : ℝ) := Nat.cast_pos.mpr hn0pos
    positivity
  have hK0 : 0 ≤ K0 := by rw [hK0def]; positivity
  have hKc : ∀ c ∈ cells, (K c).card = μ := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
    exact hKcard x hx
  have hsk := Adapted.SpreadBush.skeleton cells K
    (fun c τ => (Adapted.SpreadBush.hcount ρ Δ P T c τ : ℝ)) μ hZ0 hK0 hμ hKc hzoom hcoarse
    hbal
  calc (ρ ^ η * Δ ^ s * m / 18) * (cz * Δ ^ (-t + α) * ((n0 / 9 : ℕ) : ℝ)) *
        (ca * (5 * Δ) ^ (-t' + α') / 144)
      = K0 * (Z0 / μ) * (ca * (5 * Δ) ^ (-t' + α') * ((μ : ℝ) / 2) / 72) := by
        rw [hK0def, hZ0def]; field_simp; ring
    _ ≤ _ := hsk

end Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain
