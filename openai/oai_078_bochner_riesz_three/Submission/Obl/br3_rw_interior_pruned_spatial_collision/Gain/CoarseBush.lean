import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.UniformClasses
import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.FiniteCollision
import Submission.Obl.br3_rw_critical_endpoint.Cells
-- Adapted from LOT tree oai_078_bochner_riesz_three, obligation o168 (br3_rw_saturated_spatial_collision), branch x0620, file Submission/Obl/br3_rw_saturated_spatial_collision/CoarseBush.lean (commit c4314ea; own code of sessions x0618/x0620 on o168, first written by x0620; files under Adapted/ say where their own code came from). Only the namespace and module paths were changed (to Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain).

/-!
# The coarse bush of a retained incidence system

Own code (x0620). From a retained system (`Q ⊆ P`, rows `V x` of size between `m/2` and
`m`) whose coarse-cell laws are nonconcentrated in slope,

  `∑_{x ∈ Q, cell x = c} #{l ∈ V x : |l 0 - z| ≤ r} ≤ A r^s' #(P ∩ c) m`  (`Δ ≤ r ≤ 1`),

select coarse cells and, in each, the line cells of one heaviest dyadic class, trimmed to
one common size `μ`. The output is exactly the input of a coarse union bound with realized
coarse fibres (as in x0553's `coarse_union_bound`, o151 branch x0553, CoarseUnion.lean):

* the selected points `P'` (all points of the selected cells) carry a `1 / (3 S)` share of
  `P`;
* every chosen line cell of the cell of `x ∈ P'` is realized by a retained incidence of a
  point of that cell;
* all fibres have exactly `μ` labels;
* Frostman: `#{c' ∈ K (cell x) : dist (rep c') z ≤ r} ≤ 64 L max(A,1) 2^s' r^s' μ` for
  `r ≥ Δ`, where `rep` is the canonical representative line of a line cell.

The cells are those of o077's `Boot.cell` (side `Δ`, in point and in line coordinates).
-/

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_critical_endpoint.Boot (cell cellRep cellRep_spec
  coord_close_of_cell_eq abs_coord0_le_dist)

/-- Weight of a line cell `τ` in the retained law of the coarse cell `c`. -/
noncomputable def bushWeight (Δ : ℝ) (Q : Finset Plane) (V : Plane → Finset Plane)
    (c τ : ℤ × ℤ) : ℕ :=
  ∑ x ∈ Q.filter (fun x => cell Δ x = c), ((V x).filter (fun l => cell Δ l = τ)).card

/-- Occupied line cells of the retained law of the coarse cell `c`. -/
noncomputable def bushOcc (Δ : ℝ) (Q : Finset Plane) (V : Plane → Finset Plane)
    (c : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  ((Q.filter (fun x => cell Δ x = c)).biUnion V).image (cell Δ)

theorem sum_bushWeight_on (Δ : ℝ) (Q : Finset Plane) (V : Plane → Finset Plane)
    (c : ℤ × ℤ) (B : Finset (ℤ × ℤ)) :
    ∑ τ ∈ B, (bushWeight Δ Q V c τ : ℝ) =
      ∑ x ∈ Q.filter (fun x => cell Δ x = c),
        (((V x).filter (fun l => cell Δ l ∈ B)).card : ℝ) := by
  classical
  unfold bushWeight
  push_cast
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  exact_mod_cast sum_card_fiberwise_eq_card_filter (V x) B (cell Δ)

theorem sum_bushWeight_occ (Δ : ℝ) (Q : Finset Plane) (V : Plane → Finset Plane)
    (c : ℤ × ℤ) :
    ∑ τ ∈ bushOcc Δ Q V c, (bushWeight Δ Q V c τ : ℝ) =
      ∑ x ∈ Q.filter (fun x => cell Δ x = c), ((V x).card : ℝ) := by
  classical
  rw [sum_bushWeight_on]
  apply sum_congr rfl
  intro x hx
  congr 2
  apply filter_true_of_mem
  intro l hl
  exact mem_image.mpr ⟨l, mem_biUnion.mpr ⟨x, hx, hl⟩, rfl⟩

theorem sum_cells_card (Δ : ℝ) (P : Finset Plane) (Cs : Finset (ℤ × ℤ))
    (hCs : P.image (cell Δ) ⊆ Cs) :
    ∑ c ∈ Cs, ((P.filter (fun x => cell Δ x = c)).card : ℝ) = P.card := by
  classical
  have h := sum_fiberwise_of_maps_to (s := P) (t := Cs) (g := cell Δ)
    (fun x hx => hCs (mem_image_of_mem _ hx)) (fun _ => (1 : ℝ))
  simpa using h

set_option maxHeartbeats 1600000 in
/-- **The coarse bush.** -/
theorem exists_coarse_bush {Δ s' A δ : ℝ} {P Q : Finset Plane} {m : ℕ}
    {V : Plane → Finset Plane}
    (hΔ : 0 < Δ) (hΔ2 : Δ ≤ 1 / 2) (hs' : 0 ≤ s') (hA : 0 ≤ A) (hm : 0 < m)
    (hQP : Q ⊆ P) (hδ : δ ≤ 1 / 8) (hQret : (1 - 2 * δ) * (P.card : ℝ) ≤ Q.card)
    (hP : P.Nonempty)
    (hVrow : ∀ x ∈ Q, (m : ℝ) / 2 ≤ (V x).card) (hVm : ∀ x ∈ Q, (V x).card ≤ m)
    (hNC : ∀ c : ℤ × ℤ, ∀ z r : ℝ, Δ ≤ r → r ≤ 1 →
      (∑ x ∈ Q.filter (fun x => cell Δ x = c),
        (((V x).filter (fun l => |l 0 - z| ≤ r)).card : ℝ)) ≤
        A * r ^ s' * ((P.filter (fun x => cell Δ x = c)).card : ℝ) * m)
    {L S : ℕ} (hL : 0 < L) (hS : 0 < S)
    (hLbound : P.card * m < 2 ^ L) (hSbound : (Q.biUnion V).card < 2 ^ S)
    (θpop : ℝ)
    (hpop : ∑ c ∈ (P.image (cell Δ)).filter
      (fun c => ((P.filter (fun x => cell Δ x = c)).card : ℝ) < θpop),
        ((P.filter (fun x => cell Δ x = c)).card : ℝ) ≤ P.card / 6) :
    ∃ (P' : Finset Plane) (K : ℤ × ℤ → Finset (ℤ × ℤ)) (μ : ℕ),
      P' ⊆ P ∧ P'.Nonempty ∧ (P.card : ℝ) ≤ 2 * S * P'.card ∧ 0 < μ ∧
      (∀ x ∈ P', ∀ y ∈ P, cell Δ y = cell Δ x → y ∈ P') ∧
      (∀ x ∈ P', θpop ≤ ((P.filter (fun y => cell Δ y = cell Δ x)).card : ℝ)) ∧
      (∀ x ∈ P', ∀ B ⊆ K (cell Δ x),
        (B.card : ℝ) * ((P.filter (fun y => cell Δ y = cell Δ x)).card : ℝ) * m ≤
          32 * L * μ * ∑ y ∈ Q.filter (fun y => cell Δ y = cell Δ x),
            (((V y).filter (fun l => cell Δ l ∈ B)).card : ℝ)) ∧
      (∀ x ∈ P', ∀ c' ∈ K (cell Δ x), ∃ y ∈ Q, cell Δ y = cell Δ x ∧
        ∃ l ∈ V y, cell Δ l = c') ∧
      (∀ x ∈ P', (K (cell Δ x)).card = μ) ∧
      (∀ x ∈ P', ∀ (z : Plane) (r : ℝ), Δ ≤ r →
        (((K (cell Δ x)).filter (fun c' => dist (cellRep (Q.biUnion V) Δ c') z ≤ r)).card : ℝ)
          ≤ 64 * L * max A 1 * 2 ^ s' * r ^ s' * μ) := by
  classical
  set Pc : ℤ × ℤ → Finset Plane := fun c => P.filter (fun x => cell Δ x = c) with hPc
  set Qc : ℤ × ℤ → Finset Plane := fun c => Q.filter (fun x => cell Δ x = c) with hQc
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  -- good cells: at least a quarter of their points are retained
  set cells := (Q.image (cell Δ)).filter
    (fun c => (Pc c).card ≤ 4 * (Qc c).card ∧ θpop ≤ ((Pc c).card : ℝ)) with hcells
  have hQcPc : ∀ c, Qc c ⊆ Pc c := fun c => filter_subset_filter _ hQP
  -- the good, populous cells carry half of `P`
  have hgood : (P.card : ℝ) ≤ 2 * ∑ c ∈ cells, ((Pc c).card : ℝ) := by
    set Cs := P.image (cell Δ)
    set f : ℤ × ℤ → ℝ := fun c => ((Pc c).card : ℝ) with hf
    have hf0 : ∀ c, 0 ≤ f c := fun c => Nat.cast_nonneg _
    have htot : ∑ c ∈ Cs, f c = P.card := sum_cells_card Δ P Cs le_rfl
    have hgoodsub : Cs.filter (fun c => (Pc c).card ≤ 4 * (Qc c).card ∧
        θpop ≤ ((Pc c).card : ℝ)) ⊆ cells := by
      intro c hc
      obtain ⟨hcCs, hcg⟩ := mem_filter.mp hc
      refine mem_filter.mpr ⟨?_, hcg⟩
      obtain ⟨x, hxP, rfl⟩ := mem_image.mp hcCs
      have hpos : 0 < (Pc (cell Δ x)).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨hxP, rfl⟩⟩
      have hQpos : 0 < (Qc (cell Δ x)).card := by have := hcg.1; omega
      obtain ⟨y, hy⟩ := card_pos.mp hQpos
      obtain ⟨hyQ, hyc⟩ := mem_filter.mp hy
      exact mem_image.mpr ⟨y, hyQ, hyc⟩
    have hgood1 : ∑ c ∈ Cs.filter (fun c => (Pc c).card ≤ 4 * (Qc c).card ∧
        θpop ≤ ((Pc c).card : ℝ)), f c ≤ ∑ c ∈ cells, f c :=
      sum_le_sum_of_subset_of_nonneg hgoodsub (fun c _ _ => hf0 c)
    have hsplit := sum_filter_add_sum_filter_not Cs
      (fun c => (Pc c).card ≤ 4 * (Qc c).card ∧ θpop ≤ ((Pc c).card : ℝ)) f
    -- the complement is covered by the badly retained and the sparse cells
    have hnot : ∑ c ∈ Cs.filter (fun c => ¬ ((Pc c).card ≤ 4 * (Qc c).card ∧
        θpop ≤ ((Pc c).card : ℝ))), f c ≤
        ∑ c ∈ Cs.filter (fun c => ¬ (Pc c).card ≤ 4 * (Qc c).card), f c +
          ∑ c ∈ Cs.filter (fun c => ((Pc c).card : ℝ) < θpop), f c := by
      have hsub : Cs.filter (fun c => ¬ ((Pc c).card ≤ 4 * (Qc c).card ∧
          θpop ≤ ((Pc c).card : ℝ))) ⊆
          Cs.filter (fun c => ¬ (Pc c).card ≤ 4 * (Qc c).card) ∪
            Cs.filter (fun c => ((Pc c).card : ℝ) < θpop) := by
        intro c hc
        obtain ⟨hcCs, hcn⟩ := mem_filter.mp hc
        by_cases hg : (Pc c).card ≤ 4 * (Qc c).card
        · have hp : ((Pc c).card : ℝ) < θpop := by
            by_contra hp; push Not at hp; exact hcn ⟨hg, hp⟩
          exact mem_union_right _ (mem_filter.mpr ⟨hcCs, hp⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨hcCs, hg⟩)
      calc _ ≤ ∑ c ∈ Cs.filter (fun c => ¬ (Pc c).card ≤ 4 * (Qc c).card) ∪
            Cs.filter (fun c => ((Pc c).card : ℝ) < θpop), f c :=
            sum_le_sum_of_subset_of_nonneg hsub (fun c _ _ => hf0 c)
        _ ≤ _ := by
            have hui := sum_union_inter
              (s₁ := Cs.filter (fun c => ¬ (Pc c).card ≤ 4 * (Qc c).card))
              (s₂ := Cs.filter (fun c => ((Pc c).card : ℝ) < θpop)) (f := f)
            have h0 : 0 ≤ ∑ c ∈ Cs.filter (fun c => ¬ (Pc c).card ≤ 4 * (Qc c).card) ∩
                Cs.filter (fun c => ((Pc c).card : ℝ) < θpop), f c :=
              sum_nonneg (fun c _ => hf0 c)
            linarith
    -- badly retained cells lose three quarters of their points
    have hbad : 3 * ∑ c ∈ Cs.filter (fun c => ¬ (Pc c).card ≤ 4 * (Qc c).card), f c ≤
        4 * ((P.card : ℝ) - Q.card) := by
      have hQtot : ∑ c ∈ Cs, ((Qc c).card : ℝ) = Q.card :=
        sum_cells_card Δ Q Cs (image_subset_image hQP)
      have hdiff : ∀ c ∈ Cs, (0 : ℝ) ≤ ((Pc c).card : ℝ) - (Qc c).card := by
        intro c _
        have := card_le_card (hQcPc c)
        rw [sub_nonneg]; exact_mod_cast this
      have h1 : 3 * ∑ c ∈ Cs.filter (fun c => ¬ (Pc c).card ≤ 4 * (Qc c).card), f c ≤
          4 * ∑ c ∈ Cs.filter (fun c => ¬ (Pc c).card ≤ 4 * (Qc c).card),
          (((Pc c).card : ℝ) - (Qc c).card) := by
        rw [mul_sum, mul_sum]
        apply sum_le_sum
        intro c hc
        have hlt := (mem_filter.mp hc).2
        push Not at hlt
        have : (4 : ℝ) * (Qc c).card < (Pc c).card := by exact_mod_cast hlt
        simp only [hf]
        linarith
      have h2 : ∑ c ∈ Cs.filter (fun c => ¬ (Pc c).card ≤ 4 * (Qc c).card),
          (((Pc c).card : ℝ) - (Qc c).card) ≤ ∑ c ∈ Cs, (((Pc c).card : ℝ) - (Qc c).card) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun c hc _ => hdiff c hc)
      have h3 : ∑ c ∈ Cs, (((Pc c).card : ℝ) - (Qc c).card) = (P.card : ℝ) - Q.card := by
        rw [sum_sub_distrib, htot, hQtot]
      linarith
    have hsparse : ∑ c ∈ Cs.filter (fun c => ((Pc c).card : ℝ) < θpop), f c ≤ P.card / 6 :=
      hpop
    have hPQ : (P.card : ℝ) - Q.card ≤ 2 * δ * P.card := by linarith
    have hPpos : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
    nlinarith
  -- the class selection
  have hcellsocc : ∀ c ∈ cells, (bushOcc Δ Q V c).Nonempty := by
    intro c hc
    obtain ⟨x, hxQ, rfl⟩ := mem_image.mp (mem_filter.mp hc).1
    have hVx : 0 < (V x).card := by
      have := hVrow x hxQ
      have : (0 : ℝ) < (V x).card := by linarith
      exact_mod_cast this
    obtain ⟨l, hl⟩ := card_pos.mp hVx
    exact ⟨cell Δ l, mem_image.mpr ⟨l, mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨hxQ, rfl⟩, hl⟩, rfl⟩⟩
  have hwtpos : ∀ c ∈ cells, ∀ τ ∈ bushOcc Δ Q V c, 0 < bushWeight Δ Q V c τ := by
    intro c _ τ hτ
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hτ
    obtain ⟨x, hx, hlx⟩ := mem_biUnion.mp hl
    unfold bushWeight
    apply sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨x, hx, card_pos.mpr ⟨l, mem_filter.mpr ⟨hlx, rfl⟩⟩⟩
  have hwtL : ∀ c ∈ cells, ∀ τ ∈ bushOcc Δ Q V c, bushWeight Δ Q V c τ < 2 ^ L := by
    intro c _ τ _
    refine lt_of_le_of_lt ?_ hLbound
    unfold bushWeight
    calc ∑ x ∈ Qc c, ((V x).filter (fun l => cell Δ l = τ)).card
        ≤ ∑ x ∈ Qc c, m :=
          sum_le_sum (fun x hx => (card_filter_le _ _).trans (hVm x (mem_filter.mp hx).1))
      _ = (Qc c).card * m := by rw [sum_const, smul_eq_mul]
      _ ≤ P.card * m := Nat.mul_le_mul_right _
          (card_le_card ((hQcPc c).trans (filter_subset _ _)))
  have hoccS : ∀ c ∈ cells, (bushOcc Δ Q V c).card < 2 ^ S := by
    intro c _
    calc (bushOcc Δ Q V c).card ≤ ((Q.filter (fun x => cell Δ x = c)).biUnion V).card :=
          card_image_le
      _ ≤ (Q.biUnion V).card :=
          card_le_card (biUnion_subset_biUnion_of_subset_left _ (filter_subset _ _))
      _ < 2 ^ S := hSbound
  obtain ⟨sel, K, μ, hselcells, hμ, hpopsel, hK⟩ :=
    exists_uniform_classes cells (fun c => ((Pc c).card : ℝ)) (bushOcc Δ Q V)
      (bushWeight Δ Q V) hL hS hwtpos hwtL hcellsocc hoccS
  -- the selected points
  set P' := P.filter (fun x => cell Δ x ∈ sel) with hP'
  have hP'card : (P'.card : ℝ) = ∑ c ∈ sel, ((Pc c).card : ℝ) := by
    have h := sum_fiberwise_of_maps_to (s := P') (t := sel) (g := cell Δ)
      (fun x hx => (mem_filter.mp hx).2) (fun _ => (1 : ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one] at h
    rw [← h]
    apply sum_congr rfl
    intro c hc
    congr 2
    ext x
    simp only [hP', mem_filter, Pc]
    constructor
    · rintro ⟨⟨hxP, _⟩, hxc⟩; exact ⟨hxP, hxc⟩
    · rintro ⟨hxP, hxc⟩; exact ⟨⟨hxP, hxc ▸ hc⟩, hxc⟩
  have hPle : (P.card : ℝ) ≤ 2 * S * P'.card := by
    rw [hP'card]
    have hSr : (0 : ℝ) ≤ S := Nat.cast_nonneg S
    nlinarith [hgood, hpopsel]
  have hP'ne : P'.Nonempty := by
    rw [← card_pos]
    have hPpos : (0 : ℝ) < P.card := Nat.cast_pos.mpr hP.card_pos
    have : (0 : ℝ) < P'.card := by
      by_contra hle
      push Not at hle
      have : (P.card : ℝ) ≤ 0 := by
        calc (P.card : ℝ) ≤ 2 * S * P'.card := hPle
          _ ≤ 2 * S * 0 := by
              apply mul_le_mul_of_nonneg_left hle (by positivity)
          _ = 0 := by ring
      linarith
    exact_mod_cast this
  -- the total retained weight of a selected cell
  have htotal : ∀ c ∈ cells, ((Pc c).card : ℝ) * m ≤
      8 * ∑ τ ∈ bushOcc Δ Q V c, (bushWeight Δ Q V c τ : ℝ) := by
    intro c hc
    rw [sum_bushWeight_occ]
    have hgood : (Pc c).card ≤ 4 * (Qc c).card := (mem_filter.mp hc).2.1
    have hrow : ((Qc c).card : ℝ) * (m / 2) ≤ ∑ y ∈ Qc c, ((V y).card : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum (fun y hy => hVrow y (mem_filter.mp hy).1)
    have : ((Pc c).card : ℝ) ≤ 4 * (Qc c).card := by exact_mod_cast hgood
    nlinarith
  refine ⟨P', K, μ, filter_subset _ _, hP'ne, hPle, hμ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `P'` is a union of cells of `P`
    intro x hx y hyP hyx
    exact mem_filter.mpr ⟨hyP, hyx ▸ (mem_filter.mp hx).2⟩
  · -- the population floor
    intro x hx
    exact (mem_filter.mp (hselcells (mem_filter.mp hx).2)).2.2
  · -- the retained weight of any part of a fibre
    intro x hx B hB
    set c := cell Δ x with hcx
    have hcsel : c ∈ sel := (mem_filter.mp hx).2
    obtain ⟨hKocc, -, hKtransfer⟩ := hK c hcsel
    have ht := hKtransfer B
    have hKB : K c ∩ B = B := inter_eq_right.mpr hB
    have hoccB : bushOcc Δ Q V c ∩ B = B := inter_eq_right.mpr (hB.trans hKocc)
    rw [hKB, hoccB, sum_bushWeight_on Δ Q V c B] at ht
    have htot := htotal c (hselcells hcsel)
    have hB0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
    calc (B.card : ℝ) * ((P.filter (fun y => cell Δ y = c)).card : ℝ) * m
        = (B.card : ℝ) * (((Pc c).card : ℝ) * m) := by ring
      _ ≤ (B.card : ℝ) * (8 * ∑ τ ∈ bushOcc Δ Q V c, (bushWeight Δ Q V c τ : ℝ)) :=
          mul_le_mul_of_nonneg_left htot hB0
      _ = 8 * ((B.card : ℝ) * ∑ τ ∈ bushOcc Δ Q V c, (bushWeight Δ Q V c τ : ℝ)) := by ring
      _ ≤ 8 * (4 * L * μ * ∑ y ∈ Qc c, (((V y).filter (fun l => cell Δ l ∈ B)).card : ℝ)) :=
          mul_le_mul_of_nonneg_left ht (by norm_num)
      _ = _ := by ring
  · -- realization
    intro x hx c' hc'
    obtain ⟨hKocc, -, -⟩ := hK (cell Δ x) (mem_filter.mp hx).2
    obtain ⟨l, hl, rfl⟩ := mem_image.mp (hKocc hc')
    obtain ⟨y, hy, hly⟩ := mem_biUnion.mp hl
    obtain ⟨hyQ, hyc⟩ := mem_filter.mp hy
    exact ⟨y, hyQ, hyc, l, hly, rfl⟩
  · intro x hx
    exact (hK (cell Δ x) (mem_filter.mp hx).2).2.1
  · -- Frostman for the fibres
    intro x hx z r hΔr
    set c := cell Δ x with hcx
    have hcsel : c ∈ sel := (mem_filter.mp hx).2
    have hccells : c ∈ cells := hselcells hcsel
    obtain ⟨hKocc, hKcard, hKtransfer⟩ := hK c hcsel
    set Aset := (K c).filter (fun c' => dist (cellRep (Q.biUnion V) Δ c') z ≤ r) with hAset
    have hr0 : 0 < r := hΔ.trans_le hΔr
    have hμr : (0 : ℝ) ≤ μ := Nat.cast_nonneg μ
    have hconst : (1 : ℝ) ≤ 64 * L * max A 1 * 2 ^ s' := by
      have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
      have h2 : (1 : ℝ) ≤ max A 1 := le_max_right _ _
      have h3 : (1 : ℝ) ≤ 2 ^ s' := Real.one_le_rpow (by norm_num) hs'
      have h12 : (1 : ℝ) ≤ L * max A 1 := one_le_mul_of_one_le_of_one_le h1 h2
      nlinarith
    by_cases hrbig : 1 ≤ r + Δ
    · -- large radii: the trivial bound
      have hr2 : (1 : ℝ) / 2 ≤ r := by linarith
      have hrs : (1 : ℝ) ≤ 2 ^ s' * r ^ s' := by
        rw [← Real.mul_rpow (by norm_num) hr0.le]
        exact Real.one_le_rpow (by linarith) hs'
      have hcard : (Aset.card : ℝ) ≤ μ := by
        rw [← hKcard]; exact_mod_cast card_le_card (filter_subset _ _)
      calc (Aset.card : ℝ) ≤ μ := hcard
        _ ≤ 64 * L * max A 1 * (2 ^ s' * r ^ s') * μ := by
            have : (1 : ℝ) ≤ 64 * L * max A 1 * (2 ^ s' * r ^ s') := by
              have h4 : (1 : ℝ) ≤ 64 * L * max A 1 := by
                have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
                have h2 : (1 : ℝ) ≤ max A 1 := le_max_right _ _
                nlinarith
              nlinarith
            nlinarith
        _ = 64 * L * max A 1 * 2 ^ s' * r ^ s' * μ := by ring
    · push Not at hrbig
      -- the representatives within `r` have slopes within `r + Δ` of `z 0`
      set B := bushOcc Δ Q V c ∩ ((K c).filter
        (fun c' => dist (cellRep (Q.biUnion V) Δ c') z ≤ r)) with hB
      have htransfer := hKtransfer ((K c).filter
        (fun c' => dist (cellRep (Q.biUnion V) Δ c') z ≤ r))
      have hKA : K c ∩ (K c).filter (fun c' => dist (cellRep (Q.biUnion V) Δ c') z ≤ r) =
          Aset := by
        ext c'; simp [hAset]
      rw [hKA] at htransfer
      -- weight of `B` against the slope interval
      have hwB : ∑ τ ∈ B, (bushWeight Δ Q V c τ : ℝ) ≤
          A * (r + Δ) ^ s' * ((Pc c).card : ℝ) * m := by
        rw [sum_bushWeight_on]
        refine le_trans ?_ (hNC c (z 0) (r + Δ) (by linarith) hrbig.le)
        apply sum_le_sum
        intro y hy
        apply Nat.cast_le.mpr
        apply card_le_card
        intro l hl
        obtain ⟨hlV, hlB⟩ := mem_filter.mp hl
        refine mem_filter.mpr ⟨hlV, ?_⟩
        obtain ⟨hlocc, hlK⟩ := mem_inter.mp hlB
        obtain ⟨-, hlr⟩ := mem_filter.mp hlK
        have hex : ∃ l' ∈ Q.biUnion V, cell Δ l' = cell Δ l :=
          ⟨l, mem_biUnion.mpr ⟨y, (mem_filter.mp hy).1, hlV⟩, rfl⟩
        obtain ⟨-, hrepcell⟩ := cellRep_spec hex
        have hclose := (coord_close_of_cell_eq hΔ hrepcell).1
        have hz := (abs_coord0_le_dist (cellRep (Q.biUnion V) Δ (cell Δ l)) z).trans hlr
        calc |l 0 - z 0| ≤ |l 0 - cellRep (Q.biUnion V) Δ (cell Δ l) 0| +
              |cellRep (Q.biUnion V) Δ (cell Δ l) 0 - z 0| := abs_sub_le _ _ _
          _ ≤ Δ + r := by
              rw [abs_sub_comm] at hclose
              linarith
          _ = r + Δ := by ring
      -- the total weight of the cell
      have htot : ((Pc c).card : ℝ) * m ≤ 8 * ∑ τ ∈ bushOcc Δ Q V c, (bushWeight Δ Q V c τ : ℝ) := by
        rw [sum_bushWeight_occ]
        have hgood : (Pc c).card ≤ 4 * (Qc c).card := (mem_filter.mp hccells).2.1
        have hrow : ((Qc c).card : ℝ) * (m / 2) ≤ ∑ y ∈ Qc c, ((V y).card : ℝ) := by
          rw [← nsmul_eq_mul, ← sum_const]
          exact sum_le_sum (fun y hy => hVrow y (mem_filter.mp hy).1)
        have : ((Pc c).card : ℝ) ≤ 4 * (Qc c).card := by exact_mod_cast hgood
        nlinarith
      have hPcpos : (0 : ℝ) < ((Pc c).card : ℝ) := by
        have : x ∈ Pc c := mem_filter.mpr ⟨(mem_filter.mp hx).1, rfl⟩
        exact_mod_cast card_pos.mpr ⟨x, this⟩
      have hrΔ : (r + Δ) ^ s' ≤ 2 ^ s' * r ^ s' := by
        rw [← Real.mul_rpow (by norm_num) hr0.le]
        exact Real.rpow_le_rpow (by linarith) (by linarith) hs'
      have hAmax : A ≤ max A 1 := le_max_left _ _
      -- combine: `|Aset| * total ≤ 4 L μ * weight(B)`
      have hmain : (Aset.card : ℝ) * (((Pc c).card : ℝ) * m) ≤
          (64 * L * max A 1 * 2 ^ s' * r ^ s' * μ) * (((Pc c).card : ℝ) * m) := by
        have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
        have hAc : (0 : ℝ) ≤ (Aset.card : ℝ) := Nat.cast_nonneg _
        have hw0 : (0 : ℝ) ≤ ∑ τ ∈ B, (bushWeight Δ Q V c τ : ℝ) :=
          sum_nonneg (fun _ _ => Nat.cast_nonneg _)
        have hrs0 : (0 : ℝ) ≤ r ^ s' := (Real.rpow_pos_of_pos hr0 s').le
        have h2s0 : (0 : ℝ) ≤ 2 ^ s' := by positivity
        calc (Aset.card : ℝ) * (((Pc c).card : ℝ) * m)
            ≤ (Aset.card : ℝ) * (8 * ∑ τ ∈ bushOcc Δ Q V c, (bushWeight Δ Q V c τ : ℝ)) :=
              mul_le_mul_of_nonneg_left htot hAc
          _ = 8 * ((Aset.card : ℝ) * ∑ τ ∈ bushOcc Δ Q V c, (bushWeight Δ Q V c τ : ℝ)) := by
              ring
          _ ≤ 8 * (4 * L * μ * ∑ τ ∈ B, (bushWeight Δ Q V c τ : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              exact htransfer
          _ ≤ 8 * (4 * L * μ * (A * (r + Δ) ^ s' * ((Pc c).card : ℝ) * m)) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              exact mul_le_mul_of_nonneg_left hwB (by positivity)
          _ ≤ 8 * (4 * L * μ * (max A 1 * (2 ^ s' * r ^ s') * ((Pc c).card : ℝ) * m)) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply mul_le_mul_of_nonneg_right _ hmpos.le
              apply mul_le_mul_of_nonneg_right _ hPcpos.le
              exact mul_le_mul hAmax hrΔ (by positivity) (le_trans hA hAmax)
          _ ≤ (64 * L * max A 1 * 2 ^ s' * r ^ s' * μ) * (((Pc c).card : ℝ) * m) := by
              have : (0 : ℝ) ≤ L * μ * max A 1 * 2 ^ s' * r ^ s' * ((Pc c).card : ℝ) * m := by
                positivity
              nlinarith
      exact le_of_mul_le_mul_right hmain (by positivity)

end Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain
