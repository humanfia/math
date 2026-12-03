import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Coarse.Mass
import Submission.Obl.br3_rw_interior_pruned_spatial_collision.GlobalSource

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision

open scoped BigOperators
open Submission.Lib.BR3TwoSided (Configuration Lower Rate)

/-- The pair notation for grid labels gives the literal function-label degree cap. -/
theorem degreeCap_of_cell_users {ρ e a d t : ℝ} {P : Finset Plane}
    {V : Plane → Finset Plane}
    (h : ∀ τ : ℤ × ℤ,
      (((P.image (Coarse.cell a)).filter (fun c => ∃ x ∈ Coarse.cellPts P a c,
        ∃ l ∈ V x, Coarse.cell a l = τ)).card : ℝ) ≤ ρ ^ (-e) * a ^ (t - d)) :
    DegreeCap ρ e a d t P V := by
  classical
  intro j
  have hcard : (usedCells P V (pointCell a) (pointCell a) j).card ≤
      ((P.image (Coarse.cell a)).filter (fun c => ∃ x ∈ Coarse.cellPts P a c,
        ∃ l ∈ V x, Coarse.cell a l = (j 0, j 1))).card := by
    apply Finset.card_le_card_of_injOn (fun i : Fin 2 → ℤ => (i 0, i 1))
    · intro i hi
      obtain ⟨x, hxP, l, hl, hlj, rfl⟩ := (mem_usedCells P V _ _ j i).mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hxP, x,
        Coarse.mem_cellPts.mpr ⟨hxP, rfl⟩, l, hl, ?_⟩
      exact Prod.ext (congrFun hlj 0) (congrFun hlj 1)
    · intro i _ i' _ hii'
      ext n
      fin_cases n
      · exact congrArg Prod.fst hii'
      · exact congrArg Prod.snd hii'
  exact (Nat.cast_le.mpr hcard).trans (h (j 0, j 1))

/-- The one-scale coarse estimate prunes actual incidences and controls raw
point-cell degree, before any angular collision is considered. -/
theorem prune_one_scale_at {s d t α ηR DR c ρ ε eCap u a : ℝ} {J : ℕ}
    (hs : 0 ≤ s) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hB : ∀ r : ℝ, 0 < r → r < DR → ∀ (P : Finset Plane) (m : ℕ)
      (T : Plane → Finset Plane), Coarse.Cfg r ηR s d P m T →
      c * r ^ (-t + α) * m ≤ ((P.biUnion T).card : ℝ))
    (hc : 0 ≤ c) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hε : 0 ≤ ε) (hu : 0 ≤ u)
    (hρa : ρ ≤ a) (ha1 : a ≤ 1) (h5 : 5 * a < DR) (hJ : 1 ≤ J)
    (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane)
    (hPm : P.card * m < 2 ^ J) (hC : Configuration ρ ε s d P m T)
    (hLP : Lower ρ ε d P)
    (hloss : 288 * ((J : ℝ) * J) *
      ((4 * 3 ^ s * ρ ^ (-ε) * ρ ^ (-ε) / (ρ ^ u * ρ ^ u)) *
        ρ ^ (-u) / ρ ^ u) ≤ (5 * a) ^ (-ηR))
    (hMbig : 144 * (9 * ρ ^ (-ε) * a ^ (-d)) <
      (ρ ^ (-eCap) * a ^ (t - d) / ((J : ℝ) * J)) *
        (c * (5 * a) ^ (-t + α) * ρ ^ u)) :
    ∃ V : Plane → Finset Plane, (∀ x ∈ P, V x ⊆ T x) ∧
      (∑ x ∈ P, (((T x).card : ℝ) - (V x).card)) ≤
        ((J : ℝ) * ρ ^ u + J * J * ρ ^ u +
          J * (2 * ρ ^ u + 1 / ρ ^ (-u))) * P.card * m ∧
      DegreeCap ρ eCap a d t P V := by
  classical
  have ha : 0 < a := hρ.trans_le hρa
  have hJ0 : (0 : ℝ) < J := Nat.cast_pos.mpr (by omega)
  let M : ℝ := ρ ^ (-eCap) * a ^ (t - d) / ((J : ℝ) * J)
  have hM : 0 < M := by dsimp [M]; positivity
  have hconstant : 1 ≤ ρ ^ (-ε) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (neg_nonpos.mpr hε)
  have hsmall : ρ ^ u ≤ 1 := Real.rpow_le_one hρ.le hρ1 hu
  have hlarge : 1 ≤ ρ ^ (-u) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (neg_nonpos.mpr hu)
  have hpointNC : ∀ (z : Plane) (r : ℝ), ρ ≤ r →
      ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-ε) * r ^ d * P.card :=
    fun z r hr => hC.toIncidence.point_nc.count_le hconstant hd z r hr
  have hrowNC : ∀ x ∈ P, ∀ (z : Plane) (r : ℝ), ρ ≤ r →
      (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ ^ (-ε) * r ^ s * m := by
    intro x hx z r hr
    have hh := (hC.toIncidence.line_nc x hx).count_le hconstant hs z r hr
    simpa only [(hC.2.2.2.2.2 x hx).1] using hh
  have hcells : ((P.image (Coarse.cell a)).card : ℝ) ≤ 9 * ρ ^ (-ε) * a ^ (-d) :=
    occupied_cells_bound hρ hρa ha1 hC.1 hLP
  let V := Coarse.keptFibre P T a (ρ ^ u) (ρ ^ u) M
  have hcellnc := Coarse.cellnc_of_fibre_nc (h := a)
    (fun x hx => (hC.2.2.2.2.2 x hx).1) hrowNC
  have hremoved := Coarse.removed_mass hs hd2 hB hc hρ hρa h5
    hconstant hconstant (Real.rpow_pos_of_pos hρ u) hsmall
    (Real.rpow_pos_of_pos hρ u) hsmall (Real.rpow_pos_of_pos hρ u) hsmall
    hlarge hM hJ hC.2.2.2.2.1 hC.1 hC.2.1 hPm hpointNC
    (fun x hx => ⟨(hC.2.2.2.2.2 x hx).1, (hC.2.2.2.2.2 x hx).2.1,
      (hC.2.2.2.2.2 x hx).2.2.2.2⟩) hcellnc hcells hloss hMbig
  refine ⟨V, fun x _ => Coarse.keptFibre_subset _ _ _ x, hremoved, ?_⟩
  apply degreeCap_of_cell_users
  intro τ
  obtain ⟨hPcard, hcounts⟩ := Coarse.counts_lt_of_card_mul (h := a)
    hC.2.2.2.2.1 (fun x hx => (hC.2.2.2.2.2 x hx).1) hPm
  have hh := Coarse.kept_label_degree (P := P) (T := T) (h := a)
    (ρ ^ u) (ρ ^ u) M hM.le hJ
    (fun c hc c' hc' => ⟨(hcounts c hc c' hc').1,
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_lt (hcounts c hc c' hc').2⟩) τ
  refine hh.trans_eq ?_
  dsimp [M]
  field_simp

end Submission.Obl.br3_rw_interior_pruned_spatial_collision
