/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/Localized/TwoEndsAll.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Mathlib
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized.TwoEnds

/-!
# Two ends at a family of meshes

For each mesh `k` of a finite family `K`, the points are partitioned into square cells
(index `cl k x`, centre `ctr k (cl k x)`, side `w k`). Applying `two_ends_mass` in every
cell of every mesh and discarding the pencil lines in rich bins leaves retained pencils
`G x ⊆ T x` that miss at most `#K · ε · #P · m` lines in total. Every retained line `l` of
`x` is shared by fewer than `Λ k` points of the `k`-cell of `x`, at every mesh `k ∈ K`.
This is a generic finite bin-mass estimate. Its explicit threshold loses the
population per pencil per bin when used to count shared points; a sharp dual
fibre Frostman estimate requires retaining and cancelling that population.
-/

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)

/-- The points of `P` in the `k`-cell of `x`. -/
noncomputable def cellPts (P : Finset Plane) (cl : ℕ → Plane → ℤ × ℤ) (k : ℕ) (x : Plane) :
    Finset Plane :=
  P.filter (fun y => cl k y = cl k x)

/-- Two ends at every mesh of a finite family. -/
theorem two_ends_all {s d b α ηa ρa ca : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hd : 0 ≤ d)
    (hd2 : d ≤ 2)
    (hB : ∀ ρ : ℝ, 0 < ρ → ρ < ρa → ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      LCfg ρ ηa s d P m T → ca * ρ ^ (-b + α) * m ≤ ((P.biUnion T).card : ℝ))
    (hca : 0 ≤ ca)
    {ρ η ε : ℝ} {J m : ℕ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hε : 0 < ε) (hm : 0 < m) (hJ : 1 ≤ J)
    (P : Finset Plane)
    (hPfrost : ∀ (c : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      ((P.filter (fun x => dist x c ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ d * P.card)
    (hPcard : P.card < 2 ^ J)
    (T : Plane → Finset Plane)
    (hT : ∀ x ∈ P, (T x).card = m ∧ m < 2 ^ J ∧ (∀ l ∈ T x, |l 0| ≤ 1) ∧
      (∀ (c : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
        (((T x).filter (fun l => dist l c ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ s * m) ∧
      (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ))
    (K : Finset ℕ) (cl : ℕ → Plane → ℤ × ℤ) (ctr : ℕ → ℤ × ℤ → Plane)
    (w h A lam Λ : ℕ → ℝ)
    (hK : ∀ k ∈ K,
      ρ ≤ w k ∧ w k ≤ 1 / 4 ∧ ρ / (2 * w k) ≤ h k ∧ 3 * h k < ρa ∧
      128 * ((J : ℝ) * J) * A k ≤ (3 * h k) ^ (-ηa) ∧ 0 < lam k ∧
      8 * ρ ^ (-η) / (ε * lam k) ≤ A k ∧ 26 * ρ ^ (-η) / ε ≤ A k ∧ 1 ≤ A k ∧
      (∀ x ∈ P, |ctr k (cl k x) 0| ≤ 2 ∧
        |x 0 - ctr k (cl k x) 0| ≤ w k / 2 ∧ |x 1 - ctr k (cl k x) 1| ≤ w k / 2) ∧
      (∀ x ∈ P, lam k * w k ^ d * P.card ≤ (cellPts P cl k x).card) ∧
      (∀ x ∈ P, ((cellPts P cl k x).card : ℝ) * m * (128 * J * A k * h k ^ s) <
        Λ k * (ca * (3 * h k) ^ (-b + α)))) :
    ∃ G : Plane → Finset Plane, (∀ x ∈ P, G x ⊆ T x) ∧
      (P.card : ℝ) * m - ((∑ x ∈ P, (G x).card : ℕ) : ℝ) ≤ K.card * ε * P.card * m ∧
      ∀ x ∈ P, ∀ l ∈ G x, ∀ k ∈ K,
        (((cellPts P cl k x).filter (fun y => l ∈ T y)).card : ℝ) < Λ k := by
  classical
  -- the rich lines of `x` at mesh `k`, computed in its own cell
  let rich : ℕ → Plane → Finset Plane := fun k x =>
    richLines (cellPts P cl k x) T (ctr k (cl k x)) (w k) (h k) (Λ k) x
  have hrich_sub : ∀ k x, rich k x ⊆ T x := fun k x => Finset.filter_subset _ _
  -- at one mesh the rich lines are a small part of all lines
  have hmesh : ∀ k ∈ K, ((∑ x ∈ P, (rich k x).card : ℕ) : ℝ) ≤ ε * P.card * m := by
    intro k hk
    obtain ⟨hρw, hw4, hδh, h3, hloss, hlam, hAP, hAL, hA1, hctr, hmass, hΛ⟩ := hK k hk
    -- group the sum by cells
    have hgroup : (∑ x ∈ P, (rich k x).card) =
        ∑ c ∈ P.image (cl k), ∑ x ∈ P.filter (fun x => cl k x = c), (rich k x).card := by
      rw [Finset.sum_image']
      intro c _
      rfl
    rw [hgroup]
    push_cast
    have hcellsum : ∀ c ∈ P.image (cl k),
        (∑ x ∈ P.filter (fun x => cl k x = c), ((rich k x).card : ℝ)) ≤
          ε * (P.filter (fun x => cl k x = c)).card * m := by
      intro c hc
      obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hc
      set S := P.filter (fun x => cl k x = cl k x₀) with hS
      have hSeq : ∀ x ∈ S, cellPts P cl k x = S := by
        intro x hx
        have hxc : cl k x = cl k x₀ := (Finset.mem_filter.mp hx).2
        simp only [cellPts, hxc, hS]
      have hSP : S ⊆ P := Finset.filter_subset _ _
      have hrichS : ∀ x ∈ S, rich k x = richLines S T (ctr k (cl k x₀)) (w k) (h k) (Λ k) x := by
        intro x hx
        have hxc : cl k x = cl k x₀ := (Finset.mem_filter.mp hx).2
        simp only [rich, hSeq x hx, hxc]
      have hTE := two_ends_mass (s := s) (d := d) (b := b) (α := α) hs hs1 hd hd2 hB hca
        (ρ := ρ) (η := η) (w := w k) (h := h k) (A := A k) (lam := lam k) (ε := ε)
        (Λ := Λ k) (J := J) (m := m) hρ hρ1 hη hρw hw4 hδh h3 hJ hloss hlam hε hm hAP hAL hA1
        (ctr k (cl k x₀)) (hctr x₀ hx₀).1 P hPfrost S hSP
        (by
          intro x hx
          have hxc : cl k x = cl k x₀ := (Finset.mem_filter.mp hx).2
          have := hctr x (hSP hx)
          rw [hxc] at this
          exact ⟨this.2.1, this.2.2⟩)
        (by
          have := hmass x₀ hx₀
          simpa only [cellPts] using this)
        ((Finset.card_le_card hSP).trans_lt hPcard) T
        (fun x hx => hT x (hSP hx))
        (by
          have := hΛ x₀ hx₀
          simpa only [cellPts] using this)
      calc (∑ x ∈ S, ((rich k x).card : ℝ)) =
          ∑ x ∈ S, ((richLines S T (ctr k (cl k x₀)) (w k) (h k) (Λ k) x).card : ℝ) := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [hrichS x hx]
        _ = ((∑ x ∈ S, (richLines S T (ctr k (cl k x₀)) (w k) (h k) (Λ k) x).card : ℕ) : ℝ) := by
            push_cast; rfl
        _ ≤ ε * S.card * m := hTE
    calc (∑ c ∈ P.image (cl k), ∑ x ∈ P.filter (fun x => cl k x = c), ((rich k x).card : ℝ)) ≤
        ∑ c ∈ P.image (cl k), ε * (P.filter (fun x => cl k x = c)).card * m :=
          Finset.sum_le_sum hcellsum
      _ = ε * m * ∑ c ∈ P.image (cl k), ((P.filter (fun x => cl k x = c)).card : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro c _
          ring
      _ = ε * m * P.card := by
          congr 1
          have := Finset.card_eq_sum_card_image (cl k) P
          exact_mod_cast this.symm
      _ = ε * P.card * m := by ring
  -- the retained lines
  let G : Plane → Finset Plane := fun x => (T x).filter (fun l => ∀ k ∈ K, l ∉ rich k x)
  refine ⟨G, fun x _ => Finset.filter_subset _ _, ?_, ?_⟩
  · -- the discarded mass
    have hdisc : ∀ x ∈ P, ((T x).card : ℝ) - (G x).card ≤ ∑ k ∈ K, ((rich k x).card : ℝ) := by
      intro x _
      have hsub : T x \ G x ⊆ K.biUnion (fun k => rich k x) := by
        intro l hl
        obtain ⟨hlT, hlG⟩ := Finset.mem_sdiff.mp hl
        have : ¬ ∀ k ∈ K, l ∉ rich k x := by
          intro hall
          exact hlG (Finset.mem_filter.mpr ⟨hlT, hall⟩)
        push Not at this
        obtain ⟨k, hk, hlk⟩ := this
        exact Finset.mem_biUnion.mpr ⟨k, hk, hlk⟩
      have h1 : ((T x \ G x).card : ℝ) ≤ ((K.biUnion (fun k => rich k x)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have h2 : ((K.biUnion (fun k => rich k x)).card : ℝ) ≤ ∑ k ∈ K, ((rich k x).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have h3 : ((T x \ G x).card : ℝ) = (T x).card - (G x).card := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
        push_cast [Finset.card_le_card (Finset.filter_subset _ _)]
        ring
      linarith
    have htot : (P.card : ℝ) * m = ∑ x ∈ P, ((T x).card : ℝ) := by
      rw [Finset.sum_congr rfl (fun x hx => by rw [(hT x hx).1]), Finset.sum_const,
        nsmul_eq_mul]
    calc (P.card : ℝ) * m - ((∑ x ∈ P, (G x).card : ℕ) : ℝ) =
        ∑ x ∈ P, (((T x).card : ℝ) - (G x).card) := by
          rw [htot]; push_cast; rw [Finset.sum_sub_distrib]
      _ ≤ ∑ x ∈ P, ∑ k ∈ K, ((rich k x).card : ℝ) := Finset.sum_le_sum hdisc
      _ = ∑ k ∈ K, ∑ x ∈ P, ((rich k x).card : ℝ) := Finset.sum_comm
      _ ≤ ∑ _k ∈ K, ε * P.card * m := by
          apply Finset.sum_le_sum
          intro k hk
          have := hmesh k hk
          push_cast at this
          exact this
      _ = K.card * ε * P.card * m := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  · -- the retained lines are shared by few points of each cell
    intro x hx l hl k hk
    have hlT : l ∈ T x := (Finset.mem_filter.mp hl).1
    have hnot : l ∉ rich k x := (Finset.mem_filter.mp hl).2 k hk
    have hmassl : ((binMass (cellPts P cl k x) T (ctr k (cl k x)) (w k) (h k)
        (lbin (ctr k (cl k x)) (w k) (h k) l) : ℕ) : ℝ) < Λ k := by
      by_contra hge
      push Not at hge
      exact hnot (Finset.mem_filter.mpr ⟨hlT, hge⟩)
    have hcount : ((cellPts P cl k x).filter (fun y => l ∈ T y)).card ≤
        binMass (cellPts P cl k x) T (ctr k (cl k x)) (w k) (h k)
          (lbin (ctr k (cl k x)) (w k) (h k) l) := by
      unfold binMass
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      apply Finset.sum_le_sum
      intro y _
      split_ifs with hly
      · apply Finset.card_pos.mpr
        exact ⟨l, Finset.mem_filter.mpr ⟨hly, rfl⟩⟩
      · exact Nat.zero_le _
    calc (((cellPts P cl k x).filter (fun y => l ∈ T y)).card : ℝ) ≤
        ((binMass (cellPts P cl k x) T (ctr k (cl k x)) (w k) (h k)
          (lbin (ctr k (cl k x)) (w k) (h k) l) : ℕ) : ℝ) := by exact_mod_cast hcount
      _ < Λ k := hmassl

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized
