/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/Localized/TwoEndsSharpAll.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Mathlib
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized.TwoEndsSharp
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized.TwoEndsAll

/-!
# Sharp two ends at a family of meshes

For each mesh `k` of a finite family `K`, the points are partitioned into square cells
(index `cl k x`, centre `ctr k (cl k x)`, side `w k`). Applying `two_ends_sharp` in every
cell of every mesh and keeping the lines retained at every mesh leaves pencils
`G x ⊆ T x` that miss at most `4 · #K · ε · #P · m` lines in total. Every retained line
`l` of `x` is shared by fewer than `Λ k / M k` points of the `k`-cell of `x`, at every
mesh `k ∈ K`, where `M k` is the exact pencil population of the fine line cells `cf k`.
-/

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_critical_endpoint.Boot (cell)

/-- Sharp two ends at every mesh of a finite family. -/
theorem two_ends_sharp_all {s d b α ηa ρa ca : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hd : 0 ≤ d)
    (hd2 : d ≤ 2)
    (hB : ∀ ρ : ℝ, 0 < ρ → ρ < ρa → ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      LCfg ρ ηa s d P m T → ca * ρ ^ (-b + α) * m ≤ ((P.biUnion T).card : ℝ))
    (hca : 0 ≤ ca)
    {ρ η ε : ℝ} {J m : ℕ} {D : Type*} [DecidableEq D]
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
    (w H A lam Λ Mc c₀ : ℕ → ℝ) (M : ℕ → ℕ) (cf : ℕ → Plane → D)
    (hK : ∀ k ∈ K,
      ρ ≤ w k / 2 ∧ w k ≤ 1 / 4 ∧ ρ / (2 * w k) ≤ H k ∧ 3 * H k < ρa ∧ H k ≤ 1 / 2 ∧
      128 * ((J : ℝ) * J) * A k ≤ (3 * H k) ^ (-ηa) ∧ 0 < lam k ∧ 0 < Mc k ∧
      288 * ρ ^ (-η) / (ε * lam k) ≤ A k ∧ 26 * ρ ^ (-η) / ε ≤ A k ∧ 9 ≤ A k ∧
      (∀ x ∈ P, |ctr k (cl k x) 0| ≤ 2 ∧
        |x 0 - ctr k (cl k x) 0| ≤ w k / 2 ∧ |x 1 - ctr k (cl k x) 1| ≤ w k / 2) ∧
      (∀ x ∈ P, lam k * w k ^ d * P.card ≤ (cellPts P cl k x).card) ∧
      (∀ a ∈ ({0, H k / 2} : Finset ℝ), ∀ b ∈ ({0, H k / 2} : Finset ℝ), ∀ x ∈ P,
        ∀ c : ℤ × ℤ, (((T x).filter (fun l =>
          cell (H k) (lnMapS (ctr k (cl k x)) (w k) a b l) = c)).card : ℝ) ≤ Mc k) ∧
      (∀ x ∈ P, ∀ l ∈ T x, ((T x).filter (fun l' => cf k l' = cf k l)).card = M k) ∧
      (∀ l l' : Plane, cf k l = cf k l' → |l' 0 - l 0| ≤ c₀ k) ∧
      2 * c₀ k ≤ H k ∧ c₀ k + 4 * (ρ / w k) ≤ H k ∧
      (∀ x ∈ P, ((cellPts P cl k x).card : ℝ) * (128 * J * Mc k) <
        Λ k * (ca * (3 * H k) ^ (-b + α)) * ε)) :
    ∃ G : Plane → Finset Plane, (∀ x ∈ P, G x ⊆ T x) ∧
      (P.card : ℝ) * m - ((∑ x ∈ P, (G x).card : ℕ) : ℝ) ≤ 4 * K.card * ε * P.card * m ∧
      ∀ x ∈ P, ∀ l ∈ G x, ∀ k ∈ K,
        (((cellPts P cl k x).filter (fun y => l ∈ T y)).card : ℝ) * M k < Λ k := by
  classical
  -- sharp two ends in each cell of each mesh
  have hcellTE : ∀ k c, ∃ Gc : Plane → Finset Plane, k ∈ K → c ∈ P.image (cl k) →
      (∀ x ∈ P.filter (fun x => cl k x = c), Gc x ⊆ T x) ∧
      ((P.filter (fun x => cl k x = c)).card : ℝ) * m -
        ((∑ x ∈ P.filter (fun x => cl k x = c), (Gc x).card : ℕ) : ℝ) ≤
          4 * ε * (P.filter (fun x => cl k x = c)).card * m ∧
      ∀ x ∈ P.filter (fun x => cl k x = c), ∀ l ∈ Gc x,
        (((P.filter (fun x => cl k x = c)).filter (fun y => l ∈ T y)).card : ℝ) * M k <
          Λ k := by
    intro k c
    by_cases hk : k ∈ K
    · by_cases hc : c ∈ P.image (cl k)
      · obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨hρw, hw4, hδh, h3, hH2, hloss, hlam, hMc, hAP, hAL, hA9, hctr, hmass, hcap,
          hcf, hcfsmall, hc₀, hc₀ρ, hΛ⟩ := hK k hk
        set S := P.filter (fun x => cl k x = cl k x₀) with hS
        have hSP : S ⊆ P := Finset.filter_subset _ _
        obtain ⟨Gc, h1, h2, h3'⟩ := two_ends_sharp hs hs1 hd hd2 hB hca hρ hρ1 hη hρw hw4
          hδh h3 hH2 hJ hloss hlam hε hm hMc hAP hAL hA9 (ctr k (cl k x₀)) (hctr x₀ hx₀).1
          P hPfrost S hSP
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
            intro a ha b hb x hx c
            have hxc : cl k x = cl k x₀ := (Finset.mem_filter.mp hx).2
            have := hcap a ha b hb x (hSP hx) c
            rw [hxc] at this
            exact this)
          (cf k) (fun x hx => hcf x (hSP hx)) hcfsmall hc₀ hc₀ρ
          (by
            have := hΛ x₀ hx₀
            simpa only [cellPts] using this)
        exact ⟨Gc, fun _ _ => ⟨h1, h2, h3'⟩⟩
      · exact ⟨T, fun _ h => absurd h hc⟩
    · exact ⟨T, fun h => absurd h hk⟩
  choose Gk hGk using hcellTE
  let G : Plane → Finset Plane := fun x =>
    (T x).filter (fun l => ∀ k ∈ K, l ∈ Gk k (cl k x) x)
  refine ⟨G, fun x _ => Finset.filter_subset _ _, ?_, ?_⟩
  · -- the discarded mass at one mesh
    have hmesh : ∀ k ∈ K, ∑ x ∈ P, ((T x \ Gk k (cl k x) x).card : ℝ) ≤
        4 * ε * P.card * m := by
      intro k hk
      have hgroup : (∑ x ∈ P, ((T x \ Gk k (cl k x) x).card : ℝ)) =
          ∑ c ∈ P.image (cl k), ∑ x ∈ P.filter (fun x => cl k x = c),
            ((T x \ Gk k (cl k x) x).card : ℝ) := by
        rw [Finset.sum_image']
        intro c _
        rfl
      rw [hgroup]
      have hcell : ∀ c ∈ P.image (cl k), ∑ x ∈ P.filter (fun x => cl k x = c),
          ((T x \ Gk k (cl k x) x).card : ℝ) ≤
            4 * ε * (P.filter (fun x => cl k x = c)).card * m := by
        intro c hc
        obtain ⟨hsub, hdisc, -⟩ := hGk k c hk hc
        have heq : ∀ x ∈ P.filter (fun x => cl k x = c),
            ((T x \ Gk k (cl k x) x).card : ℝ) = (m : ℝ) - (Gk k c x).card := by
          intro x hx
          have hxc : cl k x = c := (Finset.mem_filter.mp hx).2
          rw [hxc, Finset.card_sdiff_of_subset (hsub x hx)]
          have hle := Finset.card_le_card (hsub x hx)
          rw [(hT x (Finset.mem_filter.mp hx).1).1] at hle ⊢
          push_cast [hle]
          ring
        rw [Finset.sum_congr rfl heq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        push_cast at hdisc
        linarith
      calc (∑ c ∈ P.image (cl k), ∑ x ∈ P.filter (fun x => cl k x = c),
            ((T x \ Gk k (cl k x) x).card : ℝ)) ≤
          ∑ c ∈ P.image (cl k), 4 * ε * (P.filter (fun x => cl k x = c)).card * m :=
            Finset.sum_le_sum hcell
        _ = 4 * ε * m * ∑ c ∈ P.image (cl k), ((P.filter (fun x => cl k x = c)).card : ℝ) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro c _
            ring
        _ = 4 * ε * m * P.card := by
            congr 1
            have := Finset.card_eq_sum_card_image (cl k) P
            exact_mod_cast this.symm
        _ = 4 * ε * P.card * m := by ring
    -- all meshes together
    have hdisc : ∀ x ∈ P, ((T x).card : ℝ) - (G x).card ≤
        ∑ k ∈ K, ((T x \ Gk k (cl k x) x).card : ℝ) := by
      intro x _
      have hsub : T x \ G x ⊆ K.biUnion (fun k => T x \ Gk k (cl k x) x) := by
        intro l hl
        obtain ⟨hlT, hlG⟩ := Finset.mem_sdiff.mp hl
        have : ¬ ∀ k ∈ K, l ∈ Gk k (cl k x) x := by
          intro hall
          exact hlG (Finset.mem_filter.mpr ⟨hlT, hall⟩)
        push Not at this
        obtain ⟨k, hk, hlk⟩ := this
        exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_sdiff.mpr ⟨hlT, hlk⟩⟩
      have h1 : ((T x \ G x).card : ℝ) ≤
          ((K.biUnion (fun k => T x \ Gk k (cl k x) x)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have h2 : ((K.biUnion (fun k => T x \ Gk k (cl k x) x)).card : ℝ) ≤
          ∑ k ∈ K, ((T x \ Gk k (cl k x) x).card : ℝ) := by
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
      _ ≤ ∑ x ∈ P, ∑ k ∈ K, ((T x \ Gk k (cl k x) x).card : ℝ) := Finset.sum_le_sum hdisc
      _ = ∑ k ∈ K, ∑ x ∈ P, ((T x \ Gk k (cl k x) x).card : ℝ) := Finset.sum_comm
      _ ≤ ∑ _k ∈ K, 4 * ε * P.card * m := Finset.sum_le_sum hmesh
      _ = 4 * K.card * ε * P.card * m := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  · -- the retained lines are shared by few points of each cell
    intro x hx l hl k hk
    have hlk : l ∈ Gk k (cl k x) x := (Finset.mem_filter.mp hl).2 k hk
    have hc : cl k x ∈ P.image (cl k) := Finset.mem_image_of_mem _ hx
    obtain ⟨-, -, hret⟩ := hGk k (cl k x) hk hc
    have := hret x (Finset.mem_filter.mpr ⟨hx, rfl⟩) l hlk
    simpa only [cellPts] using this

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized
