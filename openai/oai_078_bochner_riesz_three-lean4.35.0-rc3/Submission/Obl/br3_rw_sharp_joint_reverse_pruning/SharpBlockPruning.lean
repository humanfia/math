/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/SharpBlockPruning.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.BlockPopulation
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized.TwoEndsSharpAll

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

open Finset
open scoped BigOperators
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos)

namespace Pruning

/-- Sharp two ends on original block cells. Only the original pencils have
exact populations; all numerical tolerance budgets remain explicit. -/
theorem sharp_block_pruning {s d b α ηa ρa ca ρ η ε θ : ℝ} {J m : ℕ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hB : ∀ r : ℝ, 0 < r → r < ρa → ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      Localized.LCfg r ηa s d P m T → ca * r ^ (-b + α) * m ≤ ((P.biUnion T).card : ℝ))
    (hca : 0 ≤ ca) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η)
    (hε : 0 < ε) (hm : 0 < m) (hJ : 1 ≤ J)
    (N n : ℕ) (hscale : mesh N n ≤ ρ / 4)
    (P : Finset Plane) (hP : P.Nonempty)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1)
    (hPfrost : ∀ (c : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      ((P.filter (fun x => dist x c ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ d * P.card)
    (hPcard : P.card < 2 ^ J)
    (T : Plane → Finset Plane)
    (hT : ∀ x ∈ P, (T x).card = m ∧ m < 2 ^ J ∧ (∀ l ∈ T x, |l 0| ≤ 1) ∧
      (∀ (c : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
        (((T x).filter (fun l => dist l c ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ s * m) ∧
      (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ))
    (hregP : ∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
      (P.filter (fun z => grid (mesh N k) z = grid (mesh N k) x)).card =
        (P.filter (fun z => grid (mesh N k) z = grid (mesh N k) y)).card)
    (hregT : ∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
      ((T x).filter (fun z => grid (mesh N k) z = grid (mesh N k) l)).card =
        ((T y).filter (fun z => grid (mesh N k) z = grid (mesh N k) l')).card)
    (hprefix : ∀ k : ℕ, k ≤ n → ((P.image (grid (mesh N k))).card : ℝ) ≤
      ρ ^ (-θ) * (mesh N k) ^ (-d))
    (K : Finset ℕ) (A L : ℕ → ℝ)
    (hK : ∀ k ∈ K,
      k ≤ n ∧ ρ ≤ mesh N k / 2 ∧ mesh N k ≤ 1 / 4 ∧
      3 * (8 * ρ / mesh N k) < ρa ∧ 8 * ρ / mesh N k ≤ 1 / 2 ∧
      128 * ((J : ℝ) * J) * A k ≤ (3 * (8 * ρ / mesh N k)) ^ (-ηa) ∧
      288 * ρ ^ (-η) / (ε * ρ ^ θ) ≤ A k ∧ 26 * ρ ^ (-η) / ε ≤ A k ∧ 9 ≤ A k ∧
      ∀ x ∈ P,
        ((P.filter (fun y => grid (mesh N k) y = grid (mesh N k) x)).card : ℝ) *
            (128 * J * (208 * (2 : ℝ) ^ N + 2) ^ 2) <
          L k * (ca * (3 * (8 * ρ / mesh N k)) ^ (-b + α)) * ε) :
    ∃ G : Plane → Finset Plane,
      (∀ x ∈ P, G x ⊆ T x) ∧
      (P.card : ℝ) * m - (∑ x ∈ P, ((G x).card : ℝ)) ≤ 4 * K.card * ε * P.card * m ∧
      ∀ x ∈ P, ∀ l ∈ G x, ∀ k ∈ K,
        (((P.filter (fun y => grid (mesh N k) y = grid (mesh N k) x)).filter
          (fun y => l ∈ T y)).card : ℝ) < L k := by
  classical
  let H : ℕ → ℝ := fun k => 8 * ρ / mesh N k
  have hH k : 0 < H k := div_pos (by positivity) (mesh_pos N k)
  have hfine : ∀ k : ℕ, ∃ j : ℕ, k ∈ K →
      j ≤ n ∧ mesh N j ≤ H k / 4 ∧
      (∀ l l' : Plane, grid (mesh N j) l = grid (mesh N j) l' →
        |l' 0 - l 0| ≤ mesh N j) ∧
      ∀ (z : Plane) (w a b : ℝ), 0 < w → w ≤ 1 / 4 → |z 0| ≤ 2 →
        ∀ (U : Finset Plane) (M : ℕ),
          (∀ l ∈ U, (U.filter (fun l' =>
            grid (mesh N j) l' = grid (mesh N j) l)).card = M) →
          ∀ c : ℤ × ℤ,
            ((U.filter (fun l => grid (H k) (Localized.lnMapS z w a b l) = c)).card : ℝ) ≤
              (208 * (2 : ℝ) ^ N + 2) ^ 2 * M := by
    intro k
    by_cases hk : k ∈ K
    · have hw4 := (hK k hk).2.2.1
      have hH4 : H k ≤ 4 := by have := (hK k hk).2.2.2.2.1; dsimp [H]; linarith
      have hρH : ρ < H k := by
        dsimp [H]
        apply (lt_div_iff₀ (mesh_pos N k)).mpr
        nlinarith
      obtain ⟨j, hj⟩ := shifted_block_bin_population_le N n (hH k) hH4
        (by linarith : 4 * mesh N n < H k)
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => (hk h).elim⟩
  choose j hj using hfine
  obtain ⟨x₀, hx₀⟩ := hP
  have hnon : (T x₀).Nonempty := card_pos.mp (by rw [(hT x₀ hx₀).1]; exact hm)
  obtain ⟨l₀, hl₀⟩ := hnon
  let M : ℕ → ℕ := fun k => ((T x₀).filter (fun l =>
    grid (mesh N (j k)) l = grid (mesh N (j k)) l₀)).card
  have hM k : 0 < M k := card_pos.mpr ⟨l₀, mem_filter.mpr ⟨hl₀, rfl⟩⟩
  have hpop k (hk : k ∈ K) (x : Plane) (hx : x ∈ P) (l : Plane) (hl : l ∈ T x) :
      ((T x).filter (fun l' =>
        grid (mesh N (j k)) l' = grid (mesh N (j k)) l)).card = M k :=
    hregT (j k) (hj k hk).1 x hx x₀ hx₀ l hl l₀ hl₀
  let C : ℝ := (208 * (2 : ℝ) ^ N + 2) ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨G, hGT, hmass, hgood⟩ := Localized.two_ends_sharp_all hs hs1 hd hd2 hB hca
    hρ hρ1 hη hε hm hJ P hPfrost hPcard T hT K
    (fun k => grid (mesh N k)) (fun k => squareCenter (mesh N k)) (mesh N) H A
    (fun _ => ρ ^ θ) (fun k => L k * M k) (fun k => C * M k)
    (fun k => mesh N (j k)) M (fun k => grid (mesh N (j k))) (by
      intro k hk
      obtain ⟨hkn, hρw, hw4, h3, hH2, hloss, hAP, hAL, hA9, hΛ⟩ := hK k hk
      obtain ⟨hjn, hc₀, hsmall, hcap⟩ := hj k hk
      have hw := mesh_pos N k
      refine ⟨hρw, hw4, ?_, h3, hH2, hloss, by positivity,
        mul_pos hC (Nat.cast_pos.mpr (hM k)),
        hAP, hAL, hA9, ?_, ?_, ?_, hpop k hk, hsmall, by linarith [hH k], ?_, ?_⟩
      · have heq : ρ / (2 * mesh N k) = H k / 16 := by dsimp [H]; ring
        rw [heq]
        linarith [hH k]
      · intro x hx
        exact squareCenter_geometry hw hw4 (hPbox x hx)
      · intro x hx
        exact point_cell_lower_of_prefix hρ N k P (hregP k hkn) (hprefix k hkn) hx
      · intro a ha b hb x hx c
        exact hcap (squareCenter (mesh N k) (grid (mesh N k) x)) (mesh N k) a b hw hw4
          (squareCenter_geometry hw hw4 (hPbox x hx)).1 (T x) (M k) (hpop k hk x hx) c
      · have heq : H k = 8 * (ρ / mesh N k) := by dsimp [H]; ring
        rw [heq] at hc₀ ⊢
        linarith [div_pos hρ hw]
      · intro x hx
        have h := mul_lt_mul_of_pos_right (hΛ x hx) (Nat.cast_pos.mpr (hM k) : (0 : ℝ) < M k)
        simpa only [Localized.cellPts, C, H, mul_assoc, mul_left_comm, mul_comm] using h)
  refine ⟨G, hGT, ?_, ?_⟩
  · simpa only [Nat.cast_sum] using hmass
  · intro x hx l hl k hk
    have h := hgood x hx l hl k hk
    change _ * (M k : ℝ) < L k * (M k : ℝ) at h
    exact (mul_lt_mul_iff_left₀ (Nat.cast_pos.mpr (hM k) : (0 : ℝ) < M k)).mp h

end Pruning

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
