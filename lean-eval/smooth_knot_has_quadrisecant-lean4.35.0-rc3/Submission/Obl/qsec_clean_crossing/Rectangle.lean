import Mathlib
import Submission.Seed.Quadrisecant.Hex
import Submission.Seed.Quadrisecant.StripPath

namespace Submission.Obl.qsec_clean_crossing

open Set

/-- Disjoint nonempty compact sets have positive separation; the empty cases are harmless. -/
theorem compact_separation {X : Type*} [MetricSpace X] {A B : Set X}
    (hA : IsCompact A) (hB : IsCompact B) (hAB : Disjoint A B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ A, ∀ b ∈ B, ε ≤ dist a b := by
  rcases A.eq_empty_or_nonempty with rfl | hAn
  · exact ⟨1, by norm_num, by simp⟩
  rcases B.eq_empty_or_nonempty with rfl | hBn
  · exact ⟨1, by norm_num, by simp⟩
  obtain ⟨p, hp, hmin⟩ := (hA.prod hB).exists_isMinOn (hAn.prod hBn)
    (continuous_fst.dist continuous_snd).continuousOn
  have hne : p.1 ≠ p.2 := by
    intro heq
    exact Set.disjoint_left.mp hAB hp.1 (heq.symm ▸ hp.2)
  exact ⟨dist p.1 p.2, dist_pos.mpr hne, fun a ha b hb => hmin (show (a, b) ∈ A ×ˢ B from ⟨ha, hb⟩)⟩

/-- The steps in the seed Hex triangulation. -/
def gridStep {n : ℕ} (u v : Fin (n + 1) × Fin (n + 1)) : Prop :=
  ((u.1 : ℕ) + 1 = (v.1 : ℕ) ∧ u.2 = v.2) ∨
  (u.1 = v.1 ∧ (u.2 : ℕ) + 1 = (v.2 : ℕ)) ∨
  ((u.1 : ℕ) + 1 = (v.1 : ℕ) ∧ (u.2 : ℕ) + 1 = (v.2 : ℕ))

def gridEdge {n : ℕ} (u v : Fin (n + 1) × Fin (n + 1)) : Prop :=
  gridStep u v ∨ gridStep v u

def gridPoint (l dx dy : ℝ) {n : ℕ} (v : Fin (n + 1) × Fin (n + 1)) : ℝ × ℝ :=
  (l + (v.1 : ℕ) * dx, (v.2 : ℕ) * dy)

theorem gridStep_dist {l dx dy ε : ℝ} {n : ℕ}
    (hdx : 0 ≤ dx) (hdy : 0 ≤ dy) (hxe : dx < ε) (hye : dy < ε)
    {u v : Fin (n + 1) × Fin (n + 1)} (h : gridStep u v) :
    dist (gridPoint l dx dy u) (gridPoint l dx dy v) < ε := by
  have he : 0 < ε := hdx.trans_lt hxe
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hx' : (v.1 : ℝ) = (u.1 : ℝ) + 1 := by exact_mod_cast hx.symm
    simp only [gridPoint, Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, hx', hy]
    constructor <;> constructor <;> nlinarith
  · have hy' : (v.2 : ℝ) = (u.2 : ℝ) + 1 := by exact_mod_cast hy.symm
    simp only [gridPoint, Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, hx, hy']
    constructor <;> constructor <;> nlinarith
  · have hx' : (v.1 : ℝ) = (u.1 : ℝ) + 1 := by exact_mod_cast hx.symm
    have hy' : (v.2 : ℝ) = (u.2 : ℝ) + 1 := by exact_mod_cast hy.symm
    simp only [gridPoint, Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, hx', hy']
    constructor <;> constructor <;> nlinarith

theorem gridEdge_dist {l dx dy ε : ℝ} {n : ℕ}
    (hdx : 0 ≤ dx) (hdy : 0 ≤ dy) (hxe : dx < ε) (hye : dy < ε)
    {u v : Fin (n + 1) × Fin (n + 1)} (h : gridEdge u v) :
    dist (gridPoint l dx dy u) (gridPoint l dx dy v) < ε := by
  rcases h with h | h
  · exact gridStep_dist hdx hdy hxe hye h
  · rw [dist_comm]
    exact gridStep_dist hdx hdy hxe hye h

theorem gridPoint_mem {l dx dy W H : ℝ} {n : ℕ}
    (hdx : 0 ≤ dx) (hdy : 0 ≤ dy) (hx : (n : ℝ) * dx = W)
    (hy : (n : ℝ) * dy = H) (v : Fin (n + 1) × Fin (n + 1)) :
    gridPoint l dx dy v ∈ Icc l (l + W) ×ˢ Icc 0 H := by
  have hi : (v.1 : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ v.1.isLt
  have hj : (v.2 : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ v.2.isLt
  have hi0 : (0 : ℝ) ≤ (v.1 : ℕ) := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ (v.2 : ℕ) := Nat.cast_nonneg _
  change (l ≤ l + (v.1 : ℕ) * dx ∧ l + (v.1 : ℕ) * dx ≤ l + W) ∧
    (0 ≤ (v.2 : ℕ) * dy ∧ (v.2 : ℕ) * dy ≤ H)
  constructor <;> constructor <;> nlinarith

/-- A fine grid has a vertical crossing outside two separated compact obstacles
which contain the left and right sides respectively. -/
theorem rectangle_crossing (l W H : ℝ) (hW : 0 < W) (hH : 0 < H)
    (A B : Set (ℝ × ℝ)) (hA : IsCompact A) (hB : IsCompact B)
    (hAB : Disjoint A B)
    (hleft : {l} ×ˢ Icc 0 H ⊆ A)
    (hright : {l + W} ×ˢ Icc 0 H ⊆ B) :
    ∃ γ : unitInterval → ℝ × ℝ, Continuous γ ∧ (γ 0).2 = 0 ∧ (γ 1).2 = H ∧
      ∀ s, γ s ∈ Icc l (l + W) ×ˢ Icc 0 H ∧ γ s ∉ A ∪ B := by
  classical
  obtain ⟨η, hη, hsep⟩ := compact_separation hA hB hAB
  let ε := η / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((W + H) / ε)
  let n := N + 1
  have hn : 0 < n := Nat.succ_pos N
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmesh : W + H < (n : ℝ) * ε := by
    have hN' : (W + H) / ε < (n : ℝ) := by
      exact lt_trans hN (by dsimp [n]; norm_num)
    exact (div_lt_iff₀ hε).mp hN'
  let dx := W / n
  let dy := H / n
  have hdx : 0 ≤ dx := (div_pos hW hnR).le
  have hdy : 0 ≤ dy := (div_pos hH hnR).le
  have hxe : dx < ε := (div_lt_iff₀ hnR).mpr (by nlinarith)
  have hye : dy < ε := (div_lt_iff₀ hnR).mpr (by nlinarith)
  have hx : (n : ℝ) * dx = W := mul_div_cancel₀ W (ne_of_gt hnR)
  have hy : (n : ℝ) * dy = H := mul_div_cancel₀ H (ne_of_gt hnR)
  let V := Fin (n + 1) × Fin (n + 1)
  let g : V → ℝ × ℝ := gridPoint l dx dy
  let near (K : Set (ℝ × ℝ)) (p : ℝ × ℝ) := ∃ z ∈ K, dist p z < ε
  let C : V → Prop := fun v => near A (g v) ∨ near B (g v)
  have hgmem (v : V) : g v ∈ Icc l (l + W) ×ˢ Icc 0 H :=
    gridPoint_mem hdx hdy hx hy v
  have hedge {u v : V} (h : gridEdge u v) : dist (g u) (g v) < ε :=
    gridEdge_dist hdx hdy hxe hye h
  have hnear {p q : ℝ × ℝ} (hp : near A p) (hq : near B q)
      (hpq : dist p q < ε) : False := by
    obtain ⟨a, ha, hpa⟩ := hp
    obtain ⟨b, hb, hqb⟩ := hq
    have ht := dist_triangle4 a p q b
    have hs := hsep a ha b hb
    rw [dist_comm a p] at ht
    dsimp [ε] at hpa hqb hpq
    linarith
  have hL {v : V} (hv : v.1 = 0) : near A (g v) := by
    refine ⟨g v, hleft ?_, by simpa using hε⟩
    refine ⟨?_, (hgmem v).2⟩
    simp [g, gridPoint, hv]
  have hR {v : V} (hv : v.1 = Fin.last n) : near B (g v) := by
    refine ⟨g v, hright ?_, by simpa using hε⟩
    refine ⟨?_, (hgmem v).2⟩
    simp [g, gridPoint, hv, hx]
  have hhex := Submission.Seed.Quadrisecant.qsc_strip_finite_rectangular_crossing n n hn hn C
  change (∃ (q : ℕ) (v : Fin (q + 1) → V), 0 < q ∧ (v 0).1 = 0 ∧
    (v (Fin.last q)).1 = Fin.last n ∧ (∀ i, C (v i)) ∧
      ∀ i : Fin q, gridEdge (v i.castSucc) (v i.succ)) ∨
    (∃ (q : ℕ) (v : Fin (q + 1) → V), 0 < q ∧ (v 0).2 = 0 ∧
    (v (Fin.last q)).2 = Fin.last n ∧ (∀ i, ¬ C (v i)) ∧
      ∀ i : Fin q, gridEdge (v i.castSucc) (v i.succ)) at hhex
  rcases hhex with ⟨q, v, hq, hv0, hvq, hCv, hEv⟩ | ⟨q, v, hq, hv0, hvq, hCv, hEv⟩
  · have hall : ∀ i, near A (g (v i)) := by
      intro i
      induction i using Fin.induction with
      | zero => exact hL hv0
      | succ i ih =>
        rcases hCv i.succ with hi | hi
        · exact hi
        · exact (hnear ih hi (hedge (hEv i))).elim
    exact (hnear (hall (Fin.last q)) (hR hvq) (by simpa using hε)).elim
  · let U := (Icc l (l + W) ×ˢ Icc 0 H) \ (A ∪ B)
    have hseg (i : Fin q) : segment ℝ (g (v i.castSucc)) (g (v i.succ)) ⊆ U := by
      intro p hp
      have hc : Convex ℝ (Icc l (l + W) ×ˢ Icc 0 H) :=
        (convex_Icc l (l + W)).prod (convex_Icc 0 H)
      have hpin := hc.segment_subset (hgmem _) (hgmem _) hp
      have hball : p ∈ Metric.ball (g (v i.castSucc)) ε :=
        (convex_ball (g (v i.castSucc)) ε).segment_subset
          (Metric.mem_ball_self hε) (by rw [Metric.mem_ball, dist_comm]; exact hedge (hEv i)) hp
      refine ⟨hpin, ?_⟩
      intro hpAB
      have hdist : dist (g (v i.castSucc)) p < ε := by
        simpa only [Metric.mem_ball, dist_comm] using hball
      apply hCv i.castSucc
      rcases hpAB with hpA | hpB
      · exact Or.inl ⟨p, hpA, hdist⟩
      · exact Or.inr ⟨p, hpB, hdist⟩
    obtain ⟨γ, hγ, hγ0, hγ1, _, hγU⟩ :=
      Submission.Seed.Quadrisecant.qsc_strip_polygonal_trimming H U q (g ∘ v) hH hq
        (fun i => (hgmem (v i)).2) (by simp [g, gridPoint, hv0])
        (by simp [g, gridPoint, hvq, hy]) hseg
    exact ⟨γ, hγ, hγ0, hγ1, hγU⟩

end Submission.Obl.qsec_clean_crossing
