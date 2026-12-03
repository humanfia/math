/- Adapted from this LOT tree, o283, branch x1017, commit 12abe255e34030f9ba73e13c1fc4628338c19074.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/PairStripWidth.lean.
   Only this helper is reused (renamed into our namespace); the refuted o283 theorem is not used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.StripWidth
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AtlasData

/-!
# Width from strips on original pairs

An original pair is an atlas fragment `v` together with a path packet `b` of a fixed level `j`
in the same world, the fragment lying on the old block `blk b` of the packet. Its chart is the
packet's own chart (frame, center, velocity and test) restricted to the common trajectories
`A_b ∩ A_v` and the common incidences `F_b ∩ F_v`. The path's terminal list at level `j` and the
atlas list decode the pair at the terminal observation. A strip refinement of these pairs whose
frames have gained `Ξ` is therefore the frozen width at level `j`, with lists of size at most
`κ · N^α · (menu size) · (2 · normalBudget + 1)`.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open Submission.Lib.K4XInterface Submission.Lib.K4PotentialStripAtlas.Narrowing
open Submission.Obl.k4_finite_affine_parent_sources
open scoped ENNReal

noncomputable section

variable {W : ℕ} {p : OriginalPath W}

/-- The original pairs at level `j` whose fragment lies on the old block `blk b`. -/
def pairSet (a : AtlasData p) (j : ℕ) (blk : Fin p.C → ℕ) : Finset (Fin a.n × Fin p.C) := by
  classical
  exact Finset.univ.filter (fun x => p.lev x.2 = j ∧
    p.world (a.original x.1) = p.world x.2 ∧ p.bin (a.original x.1) = blk x.2)

/-- The index type of the original pairs. -/
abbrev PairIndex (a : AtlasData p) (j : ℕ) (blk : Fin p.C → ℕ) : Type :=
  {x // x ∈ pairSet a j blk}

theorem PairIndex.prop {a : AtlasData p} {j : ℕ} {blk : Fin p.C → ℕ} (x : PairIndex a j blk) :
    p.lev x.1.2 = j ∧ p.world (a.original x.1.1) = p.world x.1.2 ∧
      p.bin (a.original x.1.1) = blk x.1.2 := by
  classical
  have h := x.2
  simp only [pairSet, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h

/-- The chart of an original pair: the packet's chart on the common sets. -/
def pairParent (a : AtlasData p) (j : ℕ) (blk : Fin p.C → ℕ) (x : PairIndex a j blk) :
    StripParent W (p.T j) where
  world := p.world x.1.2
  timeIndex := ⟨p.bin x.1.2 % 2 ^ p.T j, Nat.mod_lt _ (by positivity)⟩
  center := p.center x.1.2
  velocity := p.velocity x.1.2
  frame := p.frame x.1.2
  test := p.test x.1.2
  trajectories := p.assigned x.1.2 ∩ a.assigned x.1.1
  incidences := p.counted x.1.2 ∩ a.counted x.1.1

section Valid

variable {m Mp Dp : ℕ} {Nk L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df q : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df q α e H)

include hp in
theorem pairParent_timeIndex {j : ℕ} {blk : Fin p.C → ℕ} (x : PairIndex a j blk) :
    (((pairParent a j blk x).timeIndex : ℕ) : ℝ) = (p.bin x.1.2 : ℝ) := by
  have hb := hp.label_bin x.1.2
  rw [x.prop.1] at hb
  simp only [pairParent, Nat.mod_eq_of_lt hb]

include hp ha in
/-- An original pair carries the packet's chart on the common sets, with the joint format. -/
theorem pairParent_valid {j : ℕ} {blk : Fin p.C → ℕ} {M : ℕ}
    (hN : 1 ≤ Nk) (hB : ∀ w, 0 ≤ B w) (hMp : Mp ≤ M) (hMf : Nk ^ Mp + Nk ^ Mf ≤ Nk ^ M)
    (x : PairIndex a j blk) :
    (pairParent a j blk x).Valid Nk M (max Dp Df) p.κ (p.r j) B E := by
  obtain ⟨hlev, hw, -⟩ := x.prop
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hc := hp.chart x.1.2
  rw [hlev] at hc
  have hc' := gchart_mono hc hN hMp (le_max_left Dp Df) hκ le_rfl (hB _) (fun h => h)
  have hac := (ha.2.2.2.2.2.2.2.2.1 x.1.1).2.1
  have hfa := hac.2.2.2.2.2.2.2.2.1
  have hAa := hac.2.2.2.2.2.2.1
  have hFa := hac.2.2.2.2.2.2.2.1
  have hFpa := hac.2.2.2.2.2.2.2.2.2.2.1
  have hfp := hc.2.2.2.2.2.2.2.2.1
  have hAp := hc.2.2.2.2.2.2.1
  have hFp := hc.2.2.2.2.2.2.2.1
  have hFpp := hc.2.2.2.2.2.2.2.2.2.2.1
  have hj := pairParent_timeIndex hp x
  unfold StripParent.Valid
  rw [hj]
  refine gchart_restrict hc' (A' := p.assigned x.1.2 ∩ a.assigned x.1.1)
    (F' := p.counted x.1.2 ∩ a.counted x.1.1) inter_subset_left inter_subset_left ?_
    (hAp.inter hAa) (hFp.inter hFa) ?_ trivial
  · intro z hz
    exact ⟨(hFpp z hz.1).2.1, (hFpa z hz.2).2.1⟩
  · intro i
    exact ⟨gfmt_mono hMf (le_refl _) (gfmt_inter (hfp i).1 (hfa i).1),
      gfmt_mono hMf (le_refl _) (gfmt_inter (hfp i).2 (hfa i).2)⟩

open Classical in
/-- The pairs decoded at a terminal observation: the packet from the path's terminal list at
level `j`, the fragment from the atlas list. -/
def pairList (Nk L : ℝ) (a : AtlasData p) (j : ℕ) (blk : Fin p.C → ℕ) (γ : Fin W)
    (o : EuclideanSpace ℝ (Fin 3) × ℤ) : Finset (PairIndex a j blk) :=
  Finset.univ.filter (fun x : PairIndex a j blk =>
    x.1.2 ∈ p.terminalLists Nk L j γ o ∧ x.1.1 ∈ a.lists γ o)

theorem pairList_card_le (Nk L : ℝ) (a : AtlasData p) (j : ℕ) (blk : Fin p.C → ℕ) (γ : Fin W)
    (o : EuclideanSpace ℝ (Fin 3) × ℤ) :
    (pairList Nk L a j blk γ o).card ≤
      (a.lists γ o).card * (p.terminalLists Nk L j γ o).card := by
  classical
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun x => (x.1.1, x.1.2))
  · intro x hx
    simp only [pairList, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
    exact ⟨hx.2, hx.1⟩
  · intro x _ y _ hxy
    apply Subtype.ext
    exact Prod.ext (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)

include hp ha in
/-- **Width from strips on original pairs.** Strips of the pairs `(v, b)` at level `j` whose
refined frames have gained `Ξ` give the frozen width at level `j`; the parent decoder is the
path's terminal list times the atlas list. -/
theorem width_of_pair_strips {j : ℕ} {blk : Fin p.C → ℕ} (hj : j < m)
    (hroom : p.r j + 2 * Ξ * L ≤ L) (hrj : 0 ≤ p.r j) (hrjL : p.r j ≤ L)
    (d : StripRefinement (PairIndex a j blk))
    {M Mi Di : ℕ} {τ : ℝ}
    (hN : 1 ≤ Nk) (hB : ∀ w, 0 ≤ B w) (hMp : Mp ≤ M) (hMf : Nk ^ Mp + Nk ^ Mf ≤ Nk ^ M)
    (hM : M ≤ Mi) (hMi : 2 * Nk ^ M + 2 * (d.count : ℝ) + 2 ≤ Nk ^ Mi)
    (hDi : max (max Dp Df) 1 ≤ Di) (hκτ : p.κ ≤ Nk ^ τ) (h4 : 4 ≤ Nk ^ τ)
    (hr : 0 < d.radius) (he : ∀ b i, ‖d.tangent b i‖ = 1) (hn : ∀ b i, ‖d.normal b i‖ = 1)
    (hen : ∀ b i, inner ℝ (d.tangent b i) (d.normal b i) = 0)
    (hdata : ∀ x : d.Label,
      ‖d.center (pairParent a j blk) x‖ + ‖d.velocity (pairParent a j blk) x‖ ≤ Nk ^ Mi ∧
      (∑ i : Fin 2, ∑ k : Fin 2, (|d.frame (pairParent a j blk) p.κ x i k| +
        |(d.frame (pairParent a j blk) p.κ x)⁻¹ i k|)) ≤ Nk ^ Mi ∧
      (∑ i : Fin 2, ∑ k : Fin 2, |d.frame (pairParent a j blk) p.κ x i k|) ≤
        Nk ^ τ / (2 : ℝ) ^ p.T j)
    (hcard : (Fintype.card d.Label : ℝ) ≤ Nk ^ Mi)
    (hlist : Nk ^ α * p.κ * ((d.count : ℝ) * (2 * d.normalBudget + 1)) ≤ Nk ^ τ)
    (hdet : ∀ x : d.Label, |Matrix.det (d.frame (pairParent a j blk) p.κ x)| *
      (4 : ℝ) ^ p.T j ≤ Nk ^ (-(p.nw j + Ξ * L)))
    (hbins : p.κ ≤ (d.bins : ℝ) * d.radius)
    (hmass : ENNReal.ofReal (Nk ^ (-τ)) ≤ ∑ x, ENNReal.ofReal (ω (pairParent a j blk x).world) *
      ((ν (pairParent a j blk x).world).prod volume)
        (d.coveredIncidences (pairParent a j blk) x)) :
    Width Nk L W ω ν E B m p.r p.T p.nw Ξ Mi Di τ := by
  classical
  have hold := pairParent_valid hp ha (blk := blk) (j := j) hN hB hMp hMf
  refine width_of_strip_refinement j hj hroom d (pairParent a j blk) hold ?_ hN hM hMi hDi
    hp.one_le_slack hκτ h4 hB hr he hn hen hdata hcard (pairList Nk L a j blk) ?_ ?_ hdet
    hbins hmass
  · intro x x' hxx' hw ht
    have hbx := hp.label_bin x.1.2
    have hbx' := hp.label_bin x'.1.2
    obtain ⟨hlx, hwx, hblx⟩ := x.prop
    obtain ⟨hlx', hwx', hblx'⟩ := x'.prop
    rw [hlx] at hbx
    rw [hlx'] at hbx'
    have hbin : p.bin x.1.2 = p.bin x'.1.2 := by
      have h := congrArg Fin.val ht
      simp only [pairParent, Nat.mod_eq_of_lt hbx, Nat.mod_eq_of_lt hbx'] at h
      exact h
    change p.world x.1.2 = p.world x'.1.2 at hw
    by_cases hbb : x.1.2 = x'.1.2
    · have hvv : x.1.1 ≠ x'.1.1 := by
        intro hv
        apply hxx'
        exact Subtype.ext (Prod.ext hv hbb)
      have hdis := ha.2.2.2.2.2.2.1 x.1.1 x'.1.1 hvv (by rw [hwx, hwx', hw])
        (by rw [hblx, hblx', hbb])
      exact hdis.mono inter_subset_right inter_subset_right
    · have hdis := hp.assignment_disjoint x.1.2 x'.1.2 hbb (by rw [hlx, hlx']) hw hbin
      exact hdis.mono inter_subset_left inter_subset_left
  · intro x z hz
    obtain ⟨hlx, hwx, -⟩ := x.prop
    simp only [pairList, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hp.terminal_known hN hlx hrj hrjL hz.1, ?_⟩
    have hk := ((ha.2.2.2.2.2.2.2.2.1 x.1.1).2.1).2.2.2.2.2.2.2.2.2.2.2 z hz.2
    change x.1.1 ∈ a.lists (p.world x.1.2) (gobs (B (p.world x.1.2)) (delta Nk L) z)
    rw [← hwx]
    exact hk
  · intro γ o
    have hc := pairList_card_le Nk L a j blk γ o
    have hκ0 : (0 : ℝ) ≤ (d.count : ℝ) * (2 * d.normalBudget + 1) := by positivity
    have hcR : ((pairList Nk L a j blk γ o).card : ℝ) ≤ Nk ^ α * p.κ := by
      calc ((pairList Nk L a j blk γ o).card : ℝ)
          ≤ ((a.lists γ o).card : ℝ) * ((p.terminalLists Nk L j γ o).card : ℝ) := by
            exact_mod_cast hc
        _ ≤ Nk ^ α * p.κ := mul_le_mul (ha.2.2.2.2.2.2.2.1 γ o)
            (hp.terminal_list_bound j γ o) (by positivity)
            (Real.rpow_nonneg (by linarith) _)
    exact (mul_le_mul_of_nonneg_right hcR hκ0).trans hlist

end Valid

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
