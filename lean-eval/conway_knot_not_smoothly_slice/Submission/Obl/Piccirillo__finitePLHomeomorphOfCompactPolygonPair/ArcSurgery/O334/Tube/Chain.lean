
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.ArcData
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Immersion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.NormalCrossings
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.Arc
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.Bump
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.Calculus
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.Chart
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.LocalChart
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.Transition

noncomputable section

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl


section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology Filter
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chain.lean:32-57, lib 73afa41051ce.
/-- A finite chain of tube charts along the arc with bumps and matching reparametrizations of
their `a`-coordinates. -/
structure ChainData (q : Y → E) (ρ : E → ℝ) (d : C(Disk, Y)) (ad : ArcData d)
    (Gα Gβ : Set Disk) where
  n : ℕ
  D : ℕ → TubeChart q ρ d ad Gα Gβ
  G : ℕ → ℝ → ℝ
  χ : ℕ → E → ℝ
  ψ : ℕ → Y → ℝ
  K : ℕ → Set Y
  G_smooth : ∀ k, ContDiff ℝ ∞ (G k)
  G_deriv_pos : ∀ k x, 0 < deriv (G k) x
  χ_smooth : ∀ k, ContDiff ℝ ∞ (χ k)
  χ_nonneg : ∀ k x, 0 ≤ χ k x
  ψ_eq : ∀ k, ∀ y ∈ (D k).O, ψ k y = χ k (q y)
  K_compact : ∀ k, IsCompact (K k)
  K_sub : ∀ k, K k ⊆ (D k).O
  ψ_zero : ∀ k, ∀ y ∉ K k, ψ k y = 0
  cover : ∀ s, ∃ k ≤ n, 0 < ψ k (ad.γ s)
  agree : ∀ k ≤ n, ∀ j ≤ n, ∀ s, 0 < ψ k (ad.γ s) → 0 < ψ j (ad.γ s) →
    G k ((D k).Φ (q (ad.γ s))).1 = G j ((D j).Φ (q (ad.γ s))).1
  start_mem : ad.γ 0 ∈ (D 0).O
  start_only : ∀ k ≤ n, k ≠ 0 → ad.γ 0 ∉ (D k).O
  finish_mem : ad.γ 1 ∈ (D n).O
  finish_only : ∀ k ≤ n, k ≠ n → ad.γ 1 ∉ (D k).O
  G_start : G 0 (D 0).w = 0

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology Filter
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y]
variable [T2Space Y] {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}
namespace ChainConstruction

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainConstruction.chainPt, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chain.lean:72-73, lib 73afa41051ce.
/-- The point `c / n` of `[0, 1]` (clamped). -/
def chainPt (n : ℕ) (c : ℝ) : unitInterval := projIcc 0 1 zero_le_one (c / n)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainConstruction.coe_chainPt, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chain.lean:75-79, lib 73afa41051ce.
theorem coe_chainPt {n : ℕ} (hn : 0 < n) {c : ℝ} (hc0 : 0 ≤ c) (hcn : c ≤ n) :
    (chainPt n c : ℝ) = c / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [chainPt, projIcc_of_mem]
  exact ⟨div_nonneg hc0 hn'.le, (div_le_one hn').mpr hcn⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainConstruction.chainPt_le_iff, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chain.lean:81-84, lib 73afa41051ce.
theorem chainPt_le_iff {n : ℕ} (hn : 0 < n) {c : ℝ} (hc0 : 0 ≤ c) (hcn : c ≤ n)
    (t : unitInterval) : chainPt n c ≤ t ↔ c ≤ (t : ℝ) * n := by
  show (chainPt n c : ℝ) ≤ t ↔ _
  rw [coe_chainPt hn hc0 hcn, div_le_iff₀ (Nat.cast_pos.mpr hn)]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainConstruction.le_chainPt_iff, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chain.lean:86-89, lib 73afa41051ce.
theorem le_chainPt_iff {n : ℕ} (hn : 0 < n) {c : ℝ} (hc0 : 0 ≤ c) (hcn : c ≤ n)
    (t : unitInterval) : t ≤ chainPt n c ↔ (t : ℝ) * n ≤ c := by
  show (t : ℝ) ≤ chainPt n c ↔ _
  rw [coe_chainPt hn hc0 hcn, le_div_iff₀ (Nat.cast_pos.mpr hn)]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainConstruction.chainPt_lt_chainPt, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chain.lean:91-95, lib 73afa41051ce.
theorem chainPt_lt_chainPt {n : ℕ} (hn : 0 < n) {c c' : ℝ} (hc0 : 0 ≤ c) (hcn : c' ≤ n)
    (hcc' : c < c') : chainPt n c < chainPt n c' := by
  show (chainPt n c : ℝ) < chainPt n c'
  rw [coe_chainPt hn hc0 (hcc'.le.trans hcn), coe_chainPt hn (hc0.trans hcc'.le) hcn]
  exact div_lt_div_of_pos_right hcc' (Nat.cast_pos.mpr hn)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainConstruction.chain_exists_near, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chain.lean:97-109, lib 73afa41051ce.
/-- Every parameter lies in the inner window of some `k ≤ n`. -/
theorem chain_exists_near (n : ℕ) (s : unitInterval) :
    ∃ k ≤ n, |(s : ℝ) * n - k| ≤ 6/10 := by
  have hs0 : 0 ≤ (s : ℝ) * n := mul_nonneg s.2.1 (Nat.cast_nonneg n)
  have hs1 : (s : ℝ) * n ≤ n := mul_le_of_le_one_left (Nat.cast_nonneg n) s.2.2
  have h1 := Nat.floor_le (show 0 ≤ (s : ℝ) * n + 1/2 by linarith)
  have h2 := Nat.lt_floor_add_one ((s : ℝ) * n + 1/2)
  refine ⟨⌊(s : ℝ) * n + 1/2⌋₊, ?_, ?_⟩
  · have h3 : (⌊(s : ℝ) * n + 1/2⌋₊ : ℝ) < n + 1 := by linarith
    have h4 : ⌊(s : ℝ) * n + 1/2⌋₊ < n + 1 := by exact_mod_cast h3
    omega
  · rw [abs_le]
    constructor <;> linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainConstruction.chain_adjacent, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chain.lean:111-130, lib 73afa41051ce.
/-- Two middle windows meet only when they are equal or adjacent, and adjacent ones meet
inside the matching window. -/
theorem chain_adjacent {x : ℝ} {k j : ℕ} (hk : |x - k| < 7/10) (hj : |x - j| < 7/10) :
    k = j ∨ (j = k + 1 ∧ (k : ℝ) + 3/10 ≤ x ∧ x ≤ k + 7/10) ∨
      (k = j + 1 ∧ (j : ℝ) + 3/10 ≤ x ∧ x ≤ j + 7/10) := by
  rw [abs_lt] at hk hj
  obtain ⟨hk1, hk2⟩ := hk
  obtain ⟨hj1, hj2⟩ := hj
  have h1 : (k : ℝ) < j + 2 := by linarith
  have h2 : (j : ℝ) < k + 2 := by linarith
  have h1' : k < j + 2 := by exact_mod_cast h1
  have h2' : j < k + 2 := by exact_mod_cast h2
  rcases (by omega : k = j ∨ j = k + 1 ∨ k = j + 1) with h | h | h
  · exact Or.inl h
  · subst h
    push_cast at hj1 hj2
    exact Or.inr (Or.inl ⟨rfl, by linarith, by linarith⟩)
  · subst h
    push_cast at hk1 hk2
    exact Or.inr (Or.inr ⟨rfl, by linarith, by linarith⟩)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainConstruction.isOpen_chainWin, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chain.lean:132-134, lib 73afa41051ce.
theorem isOpen_chainWin (n k : ℕ) (r : ℝ) :
    IsOpen {t : unitInterval | |(t : ℝ) * n - k| < r} :=
  isOpen_lt (by fun_prop) continuous_const

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainConstruction.isClosed_chainCWin, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chain.lean:136-138, lib 73afa41051ce.
theorem isClosed_chainCWin (n k : ℕ) (r : ℝ) :
    IsClosed {t : unitInterval | |(t : ℝ) * n - k| ≤ r} :=
  isClosed_le (by fun_prop) continuous_const

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainConstruction.chainWin_sub_ball, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chain.lean:140-156, lib 73afa41051ce.
/-- A window around `k / n` of radius less than `1 / n` lies in the ball of radius `δ` around
the point `k / n` of `[0, 1]`, when `1 / n < δ`. -/
theorem chainWin_sub_ball {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 1 / (n : ℝ) < δ) (k : ℕ)
    {t : unitInterval} (ht : |(t : ℝ) * n - k| < 1) :
    t ∈ Metric.ball (projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) / n)) δ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
  have h1 : |(t : ℝ) - (projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) / n) : ℝ)| ≤
      |(t : ℝ) - k / n| := by
    have := Set.abs_projIcc_sub_projIcc (zero_le_one' ℝ) (c := (t : ℝ)) (d := (k : ℝ) / n)
    rwa [Set.projIcc_val] at this
  have h2 : |(t : ℝ) - k / n| = |(t : ℝ) * n - k| / n := by
    rw [← abs_of_pos hn', ← abs_div, abs_of_pos hn']
    congr 1
    field_simp
  have h3 : |(t : ℝ) * n - k| / n < 1 / n := div_lt_div_of_pos_right ht hn'
  linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainConstruction.isOpen_compl_image_γ, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chain.lean:160-162, lib 73afa41051ce.
theorem isOpen_compl_image_γ (ad : ArcData d) {J : Set unitInterval} (hJ : IsOpen J) :
    IsOpen (ad.γ '' Jᶜ)ᶜ :=
  ((hJ.isClosed_compl.isCompact.image ad.continuous_γ).isClosed).isOpen_compl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainConstruction.exists_tubeChart_restrict, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chain.lean:164-178, lib 73afa41051ce.
/-- Restricting a tube chart to the part of the arc over an open set of parameters. -/
theorem exists_tubeChart_restrict {ad : ArcData d} {Gα Gβ : Set Disk}
    (hq : IsLocalHomeomorph q) (C : TubeChart q ρ d ad Gα Gβ)
    {J : Set unitInterval} (hJ : IsOpen J) (hJC : ∀ t ∈ J, ad.γ t ∈ C.O) :
    ∃ D : TubeChart q ρ d ad Gα Gβ, ∀ t, ad.γ t ∈ D.O ↔ t ∈ J := by
  refine ⟨C.restrict hq _ (isOpen_compl_image_γ ad hJ), fun t => ?_⟩
  rw [TubeChart.restrict_O]
  constructor
  · rintro ⟨-, h⟩
    by_contra ht
    exact h ⟨t, ht, rfl⟩
  · intro ht
    refine ⟨hJC t ht, ?_⟩
    rintro ⟨s, hs, hst⟩
    exact hs ((ad.γ_injective hst) ▸ ht)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainConstruction.exists_chainBump, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chain.lean:182-219, lib 73afa41051ce.
/-- A bump of a chart, positive on the arc over a closed set of parameters `P`, read as `χ ∘ q`
on the chart, and vanishing on the arc outside an open set of parameters `J ⊇ P`. -/
theorem exists_chainBump {ad : ArcData d} {Gα Gβ : Set Disk}
    (hq : IsLocalHomeomorph q) (D : TubeChart q ρ d ad Gα Gβ)
    {P J : Set unitInterval} (hP : IsClosed P) (hJ : IsOpen J) (hPJ : P ⊆ J)
    (hPD : ∀ t ∈ P, ad.γ t ∈ D.O) :
    ∃ (χ : E → ℝ) (ψ : Y → ℝ) (K : Set Y), ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ χ x) ∧
      (∀ y ∈ D.O, ψ y = χ (q y)) ∧ IsCompact K ∧ K ⊆ D.O ∧ (∀ y ∉ K, ψ y = 0) ∧
      (∀ t ∈ P, 0 < ψ (ad.γ t)) ∧ (∀ t, 0 < ψ (ad.γ t) → t ∈ J) := by
  have hO : IsOpen (D.O ∩ (ad.γ '' Jᶜ)ᶜ) :=
    D.isOpen_O.inter (isOpen_compl_image_γ ad hJ)
  have hi : InjOn q (D.O ∩ (ad.γ '' Jᶜ)ᶜ) := D.injOn_q.mono inter_subset_left
  have hK : IsCompact (ad.γ '' P) := hP.isCompact.image ad.continuous_γ
  have hKO : ad.γ '' P ⊆ D.O ∩ (ad.γ '' Jᶜ)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hPD t ht, ?_⟩
    rintro ⟨s, hs, hst⟩
    exact hs ((ad.γ_injective hst) ▸ hPJ ht)
  obtain ⟨ψ, χ, K', hχ, hχ0, hψχ, hK', hK'O, hψ0, hχ0', hψpos⟩ :=
    exists_qBump hq hO hi hK hKO
  refine ⟨χ, ψ, K', hχ, hχ0, ?_, hK', hK'O.trans inter_subset_left, hψ0, ?_, ?_⟩
  · intro y hy
    by_cases hyK : y ∈ K'
    · exact hψχ y (hK'O hyK)
    · rw [hψ0 y hyK]
      symm
      apply hχ0'
      rintro ⟨y', hy', hqy⟩
      exact hyK ((D.injOn_q (hK'O hy').1 hy hqy) ▸ hy')
  · intro t ht
    exact hψpos _ ⟨t, ht, rfl⟩
  · intro t ht
    by_contra htJ
    have hmem : ad.γ t ∈ K' := by
      by_contra hn
      rw [hψ0 _ hn] at ht
      exact lt_irrefl 0 ht
    exact (hK'O hmem).2 ⟨t, htJ, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainConstruction.chain_transition_at, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chain.lean:223-259, lib 73afa41051ce.
/-- Along the arc, the `a`-coordinate of a chart `C'` read on the `a`-axis of a chart `C` and
reparametrized by a smooth increasing `g` is smooth with positive derivative. -/
theorem chain_transition_at {ad : ArcData d} {Gα Gβ : Set Disk}
    (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d)
    (hG : ArcNbhds ad Gα Gβ) (C C' : TubeChart q ρ d ad Gα Gβ) {t : unitInterval}
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) (hC : ad.γ t ∈ C.O) (hC' : ad.γ t ∈ C'.O)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : ∀ x, 0 < deriv g x) {x : ℝ}
    (hx : ((x, 0, 0) : ℝ × ℝ × ℝ) = C.Φ (q (ad.γ t))) :
    ContDiffAt ℝ ∞ (fun x => g (C'.Φ (C.Φ.symm (x, 0, 0))).1) x ∧
      0 < deriv (fun x => g (C'.Φ (C.Φ.symm (x, 0, 0))).1) x := by
  have hsrc : q (ad.γ t) ∈ C.Φ.source := C.source_eq ▸ mem_image_of_mem q hC
  have hsrc' : q (ad.γ t) ∈ C'.Φ.source := C'.source_eq ▸ mem_image_of_mem q hC'
  have htgt : C.Φ (q (ad.γ t)) ∈ C.Φ.target := C.Φ.map_source hsrc
  have hsymm : C.Φ.symm (C.Φ (q (ad.γ t))) = q (ad.γ t) := C.Φ.left_inv hsrc
  have hι : ContDiff ℝ ∞ (fun x : ℝ => ((x, 0, 0) : ℝ × ℝ × ℝ)) :=
    contDiff_id.prodMk contDiff_const
  have hT : ContDiffAt ℝ ∞ (fun y => C'.Φ (C.Φ.symm y)) ((x, 0, 0) : ℝ × ℝ × ℝ) := by
    rw [hx]
    have h1 : ContDiffAt ℝ ∞ C.Φ.symm (C.Φ (q (ad.γ t))) :=
      C.smooth_symm.contDiffAt (C.Φ.open_target.mem_nhds htgt)
    have h2 : ContDiffAt ℝ ∞ C'.Φ (C.Φ.symm (C.Φ (q (ad.γ t)))) := by
      rw [hsymm]; exact C'.smooth.contDiffAt (C'.Φ.open_source.mem_nhds hsrc')
    exact h2.comp _ h1
  have h4 : ContDiffAt ℝ ∞ ((fun y => C'.Φ (C.Φ.symm y)) ∘
      (fun x : ℝ => ((x, 0, 0) : ℝ × ℝ × ℝ))) x := hT.comp x hι.contDiffAt
  refine ⟨hg.contDiffAt.comp x (contDiffAt_fst.comp x h4), ?_⟩
  obtain ⟨M, hM, hMa⟩ := TubeChart.transition_flagAdapted hq hd hG ht0 ht1 hC hC'
  rw [← hx] at hM
  have hι' : HasDerivAt (fun x : ℝ => ((x, 0, 0) : ℝ × ℝ × ℝ)) ((1, 0, 0) : ℝ × ℝ × ℝ) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x (0 : ℝ × ℝ))
  have h1 := hM.comp_hasDerivAt x hι'
  have h2 :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := _)).comp_hasDerivAt x h1
  have h3 := ((hg.differentiable (by simp)).differentiableAt.hasDerivAt).comp x h2
  have h5 : deriv (fun x => g (C'.Φ (C.Φ.symm (x, 0, 0))).1) x = _ := h3.deriv
  rw [h5]
  exact mul_pos (hg' _) hMa.1

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainConstruction.exists_chainStep, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chain.lean:261-306, lib 73afa41051ce.
/-- **One step of the chain**: a smooth increasing reparametrization `g` of the `a`-coordinate
of `C'` is matched, over a window of the arc inside both charts, by a smooth increasing
reparametrization `g'` of the `a`-coordinate of `C`. -/
theorem exists_chainStep {ad : ArcData d} {Gα Gβ : Set Disk}
    (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d)
    (hG : ArcNbhds ad Gα Gβ) (C C' : TubeChart q ρ d ad Gα Gβ)
    {s₀ s₁ s₂ s₃ : unitInterval} (h0 : 0 < s₀) (h01 : s₀ < s₁) (h12 : s₁ ≤ s₂)
    (h23 : s₂ < s₃) (h3 : s₃ < 1)
    (hwin : ∀ t, s₀ ≤ t → t ≤ s₃ → ad.γ t ∈ C.O ∧ ad.γ t ∈ C'.O)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : ∀ x, 0 < deriv g x) :
    ∃ g' : ℝ → ℝ, ContDiff ℝ ∞ g' ∧ (∀ x, 0 < deriv g' x) ∧
      ∀ t, s₁ ≤ t → t ≤ s₂ → g' (C.Φ (q (ad.γ t))).1 = g (C'.Φ (q (ad.γ t))).1 := by
  have hsmono : ∀ s t, s₀ ≤ s → t ≤ s₃ → s < t →
      (C.Φ (q (ad.γ s))).1 < (C.Φ (q (ad.γ t))).1 := fun s t hs ht hst =>
    C.mono s t (hwin s hs (hst.le.trans ht)).1 (hwin t (hs.trans hst.le) ht).1 hst
  have hmono : ∀ s t, s₀ ≤ s → t ≤ s₃ → s ≤ t →
      (C.Φ (q (ad.γ s))).1 ≤ (C.Φ (q (ad.γ t))).1 := by
    intro s t hs ht hst
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    · exact (hsmono s t hs ht hlt).le
  have hcont : ContinuousOn (fun t => (C.Φ (q (ad.γ t))).1) (Icc s₀ s₃) := by
    intro t ht
    exact ((C.continuousAt_coord hq.continuous (hwin t ht.1 ht.2).1).comp
      ad.continuous_γ.continuousAt).fst.continuousWithinAt
  have hivt := intermediate_value_Icc (h01.le.trans (h12.trans h23.le)) hcont
  have hloc : ∀ x ∈ Ioo (C.Φ (q (ad.γ s₀))).1 (C.Φ (q (ad.γ s₃))).1,
      ContDiffAt ℝ ∞ (fun x => g (C'.Φ (C.Φ.symm (x, 0, 0))).1) x ∧
        0 < deriv (fun x => g (C'.Φ (C.Φ.symm (x, 0, 0))).1) x := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := hivt (Ioo_subset_Icc_self hx)
    have hCt := hwin t ht.1 ht.2
    exact chain_transition_at hq hd hG C C' (h0.trans_le ht.1).ne' (ht.2.trans_lt h3).ne
      hCt.1 hCt.2 hg hg' (Prod.ext rfl (TubeChart.coord_γ hG hCt.1).symm)
  obtain ⟨g', hg's, hg'pos, hg'eq⟩ := exists_smooth_strictMono_extension
    (hsmono s₀ s₁ le_rfl (h12.trans h23.le) h01)
    (hsmono s₂ s₃ (h01.le.trans h12) le_rfl h23)
    (fun x hx => (hloc x hx).1.contDiffWithinAt) (fun x hx => (hloc x hx).2)
  refine ⟨g', hg's, hg'pos, fun t ht1 ht2 => ?_⟩
  have hCt := hwin t (h01.le.trans ht1) (ht2.trans h23.le)
  rw [hg'eq _ ⟨hmono _ _ h01.le (ht2.trans h23.le) ht1,
    hmono _ _ (h01.le.trans ht1) h23.le ht2⟩]
  have hx : ((((C.Φ (q (ad.γ t))).1, 0, 0) : ℝ × ℝ × ℝ)) = C.Φ (q (ad.γ t)) :=
    Prod.ext rfl (TubeChart.coord_γ hG hCt.1).symm
  show g (C'.Φ (C.Φ.symm ((C.Φ (q (ad.γ t))).1, 0, 0))).1 = _
  rw [hx, C.Φ.left_inv (C.source_eq ▸ mem_image_of_mem q hCt.1)]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainConstruction.exists_chainStep_win, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chain.lean:308-343, lib 73afa41051ce.
/-- The step of the chain on the window `k + 0.2 ≤ t n ≤ k + 0.8`. -/
theorem exists_chainStep_win {ad : ArcData d} {Gα Gβ : Set Disk}
    (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d) (hG : ArcNbhds ad Gα Gβ)
    (C C' : TubeChart q ρ d ad Gα Gβ) {n k : ℕ} (hk : k < n)
    (hwin : ∀ t : unitInterval, (k : ℝ) + 2/10 ≤ (t : ℝ) * n → (t : ℝ) * n ≤ k + 8/10 →
      ad.γ t ∈ C.O ∧ ad.γ t ∈ C'.O)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : ∀ x, 0 < deriv g x) :
    ∃ g' : ℝ → ℝ, ContDiff ℝ ∞ g' ∧ (∀ x, 0 < deriv g' x) ∧
      ∀ t : unitInterval, (k : ℝ) + 3/10 ≤ (t : ℝ) * n → (t : ℝ) * n ≤ k + 7/10 →
        g' (C.Φ (q (ad.γ t))).1 = g (C'.Φ (q (ad.γ t))).1 := by
  have hn : 0 < n := by omega
  have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h0 : 0 < chainPt n (k + 2/10) := by
    show (0 : ℝ) < chainPt n (k + 2/10)
    rw [coe_chainPt hn (by linarith) (by linarith)]
    exact div_pos (by linarith) (Nat.cast_pos.mpr hn)
  have h01 : chainPt n (k + 2/10) < chainPt n (k + 3/10) :=
    chainPt_lt_chainPt hn (by linarith) (by linarith) (by linarith)
  have h12 : chainPt n (k + 3/10) ≤ chainPt n (k + 7/10) :=
    (chainPt_lt_chainPt hn (by linarith) (by linarith) (by linarith)).le
  have h23 : chainPt n (k + 7/10) < chainPt n (k + 8/10) :=
    chainPt_lt_chainPt hn (by linarith) (by linarith) (by linarith)
  have h3 : chainPt n (k + 8/10) < 1 := by
    show (chainPt n (k + 8/10) : ℝ) < 1
    rw [coe_chainPt hn (by linarith) (by linarith), div_lt_one (Nat.cast_pos.mpr hn)]
    linarith
  have hwin' : ∀ t, chainPt n (k + 2/10) ≤ t → t ≤ chainPt n (k + 8/10) →
      ad.γ t ∈ C.O ∧ ad.γ t ∈ C'.O := fun t ht0 ht3 =>
    hwin t ((chainPt_le_iff hn (by linarith) (by linarith) t).mp ht0)
      ((le_chainPt_iff hn (by linarith) (by linarith) t).mp ht3)
  obtain ⟨g', hg's, hg'd, hg'a⟩ :=
    exists_chainStep hq hd hG C C' h0 h01 h12 h23 h3 hwin' hg hg'
  exact ⟨g', hg's, hg'd, fun t ht1 ht2 => hg'a t
    ((chainPt_le_iff hn (by linarith) (by linarith) t).mpr ht1)
    ((le_chainPt_iff hn (by linarith) (by linarith) t).mpr ht2)⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainConstruction.exists_chainG, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chain.lean:345-393, lib 73afa41051ce.
/-- The reparametrizations of the chain, built step by step. -/
theorem exists_chainG {ad : ArcData d} {Gα Gβ : Set Disk}
    (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d) (hG : ArcNbhds ad Gα Gβ)
    (D : ℕ → TubeChart q ρ d ad Gα Gβ) (n : ℕ)
    (hD : ∀ k t, ad.γ t ∈ (D k).O ↔ |(t : ℝ) * n - k| < 9/10) :
    ∃ G : ℕ → ℝ → ℝ, (∀ k, ContDiff ℝ ∞ (G k)) ∧ (∀ k x, 0 < deriv (G k) x) ∧
      G 0 (D 0).w = 0 ∧
      ∀ k < n, ∀ t : unitInterval, (k : ℝ) + 3/10 ≤ (t : ℝ) * n →
        (t : ℝ) * n ≤ k + 7/10 →
          G (k + 1) ((D (k + 1)).Φ (q (ad.γ t))).1 = G k ((D k).Φ (q (ad.γ t))).1 := by
  suffices key : ∀ m ≤ n, ∃ G : ℕ → ℝ → ℝ, (∀ k, ContDiff ℝ ∞ (G k)) ∧
      (∀ k x, 0 < deriv (G k) x) ∧ G 0 (D 0).w = 0 ∧
      ∀ k < m, ∀ t : unitInterval, (k : ℝ) + 3/10 ≤ (t : ℝ) * n →
        (t : ℝ) * n ≤ k + 7/10 →
          G (k + 1) ((D (k + 1)).Φ (q (ad.γ t))).1 = G k ((D k).Φ (q (ad.γ t))).1 from
    key n le_rfl
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨fun _ x => x - (D 0).w, fun _ => contDiff_id.sub contDiff_const, fun _ x => ?_,
      sub_self _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    simp
  | succ m ih =>
    intro hm
    obtain ⟨G, hGs, hGd, hG0, hGa⟩ := ih (Nat.le_of_succ_le hm)
    have hwin : ∀ t : unitInterval, (m : ℝ) + 2/10 ≤ (t : ℝ) * n →
        (t : ℝ) * n ≤ m + 8/10 → ad.γ t ∈ (D (m + 1)).O ∧ ad.γ t ∈ (D m).O := by
      intro t h1 h2
      rw [hD, hD]
      push_cast
      constructor <;> rw [abs_lt] <;> constructor <;> linarith
    obtain ⟨g', hg's, hg'd, hg'a⟩ :=
      exists_chainStep_win hq hd hG (D (m + 1)) (D m) (by omega) hwin (hGs m) (hGd m)
    refine ⟨Function.update G (m + 1) g', fun k => ?_, fun k x => ?_, ?_,
      fun k hk t ht1 ht2 => ?_⟩
    · rcases eq_or_ne k (m + 1) with rfl | hk
      · rw [Function.update_self]; exact hg's
      · rw [Function.update_of_ne hk]; exact hGs k
    · rcases eq_or_ne k (m + 1) with rfl | hk
      · rw [Function.update_self]; exact hg'd x
      · rw [Function.update_of_ne hk]; exact hGd k x
    · rw [Function.update_of_ne (Nat.succ_ne_zero m).symm]; exact hG0
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · rw [Function.update_of_ne (by omega : k + 1 ≠ m + 1),
          Function.update_of_ne (by omega : k ≠ m + 1)]
        exact hGa k hk t ht1 ht2
      · rw [Function.update_self, Function.update_of_ne (by omega : k ≠ k + 1)]
        exact hg'a t ht1 ht2

end ChainConstruction
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology Filter
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y]
variable [T2Space Y] {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.exists_chainData, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Chain.lean:398-470, lib 73afa41051ce.
open ChainConstruction in
/-- **Chains of tube charts** exist along the double arc. -/
theorem exists_chainData (hq : IsLocalHomeomorph q) (hρ : Continuous ρ)
    (hd : GoodImmersion q ρ d) (hn : NormalCrossings q ρ d) (ad : ArcData d) {Gα Gβ : Set Disk}
    (hG : ArcNbhds ad Gα Gβ) : Nonempty (ChainData q ρ d ad Gα Gβ) := by
  -- local tube charts and a Lebesgue number of their parameter sets
  choose C hC using fun t => exists_tubeChart hq hρ hd hn ad hG t
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (c := fun t => ad.γ ⁻¹' (C t).O)
    isCompact_univ (fun t => (C t).isOpen_O.preimage ad.continuous_γ)
    (fun t _ => mem_iUnion.2 ⟨t, hC t⟩)
  choose τ hτ using fun x => hball x (mem_univ x)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  obtain ⟨n, hn0, hnδ⟩ : ∃ n : ℕ, 0 < n ∧ 1 / (n : ℝ) < δ :=
    ⟨m + 1, m.succ_pos, by push_cast; exact hm⟩
  -- the charts of the chain, seeing the arc exactly over the windows `|t n - k| < 0.9`
  have hDex : ∀ k : ℕ, ∃ D : TubeChart q ρ d ad Gα Gβ,
      ∀ t, ad.γ t ∈ D.O ↔ |(t : ℝ) * n - k| < 9/10 := fun k =>
    exists_tubeChart_restrict hq (C (τ (projIcc 0 1 zero_le_one ((k : ℝ) / n))))
      (isOpen_chainWin n k (9/10))
      (fun t ht => hτ _ (chainWin_sub_ball hn0 hnδ k
        (lt_trans (ht : |(t : ℝ) * n - k| < 9/10) (by norm_num : (9/10 : ℝ) < 1))))
  choose D hD using hDex
  -- the bumps, positive on `|t n - k| ≤ 0.6` and vanishing on the arc off `|t n - k| < 0.7`
  have hBex : ∀ k : ℕ, ∃ (χ : E → ℝ) (ψ : Y → ℝ) (K : Set Y), ContDiff ℝ ∞ χ ∧
      (∀ x, 0 ≤ χ x) ∧ (∀ y ∈ (D k).O, ψ y = χ (q y)) ∧ IsCompact K ∧ K ⊆ (D k).O ∧
      (∀ y ∉ K, ψ y = 0) ∧
      (∀ t : unitInterval, |(t : ℝ) * n - k| ≤ 6/10 → 0 < ψ (ad.γ t)) ∧
      (∀ t, 0 < ψ (ad.γ t) → |(t : ℝ) * n - k| < 7/10) := fun k =>
    exists_chainBump hq (D k) (isClosed_chainCWin n k (6/10)) (isOpen_chainWin n k (7/10))
      (fun t ht => show |(t : ℝ) * n - k| < 7/10 from
        lt_of_le_of_lt (ht : |(t : ℝ) * n - k| ≤ 6/10) (by norm_num))
      (fun t ht => (hD k t).2 (show |(t : ℝ) * n - k| < 9/10 from
        lt_of_le_of_lt (ht : |(t : ℝ) * n - k| ≤ 6/10) (by norm_num)))
  choose χ ψ K hχs hχ0 hψχ hK hKD hψ0 hψpos hψJ using hBex
  -- the reparametrizations
  obtain ⟨G, hGs, hGd, hG0, hGa⟩ := exists_chainG hq hd hG D n hD
  exact ⟨{
    n := n
    D := D
    G := G
    χ := χ
    ψ := ψ
    K := K
    G_smooth := hGs
    G_deriv_pos := hGd
    χ_smooth := hχs
    χ_nonneg := hχ0
    ψ_eq := hψχ
    K_compact := hK
    K_sub := hKD
    ψ_zero := hψ0
    cover := fun s => by
      obtain ⟨k, hk, hks⟩ := chain_exists_near n s
      exact ⟨k, hk, hψpos k s hks⟩
    agree := fun k hk j hj s hks hjs => by
      rcases chain_adjacent (hψJ k s hks) (hψJ j s hjs) with
        rfl | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
      · rfl
      · exact (hGa k (by omega) s h1 h2).symm
      · exact hGa j (by omega) s h1 h2
    start_mem := (hD 0 0).2 (by norm_num)
    start_only := fun k _ hk0 h => by
      have h1 := (hD k 0).1 h
      have h2 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
      rw [Set.Icc.coe_zero, zero_mul, zero_sub, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg k)] at h1
      linarith
    finish_mem := (hD n 1).2 (by norm_num)
    finish_only := fun k hk hkn h => by
      have h1 := (hD k 1).1 h
      have h2 : (k : ℝ) + 1 ≤ n := by exact_mod_cast (lt_of_le_of_ne hk hkn)
      rw [Set.Icc.coe_one, one_mul, abs_lt] at h1
      linarith
    G_start := hG0 }⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end
end

end
