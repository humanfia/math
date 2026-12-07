-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/P157/CanonicalAssembly.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.CanonicalWindowPruning
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.ChartRectangle
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.GraphIntersection

/-
Ported to o209 by session x0827 from this LOT tree, o157 (parent of o209),
branch x0781 at commit c56162101101, file
Submission/Obl/br3_rw_point_excess_supercritical_window_gain/CanonicalAssembly.lean.
Only the module and namespace prefix is renamed (to ...window_gain_narrow.P157);
all original attribution comments below are kept unchanged.
-/
namespace Submission.Obl.br3_ren_wang.SupercriticalChart.P157

open scoped BigOperators
open Finset
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

/-- Disjoint point-cell assembly preserves degrees of tags whose chart
depends on the cell. It retains the same original incidence share. -/
theorem assemble_tagged_cell_graphs {X Y B I : Type*}
    [DecidableEq Y] [DecidableEq B] [DecidableEq I]
    (P : Finset X) (T : X → Finset Y) (cell : X → B) (tag : B → Y → I)
    (m loss : ℝ) (H : B → ℝ)
    (hparts : ∀ c ∈ P.image cell, ∃ V : X → Finset Y,
      (∀ x ∈ P.filter (fun x => cell x = c), V x ⊆ T x) ∧
      (1 - loss) * ((P.filter (fun x => cell x = c)).card : ℝ) * m ≤
        ∑ x ∈ P.filter (fun x => cell x = c), ((V x).card : ℝ) ∧
      ∀ j : I, (((P.filter (fun x => cell x = c)).filter
        (fun x => j ∈ (V x).image (tag c))).card : ℝ) ≤ H c) :
    ∃ W : X → Finset Y,
      (∀ x ∈ P, W x ⊆ T x) ∧
      (1 - loss) * (P.card : ℝ) * m ≤ ∑ x ∈ P, ((W x).card : ℝ) ∧
      ∀ c ∈ P.image cell, ∀ j : I,
        ((P.filter (fun x => cell x = c ∧ j ∈ (W x).image (tag c))).card : ℝ) ≤ H c := by
  classical
  have hex : ∀ c : B, ∃ V : X → Finset Y, c ∈ P.image cell →
      (∀ x ∈ P.filter (fun x => cell x = c), V x ⊆ T x) ∧
      (1 - loss) * ((P.filter (fun x => cell x = c)).card : ℝ) * m ≤
        ∑ x ∈ P.filter (fun x => cell x = c), ((V x).card : ℝ) ∧
      ∀ j : I, (((P.filter (fun x => cell x = c)).filter
        (fun x => j ∈ (V x).image (tag c))).card : ℝ) ≤ H c := by
    intro c
    by_cases hc : c ∈ P.image cell
    · obtain ⟨V, hV⟩ := hparts c hc
      exact ⟨V, fun _ => hV⟩
    · exact ⟨T, fun hc' => (hc hc').elim⟩
  choose V hV using hex
  let W := fun x => V (cell x) x
  have hrow (c : B) (x : X) (hx : x ∈ P.filter (fun x => cell x = c)) :
      W x = V c x := by dsimp only [W]; rw [(mem_filter.mp hx).2]
  refine ⟨W, ?_, ?_, ?_⟩
  · intro x hx
    exact (hV (cell x) (mem_image_of_mem cell hx)).1 x (mem_filter.mpr ⟨hx, rfl⟩)
  · calc
      _ = ∑ c ∈ P.image cell, (1 - loss) *
          ((P.filter (fun x => cell x = c)).card : ℝ) * m := by
        rw [← sum_mul, ← mul_sum]
        congr 2
        exact_mod_cast card_eq_sum_card_image cell P
      _ ≤ ∑ c ∈ P.image cell, ∑ x ∈ P.filter (fun x => cell x = c), ((V c x).card : ℝ) :=
        sum_le_sum (fun c hc => (hV c hc).2.1)
      _ = ∑ c ∈ P.image cell, ∑ x ∈ P.filter (fun x => cell x = c), ((W x).card : ℝ) := by
        apply sum_congr rfl
        intro c _
        exact sum_congr rfl (fun x hx => congrArg (fun Z : Finset Y => (Z.card : ℝ)) (hrow c x hx).symm)
      _ = _ := sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem cell hx) _
  · intro c hc j
    have heq : P.filter (fun x => cell x = c ∧ j ∈ (W x).image (tag c)) =
        (P.filter (fun x => cell x = c)).filter (fun x => j ∈ (V c x).image (tag c)) := by
      ext x
      simp only [mem_filter]
      constructor
      · rintro ⟨hx, hxc, hj⟩
        exact ⟨⟨hx, hxc⟩, by simpa only [hrow c x (mem_filter.mpr ⟨hx, hxc⟩)] using hj⟩
      · rintro ⟨⟨hx, hxc⟩, hj⟩
        exact ⟨hx, hxc, by simpa only [hrow c x (mem_filter.mpr ⟨hx, hxc⟩)] using hj⟩
    rw [heq]
    exact (hV c hc).2.2 j

/-- Several local chart systems hold on the same retained original graph.
The losses add, including when the tag maps vary with both scale and cell. -/
theorem simultaneous_tagged_cell_graphs {X Y B I J : Type*}
    [DecidableEq Y] [DecidableEq B] [DecidableEq I]
    (P : Finset X) (T : X → Finset Y) (m : ℕ) (hcard : ∀ x ∈ P, (T x).card = m)
    (K : Finset J) (cell : J → X → B) (tag : J → B → Y → I)
    (loss : J → ℝ) (H : J → B → ℝ)
    (hparts : ∀ k ∈ K, ∀ c ∈ P.image (cell k), ∃ V : X → Finset Y,
      (∀ x ∈ P.filter (fun x => cell k x = c), V x ⊆ T x) ∧
      (1 - loss k) * ((P.filter (fun x => cell k x = c)).card : ℝ) * m ≤
        ∑ x ∈ P.filter (fun x => cell k x = c), ((V x).card : ℝ) ∧
      ∀ j : I, (((P.filter (fun x => cell k x = c)).filter
        (fun x => j ∈ (V x).image (tag k c))).card : ℝ) ≤ H k c) :
    ∃ W : X → Finset Y,
      (∀ x ∈ P, W x ⊆ T x) ∧
      (1 - ∑ k ∈ K, loss k) * (P.card : ℝ) * m ≤ ∑ x ∈ P, ((W x).card : ℝ) ∧
      ∀ k ∈ K, ∀ c ∈ P.image (cell k), ∀ j : I,
        ((P.filter (fun x => cell k x = c ∧ j ∈ (W x).image (tag k c))).card : ℝ) ≤ H k c := by
  classical
  have hex : ∀ k ∈ K, ∃ V : X → Finset Y,
      (∀ x ∈ P, V x ⊆ T x) ∧
      (1 - loss k) * (P.card : ℝ) * m ≤ ∑ x ∈ P, ((V x).card : ℝ) ∧
      ∀ c ∈ P.image (cell k), ∀ j : I,
        ((P.filter (fun x => cell k x = c ∧ j ∈ (V x).image (tag k c))).card : ℝ) ≤ H k c := by
    intro k hk
    exact assemble_tagged_cell_graphs P T (cell k) (tag k) m (loss k) (H k) (hparts k hk)
  choose! V hVT hVmass hVdegree using hex
  have hI : (∑ x ∈ P, ((T x).card : ℝ)) = (P.card : ℝ) * m := by
    calc _ = ∑ _x ∈ P, (m : ℝ) := sum_congr rfl (fun x hx => congrArg Nat.cast (hcard x hx))
      _ = _ := by simp only [sum_const, nsmul_eq_mul]
  obtain ⟨W, hWT, hmass, hWV⟩ := simultaneous_retained_graphs P T K V loss hVT
    (by intro k hk; rw [hI]; simpa only [mul_assoc] using hVmass k hk)
  rw [hI] at hmass
  refine ⟨W, hWT, by simpa only [mul_assoc] using hmass, ?_⟩
  intro k hk c hc j
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans (hVdegree k hk c hc j)
  intro x hx
  obtain ⟨hxP, hxc, hj⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hxP, hxc, image_subset_image (hWV k hk x hxP) hj⟩

namespace CanonicalPencils

/-- Apply canonical local pruning in all occupied point cells without a
loss per cell. The local construction may use the actual representative
of the cell as its origin. -/
theorem assemble_canonical_cells {δ R H loss m : ℝ}
    (P : Finset Plane) (T : Plane → Finset Plane) (g : Plane → Fin 2 → ℤ)
    (hparts : ∀ x₀ ∈ P, ∃ V : Plane → Finset Plane,
      (∀ x ∈ P.filter (fun x => g x = g x₀), V x ⊆ T x) ∧
      (1 - loss) * ((P.filter (fun x => g x = g x₀)).card : ℝ) * m ≤
        ∑ x ∈ P.filter (fun x => g x = g x₀), ((V x).card : ℝ) ∧
      ∀ j : ℤ × ℤ, (((P.filter (fun x => g x = g x₀)).filter
        (fun x => j ∈ (V x).image (canonicalCell δ R x₀))).card : ℝ) ≤ H) :
    ∃ W : Plane → Finset Plane,
      (∀ x ∈ P, W x ⊆ T x) ∧
      (1 - loss) * (P.card : ℝ) * m ≤ ∑ x ∈ P, ((W x).card : ℝ) ∧
      ∀ c ∈ P.image g, ∀ j : ℤ × ℤ,
        ((P.filter (fun x => g x = c ∧ j ∈ (W x).image
          (canonicalCell δ R (Coarse.rep P g c)))).card : ℝ) ≤ H := by
  apply assemble_tagged_cell_graphs P T g
    (fun c => canonicalCell δ R (Coarse.rep P g c)) m loss (fun _ => H)
  intro c hc
  have hrep := Coarse.rep_spec hc
  obtain ⟨V, hVT, hmass, hdegree⟩ := hparts _ hrep.1
  rw [hrep.2] at hVT hmass hdegree
  exact ⟨V, hVT, hmass, hdegree⟩

end CanonicalPencils

/-- The actual prefix-growth hypotheses produce one graph on all
original pins, with every local canonical degree capped. The discarded
power and tolerance are fixed before the block length and its constants. -/
theorem RwEstimate.prune_canonical_window_cells {s β b σ ε : ℝ}
    (hR : RwEstimate s β b) (hs : 0 < s) (hs2 : s ≤ 2)
    (hβ : 0 ≤ β) (hβ2 : β ≤ 2) (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ a₀ η : ℝ, 0 < a₀ ∧ 0 < η ∧
      ∀ N : ℕ, 0 < N → ∀ B : ℝ, 1 ≤ B → ∃ D : ℝ, 0 < D ∧
        ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
        ∀ (a k : ℕ) (q : ℕ → Plane → Fin 2 → ℤ),
          (∀ j x i, q j x i = ⌊(2 : ℝ) ^ (N * j) * x i⌋) →
          ρ ≤ 1 / (2 : ℝ) ^ (N * (a + k)) →
          3 * (1 / (2 : ℝ) ^ (N * k)) / 4 ≤ ρ ^ σ →
        ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
          P.Nonempty → 0 < m → (∀ x ∈ P, |x 0| ≤ 1) →
          (∀ x ∈ P, (T x).card = m) →
          (∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1) →
          (∀ x ∈ P, ∀ l ∈ T x, |Submission.Lib.BR3Incidence.residual x l| ≤ ρ) →
          (P.card : ℝ) ≤ ρ ^ (-3 : ℝ) → (m : ℝ) ≤ ρ ^ (-2 : ℝ) →
          (∀ j ≤ a + k, ∀ x ∈ P, ∀ y ∈ P,
            (P.filter (fun z => q j z = q j x)).card =
              (P.filter (fun z => q j z = q j y)).card) →
          (∀ j ≤ k, ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
            ((T x).filter (fun z => q j z = q j l)).card =
              ((T y).filter (fun z => q j z = q j l')).card) →
          (∀ j ≤ k, ((2 : ℝ) ^ (N * j)) ^ β * (P.image (q a)).card ≤
            (B * ρ ^ (-η)) * (P.image (q (a + j))).card) →
          (∀ x ∈ P, ∀ j ≤ k, ((2 : ℝ) ^ (N * j)) ^ s ≤
            (B * ρ ^ (-η)) * ((T x).image (q j)).card) →
          ∃ (μ : ℕ) (W : Plane → Finset Plane),
            (∀ x ∈ P, (P.filter (fun y => q a y = q a x)).card = μ) ∧
            (∀ x ∈ P, W x ⊆ T x) ∧
            (1 - ρ ^ a₀) * (P.card : ℝ) * m ≤ ∑ x ∈ P, ((W x).card : ℝ) ∧
            ∀ c ∈ P.image (q a), ∀ j : ℤ × ℤ,
              ((P.filter (fun x => q a x = c ∧ j ∈ (W x).image
                (canonicalCell ((1 / (2 : ℝ) ^ (N * k)) * (1 / (2 : ℝ) ^ (N * a)))
                  (1 / (2 : ℝ) ^ (N * k)) (Coarse.rep P (q a) c)))).card : ℝ) ≤
                (3 * (1 / (2 : ℝ) ^ (N * k)) / 4) ^ (b - ε) * μ := by
  classical
  obtain ⟨a₀, η, ha₀, hη, hprune⟩ := hR.prune_canonical_window hs hs2 hβ hβ2 hσ hε
  refine ⟨a₀, η, ha₀, hη, ?_⟩
  intro N hN B hB
  obtain ⟨D, hD, hbound⟩ := hprune N hN B hB
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρD hρ1 a k q hq hwidth hreserve P m T hP hm hPbox hcard hTbox hinc
    hPcap hmcap hregP hregT hPcount hTcount
  obtain ⟨x₀, hx₀⟩ := hP
  let μ := (P.filter (fun y => q a y = q a x₀)).card
  have hμ : ∀ x ∈ P, (P.filter (fun y => q a y = q a x)).card = μ :=
    fun x hx => hregP a (Nat.le_add_right _ _) x hx x₀ hx₀
  have hparts : ∀ x₁ ∈ P, ∃ V : Plane → Finset Plane,
      (∀ x ∈ P.filter (fun x => q a x = q a x₁), V x ⊆ T x) ∧
      (1 - ρ ^ a₀) * ((P.filter (fun x => q a x = q a x₁)).card : ℝ) * m ≤
        ∑ x ∈ P.filter (fun x => q a x = q a x₁), ((V x).card : ℝ) ∧
      ∀ j : ℤ × ℤ, (((P.filter (fun x => q a x = q a x₁)).filter (fun x => j ∈ (V x).image
        (canonicalCell ((1 / (2 : ℝ) ^ (N * k)) * (1 / (2 : ℝ) ^ (N * a)))
          (1 / (2 : ℝ) ^ (N * k)) x₁))).card : ℝ) ≤
            (3 * (1 / (2 : ℝ) ^ (N * k)) / 4) ^ (b - ε) * μ := by
    intro x₁ hx₁
    obtain ⟨V, hVT, hmass, hdegree⟩ := hbound ρ hρ hρD hρ1 a k q hq hwidth hreserve
      P m T hm hPbox hcard hTbox hinc hPcap hmcap hregP hregT hPcount hTcount x₁ hx₁
    rw [hμ x₁ hx₁] at hdegree
    exact ⟨V, hVT, hmass, hdegree⟩
  obtain ⟨W, hWT, hmass, hdegree⟩ := CanonicalPencils.assemble_canonical_cells P T (q a) hparts
  exact ⟨μ, W, hμ, hWT, hmass, hdegree⟩

namespace CanonicalPencils

/-- Intermediate chart rectangles meet at most nine spatial cells, and
each uses at most nine canonical tags. The result is an absolute bound on
the original point population in a chart ball, with no tube-density
normalization or chart separation assumed. -/
theorem chart_rectangle_population {δ R r M H : ℝ} {P : Finset Plane}
    {W : Plane → Finset Plane} {g : Plane → Fin 2 → ℤ}
    (hδ : 0 < δ) (hR : 0 < R) (hM : 0 < M) (hscale : R * (1 / M) = δ)
    (hMr : M * r ≤ 1) (hH : 0 ≤ H)
    (hg : ∀ x i, g x i = ⌊M * x i⌋)
    (hinc : ∀ x ∈ P, ∀ l ∈ W x, |Submission.Lib.BR3Incidence.residual x l| ≤ δ)
    (hdegree : ∀ c ∈ P.image g, ∀ j : ℤ × ℤ,
      ((P.filter (fun x => g x = c ∧ j ∈ (W x).image
        (canonicalCell δ R (Coarse.rep P g c)))).card : ℝ) ≤ H)
    (z anchor : Plane) (v : ℝ) :
    ((P.filter (fun x => dist x z ≤ r ∧
      |Submission.Lib.BR3Incidence.residual x anchor - v| ≤ δ ∧
      Submission.Obl.br3_rw_critical_endpoint.Boot.cell R anchor ∈
        (W x).image (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R))).card : ℝ) ≤ 81 * H := by
  classical
  let S := P.filter (fun x => dist x z ≤ r ∧
    |Submission.Lib.BR3Incidence.residual x anchor - v| ≤ δ ∧
    Submission.Obl.br3_rw_critical_endpoint.Boot.cell R anchor ∈
      (W x).image (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R))
  have hmaps : ∀ x ∈ S, g x ∈ Coarse.box9 M z := by
    intro x hx
    exact Coarse.mem_box9 hM hMr hg (mem_filter.mp hx).2.1
  have hlocal (c : Fin 2 → ℤ) : ((S.filter (fun x => g x = c)).card : ℝ) ≤ 9 * H := by
    by_cases hc : c ∈ P.image g
    · let A := P.filter (fun x => g x = c)
      have hrep := Coarse.rep_spec hc
      have hbox : ∀ x ∈ A, |x 0 - Coarse.rep P g c 0| ≤ 1 / M := by
        intro x hx
        exact (Coarse.coord_close_of_floor_eq hM hg
          ((mem_filter.mp hx).2.trans hrep.2.symm) 0).le
      have hdeg : ∀ j : ℤ × ℤ,
          ((A.filter (fun x => j ∈ (W x).image (canonicalCell δ R (Coarse.rep P g c)))).card : ℝ) ≤ H := by
        intro j
        simpa only [A, filter_filter, and_assoc] using hdegree c hc j
      have hh := rectangle_support_of_canonical_degrees hδ hR (by positivity : (0 : ℝ) ≤ 1 / M)
        hscale hH A W hbox (fun x hx => hinc x (mem_filter.mp hx).1) hdeg (anchor := anchor) (v := v)
      refine (Nat.cast_le.mpr (card_le_card ?_)).trans hh
      intro x hx
      obtain ⟨hxS, hxc⟩ := mem_filter.mp hx
      obtain ⟨hxP, _, hrect, htube⟩ := mem_filter.mp hxS
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hxP, hxc⟩, hrect, htube⟩
    · have heq : S.filter (fun x => g x = c) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro x hx hxc
        exact hc (hxc ▸ mem_image_of_mem g (mem_filter.mp hx).1)
      rw [heq, card_empty, Nat.cast_zero]
      positivity
  calc
    _ = ∑ c ∈ Coarse.box9 M z, ((S.filter (fun x => g x = c)).card : ℝ) := by
      exact_mod_cast card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _c ∈ Coarse.box9 M z, (9 : ℝ) * H := sum_le_sum (fun c _ => hlocal c)
    _ = _ := by rw [sum_const, nsmul_eq_mul, Coarse.card_box9]; norm_num; ring

/-- The absolute rectangle bound controls an actual ball in the tube
chart. The source is exactly the ORIGINAL pins whose own retained pencil
meets the fixed original tube. No conditional uniformity is imposed. -/
theorem chart_ball_population {R M H u : ℝ} {P : Finset Plane}
    {W : Plane → Finset Plane} {g : Plane → Fin 2 → ℤ}
    (hR : 0 < R) (hR4 : R ≤ 1 / 4) (hM : 0 < M) (hu : 0 ≤ u)
    (hMu : 4 * M * u ≤ 1) (hH : 0 ≤ H)
    (hg : ∀ x i, g x i = ⌊M * x i⌋)
    (hinc : ∀ x ∈ P, ∀ l ∈ W x, |Submission.Lib.BR3Incidence.residual x l| ≤ R / M)
    (hdegree : ∀ c ∈ P.image g, ∀ j : ℤ × ℤ,
      ((P.filter (fun x => g x = c ∧ j ∈ (W x).image
        (canonicalCell (R / M) R (Coarse.rep P g c)))).card : ℝ) ≤ H)
    (anchor z : Plane) (ha : |anchor 0| ≤ 1) :
    ((((P.filter (fun x => Submission.Obl.br3_rw_critical_endpoint.Boot.cell R anchor ∈
      (W x).image (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R))).image
        (tubePoint (4 * R) anchor)).filter (fun y => dist y z ≤ u)).card : ℝ) ≤ 81 * H := by
  classical
  have h4R : 0 < 4 * R := by positivity
  have hδ : 0 < R / M := div_pos hR hM
  have h4u : 4 * u ≤ 1 / M := (le_div_iff₀ hM).mpr (by nlinarith only [hMu])
  have hMr : M * (3 * u) ≤ 1 := by nlinarith only [hMu, mul_nonneg hM.le hu]
  have hh := chart_rectangle_population hδ hR hM (by ring) hMr hH hg hinc hdegree
    (untubePoint (4 * R) anchor z) anchor (4 * R * z 1)
  rw [filter_image, card_image_of_injective _ (tubePoint_injective h4R.ne' anchor)]
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans hh
  intro x hx
  obtain ⟨hxS, hxball⟩ := mem_filter.mp hx
  obtain ⟨hxP, hxtube⟩ := mem_filter.mp hxS
  have hphys := physical_ball_of_tube_ball h4R.ne' anchor x z hxball
  rw [abs_of_pos h4R] at hphys
  have hphys' : dist x (untubePoint (4 * R) anchor z) ≤ 3 * u := by
    exact hphys.trans (by nlinarith only [ha, hR4, hu])
  have hcoord := Submission.Obl.br3_discrete_high_low.coordinate_dist_le
    (tubePoint (4 * R) anchor x) z 1
  have he : Submission.Lib.BR3Incidence.residual x anchor - 4 * R * z 1 =
      (4 * R) * (tubePoint (4 * R) anchor x 1 - z 1) := by
    rw [tubePoint_one]
    dsimp only [Submission.Lib.BR3Incidence.residual]
    field_simp
  have hrect : |Submission.Lib.BR3Incidence.residual x anchor - 4 * R * z 1| ≤ R / M := by
    rw [he, abs_mul, abs_of_pos h4R]
    calc
      _ ≤ (4 * R) * u := mul_le_mul_of_nonneg_left (hcoord.trans hxball) h4R.le
      _ ≤ R * (1 / M) := by nlinarith only [h4u, hR]
      _ = _ := by ring
  exact mem_filter.mpr ⟨hxP, hphys', hrect, hxtube⟩

/-- The chart-ball bound also controls the ACTUAL conditional incidence
mass. Each row is charged to its original coarse-cell population μ;
retained rows may have different sizes or be empty. -/
theorem chart_ball_incidence_mass {R M H u : ℝ} {P : Finset Plane}
    {T W : Plane → Finset Plane} {g : Plane → Fin 2 → ℤ} {μ : ℕ}
    (hR : 0 < R) (hR4 : R ≤ 1 / 4) (hM : 0 < M) (hu : 0 ≤ u)
    (hMu : 4 * M * u ≤ 1) (hH : 0 ≤ H)
    (hg : ∀ x i, g x i = ⌊M * x i⌋)
    (hW : ∀ x ∈ P, W x ⊆ T x)
    (hinc : ∀ x ∈ P, ∀ l ∈ W x, |Submission.Lib.BR3Incidence.residual x l| ≤ R / M)
    (hpop : ∀ x ∈ P, ∀ c : ℤ × ℤ,
      ((T x).filter (fun l => Submission.Obl.br3_rw_critical_endpoint.Boot.cell R l = c)).card ≤ μ)
    (hdegree : ∀ c ∈ P.image g, ∀ j : ℤ × ℤ,
      ((P.filter (fun x => g x = c ∧ j ∈ (W x).image
        (canonicalCell (R / M) R (Coarse.rep P g c)))).card : ℝ) ≤ H)
    (anchor z : Plane) (ha : |anchor 0| ≤ 1) :
    (∑ x ∈ P.filter (fun x => dist (tubePoint (4 * R) anchor x) z ≤ u),
      (((W x).filter (fun l => Submission.Obl.br3_rw_critical_endpoint.Boot.cell R l =
        Submission.Obl.br3_rw_critical_endpoint.Boot.cell R anchor)).card : ℝ)) ≤ 81 * H * μ := by
  classical
  let c := Submission.Obl.br3_rw_critical_endpoint.Boot.cell R anchor
  let f := fun x : Plane => (((W x).filter
    (fun l => Submission.Obl.br3_rw_critical_endpoint.Boot.cell R l = c)).card : ℝ)
  let Q := P.filter (fun x => dist (tubePoint (4 * R) anchor x) z ≤ u)
  let S := Q.filter (fun x => c ∈ (W x).image (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R))
  have hrow (x : Plane) (hx : x ∈ Q) :
      f x ≤ if c ∈ (W x).image (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R) then (μ : ℝ) else 0 := by
    by_cases hc : c ∈ (W x).image (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R)
    · rw [if_pos hc]
      exact Nat.cast_le.mpr ((card_le_card (filter_subset_filter _
        (hW x (mem_filter.mp hx).1))).trans (hpop x (mem_filter.mp hx).1 c))
    · rw [if_neg hc]
      have heq : (W x).filter (fun l => Submission.Obl.br3_rw_critical_endpoint.Boot.cell R l = c) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro l hl hlc
        exact hc (mem_image.mpr ⟨l, hl, hlc⟩)
      simp only [f, heq, card_empty, Nat.cast_zero, le_refl]
  have hpoints := chart_ball_population hR hR4 hM hu hMu hH hg hinc hdegree anchor z ha
  rw [filter_image, card_image_of_injective _ (tubePoint_injective (by positivity : 4 * R ≠ 0) anchor)] at hpoints
  have heq : (P.filter (fun x => c ∈ (W x).image
      (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R))).filter
        (fun x => dist (tubePoint (4 * R) anchor x) z ≤ u) = S := by
    ext x
    simp only [S, Q, mem_filter]
    tauto
  change (((P.filter (fun x => c ∈ (W x).image
    (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R))).filter
      (fun x => dist (tubePoint (4 * R) anchor x) z ≤ u)).card : ℝ) ≤ _ at hpoints
  rw [heq] at hpoints
  calc
    _ = ∑ x ∈ Q, f x := rfl
    _ ≤ ∑ x ∈ Q, if c ∈ (W x).image (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R) then (μ : ℝ) else 0 :=
      sum_le_sum hrow
    _ = (S.card : ℝ) * μ := by rw [← sum_filter]; simp only [S, sum_const, nsmul_eq_mul]
    _ ≤ (81 * H) * μ := mul_le_mul_of_nonneg_right hpoints (Nat.cast_nonneg _)

end CanonicalPencils
end Submission.Obl.br3_ren_wang.SupercriticalChart.P157
