-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralBushTubeCount.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.GeneralBushMoments

open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high

/-! Tube incidence counts with the true point-dimension hypothesis. -/

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.pin_class_labels, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TubeLines.lean:300-342, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A pin carries at most `4 r ^ (-η)` labels of one class: their normals are within `2 r` of
`± ℓ.2` (class geometry) and the bush is Katz--Tao at radius `2 r` (`fcls_card_B`). -/
theorem pin_class_labels {r s ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : Data r s θ ε₀ η P D) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {cls : E2 × E2 → E2 × E2}
    (hcls1 : ∀ q ∈ D, ‖(cls q).2‖ = 1)
    (hgeo : ∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
      (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r))
    {S : Finset (E2 × E2)} (hSD : S ⊆ D) (x : E2) (ℓ : E2 × E2) :
    ((S.filter (fun q => q.1 = x ∧ cls q = ℓ)).card : ℝ) ≤ 4 * r ^ (-η) := by
  classical
  by_cases hne : (S.filter (fun q => q.1 = x ∧ cls q = ℓ)).Nonempty
  · obtain ⟨q₁, hq₁⟩ := hne
    obtain ⟨hq₁S, hq₁x, hq₁c⟩ := Finset.mem_filter.mp hq₁
    have hq₁D := hSD hq₁S
    have hxP : x ∈ P := hq₁x ▸ (h.D_mem q₁ hq₁D).1
    have hℓ1 : ‖ℓ.2‖ = 1 := hq₁c ▸ hcls1 q₁ hq₁D
    have hr := h.r_pos
    have hsub : (S.filter (fun q => q.1 = x ∧ cls q = ℓ)).image Prod.snd ⊆
        (bushOf D x).filter (fun e' => dist e' ℓ.2 ≤ 2 * r ∨ dist e' (-ℓ.2) ≤ 2 * r) := by
      intro e he
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hqS, hqx, hqc⟩ := Finset.mem_filter.mp hq
      have hqD := hSD hqS
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [mem_bushOf, ← hqx]; exact hqD
      · have hg := (hgeo q hqD).2
        rw [hqc] at hg
        rcases hg with h1 | h1
        · left; linarith
        · right; linarith
    have hinj : ((S.filter (fun q => q.1 = x ∧ cls q = ℓ)).image Prod.snd).card =
        (S.filter (fun q => q.1 = x ∧ cls q = ℓ)).card := by
      apply Finset.card_image_of_injOn
      intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2.1
      have hb' := (Finset.mem_filter.mp hb).2.1
      exact Prod.ext (ha'.trans hb'.symm) hab
    have h1 := Finset.card_le_card hsub
    rw [hinj] at h1
    exact (by exact_mod_cast h1 : ((S.filter (fun q => q.1 = x ∧ cls q = ℓ)).card : ℝ) ≤ _).trans
      (fcls_card_B h hs0 hs1 hxP hℓ1)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg h.r_pos.le _)

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.far_pin_multiplicity, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TubeLines.lean:241-292, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A pin `x` at distance `d` from `p` lies on at most `2 r ^ (-η) 52 ^ s d ^ (-s)` of the
lines (classes) of a set `A` of labels of `p`: the labels of `p` in those classes have
normals `e` with `|⟪x - p, e⟫| < 26 r` (`cls_pair_geom`), and these are few by Katz--Tao
(`fcls_card_strip`). -/
theorem far_pin_multiplicity {r s ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : Data r s θ ε₀ η P D) {cls : E2 × E2 → E2 × E2}
    (hgeo : ∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
      (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r))
    {A : Finset (E2 × E2)} (hA : A ⊆ D) {p : E2} (hp : p ∈ P) (hAp : ∀ q ∈ A, q.1 = p)
    {x : E2} (hx : x ∈ P) (hxp : x ≠ p) :
    (((A.image cls).filter (fun ℓ => ∃ q' ∈ D, q'.1 = x ∧ cls q' = ℓ)).card : ℝ) ≤
      2 * r ^ (-η) * ((52 : ℝ) ^ s * (dist x p) ^ (-s)) := by
  classical
  set A' := A.filter (fun q => ∃ q' ∈ D, q'.1 = x ∧ cls q' = cls q) with hA'
  have himg : (A.image cls).filter (fun ℓ => ∃ q' ∈ D, q'.1 = x ∧ cls q' = ℓ) = A'.image cls := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_image, hA']
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hex⟩; exact ⟨q, ⟨hq, hex⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hex⟩, rfl⟩; exact ⟨⟨q, hq, rfl⟩, hex⟩
  rw [himg]
  have h1 : (A'.image cls).card ≤ A'.card := Finset.card_image_le
  have h2 : A'.card = (A'.image Prod.snd).card := by
    rw [Finset.card_image_of_injOn]
    intro a ha b hb hab
    have ha' := hAp a (Finset.mem_filter.mp ha).1
    have hb' := hAp b (Finset.mem_filter.mp hb).1
    exact Prod.ext (ha'.trans hb'.symm) hab
  have h3 : A'.image Prod.snd ⊆
      (bushOf D p).filter (fun e => |inner ℝ (x - p) e| < 26 * r) := by
    intro e he
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hqA, q', hq'D, hq'x, hq'c⟩ := Finset.mem_filter.mp hq
    have hqD := hA hqA
    have hqp := hAp q hqA
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [mem_bushOf]
      rw [show (p, q.2) = q from Prod.ext hqp.symm rfl]
      exact hqD
    · obtain ⟨g1, g2⟩ := hgeo q hqD
      obtain ⟨g3, g4⟩ := hgeo q' hq'D
      rw [hq'c] at g3 g4
      have := (cls_pair_geom (h.P_norm _ (h.D_mem q hqD).1) (h.P_norm _ (h.D_mem q' hq'D).1)
        g1 g2 g3 g4).1
      rw [hq'x, hqp] at this
      exact this
  have h4 := fcls_card_strip h hp hx hxp
  have h5 : ((A'.image cls).card : ℝ) ≤
      (((bushOf D p).filter (fun e => |inner ℝ (x - p) e| < 26 * r)).card : ℝ) := by
    have := h1.trans (h2.le.trans (Finset.card_le_card h3))
    exact_mod_cast this
  exact h5.trans h4

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.tube_quadratic_of_fail, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/SharedAssembly.lean:24-96, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem tube_quadratic_of_fail {r s ε₀ η c K : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : Data r s θ ε₀ η P D) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hc : 0 < c) (hK : 0 < K)
    {cls tb : E2 × E2 → E2 × E2} (hcls1 : ∀ q ∈ D, ‖(cls q).2‖ = 1)
    (hgeo : ∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
      (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r))
    {S : Finset (E2 × E2)} (hSD : S ⊆ D)
    (hbal : Balanced S (fun q => (q.1, tb (cls q))) K) (hclsbal : Balanced S cls K)
    (hfar : ∀ q ∈ S, 2 * ((((S.filter (fun q' => cls q' = cls q)).filter
        (fun q' => dist q'.1 q.1 < c)).card : ℝ)) ≤ (S.filter (fun q' => cls q' = cls q)).card)
    {q₀ : E2 × E2} (hq₀ : q₀ ∈ S) :
    ((S.filter (fun q => q.1 = q₀.1 ∧ tb (cls q) = tb (cls q₀))).card : ℝ) ^ 2 ≤
      2 * ((⌈4 * r ^ (-η)⌉₊ : ℕ) : ℝ) ^ 2 * K ^ 3 * (2 * r ^ (-η) * ((52 : ℝ) ^ s * c ^ (-s))) *
        ((S.filter (fun q => tb (cls q) = tb (cls q₀))).image cls).card := by
  classical
  have hr := h.r_pos
  have hμ : 0 ≤ 2 * r ^ (-η) * ((52 : ℝ) ^ s * c ^ (-s)) := by positivity
  apply tube_lines_quadratic hK hμ ⌈4 * r ^ (-η)⌉₊ hq₀
  · -- labels per (pin, tube)
    intro q hq
    have hb := hbal q₀ hq₀ q hq
    have hfib : ∀ x, leafFiber S (fun q => (q.1, tb (cls q))) x =
        S.filter (fun a => a.1 = x.1 ∧ tb (cls a) = tb (cls x)) := by
      intro x; ext a; rw [mem_leafFiber', Finset.mem_filter, Prod.mk.injEq]
    rwa [hfib, hfib] at hb
  · -- labels per line
    intro q hq q' hq'
    have hb := hclsbal q hq q' hq'
    have hfib : ∀ x, leafFiber S cls x = S.filter (fun a => cls a = cls x) := by
      intro x; ext a; rw [mem_leafFiber', Finset.mem_filter]
    rwa [hfib, hfib] at hb
  · -- labels per (pin, line)
    intro x ℓ
    have h1 := pin_class_labels h hs0 hs1 hcls1 hgeo hSD x ℓ
    have h2 : ((S.filter (fun q => q.1 = x ∧ cls q = ℓ)).card : ℝ) ≤
        ((⌈4 * r ^ (-η)⌉₊ : ℕ) : ℝ) := h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  · exact hfar
  · -- far pins lie on few lines of `q₀.1`
    intro x hx
    have hq₀D := hSD hq₀
    have hpP : q₀.1 ∈ P := (h.D_mem q₀ hq₀D).1
    set A := S.filter (fun q => q.1 = q₀.1 ∧ tb (cls q) = tb (cls q₀)) with hA
    have hAD : A ⊆ D := fun q hq => hSD (Finset.mem_filter.mp hq).1
    have hAp : ∀ q ∈ A, q.1 = q₀.1 := fun q hq => (Finset.mem_filter.mp hq).2.1
    have hmono : (A.image cls).filter (fun ℓ => ∃ q' ∈ S, q'.1 = x ∧ cls q' = ℓ) ⊆
        (A.image cls).filter (fun ℓ => ∃ q' ∈ D, q'.1 = x ∧ cls q' = ℓ) := by
      intro ℓ hℓ
      obtain ⟨hℓA, q', hq'S, hq'x, hq'c⟩ := Finset.mem_filter.mp hℓ
      exact Finset.mem_filter.mpr ⟨hℓA, q', hSD hq'S, hq'x, hq'c⟩
    have hcard := (by exact_mod_cast Finset.card_le_card hmono :
      (((A.image cls).filter (fun ℓ => ∃ q' ∈ S, q'.1 = x ∧ cls q' = ℓ)).card : ℝ) ≤
        (((A.image cls).filter (fun ℓ => ∃ q' ∈ D, q'.1 = x ∧ cls q' = ℓ)).card : ℝ))
    by_cases hxP : x ∈ P
    · have hxp : x ≠ q₀.1 := by
        intro hxe
        rw [hxe, dist_self] at hx
        linarith
      have hm := far_pin_multiplicity h hgeo hAD hpP hAp hxP hxp
      have hd : (dist x q₀.1) ^ (-s) ≤ c ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos hc hx (by linarith)
      have hX : 0 ≤ 2 * r ^ (-η) := by positivity
      have h52 : 0 ≤ (52 : ℝ) ^ s := by positivity
      calc _ ≤ _ := hcard
        _ ≤ 2 * r ^ (-η) * ((52 : ℝ) ^ s * (dist x q₀.1) ^ (-s)) := hm
        _ ≤ 2 * r ^ (-η) * ((52 : ℝ) ^ s * c ^ (-s)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd h52) hX
    · -- no label has its pin at `x`
      have hempty : (A.image cls).filter (fun ℓ => ∃ q' ∈ D, q'.1 = x ∧ cls q' = ℓ) = ∅ := by
        apply Finset.filter_false_of_mem
        rintro ℓ - ⟨q', hq'D, hq'x, -⟩
        exact hxP (hq'x ▸ (h.D_mem q' hq'D).1)
      rw [hempty, Finset.card_empty, Nat.cast_zero] at hcard
      exact hcard.trans hμ

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.shared_tubes_count, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/SharedAssembly.lean:374-417, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Regularity
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- (a)-(c): the occupied tubes. With `m` the labels of `q`'s pin in `q`'s tube,
`#T (m / K) ^ 2 ≤ tubeConst #J₀`. -/
theorem shared_tubes_count {r s ε₀ η c K : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : Data r s θ ε₀ η P D) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hc : 0 < c) (hK : 0 < K)
    {cls tb : E2 × E2 → E2 × E2} {J₀ : Finset (E2 × E2)}
    (hclsJ : ∀ q ∈ D, cls q ∈ J₀) (hJ₀D : J₀ ⊆ D)
    (hgeo : ∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
      (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r))
    {S : Finset (E2 × E2)} (hSD : S ⊆ D)
    (hbcls : Balanced S cls K) (hbpt : Balanced S (fun q => (q.1, tb (cls q))) K)
    (hfar : ∀ q ∈ S, 2 * ((((S.filter (fun q' => cls q' = cls q)).filter
        (fun q' => dist q'.1 q.1 < c)).card : ℝ)) ≤ (S.filter (fun q' => cls q' = cls q)).card)
    {q : E2 × E2} (hq : q ∈ S) :
    ((S.image (fun a => tb (cls a))).card : ℝ) *
        (((S.filter (fun a => a.1 = q.1 ∧ tb (cls a) = tb (cls q))).card : ℝ) / K) ^ 2 ≤
      tubeConst r s η c K * J₀.card := by
  classical
  have hr := h.r_pos
  have hcls1 : ∀ a ∈ D, ‖(cls a).2‖ = 1 := fun a ha => (h.D_mem _ (hJ₀D (hclsJ a ha))).2
  have hlabfib : ∀ x, leafFiber S (fun a => (a.1, tb (cls a))) x =
      S.filter (fun a => a.1 = x.1 ∧ tb (cls a) = tb (cls x)) := by
    intro x; ext a; rw [mem_leafFiber', Finset.mem_filter, Prod.mk.injEq]
  have hCq0 : 0 ≤ tubeConst r s η c K := tubeConst_nonneg hr hc hK.le
  have hquad : ∀ q₀ ∈ S,
      (((S.filter (fun a => a.1 = q.1 ∧ tb (cls a) = tb (cls q))).card : ℝ) / K) ^ 2 ≤
      tubeConst r s η c K * ((S.filter (fun a => tb (cls a) = tb (cls q₀))).image cls).card := by
    intro q₀ hq₀
    have h1 := tube_quadratic_of_fail h hs0 hs1 hc hK hcls1 hgeo hSD hbpt hbcls hfar hq₀
    have hb := hbpt q hq q₀ hq₀
    rw [hlabfib, hlabfib] at hb
    have h2 : ((S.filter (fun a => a.1 = q.1 ∧ tb (cls a) = tb (cls q))).card : ℝ) / K ≤
        ((S.filter (fun a => a.1 = q₀.1 ∧ tb (cls a) = tb (cls q₀))).card : ℝ) := by
      rw [div_le_iff₀ hK, mul_comm]; exact hb
    have hm0 : 0 ≤ ((S.filter (fun a => a.1 = q.1 ∧ tb (cls a) = tb (cls q))).card : ℝ) / K :=
      div_nonneg (Nat.cast_nonneg _) hK.le
    exact (pow_le_pow_left₀ hm0 h2 2).trans h1
  have hTcount := tube_count hCq0 hquad
  have himgJ : ((S.image cls).card : ℝ) ≤ J₀.card := by
    have : S.image cls ⊆ J₀ := by
      intro ℓ hℓ
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hℓ
      exact hclsJ a (hSD ha)
    exact_mod_cast Finset.card_le_card this
  exact hTcount.trans (mul_le_mul_of_nonneg_left himgJ hCq0)

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.coarse_tube_count_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CoarseCount.lean:23-63, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The near-extremal fine line bound cancels the total fine bush size.
Consequently the number of coarse tubes is bounded by the square of the
number at one pin, with explicit losses. -/
theorem coarse_tube_count_le {r s ε₀ η η' c K : ℝ}
    {P : Finset E2} {D : Finset (E2 × E2)}
    (h : Data r s θ ε₀ η P D) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hc : 0 < c) (hK : 0 < K)
    {cls tb : E2 × E2 → E2 × E2} {J₀ : Finset (E2 × E2)}
    (hclsJ : ∀ q ∈ D, cls q ∈ J₀) (hJ₀D : J₀ ⊆ D)
    (hJcard : (J₀.card : ℝ) ≤ r ^ (-(2 * s) - ε₀))
    (hgeo : ∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
      (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r))
    {S : Finset (E2 × E2)} (hSD : S ⊆ D)
    (hS : Data r s θ ε₀ η' (S.image Prod.fst) S)
    (hbcls : Balanced S cls K) (hbpt : Balanced S (fun q => (q.1, tb (cls q))) K)
    (hfar : ∀ q ∈ S, 2 * ((((S.filter (fun q' => cls q' = cls q)).filter
        (fun q' => dist q'.1 q.1 < c)).card : ℝ)) ≤ (S.filter (fun q' => cls q' = cls q)).card)
    {q : E2 × E2} (hq : q ∈ S) :
    ((S.image (fun a => tb (cls a))).card : ℝ) ≤
      K ^ 4 * tubeConst r s η c K * r ^ (-ε₀ - 2 * η') *
        ((pinTubes S cls tb q.1).card : ℝ) ^ 2 := by
  classical
  have hr := h.r_pos
  have hcount := shared_tubes_count h hs0 hs1 hc hK hclsJ hJ₀D hgeo hSD hbcls hbpt hfar hq
  have hpin := shared_tubes_pin hbpt hq
  have hsize := hS.D_card q.1 (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  have hh := coarse_count_arith (Nat.cast_nonneg _) hK
    (Real.rpow_nonneg hr.le _) hcount (hsize.trans hpin)
  have hC : 0 ≤ tubeConst r s η c K := tubeConst_nonneg hr hc hK.le
  have hJmul : K ^ 4 * tubeConst r s η c K * J₀.card * ((pinTubes S cls tb q.1).card : ℝ) ^ 2 ≤
      K ^ 4 * tubeConst r s η c K * r ^ (-(2 * s) - ε₀) *
        ((pinTubes S cls tb q.1).card : ℝ) ^ 2 := by
    gcongr
  have hpow : r ^ (-(2 * s) - ε₀) = r ^ (-ε₀ - 2 * η') * (r ^ (η' - s)) ^ (2 : ℕ) := by
    rw [← Real.rpow_mul_natCast hr.le, ← Real.rpow_add hr]
    congr 1
    ring
  have htotal := hh.trans hJmul
  rw [hpow] at htotal
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos (Real.rpow_pos_of_pos hr (η' - s)))).mp
  calc _ ≤ _ := htotal
    _ = _ := by ring

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.composed_class_geometry, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CoarseAngularCount.lean:11-35, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Composing fine class and coarse tube assignments retains controlled
incidence and normal errors at the coarse scale. -/
theorem composed_class_geometry {r R s ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : Data r s θ ε₀ η P D) (hrR : r ≤ R)
    {cls tb : E2 × E2 → E2 × E2} {J₀ J₁ : Finset (E2 × E2)}
    (hclsJ : ∀ q ∈ D, cls q ∈ J₀) (hJ₀D : J₀ ⊆ D)
    (hgeo : ∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
      (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r))
    (hJ₁ : J₁ ⊆ J₀) (htbJ : ∀ j ∈ J₀, tb j ∈ J₁)
    (htbgeo : ∀ j ∈ J₀, |inner ℝ (j.1 - (tb j).1) (tb j).2| < 9 * R ∧
      (dist j.2 (tb j).2 < R ∨ dist j.2 (-(tb j).2) < R)) :
    ∀ q ∈ D, |inner ℝ (q.1 - (tb (cls q)).1) (tb (cls q)).2| < 32 * R ∧
      (dist q.2 (tb (cls q)).2 < 2 * R ∨ dist q.2 (-(tb (cls q)).2) < 2 * R) := by
  intro q hq
  have hR := h.r_pos.trans_le hrR
  have hclsD := hJ₀D (hclsJ q hq)
  have htbD := hJ₀D (hJ₁ (htbJ _ (hclsJ q hq)))
  have hinner := pin_near_tube (h.P_norm _ (h.D_mem q hq).1)
    (h.P_norm _ (h.D_mem _ hclsD).1) (h.D_mem _ hclsD).2 (h.D_mem _ htbD).2
    (hgeo q hq).1 (htbgeo _ (hclsJ q hq)).1 (htbgeo _ (hclsJ q hq)).2
  have hdir := normal_close_trans (hgeo q hq).2 (htbgeo _ (hclsJ q hq)).2
  refine ⟨by linarith, ?_⟩
  rcases hdir with hd | hd
  · exact Or.inl (hd.trans_le (by linarith))
  · exact Or.inr (hd.trans_le (by linarith))

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.coarse_tube_count_le_arcs, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CoarseAngularCount.lean:49-92, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The actual occupied coarse representatives are bounded by the square of
the angular grid count in one retained reference bush. -/
theorem coarse_tube_count_le_arcs {r R s ε₀ η η' c K : ℝ}
    {P : Finset E2} {D : Finset (E2 × E2)}
    (h : Data r s θ ε₀ η P D) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hc : 0 < c) (hK : 0 < K)
    (hrR : r ≤ R) (hRsmall : R ≤ 1 / 8)
    {cls tb : E2 × E2 → E2 × E2} {J₀ J₁ : Finset (E2 × E2)}
    (hclsJ : ∀ q ∈ D, cls q ∈ J₀) (hJ₀D : J₀ ⊆ D)
    (hJcard : (J₀.card : ℝ) ≤ r ^ (-(2 * s) - ε₀))
    (hgeo : ∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
      (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r))
    (hJ₁ : J₁ ⊆ J₀) (hJ₁sep : ∀ x ∈ J₁, ∀ y ∈ J₁, x ≠ y → StripSep R x y)
    (htbJ : ∀ j ∈ J₀, tb j ∈ J₁)
    (htbgeo : ∀ j ∈ J₀, |inner ℝ (j.1 - (tb j).1) (tb j).2| < 9 * R ∧
      (dist j.2 (tb j).2 < R ∨ dist j.2 (-(tb j).2) < R))
    {S : Finset (E2 × E2)} (hSD : S ⊆ D)
    (hS : Data r s θ ε₀ η' (S.image Prod.fst) S)
    (hbcls : Balanced S cls K) (hbpt : Balanced S (fun q => (q.1, tb (cls q))) K)
    (hfar : ∀ q ∈ S, 2 * ((((S.filter (fun q' => cls q' = cls q)).filter
        (fun q' => dist q'.1 q.1 < c)).card : ℝ)) ≤ (S.filter (fun q' => cls q' = cls q)).card)
    {q : E2 × E2} (hq : q ∈ S) :
    ((S.image (fun a => tb (cls a))).card : ℝ) ≤
      67080 ^ (2 : ℕ) * K ^ 4 * tubeConst r s η c K * r ^ (-ε₀ - 2 * η') *
        (((bushOf S q.1).image (arcOf R)).card : ℝ) ^ 2 := by
  classical
  have hr := h.r_pos
  have hR := hr.trans_le hrR
  have hJprop : ∀ j ∈ J₁, ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1 := by
    intro j hj
    have hjD := hJ₀D (hJ₁ hj)
    exact ⟨h.P_norm _ (h.D_mem _ hjD).1, (h.D_mem _ hjD).2⟩
  have hcoarse := composed_class_geometry h hrR hclsJ hJ₀D hgeo hJ₁ htbJ htbgeo
  have hstar := Columns.coarse_star_le_arc_count hR hRsmall hJprop hJ₁sep
    (fun a ha => htbJ _ (hclsJ a (hSD ha))) (fun a ha => (h.D_mem a (hSD ha)).2)
    (fun a ha => hcoarse a (hSD ha)) (h.P_norm _ (h.D_mem q (hSD hq)).1)
  rw [← pinTubes_eq_bush_image] at hstar
  have hcount := coarse_tube_count_le h hs0 hs1 hc hK hclsJ hJ₀D hJcard hgeo hSD hS hbcls hbpt hfar hq
  have hC : 0 ≤ tubeConst r s η c K := tubeConst_nonneg hr hc hK.le
  calc
    _ ≤ K ^ 4 * tubeConst r s η c K * r ^ (-ε₀ - 2 * η') *
        ((pinTubes S cls tb q.1).card : ℝ) ^ 2 := hcount
    _ ≤ K ^ 4 * tubeConst r s η c K * r ^ (-ε₀ - 2 * η') *
        (67080 * (((bushOf S q.1).image (arcOf R)).card : ℝ)) ^ 2 := by gcongr
    _ = _ := by ring

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush
