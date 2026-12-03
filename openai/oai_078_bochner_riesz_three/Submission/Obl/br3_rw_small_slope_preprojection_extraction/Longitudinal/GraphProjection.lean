/-
Adapted from this LOT tree, o078, branch x0518, commit 8af322e04b402c7050d3c81763d9a8a11308f1e6.
Source: Submission/Obl/br3_rw_subcritical_step/GraphProjection.lean.
The source file and its own attribution comments are retained below,
with its local module and namespace names changed for o162.
-/
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.ProjectionForm
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.API
import Submission.Obl.br3_weighted_projection_of_ren_wang.UniformGraph

/-!
# Dense graph projections from a fixed incidence exponent

The scale estimate is assumed only for the displayed parameters.  Tags may
repeat coordinates before separation; in the separated graph below their
slopes are distinct.  Every point keeps a common number of tags, but the
chosen tags may depend on the point.
-/

namespace Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

open Submission.Lib.BR3Incidence (Plane Nonconcentrated)

/-- The tagged rounded lines through a point, restricted to its own fiber. -/
noncomputable def taggedRoundedFamily (ρ : ℝ) (a : ℕ → ℝ)
    (F : Plane → Finset ℕ) (x : Plane) : Finset Plane :=
  (F x).image (fun b => roundedLine ρ (a b) x)

/-- A fixed incidence estimate also controls projections of a graph with
point-dependent fibers of a common size. -/
theorem graph_projection_of_scaleEstimate {ρ η s d : ℝ} {H : ℕ → ℝ}
    (hG : ScaleEstimate ρ η s d H) (hρ : 0 < ρ) (hρ4 : ρ ≤ 1 / 4)
    (P : Finset Plane) (B : Finset ℕ) (a : ℕ → ℝ)
    (F : Plane → Finset ℕ) (m : ℕ) (hm : 0 < m)
    (hP : P.Nonempty)
    (hPb : ∀ x ∈ P, |x 0| ≤ 1 / 2 ∧ |x 1| ≤ 1 / 2)
    (hPs : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y)
    (hPn : Nonconcentrated ρ d (ρ ^ (-η)) P)
    (ha : ∀ b ∈ B, |a b| ≤ 1 / 2)
    (has : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → ρ ≤ |a b - a c|)
    (hF : ∀ x ∈ P, F x ⊆ B ∧ (F x).card = m)
    (hFn : ∀ x ∈ P, ∀ t r : ℝ, ρ ≤ r → r ≤ 1 →
      (((F x).filter (fun b => |a b - t| ≤ r)).card : ℝ) ≤
        ρ ^ (-η) * r ^ s * m) :
    H m ≤ ∑ b ∈ B,
      (((P.filter (fun x => b ∈ F x)).image (projBin ρ (a b))).card : ℝ) := by
  classical
  have hinj (x : Plane) (hx : x ∈ P) :
      Set.InjOn (fun b => roundedLine ρ (a b) x) (F x) := by
    intro b hb c hc hbc
    by_contra hne
    have heq := congrArg (fun l : Plane => l 0) hbc
    simp only [roundedLine_zero] at heq
    have hsep := has b ((hF x hx).1 hb) c ((hF x hx).1 hc) hne
    rw [heq, sub_self, abs_zero] at hsep
    linarith
  have hcard (x : Plane) (hx : x ∈ P) : (taggedRoundedFamily ρ a F x).card = m := by
    rw [taggedRoundedFamily, Finset.card_image_of_injOn (hinj x hx), (hF x hx).2]
  have hbound := hG P hP (fun x hx =>
    ⟨(hPb x hx).1.trans (by norm_num), (hPb x hx).2.trans (by norm_num)⟩)
      hPs hPn m (taggedRoundedFamily ρ a F) hm ?_
  · have hsub : P.biUnion (taggedRoundedFamily ρ a F) ⊆
        B.biUnion (fun b =>
          ((P.filter (fun x => b ∈ F x)).image (projBin ρ (a b))).image
            (gridLine ρ (a b))) := by
      intro l hl
      obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.mp hl
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hl
      exact Finset.mem_biUnion.mpr ⟨b, (hF x hx).1 hb,
        Finset.mem_image.mpr ⟨projBin ρ (a b) x,
          Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hb⟩, rfl⟩, rfl⟩⟩
    have hc := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hi : ∑ b ∈ B,
        (((P.filter (fun x => b ∈ F x)).image (projBin ρ (a b))).image
          (gridLine ρ (a b))).card ≤
        ∑ b ∈ B, ((P.filter (fun x => b ∈ F x)).image (projBin ρ (a b))).card :=
      Finset.sum_le_sum fun _ _ => Finset.card_image_le
    exact hbound.trans (by exact_mod_cast hc.trans hi)
  intro x hx
  refine ⟨hcard x hx, ?_, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hl
    exact roundedLine_bound hρ hρ4 (ha b ((hF x hx).1 hb)) (hPb x hx)
  · intro l hl l' hl' hne
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hl'
    have hbc : b ≠ c := fun h => hne (by rw [h])
    have hsep := has b ((hF x hx).1 hb) c ((hF x hx).1 hc) hbc
    have hd := abs_sub_coord_le_dist (roundedLine ρ (a b) x) (roundedLine ρ (a c) x) 0
    simp only [roundedLine_zero] at hd
    exact hsep.trans hd
  · intro z r hr hr1
    have hsub : (taggedRoundedFamily ρ a F x).filter (fun l => dist l z ≤ r) ⊆
        ((F x).filter (fun b => |a b - z 0| ≤ r)).image
          (fun b => roundedLine ρ (a b) x) := by
      intro l hl
      obtain ⟨hl, hlz⟩ := Finset.mem_filter.mp hl
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hl
      refine Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, ?_⟩, rfl⟩
      have hd := abs_sub_coord_le_dist (roundedLine ρ (a b) x) z 0
      simp only [roundedLine_zero] at hd
      exact hd.trans hlz
    rw [hcard x hx]
    have hc : (((taggedRoundedFamily ρ a F x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤
        ((F x).filter (fun b => |a b - z 0| ≤ r)).card := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    exact hc.trans (hFn x hx (z 0) r hr hr1)
  · intro l hl
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hl
    exact roundedLine_incident hρ x

/-- A subset inherits the normalized ball counts with exactly the cost
of its relative population. -/
theorem nonconcentrated_subset_card {E : Type*} [PseudoMetricSpace E]
    {ρ t C D : ℝ} {P Q : Finset E}
    (h : Nonconcentrated ρ t C P) (hρ : 0 < ρ) (hQP : Q ⊆ P)
    (hcard : C * P.card ≤ D * Q.card) : Nonconcentrated ρ t D Q := by
  classical
  intro z r hr hr1
  have hr0 := hρ.trans_le hr
  calc
    ((Q.filter (fun x => dist x z ≤ r)).card : ℝ) ≤
        (P.filter (fun x => dist x z ≤ r)).card := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hQP)
    _ ≤ C * r ^ t * P.card := h z r hr hr1
    _ = r ^ t * (C * P.card) := by ring
    _ ≤ r ^ t * (D * Q.card) :=
      mul_le_mul_of_nonneg_left hcard (Real.rpow_nonneg hr0.le _)
    _ = D * r ^ t * Q.card := by ring

/-- Dense graphs inherit a fixed incidence exponent. The cost of the graph
density is displayed both in the input loss and in the output constant. -/
theorem dense_graph_projection_of_scaleEstimate {ρ η s d L C q M : ℝ}
    (hG : ScaleEstimate ρ η s d (fun m => L * m))
    (hρ : 0 < ρ) (hρ4 : ρ ≤ 1 / 4) (hL : 0 ≤ L)
    (hC : 0 ≤ C) (hq : 0 < q) (hloss : 2 * C / q ≤ ρ ^ (-η))
    (P : Finset Plane) (B : Finset ℕ) (a : ℕ → ℝ)
    (G : Finset (Plane × ℕ)) (hP : P.Nonempty) (hB : B.Nonempty)
    (hPb : ∀ x ∈ P, |x 0| ≤ 1 / 2 ∧ |x 1| ≤ 1 / 2)
    (hPs : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y)
    (hPn : Nonconcentrated ρ d C P)
    (ha : ∀ b ∈ B, |a b| ≤ 1 / 2)
    (has : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → ρ ≤ |a b - a c|)
    (hBn : ∀ t r : ℝ, ρ ≤ r → r ≤ 1 →
      ((B.filter (fun b => |a b - t| ≤ r)).card : ℝ) ≤ C * r ^ s * B.card)
    (hdens : q * (P.card : ℝ) * B.card ≤
      ((G.filter (fun p => p.1 ∈ P ∧ p.2 ∈ B)).card : ℝ))
    (hproj : ∀ b ∈ B,
      (((P.filter (fun x => (x, b) ∈ G)).image (projBin ρ (a b))).card : ℝ) ≤ M) :
    q / 2 * L ≤ M := by
  classical
  have hedges : q * (P.card : ℝ) * B.card ≤
      ∑ x ∈ P, ((B.filter (fun b => (x, b) ∈ G)).card : ℝ) := by
    have he := Submission.Obl.br3_weighted_projection_of_ren_wang.sum_card_neighbors_eq P B G
    have he' : (∑ x ∈ P, ((B.filter (fun b => (x, b) ∈ G)).card : ℝ)) =
        ((G.filter (fun p => p.1 ∈ P ∧ p.2 ∈ B)).card : ℝ) := by exact_mod_cast he
    rwa [he']
  obtain ⟨Q, m, F, hQP, hQ, hQcard, hmB, hF⟩ :=
    Submission.Obl.br3_weighted_projection_of_ren_wang.prune_to_common_degree
      P B (fun x b => (x, b) ∈ G) hq hP hB hedges
  have hBpos : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  have hmpos : 0 < m := by
    have hh : (0 : ℝ) < m := (mul_pos (half_pos hq) hBpos).trans_le hmB
    exact_mod_cast hh
  have transfer (N N' : ℝ) (hN' : 0 ≤ N') (hN : q / 2 * N ≤ N') :
      C * N ≤ ρ ^ (-η) * N' := by
    have hdiv : N ≤ N' / (q / 2) :=
      (le_div_iff₀ (half_pos hq)).mpr (by nlinarith)
    calc
      C * N ≤ C * (N' / (q / 2)) := mul_le_mul_of_nonneg_left hdiv hC
      _ = (2 * C / q) * N' := by ring
      _ ≤ ρ ^ (-η) * N' := mul_le_mul_of_nonneg_right hloss hN'
  have hQn : Nonconcentrated ρ d (ρ ^ (-η)) Q :=
    nonconcentrated_subset_card hPn hρ hQP
      (transfer P.card Q.card (Nat.cast_nonneg _) hQcard)
  have hFsub : ∀ x ∈ Q, F x ⊆ B :=
    fun x hx => (hF x hx).1.trans (Finset.filter_subset _ _)
  have hFn : ∀ x ∈ Q, ∀ t r : ℝ, ρ ≤ r → r ≤ 1 →
      (((F x).filter (fun b => |a b - t| ≤ r)).card : ℝ) ≤
        ρ ^ (-η) * r ^ s * m := by
    intro x hx t r hr hr1
    have hsize : C * B.card ≤ ρ ^ (-η) * m :=
      transfer B.card m (Nat.cast_nonneg _) hmB
    calc
      (((F x).filter (fun b => |a b - t| ≤ r)).card : ℝ) ≤
          (B.filter (fun b => |a b - t| ≤ r)).card := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (hFsub x hx))
      _ ≤ C * r ^ s * B.card := hBn t r hr hr1
      _ = r ^ s * (C * B.card) := by ring
      _ ≤ r ^ s * (ρ ^ (-η) * m) :=
        mul_le_mul_of_nonneg_left hsize (Real.rpow_nonneg (hρ.trans_le hr).le _)
      _ = ρ ^ (-η) * r ^ s * m := by ring
  have hmain := graph_projection_of_scaleEstimate hG hρ hρ4 Q B a F m hmpos hQ
    (fun x hx => hPb x (hQP hx))
    (fun x hx y hy hxy => hPs x (hQP hx) y (hQP hy) hxy)
    hQn ha has (fun x hx => ⟨hFsub x hx, (hF x hx).2⟩) hFn
  have hsum : (∑ b ∈ B,
      (((Q.filter (fun x => b ∈ F x)).image (projBin ρ (a b))).card : ℝ)) ≤
      (B.card : ℝ) * M := by
    calc
      _ ≤ ∑ _b ∈ B, M := by
        apply Finset.sum_le_sum
        intro b hb
        refine le_trans ?_ (hproj b hb)
        apply Nat.cast_le.mpr
        apply Finset.card_le_card
        apply Finset.image_subset_image
        intro x hx
        obtain ⟨hxQ, hbx⟩ := Finset.mem_filter.mp hx
        have hxG := (Finset.mem_filter.mp ((hF x hxQ).1 hbx)).2
        exact Finset.mem_filter.mpr ⟨hQP hxQ, hxG⟩
      _ = _ := by simp
  have hmul := mul_le_mul_of_nonneg_left hmB hL
  have hfinal : (q / 2 * L) * (B.card : ℝ) ≤ M * (B.card : ℝ) := by
    nlinarith [hmain.trans hsum]
  exact le_of_mul_le_mul_right hfinal hBpos

/-- Projection bounds for separated dense graphs, with any prescribed
positive output loss. The input incidence exponent is used only at `(s,d)`. -/
def GraphProjectionBound (s d b : ℝ) : Prop := by
  classical
  exact ∀ α : ℝ, 0 < α → ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < D →
    ∀ (P : Finset Plane) (B : Finset ℕ) (a : ℕ → ℝ)
      (G : Finset (Plane × ℕ)) (M : ℝ), P.Nonempty → B.Nonempty →
      (∀ x ∈ P, |x 0| ≤ 1 / 2 ∧ |x 1| ≤ 1 / 2) →
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) →
      Nonconcentrated ρ d (ρ ^ (-ε)) P →
      (∀ k ∈ B, |a k| ≤ 1 / 2) →
      (∀ k ∈ B, ∀ j ∈ B, k ≠ j → ρ ≤ |a k - a j|) →
      (∀ t r : ℝ, ρ ≤ r → r ≤ 1 →
        ((B.filter (fun k => |a k - t| ≤ r)).card : ℝ) ≤
          ρ ^ (-ε) * r ^ s * B.card) →
      ρ ^ ε * (P.card : ℝ) * B.card ≤
        ((G.filter (fun p => p.1 ∈ P ∧ p.2 ∈ B)).card : ℝ) →
      (∀ k ∈ B,
        (((P.filter (fun x => (x, k) ∈ G)).image (projBin ρ (a k))).card : ℝ) ≤ M) →
      ρ ^ (-b + α) ≤ M

/-- Every incidence exponent is also a dense-graph projection exponent. -/
theorem IncidenceBound.graph_projection {s d b : ℝ} (h : IncidenceBound s d b) :
    GraphProjectionBound s d b := by
  classical
  intro α hα
  obtain ⟨η, D, c, hη, hD, hc, hest⟩ := h (α / 2) (half_pos hα)
  let ε := min (η / 4) (α / 4)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεη : ε ≤ η / 4 := min_le_left _ _
  have hεα : ε ≤ α / 4 := min_le_right _ _
  obtain ⟨Da, hDa, hA⟩ :=
    Submission.Obl.br3_weighted_projection_of_ren_wang.eventually_le_rpow_neg
      (K := 2) (half_pos hη)
  obtain ⟨Db, hDb, hB⟩ :=
    Submission.Obl.br3_weighted_projection_of_ren_wang.eventually_rpow_le
      (by positivity : 0 < α / 4) (half_pos hc)
  refine ⟨ε, min D (min Da (min Db (1 / 4))), hε, by positivity, ?_⟩
  intro ρ hρ hρD P B a G M hP hBn hPb hPs hPn ha has hnc hdens hproj
  have hρD' : ρ < D := hρD.trans_le (min_le_left _ _)
  have hρDa : ρ < Da := hρD.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρDb : ρ < Db := hρD.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ4 : ρ ≤ 1 / 4 := (hρD.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))).le
  have hρ1 : ρ ≤ 1 := by linarith
  have hscale : ScaleEstimate ρ η s d (fun m => c * ρ ^ (-b + α / 2) * m) := by
    intro Q hQ hQb hQs hQn m T hm hT
    exact hest ρ hρ hρD' Q m T hm (Configuration.of_frozen hQ hQb hQs hQn hT)
  have hloss : 2 * ρ ^ (-ε) / ρ ^ ε ≤ ρ ^ (-η) := by
    have htwo := hA ρ hρ hρDa
    have hp : ρ ^ (-ε) / ρ ^ ε = ρ ^ (-2 * ε) := by
      rw [← Real.rpow_sub hρ]; congr 1; ring
    have hpow : ρ ^ (-2 * ε) ≤ ρ ^ (-(η / 2)) :=
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
    calc
      2 * ρ ^ (-ε) / ρ ^ ε = 2 * ρ ^ (-2 * ε) := by rw [mul_div_assoc, hp]
      _ ≤ ρ ^ (-(η / 2)) * ρ ^ (-(η / 2)) :=
        mul_le_mul htwo hpow (Real.rpow_nonneg hρ.le _) (Real.rpow_nonneg hρ.le _)
      _ = ρ ^ (-η) := by rw [← Real.rpow_add hρ]; congr 1; ring
  have hmain := dense_graph_projection_of_scaleEstimate hscale hρ hρ4
    (by positivity) (Real.rpow_nonneg hρ.le _) (Real.rpow_pos_of_pos hρ _) hloss
    P B a G hP hBn hPb hPs hPn ha has hnc hdens hproj
  have hsmall : ρ ^ (α / 2 - ε) ≤ c / 2 :=
    (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith : α / 4 ≤ α / 2 - ε)).trans
      (hB ρ hρ hρDb)
  have hcomp : ρ ^ (-b + α) ≤ ρ ^ ε / 2 * (c * ρ ^ (-b + α / 2)) := by
    have hfactor : ρ ^ (-b + α) =
        (ρ ^ ε * ρ ^ (-b + α / 2)) * ρ ^ (α / 2 - ε) := by
      rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]; congr 1; ring
    rw [hfactor]
    calc
      _ ≤ (ρ ^ ε * ρ ^ (-b + α / 2)) * (c / 2) :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = _ := by ring
  exact hcomp.trans hmain

end Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
