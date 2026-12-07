/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/RoundedConfig.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.DualTransport
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Duality
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.GraphPruning
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.CoarsePopulations

/-!
# The rounded graph as an original configuration

All normalization losses are explicit. The graph can first be pruned on the
original assigned incidences; its resulting line population bounds then pass
through `DualTransport`.
-/

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning
namespace Duality

open Finset
open scoped BigOperators
open Submission.Lib.BR3Incidence (residual)

noncomputable def roundedForward (δ : ℝ) (P : Finset Plane) (G : Plane → Finset Plane)
    (d : GridColor) (x : Plane) : Finset Plane := by
  classical
  exact (coloredReps (P.biUnion G) δ d).filter (fun l => (x, l) ∈ roundedEdges δ P G)

/-- Forward and reverse rows count the same selected rounded edges. -/
theorem roundedForward_mass (δ : ℝ) (P : Finset Plane) (G : Plane → Finset Plane)
    (c d : GridColor) :
    (∑ x ∈ coloredReps P δ c, (roundedForward δ P G d x).card) =
      ∑ l ∈ coloredReps (P.biUnion G) δ d, (roundedReverse δ P G c l).card := by
  classical
  calc
    _ = ∑ x ∈ coloredReps P δ c, ∑ l ∈ coloredReps (P.biUnion G) δ d,
        if (x, l) ∈ roundedEdges δ P G then (1 : ℕ) else 0 := by
      simp only [roundedForward, sum_boole, Nat.cast_id]
    _ = ∑ l ∈ coloredReps (P.biUnion G) δ d, ∑ x ∈ coloredReps P δ c,
        if (x, l) ∈ roundedEdges δ P G then (1 : ℕ) else 0 := sum_comm
    _ = _ := by simp only [roundedReverse, sum_boole, Nat.cast_id]

/-- Lift one rounded forward row to its actual original assigned rows. -/
theorem roundedForward_ball_le {δ : ℝ} (hδ : 0 < δ)
    (P : Finset Plane) (G : Plane → Finset Plane) (d : GridColor)
    (p z : Plane) (r : ℝ) :
    (((roundedForward δ P G d p).filter (fun l => dist l z ≤ r)).card : ℝ) ≤
      ∑ x ∈ P.filter (fun x => gridRep P δ x = p),
        (((G x).filter (fun l => dist l z ≤ r + 2 * δ)).card : ℝ) := by
  classical
  let S := (P.filter (fun x => gridRep P δ x = p)).sigma
    (fun x => (G x).filter (fun l => dist l z ≤ r + 2 * δ))
  have hsub : (roundedForward δ P G d p).filter (fun l => dist l z ≤ r) ⊆
      S.image (fun e => gridRep (P.biUnion G) δ e.2) := by
    intro l hl
    obtain ⟨hlR, hlB⟩ := mem_filter.mp hl
    obtain ⟨_, he⟩ := mem_filter.mp hlR
    obtain ⟨e, heS, heq⟩ := mem_image.mp he
    obtain ⟨hx, hv⟩ := mem_sigma.mp heS
    have hxp : gridRep P δ e.1 = p := congrArg Prod.fst heq
    have hlp : gridRep (P.biUnion G) δ e.2 = l := congrArg Prod.snd heq
    refine mem_image.mpr ⟨e, mem_sigma.mpr ⟨mem_filter.mpr ⟨hx, hxp⟩,
      mem_filter.mpr ⟨hv, ?_⟩⟩, hlp⟩
    have hd := dist_gridRep hδ (mem_biUnion.mpr ⟨_, hx, hv⟩)
    rw [hlp] at hd
    have ht := dist_triangle e.2 l z
    linarith
  calc
    _ ≤ ((S.image (fun e => gridRep (P.biUnion G) δ e.2)).card : ℝ) :=
      Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ (S.card : ℝ) := Nat.cast_le.mpr card_image_le
    _ = _ := by rw [card_sigma, Nat.cast_sum]

/-- The same lift without a ball restriction. -/
theorem roundedForward_card_le (δ : ℝ) (P : Finset Plane)
    (G : Plane → Finset Plane) (d : GridColor) (p : Plane) :
    ((roundedForward δ P G d p).card : ℝ) ≤
      ∑ x ∈ P.filter (fun x => gridRep P δ x = p), ((G x).card : ℝ) := by
  classical
  let S := (P.filter (fun x => gridRep P δ x = p)).sigma G
  have hsub : roundedForward δ P G d p ⊆
      S.image (fun e => gridRep (P.biUnion G) δ e.2) := by
    intro l hl
    obtain ⟨_, he⟩ := mem_filter.mp hl
    obtain ⟨e, heS, heq⟩ := mem_image.mp he
    obtain ⟨hx, hv⟩ := mem_sigma.mp heS
    exact mem_image.mpr ⟨e, mem_sigma.mpr
      ⟨mem_filter.mpr ⟨hx, congrArg Prod.fst heq⟩, hv⟩, congrArg Prod.snd heq⟩
  calc
    _ ≤ ((S.image (fun e => gridRep (P.biUnion G) δ e.2)).card : ℝ) :=
      Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ (S.card : ℝ) := Nat.cast_le.mpr card_image_le
    _ = _ := by rw [card_sigma, Nat.cast_sum]

/-- A rounded forward row merges at most 400 original separated points. -/
theorem roundedForward_card_cap {δ : ℝ} {m : ℕ} (hδ : 0 < δ)
    (P : Finset Plane) (G : Plane → Finset Plane)
    (hPsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ dist x y)
    (hG : ∀ x ∈ P, (G x).card ≤ m) (d : GridColor) (p : Plane) :
    ((roundedForward δ P G d p).card : ℝ) ≤ 400 * m := by
  classical
  calc
    _ ≤ ∑ x ∈ P.filter (fun x => gridRep P δ x = p), ((G x).card : ℝ) :=
      roundedForward_card_le δ P G d p
    _ ≤ ∑ _x ∈ P.filter (fun x => gridRep P δ x = p), (m : ℝ) :=
      sum_le_sum (fun x hx => Nat.cast_le.mpr (hG x (mem_filter.mp hx).1))
    _ = ((P.filter (fun x => gridRep P δ x = p)).card : ℝ) * m := by simp
    _ ≤ 400 * m := mul_le_mul_of_nonneg_right
      (gridRep_fibre_card_le hδ P P (fun _ hx => hx) hPsep p) (Nat.cast_nonneg _)

/-- Original upper ball populations bound every rounded forward row.
The larger radius costs only the displayed factor `3^s`. -/
theorem roundedForward_frostman {δ A s : ℝ} {m : ℕ} (hδ : 0 < δ)
    (hA : 0 ≤ A) (hs : 0 ≤ s) (P : Finset Plane) (G : Plane → Finset Plane)
    (hPsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ dist x y)
    (hGnc : ∀ x ∈ P, ∀ (z : Plane) (r : ℝ), δ ≤ r →
      (((G x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ A * r ^ s * m)
    (d : GridColor) (p z : Plane) (r : ℝ) (hr : δ ≤ r) :
    (((roundedForward δ P G d p).filter (fun l => dist l z ≤ r)).card : ℝ) ≤
      400 * A * (3 : ℝ) ^ s * r ^ s * m := by
  classical
  have hr0 : 0 < r := hδ.trans_le hr
  have hpow : (r + 2 * δ) ^ s ≤ (3 : ℝ) ^ s * r ^ s := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hr0.le]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hs
  calc
    _ ≤ ∑ x ∈ P.filter (fun x => gridRep P δ x = p),
        (((G x).filter (fun l => dist l z ≤ r + 2 * δ)).card : ℝ) :=
      roundedForward_ball_le hδ P G d p z r
    _ ≤ ∑ _x ∈ P.filter (fun x => gridRep P δ x = p), A * (r + 2 * δ) ^ s * m :=
      sum_le_sum (fun x hx => hGnc x (mem_filter.mp hx).1 z _ (by linarith))
    _ = ((P.filter (fun x => gridRep P δ x = p)).card : ℝ) *
        (A * (r + 2 * δ) ^ s * m) := by simp
    _ ≤ 400 * (A * ((3 : ℝ) ^ s * r ^ s) * m) :=
      mul_le_mul (gridRep_fibre_card_le hδ P P (fun _ hx => hx) hPsep p)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hA) (Nat.cast_nonneg _))
        (by positivity) (by norm_num)
    _ = _ := by ring

/-- A positive part of the original assigned mass gives an actual rounded
configuration. Exact degree is restored by thinning, and both Frostman costs
are charged explicitly. -/
theorem cfg_of_rounded_mass {δ A s d ηc q B : ℝ} {m : ℕ}
    (hδ : 0 < δ) (hA : 0 ≤ A) (hs : 0 ≤ s) (hq : 0 < q) (hB : 0 < B)
    (P : Finset Plane) (G : Plane → Finset Plane) (hP : P.Nonempty) (hm : 0 < m)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hPsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ dist x y)
    (hPnc : ∀ (z : Plane) (r : ℝ), δ ≤ r →
      ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ A * r ^ d * P.card)
    (hGcap : ∀ x ∈ P, (G x).card ≤ m)
    (hGbox : ∀ x ∈ P, ∀ l ∈ G x, |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    (hGnc : ∀ x ∈ P, ∀ (z : Plane) (r : ℝ), δ ≤ r →
      (((G x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ A * r ^ s * m)
    (hinc : ∀ x ∈ P, ∀ l ∈ G x, |residual x l| ≤ δ)
    (c e : GridColor)
    (hmass : q * P.card * m ≤ B *
      ∑ x ∈ coloredReps P δ c, ((roundedForward δ P G e x).card : ℝ))
    (hpointbudget : (800 * B / q) * A ≤ (5 * δ) ^ (-ηc))
    (hfibrebudget : (800 * B / q) * A * (3 : ℝ) ^ s ≤ (5 * δ) ^ (-ηc)) :
    ∃ (S : Finset Plane) (m' : ℕ) (W : Plane → Finset Plane),
      S ⊆ coloredReps P δ c ∧
      (q / (800 * B)) * P.card ≤ (S.card : ℝ) ∧
      (q / (2 * B)) * m ≤ (m' : ℝ) ∧
      Cfg (5 * δ) ηc s d S m' W ∧
      (∀ x ∈ S, W x ⊆ roundedForward δ P G e x) ∧
      S.biUnion W ⊆ P.biUnion G := by
  classical
  let R := coloredReps P δ c
  let V := roundedForward δ P G e
  let f : Plane → ℝ := fun x => if x ∈ R then ((V x).card : ℝ) else 0
  have hRP : R ⊆ P := (filter_subset _ _).trans (gridReps_subset P δ)
  have hsum : (∑ x ∈ P, f x) = ∑ x ∈ R, ((V x).card : ℝ) := by
    calc
      _ = ∑ x ∈ R, f x := (sum_subset hRP (fun x _ hx => by simp [f, hx])).symm
      _ = _ := sum_congr rfl (fun x hx => by simp only [f, ite_eq_left hx])
  have hcap : ∀ x ∈ P, f x ≤ 400 * m := by
    intro x hx
    by_cases hxR : x ∈ R
    · simp only [f, ite_eq_left hxR]
      exact roundedForward_card_cap hδ P G hPsep hGcap e x
    · simp only [f, ite_eq_right hxR]
      positivity
  have hmass' : (q / (400 * B)) * P.card * (400 * m) ≤ ∑ x ∈ P, f x := by
    rw [hsum]
    calc
      _ = q * P.card * m / B := by field_simp
      _ ≤ _ := (div_le_iff₀ hB).mpr (by simpa only [mul_comm] using hmass)
  obtain ⟨S, hSP, hSne, hsize, hdeg⟩ := exists_many_large_rows P f hP
    (by positivity : 0 < q / (400 * B)) (by positivity : 0 < (400 : ℝ) * m) hcap hmass'
  have hSR : S ⊆ R := by
    intro x hx
    by_contra hxR
    have h := hdeg x hx
    simp only [f, ite_eq_right hxR] at h
    have : 0 < q / (400 * B) / 2 * (400 * (m : ℝ)) := by positivity
    linarith
  have hsize' : (q / (800 * B)) * P.card ≤ (S.card : ℝ) := by
    convert hsize using 1; ring
  have hdeg' : ∀ x ∈ S, q / (2 * B) * m ≤ ((V x).card : ℝ) := by
    intro x hx
    have h := hdeg x hx
    simp only [f, ite_eq_left (hSR hx)] at h
    convert h using 1; ring
  let m' := ⌈q / (2 * B) * (m : ℝ)⌉₊
  have hm' : 0 < m' := Nat.ceil_pos.mpr (by positivity)
  have hmlow : q / (2 * B) * m ≤ (m' : ℝ) := Nat.le_ceil _
  have hdegNat : ∀ x ∈ S, m' ≤ (V x).card := fun x hx => Nat.ceil_le.mpr (hdeg' x hx)
  obtain ⟨W, hW⟩ := exists_common_subfibres S V m' hdegNat
  have hPret : (P.card : ℝ) ≤ (800 * B / q) * S.card := by
    calc
      _ = (800 * B / q) * ((q / (800 * B)) * P.card) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hsize' (by positivity)
  have hmret : (400 : ℝ) * m ≤ (800 * B / q) * m' := by
    calc
      _ = (800 * B / q) * (q / (2 * B) * m) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmlow (by positivity)
  have hWline : ∀ x ∈ S, W x ⊆ coloredReps (P.biUnion G) δ e :=
    fun x hx => (hW x hx).1.trans (filter_subset _ _)
  refine ⟨S, m', W, hSR, hsize', hmlow, ?_, fun x hx => (hW x hx).1, ?_⟩
  · refine ⟨hSne, fun x hx => hPbox x (hSP hx), ?_, ?_, hm', ?_⟩
    · intro x hx y hy hne
      exact gridReps_color_separated hδ c x (hSR hx) y (hSR hy) hne
    · intro z r hr hr1
      have hrδ : δ ≤ r := by linarith
      have hr0 : 0 < r := hδ.trans_le hrδ
      calc
        _ ≤ ((P.filter (fun x => dist x z ≤ r)).card : ℝ) :=
          Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hSP))
        _ ≤ A * r ^ d * P.card := hPnc z r hrδ
        _ ≤ A * r ^ d * ((800 * B / q) * S.card) :=
          mul_le_mul_of_nonneg_left hPret (by positivity)
        _ = ((800 * B / q) * A) * r ^ d * S.card := by ring
        _ ≤ _ := by gcongr
    · intro x hx
      refine ⟨(hW x hx).2, ?_, ?_, ?_, ?_⟩
      · intro l hl
        obtain ⟨y, hy, hl⟩ := mem_biUnion.mp
          ((gridReps_subset (P.biUnion G) δ) (mem_filter.mp (hWline x hx hl)).1)
        exact hGbox y hy l hl
      · intro l hl l' hl' hne
        exact gridReps_color_separated hδ e l (hWline x hx hl) l' (hWline x hx hl') hne
      · intro z r hr hr1
        rw [(hW x hx).2]
        have hrδ : δ ≤ r := by linarith
        have hr0 : 0 < r := hδ.trans_le hrδ
        calc
          _ ≤ (((V x).filter (fun l => dist l z ≤ r)).card : ℝ) :=
            Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (hW x hx).1))
          _ ≤ 400 * A * (3 : ℝ) ^ s * r ^ s * m :=
            roundedForward_frostman hδ hA hs P G hPsep hGnc e x z r hrδ
          _ = (A * (3 : ℝ) ^ s * r ^ s) * (400 * m) := by ring
          _ ≤ (A * (3 : ℝ) ^ s * r ^ s) * ((800 * B / q) * m') :=
            mul_le_mul_of_nonneg_left hmret (by positivity)
          _ = ((800 * B / q) * A * (3 : ℝ) ^ s) * r ^ s * m' := by ring
          _ ≤ _ := by gcongr
      · intro l hl
        exact roundedEdges_incident hδ P G hPbox hGbox hinc
          (mem_filter.mp ((hW x hx).1 hl)).2
  · intro l hl
    obtain ⟨x, hx, hl⟩ := mem_biUnion.mp hl
    exact (gridReps_subset (P.biUnion G) δ) (mem_filter.mp (hWline x hx hl)).1

/-- Any retained positive fraction of an original configuration can be rounded
to a configuration at five times the precision. No uniformity of the retained
rows, or global line separation, is needed. -/
theorem cfg_of_retained_graph {δ η ηc s d q : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hη : 0 ≤ η) (hs : 0 ≤ s) (hd : 0 ≤ d) (hq : 0 < q)
    (P : Finset Plane) (m : ℕ) (T G : Plane → Finset Plane)
    (hcfg : Cfg δ η s d P m T) (hGT : ∀ x ∈ P, G x ⊆ T x)
    (hretain : q * P.card * m ≤ ∑ x ∈ P, ((G x).card : ℝ))
    (hbudget : (524288000000 / q) * δ ^ (-η) * (3 : ℝ) ^ s ≤ (5 * δ) ^ (-ηc)) :
    ∃ (c e : GridColor) (S : Finset Plane) (m' : ℕ) (W : Plane → Finset Plane),
      S ⊆ coloredReps P δ c ∧
      (q / 524288000000) * P.card ≤ (S.card : ℝ) ∧
      (q / 1310720000) * m ≤ (m' : ℝ) ∧
      Cfg (5 * δ) ηc s d S m' W ∧
      (∀ x ∈ S, W x ⊆ roundedForward δ P G e x) ∧
      S.biUnion W ⊆ P.biUnion G := by
  classical
  obtain ⟨hne, hbox, hsep, hPnc, hm, hT⟩ := hcfg
  have hA : 1 ≤ δ ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have hGcap : ∀ x ∈ P, (G x).card ≤ m := fun x hx =>
    (card_le_card (hGT x hx)).trans_eq (hT x hx).1
  have hGsep : ∀ x ∈ P, ∀ l ∈ G x, ∀ l' ∈ G x, l ≠ l' → δ ≤ dist l l' :=
    fun x hx l hl l' hl' hne => (hT x hx).2.2.1 l (hGT x hx hl) l' (hGT x hx hl') hne
  obtain ⟨c, e, hround⟩ := exists_roundedReverse_mass hδ P G hsep hGsep
  have hmass : q * P.card * m ≤ (655360000 : ℝ) *
      ∑ x ∈ coloredReps P δ c, ((roundedForward δ P G e x).card : ℝ) := by
    calc
      _ ≤ ∑ x ∈ P, ((G x).card : ℝ) := hretain
      _ ≤ 655360000 * ∑ l ∈ coloredReps (P.biUnion G) δ e,
          ((roundedReverse δ P G c l).card : ℝ) := hround
      _ = _ := by rw [← Nat.cast_sum, ← roundedForward_mass, Nat.cast_sum]
  have hpointbudget : (800 * (655360000 : ℝ) / q) * δ ^ (-η) ≤ (5 * δ) ^ (-ηc) := by
    have hthree : 1 ≤ (3 : ℝ) ^ s := Real.one_le_rpow (by norm_num) hs
    calc
      _ ≤ (800 * (655360000 : ℝ) / q) * δ ^ (-η) * (3 : ℝ) ^ s :=
        le_mul_of_one_le_right (by positivity) hthree
      _ ≤ _ := by norm_num at *; exact hbudget
  obtain ⟨S, m', W, hS, hSc, hm', hcfg', hW, hWU⟩ :=
    cfg_of_rounded_mass hδ (by positivity : 0 ≤ δ ^ (-η)) hs hq
      (by norm_num : (0 : ℝ) < 655360000) P G hne hm hbox hsep
      (count_frostman_all_radii P hA hd hPnc) hGcap
      (fun x hx l hl => (hT x hx).2.1 l (hGT x hx hl))
      (by
        intro x hx z r hr
        calc
          _ ≤ (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) :=
            Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (hGT x hx)))
          _ ≤ δ ^ (-η) * r ^ s * (T x).card :=
            count_frostman_all_radii (T x) hA hs (hT x hx).2.2.2.1 z r hr
          _ = _ := by rw [(hT x hx).1])
      (fun x hx l hl => (hT x hx).2.2.2.2 l (hGT x hx hl)) c e hmass hpointbudget
      (by norm_num at *; exact hbudget)
  refine ⟨c, e, S, m', W, hS, ?_, ?_, hcfg', hW, hWU⟩
  · norm_num at hSc ⊢; exact hSc
  · norm_num at hm' ⊢; exact hm'

end Duality
end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
