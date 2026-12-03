-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part2.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part1

/-! Furstenberg bush estimate: dependency-ordered adaptation of accepted LOT code.
Each declaration keeps its exact returned provenance. The namespaces are owned
by this obligation. Simp registrations are local; decidability helpers are
transparent abbreviations. -/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

noncomputable section WZAdaptation
attribute [local simp] Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count.rot_one Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count.rot_zero
-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.low_range_core, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/LowRange.lean:47-338, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

set_option maxHeartbeats 1000000 in
theorem low_range_core {r σ ρ₀ lam KT F Nb : ℝ}
    (hr : 0 < r) (hσ : 0 ≤ σ) (hρ₀r : r ≤ ρ₀) (hρ₀1 : ρ₀ ≤ 1) (hlam : 33 * r / ρ₀ ≤ lam)
    (hKT : 0 < KT) (hF : 0 < F) (hNb : 0 < Nb)
    (hfar : 2 * KT * (ρ₀ / r) ^ σ ≤ Nb / 2)
    (P : Set E2) (D : Set (E2 × E2)) (hPfin : P.Finite) (hPne : P.Nonempty) (hDfin : D.Finite)
    (hP4 : ∀ p ∈ P, ‖p‖ ≤ 4)
    (hPfr : ∀ (x : E2) (ρ : ℝ), r ≤ ρ →
      ((P ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ F * ρ * P.ncard)
    (hDmem : ∀ q ∈ D, q.1 ∈ P ∧ ‖q.2‖ = 1)
    (hbush : ∀ p ∈ P, Nb ≤ ({e | (p, e) ∈ D}.ncard : ℝ))
    (hKTb : ∀ p ∈ P, ∀ u : E2, ‖u‖ = 1 → ∀ ρ : ℝ, r ≤ ρ →
      ({e | (p, e) ∈ D ∧ dist e u ≤ ρ}.ncard : ℝ) ≤ KT * (ρ / r) ^ σ) :
    ∃ J ⊆ D, (∀ q ∈ J, ∀ q' ∈ J, q ≠ q' → StripSep r q q') ∧
      Nb ^ 2 / (8 * KT ^ 2 * F * lam) ≤ (J.ncard : ℝ) ^ 2 := by
  have hρ₀ : 0 < ρ₀ := lt_of_lt_of_le hr hρ₀r
  have hlam33 : 33 * r ≤ lam := by
    have : 33 * r ≤ 33 * r / ρ₀ := by rw [le_div_iff₀ hρ₀]; nlinarith
    linarith
  have hlam0 : 0 < lam := by linarith
  have hKTr : ∀ p ∈ P, ∀ u : E2, ‖u‖ = 1 →
      ({e | (p, e) ∈ D ∧ dist e u ≤ r}.ncard : ℝ) ≤ KT := by
    intro p hp u hu
    have := hKTb p hp u hu r le_rfl
    rwa [div_self hr.ne', Real.one_rpow, mul_one] at this
  have hfibfin : ∀ p : E2, ({e | (p, e) ∈ D} : Set E2).Finite := by
    intro p
    have : ({e | (p, e) ∈ D} : Set E2) = Prod.snd '' (D ∩ {q | q.1 = p}) := by
      ext e; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_inter_iff]
      constructor
      · intro h; exact ⟨(p, e), ⟨h, rfl⟩, rfl⟩
      · rintro ⟨q, ⟨hq, hq1⟩, rfl⟩; rw [← hq1]; exact hq
    rw [this]; exact (hDfin.subset Set.inter_subset_left).image _
  -- Step 1: a maximal separated family
  obtain ⟨J₁f, hJ₁D, hJ₁pair, hJ₁max⟩ := exists_maximal_pairwise hDfin.toFinset (StripSep r)
  have hJ₁D' : (J₁f : Set (E2 × E2)) ⊆ D := fun q hq => by
    simpa using hJ₁D (Finset.mem_coe.mp hq)
  -- Step 2: the neighbourhoods of the members of J₁ cover D
  set Dj : E2 × E2 → Set (E2 × E2) :=
    fun j => {q | q ∈ D ∧ (q = j ∨ ¬ StripSep r q j ∨ ¬ StripSep r j q)} with hDjdef
  have hcover : D ⊆ ⋃ j ∈ J₁f, Dj j := by
    intro q hq
    simp only [Set.mem_iUnion]
    by_cases hqJ : q ∈ J₁f
    · exact ⟨q, hqJ, hq, Or.inl rfl⟩
    · obtain ⟨j, hj, hR⟩ := hJ₁max q (by simpa using hq) hqJ
      exact ⟨j, hj, hq, Or.inr hR⟩
  have hDle : (D.ncard : ℝ) ≤ ∑ j ∈ J₁f, ((Dj j).ncard : ℝ) := by
    have hUfin : (⋃ j ∈ J₁f, Dj j).Finite :=
      Set.Finite.biUnion (Finset.finite_toSet _) (fun j _ => hDfin.subset (fun q hq => hq.1))
    calc (D.ncard : ℝ) ≤ ((⋃ j ∈ J₁f, Dj j).ncard : ℝ) := by
          exact_mod_cast Set.ncard_le_ncard hcover hUfin
      _ ≤ ∑ j ∈ J₁f, ((Dj j).ncard : ℝ) := ncard_biUnion_finset_le J₁f Dj
  -- Step 3: D is large
  have hDbig : (P.ncard : ℝ) * Nb ≤ D.ncard := by
    rw [ncard_eq_sum_fibers hPfin hDfin (fun q hq => (hDmem q hq).1),
      Set.ncard_eq_toFinset_card P hPfin]
    have h1 : ∑ p ∈ hPfin.toFinset, Nb ≤ ∑ p ∈ hPfin.toFinset, ({b' | (p, b') ∈ D}.ncard : ℝ) :=
      Finset.sum_le_sum (fun p hp => hbush p (by simpa using hp))
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  have hPpos : (0 : ℝ) < P.ncard := by
    exact_mod_cast (Set.ncard_pos hPfin).mpr hPne
  have hDpos : (0 : ℝ) < D.ncard := lt_of_lt_of_le (by positivity) hDbig
  have hJ₁ne : J₁f.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [h0, Finset.sum_empty] at hDle
    linarith
  -- Step 4: pigeonhole
  obtain ⟨j₀, hj₀J, hj₀big⟩ : ∃ j₀ ∈ J₁f, (D.ncard : ℝ) ≤ J₁f.card * ((Dj j₀).ncard : ℝ) := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ j ∈ J₁f, (J₁f.card : ℝ) * ((Dj j).ncard : ℝ) < ∑ j ∈ J₁f, (D.ncard : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hJ₁ne (fun j hj => hcon j hj)
    rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (J₁f.card : ℝ) * D.ncard ≤ J₁f.card * ∑ j ∈ J₁f, ((Dj j).ncard : ℝ) :=
      mul_le_mul_of_nonneg_left hDle (Nat.cast_nonneg _)
    linarith
  have hj₀D : j₀ ∈ D := hJ₁D' (Finset.mem_coe.mpr hj₀J)
  have hj₀4 : ‖j₀.1‖ ≤ 4 := hP4 _ (hDmem j₀ hj₀D).1
  have hj₀u : ‖j₀.2‖ = 1 := (hDmem j₀ hj₀D).2
  have hmj₀u : ‖-j₀.2‖ = 1 := by rw [norm_neg, hj₀u]
  -- Step 5: geometry of the neighbourhood of j₀
  have hnear : ∀ q ∈ Dj j₀, |inner ℝ (q.1 - j₀.1) j₀.2| < 9 * r ∧
      (dist q.2 j₀.2 < r ∨ dist q.2 (-j₀.2) < r) := by
    intro q hq
    exact near_of_not_stripSep (hP4 _ (hDmem q hq.1).1) hj₀4 hq.2 hr
  -- Step 6: the points near the line of j₀
  set P₀ : Set E2 := Prod.fst '' Dj j₀ with hP₀def
  have hDjfin : (Dj j₀).Finite := hDfin.subset (fun q hq => hq.1)
  have hP₀fin : P₀.Finite := hDjfin.image _
  have hP₀P : P₀ ⊆ P := by
    rintro p ⟨q, hq, rfl⟩; exact (hDmem q hq.1).1
  have hP₀line : ∀ p ∈ P₀, |inner ℝ (p - j₀.1) j₀.2| < 9 * r := by
    rintro p ⟨q, hq, rfl⟩; exact (hnear q hq).1
  have hDjle : ((Dj j₀).ncard : ℝ) ≤ P₀.ncard * (2 * KT) := by
    rw [ncard_eq_sum_fibers hP₀fin hDjfin (fun q hq => ⟨q, hq, rfl⟩),
      Set.ncard_eq_toFinset_card P₀ hP₀fin]
    suffices h1 : ∑ p ∈ hP₀fin.toFinset, ({b' | (p, b') ∈ Dj j₀}.ncard : ℝ) ≤
        ∑ p ∈ hP₀fin.toFinset, (2 * KT) by
      rw [Finset.sum_const, nsmul_eq_mul] at h1; exact h1
    apply Finset.sum_le_sum
    intro p hp
    have hpP : p ∈ P := hP₀P (by simpa using hp)
    have hsub : {e | (p, e) ∈ Dj j₀} ⊆ {e | (p, e) ∈ D ∧ dist e j₀.2 ≤ r} ∪
        {e | (p, e) ∈ D ∧ dist e (-j₀.2) ≤ r} := by
      intro e he
      have h := (hnear (p, e) he).2
      rcases h with h | h
      · exact Or.inl ⟨he.1, h.le⟩
      · exact Or.inr ⟨he.1, h.le⟩
    have hfin : ({e | (p, e) ∈ D ∧ dist e j₀.2 ≤ r} ∪
        {e | (p, e) ∈ D ∧ dist e (-j₀.2) ≤ r}).Finite :=
      ((hfibfin p).subset (fun e he => he.1)).union ((hfibfin p).subset (fun e he => he.1))
    calc ((({e | (p, e) ∈ Dj j₀} : Set E2)).ncard : ℝ)
        ≤ (({e | (p, e) ∈ D ∧ dist e j₀.2 ≤ r} ∪ {e | (p, e) ∈ D ∧ dist e (-j₀.2) ≤ r}).ncard : ℝ) := by
          exact_mod_cast Set.ncard_le_ncard hsub hfin
      _ ≤ ({e | (p, e) ∈ D ∧ dist e j₀.2 ≤ r}.ncard : ℝ) +
            ({e | (p, e) ∈ D ∧ dist e (-j₀.2) ≤ r}.ncard : ℝ) := by
          exact_mod_cast Set.ncard_union_le _ _
      _ ≤ KT + KT := add_le_add (hKTr p hpP _ hj₀u) (hKTr p hpP _ hmj₀u)
      _ = 2 * KT := by ring
  -- Step 7: a maximal lam-separated set of points near the line of j₀
  obtain ⟨P₀'f, hP₀'P₀, hP₀'pair, hP₀'max⟩ :=
    exists_maximal_pairwise hP₀fin.toFinset (fun x y => lam ≤ dist x y)
  have hP₀'sub : ∀ p ∈ P₀'f, p ∈ P₀ := fun p hp => by simpa using hP₀'P₀ hp
  have hP₀cov : P₀ ⊆ ⋃ p' ∈ P₀'f, (P ∩ Metric.closedBall p' lam) := by
    intro p hp
    simp only [Set.mem_iUnion]
    by_cases hpJ : p ∈ P₀'f
    · exact ⟨p, hpJ, hP₀P hp, Metric.mem_closedBall_self hlam0.le⟩
    · obtain ⟨j, hj, hR⟩ := hP₀'max p (by simpa using hp) hpJ
      refine ⟨j, hj, hP₀P hp, ?_⟩
      rw [Metric.mem_closedBall]
      rcases hR with h | h
      · exact (not_le.mp h).le
      · rw [dist_comm]; exact (not_le.mp h).le
  have hP₀le : (P₀.ncard : ℝ) ≤ P₀'f.card * (F * lam * P.ncard) := by
    have hUfin : (⋃ p' ∈ P₀'f, (P ∩ Metric.closedBall p' lam)).Finite :=
      Set.Finite.biUnion (Finset.finite_toSet _) (fun p' _ => hPfin.subset Set.inter_subset_left)
    calc (P₀.ncard : ℝ) ≤ ((⋃ p' ∈ P₀'f, (P ∩ Metric.closedBall p' lam)).ncard : ℝ) := by
          exact_mod_cast Set.ncard_le_ncard hP₀cov hUfin
      _ ≤ ∑ p' ∈ P₀'f, ((P ∩ Metric.closedBall p' lam).ncard : ℝ) := ncard_biUnion_finset_le _ _
      _ ≤ ∑ p' ∈ P₀'f, (F * lam * P.ncard) :=
          Finset.sum_le_sum (fun p' _ => hPfr p' lam (by linarith))
      _ = P₀'f.card * (F * lam * P.ncard) := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Step 8: far, separated sub-bushes
  set far : E2 → Set E2 :=
    fun p => {e | (p, e) ∈ D ∧ ρ₀ ≤ dist e j₀.2 ∧ ρ₀ ≤ dist e (-j₀.2)} with hfardef
  have hB_ex : ∀ p : E2, ∃ B : Finset E2, (B : Set E2) ⊆ far p ∧
      (B : Set E2).Pairwise (NormSep r) ∧
      ∀ e ∈ far p, ∃ e' ∈ B, dist e e' < r ∨ dist e (-e') < r := by
    intro p
    exact exists_maximal_normSep (far p) (fun e he => (hDmem _ he.1).2) hr
  choose B hBfar hBsep hBcov using hB_ex
  have hfarbig : ∀ p ∈ P, Nb / 2 ≤ ((far p).ncard : ℝ) := by
    intro p hp
    set N1 : Set E2 := {e | (p, e) ∈ D ∧ dist e j₀.2 ≤ ρ₀}
    set N2 : Set E2 := {e | (p, e) ∈ D ∧ dist e (-j₀.2) ≤ ρ₀}
    have hsub : {e | (p, e) ∈ D} ⊆ far p ∪ (N1 ∪ N2) := by
      intro e he
      by_cases h1 : ρ₀ ≤ dist e j₀.2
      · by_cases h2 : ρ₀ ≤ dist e (-j₀.2)
        · exact Or.inl ⟨he, h1, h2⟩
        · exact Or.inr (Or.inr ⟨he, (not_le.mp h2).le⟩)
      · exact Or.inr (Or.inl ⟨he, (not_le.mp h1).le⟩)
    have hfin : (far p ∪ (N1 ∪ N2)).Finite :=
      (hfibfin p).subset (by rintro e (he | he | he); exacts [he.1, he.1, he.1])
    have h3 := Set.ncard_union_le (far p) (N1 ∪ N2)
    have h4 := Set.ncard_union_le N1 N2
    have h5 : ({e | (p, e) ∈ D}.ncard : ℝ) ≤ ((far p).ncard : ℝ) + N1.ncard + N2.ncard := by
      have := (Set.ncard_le_ncard hsub hfin).trans (h3.trans (Nat.add_le_add_left h4 _))
      have : (({e | (p, e) ∈ D}.ncard : ℕ) : ℝ) ≤ (((far p).ncard + (N1.ncard + N2.ncard) : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at this; linarith
    have h6 := hKTb p hp _ hj₀u ρ₀ hρ₀r
    have h7 := hKTb p hp _ hmj₀u ρ₀ hρ₀r
    have h1 := hbush p hp
    linarith
  have hBbig : ∀ p ∈ P, Nb / (4 * KT) ≤ ((B p).card : ℝ) := by
    intro p hp
    set Ns : E2 → Set E2 := fun s => {e | (p, e) ∈ D ∧ dist e s ≤ r} ∪ {e | (p, e) ∈ D ∧ dist e (-s) ≤ r}
    have hcov2 : far p ⊆ ⋃ s ∈ B p, Ns s := by
      intro e he
      obtain ⟨s, hs, hcl⟩ := hBcov p e he
      simp only [Set.mem_iUnion]
      refine ⟨s, hs, ?_⟩
      rcases hcl with h | h
      · exact Or.inl ⟨he.1, h.le⟩
      · exact Or.inr ⟨he.1, h.le⟩
    have hUfin : (⋃ s ∈ B p, Ns s).Finite :=
      Set.Finite.biUnion (Finset.finite_toSet _) (fun s _ =>
        ((hfibfin p).subset (fun e he => he.1)).union ((hfibfin p).subset (fun e he => he.1)))
    have h1 : ((far p).ncard : ℝ) ≤ ∑ s ∈ B p, ((Ns s).ncard : ℝ) :=
      (by exact_mod_cast Set.ncard_le_ncard hcov2 hUfin : ((far p).ncard : ℝ) ≤ _).trans
        (ncard_biUnion_finset_le _ _)
    have h2 : ∑ s ∈ B p, ((Ns s).ncard : ℝ) ≤ ∑ s ∈ B p, (2 * KT) := by
      apply Finset.sum_le_sum
      intro s hs
      have hsu : ‖s‖ = 1 := (hDmem _ (hBfar p hs).1).2
      have hmsu : ‖-s‖ = 1 := by rw [norm_neg, hsu]
      have h3 : ((Ns s).ncard : ℝ) ≤ ({e | (p, e) ∈ D ∧ dist e s ≤ r}.ncard : ℝ) +
          ({e | (p, e) ∈ D ∧ dist e (-s) ≤ r}.ncard : ℝ) := by
        exact_mod_cast Set.ncard_union_le _ _
      have := hKTr p hp s hsu
      have := hKTr p hp (-s) hmsu
      linarith
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have h4 := hfarbig p hp
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  -- Step 9: the separated family through the separated points
  set J' : Set (E2 × E2) := {q | q.1 ∈ P₀'f ∧ q.2 ∈ B q.1} with hJ'def
  have hJ'D : J' ⊆ D := by
    rintro ⟨p, e⟩ ⟨_, he⟩
    exact (hBfar p he).1
  have hJ'fin : J'.Finite := hDfin.subset hJ'D
  have hJ'card : (P₀'f.card : ℝ) * (Nb / (4 * KT)) ≤ J'.ncard := by
    have hGfin : (P₀'f : Set E2).Finite := Finset.finite_toSet _
    have hGeq : hGfin.toFinset = P₀'f := by ext p; simp
    rw [ncard_eq_sum_fibers hGfin hJ'fin (fun q hq => hq.1), hGeq]
    have hfib : ∀ p ∈ P₀'f, ({b' | (p, b') ∈ J'}.ncard : ℝ) = ((B p).card : ℝ) := by
      intro p hpP
      have : ({b' | (p, b') ∈ J'} : Set E2) = (B p : Set E2) := by
        ext e; simp [hJ'def, hpP]
      rw [this, Set.ncard_coe_finset]
    rw [Finset.sum_congr rfl hfib]
    have h1 : ∑ p ∈ P₀'f, Nb / (4 * KT) ≤ ∑ p ∈ P₀'f, ((B p).card : ℝ) :=
      Finset.sum_le_sum (fun p hp => hBbig p (hP₀P (hP₀'sub p hp)))
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  have hJ'sep : ∀ q ∈ J', ∀ q' ∈ J', q ≠ q' → StripSep r q q' := by
    rintro ⟨p, e⟩ ⟨hp, he⟩ ⟨p', e'⟩ ⟨hp', he'⟩ hne
    by_cases hpp : p = p'
    · subst hpp
      have hee : e ≠ e' := fun h => hne (by rw [h])
      exact Or.inl (hBsep p he he' hee)
    · right
      by_contra hcon
      have hoff := not_le.mp hcon
      have hfarp : e ∈ far p := hBfar p he
      have hlamp : lam ≤ dist p p' := hP₀'pair p hp p' hp' hpp
      have hl1 := hP₀line p (hP₀'sub p hp)
      have hl2 := hP₀line p' (hP₀'sub p' hp')
      have hv : |inner ℝ (p - p') j₀.2| < 18 * r := by
        have : inner ℝ (p - p') j₀.2 = inner ℝ (p - j₀.1) j₀.2 - inner ℝ (p' - j₀.1) j₀.2 := by
          rw [← inner_sub_left]; congr 1; abel
        rw [this]
        calc |inner ℝ (p - j₀.1) j₀.2 - inner ℝ (p' - j₀.1) j₀.2|
            ≤ |inner ℝ (p - j₀.1) j₀.2| + |inner ℝ (p' - j₀.1) j₀.2| := abs_sub _ _
          _ < 9 * r + 9 * r := add_lt_add hl1 hl2
          _ = 18 * r := by ring
      have heu : ‖e‖ = 1 := (hDmem _ hfarp.1).2
      have hlamv : lam ≤ ‖p - p'‖ := by rw [← dist_eq_norm]; exact hlamp
      have hsmall1 : (r / lam) ^ 2 ≤ 1 / 2 := by
        rw [div_pow, div_le_iff₀ (by positivity)]; nlinarith
      have hsmall2 : (18 * r / lam) ^ 2 ≤ 1 / 2 := by
        rw [div_pow, div_le_iff₀ (by positivity)]; nlinarith
      have hcl := normals_close_of_long_vector hlam0 heu hj₀u hlamv hoff hv hsmall1 hsmall2
      have hbound : 3 * ((r + 18 * r) / lam) ^ 2 ≤ ρ₀ ^ 2 := by
        have h1 : 33 * r / lam ≤ ρ₀ := by
          rw [div_le_iff₀ hlam0]
          have := hlam; rw [div_le_iff₀ hρ₀] at this; linarith
        have h2 : 0 ≤ 33 * r / lam := by positivity
        have h3 : 3 * ((r + 18 * r) / lam) ^ 2 ≤ (33 * r / lam) ^ 2 := by
          rw [div_pow, div_pow, ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)]
          nlinarith
        nlinarith
      rcases hcl with h | h
      · have : ‖e - j₀.2‖ < ρ₀ := by
          by_contra hc; have := not_lt.mp hc; nlinarith [norm_nonneg (e - j₀.2)]
        have := hfarp.2.1; rw [dist_eq_norm] at this; linarith
      · have : ‖e - -j₀.2‖ < ρ₀ := by
          by_contra hc; have := not_lt.mp hc; nlinarith [norm_nonneg (e - -j₀.2)]
        have := hfarp.2.2; rw [dist_eq_norm] at this; linarith
  -- Step 10: the two families together
  have hJ₁card : (J₁f.card : ℝ) = ((J₁f : Set (E2 × E2)).ncard : ℝ) := by
    rw [Set.ncard_coe_finset]
  have hprod : Nb ^ 2 / (8 * KT ^ 2 * F * lam) ≤ (J₁f.card : ℝ) * J'.ncard :=
    low_range_arith (Nat.cast_nonneg _) (Nat.cast_nonneg _) hPpos hNb hKT hF hlam0
      hDbig hj₀big hDjle hP₀le hJ'card
  by_cases hcmp : ((J'.ncard : ℕ) : ℝ) ≤ J₁f.card
  · refine ⟨J₁f, hJ₁D', fun q hq q' hq' hne => hJ₁pair q hq q' hq' hne, ?_⟩
    rw [← hJ₁card]
    calc Nb ^ 2 / (8 * KT ^ 2 * F * lam) ≤ (J₁f.card : ℝ) * J'.ncard := hprod
      _ ≤ (J₁f.card : ℝ) * J₁f.card := mul_le_mul_of_nonneg_left hcmp (Nat.cast_nonneg _)
      _ = (J₁f.card : ℝ) ^ 2 := by ring
  · refine ⟨J', hJ'D, hJ'sep, ?_⟩
    have hcmp' := (not_le.mp hcmp).le
    calc Nb ^ 2 / (8 * KT ^ 2 * F * lam) ≤ (J₁f.card : ℝ) * J'.ncard := hprod
      _ ≤ (J'.ncard : ℝ) * J'.ncard := mul_le_mul_of_nonneg_right hcmp' (Nat.cast_nonneg _)
      _ = (J'.ncard : ℝ) ^ 2 := by ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.rpow_quarter_256, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/LowRangeFinal.lean:19-21, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60). The only lemma it used from the
--     single-scale machinery there, `exists_rpow_le`, is replaced by the identical accepted
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma rpow_quarter_256 : (256 : ℝ) ^ (1 / 4 : ℝ) = 4 := by
  rw [show (256 : ℝ) = 4 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.furstenberg_low_range, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/LowRangeFinal.lean:23-115, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60). The only lemma it used from the
--     single-scale machinery there, `exists_rpow_le`, is replaced by the identical accepted
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem furstenberg_low_range : ∀ c : ℝ, 0 < c → ∃ ε₀ η r₀ : ℝ, 0 < ε₀ ∧ 0 < η ∧ 0 < r₀ ∧ ∀ r σ : ℝ, 0 < r → r ≤ r₀ → 1 / 4 ≤ σ → σ ≤ 1 / 2 - c → ∀ (P : Set (EuclideanSpace ℝ (Fin 2))) (D : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))), P.Finite → P.Nonempty → D.Finite → (∀ p ∈ P, ‖p‖ ≤ 4) → (∀ (x : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ), r ≤ ρ → ((P ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ r ^ (-η) * ρ * P.ncard) → (∀ q ∈ D, q.1 ∈ P ∧ ‖q.2‖ = 1) → (∀ p ∈ P, r ^ (η - σ) ≤ ({e | (p, e) ∈ D}.ncard : ℝ)) → (∀ p e e', (p, e) ∈ D → (p, e') ∈ D → e ≠ e' → r ≤ dist e e') → (∀ p ∈ P, ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 → ∀ ρ : ℝ, r ≤ ρ → ({e | (p, e) ∈ D ∧ dist e u ≤ ρ}.ncard : ℝ) ≤ r ^ (-η) * (ρ / r) ^ σ) → ∃ J ⊆ D, (∀ q ∈ J, ∀ q' ∈ J, q ≠ q' → (r ≤ dist q.2 q'.2 ∧ r ≤ dist q.2 (-q'.2)) ∨ r ≤ |inner ℝ (q.1 - q'.1) q.2|) ∧ r ^ (-(2 * σ) - ε₀) ≤ (J.ncard : ℝ) := by
  intro c hc
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min (c / 26) (1 / 104) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; exact lt_min (by positivity) (by norm_num)
  have hη104 : η ≤ 1 / 104 := by rw [hηdef]; exact min_le_right _ _
  obtain ⟨r₁, hr₁, hr₁spec⟩ := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity.exists_small_rpow
    (a := 1 - 8 * η) (B := 1 / 256) (by linarith) (by norm_num)
  obtain ⟨r₂, hr₂, hr₂spec⟩ := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity.exists_small_rpow
    (a := c / 2) (B := 1 / 67584) (by positivity) (by norm_num)
  refine ⟨c / 2, η, min (min r₁ r₂) 1, by positivity, hη, by positivity, ?_⟩
  intro r σ hr hrr₀ hσ1 hσ2 P D hPfin hPne hDfin hP4 hPfr hDmem hbush hsep hKT
  have hc4 : c ≤ 1 / 4 := by linarith
  have hηc : η = c / 26 := by rw [hηdef]; exact min_eq_left (by linarith)
  have hr1 : r ≤ r₁ := hrr₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr2 : r ≤ r₂ := hrr₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrle1 : r ≤ 1 := hrr₀.trans (min_le_right _ _)
  obtain ⟨ρ₀, hρ₀def⟩ : ∃ ρ₀ : ℝ, ρ₀ = r ^ (8 * η) / 256 := ⟨_, rfl⟩
  have hr8 : 0 < r ^ (8 * η) := Real.rpow_pos_of_pos hr _
  have hρ₀pos : 0 < ρ₀ := by rw [hρ₀def]; positivity
  have hρ₀1 : ρ₀ ≤ 1 := by
    rw [hρ₀def]
    have : r ^ (8 * η) ≤ 1 := Real.rpow_le_one hr.le hrle1 (by positivity)
    linarith
  have hρ₀r : r ≤ ρ₀ := by
    have h1 := hr₁spec r hr hr1
    have h2 : r = r ^ (1 - 8 * η) * r ^ (8 * η) := by
      rw [← Real.rpow_add hr]; norm_num
    rw [hρ₀def, h2]
    have : r ^ (1 - 8 * η) * r ^ (8 * η) ≤ 1 / 256 * r ^ (8 * η) :=
      mul_le_mul_of_nonneg_right h1 hr8.le
    have h3 : r ^ (1 - 8 * η + 8 * η) = r ^ (1 - 8 * η) * r ^ (8 * η) := Real.rpow_add hr _ _
    rw [← h2] at this ⊢
    linarith
  obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ, lam = 33 * r / ρ₀ := ⟨_, rfl⟩
  have hfar : 2 * r ^ (-η) * (ρ₀ / r) ^ σ ≤ r ^ (η - σ) / 2 := by
    have h1 : ρ₀ ^ σ ≤ ρ₀ ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hρ₀pos hρ₀1 hσ1
    have h2 : ρ₀ ^ (1 / 4 : ℝ) = r ^ (2 * η) / 4 := by
      rw [hρ₀def, Real.div_rpow hr8.le (by norm_num), ← Real.rpow_mul hr.le, rpow_quarter_256]
      congr 2; ring
    have h3 : (ρ₀ / r) ^ σ = ρ₀ ^ σ / r ^ σ := Real.div_rpow hρ₀pos.le hr.le σ
    have h4 : r ^ (-η) * r ^ (2 * η) = r ^ η := by rw [← Real.rpow_add hr]; congr 1; ring
    have h5 : r ^ (η - σ) = r ^ η / r ^ σ := Real.rpow_sub hr η σ
    have hrσ : 0 < r ^ σ := Real.rpow_pos_of_pos hr σ
    have hrη : 0 < r ^ (-η) := Real.rpow_pos_of_pos hr _
    rw [h3, h5]
    calc 2 * r ^ (-η) * (ρ₀ ^ σ / r ^ σ) ≤ 2 * r ^ (-η) * ((r ^ (2 * η) / 4) / r ^ σ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_right (h1.trans h2.le) hrσ.le
      _ = (r ^ (-η) * r ^ (2 * η)) / (2 * r ^ σ) := by ring
      _ = r ^ η / r ^ σ / 2 := by rw [h4]; ring
  obtain ⟨J, hJD, hJsep, hJW⟩ := low_range_core (lam := lam) (KT := r ^ (-η)) (F := r ^ (-η))
    (Nb := r ^ (η - σ)) hr (by linarith) hρ₀r hρ₀1 (by rw [hlamdef])
    (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos hr _) hfar
    P D hPfin hPne hDfin hP4 hPfr hDmem hbush hKT
  refine ⟨J, hJD, hJsep, ?_⟩
  -- the numerics
  have hlam : lam = 8448 * r ^ (1 - 8 * η) := by
    rw [hlamdef, hρ₀def, Real.rpow_sub hr, Real.rpow_one]; field_simp; ring
  have hden : 8 * (r ^ (-η)) ^ 2 * r ^ (-η) * lam = 67584 * r ^ (1 - 11 * η) := by
    rw [hlam, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    have : r ^ ((-η) * ((2 : ℕ) : ℝ)) * r ^ (-η) * r ^ (1 - 8 * η) = r ^ (1 - 11 * η) := by
      rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; push_cast; ring
    calc 8 * r ^ ((-η) * ((2 : ℕ) : ℝ)) * r ^ (-η) * (8448 * r ^ (1 - 8 * η))
        = 67584 * (r ^ ((-η) * ((2 : ℕ) : ℝ)) * r ^ (-η) * r ^ (1 - 8 * η)) := by ring
      _ = 67584 * r ^ (1 - 11 * η) := by rw [this]
  have hnum : (r ^ (η - σ)) ^ 2 = r ^ (2 * η - 2 * σ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; congr 1; push_cast; ring
  have hX : (r ^ (-(2 * σ) - c / 2)) ^ 2 = r ^ (-4 * σ - c) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; congr 1; push_cast; ring
  have hexp : 13 * η + 2 * σ - 1 + c ≤ -(c / 2) := by rw [hηc]; linarith
  have hbig : 67584 ≤ r ^ (13 * η + 2 * σ - 1 + c) := by
    have h1 : r ^ (-(c / 2)) ≤ r ^ (13 * η + 2 * σ - 1 + c) :=
      Real.rpow_le_rpow_of_exponent_ge hr hrle1 hexp
    have h2 := hr₂spec r hr hr2
    have h3 : r ^ (-(c / 2)) = (r ^ (c / 2))⁻¹ := Real.rpow_neg hr.le _
    have h4 : (67584 : ℝ) ≤ (r ^ (c / 2))⁻¹ := by
      have hp : 0 < r ^ (c / 2) := Real.rpow_pos_of_pos hr _
      rw [le_inv_comm₀ (by norm_num) hp]
      calc r ^ (c / 2) ≤ 1 / 67584 := h2
        _ = 67584⁻¹ := by norm_num
    linarith
  have key : (r ^ (-(2 * σ) - c / 2)) ^ 2 ≤
      (r ^ (η - σ)) ^ 2 / (8 * (r ^ (-η)) ^ 2 * r ^ (-η) * lam) := by
    rw [hX, hden, hnum, le_div_iff₀ (by positivity)]
    have hsplit : r ^ (2 * η - 2 * σ) =
        (r ^ (-4 * σ - c) * r ^ (1 - 11 * η)) * r ^ (13 * η + 2 * σ - 1 + c) := by
      rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring
    rw [hsplit]
    have hp : 0 < r ^ (-4 * σ - c) * r ^ (1 - 11 * η) := by positivity
    nlinarith
  have hfinal := key.trans hJW
  have hX0 : 0 ≤ r ^ (-(2 * σ) - c / 2) := Real.rpow_nonneg hr.le _
  exact (pow_le_pow_iff_left₀ hX0 (Nat.cast_nonneg _) two_ne_zero).mp hfinal

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.fixed_separated_of_high, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/FromFixedExponents.lean:21-32, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma fixed_separated_of_high (h : FixedHighRangeSeparatedCore)
    {s : ℝ} (hs : 1 / 4 ≤ s) (hsone : s < 1) :
    ∃ ε₀ η r₀ : ℝ, 0 < ε₀ ∧ 0 < η ∧ 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ → SeparatedFurstenbergAt r s ε₀ η := by
  by_cases hhalf : 1 / 2 ≤ s
  · exact h s hhalf hsone
  · obtain ⟨ε₀, η, r₀, hε₀, hη, hr₀, hlow⟩ :=
      furstenberg_low_range (1 / 2 - s) (by linarith)
    refine ⟨ε₀, η, r₀, hε₀, hη, hr₀, ?_⟩
    intro r hr hrr P D hPfin hPne hDfin hPnorm hPsep hPfr hDmem hbush hsep hKT
    exact hlow r s hr hrr hs (by linarith) P D hPfin hPne hDfin hPnorm
      hPfr hDmem hbush hsep hKT

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.cap_rpow_exponent_transfer, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/ExponentStability.lean:13-40, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma cap_rpow_exponent_transfer {r ρ σ s η η' : ℝ}
    (hr : 0 < r) (hrhalf : r ≤ 1 / 2) (hρ : r ≤ ρ) (hρtwo : ρ ≤ 2)
    (hη : η + 2 * |σ - s| ≤ η') :
    r ^ (-η) * (ρ / r) ^ σ ≤ r ^ (-η') * (ρ / r) ^ s := by
  have hrone : r ≤ 1 := by linarith
  have hratio : 1 ≤ ρ / r := (le_div_iff₀ hr).2 (by linarith)
  have hratiopos : 0 < ρ / r := lt_of_lt_of_le zero_lt_one hratio
  have hbase : ρ / r ≤ r ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hr.le, Real.rpow_two, inv_eq_one_div,
      le_div_iff₀ (sq_pos_of_pos hr)]
    calc ρ / r * r ^ 2 = ρ * r := by field_simp
      _ ≤ 1 := by nlinarith
  have hexp : (ρ / r) ^ σ ≤ (ρ / r) ^ (s + |σ - s|) :=
    Real.rpow_le_rpow_of_exponent_le hratio (by linarith [le_abs_self (σ - s)])
  have herror : (ρ / r) ^ |σ - s| ≤ (r ^ (-2 : ℝ)) ^ |σ - s| :=
    Real.rpow_le_rpow hratiopos.le hbase (abs_nonneg _)
  calc r ^ (-η) * (ρ / r) ^ σ
      ≤ r ^ (-η) * ((ρ / r) ^ s * (ρ / r) ^ |σ - s|) := by
        rw [← Real.rpow_add hratiopos]
        exact mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hr.le _)
    _ ≤ r ^ (-η) * ((ρ / r) ^ s * (r ^ (-2 : ℝ)) ^ |σ - s|) := by
        gcongr
    _ = r ^ (-η + (-2) * |σ - s|) * (ρ / r) ^ s := by
        rw [← Real.rpow_mul hr.le, Real.rpow_add hr]
        ring
    _ ≤ r ^ (-η') * (ρ / r) ^ s := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hratiopos.le _)
        exact Real.rpow_le_rpow_of_exponent_ge hr hrone (by linarith)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.unit_bush_exponent_transfer, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/ExponentStability.lean:42-75, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma unit_bush_exponent_transfer
    {E : Type*} [NormedAddCommGroup E] {D : Set (E × E)}
    {r σ s η η' : ℝ} (hr : 0 < r) (hrhalf : r ≤ 1 / 2)
    (hs : 0 ≤ s) (hη : η + 2 * |σ - s| ≤ η')
    (hunit : ∀ q ∈ D, ‖q.2‖ = 1) (p : E)
    (hcap : ∀ u : E, ‖u‖ = 1 → ∀ ρ : ℝ, r ≤ ρ →
      ({e | (p, e) ∈ D ∧ dist e u ≤ ρ}.ncard : ℝ) ≤
        r ^ (-η) * (ρ / r) ^ σ) :
    ∀ u : E, ‖u‖ = 1 → ∀ ρ : ℝ, r ≤ ρ →
      ({e | (p, e) ∈ D ∧ dist e u ≤ ρ}.ncard : ℝ) ≤
        r ^ (-η') * (ρ / r) ^ s := by
  intro u hu ρ hρ
  by_cases hρtwo : ρ ≤ 2
  · exact (hcap u hu ρ hρ).trans (cap_rpow_exponent_transfer hr hrhalf hρ hρtwo hη)
  · have htwoρ : 2 ≤ ρ := le_of_not_ge hρtwo
    have hrtwo : r ≤ 2 := by linarith
    have hdist (e : E) (he : (p, e) ∈ D) : dist e u ≤ 2 := by
      calc dist e u = ‖e - u‖ := dist_eq_norm _ _
        _ ≤ ‖e‖ + ‖u‖ := norm_sub_le _ _
        _ = 2 := by rw [hunit (p, e) he, hu]; norm_num
    have hsets : {e | (p, e) ∈ D ∧ dist e u ≤ ρ} =
        {e | (p, e) ∈ D ∧ dist e u ≤ 2} := by
      ext e
      exact ⟨fun he => ⟨he.1, hdist e he.1⟩,
        fun he => ⟨he.1, he.2.trans htwoρ⟩⟩
    rw [hsets]
    calc ({e | (p, e) ∈ D ∧ dist e u ≤ 2}.ncard : ℝ)
        ≤ r ^ (-η) * (2 / r) ^ σ := hcap u hu 2 hrtwo
      _ ≤ r ^ (-η') * (2 / r) ^ s :=
        cap_rpow_exponent_transfer hr hrhalf hrtwo le_rfl hη
      _ ≤ r ^ (-η') * (ρ / r) ^ s := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hr.le _)
        exact Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_right htwoρ hr.le) hs

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.separated_furstenberg_exponent_transfer, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/ParameterTransfer.lean:13-38, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma separated_furstenberg_exponent_transfer {r σ s ε₀ ε₁ η₀ η₁ : ℝ}
    (hr : 0 < r) (hrhalf : r ≤ 1 / 2) (hs : 0 ≤ s)
    (hη : η₁ + 2 * |σ - s| ≤ η₀)
    (hε : ε₁ + 2 * |σ - s| ≤ ε₀)
    (h : SeparatedFurstenbergAt r s ε₀ η₀) :
    SeparatedFurstenbergAt r σ ε₁ η₁ := by
  have hrone : r ≤ 1 := by linarith
  have hηle : η₁ ≤ η₀ := by linarith [abs_nonneg (σ - s)]
  have hF : r ^ (-η₁) ≤ r ^ (-η₀) :=
    Real.rpow_le_rpow_of_exponent_ge hr hrone (by linarith)
  intro P D hPf hPne hDf hPnorm hPsep hFrost hDunit hlarge hDsep hKT
  obtain ⟨J, hJD, hJsep, hJcard⟩ := h P D hPf hPne hDf hPnorm hPsep
    (fun x ρ hρ => (hFrost x ρ hρ).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hF (hr.le.trans hρ)) (Nat.cast_nonneg _)))
    hDunit
    (fun p hp => (Real.rpow_le_rpow_of_exponent_ge hr hrone
      (show η₁ - σ ≤ η₀ - s by
        linarith [neg_abs_le (σ - s), abs_nonneg (σ - s)])).trans (hlarge p hp))
    hDsep
    (fun p hp => unit_bush_exponent_transfer hr hrhalf hs hη
      (fun q hq => (hDunit q hq).2) p (hKT p hp))
  refine ⟨J, hJD, hJsep, ?_⟩
  apply le_trans _ hJcard
  exact Real.rpow_le_rpow_of_exponent_ge hr hrone (by
    linarith [le_abs_self (σ - s)])

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.uniform_separated_furstenberg_on_Icc, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/UniformExponents.lean:13-63, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem uniform_separated_furstenberg_on_Icc {a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ s ∈ Set.Icc a b, ∃ ε₀ η r₀ : ℝ,
      0 < ε₀ ∧ 0 < η ∧ 0 < r₀ ∧
        ∀ r : ℝ, 0 < r → r ≤ r₀ → SeparatedFurstenbergAt r s ε₀ η) :
    ∃ ε₀ η r₀ : ℝ, 0 < ε₀ ∧ 0 < η ∧ 0 < r₀ ∧
      ∀ r σ : ℝ, 0 < r → r ≤ r₀ → σ ∈ Set.Icc a b →
        SeparatedFurstenbergAt r σ ε₀ η := by
  classical
  by_cases hab : a ≤ b
  · let S := Set.Icc a b
    have hfixed (s : S) := h s.1 s.2
    choose eps eta R heps heta hR hcore using hfixed
    let radius (s : S) := min (eps s) (eta s) / 8
    have hradius (s : S) : 0 < radius s :=
      div_pos (lt_min (heps s) (heta s)) (by norm_num)
    obtain ⟨I, hcover⟩ := isCompact_Icc.elim_finite_subcover
      (fun s : S => Metric.ball (s : ℝ) (radius s))
      (fun _ => Metric.isOpen_ball) (by
        intro s hs
        exact Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (hradius ⟨s, hs⟩)⟩)
    have hIne : I.Nonempty := by
      obtain ⟨s, hs, _⟩ := Set.mem_iUnion₂.mp (hcover (show a ∈ Set.Icc a b from ⟨le_rfl, hab⟩))
      exact ⟨s, hs⟩
    let e := I.inf' hIne (fun s => eps s / 2)
    let η := I.inf' hIne (fun s => eta s / 2)
    let r₀ := min (1 / 2 : ℝ) (I.inf' hIne R)
    have he : 0 < e := (Finset.lt_inf'_iff hIne).2 (fun s _ => by
      exact div_pos (heps s) (by norm_num))
    have hη : 0 < η := (Finset.lt_inf'_iff hIne).2 (fun s _ => by
      exact div_pos (heta s) (by norm_num))
    have hr₀ : 0 < r₀ := lt_min (by norm_num)
      ((Finset.lt_inf'_iff hIne).2 (fun s _ => hR s))
    refine ⟨e, η, r₀, he, hη, hr₀, ?_⟩
    intro r σ hr hrs hσ
    obtain ⟨s, hs, hnear⟩ := Set.mem_iUnion₂.mp (hcover hσ)
    have hhalf : r ≤ 1 / 2 := hrs.trans (min_le_left _ _)
    have hrsR : r ≤ R s :=
      (hrs.trans (min_le_right _ _)).trans (Finset.inf'_le R hs)
    have hemin : e ≤ eps s / 2 := Finset.inf'_le _ hs
    have hηmin : η ≤ eta s / 2 := Finset.inf'_le _ hs
    have hd : |σ - (s : ℝ)| < radius s := by
      simpa only [Metric.mem_ball, Real.dist_eq] using hnear
    have hde : radius s ≤ eps s / 8 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hdη : radius s ≤ eta s / 8 :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    exact separated_furstenberg_exponent_transfer hr hhalf (ha.trans s.2.1)
      (by linarith [heta s]) (by linarith [heps s]) (hcore s r hr hrsR)
  · refine ⟨1, 1, 1, by norm_num, by norm_num, by norm_num, ?_⟩
    intro r σ hr hrs hσ
    exact False.elim (hab (hσ.1.trans hσ.2))

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.uniform_separated_of_fixed_high, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/FromFixedExponents.lean:34-43, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma uniform_separated_of_fixed_high (h : FixedHighRangeSeparatedCore) :
    ∀ ε : ℝ, 0 < ε → ∃ ε₀ η r₀ : ℝ, 0 < ε₀ ∧ 0 < η ∧ 0 < r₀ ∧
      ∀ r σ : ℝ, 0 < r → r ≤ r₀ → 1 / 4 ≤ σ → σ ≤ 1 - ε →
        SeparatedFurstenbergAt r σ ε₀ η := by
  intro ε hε
  obtain ⟨ε₀, η, r₀, hε₀, hη, hr₀, hU⟩ :=
    uniform_separated_furstenberg_on_Icc (a := 1 / 4) (b := 1 - ε) (by norm_num)
      (fun s hs => fixed_separated_of_high h hs.1 (by linarith [hs.2]))
  exact ⟨ε₀, η, r₀, hε₀, hη, hr₀,
    fun r σ hr hrr hσlo hσhi => hU r σ hr hrr ⟨hσlo, hσhi⟩⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.furstenberg_of_fixed_high, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/FromFixedExponents.lean:45-48, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The full frozen bush estimate follows from its separated-point version
at each fixed exponent in `[1/2, 1)`. -/
theorem furstenberg_of_fixed_high (h : FixedHighRangeSeparatedCore) : ∀ ε : ℝ, 0 < ε → ∃ ε₀ η r₀ : ℝ, 0 < ε₀ ∧ 0 < η ∧ 0 < r₀ ∧ ∀ r σ : ℝ, 0 < r → r ≤ r₀ → 1 / 4 ≤ σ → σ ≤ 1 - ε → ∀ (P : Set (EuclideanSpace ℝ (Fin 2))) (D : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))), P.Finite → P.Nonempty → D.Finite → (∀ p ∈ P, ‖p‖ ≤ 4) → (∀ (x : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ), r ≤ ρ → ((P ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ r ^ (-η) * ρ * P.ncard) → (∀ q ∈ D, q.1 ∈ P ∧ ‖q.2‖ = 1) → (∀ p ∈ P, r ^ (η - σ) ≤ ({e | (p, e) ∈ D}.ncard : ℝ)) → (∀ p e e', (p, e) ∈ D → (p, e') ∈ D → e ≠ e' → r ≤ dist e e') → (∀ p ∈ P, ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 → ∀ ρ : ℝ, r ≤ ρ → ({e | (p, e) ∈ D ∧ dist e u ≤ ρ}.ncard : ℝ) ≤ r ^ (-η) * (ρ / r) ^ σ) → ∃ J ⊆ D, (∀ q ∈ J, ∀ q' ∈ J, q ≠ q' → (r ≤ dist q.2 q'.2 ∧ r ≤ dist q.2 (-q'.2)) ∨ r ≤ |inner ℝ (q.1 - q'.1) q.2|) ∧ r ^ (-(2 * σ) - ε₀) ≤ (J.ncard : ℝ) :=
  furstenberg_of_separated (uniform_separated_of_fixed_high h)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.furstenberg_of_fixed_katz_tao, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/FromKatzTao.lean:118-120, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The literal frozen statement from fixed-exponent Katz--Tao estimates. -/
theorem furstenberg_of_fixed_katz_tao (h : FixedKatzTaoCore) : ∀ ε : ℝ, 0 < ε → ∃ ε₀ η r₀ : ℝ, 0 < ε₀ ∧ 0 < η ∧ 0 < r₀ ∧ ∀ r σ : ℝ, 0 < r → r ≤ r₀ → 1 / 4 ≤ σ → σ ≤ 1 - ε → ∀ (P : Set (EuclideanSpace ℝ (Fin 2))) (D : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))), P.Finite → P.Nonempty → D.Finite → (∀ p ∈ P, ‖p‖ ≤ 4) → (∀ (x : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ), r ≤ ρ → ((P ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ r ^ (-η) * ρ * P.ncard) → (∀ q ∈ D, q.1 ∈ P ∧ ‖q.2‖ = 1) → (∀ p ∈ P, r ^ (η - σ) ≤ ({e | (p, e) ∈ D}.ncard : ℝ)) → (∀ p e e', (p, e) ∈ D → (p, e') ∈ D → e ≠ e' → r ≤ dist e e') → (∀ p ∈ P, ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 → ∀ ρ : ℝ, r ≤ ρ → ({e | (p, e) ∈ D ∧ dist e u ≤ ρ}.ncard : ℝ) ≤ r ^ (-η) * (ρ / r) ^ σ) → ∃ J ⊆ D, (∀ q ∈ J, ∀ q' ∈ J, q ≠ q' → (r ≤ dist q.2 q'.2 ∧ r ≤ dist q.2 (-q'.2)) ∨ r ≤ |inner ℝ (q.1 - q'.1) q.2|) ∧ r ^ (-(2 * σ) - ε₀) ≤ (J.ncard : ℝ) :=
  furstenberg_of_fixed_high (fixed_high_of_katz_tao h)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.furstenberg_of_half_and_open, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/FromHalf.lean:25-28, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The literal frozen statement of o157 from the case `s = 1/2` and the open high range. -/
theorem furstenberg_of_half_and_open (hhalf : FixedKatzTaoAt (1 / 2))
    (hopen : ∀ s : ℝ, 1 / 2 < s → s < 1 → FixedKatzTaoAt s) : ∀ ε : ℝ, 0 < ε → ∃ ε₀ η r₀ : ℝ, 0 < ε₀ ∧ 0 < η ∧ 0 < r₀ ∧ ∀ r σ : ℝ, 0 < r → r ≤ r₀ → 1 / 4 ≤ σ → σ ≤ 1 - ε → ∀ (P : Set (EuclideanSpace ℝ (Fin 2))) (D : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))), P.Finite → P.Nonempty → D.Finite → (∀ p ∈ P, ‖p‖ ≤ 4) → (∀ (x : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ), r ≤ ρ → ((P ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ r ^ (-η) * ρ * P.ncard) → (∀ q ∈ D, q.1 ∈ P ∧ ‖q.2‖ = 1) → (∀ p ∈ P, r ^ (η - σ) ≤ ({e | (p, e) ∈ D}.ncard : ℝ)) → (∀ p e e', (p, e) ∈ D → (p, e') ∈ D → e ≠ e' → r ≤ dist e e') → (∀ p ∈ P, ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 → ∀ ρ : ℝ, r ≤ ρ → ({e | (p, e) ∈ D ∧ dist e u ≤ ρ}.ncard : ℝ) ≤ r ^ (-η) * (ρ / r) ^ σ) → ∃ J ⊆ D, (∀ q ∈ J, ∀ q' ∈ J, q ≠ q' → (r ≤ dist q.2 q'.2 ∧ r ≤ dist q.2 (-q'.2)) ∨ r ≤ |inner ℝ (q.1 - q'.1) q.2|) ∧ r ^ (-(2 * σ) - ε₀) ≤ (J.ncard : ℝ) :=
  furstenberg_of_fixed_katz_tao (fixed_katz_tao_of_half_and_open hhalf hopen)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.KatzTaoFurstenbergAt, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/FromKatzTao.lean:16-31, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

def KatzTaoFurstenbergAt (r σ ε₀ η : ℝ) : Prop :=
  ∀ (P : Set (EuclideanSpace ℝ (Fin 2))) (D : Set ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)))), P.Finite → P.Nonempty → D.Finite →
    (∀ p ∈ P, ‖p‖ ≤ 4) →
    (∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → r ≤ dist p p') →
    r ^ (η - 1) ≤ (P.ncard : ℝ) →
    (∀ (x : (EuclideanSpace ℝ (Fin 2))) (ρ : ℝ), r ≤ ρ →
      ((P ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ r ^ (-η) * (ρ / r)) →
    (∀ q ∈ D, q.1 ∈ P ∧ ‖q.2‖ = 1) →
    (∀ p ∈ P, r ^ (η - σ) ≤ ({e | (p, e) ∈ D}.ncard : ℝ)) →
    (∀ p e e', (p, e) ∈ D → (p, e') ∈ D → e ≠ e' → r ≤ dist e e') →
    (∀ p ∈ P, ∀ u : (EuclideanSpace ℝ (Fin 2)), ‖u‖ = 1 → ∀ ρ : ℝ, r ≤ ρ →
      ({e | (p, e) ∈ D ∧ dist e u ≤ ρ}.ncard : ℝ) ≤ r ^ (-η) * (ρ / r) ^ σ) →
    ∃ J ⊆ D, (∀ q ∈ J, ∀ q' ∈ J, q ≠ q' →
      (r ≤ dist q.2 q'.2 ∧ r ≤ dist q.2 (-q'.2)) ∨
        r ≤ |inner ℝ (q.1 - q'.1) q.2|) ∧
      r ^ (-(2 * σ) - ε₀) ≤ (J.ncard : ℝ)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.FixedKatzTaoAt, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/FromHalf.lean:13-16, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The fixed-exponent estimate at one exponent. -/
def FixedKatzTaoAt (s : ℝ) : Prop :=
  ∃ ε₀ η r₀ : ℝ, 0 < ε₀ ∧ 0 < η ∧ 0 < r₀ ∧
    ∀ r : ℝ, 0 < r → r ≤ r₀ → KatzTaoFurstenbergAt r s ε₀ η

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.E2, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/Removal.lean:17-18, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The plane. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.StripSep, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/StripCode.lean:20-22, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Separation of strip labels `(p, e)`. -/
def StripSep (r : ℝ) (x y : E2 × E2) : Prop :=
  (r ≤ dist x.2 y.2 ∧ r ≤ dist x.2 (-y.2)) ∨ r ≤ |inner ℝ (x.1 - y.1) x.2|

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.bushOf, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Defs.lean:18-20, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The bush of `p` inside the label set `D`. -/
noncomputable def bushOf (D : Finset (E2 × E2)) (p : E2) : Finset E2 :=
  (D.filter (fun q => q.1 = p)).image Prod.snd

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.HalfData, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Defs.lean:34-50, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Hypotheses of the bush estimate at `s = 1/2`, together with the failure of its
conclusion, in finset form. -/
structure HalfData (r ε₀ η : ℝ) (P : Finset E2) (D : Finset (E2 × E2)) : Prop where
  r_pos : 0 < r
  P_ne : P.Nonempty
  P_norm : ∀ p ∈ P, ‖p‖ ≤ 4
  P_sep : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → r ≤ dist p p'
  P_card : r ^ (η - 1) ≤ (P.card : ℝ)
  P_kt : ∀ (x : E2) (ρ : ℝ), r ≤ ρ →
    ((P.filter (fun p => dist p x ≤ ρ)).card : ℝ) ≤ r ^ (-η) * (ρ / r)
  D_mem : ∀ q ∈ D, q.1 ∈ P ∧ ‖q.2‖ = 1
  D_card : ∀ p ∈ P, r ^ (η - 1 / 2) ≤ ((bushOf D p).card : ℝ)
  D_sep : ∀ p e e', (p, e) ∈ D → (p, e') ∈ D → e ≠ e' → r ≤ dist e e'
  D_kt : ∀ p ∈ P, ∀ u : E2, ‖u‖ = 1 → ∀ ρ : ℝ, r ≤ ρ →
    (((bushOf D p).filter (fun e => dist e u ≤ ρ)).card : ℝ) ≤ r ^ (-η) * (ρ / r) ^ (1 / 2 : ℝ)
  few_lines : ∀ J ⊆ D, (∀ q ∈ J, ∀ q' ∈ J, q ≠ q' → StripSep r q q') →
    (J.card : ℝ) < r ^ (-1 - ε₀)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.Plane, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/Basic.lean:9-9, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
noncomputable abbrev Plane := @Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.acrossCoord, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/CotFrame.lean:22-23, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The coordinate of `q` across the line through `p₀` with unit normal `n`. -/
noncomputable def acrossCoord (n p₀ q : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) : ℝ := inner ℝ (q - p₀) n

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.perp, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/CircleGeometry.lean:8-8, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
noncomputable abbrev perp := @Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.alongCoord, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/CotFrame.lean:19-20, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The coordinate of `q` along the line through `p₀` with unit normal `n`. -/
noncomputable def alongCoord (n p₀ q : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) : ℝ := inner ℝ (q - p₀) (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.RichClassStep, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Assembly.lean:34-47, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The rich-class step (to be supplied as `half_rich_class`). -/
def RichClassStep : Prop :=
  ∀ ε₀ η : ℝ, 0 < ε₀ → 0 < η → ε₀ ≤ 1 / 1000 → η ≤ 1 / 1000 →
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r ≤ r₁ → ∀ (P : Finset E2) (D : Finset (E2 × E2)),
      HalfData r ε₀ η P D →
      ∃ (p₀ n : E2) (A : Finset E2), ‖n‖ = 1 ∧ ‖p₀‖ ≤ 4 ∧ A ⊆ P ∧
        (∀ p ∈ A, |SP.acrossCoord n p₀ p| ≤ 9 * r) ∧
        (∀ p ∈ A, ∀ p' ∈ A, p ≠ p' → r ≤ |SP.alongCoord n p₀ p - SP.alongCoord n p₀ p'|) ∧
        (∀ x ρ : ℝ, r ≤ ρ → ((A.filter (fun p => |SP.alongCoord n p₀ p - x| ≤ ρ)).card : ℝ) ≤
            r ^ (-(100 * (ε₀ + η))) * ρ ^ (1 / 2 : ℝ) * (A.card : ℝ)) ∧
        r ^ (-(1 / 2) + 100 * (ε₀ + η)) ≤ (A.card : ℝ) ∧
        ∀ p ∈ A, r ^ (-1 + 100 * (ε₀ + η)) ≤
          ((P.filter (fun q => r ^ (20 * (ε₀ + η)) ≤ dist q p ∧
            ∃ e ∈ bushOf D p, |inner ℝ (q - p) e| < 26 * r)).card : ℝ)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.HalfBush, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfConfig.lean:20-24, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Katz–Tao bushes of exponent `1/2` with constant `K` at scale `r`. -/
def HalfBush (r K : ℝ) (E : Finset Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) : Prop :=
  (∀ e ∈ E, ‖e‖ = 1) ∧ (∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → r ≤ dist e e') ∧
    ∀ u : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane, ‖u‖ = 1 → ∀ ρ : ℝ, r ≤ ρ →
      ((E.filter (fun e => dist e u ≤ ρ)).card : ℝ) ≤ K * (ρ / r) ^ (1 / 2 : ℝ)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.HalfConfig, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfConfig.lean:26-57, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The configuration at `s = 1/2`. Joins and closeness to `ℓ₀` are measured at `64 r`
(what the extraction from line classes gives); separations and bushes at `r`. -/
structure HalfConfig (r K c : ℝ) (n p₀ p₁ p₂ : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (H Q : Finset Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane)
    (D : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane → Finset Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (Qh : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane → Finset Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) : Prop where
  unit_normal : ‖n‖ = 1
  bush : ∀ p ∈ insert p₁ (insert p₂ (H ∪ Q)), HalfBush r K (D p)
  /-- the two base pins lie on `ℓ₀`, at distance at least `c` along it -/
  base_on_line : |acrossCoord n p₀ p₁| ≤ 64 * r ∧ |acrossCoord n p₀ p₂| ≤ 64 * r
  base_gap : c ≤ |alongCoord n p₀ p₂ - alongCoord n p₀ p₁|
  /-- the pins of `H` lie on `ℓ₀`, between the base pins and closer to `p₁` -/
  line_pins : ∀ p ∈ H, |acrossCoord n p₀ p| ≤ 64 * r ∧
    0 ≤ (alongCoord n p₀ p - alongCoord n p₀ p₁) * (alongCoord n p₀ p₂ - alongCoord n p₀ p) ∧
    |alongCoord n p₀ p - alongCoord n p₀ p₁| ≤ |alongCoord n p₀ p₂ - alongCoord n p₀ p|
  /-- positions along `ℓ₀` are separated and 1/2-Frostman -/
  line_sep : ∀ p ∈ H, ∀ p' ∈ H, p ≠ p' → r ≤ |alongCoord n p₀ p - alongCoord n p₀ p'|
  line_frostman : ∀ x ρ : ℝ, r ≤ ρ →
    ((H.filter (fun p => |alongCoord n p₀ p - x| ≤ ρ)).card : ℝ) ≤
      K * ρ ^ (1 / 2 : ℝ) * (H.card : ℝ)
  line_nonempty : H.Nonempty
  /-- all pins are near `p₀` -/
  line_bounded : ∀ p ∈ insert p₁ (insert p₂ H), ‖p - p₀‖ ≤ 8
  /-- the joined pins: separated, bounded, away from `ℓ₀` on one side -/
  pins_sep : ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → r ≤ dist q q'
  pins_bounded : ∀ q ∈ Q, ‖q - p₀‖ ≤ 8
  pins_far : ∀ q ∈ Q, c ≤ acrossCoord n p₀ q
  pins_many : K⁻¹ * r⁻¹ ≤ (Q.card : ℝ)
  /-- every joined pin lies on bush lines of both base pins -/
  join₁ : ∀ q ∈ Q, ∃ e ∈ D p₁, |inner ℝ (q - p₁) e| ≤ 64 * r
  join₂ : ∀ q ∈ Q, ∃ e ∈ D p₂, |inner ℝ (q - p₂) e| ≤ 64 * r
  /-- each pin of `H` is joined to a dense part of `Q` -/
  line_dense : ∀ p ∈ H, Qh p ⊆ Q ∧ K⁻¹ * (Q.card : ℝ) ≤ ((Qh p).card : ℝ) ∧
    ∀ q ∈ Qh p, ∃ e ∈ D p, |inner ℝ (q - p) e| ≤ 64 * r

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.HalfExtraction, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfBridge.lean:41-47, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The extraction: failure of the bush estimate at `s = 1/2` gives a `HalfConfig`, for
small gain `ε₀ ≤ a` and error `η ≤ a`. -/
def HalfExtraction : Prop :=
  ∃ A a : ℝ, 0 < A ∧ 0 < a ∧ ∀ ε₀ η : ℝ, 0 < ε₀ → 0 < η → ε₀ ≤ a → η ≤ a →
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ¬ KatzTaoFurstenbergAt r (1 / 2) ε₀ η →
      ∃ (n p₀ p₁ p₂ : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (H Q : Finset Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (D Qh : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane → Finset Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane),
        SP.HalfConfig r (r ^ (-(A * (ε₀ + η)))) (r ^ (A * (ε₀ + η))) n p₀ p₁ p₂ H Q D Qh

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.HalfExtractionSmall, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Assembly.lean:49-54, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- `HalfExtraction` restricted to small parameters. -/
def HalfExtractionSmall : Prop :=
  ∃ A a : ℝ, 0 < A ∧ 0 < a ∧ ∀ ε₀ η : ℝ, 0 < ε₀ → 0 < η → ε₀ ≤ a → η ≤ a →
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ¬ KatzTaoFurstenbergAt r (1 / 2) ε₀ η →
      ∃ (n p₀ p₁ p₂ : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (H Q : Finset Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (D Qh : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane → Finset Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane),
        SP.HalfConfig r (r ^ (-(A * (ε₀ + η)))) (r ^ (A * (ε₀ + η))) n p₀ p₁ p₂ H Q D Qh

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.exists_power_bound, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/PowerBudget.lean:6-27, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias exists_power_bound := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.exists_power_bound

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.exists_monomial_bound, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/PowerBudget.lean:29-37, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias exists_monomial_bound := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.exists_monomial_bound

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.asm_N, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Assembly.lean:185-188, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The joined relation: `q` lies on a strip of the bush of `p`, at distance at least `d₀`
from `p`, and at height at least `c` on the side `s` of the line through `p₀`. -/
def asm_N (D : Finset (E2 × E2)) (r d₀ c : ℝ) (p₀ s p q : E2) : Prop :=
  d₀ ≤ dist q p ∧ (∃ e ∈ bushOf D p, |inner ℝ (q - p) e| < 26 * r) ∧ c ≤ inner ℝ (q - p₀) s

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.asm_N_dec, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Assembly.lean:190-194, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Classical decidability of `asm_N`. -/
noncomputable abbrev asm_N_dec (D : Finset (E2 × E2)) (r d₀ c : ℝ) (p₀ s p q : E2) :
    Decidable (asm_N D r d₀ c p₀ s p q) :=
  Classical.dec _

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.NormSep, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/Bushes.lean:23-24, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Separation of unit normals up to sign. -/
def NormSep (s : ℝ) (e e' : E2) : Prop := s ≤ dist e e' ∧ s ≤ dist e (-e')

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.card_Icc_floor_le, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/StripCode.lean:89-100, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma card_Icc_floor_le {x : ℝ} (hx : 0 ≤ x) :
    ((Finset.Icc ⌊-x⌋ ⌊x⌋).card : ℝ) ≤ 2 * x + 2 := by
  rw [Int.card_Icc]
  have hle : ⌊-x⌋ ≤ ⌊x⌋ := Int.floor_le_floor (by linarith)
  have hnn : 0 ≤ ⌊x⌋ + 1 - ⌊-x⌋ := by omega
  have hcast : (((⌊x⌋ + 1 - ⌊-x⌋).toNat : ℕ) : ℝ) = ((⌊x⌋ + 1 - ⌊-x⌋ : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
  rw [hcast]
  push_cast
  have h1 := Int.floor_le x
  have h2 := Int.sub_one_lt_floor (-x)
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.sgnCode, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/Bushes.lean:85-86, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- `1` for nonnegative reals, `0` otherwise. -/
noncomputable def sgnCode (a : ℝ) : ℤ := if 0 ≤ a then 1 else 0

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.normalCode, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/Bushes.lean:99-103, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The code of a unit vector: its frame (which coordinate is small), the sign of
the other coordinate, and the small coordinate at resolution `t`. -/
noncomputable def normalCode (t : ℝ) (e : E2) : ℤ × ℤ × ℤ :=
  if (e 0) ^ 2 ≤ 1 / 2 then (0, sgnCode (e 1), ⌊e 0 / t⌋)
  else (1, sgnCode (e 0), ⌊e 1 / t⌋)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.ax0, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/StripCount.lean:16-17, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The first coordinate axis. -/
noncomputable def ax0 : E2 := !₂[1, 0]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.ax1, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/StripCount.lean:18-19, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The second coordinate axis. -/
noncomputable def ax1 : E2 := !₂[0, 1]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half

end WZAdaptation
