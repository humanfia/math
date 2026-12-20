import ChallengeDeps
import Submission.Helpers

open Imo2025P1
open scoped Affine Finset
open Module

namespace Submission.Obl.Root
set_option linter.unnecessarySimpa false
noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

def pt (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[a, b]
@[simp] lemma pt_apply_zero (a b : ℝ) : pt a b 0 = a := rfl
@[simp] lemma pt_apply_one (a b : ℝ) : pt a b 1 = b := rfl

lemma pt_inj {a b c d : ℝ} (h : pt a b = pt c d) : a = c ∧ b = d := by
  constructor
  · have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
    simpa using this
  · have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
    simpa using this

@[simp] lemma pt_inj_iff {a b c d : ℝ} : pt a b = pt c d ↔ a = c ∧ b = d :=
  ⟨pt_inj, fun h => by rw [h.1, h.2]⟩

def e0 : EuclideanSpace ℝ (Fin 2) := pt 1 0
def e1 : EuclideanSpace ℝ (Fin 2) := pt 0 1
def ediag : EuclideanSpace ℝ (Fin 2) := pt 1 (-1)

@[simp] lemma e0_zero : e0 0 = 1 := rfl
@[simp] lemma e0_one : e0 1 = 0 := rfl
@[simp] lemma e1_zero : e1 0 = 0 := rfl
@[simp] lemma e1_one : e1 1 = 1 := rfl
@[simp] lemma ediag_zero : ediag 0 = 1 := rfl
@[simp] lemma ediag_one : ediag 1 = -1 := rfl

lemma e0_ne_zero : (e0 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  intro h; have := congrArg (fun x => x 0) h; simpa using this
lemma e1_ne_zero : (e1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  intro h; have := congrArg (fun x => x 1) h; simpa using this
lemma ediag_ne_zero : (ediag : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  intro h; have := congrArg (fun x => x 0) h; simpa using this

lemma finrank_span_e0 : finrank ℝ (Submodule.span ℝ ({e0} : Set (EuclideanSpace ℝ (Fin 2)))) = 1 :=
  finrank_span_singleton e0_ne_zero
lemma finrank_span_e1 : finrank ℝ (Submodule.span ℝ ({e1} : Set (EuclideanSpace ℝ (Fin 2)))) = 1 :=
  finrank_span_singleton e1_ne_zero
lemma finrank_span_ediag : finrank ℝ (Submodule.span ℝ ({ediag} : Set (EuclideanSpace ℝ (Fin 2)))) = 1 :=
  finrank_span_singleton ediag_ne_zero

lemma mem_span_e0_iff (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ Submodule.span ℝ ({e0} : Set (EuclideanSpace ℝ (Fin 2))) ↔ v 1 = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    simp [e0]
  · intro hv
    refine ⟨v 0, ?_⟩
    ext i
    fin_cases i <;> simp [e0, hv]

lemma mem_span_e1_iff (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ Submodule.span ℝ ({e1} : Set (EuclideanSpace ℝ (Fin 2))) ↔ v 0 = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    simp [e1]
  · intro hv
    refine ⟨v 1, ?_⟩
    ext i
    fin_cases i <;> simp [e1, hv]

lemma mem_span_ediag_iff (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ Submodule.span ℝ ({ediag} : Set (EuclideanSpace ℝ (Fin 2))) ↔ v 0 + v 1 = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    simp [ediag]
  · intro hv
    refine ⟨v 0, ?_⟩
    ext i
    fin_cases i
    · simp [ediag]
    · simp [ediag]
      linarith

private lemma dir_of_mem_span_diff {s : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} :
    s.direction = Submodule.span ℝ {v : EuclideanSpace ℝ (Fin 2) |
      ∃ p : EuclideanSpace ℝ (Fin 2), p ∈ s ∧ ∃ q : EuclideanSpace ℝ (Fin 2), q ∈ s ∧
        v = p -ᵥ q} := by
  rw [AffineSubspace.direction_eq_vectorSpan, vectorSpan_def]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro v ⟨p, hp, q, hq, rfl⟩
    exact Submodule.subset_span ⟨p, hp, q, hq, rfl⟩
  · rw [Submodule.span_le]
    rintro v ⟨p, hp, q, hq, rfl⟩
    exact Submodule.subset_span ⟨p, hp, q, hq, rfl⟩

lemma xAxis_direction : xAxis.direction = Submodule.span ℝ ({e0} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [AffineSubspace.direction_eq_vectorSpan, vectorSpan_def]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro v ⟨p, hp, q, hq, rfl⟩
    have hp1 : p 1 = 0 := hp
    have hq1 : q 1 = 0 := hq
    change (p -ᵥ q) ∈ Submodule.span ℝ ({e0} : Set (EuclideanSpace ℝ (Fin 2)))
    rw [mem_span_e0_iff]
    simp [hp1, hq1]
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    rw [← vectorSpan_def, ← AffineSubspace.direction_eq_vectorSpan]
    change e0 ∈ xAxis.direction
    rw [AffineSubspace.mem_direction_iff_eq_vsub (s := xAxis) ⟨pt 1 0, by show (pt 1 0 : EuclideanSpace ℝ (Fin 2)) 1 = 0; rfl⟩]
    refine ⟨pt 1 0, ?_, 0, ?_, ?_⟩
    · show (pt 1 0 : EuclideanSpace ℝ (Fin 2)) 1 = 0; rfl
    · show (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0; rfl
    · simp [e0, pt]

lemma yAxis_direction : yAxis.direction = Submodule.span ℝ ({e1} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [AffineSubspace.direction_eq_vectorSpan, vectorSpan_def]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro v ⟨p, hp, q, hq, rfl⟩
    have hp1 : p 0 = 0 := hp
    have hq1 : q 0 = 0 := hq
    change (p -ᵥ q) ∈ Submodule.span ℝ ({e1} : Set (EuclideanSpace ℝ (Fin 2)))
    rw [mem_span_e1_iff]
    simp [hp1, hq1]
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    rw [← vectorSpan_def, ← AffineSubspace.direction_eq_vectorSpan]
    change e1 ∈ yAxis.direction
    rw [AffineSubspace.mem_direction_iff_eq_vsub (s := yAxis) ⟨pt 0 1, by show (pt 0 1 : EuclideanSpace ℝ (Fin 2)) 0 = 0; rfl⟩]
    refine ⟨pt 0 1, ?_, 0, ?_, ?_⟩
    · show (pt 0 1 : EuclideanSpace ℝ (Fin 2)) 0 = 0; rfl
    · show (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0; rfl
    · simp [e1, pt]

lemma linexy0_direction : linexy0.direction = Submodule.span ℝ ({ediag} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [AffineSubspace.direction_eq_vectorSpan, vectorSpan_def]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro v ⟨p, hp, q, hq, rfl⟩
    have hp1 : p 0 + p 1 = 0 := hp
    have hq1 : q 0 + q 1 = 0 := hq
    change (p -ᵥ q) ∈ Submodule.span ℝ ({ediag} : Set (EuclideanSpace ℝ (Fin 2)))
    rw [mem_span_ediag_iff]
    simp only [vsub_eq_sub, PiLp.sub_apply]
    linarith
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    rw [← vectorSpan_def, ← AffineSubspace.direction_eq_vectorSpan]
    change ediag ∈ linexy0.direction
    rw [AffineSubspace.mem_direction_iff_eq_vsub (s := linexy0) ⟨pt 1 (-1), by show (pt 1 (-1) : EuclideanSpace ℝ (Fin 2)) 0 + (pt 1 (-1)) 1 = 0; norm_num⟩]
    refine ⟨pt 1 (-1), ?_, 0, ?_, ?_⟩
    · show (pt 1 (-1) : EuclideanSpace ℝ (Fin 2)) 0 + (pt 1 (-1)) 1 = 0; norm_num
    · show (0 : EuclideanSpace ℝ (Fin 2)) 0 + (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0; norm_num
    · simp [ediag, pt]

/-! ## Constructing affine lines -/

/-- The affine line through `p₀` with direction spanned by the nonzero vector `v`. -/
def mkLine (v p₀ : EuclideanSpace ℝ (Fin 2)) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  AffineSubspace.mk' p₀ (Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin 2))))

@[simp] lemma mkLine_direction (v p₀ : EuclideanSpace ℝ (Fin 2)) :
    (mkLine v p₀).direction = Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin 2))) := by
  simp [mkLine]

lemma mkLine_finrank {v p₀ : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    finrank ℝ (mkLine v p₀).direction = 1 := by
  rw [mkLine_direction, finrank_span_singleton hv]

lemma mem_mkLine {v p₀ p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ mkLine v p₀ ↔ ∃ t : ℝ, t • v = p -ᵥ p₀ := by
  rw [mkLine, AffineSubspace.mem_mk']
  exact Submodule.mem_span_singleton

lemma ne_bot_of_finrank_one {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hdim : finrank ℝ ℓ.direction = 1) : ℓ ≠ ⊥ := by
  intro h
  rw [h, AffineSubspace.direction_bot] at hdim
  simp at hdim

lemma mkLine_ne_bot {v p₀ : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) : mkLine v p₀ ≠ ⊥ :=
  ne_bot_of_finrank_one (mkLine_finrank hv)

lemma xAxis_ne_bot : xAxis ≠ (⊥ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) := by
  apply ne_bot_of_finrank_one
  rw [xAxis_direction, finrank_span_e0]

lemma yAxis_ne_bot : yAxis ≠ (⊥ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) := by
  apply ne_bot_of_finrank_one
  rw [yAxis_direction, finrank_span_e1]

lemma linexy0_ne_bot : linexy0 ≠ (⊥ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) := by
  apply ne_bot_of_finrank_one
  rw [linexy0_direction, finrank_span_ediag]

lemma parallel_of_direction_eq {s t : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hs : s ≠ ⊥) (ht : t ≠ ⊥) (h : s.direction = t.direction) : s ∥ t := by
  rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
  exact ⟨h, by simp [hs, ht]⟩

/-- Membership in the span of an explicit vector, coordinate form. -/
lemma mem_span_e0e1_iff (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ Submodule.span ℝ ({e0 + e1} : Set (EuclideanSpace ℝ (Fin 2))) ↔ v 0 = v 1 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, rfl⟩; simp
  · intro hv; refine ⟨v 0, ?_⟩; ext i; fin_cases i <;> simp [hv]

lemma mem_span_2e0sube1_iff (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ Submodule.span ℝ ({(2:ℝ) • e0 - e1} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      v 0 + 2 * v 1 = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, rfl⟩; simp; ring
  · intro hv; refine ⟨-v 1, ?_⟩; ext i; fin_cases i <;> simp <;> linarith

lemma mem_span_e0sub2e1_iff (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ Submodule.span ℝ ({(e0 - 2 • e1)} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      2 * v 0 + v 1 = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, rfl⟩; simp; ring
  · intro hv; refine ⟨v 0, ?_⟩; ext i; fin_cases i <;> simp; linarith

lemma span_singleton_ne_of_not_mem {u v : EuclideanSpace ℝ (Fin 2)}
    (h : u ∉ Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin 2)))) :
    Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin 2))) ≠
      Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro heq
  apply h
  rw [← heq]
  exact Submodule.subset_span (Set.mem_singleton u)

/-! Vertical, horizontal and diagonal lines -/

lemma mem_vertLine (p : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    p ∈ mkLine e1 (pt c 0) ↔ p 0 = c := by
  rw [mem_mkLine]
  constructor
  · rintro ⟨t, ht⟩
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) ht
    simp [e1, pt] at h
    linarith
  · intro h
    refine ⟨p 1, ?_⟩
    ext i
    fin_cases i <;> simp [e1, pt, h]

lemma mem_horizLine (p : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    p ∈ mkLine e0 (pt 0 c) ↔ p 1 = c := by
  rw [mem_mkLine]
  constructor
  · rintro ⟨t, ht⟩
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) ht
    simp [e0, pt] at h
    linarith
  · intro h
    refine ⟨p 0, ?_⟩
    ext i
    fin_cases i <;> simp [e0, pt, h]

lemma mem_diagLine (p : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    p ∈ mkLine ediag (pt c 0) ↔ p 0 + p 1 = c := by
  rw [mem_mkLine]
  constructor
  · rintro ⟨t, ht⟩
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) ht
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) ht
    simp [ediag, pt] at h0 h1
    linarith
  · intro h
    refine ⟨p 0 - c, ?_⟩
    ext i
    fin_cases i <;> simp [ediag, pt] <;> linarith

lemma mem_slope1Line (p : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    p ∈ mkLine (e0 + e1) (pt 0 c) ↔ p 1 - p 0 = c := by
  rw [mem_mkLine]
  constructor
  · rintro ⟨t, ht⟩
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) ht
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) ht
    simp [e0, e1, pt] at h0 h1
    linarith
  · intro h
    refine ⟨p 0, ?_⟩
    ext i
    fin_cases i <;> simp [e0, e1, pt] <;> linarith

lemma mem_slope2Line (p : EuclideanSpace ℝ (Fin 2)) (K : ℝ) :
    p ∈ mkLine ((2:ℝ) • e0 - e1) (pt K 0) ↔ p 0 + 2 * p 1 = K := by
  rw [mem_mkLine]
  constructor
  · rintro ⟨t, ht⟩
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) ht
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) ht
    simp [e0, e1, pt] at h0 h1
    linarith
  · intro h
    refine ⟨-p 1, ?_⟩
    ext i
    fin_cases i <;> simp [e0, e1, pt] <;> linarith

lemma mem_slopeHalfLine (p : EuclideanSpace ℝ (Fin 2)) (K : ℝ) :
    p ∈ mkLine (e0 - 2 • e1) (pt 0 K) ↔ 2 * p 0 + p 1 = K := by
  rw [mem_mkLine]
  constructor
  · rintro ⟨t, ht⟩
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) ht
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) ht
    simp [e0, e1, pt] at h0 h1
    linarith
  · intro h
    refine ⟨p 0, ?_⟩
    ext i
    fin_cases i <;> simp [e0, e1, pt] <;> linarith

/-! Parallelism and sunny-ness of the constructed lines -/

lemma vertLine_parallel_yAxis (c : ℝ) : mkLine e1 (pt c 0) ∥ yAxis :=
  parallel_of_direction_eq (mkLine_ne_bot e1_ne_zero) yAxis_ne_bot (by rw [mkLine_direction, yAxis_direction])

lemma horizLine_parallel_xAxis (c : ℝ) : mkLine e0 (pt 0 c) ∥ xAxis :=
  parallel_of_direction_eq (mkLine_ne_bot e0_ne_zero) xAxis_ne_bot (by rw [mkLine_direction, xAxis_direction])

lemma diagLine_parallel_xy0 (c : ℝ) : mkLine ediag (pt c 0) ∥ linexy0 :=
  parallel_of_direction_eq (mkLine_ne_bot ediag_ne_zero) linexy0_ne_bot (by rw [mkLine_direction, linexy0_direction])

lemma not_sunny_of_parallel_xAxis {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (h : ℓ ∥ xAxis) : ¬ Sunny ℓ := fun hs => hs.1 h

lemma not_sunny_of_parallel_yAxis {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (h : ℓ ∥ yAxis) : ¬ Sunny ℓ := fun hs => hs.2.1 h

lemma not_sunny_of_parallel_xy0 {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (h : ℓ ∥ linexy0) : ¬ Sunny ℓ := fun hs => hs.2.2 h

lemma not_sunny_vertLine (c : ℝ) : ¬ Sunny (mkLine e1 (pt c 0)) :=
  not_sunny_of_parallel_yAxis (vertLine_parallel_yAxis c)

lemma not_sunny_horizLine (c : ℝ) : ¬ Sunny (mkLine e0 (pt 0 c)) :=
  not_sunny_of_parallel_xAxis (horizLine_parallel_xAxis c)

lemma not_sunny_diagLine (c : ℝ) : ¬ Sunny (mkLine ediag (pt c 0)) :=
  not_sunny_of_parallel_xy0 (diagLine_parallel_xy0 c)

lemma e0_add_e1_ne_zero : (e0 + e1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  intro h; have := congrArg (fun x => x 0) h; simp at this
lemma slope2_ne_zero : ((2:ℝ) • e0 - e1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  intro h; have := congrArg (fun x => x 0) h; simp at this
lemma slopeHalf_ne_zero : (e0 - 2 • e1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  intro h; have := congrArg (fun x => x 0) h; simp at this

lemma e0_add_e1_not_mem_span_e0 : (e0 + e1 : EuclideanSpace ℝ (Fin 2)) ∉ Submodule.span ℝ ({e0} : Set _) := by
  rw [mem_span_e0_iff]; simp

lemma e0_add_e1_not_mem_span_e1 : (e0 + e1 : EuclideanSpace ℝ (Fin 2)) ∉ Submodule.span ℝ ({e1} : Set _) := by
  rw [mem_span_e1_iff]; simp

lemma e0_add_e1_not_mem_span_ediag : (e0 + e1 : EuclideanSpace ℝ (Fin 2)) ∉ Submodule.span ℝ ({ediag} : Set _) := by
  rw [mem_span_ediag_iff]; simp

lemma slope2_not_mem_span_e0 : ((2:ℝ) • e0 - e1 : EuclideanSpace ℝ (Fin 2)) ∉ Submodule.span ℝ ({e0} : Set _) := by
  rw [mem_span_e0_iff]; simp

lemma slope2_not_mem_span_e1 : ((2:ℝ) • e0 - e1 : EuclideanSpace ℝ (Fin 2)) ∉ Submodule.span ℝ ({e1} : Set _) := by
  rw [mem_span_e1_iff]; simp

lemma slope2_not_mem_span_ediag : ((2:ℝ) • e0 - e1 : EuclideanSpace ℝ (Fin 2)) ∉ Submodule.span ℝ ({ediag} : Set _) := by
  rw [mem_span_ediag_iff]; norm_num

lemma slopeHalf_not_mem_span_e0 : (e0 - 2 • e1 : EuclideanSpace ℝ (Fin 2)) ∉ Submodule.span ℝ ({e0} : Set _) := by
  rw [mem_span_e0_iff]; simp

lemma slopeHalf_not_mem_span_e1 : (e0 - 2 • e1 : EuclideanSpace ℝ (Fin 2)) ∉ Submodule.span ℝ ({e1} : Set _) := by
  rw [mem_span_e1_iff]; simp

lemma slopeHalf_not_mem_span_ediag : (e0 - 2 • e1 : EuclideanSpace ℝ (Fin 2)) ∉ Submodule.span ℝ ({ediag} : Set _) := by
  rw [mem_span_ediag_iff]; norm_num

lemma sunny_slope1Line (c : ℝ) : Sunny (mkLine (e0 + e1) (pt 0 c)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hpar
    have hd := hpar.direction_eq
    rw [mkLine_direction, xAxis_direction] at hd
    exact span_singleton_ne_of_not_mem e0_add_e1_not_mem_span_e0 hd
  · intro hpar
    have hd := hpar.direction_eq
    rw [mkLine_direction, yAxis_direction] at hd
    exact span_singleton_ne_of_not_mem e0_add_e1_not_mem_span_e1 hd
  · intro hpar
    have hd := hpar.direction_eq
    rw [mkLine_direction, linexy0_direction] at hd
    exact span_singleton_ne_of_not_mem e0_add_e1_not_mem_span_ediag hd

lemma sunny_slope2Line (K : ℝ) : Sunny (mkLine ((2:ℝ) • e0 - e1) (pt K 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hpar
    have hd := hpar.direction_eq
    rw [mkLine_direction, xAxis_direction] at hd
    exact span_singleton_ne_of_not_mem slope2_not_mem_span_e0 hd
  · intro hpar
    have hd := hpar.direction_eq
    rw [mkLine_direction, yAxis_direction] at hd
    exact span_singleton_ne_of_not_mem slope2_not_mem_span_e1 hd
  · intro hpar
    have hd := hpar.direction_eq
    rw [mkLine_direction, linexy0_direction] at hd
    exact span_singleton_ne_of_not_mem slope2_not_mem_span_ediag hd

lemma sunny_slopeHalfLine (K : ℝ) : Sunny (mkLine (e0 - 2 • e1) (pt 0 K)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hpar
    have hd := hpar.direction_eq
    rw [mkLine_direction, xAxis_direction] at hd
    exact span_singleton_ne_of_not_mem slopeHalf_not_mem_span_e0 hd
  · intro hpar
    have hd := hpar.direction_eq
    rw [mkLine_direction, yAxis_direction] at hd
    exact span_singleton_ne_of_not_mem slopeHalf_not_mem_span_e1 hd
  · intro hpar
    have hd := hpar.direction_eq
    rw [mkLine_direction, linexy0_direction] at hd
    exact span_singleton_ne_of_not_mem slopeHalf_not_mem_span_ediag hd



/-! ## Geometric toolkit -/

abbrev Line := AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))

/-- The lattice point `(a, b)` for natural `a`, `b`. -/
def ptN (a b : ℕ) : EuclideanSpace ℝ (Fin 2) := pt (a : ℝ) (b : ℝ)

@[simp] lemma ptN_zero (a b : ℕ) : ptN a b 0 = (a : ℝ) := rfl
@[simp] lemma ptN_one (a b : ℕ) : ptN a b 1 = (b : ℝ) := rfl

lemma ptN_inj {a b c d : ℕ} (h : ptN a b = ptN c d) : a = c ∧ b = d := by
  have h' := pt_inj h
  exact ⟨Nat.cast_injective h'.1, Nat.cast_injective h'.2⟩

lemma ptN_nat_sub (n k b : ℕ) (hk : k ≤ n) :
    ptN (n - k) b = pt ((n : ℝ) - (k : ℝ)) (b : ℝ) := by
  have h : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk
  simp only [ptN, pt, h]

lemma direction_eq_span_vsub {ℓ : Line} (hdim : finrank ℝ ℓ.direction = 1)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ ℓ) (hq : q ∈ ℓ) (hne : p ≠ q) :
    ℓ.direction = Submodule.span ℝ ({q -ᵥ p} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hv : q -ᵥ p ∈ ℓ.direction := AffineSubspace.vsub_mem_direction hq hp
  have hvne : q -ᵥ p ≠ 0 := by
    intro h
    exact hne (vsub_eq_zero_iff_eq.mp h).symm
  have hle : Submodule.span ℝ ({q -ᵥ p} : Set (EuclideanSpace ℝ (Fin 2))) ≤ ℓ.direction := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact hv
  have hfr : finrank ℝ (Submodule.span ℝ ({q -ᵥ p} : Set (EuclideanSpace ℝ (Fin 2)))) = 1 :=
    finrank_span_singleton hvne
  exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hfr, hdim])).symm

/-- Two points with the same first coordinate on a line force the line to be vertical. -/
lemma parallel_yAxis_of_same_first {ℓ : Line} (hdim : finrank ℝ ℓ.direction = 1)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ ℓ) (hq : q ∈ ℓ) (hne : p ≠ q)
    (h0 : p 0 = q 0) : ℓ ∥ yAxis := by
  have hdir := direction_eq_span_vsub hdim hp hq hne
  have hvne : q -ᵥ p ≠ 0 := by
    intro h
    exact hne (vsub_eq_zero_iff_eq.mp h).symm
  have hv0 : (q -ᵥ p) 0 = 0 := by simp [h0]
  have hspan : Submodule.span ℝ ({q -ᵥ p} : Set (EuclideanSpace ℝ (Fin 2))) =
      Submodule.span ℝ ({e1} : Set (EuclideanSpace ℝ (Fin 2))) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact (mem_span_e1_iff _).mpr hv0
    · rw [finrank_span_singleton hvne, finrank_span_e1]
  rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
  exact ⟨by rw [hdir, hspan, yAxis_direction], by simp [ne_bot_of_finrank_one hdim, yAxis_ne_bot]⟩

/-- Two points with the same second coordinate on a line force the line to be horizontal. -/
lemma parallel_xAxis_of_same_second {ℓ : Line} (hdim : finrank ℝ ℓ.direction = 1)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ ℓ) (hq : q ∈ ℓ) (hne : p ≠ q)
    (h0 : p 1 = q 1) : ℓ ∥ xAxis := by
  have hdir := direction_eq_span_vsub hdim hp hq hne
  have hvne : q -ᵥ p ≠ 0 := by
    intro h
    exact hne (vsub_eq_zero_iff_eq.mp h).symm
  have hv0 : (q -ᵥ p) 1 = 0 := by simp [h0]
  have hspan : Submodule.span ℝ ({q -ᵥ p} : Set (EuclideanSpace ℝ (Fin 2))) =
      Submodule.span ℝ ({e0} : Set (EuclideanSpace ℝ (Fin 2))) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact (mem_span_e0_iff _).mpr hv0
    · rw [finrank_span_singleton hvne, finrank_span_e0]
  rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
  exact ⟨by rw [hdir, hspan, xAxis_direction], by simp [ne_bot_of_finrank_one hdim, xAxis_ne_bot]⟩

/-- A vertical line through `p` is the line `x = p 0`. -/
lemma eq_vert_of_mem {ℓ : Line} (hpar : ℓ ∥ yAxis) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ ℓ) : ℓ = mkLine e1 (pt (p 0) 0) := by
  have hd : ℓ.direction = (mkLine e1 (pt (p 0) 0)).direction := by
    rw [hpar.direction_eq, yAxis_direction, mkLine_direction]
  have hp' : p ∈ mkLine e1 (pt (p 0) 0) := (mem_vertLine p (p 0)).mpr rfl
  exact (AffineSubspace.eq_iff_direction_eq_of_mem hp hp').mpr hd

/-- A horizontal line through `p` is the line `y = p 1`. -/
lemma eq_horiz_of_mem {ℓ : Line} (hpar : ℓ ∥ xAxis) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ ℓ) : ℓ = mkLine e0 (pt 0 (p 1)) := by
  have hd : ℓ.direction = (mkLine e0 (pt 0 (p 1))).direction := by
    rw [hpar.direction_eq, xAxis_direction, mkLine_direction]
  have hp' : p ∈ mkLine e0 (pt 0 (p 1)) := (mem_horizLine p (p 1)).mpr rfl
  exact (AffineSubspace.eq_iff_direction_eq_of_mem hp hp').mpr hd

/-- A line parallel to `x + y = 0` through `p` is the line `x + y = p 0 + p 1`. -/
lemma eq_diag_of_mem {ℓ : Line} (hpar : ℓ ∥ linexy0) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ ℓ) : ℓ = mkLine ediag (pt (p 0 + p 1) 0) := by
  have hd : ℓ.direction = (mkLine ediag (pt (p 0 + p 1) 0)).direction := by
    rw [hpar.direction_eq, linexy0_direction, mkLine_direction]
  have hp' : p ∈ mkLine ediag (pt (p 0 + p 1) 0) := (mem_diagLine p (p 0 + p 1)).mpr rfl
  exact (AffineSubspace.eq_iff_direction_eq_of_mem hp hp').mpr hd

/-- A line containing two distinct points of the hypotenuse `x + y = D` is the hypotenuse. -/
lemma eq_diag_of_two_hyp_mem {ℓ : Line} (hdim : finrank ℝ ℓ.direction = 1)
    {p q : EuclideanSpace ℝ (Fin 2)} {D : ℝ}
    (hp : p ∈ ℓ) (hq : q ∈ ℓ) (hne : p ≠ q)
    (hpD : p 0 + p 1 = D) (hqD : q 0 + q 1 = D) :
    ℓ = mkLine ediag (pt D 0) := by
  have hdir := direction_eq_span_vsub hdim hp hq hne
  have hvne : q -ᵥ p ≠ 0 := by
    intro h
    exact hne (vsub_eq_zero_iff_eq.mp h).symm
  have hvsum : (q -ᵥ p) 0 + (q -ᵥ p) 1 = 0 := by
    simp
    linarith
  have hspan : Submodule.span ℝ ({q -ᵥ p} : Set (EuclideanSpace ℝ (Fin 2))) =
      Submodule.span ℝ ({ediag} : Set (EuclideanSpace ℝ (Fin 2))) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact (mem_span_ediag_iff _).mpr hvsum
    · rw [finrank_span_singleton hvne, finrank_span_ediag]
  have hd : ℓ.direction = (mkLine ediag (pt D 0)).direction := by
    rw [hdir, hspan, mkLine_direction]
  have hp' : p ∈ mkLine ediag (pt D 0) := (mem_diagLine p D).mpr hpD
  exact (AffineSubspace.eq_iff_direction_eq_of_mem hp hp').mpr hd

/-- If a line through `(x,b)` and `(a,y)`, with `x < a`, `y < b`, stays inside the triangle
`x' ≥ x`, `y' ≥ y` and both endpoint sums are `< d`, then it misses the hypotenuse `x' + y' = d`. -/
lemma line_sum_lt {ℓ : Line} (hdim : finrank ℝ ℓ.direction = 1)
    {x y a b d : ℝ} (hxa : x < a) (hyb : y < b)
    (hp : pt x b ∈ ℓ) (hq : pt a y ∈ ℓ)
    (hxb : x + b < d) (hay : a + y < d) :
    ∀ r ∈ ℓ, x ≤ r 0 → y ≤ r 1 → r 0 + r 1 < d := by
  have hne : pt x b ≠ pt a y := by
    intro h
    exact (ne_of_lt hxa) (pt_inj h).1
  have hdir := direction_eq_span_vsub hdim hp hq hne
  intro r hr hrx hry
  have hrv : r -ᵥ pt x b ∈ ℓ.direction := AffineSubspace.vsub_mem_direction hr hp
  rw [hdir, Submodule.mem_span_singleton] at hrv
  obtain ⟨t, ht⟩ := hrv
  have h0 : r 0 - x = t * (a - x) := by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) ht
    simp [pt] at hc
    linarith
  have h1 : r 1 - b = t * (y - b) := by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) ht
    simp [pt] at hc
    linarith
  have ht0 : 0 ≤ t := by nlinarith [h0, hrx, hxa]
  have ht1 : t ≤ 1 := by nlinarith [h1, hry, hyb]
  have hsum : r 0 + r 1 = (1 - t) * (x + b) + t * (a + y) := by
    have e0 : r 0 = x + t * (a - x) := by linarith
    have e1 : r 1 = b + t * (y - b) := by linarith
    rw [e0, e1]
    ring
  rcases lt_or_eq_of_le ht1 with ht1' | ht1'
  · have hpos : 0 < 1 - t := by linarith
    have hA : (1 - t) * (x + b) < (1 - t) * d := mul_lt_mul_of_pos_left hxb hpos
    have hB : t * (a + y) ≤ t * d := mul_le_mul_of_nonneg_left hay.le ht0
    linarith
  · have hpos : 0 < t := by linarith
    have hA : (1 - t) * (x + b) ≤ (1 - t) * d := mul_le_mul_of_nonneg_left hxb.le (by linarith)
    have hB : t * (a + y) < t * d := mul_lt_mul_of_pos_left hay hpos
    linarith


/-! ## Index sets and their cardinalities -/

/-- Row index set: the `b` with `(a, b)` in the triangle. -/
def rowIdx (Y D a : ℕ) : Finset ℕ := Finset.Icc Y (D - a)
/-- Column index set. -/
def colIdx (X D b : ℕ) : Finset ℕ := Finset.Icc X (D - b)
/-- Left side index set (points `(X, b)`). -/
def lftIdx (X Y D : ℕ) : Finset ℕ := Finset.Icc Y (D - X)
/-- Bottom side index set (points `(a, Y)`). -/
def btmIdx (X Y D : ℕ) : Finset ℕ := Finset.Icc X (D - Y)
/-- Hypotenuse index set (points `(a, D - a)`). -/
def hypIdx (X Y D : ℕ) : Finset ℕ := Finset.Icc X (D - Y)

lemma rowIdx_card {Y D a : ℕ} (h : Y ≤ D - a) : (rowIdx Y D a).card = D - a - Y + 1 := by
  rw [rowIdx, Nat.card_Icc]; omega

lemma colIdx_card {X D b : ℕ} (h : X ≤ D - b) : (colIdx X D b).card = D - b - X + 1 := by
  rw [colIdx, Nat.card_Icc]; omega

lemma lftIdx_card {X Y D : ℕ} (h : Y ≤ D - X) : (lftIdx X Y D).card = D - X - Y + 1 := by
  rw [lftIdx, Nat.card_Icc]; omega

lemma btmIdx_card {X Y D : ℕ} (h : X ≤ D - Y) : (btmIdx X Y D).card = D - Y - X + 1 := by
  rw [btmIdx, Nat.card_Icc]; omega

lemma hypIdx_card {X Y D : ℕ} (h : X ≤ D - Y) : (hypIdx X Y D).card = D - Y - X + 1 := by
  rw [hypIdx, Nat.card_Icc]; omega

/-- An injective map from a finite index set into `L` whose image has full cardinality is
surjective onto `L`. -/
lemma image_eq_of_card_eq {α : Type*} (idx : Finset α) (g : α → Line) (L : Finset Line)
    (hmem : ∀ c ∈ idx, g c ∈ L) (hinj : (idx : Set α).InjOn g)
    (hcard : idx.card = L.card) : ∀ l ∈ L, ∃ c ∈ idx, g c = l := by
  have himg_sub : idx.image g ⊆ L := by
    intro l hl
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hl
    exact hmem c hc
  have himg_card : (idx.image g).card = idx.card := Finset.card_image_of_injOn hinj
  have himg_eq : idx.image g = L :=
    Finset.eq_of_subset_of_card_le himg_sub (by rw [himg_card, hcard])
  intro l hl
  rw [← himg_eq] at hl
  obtain ⟨c, hc, hgc⟩ := Finset.mem_image.mp hl
  exact ⟨c, hc, hgc⟩

/-! ## Row and column counting -/

/-- The number of points in row `a` is at most the number of non-vertical lines, provided the
vertical line `x = a` itself is absent. -/
lemma row_card_le_nonvert {X Y D a : ℕ} {L : Finset Line}
    (hdim : ∀ l ∈ L, finrank ℝ l.direction = 1)
    (hcover : ∀ a b : ℕ, X ≤ a → Y ≤ b → a + b ≤ D → ∃ l ∈ L, ptN a b ∈ l)
    (haX : X ≤ a) (haD : a ≤ D - Y) (hYD : Y ≤ D - a)
    (hnovert : mkLine e1 (pt (a : ℝ) 0) ∉ L) :
    D - a - Y + 1 ≤ (L.filter (fun l => ¬ l ∥ yAxis)).card := by
  classical
  let g : ℕ → Line := fun b => if h : ∃ l ∈ L, ptN a b ∈ l then h.choose else ⊥
  have hg : ∀ b ∈ rowIdx Y D a, g b ∈ L ∧ ptN a b ∈ g b := by
    intro b hb
    have hbY : Y ≤ b := (Finset.mem_Icc.mp (by simpa [rowIdx] using hb)).1
    have hbD : b ≤ D - a := (Finset.mem_Icc.mp (by simpa [rowIdx] using hb)).2
    have hab : a + b ≤ D := by omega
    have hex : ∃ l ∈ L, ptN a b ∈ l := hcover a b haX hbY hab
    have hdef : g b = hex.choose := by
      simp only [g]
      exact dif_pos hex
    rw [hdef]
    exact hex.choose_spec
  have hmem : ∀ b ∈ rowIdx Y D a, g b ∈ L.filter (fun l => ¬ l ∥ yAxis) := by
    intro b hb
    refine Finset.mem_filter.mpr ⟨(hg b hb).1, ?_⟩
    intro hpar
    have hdim' : finrank ℝ (g b).direction = 1 := hdim (g b) (hg b hb).1
    have heq := eq_vert_of_mem hpar (hg b hb).2
    have hga : g b = mkLine e1 (pt (a : ℝ) 0) := by
      rw [heq]
      rfl
    exact hnovert (hga ▸ (hg b hb).1)
  have hinj : (rowIdx Y D a : Set ℕ).InjOn g := by
    intro b hb b' hb' heq
    by_contra hne
    have h1 : ptN a b ∈ g b := (hg b hb).2
    have h2 : ptN a b' ∈ g b' := (hg b' hb').2
    rw [heq] at h1
    have hne' : ptN a b ≠ ptN a b' := by
      intro h
      exact hne (ptN_inj h).2
    have hsame : (ptN a b) 0 = (ptN a b') 0 := rfl
    have hpar := parallel_yAxis_of_same_first (hdim (g b') (hg b' hb').1) h1 h2 hne' hsame
    exact (Finset.mem_filter.mp (hmem b' hb')).2 hpar
  have hle := Finset.card_le_card_of_injOn g (fun b hb => hmem b hb) hinj
  rwa [rowIdx_card hYD] at hle

/-- The number of points in column `b` is at most the number of non-horizontal lines, provided the
horizontal line `y = b` itself is absent. -/
lemma col_card_le_nonhoriz {X Y D b : ℕ} {L : Finset Line}
    (hdim : ∀ l ∈ L, finrank ℝ l.direction = 1)
    (hcover : ∀ a b : ℕ, X ≤ a → Y ≤ b → a + b ≤ D → ∃ l ∈ L, ptN a b ∈ l)
    (hbY : Y ≤ b) (hbD : b ≤ D - X) (hXD : X ≤ D - b)
    (hnohoriz : mkLine e0 (pt 0 (b : ℝ)) ∉ L) :
    D - b - X + 1 ≤ (L.filter (fun l => ¬ l ∥ xAxis)).card := by
  classical
  let g : ℕ → Line := fun a => if h : ∃ l ∈ L, ptN a b ∈ l then h.choose else ⊥
  have hg : ∀ a ∈ colIdx X D b, g a ∈ L ∧ ptN a b ∈ g a := by
    intro a ha
    have haX : X ≤ a := (Finset.mem_Icc.mp (by simpa [colIdx] using ha)).1
    have haD : a ≤ D - b := (Finset.mem_Icc.mp (by simpa [colIdx] using ha)).2
    have hab : a + b ≤ D := by omega
    have hex : ∃ l ∈ L, ptN a b ∈ l := hcover a b haX hbY hab
    have hdef : g a = hex.choose := by
      simp only [g]
      exact dif_pos hex
    rw [hdef]
    exact hex.choose_spec
  have hmem : ∀ a ∈ colIdx X D b, g a ∈ L.filter (fun l => ¬ l ∥ xAxis) := by
    intro a ha
    refine Finset.mem_filter.mpr ⟨(hg a ha).1, ?_⟩
    intro hpar
    have heq := eq_horiz_of_mem hpar (hg a ha).2
    have hga : g a = mkLine e0 (pt 0 (b : ℝ)) := by
      rw [heq]
      rfl
    exact hnohoriz (hga ▸ (hg a ha).1)
  have hinj : (colIdx X D b : Set ℕ).InjOn g := by
    intro a ha a' ha' heq
    by_contra hne
    have h1 : ptN a b ∈ g a := (hg a ha).2
    have h2 : ptN a' b ∈ g a' := (hg a' ha').2
    rw [heq] at h1
    have hne' : ptN a b ≠ ptN a' b := by
      intro h
      exact hne (ptN_inj h).1
    have hsame : (ptN a b) 1 = (ptN a' b) 1 := rfl
    have hpar := parallel_xAxis_of_same_second (hdim (g a') (hg a' ha').1) h1 h2 hne' hsame
    exact (Finset.mem_filter.mp (hmem a' ha')).2 hpar
  have hle := Finset.card_le_card_of_injOn g (fun a ha => hmem a ha) hinj
  rwa [colIdx_card hXD] at hle


/-! ## The left side, bottom side and hypotenuse -/

/-- Every point of the left side is covered, and at most one line of `L` passes through it. -/
lemma lft_structure {X Y D : ℕ} {L : Finset Line}
    (hcard : L.card + X + Y = D + 1)
    (hXY : X + Y ≤ D)
    (hY : Y ≤ D - X)
    (hdim : ∀ l ∈ L, finrank ℝ l.direction = 1)
    (hcover : ∀ a b : ℕ, X ≤ a → Y ≤ b → a + b ≤ D → ∃ l ∈ L, ptN a b ∈ l)
    (hnv : ∀ l ∈ L, ¬ l ∥ yAxis) :
    (∀ l ∈ L, ∃ b ∈ lftIdx X Y D, ptN X b ∈ l) ∧
    (∀ b ∈ lftIdx X Y D, ∀ l₁ ∈ L, ∀ l₂ ∈ L, ptN X b ∈ l₁ → ptN X b ∈ l₂ → l₁ = l₂) := by
  classical
  let g : ℕ → Line := fun b => if h : ∃ l ∈ L, ptN X b ∈ l then h.choose else ⊥
  have hg : ∀ b ∈ lftIdx X Y D, g b ∈ L ∧ ptN X b ∈ g b := by
    intro b hb
    have hbY : Y ≤ b := (Finset.mem_Icc.mp (by simpa [lftIdx] using hb)).1
    have hbD : b ≤ D - X := (Finset.mem_Icc.mp (by simpa [lftIdx] using hb)).2
    have hab : X + b ≤ D := by omega
    have hex : ∃ l ∈ L, ptN X b ∈ l := hcover X b (le_refl X) hbY hab
    have hdef : g b = hex.choose := by simp only [g]; exact dif_pos hex
    rw [hdef]; exact hex.choose_spec
  have hinj : (lftIdx X Y D : Set ℕ).InjOn g := by
    intro b hb b' hb' heq
    by_contra hne
    have h1 : ptN X b ∈ g b := (hg b hb).2
    have h2 : ptN X b' ∈ g b' := (hg b' hb').2
    rw [heq] at h1
    have hne' : ptN X b ≠ ptN X b' := by intro h; exact hne (ptN_inj h).2
    have hsame : (ptN X b) 0 = (ptN X b') 0 := rfl
    exact (hnv (g b') (hg b' hb').1)
      (parallel_yAxis_of_same_first (hdim (g b') (hg b' hb').1) h1 h2 hne' hsame)
  have hLcard : L.card = D - X - Y + 1 := by omega
  have hidxcard : (lftIdx X Y D).card = L.card := by rw [lftIdx_card hY, hLcard]
  have himg := image_eq_of_card_eq (lftIdx X Y D) g L (fun c hc => (hg c hc).1) hinj hidxcard
  constructor
  · intro l hl
    obtain ⟨c, hc, hgc⟩ := himg l hl
    exact ⟨c, hc, by rw [← hgc]; exact (hg c hc).2⟩
  · intro b hb l₁ hl₁ l₂ hl₂ h1 h2
    obtain ⟨c₁, hc₁, hgc₁⟩ := himg l₁ hl₁
    obtain ⟨c₂, hc₂, hgc₂⟩ := himg l₂ hl₂
    have hm1 : ptN X c₁ ∈ l₁ := by rw [← hgc₁]; exact (hg c₁ hc₁).2
    have hm2 : ptN X c₂ ∈ l₂ := by rw [← hgc₂]; exact (hg c₂ hc₂).2
    have hc1 : c₁ = b := by
      by_contra hne
      have hq : ptN X c₁ ≠ ptN X b := by intro h; exact hne (ptN_inj h).2
      exact (hnv l₁ hl₁) (parallel_yAxis_of_same_first (hdim l₁ hl₁) hm1 h1 hq (by simp))
    have hc2 : c₂ = b := by
      by_contra hne
      have hq : ptN X c₂ ≠ ptN X b := by intro h; exact hne (ptN_inj h).2
      exact (hnv l₂ hl₂) (parallel_yAxis_of_same_first (hdim l₂ hl₂) hm2 h2 hq (by simp))
    rw [← hgc₁, hc1, ← hgc₂, hc2]

/-- Every point of the bottom side is covered, and at most one line of `L` passes through it. -/
lemma btm_structure {X Y D : ℕ} {L : Finset Line}
    (hcard : L.card + X + Y = D + 1)
    (hXY : X + Y ≤ D)
    (hX : X ≤ D - Y)
    (hdim : ∀ l ∈ L, finrank ℝ l.direction = 1)
    (hcover : ∀ a b : ℕ, X ≤ a → Y ≤ b → a + b ≤ D → ∃ l ∈ L, ptN a b ∈ l)
    (hnh : ∀ l ∈ L, ¬ l ∥ xAxis) :
    (∀ l ∈ L, ∃ a ∈ btmIdx X Y D, ptN a Y ∈ l) ∧
    (∀ a ∈ btmIdx X Y D, ∀ l₁ ∈ L, ∀ l₂ ∈ L, ptN a Y ∈ l₁ → ptN a Y ∈ l₂ → l₁ = l₂) := by
  classical
  let g : ℕ → Line := fun a => if h : ∃ l ∈ L, ptN a Y ∈ l then h.choose else ⊥
  have hg : ∀ a ∈ btmIdx X Y D, g a ∈ L ∧ ptN a Y ∈ g a := by
    intro a ha
    have haX : X ≤ a := (Finset.mem_Icc.mp (by simpa [btmIdx] using ha)).1
    have haD : a ≤ D - Y := (Finset.mem_Icc.mp (by simpa [btmIdx] using ha)).2
    have hab : a + Y ≤ D := by omega
    have hex : ∃ l ∈ L, ptN a Y ∈ l := hcover a Y haX (le_refl Y) hab
    have hdef : g a = hex.choose := by simp only [g]; exact dif_pos hex
    rw [hdef]; exact hex.choose_spec
  have hinj : (btmIdx X Y D : Set ℕ).InjOn g := by
    intro a ha a' ha' heq
    by_contra hne
    have h1 : ptN a Y ∈ g a := (hg a ha).2
    have h2 : ptN a' Y ∈ g a' := (hg a' ha').2
    rw [heq] at h1
    have hne' : ptN a Y ≠ ptN a' Y := by intro h; exact hne (ptN_inj h).1
    have hsame : (ptN a Y) 1 = (ptN a' Y) 1 := rfl
    exact (hnh (g a') (hg a' ha').1)
      (parallel_xAxis_of_same_second (hdim (g a') (hg a' ha').1) h1 h2 hne' hsame)
  have hLcard : L.card = D - Y - X + 1 := by omega
  have hidxcard : (btmIdx X Y D).card = L.card := by rw [btmIdx_card hX, hLcard]
  have himg := image_eq_of_card_eq (btmIdx X Y D) g L (fun c hc => (hg c hc).1) hinj hidxcard
  constructor
  · intro l hl
    obtain ⟨c, hc, hgc⟩ := himg l hl
    exact ⟨c, hc, by rw [← hgc]; exact (hg c hc).2⟩
  · intro a ha l₁ hl₁ l₂ hl₂ h1 h2
    obtain ⟨c₁, hc₁, hgc₁⟩ := himg l₁ hl₁
    obtain ⟨c₂, hc₂, hgc₂⟩ := himg l₂ hl₂
    have hm1 : ptN c₁ Y ∈ l₁ := by rw [← hgc₁]; exact (hg c₁ hc₁).2
    have hm2 : ptN c₂ Y ∈ l₂ := by rw [← hgc₂]; exact (hg c₂ hc₂).2
    have hc1 : c₁ = a := by
      by_contra hne
      have hq : ptN c₁ Y ≠ ptN a Y := by intro h; exact hne (ptN_inj h).1
      exact (hnh l₁ hl₁) (parallel_xAxis_of_same_second (hdim l₁ hl₁) hm1 h1 hq (by simp))
    have hc2 : c₂ = a := by
      by_contra hne
      have hq : ptN c₂ Y ≠ ptN a Y := by intro h; exact hne (ptN_inj h).1
      exact (hnh l₂ hl₂) (parallel_xAxis_of_same_second (hdim l₂ hl₂) hm2 h2 hq (by simp))
    rw [← hgc₁, hc1, ← hgc₂, hc2]


/-- Every line of the core configuration meets the hypotenuse. -/
lemma hyp_meet {X Y D : ℕ} {L : Finset Line}
    (hcard : L.card + X + Y = D + 1)
    (hXY : X + Y ≤ D)
    (hX : X ≤ D - Y)
    (hdim : ∀ l ∈ L, finrank ℝ l.direction = 1)
    (hcover : ∀ a b : ℕ, X ≤ a → Y ≤ b → a + b ≤ D → ∃ l ∈ L, ptN a b ∈ l)
    (hnd : ∀ l ∈ L, l ≠ mkLine ediag (pt (D : ℝ) 0)) :
    ∀ l ∈ L, ∃ c ∈ hypIdx X Y D, ptN c (D - c) ∈ l := by
  classical
  let g : ℕ → Line := fun c => if h : ∃ l ∈ L, ptN c (D - c) ∈ l then h.choose else ⊥
  have hg : ∀ c ∈ hypIdx X Y D, g c ∈ L ∧ ptN c (D - c) ∈ g c := by
    intro c hc
    have hcX : X ≤ c := (Finset.mem_Icc.mp (by simpa [hypIdx] using hc)).1
    have hcD : c ≤ D - Y := (Finset.mem_Icc.mp (by simpa [hypIdx] using hc)).2
    have hcD' : c ≤ D := by omega
    have hYD : Y ≤ D - c := by omega
    have hsum : c + (D - c) = D := by omega
    have hex : ∃ l ∈ L, ptN c (D - c) ∈ l := hcover c (D - c) hcX hYD (le_of_eq hsum)
    have hdef : g c = hex.choose := by simp only [g]; exact dif_pos hex
    rw [hdef]; exact hex.choose_spec
  have hinj : (hypIdx X Y D : Set ℕ).InjOn g := by
    intro c hc c' hc' heq
    by_contra hne
    have h1 : ptN c (D - c) ∈ g c := (hg c hc).2
    have h2 : ptN c' (D - c') ∈ g c' := (hg c' hc').2
    rw [heq] at h1
    have hne' : ptN c (D - c) ≠ ptN c' (D - c') := by
      intro h; exact hne (ptN_inj h).1
    have hcD : c ≤ D := by
      have := (Finset.mem_Icc.mp (by simpa [hypIdx] using hc)).2; omega
    have hc'D : c' ≤ D := by
      have := (Finset.mem_Icc.mp (by simpa [hypIdx] using hc')).2; omega
    have hs1 : (ptN c (D - c)) 0 + (ptN c (D - c)) 1 = (D : ℝ) := by
      have hcs : ((D - c : ℕ) : ℝ) = (D : ℝ) - (c : ℝ) := Nat.cast_sub hcD
      simp only [ptN_zero, ptN_one, hcs]
      ring
    have hs2 : (ptN c' (D - c')) 0 + (ptN c' (D - c')) 1 = (D : ℝ) := by
      have hcs : ((D - c' : ℕ) : ℝ) = (D : ℝ) - (c' : ℝ) := Nat.cast_sub hc'D
      simp only [ptN_zero, ptN_one, hcs]
      ring
    have := eq_diag_of_two_hyp_mem (hdim (g c') (hg c' hc').1) h1 h2 hne' hs1 hs2
    exact hnd (g c') (hg c' hc').1 this
  have hLcard : L.card = D - Y - X + 1 := by omega
  have hidxcard : (hypIdx X Y D).card = L.card := by rw [hypIdx_card hX, hLcard]
  have himg := image_eq_of_card_eq (hypIdx X Y D) g L (fun c hc => (hg c hc).1) hinj hidxcard
  intro l hl
  obtain ⟨c, hc, hgc⟩ := himg l hl
  exact ⟨c, hc, by rw [← hgc]; exact (hg c hc).2⟩

/-- In the core configuration, any line through a point of the hypotenuse passes through one of
the three special points `A = (X,Y)`, `B = (X, D-X)`, `C = (D-Y, Y)`. -/
lemma core_trichotomy {X Y D : ℕ} {L : Finset Line} {l : Line}
    (hcard : L.card + X + Y = D + 1) (hXY : X + Y ≤ D)
    (hdimL : ∀ l ∈ L, finrank ℝ l.direction = 1)
    (hcover : ∀ a b : ℕ, X ≤ a → Y ≤ b → a + b ≤ D → ∃ l ∈ L, ptN a b ∈ l)
    (hnv : ∀ l ∈ L, ¬ l ∥ yAxis) (hnh : ∀ l ∈ L, ¬ l ∥ xAxis)
    (hnd : ∀ l ∈ L, l ≠ mkLine ediag (pt (D : ℝ) 0))
    (hl : l ∈ L) :
    ptN X Y ∈ l ∨ ptN X (D - X) ∈ l ∨ ptN (D - Y) Y ∈ l := by
  have hY : Y ≤ D - X := by omega
  have hX : X ≤ D - Y := by omega
  obtain ⟨hm, hu⟩ := lft_structure hcard hXY hY hdimL hcover hnv
  obtain ⟨bm, bu⟩ := btm_structure hcard hXY hX hdimL hcover hnh
  obtain ⟨a, ha, hpa⟩ := bm l hl
  obtain ⟨b, hb, hpb⟩ := hm l hl
  have haX : X ≤ a := (Finset.mem_Icc.mp (by simpa [btmIdx] using ha)).1
  have haD : a ≤ D - Y := (Finset.mem_Icc.mp (by simpa [btmIdx] using ha)).2
  have hbY : Y ≤ b := (Finset.mem_Icc.mp (by simpa [lftIdx] using hb)).1
  have hbD : b ≤ D - X := (Finset.mem_Icc.mp (by simpa [lftIdx] using hb)).2
  rcases lt_or_eq_of_le haX with haX' | haX'
  · rcases lt_or_eq_of_le hbY with hbY' | hbY'
    · -- a > X, b > Y
      by_cases hbD' : b < D - X
      · by_cases haD' : a < D - Y
        · exfalso
          have hxa : (X : ℝ) < (a : ℝ) := by exact_mod_cast haX'
          have hyb : (Y : ℝ) < (b : ℝ) := by exact_mod_cast hbY'
          have hxb : (X : ℝ) + (b : ℝ) < (D : ℝ) := by
            have : X + b < D := by omega
            exact_mod_cast this
          have hay : (a : ℝ) + (Y : ℝ) < (D : ℝ) := by
            have : a + Y < D := by omega
            exact_mod_cast this
          obtain ⟨c, hc, hpc⟩ := hyp_meet hcard hXY hX hdimL hcover hnd l hl
          have hcX : X ≤ c := (Finset.mem_Icc.mp (by simpa [hypIdx] using hc)).1
          have hcD : c ≤ D - Y := (Finset.mem_Icc.mp (by simpa [hypIdx] using hc)).2
          have hcD' : c ≤ D := by
            have hDY : D - Y ≤ D := Nat.sub_le _ _; omega
          have hlt := line_sum_lt (hdimL l hl) hxa hyb hpb hpa hxb hay
            (ptN c (D - c)) hpc (by show (X : ℝ) ≤ (c : ℝ); exact_mod_cast hcX) (by
              show (Y : ℝ) ≤ ((D - c : ℕ) : ℝ)
              have hcY : c + Y ≤ D := by
                have hYle : Y ≤ D := by omega
                calc c + Y ≤ (D - Y) + Y := Nat.add_le_add_right hcD Y
                  _ = D := Nat.sub_add_cancel hYle
              have : Y ≤ D - c := by omega
              exact_mod_cast this)
          have hsum : (ptN c (D - c)) 0 + (ptN c (D - c)) 1 = (D : ℝ) := by
            have hcs : ((D - c : ℕ) : ℝ) = (D : ℝ) - (c : ℝ) := Nat.cast_sub hcD'
            simp only [ptN_zero, ptN_one, hcs]
            ring
          linarith
        · have ha_eq : a = D - Y := by omega
          exact Or.inr (Or.inr (by rw [← ha_eq]; exact hpa))
      · have hb_eq : b = D - X := by omega
        exact Or.inr (Or.inl (by rw [← hb_eq]; exact hpb))
    · -- b = Y, a > X: horizontal
      exfalso
      have hne : ptN X Y ≠ ptN a Y := by
        intro h; have := (ptN_inj h).1; omega
      exact hnh l hl (parallel_xAxis_of_same_second (hdimL l hl) (by rw [hbY']; exact hpb) hpa hne (by simp))
  · -- a = X
    rcases lt_or_eq_of_le hbY with hbY' | hbY'
    · -- a = X, b > Y: vertical
      exfalso
      have hne : ptN X Y ≠ ptN X b := by
        intro h; have := (ptN_inj h).2; omega
      exact hnv l hl (parallel_yAxis_of_same_first (hdimL l hl) (by rw [haX']; exact hpa) hpb hne (by simp))
    · -- a = X, b = Y: A
      exact Or.inl (by rw [← haX'] at hpa; exact hpa)


/-- The core of the impossibility proof: a configuration with no vertical, horizontal or diagonal
line has `0`, `1` or `3` lines, all of them sunny. -/
lemma core_aux {X Y D : ℕ} {L : Finset Line}
    (hcard : L.card + X + Y = D + 1)
    (hdim : ∀ l ∈ L, finrank ℝ l.direction = 1)
    (hcover : ∀ a b : ℕ, X ≤ a → Y ≤ b → a + b ≤ D → ∃ l ∈ L, ptN a b ∈ l)
    (hnv : ∀ l ∈ L, ¬ l ∥ yAxis)
    (hnh : ∀ l ∈ L, ¬ l ∥ xAxis)
    (hnd : ∀ l ∈ L, l ≠ mkLine ediag (pt (D : ℝ) 0)) :
    (L.filter Sunny).card = L.card ∧ L.card ∈ ({0, 1, 3} : Set ℕ) := by
  classical
  rcases Nat.eq_zero_or_pos L.card with h0 | hpos
  · have hL : L = ∅ := Finset.card_eq_zero.mp h0
    simp [hL]
  have hXY : X + Y ≤ D := by omega
  have hX : X ≤ D - Y := by omega
  have hY : Y ≤ D - X := by omega
  have hsunnyd : ∀ l ∈ L, Sunny l := by
    intro l hl
    refine ⟨hnh l hl, hnv l hl, ?_⟩
    intro hpar
    obtain ⟨c, hc, hpc⟩ := hyp_meet hcard hXY hX hdim hcover hnd l hl
    have hcD : c ≤ D := by
      have := (Finset.mem_Icc.mp (by simpa [hypIdx] using hc)).2
      have hDY : D - Y ≤ D := Nat.sub_le _ _; omega
    have hs : (ptN c (D - c)) 0 + (ptN c (D - c)) 1 = (D : ℝ) := by
      have hcs : ((D - c : ℕ) : ℝ) = (D : ℝ) - (c : ℝ) := Nat.cast_sub hcD
      simp only [ptN_zero, ptN_one, hcs]
      ring
    have heq := eq_diag_of_mem hpar hpc
    rw [hs] at heq
    exact hnd l hl heq
  have hfilter : (L.filter Sunny).card = L.card := by
    rw [Finset.filter_eq_self.mpr hsunnyd]
  refine ⟨hfilter, ?_⟩
  -- cardinality is 0, 1 or 3
  rcases Nat.lt_or_ge L.card 2 with h2 | h2
  · have h1 : L.card = 1 := by omega
    simp [h1]
  rcases Nat.lt_or_ge L.card 3 with h3 | h3
  · -- L.card = 2 is impossible
    exfalso
    have hc2 : L.card = 2 := by omega
    have hD : D = X + Y + 1 := by omega
    obtain ⟨lA, hlA, hA⟩ := hcover X Y (le_refl X) (le_refl Y) (by omega)
    obtain ⟨c, hc, hpc⟩ := hyp_meet hcard hXY hX hdim hcover hnd lA hlA
    have hcX : X ≤ c := (Finset.mem_Icc.mp (by simpa [hypIdx] using hc)).1
    have hcDY : c ≤ D - Y := (Finset.mem_Icc.mp (by simpa [hypIdx] using hc)).2
    have hc2' : c = X ∨ c = X + 1 := by omega
    rcases hc2' with hcX' | hcX'
    · have hne : ptN X Y ≠ ptN X (D - X) := by
        intro h
        have h2' := (ptN_inj h).2
        omega
      have hpar := parallel_yAxis_of_same_first (hdim lA hlA) hA (hcX' ▸ hpc) hne (by simp)
      exact hnv lA hlA hpar
    · have hne : ptN X Y ≠ ptN (X + 1) (D - (X + 1)) := by
        intro h
        have h2' := (ptN_inj h).1
        omega
      have hsame : (ptN X Y) 1 = (ptN (X + 1) (D - (X + 1))) 1 := by
        show (Y : ℝ) = ((D - (X + 1) : ℕ) : ℝ)
        rw [show D - (X + 1) = Y by omega]
      have hpar := parallel_xAxis_of_same_second (hdim lA hlA) hA (hcX' ▸ hpc) hne hsame
      exact hnh lA hlA hpar
  · -- 3 ≤ L.card; the three special lines cover everything
    obtain ⟨lA, hlA, hA⟩ := hcover X Y (le_refl X) (le_refl Y) (by omega)
    obtain ⟨lB, hlB, hB⟩ := hcover X (D - X) (le_refl X) (by omega) (by omega)
    obtain ⟨lC, hlC, hC⟩ := hcover (D - Y) Y (by omega) (le_refl Y) (by omega)
    have hlft := (lft_structure hcard hXY hY hdim hcover hnv)
    have hbtm := (btm_structure hcard hXY hX hdim hcover hnh)
    have hsub : L ⊆ ({lA, lB, lC} : Finset Line) := by
      intro l hl
      rcases core_trichotomy hcard hXY hdim hcover hnv hnh hnd hl with h | h | h
      · have heq := hlft.2 Y (by simp [lftIdx]; omega) l hl lA hlA h hA
        simp [heq]
      · have heq := hlft.2 (D - X) (by simp [lftIdx]; omega) l hl lB hlB h hB
        simp [heq]
      · have heq := hbtm.2 (D - Y) (by simp [btmIdx]; omega) l hl lC hlC h hC
        simp [heq]
    have hle3 : L.card ≤ 3 := by
      calc L.card ≤ ({lA, lB, lC} : Finset Line).card := Finset.card_le_card hsub
        _ ≤ 3 := by
          have h1 := Finset.card_insert_le lA ({lB, lC} : Finset Line)
          have h2 : ({lB, lC} : Finset Line).card ≤ 2 := by
            have h := Finset.card_insert_le lB ({lC} : Finset Line)
            have h1c : ({lC} : Finset Line).card = 1 := Finset.card_singleton lC
            omega
          omega
    have h3' : L.card = 3 := by omega
    simp [h3']


/-- Removing a line from a configuration preserves the number of sunny lines when the line is not
sunny. -/
lemma filter_sunny_erase_of_not_sunny {L : Finset Line} {l : Line} (hl : l ∈ L)
    (h : ¬ Sunny l) : (L.erase l).filter Sunny = L.filter Sunny := by
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
  intro hmem
  exact h (Finset.mem_filter.mp hmem).2

/-- Main counting lemma: any family of lines covering the triangle `T(X,Y,D)`, with as many lines
as the triangle is "tall", has `0`, `1` or `3` sunny lines. -/
theorem necessity_aux (d : ℕ) :
    ∀ (X Y D : ℕ) (L : Finset Line),
      L.card = d →
      L.card + X + Y = D + 1 →
      (∀ l ∈ L, finrank ℝ l.direction = 1) →
      (∀ a b : ℕ, X ≤ a → Y ≤ b → a + b ≤ D → ∃ l ∈ L, ptN a b ∈ l) →
      (L.filter Sunny).card ∈ ({0, 1, 3} : Set ℕ) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro X Y D L hLcard hcard hdim hcover
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · have hL : L = ∅ := Finset.card_eq_zero.mp (by omega)
      simp [hL]
    have hXY : X + Y ≤ D := by omega
    have hXle : X ≤ D - Y := by omega
    have hYle : Y ≤ D - X := by omega
    by_cases hvert : ∃ l ∈ L, l ∥ yAxis
    · -- remove the leftmost vertical line `x = X`
      have hvertX : mkLine e1 (pt (X : ℝ) 0) ∈ L := by
        by_contra hno
        have hrow := row_card_le_nonvert hdim hcover (le_refl X) hXle hYle hno
        have hd_eq : D - X - Y + 1 = d := by omega
        rw [hd_eq] at hrow
        have hsplit : (L.filter (fun l => l ∥ yAxis)).card +
            (L.filter (fun l => ¬ l ∥ yAxis)).card = L.card :=
          Finset.card_filter_add_card_filter_not (s := L) (p := fun l => l ∥ yAxis)
        have hvpos : 0 < (L.filter (fun l => l ∥ yAxis)).card := by
          obtain ⟨l, hl, hpar⟩ := hvert
          exact Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨hl, hpar⟩⟩
        omega
      have hdimX : finrank ℝ (mkLine e1 (pt (X : ℝ) 0)).direction = 1 := mkLine_finrank e1_ne_zero
      let L' := L.erase (mkLine e1 (pt (X : ℝ) 0))
      have hL'card : L'.card = d - 1 := by
        rw [show L'.card = (L.erase (mkLine e1 (pt (X : ℝ) 0))).card from rfl,
          Finset.card_erase_of_mem hvertX, hLcard]
      have hcard' : L'.card + (X + 1) + Y = D + 1 := by
        rw [hL'card]; omega
      have hdim' : ∀ l ∈ L', finrank ℝ l.direction = 1 :=
        fun l hl => hdim l (Finset.mem_of_mem_erase hl)
      have hcover' : ∀ a b : ℕ, X + 1 ≤ a → Y ≤ b → a + b ≤ D → ∃ l ∈ L', ptN a b ∈ l := by
        intro a b ha hb hab
        obtain ⟨l, hl, hpl⟩ := hcover a b (by omega) hb hab
        have hne : l ≠ mkLine e1 (pt (X : ℝ) 0) := by
          intro heq
          rw [heq] at hpl
          have h0 := (mem_vertLine (ptN a b) (X : ℝ)).mp hpl
          have : (a : ℝ) = (X : ℝ) := h0
          have : a = X := Nat.cast_injective this
          omega
        exact ⟨l, Finset.mem_erase.mpr ⟨hne, hl⟩, hpl⟩
      have hres := ih (d - 1) (by omega) (X + 1) Y D L' hL'card hcard' hdim' hcover'
      have hsun : ¬ Sunny (mkLine e1 (pt (X : ℝ) 0)) := not_sunny_vertLine (X : ℝ)
      have hfilter : (L.filter Sunny).card = (L'.filter Sunny).card := by
        rw [show L' = L.erase (mkLine e1 (pt (X : ℝ) 0)) from rfl,
          filter_sunny_erase_of_not_sunny hvertX hsun]
      rw [hfilter]
      exact hres
    · by_cases hhoriz : ∃ l ∈ L, l ∥ xAxis
      · -- remove the bottom horizontal line `y = Y`
        have hhorizY : mkLine e0 (pt 0 (Y : ℝ)) ∈ L := by
          by_contra hno
          have hcol := col_card_le_nonhoriz hdim hcover (le_refl Y) hYle hXle hno
          have hd_eq : D - Y - X + 1 = d := by omega
          rw [hd_eq] at hcol
          have hsplit : (L.filter (fun l => l ∥ xAxis)).card +
              (L.filter (fun l => ¬ l ∥ xAxis)).card = L.card :=
            Finset.card_filter_add_card_filter_not (s := L) (p := fun l => l ∥ xAxis)
          have hhpos : 0 < (L.filter (fun l => l ∥ xAxis)).card := by
            obtain ⟨l, hl, hpar⟩ := hhoriz
            exact Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨hl, hpar⟩⟩
          omega
        let L' := L.erase (mkLine e0 (pt 0 (Y : ℝ)))
        have hL'card : L'.card = d - 1 := by
          rw [show L'.card = (L.erase (mkLine e0 (pt 0 (Y : ℝ)))).card from rfl,
            Finset.card_erase_of_mem hhorizY, hLcard]
        have hcard' : L'.card + X + (Y + 1) = D + 1 := by
          rw [hL'card]; omega
        have hdim' : ∀ l ∈ L', finrank ℝ l.direction = 1 :=
          fun l hl => hdim l (Finset.mem_of_mem_erase hl)
        have hcover' : ∀ a b : ℕ, X ≤ a → Y + 1 ≤ b → a + b ≤ D → ∃ l ∈ L', ptN a b ∈ l := by
          intro a b ha hb hab
          obtain ⟨l, hl, hpl⟩ := hcover a b ha (by omega) hab
          have hne : l ≠ mkLine e0 (pt 0 (Y : ℝ)) := by
            intro heq
            rw [heq] at hpl
            have h0 := (mem_horizLine (ptN a b) (Y : ℝ)).mp hpl
            have : (b : ℝ) = (Y : ℝ) := h0
            have : b = Y := Nat.cast_injective this
            omega
          exact ⟨l, Finset.mem_erase.mpr ⟨hne, hl⟩, hpl⟩
        have hres := ih (d - 1) (by omega) X (Y + 1) D L' hL'card hcard' hdim' hcover'
        have hsun : ¬ Sunny (mkLine e0 (pt 0 (Y : ℝ))) := not_sunny_horizLine (Y : ℝ)
        have hfilter : (L.filter Sunny).card = (L'.filter Sunny).card := by
          rw [show L' = L.erase (mkLine e0 (pt 0 (Y : ℝ))) from rfl,
            filter_sunny_erase_of_not_sunny hhorizY hsun]
        rw [hfilter]
        exact hres
      · by_cases hdiag : mkLine ediag (pt (D : ℝ) 0) ∈ L
        · by_cases hD0 : D = 0
          · -- degenerate case: at most one line
            have hd1 : d = 1 := by omega
            have hle : (L.filter Sunny).card ≤ L.card := Finset.card_filter_le _ _
            have hle1 : (L.filter Sunny).card ≤ 1 := by omega
            have h01 : (L.filter Sunny).card = 0 ∨ (L.filter Sunny).card = 1 := by omega
            rcases h01 with h | h <;> simp [h]
          · -- remove the hypotenuse `x + y = D`
            let L' := L.erase (mkLine ediag (pt (D : ℝ) 0))
            have hL'card : L'.card = d - 1 := by
              rw [show L'.card = (L.erase (mkLine ediag (pt (D : ℝ) 0))).card from rfl,
                Finset.card_erase_of_mem hdiag, hLcard]
            have hcard' : L'.card + X + Y = (D - 1) + 1 := by
              rw [hL'card]; omega
            have hdim' : ∀ l ∈ L', finrank ℝ l.direction = 1 :=
              fun l hl => hdim l (Finset.mem_of_mem_erase hl)
            have hcover' : ∀ a b : ℕ, X ≤ a → Y ≤ b → a + b ≤ D - 1 → ∃ l ∈ L', ptN a b ∈ l := by
              intro a b ha hb hab
              obtain ⟨l, hl, hpl⟩ := hcover a b ha hb (by have := Nat.sub_le D 1; omega)
              have hne : l ≠ mkLine ediag (pt (D : ℝ) 0) := by
                intro heq
                rw [heq] at hpl
                have h0 := (mem_diagLine (ptN a b) (D : ℝ)).mp hpl
                have : (a : ℝ) + (b : ℝ) = (D : ℝ) := h0
                have : (a + b : ℕ) = D := by exact_mod_cast this
                omega
              exact ⟨l, Finset.mem_erase.mpr ⟨hne, hl⟩, hpl⟩
            have hres := ih (d - 1) (by omega) X Y (D - 1) L' hL'card hcard' hdim' hcover'
            have hsun : ¬ Sunny (mkLine ediag (pt (D : ℝ) 0)) := not_sunny_diagLine (D : ℝ)
            have hfilter : (L.filter Sunny).card = (L'.filter Sunny).card := by
              rw [show L' = L.erase (mkLine ediag (pt (D : ℝ) 0)) from rfl,
                filter_sunny_erase_of_not_sunny hdiag hsun]
            rw [hfilter]
            exact hres
        · -- core configuration
          have hnv : ∀ l ∈ L, ¬ l ∥ yAxis := by
            intro l hl hpar
            exact hvert ⟨l, hl, hpar⟩
          have hnh : ∀ l ∈ L, ¬ l ∥ xAxis := by
            intro l hl hpar
            exact hhoriz ⟨l, hl, hpar⟩
          have hnd : ∀ l ∈ L, l ≠ mkLine ediag (pt (D : ℝ) 0) := by
            intro l hl heq
            exact hdiag (heq ▸ hl)
          have hcore := core_aux hcard hdim hcover hnv hnh hnd
          rw [hcore.1]
          exact hcore.2


/-! ## Constructions -/

/-- The vertical lines `x = 1, ..., x = m`. -/
def vertsBelow (m : ℕ) : Finset Line :=
  (Finset.range m).image (fun i => mkLine e1 (pt (((i : ℕ) + 1 : ℕ) : ℝ) 0))

lemma vertsBelow_card (m : ℕ) : (vertsBelow m).card = m := by
  unfold vertsBelow
  rw [Finset.card_image_of_injective (s := Finset.range m)
    (f := fun i : ℕ => mkLine e1 (pt (((i : ℕ) + 1 : ℕ) : ℝ) 0)) ?_, Finset.card_range]
  intro i j hij
  have hij' : mkLine e1 (pt (((i : ℕ) + 1 : ℕ) : ℝ) 0) =
      mkLine e1 (pt (((j : ℕ) + 1 : ℕ) : ℝ) 0) := hij
  have hi : ptN (i + 1) 0 ∈ mkLine e1 (pt (((i : ℕ) + 1 : ℕ) : ℝ) 0) :=
    (mem_vertLine _ _).mpr rfl
  rw [hij'] at hi
  have h0 : (((i : ℕ) + 1 : ℕ) : ℝ) = (((j : ℕ) + 1 : ℕ) : ℝ) := (mem_vertLine _ _).mp hi
  have h1 : (i : ℕ) + 1 = (j : ℕ) + 1 := Nat.cast_injective h0
  omega

lemma mem_vertsBelow {m c : ℕ} :
    mkLine e1 (pt (c : ℝ) 0) ∈ vertsBelow m ↔ 1 ≤ c ∧ c ≤ m := by
  constructor
  · intro h
    rw [vertsBelow, Finset.mem_image] at h
    obtain ⟨i, hi, hf⟩ := h
    rw [Finset.mem_range] at hi
    have h0 : (((i : ℕ) + 1 : ℕ) : ℝ) = (c : ℝ) := by
      have hi' : ptN (i + 1) 0 ∈ mkLine e1 (pt (c : ℝ) 0) := by
        rw [← hf]; exact (mem_vertLine _ _).mpr rfl
      exact (mem_vertLine _ _).mp hi'
    have hc : i + 1 = c := Nat.cast_injective h0
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    rw [vertsBelow, Finset.mem_image]
    refine ⟨c - 1, ?_, ?_⟩
    · rw [Finset.mem_range]; omega
    · have hc : c - 1 + 1 = c := by omega
      simp only [hc]

lemma vertsBelow_parallel_yAxis {m : ℕ} {l : Line} (hl : l ∈ vertsBelow m) : l ∥ yAxis := by
  rw [vertsBelow, Finset.mem_image] at hl
  obtain ⟨i, -, rfl⟩ := hl
  exact vertLine_parallel_yAxis _

lemma vertsBelow_not_sunny {m : ℕ} {l : Line} (hl : l ∈ vertsBelow m) : ¬ Sunny l := by
  rw [vertsBelow, Finset.mem_image] at hl
  obtain ⟨i, -, rfl⟩ := hl
  exact not_sunny_vertLine _

lemma vertsBelow_finrank {m : ℕ} {l : Line} (hl : l ∈ vertsBelow m) :
    finrank ℝ l.direction = 1 := by
  rw [vertsBelow, Finset.mem_image] at hl
  obtain ⟨i, -, rfl⟩ := hl
  exact mkLine_finrank e1_ne_zero

/-! ### The special lines -/

/-- The line `y - x = 3 - n`, used for `k = 3`. -/
def sline1 (n : ℕ) : Line := mkLine (e0 + e1) (pt 0 ((3 : ℝ) - (n : ℝ)))
/-- The line `x + 2y = n + 2`, used for `k = 3`. -/
def sline2 (n : ℕ) : Line := mkLine ((2 : ℝ) • e0 - e1) (pt ((n : ℝ) + 2) 0)
/-- The line `2x + y = 2n - 1`, used for `k = 3`. -/
def sline3 (n : ℕ) : Line := mkLine (e0 - 2 • e1) (pt 0 ((2 : ℝ) * (n : ℝ) - 1))
/-- The line `y - x = 1 - n`, used for `k = 1`. -/
def kline1 (n : ℕ) : Line := mkLine (e0 + e1) (pt 0 ((1 : ℝ) - (n : ℝ)))

lemma mem_sline1 {n : ℕ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ sline1 n ↔ p 1 - p 0 = (3 : ℝ) - (n : ℝ) := by
  rw [sline1, mem_slope1Line]
lemma mem_sline2 {n : ℕ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ sline2 n ↔ p 0 + 2 * p 1 = (n : ℝ) + 2 := by
  rw [sline2, mem_slope2Line]
lemma mem_sline3 {n : ℕ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ sline3 n ↔ 2 * p 0 + p 1 = (2 : ℝ) * (n : ℝ) - 1 := by
  rw [sline3, mem_slopeHalfLine]
lemma mem_kline1 {n : ℕ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ kline1 n ↔ p 1 - p 0 = (1 : ℝ) - (n : ℝ) := by
  rw [kline1, mem_slope1Line]

lemma sline1_finrank (n : ℕ) : finrank ℝ (sline1 n).direction = 1 := by
  rw [sline1]; exact mkLine_finrank e0_add_e1_ne_zero
lemma sline2_finrank (n : ℕ) : finrank ℝ (sline2 n).direction = 1 := by
  rw [sline2]; exact mkLine_finrank slope2_ne_zero
lemma sline3_finrank (n : ℕ) : finrank ℝ (sline3 n).direction = 1 := by
  rw [sline3]; exact mkLine_finrank slopeHalf_ne_zero
lemma kline1_finrank (n : ℕ) : finrank ℝ (kline1 n).direction = 1 := by
  rw [kline1]; exact mkLine_finrank e0_add_e1_ne_zero

lemma sunny_sline1 (n : ℕ) : Sunny (sline1 n) := by
  rw [sline1]; exact sunny_slope1Line _
lemma sunny_sline2 (n : ℕ) : Sunny (sline2 n) := by
  rw [sline2]; exact sunny_slope2Line _
lemma sunny_sline3 (n : ℕ) : Sunny (sline3 n) := by
  rw [sline3]; exact sunny_slopeHalfLine _
lemma sunny_kline1 (n : ℕ) : Sunny (kline1 n) := by
  rw [kline1]; exact sunny_slope1Line _

lemma sline_not_vert1 (n : ℕ) : ¬ sline1 n ∥ yAxis := (sunny_sline1 n).2.1
lemma sline_not_vert2 (n : ℕ) : ¬ sline2 n ∥ yAxis := (sunny_sline2 n).2.1
lemma sline_not_vert3 (n : ℕ) : ¬ sline3 n ∥ yAxis := (sunny_sline3 n).2.1
lemma kline_not_vert (n : ℕ) : ¬ kline1 n ∥ yAxis := (sunny_kline1 n).2.1

/-! ### Construction with `k = 0` -/

def constr0 (n : ℕ) : Finset Line := vertsBelow n

lemma constr0_card (n : ℕ) : (constr0 n).card = n := vertsBelow_card n

lemma constr0_dim (n : ℕ) : ∀ l ∈ constr0 n, finrank ℝ l.direction = 1 :=
  fun l hl => vertsBelow_finrank hl

lemma constr0_cover (n : ℕ) :
    ∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ n + 1 → ∃ l ∈ constr0 n, ptN a b ∈ l := by
  intro a b ha hb hab
  have han : a ≤ n := by omega
  exact ⟨mkLine e1 (pt (a : ℝ) 0), mem_vertsBelow.mpr ⟨ha, han⟩, (mem_vertLine _ _).mpr rfl⟩

lemma constr0_sunny (n : ℕ) : ((constr0 n).filter Sunny).card = 0 := by
  rw [constr0, Finset.filter_eq_empty_iff.mpr (fun x hx => vertsBelow_not_sunny hx),
    Finset.card_empty]

/-! ### Construction with `k = 1` -/

def constr1 (n : ℕ) : Finset Line := insert (kline1 n) (vertsBelow (n - 1))

lemma constr1_card {n : ℕ} (hn : 3 ≤ n) : (constr1 n).card = n := by
  rw [constr1, Finset.card_insert_of_notMem, vertsBelow_card]
  · omega
  · intro hmem
    exact kline_not_vert n (vertsBelow_parallel_yAxis hmem)

lemma constr1_dim (n : ℕ) : ∀ l ∈ constr1 n, finrank ℝ l.direction = 1 := by
  intro l hl
  rw [constr1, Finset.mem_insert] at hl
  rcases hl with rfl | hl
  · exact kline1_finrank n
  · exact vertsBelow_finrank hl

lemma constr1_cover (n : ℕ) :
    ∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ n + 1 → ∃ l ∈ constr1 n, ptN a b ∈ l := by
  intro a b ha hb hab
  by_cases han : a ≤ n - 1
  · exact ⟨mkLine e1 (pt (a : ℝ) 0), Finset.mem_insert_of_mem (mem_vertsBelow.mpr ⟨ha, han⟩),
      (mem_vertLine _ _).mpr rfl⟩
  · have han' : a = n := by omega
    have hb1 : b = 1 := by omega
    refine ⟨kline1 n, Finset.mem_insert_self _ _, ?_⟩
    rw [mem_kline1]
    have ha' : (a : ℝ) = (n : ℝ) := by exact_mod_cast han'
    have hb' : (b : ℝ) = 1 := by exact_mod_cast hb1
    simp only [ptN_zero, ptN_one, ha', hb']

lemma constr1_sunny (n : ℕ) : ((constr1 n).filter Sunny).card = 1 := by
  rw [constr1, Finset.filter_insert]
  have h1 : (vertsBelow (n - 1)).filter Sunny = ∅ :=
    Finset.filter_eq_empty_iff.mpr (fun x hx => vertsBelow_not_sunny hx)
  rw [h1, if_pos (sunny_kline1 n)]
  simp

/-! ### Construction with `k = 3` -/

def constr3 (n : ℕ) : Finset Line :=
  insert (sline1 n) (insert (sline2 n) (insert (sline3 n) (vertsBelow (n - 3))))

lemma sline1_ne_sline2 (n : ℕ) : sline1 n ≠ sline2 n := by
  intro heq
  have hm : ptN n 1 ∈ sline2 n := by
    rw [mem_sline2]; simp only [ptN_zero, ptN_one]; ring
  rw [← heq] at hm
  have h := (mem_sline1).mp hm
  simp only [ptN_zero, ptN_one] at h
  norm_num at h

lemma sline1_ne_sline3 (n : ℕ) : sline1 n ≠ sline3 n := by
  intro heq
  have hm : pt ((n : ℝ) - 1) 2 ∈ sline1 n := by
    rw [mem_sline1]; simp only [pt_apply_zero, pt_apply_one]; ring
  rw [heq] at hm
  have h := (mem_sline3).mp hm
  simp only [pt_apply_zero, pt_apply_one] at h
  linarith

lemma sline2_ne_sline3 (n : ℕ) : sline2 n ≠ sline3 n := by
  intro heq
  have hm : ptN n 1 ∈ sline2 n := by
    rw [mem_sline2]; simp only [ptN_zero, ptN_one]; ring
  rw [heq] at hm
  have h := (mem_sline3).mp hm
  simp only [ptN_zero, ptN_one] at h
  linarith

lemma constr3_card {n : ℕ} (hn : 3 ≤ n) : (constr3 n).card = n := by
  rw [constr3, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, vertsBelow_card]
  · omega
  · intro hmem
    exact sline_not_vert3 n (vertsBelow_parallel_yAxis hmem)
  · intro hmem
    rw [Finset.mem_insert] at hmem
    rcases hmem with heq | hmem
    · exact sline2_ne_sline3 n heq
    · exact sline_not_vert2 n (vertsBelow_parallel_yAxis hmem)
  · intro hmem
    rw [Finset.mem_insert, Finset.mem_insert] at hmem
    rcases hmem with heq | heq | hmem
    · exact sline1_ne_sline2 n heq
    · exact sline1_ne_sline3 n heq
    · exact sline_not_vert1 n (vertsBelow_parallel_yAxis hmem)

lemma constr3_dim (n : ℕ) : ∀ l ∈ constr3 n, finrank ℝ l.direction = 1 := by
  intro l hl
  rw [constr3, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert] at hl
  rcases hl with rfl | rfl | rfl | hl
  · exact sline1_finrank n
  · exact sline2_finrank n
  · exact sline3_finrank n
  · exact vertsBelow_finrank hl

lemma constr3_cover (n : ℕ) (hn : 3 ≤ n) :
    ∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ n + 1 → ∃ l ∈ constr3 n, ptN a b ∈ l := by
  intro a b ha hb hab
  have han : a ≤ n := by omega
  by_cases hvert : a ≤ n - 3
  · exact ⟨mkLine e1 (pt (a : ℝ) 0),
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (mem_vertsBelow.mpr ⟨ha, hvert⟩))), (mem_vertLine _ _).mpr rfl⟩
  · have hcases : a = n - 2 ∨ a = n - 1 ∨ a = n := by omega
    rcases hcases with ha' | ha' | ha'
    · rw [ha']
      have hbo : b ≤ 3 := by omega
      interval_cases b
      · refine ⟨sline1 n, Finset.mem_insert_self _ _, ?_⟩
        rw [ptN_nat_sub n 2 1 (by omega), mem_sline1]
        simp only [pt_apply_zero, pt_apply_one]
        ring
      · refine ⟨sline2 n, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
        rw [ptN_nat_sub n 2 2 (by omega), mem_sline2]
        simp only [pt_apply_zero, pt_apply_one]
        ring
      · refine ⟨sline3 n, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), ?_⟩
        rw [ptN_nat_sub n 2 3 (by omega), mem_sline3]
        simp only [pt_apply_zero, pt_apply_one]
        ring
    · rw [ha']
      have hbo : b ≤ 2 := by omega
      interval_cases b
      · refine ⟨sline3 n, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), ?_⟩
        rw [ptN_nat_sub n 1 1 (by omega), mem_sline3]
        simp only [pt_apply_zero, pt_apply_one]
        ring
      · refine ⟨sline1 n, Finset.mem_insert_self _ _, ?_⟩
        rw [ptN_nat_sub n 1 2 (by omega), mem_sline1]
        simp only [pt_apply_zero, pt_apply_one]
        ring
    · rw [ha']
      have hb1 : b = 1 := by omega
      refine ⟨sline2 n, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
      rw [mem_sline2]
      have hb' : (b : ℝ) = 1 := by exact_mod_cast hb1
      simp only [ptN_zero, ptN_one, hb']
      ring

lemma constr3_sunny (n : ℕ) : ((constr3 n).filter Sunny).card = 3 := by
  rw [constr3, Finset.filter_insert, Finset.filter_insert, Finset.filter_insert]
  have h1 : (vertsBelow (n - 3)).filter Sunny = ∅ :=
    Finset.filter_eq_empty_iff.mpr (fun x hx => vertsBelow_not_sunny hx)
  rw [h1, if_pos (sunny_sline1 n), if_pos (sunny_sline2 n), if_pos (sunny_sline3 n)]
  simp only [Finset.filter_empty, Finset.insert_empty]
  have h12 : sline1 n ∉ ({sline2 n, sline3 n} : Finset Line) := by
    simp [sline1_ne_sline2, sline1_ne_sline3]
  have h23 : sline2 n ∉ ({sline3 n} : Finset Line) := by
    simp [sline2_ne_sline3]
  rw [Finset.card_insert_of_notMem h12, Finset.card_insert_of_notMem h23,
    Finset.card_singleton]

end

end Submission.Obl.Root

namespace Submission

open Imo2025P1
open scoped Affine Finset
open Module
open Submission.Obl.Root

/-- The final theorem: answer is {0, 1, 3}. -/
theorem imo2025_p1 (n : Set.Ici 3) :
    {k | ∃ lines : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
      have := sunnyPred;
      #lines = n ∧ (∀ l ∈ lines, finrank ℝ l.direction = 1) ∧
      (∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ (n : ℕ) + 1 → ∃ l ∈ lines, !₂[(a : ℝ), b] ∈ l) ∧
      #{l ∈ lines | Sunny l} = k} = answer n := by
  classical
  ext k
  constructor
  · rintro ⟨lines, hcard, hdim, hcover, hksunny⟩
    have hn : 3 ≤ (n : ℕ) := n.2
    have hcard' : lines.card + 1 + 1 = (n : ℕ) + 1 + 1 := by omega
    have hcover' : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b ≤ (n : ℕ) + 1 →
        ∃ l ∈ lines, ptN a b ∈ l := by
      intro a b ha hb hab
      obtain ⟨l, hl, hpl⟩ := hcover a b (by omega) (by omega) hab
      exact ⟨l, hl, by simpa [ptN, pt] using hpl⟩
    have hres := necessity_aux lines.card 1 1 ((n : ℕ) + 1) lines rfl hcard' hdim hcover'
    have hksunny' : (lines.filter (fun l => Sunny l)).card = k := by
      rw [Finset.filter_congr_decidable]
      exact hksunny
    rw [hksunny'] at hres
    simpa [answer] using hres
  · intro hk
    simp only [answer, Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    rcases hk with rfl | rfl | rfl
    · exact ⟨constr0 (n : ℕ), constr0_card _, constr0_dim _, constr0_cover _, constr0_sunny _⟩
    · exact ⟨constr1 (n : ℕ), constr1_card n.2, constr1_dim _, constr1_cover _, constr1_sunny _⟩
    · exact ⟨constr3 (n : ℕ), constr3_card n.2, constr3_dim _, constr3_cover _ n.2, constr3_sunny _⟩

end Submission
