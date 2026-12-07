import Mathlib
import ChallengeDeps
import Submission.Seed.Quadrisecant.Basic


/-!
# δ-dirty chords (node B1b of the δ-clean chord band route)

For `0 < δ`, a chord `(a, b)` of the band `2δ ≤ b - a ≤ 2π - 2δ` is *δ-dirty* if some point of
the middle arc `r '' [a + δ, b - δ]` lies strictly inside the segment `[r a, r b]`.

* `isClosed_dirtySet`: the set of δ-dirty chords of the band is closed in `ℝ × ℝ`;
* `isDirty_add_period_iff`, `add_period_mem_dirtySet_iff`: it is invariant under
  `(a, b) ↦ (a + 2π, b + 2π)`;
* without quadrisecants, the hit point `hit r δ (a, b)` is unique (`hit_unique`), shifts with the
  period (`hit_add_period`), and depends continuously on the chord (`continuousOn_hit`).

These are exactly the facts used by the black-chain contradiction of B1 (see `NOTES.md`).
-/

open LeanEval.KnotTheory.Quadrisecant

namespace Submission.Seed.Quadrisecant

/-- The chord `(a, b)` is δ-dirty: a middle-arc point hits the open chord. -/
def IsDirty (r : ℝ → Space) (δ a b : ℝ) : Prop :=
  ∃ m ∈ Set.Icc (a + δ) (b - δ), r m ∈ openSegment ℝ (r a) (r b)

/-- The band of chords `2δ ≤ b - a ≤ 2π - 2δ`, as pairs `(a, b)`. -/
def band (δ : ℝ) : Set (ℝ × ℝ) := {p | 2 * δ ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ period - 2 * δ}

/-- The δ-dirty chords of the band. -/
def dirtySet (r : ℝ → Space) (δ : ℝ) : Set (ℝ × ℝ) := {p | p ∈ band δ ∧ IsDirty r δ p.1 p.2}

theorem isClosed_band (δ : ℝ) : IsClosed (band δ) :=
  (isClosed_le continuous_const (continuous_snd.sub continuous_fst)).inter
    (isClosed_le (continuous_snd.sub continuous_fst) continuous_const)

variable {r : ℝ → Space} {δ : ℝ}

/-- In the band, a middle-arc point on the closed chord is strictly inside it. -/
theorem mem_openSegment_of_mem_segment (hr : IsSmoothKnot r) (hδ : 0 < δ) {a b m : ℝ}
    (hab : b - a ≤ period - 2 * δ) (hm : m ∈ Set.Icc (a + δ) (b - δ))
    (hseg : r m ∈ segment ℝ (r a) (r b)) : r m ∈ openSegment ℝ (r a) (r b) := by
  refine mem_openSegment_of_ne_left_right ?_ ?_ hseg
  · exact Knot.apply_ne_of_lt hr (by linarith [hm.1]) (by linarith [hm.2])
  · exact (Knot.apply_ne_of_lt hr (by linarith [hm.2]) (by linarith [hm.1])).symm

/-- Segment membership as an equation of distances (strict convexity). -/
theorem mem_segment_iff_dist {x y z : Space} :
    z ∈ segment ℝ x y ↔ dist x z + dist z y = dist x y := by
  rw [mem_segment_iff_wbtw, dist_add_dist_eq_iff]

/-- The δ-dirty chords of the band form a closed set. -/
theorem isClosed_dirtySet (hr : IsSmoothKnot r) (hδ : 0 < δ) : IsClosed (dirtySet r δ) := by
  let K := Set.Icc δ (period - 3 * δ)
  let S : Set ((ℝ × ℝ) × K) := {q | q.1 ∈ band δ ∧ (q.2 : ℝ) ≤ q.1.2 - q.1.1 - δ ∧
    dist (r q.1.1) (r (q.1.1 + q.2)) + dist (r (q.1.1 + q.2)) (r q.1.2) =
      dist (r q.1.1) (r q.1.2)}
  have hc := Knot.continuous hr
  have hS : IsClosed S := by
    show IsClosed (Prod.fst ⁻¹' band δ ∩ ({q : (ℝ × ℝ) × K | (q.2 : ℝ) ≤ q.1.2 - q.1.1 - δ} ∩
      {q | dist (r q.1.1) (r (q.1.1 + q.2)) + dist (r (q.1.1 + q.2)) (r q.1.2) =
        dist (r q.1.1) (r q.1.2)}))
    refine ((isClosed_band δ).preimage
      (continuous_fst : Continuous fun q : (ℝ × ℝ) × K => q.1)).inter (IsClosed.inter ?_ ?_)
    · exact isClosed_le (continuous_subtype_val.comp continuous_snd)
        (((continuous_snd.comp continuous_fst).sub (continuous_fst.comp continuous_fst)).sub
          continuous_const : Continuous fun q : (ℝ × ℝ) × K => q.1.2 - q.1.1 - δ)
    · have h1 : Continuous fun q : (ℝ × ℝ) × K => r q.1.1 :=
        hc.comp (continuous_fst.comp continuous_fst)
      have h2 : Continuous fun q : (ℝ × ℝ) × K => r q.1.2 :=
        hc.comp (continuous_snd.comp continuous_fst)
      have h3 : Continuous fun q : (ℝ × ℝ) × K => r (q.1.1 + q.2) :=
        hc.comp ((continuous_fst.comp continuous_fst).add
          (continuous_subtype_val.comp continuous_snd))
      exact isClosed_eq ((h1.dist h3).add (h3.dist h2)) (h1.dist h2)
  have hEq : dirtySet r δ = Prod.fst '' S := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨hp, m, hm, hmem⟩
      have hp' := hp
      simp only [band, Set.mem_ofPred_eq] at hp'
      refine ⟨((a, b), ⟨m - a, ?_, ?_⟩), ⟨hp, ?_, ?_⟩, rfl⟩
      · linarith [hm.1]
      · linarith [hm.2]
      · simp only; linarith [hm.2]
      · simp only [add_sub_cancel]
        exact mem_segment_iff_dist.1 (openSegment_subset_segment ℝ _ _ hmem)
    · rintro ⟨⟨⟨a', b'⟩, u, hu⟩, ⟨hp, hle, hdist⟩, hfst⟩
      simp only at hfst
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfst
      simp only at hp hle hdist
      have hp' := hp
      simp only [band, Set.mem_ofPred_eq] at hp'
      refine ⟨hp, a' + u, ⟨by linarith [hu.1], by linarith⟩, ?_⟩
      exact mem_openSegment_of_mem_segment hr hδ hp'.2 ⟨by linarith [hu.1], by linarith⟩
        (mem_segment_iff_dist.2 hdist)
  rw [hEq]
  exact isClosedMap_fst_of_compactSpace _ hS

/-! ### Periodicity -/

theorem isDirty_add_period_iff (hr : IsSmoothKnot r) {a b : ℝ} :
    IsDirty r δ (a + period) (b + period) ↔ IsDirty r δ a b := by
  have hp := hr.periodic
  constructor
  · rintro ⟨m, hm, hmem⟩
    refine ⟨m - period, ⟨by linarith [hm.1], by linarith [hm.2]⟩, ?_⟩
    have : r (m - period) = r m := by rw [← hp (m - period), sub_add_cancel]
    rw [this, ← hp a, ← hp b]; exact hmem
  · rintro ⟨m, hm, hmem⟩
    refine ⟨m + period, ⟨by linarith [hm.1], by linarith [hm.2]⟩, ?_⟩
    rw [hp m, hp a, hp b]; exact hmem

theorem add_period_mem_dirtySet_iff (hr : IsSmoothKnot r) {a b : ℝ} :
    (a + period, b + period) ∈ dirtySet r δ ↔ (a, b) ∈ dirtySet r δ := by
  simp only [dirtySet, band, Set.mem_ofPred_eq, add_sub_add_right_eq_sub]
  rw [isDirty_add_period_iff hr]

/-! ### The hit point -/

open Classical in
/-- The hit point of a dirty chord (a chosen one; it is unique without quadrisecants). -/
noncomputable def hit (r : ℝ → Space) (δ : ℝ) (p : ℝ × ℝ) : ℝ :=
  if h : IsDirty r δ p.1 p.2 then h.choose else p.1 + δ

theorem hit_spec {p : ℝ × ℝ} (h : IsDirty r δ p.1 p.2) :
    hit r δ p ∈ Set.Icc (p.1 + δ) (p.2 - δ) ∧ r (hit r δ p) ∈ openSegment ℝ (r p.1) (r p.2) := by
  unfold hit
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

theorem hit_mem_Icc {p : ℝ × ℝ} (hp : p ∈ dirtySet r δ) :
    hit r δ p ∈ Set.Icc (p.1 + δ) (p.2 - δ) := (hit_spec hp.2).1

theorem hit_mem_openSegment {p : ℝ × ℝ} (hp : p ∈ dirtySet r δ) :
    r (hit r δ p) ∈ openSegment ℝ (r p.1) (r p.2) := (hit_spec hp.2).2

/-- Without quadrisecants, the hit point of a chord of the band is unique. -/
theorem hit_unique (hr : IsSmoothKnot r) (hq : ¬ HasQuadrisecant r) (hδ : 0 < δ)
    {p : ℝ × ℝ} (hp : p ∈ band δ) {m : ℝ} (hm : m ∈ Set.Icc (p.1 + δ) (p.2 - δ))
    (hmem : r m ∈ openSegment ℝ (r p.1) (r p.2)) : m = hit r δ p := by
  have hd : IsDirty r δ p.1 p.2 := ⟨m, hm, hmem⟩
  obtain ⟨hh, hhmem⟩ := hit_spec hd
  apply eq_of_not_hasQuadrisecant hr hq hmem hhmem
  have hp' := hp.2
  rw [abs_lt]; constructor <;> linarith [hm.1, hm.2, hh.1, hh.2]

theorem hit_add_period (hr : IsSmoothKnot r) (hq : ¬ HasQuadrisecant r) (hδ : 0 < δ)
    {p : ℝ × ℝ} (hp : p ∈ dirtySet r δ) :
    hit r δ (p.1 + period, p.2 + period) = hit r δ p + period := by
  obtain ⟨hh, hhmem⟩ := hit_spec hp.2
  have hband : (p.1 + period, p.2 + period) ∈ band δ := by
    have := hp.1
    simp only [band, Set.mem_ofPred_eq, add_sub_add_right_eq_sub] at this ⊢
    exact this
  symm
  apply hit_unique hr hq hδ hband
  · simp only; constructor <;> linarith [hh.1, hh.2]
  · simp only
    rw [hr.periodic, hr.periodic, hr.periodic]
    exact hhmem

/-- Without quadrisecants the hit point is a continuous function of the dirty chord
(closed graph with values in a compact interval). -/
theorem continuousOn_hit (hr : IsSmoothKnot r) (hq : ¬ HasQuadrisecant r) (hδ : 0 < δ) :
    ContinuousOn (hit r δ) (dirtySet r δ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let K := Set.Icc δ (period - 3 * δ)
  let D := dirtySet r δ
  have hoff : ∀ x : D, hit r δ x.1 - x.1.1 ∈ K := by
    intro x
    have h1 := hit_mem_Icc x.2
    have h2 := x.2.1.2
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  let g : D → K := fun x => ⟨hit r δ x.1 - x.1.1, hoff x⟩
  have hc := Knot.continuous hr
  have hg : Continuous g := by
    rw [continuous_iff_isClosed_graph]
    have hgraph : Function.graph g = {q : D × K | (q.2 : ℝ) ≤ q.1.1.2 - q.1.1.1 - δ ∧
        dist (r q.1.1.1) (r (q.1.1.1 + q.2)) + dist (r (q.1.1.1 + q.2)) (r q.1.1.2) =
          dist (r q.1.1.1) (r q.1.1.2)} := by
      ext ⟨x, u⟩
      change g x = u ↔ _
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro rfl
        have h1 := hit_mem_Icc x.2
        have h2 := hit_mem_openSegment x.2
        simp only [g, add_sub_cancel]
        exact ⟨by linarith [h1.2], mem_segment_iff_dist.1 (openSegment_subset_segment ℝ _ _ h2)⟩
      · rintro ⟨hle, hdist⟩
        have hb := x.2.1
        have hm : x.1.1 + (u : ℝ) ∈ Set.Icc (x.1.1 + δ) (x.1.2 - δ) :=
          ⟨by linarith [u.2.1], by linarith⟩
        have hmem := mem_openSegment_of_mem_segment hr hδ hb.2 hm (mem_segment_iff_dist.2 hdist)
        have := hit_unique hr hq hδ hb hm hmem
        apply Subtype.ext
        simp only [g]
        linarith
    rw [hgraph]
    have hv1 : Continuous fun q : D × K => q.1.1.1 :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
    have hv2 : Continuous fun q : D × K => q.1.1.2 :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
    have hu : Continuous fun q : D × K => (q.2 : ℝ) := continuous_subtype_val.comp continuous_snd
    show IsClosed ({q : D × K | (q.2 : ℝ) ≤ q.1.1.2 - q.1.1.1 - δ} ∩
      {q | dist (r q.1.1.1) (r (q.1.1.1 + q.2)) + dist (r (q.1.1.1 + q.2)) (r q.1.1.2) =
          dist (r q.1.1.1) (r q.1.1.2)})
    refine IsClosed.inter (isClosed_le hu
      ((hv2.sub hv1).sub continuous_const : Continuous fun q : D × K => q.1.1.2 - q.1.1.1 - δ)) ?_
    exact isClosed_eq (((hc.comp hv1).dist (hc.comp (hv1.add hu))).add
      ((hc.comp (hv1.add hu)).dist (hc.comp hv2))) ((hc.comp hv1).dist (hc.comp hv2))
  have : D.domRestrict (hit r δ) = fun x => x.1.1 + (g x : ℝ) := by
    funext x; simp [g, Set.domRestrict_apply]
  rw [this]
  exact (continuous_fst.comp continuous_subtype_val).add (continuous_subtype_val.comp hg)

end Submission.Seed.Quadrisecant
