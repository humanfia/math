import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MarkedMesh

open Set Geometry Function LeanEval.KnotTheory
open scoped Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

open Submission.Lib.AffineArrangement

/-- Open arrangement cells are convex and dense in their corresponding closed cells. -/
theorem open_cell_convex (T : Arrangement) (x : R3) : Convex ℝ (Cc T x) := by
  intro y hy z hz a b ha hb hab
  rcases ha.eq_or_lt with rfl | hpos
  · simpa [show b = 1 by linarith] using hz
  rw [show b = 1 - a by linarith]
  exact combo_mem_Cc hy (Cc_subset_Dc x hz) hpos (by linarith)

theorem cell_subset_closure_open (T : Arrangement) (x : R3) :
    Dc T x ⊆ closure (Cc T x) := by
  intro y hy
  have hseg : openSegment ℝ x y ⊆ Cc T x := by
    rintro _ ⟨a,b,ha,hb,hab,rfl⟩
    rw [show b = 1 - a by linarith]
    exact combo_mem_Cc (self_mem_Cc x) hy ha (by linarith)
  exact closure_mono hseg (segment_subset_closure_openSegment (right_mem_segment ..))

theorem zero_on_cell {T : Arrangement} {L : R3 →ᵃ[ℝ] ℝ} (hform : L ∈ T.forms)
    {x y : R3} (hy : y ∈ Cc T x) : L x = 0 ↔ L y = 0 := by
  have h₁ := hy _ hform
  have h₂ := hy _ (neg_mem_Arr hform)
  change (0 ≤ -L y ↔ 0 ≤ -L x) at h₂
  simp only [neg_nonneg] at h₂
  constructor <;> intro he
  · exact le_antisymm (h₂.mpr he.le) (h₁.mpr he.ge)
  · exact le_antisymm (h₂.mp he.le) (h₁.mp he.ge)

/-- A continuous selection from a finite list of affine maps has a single
formula on a connected cell on which the coincidences of candidates are fixed. -/
theorem fixed_formula_on_connected_set {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : Finset (E →ᵃ[ℝ] Y)) {X : Set E} (hconn : IsPreconnected X)
    (f : E → Y) (hf : ContinuousOn f X)
    (hselect : ∀ y ∈ X, ∃ A ∈ F, f y = A y) {x : E} (hx : x ∈ X)
    (hco : ∀ A ∈ F, ∀ B ∈ F, ∀ y ∈ X, A x = B x ↔ A y = B y) :
    ∃ A ∈ F, EqOn f A X := by
  classical
  obtain ⟨A, hA, hfx⟩ := hselect x hx
  let M (B : E →ᵃ[ℝ] Y) := {p : X | f p.val = B p.val}
  have hclosed (B : E →ᵃ[ℝ] Y) : IsClosed (M B) := isClosed_eq
    (continuousOn_iff_continuous_domRestrict.mp hf) (B.continuous_of_finiteDimensional.comp continuous_subtype_val)
  let bad := F.filter (fun B => A x ≠ B x)
  have hcompl : (M A)ᶜ = ⋃ B ∈ bad, M B := by
    ext y
    constructor
    · intro h
      obtain ⟨B,hB,hy⟩ := hselect y y.property
      have hne : A x ≠ B x := fun he => h (hy.trans ((hco A hA B hB y y.property).mp he).symm)
      exact mem_iUnion₂_of_mem (show B ∈ bad from Finset.mem_filter.mpr ⟨hB, hne⟩) hy
    · intro h
      obtain ⟨B, hB, hy⟩ := mem_iUnion₂.mp h
      obtain ⟨hBF, hne⟩ := Finset.mem_filter.mp hB
      exact fun h => hne ((hco A hA B hBF y y.property).mpr (h.symm.trans hy))
  have hc : IsClopen (M A) := ⟨hclosed A, isClosed_compl_iff.mp
    (hcompl ▸ bad.finite_toSet.isClosed_biUnion (fun B _ => hclosed B))⟩
  have : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp hconn
  have hall := hc.eq_univ ⟨⟨x,hx⟩, hfx⟩
  exact ⟨A, hA, fun y hy => (eq_univ_iff_forall.mp hall ⟨y,hy⟩)⟩

theorem fixed_formula_on_cell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : Finset (E →ᵃ[ℝ] R3)) {X : Set E} (hconn : IsPreconnected X)
    (f : E → R3) (hf : ContinuousOn f X)
    (hselect : ∀ y ∈ X, ∃ A ∈ F, f y = A y) {x : E} (hx : x ∈ X)
    (hco : ∀ A ∈ F, ∀ B ∈ F, ∀ y ∈ X, A x = B x ↔ A y = B y) :
    ∃ A ∈ F, EqOn f A X :=
  fixed_formula_on_connected_set F hconn f hf hselect hx hco

/-- Coordinate differences of two candidate affine formulas. -/
noncomputable def comparison (A B : R3 →ᵃ[ℝ] R3) (i : Fin 3) : R3 →ᵃ[ℝ] ℝ :=
  (EuclideanSpace.projₗ i).toAffineMap.comp (A-B)

theorem equality_of_comparisons {A B : R3 →ᵃ[ℝ] R3} {x y : R3}
    (h : ∀ i : Fin 3, comparison A B i x = 0 ↔ comparison A B i y = 0) :
    A x = B x ↔ A y = B y := by
  have eq (u : R3) : A u = B u ↔ ∀ i : Fin 3, comparison A B i u = 0 := by
    change A u = B u ↔ ∀ i, A u i - B u i = 0
    simp only [sub_eq_zero]
    constructor
    · intro he i
      rw [he]
    · intro he
      ext i
      exact he i
  rw [eq x, eq y]
  exact forall_congr' h

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
