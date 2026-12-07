import Submission.Lib.PolygonalMoves
import Submission.Lib.PolygonMotion

open Set Metric
open scoped Topology Pointwise
open LeanEval.KnotTheory
open Submission.Lib.PolygonalMoves Submission.Lib.PolygonMotion

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- The edge ending at period length contains the initial point of the next period. -/
theorem image_eq_union_segments (P : PLKnot) :
    P.image = ⋃ i : Fin P.vertices.length,
      segment ℝ (vertex P i.val) (vertex P (i.val + 1)) := by
  ext x
  simp_rw [mem_iUnion, segment_eq_image']
  constructor
  · rintro ⟨t, ht, rfl⟩
    let i : Fin P.vertices.length := ⟨⌊t⌋₊, (Nat.floor_lt ht.1).mpr ht.2⟩
    have hl : (i.val : ℝ) ≤ t := Nat.floor_le ht.1
    have hr : t < (i.val : ℝ) + 1 := Nat.lt_floor_add_one _
    refine ⟨i, t - i.val, ⟨by linarith, by linarith⟩, ?_⟩
    symm
    simpa [edgeVelocity] using pl_edge P i.val t (by push_cast; exact ⟨hl, hr.le⟩)
  · rintro ⟨i, u, hu, rfl⟩
    have he : plCurve P.vertices (i.val + u) =
        vertex P i.val + u • (vertex P (i.val + 1) - vertex P i.val) := by
      rw [pl_edge P i.val _ (by push_cast; constructor <;> linarith [hu.1, hu.2])]
      simp [edgeVelocity]
    have hle : (i.val : ℝ) + u ≤ P.vertices.length := by
      have hi : (i.val : ℝ) + 1 ≤ P.vertices.length := by exact_mod_cast i.isLt
      linarith [hu.2]
    dsimp only
    rw [← he]
    rcases hle.lt_or_eq with h | h
    · exact ⟨i.val + u, ⟨add_nonneg (Nat.cast_nonneg _) hu.1, h⟩, rfl⟩
    · have hn : (0 : ℝ) < P.vertices.length := by exact_mod_cast (by have := P.three_le; omega : 0 < P.vertices.length)
      exact ⟨0, ⟨le_rfl, hn⟩, by rw [h]; simpa using ((pl_periodic P) 0).symm⟩

theorem isCompact_polygon_image (P : PLKnot) : IsCompact P.image := by
  rw [image_eq_union_segments]
  apply isCompact_iUnion
  intro i
  rw [← convexHull_pair]
  exact ((finite_singleton _).insert _).isCompact_convexHull ℝ

abbrev solid (t : Fin 4 → R3) : Set R3 := convexHull ℝ (range t)

/-- A compact set can be put in the interior of one nondegenerate tetrahedron. -/
theorem exists_enclosing_tetrahedron {S : Set R3} (hS : Bornology.IsBounded S) :
    ∃ b : AffineBasis (Fin 4) ℝ R3, S ⊆ interior (solid b) := by
  obtain ⟨b', hb', _⟩ := exists_mem_interior_convexHull_affineBasis
    (Filter.univ_mem : (univ : Set R3) ∈ 𝓝 (0 : R3))
  let e : Fin (Module.finrank ℝ R3 + 1) ≃ Fin 4 := finCongr (by rw [finrank_euclideanSpace_fin])
  let b := b'.reindex e
  have hb : 0 ∈ interior (solid b) := by simpa [b, solid] using hb'
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hb)
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball 0).mp hS
  let c := (max r 0 + 1) / ε
  have hc : 0 < c := div_pos (by positivity) hε
  let d : AffineBasis (Fin 4) ℝ R3 := Units.mk0 c hc.ne' • b
  refine ⟨d, ?_⟩
  have hd : interior (solid d) = c • interior (solid b) := by
    simp [solid, d, Pi.smul_def, range_smul, convexHull_smul, interior_smul₀, hc.ne']
  rw [hd]
  apply hr.trans
  trans c • ball (0 : R3) ε
  swap
  · exact smul_set_mono hball
  rw [smul_ball hc.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hc,
    show c * ε = max r 0 + 1 by exact div_mul_cancel₀ _ hε.ne']
  exact ball_subset_ball (by linarith [le_max_left r 0])

/-- All cells in the closed cover carry a single affine formula apiece. The
cover can overlap, and the affine formulas are only prescribed on their cells. -/
def AffineCoverOn (f : R3 → R3) (D : Set R3) : Prop :=
  ∃ T : Finset (Fin 4 → R3), (⋃ t ∈ T, solid t) = D ∧
    ∀ t ∈ T, AffineIndependent ℝ t ∧ ∃ A : R3 →ᵃ[ℝ] R3, EqOn f A (solid t)

theorem AffineCoverOn.continuousOn {f : R3 → R3} {D : Set R3}
    (hf : AffineCoverOn f D) : ContinuousOn f D := by
  obtain ⟨T, rfl, h⟩ := hf
  rw [show (⋃ t ∈ T, solid t) = ⋃ i : T, solid i by ext; simp]
  apply (locallyFinite_of_finite _).continuousOn_iUnion
  · exact fun i => ((finite_range i.val).isCompact_convexHull ℝ).isClosed
  · intro i
    obtain ⟨A, hA⟩ := (h i i.property).2
    exact A.continuous_of_finiteDimensional.continuousOn.congr hA

/-- A boundary-fixed homeomorphism of a closed subset extends by the identity. -/
theorem extend_closed_homeomorph {D : Set R3} (hD : IsClosed D) (k : D ≃ₜ D)
    (boundary : ∀ x : D, x.val ∈ frontier D → k x = x) :
    ∃ g : R3 ≃ₜ R3, (∀ x : D, g x.val = (k x).val) ∧ EqOn g id Dᶜ := by
  classical
  let G (u : D ≃ₜ D) : Equiv.Perm R3 := Equiv.Perm.extendDomain u.toEquiv (Equiv.refl D)
  have inside (u : D ≃ₜ D) {x : R3} (hx : x ∈ D) : G u x = u ⟨x, hx⟩ :=
    Equiv.Perm.extendDomain_apply_subtype u.toEquiv (Equiv.refl D) hx
  have outside (u : D ≃ₜ D) {x : R3} (hx : x ∉ D) : G u x = x :=
    Equiv.Perm.extendDomain_apply_not_subtype u.toEquiv (Equiv.refl D) hx
  have cont (u : D ≃ₜ D) (hu : ∀ x : D, x.val ∈ frontier D → u x = x) :
      Continuous (G u) := by
    have h₁ : ContinuousOn (G u) D := continuousOn_iff_continuous_domRestrict.mpr
      ((continuous_subtype_val.comp u.continuous).congr fun x => (inside u x.2).symm)
    have h₂ : ContinuousOn (G u) (interior D)ᶜ := by
      apply continuousOn_id.congr
      intro x hx
      by_cases hxD : x ∈ D
      · rw [inside u hxD, hu ⟨x, hxD⟩ ⟨subset_closure hxD, hx⟩]; rfl
      · exact outside u hxD
    have hU : D ∪ (interior D)ᶜ = univ := by
      apply eq_univ_of_forall
      intro x
      by_cases hx : x ∈ interior D
      · exact Or.inl (interior_subset hx)
      · exact Or.inr hx
    exact continuousOn_univ.mp (hU ▸ h₁.union_of_isClosed h₂ hD isOpen_interior.isClosed_compl)
  let g : R3 ≃ₜ R3 := ⟨G k, cont k boundary,
    cont k.symm (fun x hx => k.symm_apply_eq.mpr (boundary x hx).symm)⟩
  exact ⟨g, fun x => inside k x.2, fun _ hx => outside k hx⟩

/-- Extending a boundary-fixed bijection on a compact polyhedron by identity
produces a compactly supported PL homeomorphism with the original formulas. -/
theorem extend_affine_cover {D : Set R3} (f : R3 → R3) (hc : IsCompact D)
    (hf : BijOn f D D) (hb : EqOn f id (frontier D)) (hT : AffineCoverOn f D) :
    ∃ g : R3 ≃ₜ R3, FinitePL g ∧ EqOn g f D ∧ EqOn g id Dᶜ := by
  classical
  let : CompactSpace D := isCompact_iff_compactSpace.mp hc
  let k : D ≃ₜ D := (show Continuous (fun x : D => (⟨f x, hf.mapsTo x.property⟩ : D)) from
    (continuousOn_iff_continuous_domRestrict.mp hT.continuousOn).subtype_mk _).homeoOfEquivCompactToT2
      (f := hf.equiv)
  have boundary (x : D) (hx : x.val ∈ frontier D) : k x = x := Subtype.ext (hb hx)
  obtain ⟨g, hg, hoff⟩ := extend_closed_homeomorph hc.isClosed k boundary
  have heq : EqOn g f D := fun x hx => hg ⟨x, hx⟩
  refine ⟨g, ?_, heq, hoff⟩
  obtain ⟨T, hD, h⟩ := hT
  refine ⟨T, ?_, ?_⟩
  · intro t ht
    obtain ⟨hi, A, hA⟩ := h t ht
    exact ⟨hi, A, fun x hx => (heq (hD ▸ mem_iUnion₂_of_mem ht hx)).trans (hA hx)⟩
  · intro x hx
    apply hoff
    simpa [← hD] using hx

/-- Restriction to an enclosing solid preserves the marked pair and fixes the
entire boundary whenever the support lies in the interior. -/
theorem restrict_pair {A B K D : Set R3} (h : R3 ≃ₜ R3) (hoff : EqOn h id Kᶜ)
    (hK : K ⊆ interior D) (hAB : h '' A = B) :
    ∃ k : D ≃ₜ D, (∀ x : D, x.val ∈ frontier D → k x = x) ∧
      ∀ x : D, x.val ∈ A ↔ (k x).val ∈ B := by
  have hfix {x : R3} (hx : x ∉ D) : h x = x := hoff (fun h => hx (interior_subset (hK h)))
  have hm (x : R3) : x ∈ D ↔ h x ∈ D := by
    constructor
    · intro hx
      by_contra hout
      exact hout ((h.injective (hfix hout)).symm ▸ hx)
    · contrapose
      exact fun hx => (hfix hx).symm ▸ hx
  refine ⟨h.subtype hm, ?_, ?_⟩
  · intro x hx
    apply Subtype.ext
    exact hoff (fun h => hx.2 (hK h))
  · intro x
    change x.val ∈ A ↔ h x.val ∈ B
    rw [← hAB, h.injective.mem_set_image]

/-- Relative PL replacement for marked tetrahedra suffices for the ambient theorem. -/
theorem finitePL_of_relative_tetrahedron
    (replacePair : ∀ (b : AffineBasis (Fin 4) ℝ R3) (P Q : PLKnot),
      P.IsSimple → Q.IsSimple → P.image ⊆ interior (solid b) → Q.image ⊆ interior (solid b) →
      ∀ h : solid b ≃ₜ solid b, (∀ x : solid b, x.val ∈ frontier (solid b) → h x = x) →
      (∀ x : solid b, x.val ∈ P.image ↔ (h x).val ∈ Q.image) →
      ∃ f : R3 → R3, BijOn f (solid b) (solid b) ∧ EqOn f id (frontier (solid b)) ∧
        f '' P.image = Q.image ∧ AffineCoverOn f (solid b))
    (P Q : PLKnot) (h : R3 ≃ₜ R3) (K : Set R3) (hP : P.IsSimple) (hQ : Q.IsSimple)
    (hc : IsCompact K) (hoff : EqOn h id Kᶜ) (hPQ : h '' P.image = Q.image) :
    ∃ g : R3 ≃ₜ R3, FinitePL g ∧ g '' P.image = Q.image := by
  obtain ⟨b, hsub⟩ := exists_enclosing_tetrahedron
    ((hc.union ((isCompact_polygon_image P).union (isCompact_polygon_image Q))).isBounded)
  have hPins : P.image ⊆ interior (solid b) := fun _ hx => hsub (Or.inr (Or.inl hx))
  have hQins : Q.image ⊆ interior (solid b) := fun _ hx => hsub (Or.inr (Or.inr hx))
  obtain ⟨k, hk, hmark⟩ := restrict_pair h hoff (fun _ hx => hsub (Or.inl hx)) hPQ
  obtain ⟨f, hf, hboundary, him, hcover⟩ := replacePair b P Q hP hQ hPins hQins k hk hmark
  obtain ⟨g, hg, hgf, _⟩ :=
    extend_affine_cover f ((finite_range _).isCompact_convexHull ℝ) hf hboundary hcover
  exact ⟨g, hg, ((hgf.mono (hPins.trans interior_subset)).image_eq).trans him⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
