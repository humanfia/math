import Submission.Obl.Surgery__localizedTetrahedronTori.SpatialCutoffs

/-! The six primitives may be extended separately on the target to
globally smooth forms. Their derivatives have the desired values on the
maximally enlarged paired rooms. These target products are allowed to
overlap across different edges. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.GlobalPrimitives

open Submission.Lib TetrahedronIntegral DiskAngular DiskPages DiskPages.Placement
open LinkedSpines SixSpatialEdges DrilledPages SpatialCutoffs RoundLink Set Filter Topology
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open scoped ContDiff

noncomputable section

variable {R : Fin 4 → ℝ} {r : Fin 4 → Fin 3 → ℝ} (P : Placement R r)

def room (l : Leaf) := P.chart (owner l) '' enlarged l R r

theorem compact_room (l : Leaf) : IsCompact (room P l) :=
  (compact_piece ..).image (P.chart _).continuous

theorem contains_body (l : Leaf) : P.room (owner l) ⊆ room P l := image_mono (body_subset_enlarged ..)

theorem apart (l : Leaf) : Disjoint (room P l) (room P (other l)) := by
  apply P.separate _ _ (different l)
  intro m h₁ h₂
  have eq := incidences m l h₁ h₂
  simp [eq]

/-- Both full fillings may be thickened while remaining separated. -/
theorem padded (l : Leaf) :
    ∃ U V : Set E, IsOpen U ∧ IsOpen V ∧ room P l ⊆ U ∧ room P (other l) ⊆ V ∧
      IsCompact (closure U) ∧ IsCompact (closure V) ∧ Disjoint (closure U) (closure V) := by
  obtain ⟨A,B,hA,hB,ha,hb,h⟩ := normal_separation (compact_room P l).isClosed
    (compact_room P (other l)).isClosed (apart P l)
  obtain ⟨U,hU,h1,h2,h3⟩ := exists_open_between_and_isCompact_closure (compact_room P l) hA ha
  obtain ⟨V,hV,k1,k2,k3⟩ := exists_open_between_and_isCompact_closure (compact_room P (other l)) hB hb
  exact ⟨U,V,hU,hV,h1,k1,h3,k3,h.mono h2 k2⟩

def product (e : Fin 6) := room P (true,e) ×ˢ room P (false,e)

theorem compact_product (e : Fin 6) : IsCompact (product P e) :=
  (compact_room P _).prod (compact_room P _)

theorem valid_product (hr : ∀ i j, 0 < r i j) (e : Fin 6) : product P e ⊆ P.valid e := by
  rintro ⟨x,y⟩ ⟨⟨u,hu,rfl⟩,⟨v,hv,rfl⟩⟩
  apply P.enlarged_valid hr
  · change (P.chart _).symm (P.chart _ u) ∈ _
    rwa [Diffeomorph.symm_apply_apply]
  · change (P.chart _).symm (P.chart _ v) ∈ _
    rwa [Diffeomorph.symm_apply_apply]

theorem exists_potential (hr : ∀ i j, 0 < r i j) (e : Fin 6) :
    ∃ A : Prism.Form Pair 2, ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧
      ∀ p ∈ product P e, A =ᶠ[𝓝 p] P.primitive e := by
  obtain ⟨A,hs,_,hc,hg⟩ := localize (compact_product P e) (P.isOpen_valid e) (valid_product P hr e)
    (P.primitive e) (fun _ hx ↦ (P.identity_on_valid e hx).1)
  exact ⟨A,hs,hc,hg⟩

variable (hr : ∀ i j, 0 < r i j)

def potential (e : Fin 6) := (exists_potential P hr e).choose

theorem smooth_potential (e : Fin 6) : ContDiff ℝ ∞ (potential P hr e) :=
  (exists_potential P hr e).choose_spec.1

theorem on_product (e : Fin 6) {p : Pair} (hp : p ∈ product P e) :
    extDeriv (potential P hr e) p = pull (P.model e) linkProductForm p - pull chordMap normalizedAngular p :=
  ((exists_potential P hr e).choose_spec.2.2 p hp).extDeriv_eq.trans
    (P.identity_on_valid e (valid_product P hr e hp)).2

end
end Submission.Obl.Surgery__localizedTetrahedronTori.GlobalPrimitives
