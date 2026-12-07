import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.PolyhedralWeights
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.ConjugateMotion
import Submission.Lib.PolygonSubdivision
import Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL.Geometry

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function AffineMap LeanEval.KnotTheory
open Lib.PolygonalMoves Lib.PolyhedralRegions Lib.PolyhedralPairs Lib.CubicalNeighborhood Lib.PolygonSubdivision
open Piccirillo__collarTriangulatedRegion (Formulas)
open Piccirillo__rectangularLinkOfGridReading (finitePL_of_pieces)
open Piccirillo__mapTriangleMoveThroughFinitePL (side disk disk_le disk_vertices disk_sides)
open scoped NNReal Topology

/-- A positive scalar multiple of the prescribed map is realized as the
displacement of a single compactly supported finite PL homeomorphism. -/
def ScaledDisplacementOn (f : R3 → R3) (D : Set R3) : Prop :=
  ∃ (g : R3 ≃ₜ R3) (s : ℝ), FinitePL g ∧ 0 < s ∧ ∀ x ∈ D, g x = x + s • f x

theorem ScaledDisplacementOn.mono {f : R3 → R3} {D E : Set R3} (h : ScaledDisplacementOn f D) (sub : E ⊆ D) :
    ScaledDisplacementOn f E := by
  obtain ⟨g,s,pl,pos,eq⟩ := h
  exact ⟨g,s,pl,pos,fun x hx => eq x (sub hx)⟩

/-- Any map given by compatible affine formulas on finitely many compact
polyhedra has the same affine subdivisions as a small ambient displacement there. -/
theorem scaled_displacement_of_polyhedra {ι : Type*} [Finite ι] (f : R3 → R3) (S : ι → Set R3)
    (compact : ∀ i, IsCompact (S i)) (cuts : ∀ i, HasCutPlanes (S i))
    (forms : ∀ i, ∃ A : R3 →ᵃ[ℝ] R3, EqOn f A (S i)) : ScaledDisplacementOn f (⋃ i, S i) := by
  choose A eq using forms
  have compat (i j : ι) : EqOn (A i) (A j) (S i ∩ S j) := fun x hx => (eq i hx.1).symm.trans (eq j hx.2)
  obtain ⟨F,k,K,pieces,lip,cK,_,off,same⟩ := extend_polyhedral_weights S compact cuts A compat isOpen_univ (fun _ => subset_univ _)
  let s : ℝ := 1 / (2*((k:ℝ)+1))
  have pos : 0 < s := by dsimp [s]; positivity
  have small : ‖s‖₊ * k ≤ (1/2 : ℝ≥0) := by
    change ‖s‖ * (k:ℝ) ≤ (1/2:ℝ)
    rw [Real.norm_eq_abs,abs_of_pos pos]
    dsimp only [s]
    rw [one_div_mul_eq_div,div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨g,eval⟩ := Piccirillo__piecewiseAffineCoordinatesForSmoothGerm.homeomorph_of_displacement
    (fun x => s • F x) (((lipschitzWith_smul s).comp lip).weaken small)
  have runs : Formulas g := by
    rw [show ⇑g = fun x => x + s • F x from funext eval]
    exact Formulas.id.add (pieces.smul s)
  refine ⟨g,s,finitePL_of_pieces runs cK (fun x hx => by simp [eval,off hx]),pos,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  rw [eval,same i hi,eq i hi]

/-- A compact set of regular germs lies inside a common polyhedral
neighborhood covered by tetrahedra on which the map is affine. -/
theorem tetrahedra_of_germs (f : R3 → R3) (hf : Continuous f) {C : Set R3} (compact : IsCompact C)
    (reg : ∀ x ∈ C, AffineGerm f x) : ∃ A : Finset (Fin 4 → R3), C ⊆ interior (⋃ d ∈ A, solid d) ∧
      ∀ d ∈ A, AffineIndependent ℝ d ∧ ∃ L : R3 →ᵃ[ℝ] R3, EqOn f L (solid d) := by
  classical
  obtain ⟨c,r,_,hin,germs,cQ,region,_⟩ := exists_boxRegion compact (affineGerm_open f) reg
  obtain ⟨F,atQ⟩ := formulas_on_compact f cQ (fun _ hx => germs hx)
  obtain ⟨G,_,hG⟩ := boxRegion_cuts c r
  have cuts : HasCutPlanes (frontier (boxRegion c r)) :=
    ⟨G,fun T sub x hx y hy => hG x hx y (fun L hl => hy L (sub hl))⟩
  obtain ⟨A,cover,info⟩ := affineCover_of_selection cQ region cuts hf.continuousOn F atQ
  exact ⟨A,cover.symm ▸ hin,info⟩

/-- Finitely affine germs near a compact set supply the relative displacement
without imposing any convexity or dimension restriction on the set. -/
theorem scaled_displacement_of_germs (f : R3 → R3) (hf : Continuous f) {C : Set R3} (compact : IsCompact C)
    (reg : ∀ x ∈ C, AffineGerm f x) : ScaledDisplacementOn f C := by
  classical
  obtain ⟨A,hin,info⟩ := tetrahedra_of_germs f hf compact reg
  have h := scaled_displacement_of_polyhedra f (fun d : A => solid d.val)
    (fun d => (finite_range d.val).isCompact_convexHull ℝ)
    (fun d => by simpa only [solid,Finset.coe_image,Finset.coe_univ,image_univ] using cuts_convexHull (Finset.univ.image d.val))
    (fun d => (info d.val d.2).2)
  rw [iUnion_subtype (· ∈ A)] at h
  exact h.mono (hin.trans interior_subset)

private theorem recover_formula {g : R3 ≃ₜ R3} {f : R3 → R3} {D E : Set R3} {s : ℝ} (pos : 0 < s)
    (displ : ∀ x ∈ D, g x = x+s • f x) (sub : E ⊆ D) {A : R3 →ᵃ[ℝ] R3} (eq : EqOn g A E) :
    ∃ B : R3 →ᵃ[ℝ] R3, EqOn f B E := by
  refine ⟨s⁻¹ • (A-AffineMap.id ℝ R3),fun x hx => ?_⟩
  change f x = s⁻¹ • (A x-x)
  rw [←eq hx,displ x (sub hx),add_sub_cancel_left,inv_smul_smul₀ pos.ne']

theorem ScaledDisplacementOn.segment_induction {f : R3 → R3} {S : Set R3} (h : ScaledDisplacementOn f S)
    (R : R3 → R3 → Prop) (leaf : ∀ a b, side a b ⊆ S → ∀ A : R3 →ᵃ[ℝ] R3, EqOn f A (side a b) → R a b)
    (cut : ∀ a b p, p ∈ openSegment ℝ a b → R a p → R p b → R a b) : ∀ a b, side a b ⊆ S → R a b := by
  obtain ⟨g,s,pl,pos,displ⟩ := h
  apply finitePL_segment_induction g pl (fun a b => side a b ⊆ S → R a b)
  · intro a b A eq sub
    obtain ⟨B,hB⟩ := recover_formula pos displ sub eq
    exact leaf a b sub B hB
  · intro a b p hp left right sub
    have hm := openSegment_subset_segment ℝ a b hp
    have parts : side a p ∪ side p b ⊆ S := (Piccirillo__mapTriangleMoveThroughFinitePL.split_side hm).le.trans sub
    exact cut a b p hp (left (union_subset_iff.mp parts).1) (right (union_subset_iff.mp parts).2)

theorem ScaledDisplacementOn.triangle_induction {f : R3 → R3} {S : Set R3} (h : ScaledDisplacementOn f S)
    (R : Set R3 → Prop) (leaf : ∀ a b c, disk a b c ⊆ S → ∀ A : R3 →ᵃ[ℝ] R3, EqOn f A (disk a b c) → R {a,b,c})
    (cut : ∀ a b c p, p ∈ openSegment ℝ a b → R {a,p,c} → R {p,b,c} → R {a,b,c}) :
    ∀ a b c, disk a b c ⊆ S → R {a,b,c} := by
  obtain ⟨g,s,pl,pos,displ⟩ := h
  apply finitePL_triangle_induction g pl (fun V => convexHull ℝ V ⊆ S → R V)
  · intro a b c A eq sub
    obtain ⟨B,hB⟩ := recover_formula pos displ sub eq
    exact leaf a b c sub B hB
  · intro a b c p hp left right sub
    have v := disk_vertices a b c
    have m := (disk_sides a b c).1 (openSegment_subset_segment ℝ a b hp)
    apply cut a b c p hp
    · exact left ((disk_le (convex_convexHull ..) v.1 m v.2.2).trans sub)
    · exact right ((disk_le (convex_convexHull ..) m v.2.1 v.2.2).trans sub)

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
