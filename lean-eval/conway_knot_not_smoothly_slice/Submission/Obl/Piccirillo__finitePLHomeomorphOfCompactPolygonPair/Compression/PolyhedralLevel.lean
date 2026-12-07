-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/PolyhedralLevel.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.RegularLevelShift
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.PolygonMesh
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.SquareCap
import Submission.Obl.Piccirillo__piecewiseAffineCoordinatesForSmoothGerm.Perturbation

/-! Polyhedralizing a compact regular level together with both of its
closed sides by a single ambient homeomorphism. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Metric Filter Topology Geometry LeanEval.KnotTheory
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions
open Submission.Lib.CubicalNeighborhood Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__piecewiseAffineCoordinatesForSmoothGerm
open scoped ContDiff Topology

private theorem cuts_scalar_zero (L : Cut) : HasCutPlanes {x | L x = 0} := by
  classical
  refine ⟨{L,-L},fun T h x hx y hy => ?_⟩
  have lo := hy L (h (by simp)) (show 0 ≤ L x from le_of_eq (Eq.symm hx))
  have hi := hy (-L) (h (by simp)) (show 0 ≤ (-L) x by change 0 ≤ -(L x); rw [hx]; simp)
  exact le_antisymm (neg_nonneg.mp hi) lo

private theorem regular_frontiers (ρ : R3 → ℝ) (hc : Continuous ρ)
    (reg : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) :
    frontier {x | ρ x ≤ 0} = {x | ρ x = 0} ∧
      frontier {x | 0 ≤ ρ x} = {x | ρ x = 0} := by
  constructor
  · apply (frontier_le_subset_eq hc continuous_const).antisymm
    intro x hx
    refine ⟨subset_closure (show x ∈ {y | ρ y ≤ 0} from le_of_eq hx),fun h => ?_⟩
    have ext : IsLocalMax ρ x := by
      filter_upwards [mem_interior_iff_mem_nhds.mp h] with y hy
      exact (show ρ y ≤ 0 from hy).trans (le_of_eq (Eq.symm hx))
    exact reg x hx ext.fderiv_eq_zero
  · refine Subset.antisymm (fun x hx => Eq.symm (frontier_le_subset_eq continuous_const hc hx)) ?_
    intro x hx
    refine ⟨subset_closure (show x ∈ {y | 0 ≤ ρ y} from le_of_eq (Eq.symm hx)),fun h => ?_⟩
    have ext : IsLocalMin ρ x := by
      filter_upwards [mem_interior_iff_mem_nhds.mp h] with y hy
      exact (le_of_eq hx).trans (show 0 ≤ ρ y from hy)
    exact reg x hx ext.fderiv_eq_zero

private theorem cuts_of_local_affine_level (S U : Set R3) (compact : IsCompact S)
    (openU : IsOpen U) (inside : S ⊆ U) (F : Finset Cut) (q : R3 → R3)
    (forms : ∀ x, ∃ A : R3 →ᵃ[ℝ] R3, ∀ y, KeepsSigns F x y → q y = A y)
    (level : ∀ x ∈ U, x ∈ S ↔ (q x) 0 = 0) : HasCutPlanes S := by
  classical
  obtain ⟨K,fin,inner,outer,cell⟩ := neighborhood_in_cells compact openU inside F
  let := fin.to_subtype
  have choose (s : K.faces) : ∃ L : Cut, ∀ x ∈ convexHull ℝ (s.val : Set R3), (q x) 0 = L x := by
    obtain ⟨p,_,cp⟩ := cell s.val s.property
    obtain ⟨A,hA⟩ := forms p
    refine ⟨(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).toLinearMap.toAffineMap.comp A,
      fun x hx => congrArg (fun z : R3 => z 0) (hA _ (cp _ hx))⟩
  choose L aff using choose
  let Z (s : K.faces) := convexHull ℝ (s.val : Set R3) ∩ {x | L s x = 0}
  have eq : S = ⋃ s, Z s := by
    ext x
    constructor
    · intro h
      obtain ⟨s,hs,hx⟩ := K.mem_space_iff.mp (interior_subset (inner h))
      exact mem_iUnion.mpr ⟨⟨s,hs⟩, hx,(aff ⟨s,hs⟩ x hx).symm.trans ((level x (inside h)).mp h)⟩
    · intro h
      obtain ⟨s,hx⟩ := mem_iUnion.mp h
      exact (level x (outer (K.convexHull_subset_space s.property hx.1))).mpr ((aff s x hx.1).trans hx.2)
  rw [eq]
  exact HasCutPlanes.iUnion Z (fun s => cuts_inter (cuts_convexHull s.val) (cuts_scalar_zero (L s)))

theorem polyhedral_regular_level_coordinates (ρ : R3 → ℝ) (smooth : ContDiff ℝ ∞ ρ)
    (compact : IsCompact {x | ρ x = 0}) (reg : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) :
    ∃ (e : R3 ≃ₜ R3) (b : AffineBasis (Fin 4) ℝ R3), HasCutPlanes (e '' {x | ρ x = 0}) ∧
      HasCutPlanes (e '' {x | ρ x ≤ 0}) ∧ HasCutPlanes (e '' {x | 0 ≤ ρ x}) ∧
      EqOn e.symm id (interior (solid b))ᶜ ∧
      Submission.Lib.SmoothTetrahedra.RegularCoverOn e.symm (solid b) ∧
      e '' {x | ρ x = 0} ⊆ interior (solid b) := by
  let S := {x | ρ x = 0}
  obtain ⟨shift,U,ss,zero,opened,axis,shiftLaw⟩ := smooth_regular_level_shift ρ smooth compact reg
  obtain ⟨N,B,opN,opB,sN,b0,tube⟩ := generalized_tube_lemma compact
    (isCompact_singleton (x := (0:ℝ))) opened axis
  obtain ⟨C,cc,sC,cN⟩ := exists_compact_between compact opN sN
  obtain ⟨b,bin⟩ := exists_enclosing_tetrahedron cc
  obtain ⟨β,sβ,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior cc.isClosed bin
  obtain ⟨r,hr,within⟩ := compact.exists_thickening_subset_open isOpen_interior sC
  obtain ⟨τ,hτ,small⟩ := Metric.mem_nhds_iff.mp (opB.mem_nhds (b0 (mem_singleton (0:ℝ))))
  let h (x : R3) := ρ x • (EuclideanSpace.single (0:Fin 3) (1:ℝ))
  have sh : ContDiff ℝ ∞ h := smooth.smul contDiff_const
  have coord (x : R3) : h x 0 = ρ x := by simp [h, PiLp.smul_apply, EuclideanSpace.single]
  let Φ (p : R3 × R3) := β p.1 • shift (p.1,p.2 0)
  have sΦ : ContDiff ℝ ∞ Φ := (sβ.comp contDiff_fst).smul
    (ss.comp (contDiff_fst.prodMk ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).contDiff.comp contDiff_snd)))
  obtain ⟨v,q,F,off,regular,formula,near,approx,forms⟩ := coordinate_perturbation b sh sΦ
    (fun x => by simp [Φ,zero]) (fun x hx a => by simp [Φ, notMem_support.mp (supp ▸ hx)]) hr hτ
  have localFormula (x : R3) (hx : x ∈ C) : ρ (v x) = (q x) 0 := by
    let t := (q x - h x) 0
    have ht : t ∈ B := small (by
      rw [mem_ball_zero_iff]
      change ‖(q x) 0 - (h x) 0‖ < τ
      rw [← dist_eq_norm]
      exact (PiLp.dist_apply_le (q x) (h x) 0).trans_lt (approx x (interior_subset (bin hx))))
    have law := shiftLaw (x,t) (tube ⟨cN hx,ht⟩)
    rw [formula]
    change ρ (x + β x • shift (x,t)) = _
    rw [(one x).mp hx, one_smul, law]
    dsimp [t]
    rw [coord]
    ring
  let e := v.symm
  have eqS : e '' S = v ⁻¹' S := e.image_eq_preimage_symm S
  have cS : IsCompact (e '' S) := compact.image e.continuous
  have eC : e '' S ⊆ interior C := by
    rintro _ ⟨x,hx,rfl⟩
    apply within
    refine mem_thickening_iff.mpr ⟨x,hx,?_⟩
    simpa [e,dist_comm] using near (v.symm x)
  have cut : HasCutPlanes (e '' S) := cuts_of_local_affine_level (e '' S) (interior C)
    cS isOpen_interior eC F q forms (by
      intro x hx
      rw [eqS]
      change ρ (v x) = 0 ↔ _
      rw [localFormula x (interior_subset hx)])
  obtain ⟨neg,pos⟩ := regular_frontiers ρ smooth.continuous reg
  refine ⟨e,b,cut,HasCutPlanes.of_frontier (e.isClosedMap _ (isClosed_le smooth.continuous continuous_const)) ?_,
    HasCutPlanes.of_frontier (e.isClosedMap _ (isClosed_le continuous_const smooth.continuous)) ?_,
    off,regular,eC.trans (interior_subset.trans bin)⟩
  · rw [← e.image_frontier,neg]
    exact cut
  · rw [← e.image_frontier,pos]
    exact cut

theorem polyhedral_regular_level (ρ : R3 → ℝ) (smooth : ContDiff ℝ ∞ ρ)
    (compact : IsCompact {x | ρ x = 0}) (reg : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) :
    ∃ e : R3 ≃ₜ R3, HasCutPlanes (e '' {x | ρ x = 0}) ∧
      HasCutPlanes (e '' {x | ρ x ≤ 0}) ∧ HasCutPlanes (e '' {x | 0 ≤ ρ x}) := by
  obtain ⟨e,_,zero,neg,pos,_⟩ := polyhedral_regular_level_coordinates ρ smooth compact reg
  exact ⟨e,zero,neg,pos⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
