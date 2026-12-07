import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.PolyhedralWeights
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.LocalizedTranslations

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function Geometry AffineMap LeanEval.KnotTheory
open Lib.PolygonalMoves Lib.PolyhedralRegions
open Piccirillo__rectangularLinkOfGridReading (finitePL_symm finitePL_trans)
open scoped NNReal Topology

/-- Affine weights for moving the central vertex of a straight star while fixing
an arbitrary compact polyhedral obstacle touching its rays only at their tips. -/
theorem star_weight {ι : Type*} [Finite ι] (p : ι → R3) (z : R3) (C : Set R3)
    (cC : IsCompact C) (polyC : HasCutPlanes C) (ne : ∀ i, p i ≠ z)
    (separate : ∀ i j, i ≠ j → segment ℝ (p i) z ∩ segment ℝ (p j) z ⊆ {z})
    (away : ∀ i, segment ℝ (p i) z ∩ C ⊆ {p i}) :
    ∃ (w : R3 → ℝ) (L : ℝ≥0) (K : Set R3), Piccirillo__collarTriangulatedRegion.Formulas w ∧
      LipschitzWith L w ∧ IsCompact K ∧ EqOn w 0 Kᶜ ∧ EqOn w 0 C ∧
      ∀ i (u : ℝ), u ∈ Icc 0 1 → w (lineMap (p i) z u) = u := by
  classical
  let v (x : R3) : ℝ := if x = z then 1 else 0
  have indep (i : ι) : AffineIndependent ℝ ((↑) : ({p i,z} : Finset R3) → R3) := by
    change AffineIndepOn ℝ _root_.id (({p i,z} : Finset R3) : Set R3)
    simpa only [Finset.coe_insert,Finset.coe_singleton] using (affineIndepOn_pair (k := ℝ) (p i) z)
  choose B hB using fun i => face_interpolant (s := {p i,z}) (indep i) v
  have start (i : ι) : B i (p i) = 0 := (hB i (Finset.mem_insert_self ..)).trans (ite_eq_right (ne i))
  have finish (i : ι) : B i z = 1 := (hB i (by simp)).trans (ite_eq_left rfl)
  let S : Option ι → Set R3 := fun i => i.elim C (fun j => segment ℝ (p j) z)
  let M : Option ι → R3 →ᵃ[ℝ] ℝ := fun i => i.elim 0 B
  have comp (i : Option ι) : IsCompact (S i) := by
    cases i with
    | none => exact cC
    | some i => simpa only [S,Option.elim_some,Finset.coe_insert,Finset.coe_singleton,convexHull_pair] using ({p i,z} : Finset R3).finite_toSet.isCompact_convexHull ℝ
  have cuts (i : Option ι) : HasCutPlanes (S i) := by
    cases i with
    | none => exact polyC
    | some i => simpa only [S,Option.elim_some,Finset.coe_insert,Finset.coe_singleton,convexHull_pair]
        using cuts_convexHull ({p i,z} : Finset R3)
  have agree (i j : Option ι) : EqOn (M i) (M j) (S i ∩ S j) := by
    intro x hx
    cases i with
    | none => cases j with
      | none => rfl
      | some j => exact (away j ⟨hx.2,hx.1⟩ : x = p j) ▸ (start j).symm
    | some i => cases j with
      | none => exact (away i hx : x = p i) ▸ start i
      | some j =>
        rcases eq_or_ne i j with rfl | hij
        · rfl
        · exact (separate i j hij hx : x = z) ▸ (finish i).trans (finish j).symm
  obtain ⟨w,L,K,hw,lip,cK,_,off,eq⟩ := extend_polyhedral_weights S comp cuts M agree isOpen_univ (fun _ => subset_univ _)
  refine ⟨w,L,K,hw,lip,cK,off,eq none,fun i u hu => ?_⟩
  have he := eq (some i) (lineMap_mem_segment ℝ (p i) z hu)
  change w (lineMap (p i) z u) = B i (lineMap (p i) z u) at he
  rw [he,(B i).apply_lineMap,start,finish]
  simp [lineMap_apply_module]

/-- Finite PL ambient transport of a star along any continuous motion of its
central vertex. Each affine parameter on each leg is preserved and the
stationary polyhedron stays fixed pointwise. -/
theorem move_polygonal_star {ι T : Type*} [Finite ι] [TopologicalSpace T] [PreconnectedSpace T]
    (p : ι → R3) (z : T → R3) (cont : Continuous z) (C : Set R3)
    (compact : IsCompact C) (poly : HasCutPlanes C) (ne : ∀ t i, p i ≠ z t)
    (separate : ∀ t i j, i ≠ j → segment ℝ (p i) (z t) ∩ segment ℝ (p j) (z t) ⊆ {z t})
    (away : ∀ t i, segment ℝ (p i) (z t) ∩ C ⊆ {p i}) (s t : T) :
    ∃ k : R3 ≃ₜ R3, FinitePL k ∧ EqOn k id C ∧ ∀ i (u : ℝ), u ∈ Icc 0 1 →
      k (lineMap (p i) (z s) u) = lineMap (p i) (z t) u := by
  let R (a b : T) := ∃ k : R3 ≃ₜ R3, FinitePL k ∧ EqOn k id C ∧ ∀ i (u : ℝ), u ∈ Icc 0 1 →
    k (lineMap (p i) (z a) u) = lineMap (p i) (z b) u
  have sym {a b : T} : R a b → R b a := by
    rintro ⟨k,hk,fix,eq⟩
    exact ⟨k.symm,finitePL_symm hk,fun x hx => k.symm_apply_eq.mpr (fix hx).symm,
      fun i u hu => k.symm_apply_eq.mpr (eq i u hu).symm⟩
  apply PreconnectedSpace.induction₂' R _ _ s t
  · intro a
    obtain ⟨w,L,K,hp,lip,cK,off,fix,edge⟩ := star_weight p (z a) C compact poly (ne a) (separate a) (away a)
    obtain ⟨η,hη,move⟩ := small_weighted_displacements lip hp cK off
    filter_upwards [cont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (z a) hη)] with b hb
    obtain ⟨k,pl,eq⟩ := move (z b-z a) (mem_ball_iff_norm.mp hb)
    have fwd : R a b := by
      refine ⟨k,pl,fun x hx => by simp [eq,fix hx],fun i u hu => ?_⟩
      rw [eq,edge i u hu]
      simp only [lineMap_apply_module]
      module
    exact ⟨fwd,sym fwd⟩
  · refine ⟨?_⟩
    rintro a b c ⟨k,pk,fk,ek⟩ ⟨g,pg,fg,eg⟩
    exact ⟨k.trans g,finitePL_trans pk pg,fun x hx => (congrArg g (fk hx)).trans (fg hx),
      fun i u hu => (congrArg g (ek i u hu)).trans (eg i u hu)⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
