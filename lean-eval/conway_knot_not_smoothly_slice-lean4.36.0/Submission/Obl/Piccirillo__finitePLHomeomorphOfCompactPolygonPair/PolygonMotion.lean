import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PolygonCorrespondence
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PolyhedralMotion
import Submission.Lib.KnotMotion

open LeanEval.KnotTheory Geometry Set Function Filter
open Submission.Lib.PolygonalMoves Submission.Lib.PolygonMotion Submission.Lib.KnotMotion
open scoped Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

open SimplicialPairs

/-- On a fixed polygon, sufficiently small changes affine on its edges extend
to a finite PL homeomorphism. Only finitely many sample displacements need
to be controlled, and the map agrees on the entire polygon. -/
theorem local_polygon_extension (P : PLKnot) :
    ∃ (S : Finset R3) (ε : ℝ), (S : Set R3) ⊆ P.image ∧ 0 < ε ∧
      ∀ f : R3 → R3, (∀ i : Fin P.vertices.length, ∃ A : R3 →ᵃ[ℝ] R3,
        EqOn f A (segment ℝ (vertex P i.val) (vertex P (i.val+1)))) →
      (∀ z ∈ S, ‖f z - z‖ < ε) → ∃ g : R3 ≃ₜ R3, FinitePL g ∧ EqOn g f P.image := by
  classical
  let D (i : Fin P.vertices.length) := segment ℝ (vertex P i.val) (vertex P (i.val+1))
  let V (i : Fin P.vertices.length) : Finset R3 := {vertex P i.val,vertex P (i.val+1)}
  have hv (i) : convexHull ℝ (V i : Set R3) = D i := by simp [V,D,convexHull_pair]
  obtain ⟨S,ε,sub,pos,extend⟩ := local_polyhedral_extension D
    (fun i => hv i ▸ Submission.Lib.PolyhedralRegions.cuts_convexHull (V i))
    (fun i => hv i ▸ (V i).finite_toSet.isCompact_convexHull ℝ)
  have image : P.image = ⋃ i, D i := image_eq_union_segments P
  exact ⟨S,ε,image ▸ sub,pos,fun f affine small => image ▸ extend f affine small⟩

/-- A locally moving family of labeled polygons remains in one finite PL
ambient equivalence class near each simple member. -/
theorem locally_finitePL_polygons {X : Type*} [TopologicalSpace X] (V : X → PLKnot)
    (n : ℕ) (hn : ∀ q, (V q).vertices.length = n)
    (hc : ∀ s : ℝ, Continuous (fun q => plCurve (V q).vertices s))
    (t : X) (hP : (V t).IsSimple) :
    ∀ᶠ q in 𝓝 t, ∃ g : R3 ≃ₜ R3, FinitePL g ∧ g '' (V t).image = (V q).image := by
  classical
  let P := V t
  obtain ⟨S,ε,hS,hε,hm⟩ := local_polygon_extension P
  have close (z : S) : ∀ᶠ q in 𝓝 t, ‖matchPolygon P (V q) z.val - z.val‖ < ε := by
    have hcont : Continuous (fun q => ‖matchPolygon P (V q) z.val - z.val‖) :=
      ((hc (polygonTime P z.val)).sub continuous_const).norm
    have hcentre : matchPolygon P (V t) z.val = z.val := (polygonTime_spec P (hS z.property)).2
    exact hcont.continuousAt (gt_mem_nhds (by simpa only [hcentre,sub_self,norm_zero] using hε))
  filter_upwards [eventually_all.mpr close] with q hq
  have hlen := (hn q).trans (hn t).symm
  obtain ⟨g,hg,heq⟩ := hm (matchPolygon P (V q)) (matchPolygon_on_segment P (V q) hP hlen)
    (fun z hz => hq ⟨z,hz⟩)
  exact ⟨g,hg,heq.image_eq.trans (matchPolygon_image P (V q) hP hlen)⟩

/-- Transitivity and inverses make local ambient equivalence constant on a
connected parameter space. -/
theorem finitePL_of_polygon_family {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (V : X → PLKnot) (n : ℕ) (hn : ∀ q, (V q).vertices.length = n)
    (hc : ∀ s : ℝ, Continuous (fun q => plCurve (V q).vertices s))
    (hs : ∀ q, (V q).IsSimple) (t u : X) :
    ∃ g : R3 ≃ₜ R3, FinitePL g ∧ g '' (V t).image = (V u).image := by
  let M (a b : X) : Prop := ∃ g : R3 ≃ₜ R3, FinitePL g ∧ g '' (V a).image = (V b).image
  have hrefl (a : X) : M a a := ⟨Homeomorph.refl _,finitePL_id,image_id _⟩
  have htrans {a b c : X} : M a b → M b c → M a c := by
    rintro ⟨g,hg,he⟩ ⟨k,hk,hf⟩
    exact ⟨g.trans k,finitePL_trans hg hk, (image_comp k g _).trans ((congrArg (k '' ·) he).trans hf)⟩
  have hsym {a b : X} : M a b → M b a := by
    rintro ⟨g,hg,he⟩
    refine ⟨g.symm, finitePL_symm hg, ?_⟩
    rw [← he, ← image_comp]
    simp
  have near (a : X) : ∀ᶠ b in 𝓝 a, M a b := locally_finitePL_polygons V n hn hc a (hs a)
  let A := {a | M t a}
  have hop : IsOpen A := isOpen_iff_mem_nhds.mpr (fun a ha => (near a).mono fun b hb => htrans ha hb)
  have hcomp : IsOpen Aᶜ := isOpen_iff_mem_nhds.mpr (fun a ha =>
    (near a).mono fun b hab hb => ha (htrans hb (hsym hab)))
  exact eq_univ_iff_forall.mp ((show IsClopen A from ⟨isOpen_compl_iff.mp hcomp,hop⟩).eq_univ ⟨t,hrefl t⟩) u

/-- The vertex move relation in the knot problem admits ambient realizations
by the exact FinitePL maps. -/
theorem finitePL_of_vertexStep {P Q : PLKnot} (h : VertexStep P Q) :
    ∃ g : R3 ≃ₜ R3, FinitePL g ∧ g '' P.image = Q.image := by
  obtain ⟨_,_,he | ⟨V,h0,h1,hV,hc⟩⟩ := h
  · exact ⟨Homeomorph.refl _,finitePL_id,(image_id _).trans he⟩
  have hvertex (j : ℤ) : Continuous (fun t => vertex (V t) j) := by
    let a := (j % (P.vertices.length : ℤ)).toNat
    have hn : (0 : ℤ) < P.vertices.length := by exact_mod_cast (by have := P.three_le; omega : 0 < P.vertices.length)
    have ha : a < P.vertices.length := by
      have hlt := Int.emod_lt_of_pos j hn
      have hge := Int.emod_nonneg j hn.ne'
      dsimp [a]
      omega
    simpa only [vertex, (hV _).2, a] using hc ⟨a,ha⟩
  have hcurve (s : ℝ) : Continuous (fun t => plCurve (V t).vertices s) := by
    simp_rw [pl_floor, edgeVelocity]
    exact (hvertex ⌊s⌋).add ((continuous_const (y := Int.fract s)).smul
      ((hvertex (⌊s⌋ + 1)).sub (hvertex ⌊s⌋)))
  simpa only [h0,h1] using finitePL_of_polygon_family V P.vertices.length (fun t => (hV t).2)
    hcurve (fun t => (hV t).1) 0 1

/-- A finite chain of polygon vertex moves realizes an ambient finite PL
homeomorphism, including changes of presentation with the same image. -/
theorem finitePL_of_vertexSteps {P Q : PLKnot} (h : Relation.EqvGen VertexStep P Q) :
    ∃ g : R3 ≃ₜ R3, FinitePL g ∧ g '' P.image = Q.image := by
  induction h with
  | rel P Q h => exact finitePL_of_vertexStep h
  | refl P => exact ⟨Homeomorph.refl _,finitePL_id,image_id _⟩
  | symm P Q _ ih =>
    obtain ⟨g,hg,he⟩ := ih
    refine ⟨g.symm,finitePL_symm hg,?_⟩
    rw [← he, ← image_comp]
    simp
  | trans P Q R _ _ ih₁ ih₂ =>
    obtain ⟨g,hg,he⟩ := ih₁
    obtain ⟨k,hk,hf⟩ := ih₂
    exact ⟨g.trans k,finitePL_trans hg hk,(image_comp k g _).trans ((congrArg (k '' ·) he).trans hf)⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
