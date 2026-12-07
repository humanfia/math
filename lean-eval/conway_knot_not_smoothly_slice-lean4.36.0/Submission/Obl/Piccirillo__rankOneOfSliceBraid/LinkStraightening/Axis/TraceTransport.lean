-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/TraceTransport.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.CapCompression
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.FixedControl
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SmoothRelative

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Filter LeanEval.KnotTheory
open scoped Topology
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage (HasAffineFormulasAt)
open Submission.Obl.Piccirillo__collarTriangulatedRegion

private theorem germ_of_charts {p : R3 ≃ₜ R3} (h : AffineCharts p) (x : R3) :
    HasAffineFormulasAt p x := by
  obtain ⟨F,hF⟩ := h.forward
  exact ⟨F,Eventually.of_forall hF⟩

/-- If a homeomorphism fixes a straight interval pointwise and is PL at
one point of a compact subinterval, its action on the whole interval
and on a closed obstacle can be retained while making it PL at every
point of the compact subinterval. -/
theorem transport_fixed_interval_germ (g : R3 ≃ₜ R3) {l a t b r : ℝ}
    (la : l < a) (br : b < r) (mark : t ∈ Icc a b)
    (fixed : ∀ z ∈ Icc l r, g (axialPoint z) = axialPoint z)
    (pl : PLAt g (axialPoint t)) {X : Set R3} (closed : IsClosed X)
    (clear : Disjoint (axialPoint '' Icc a b) X) :
    ∃ k : R3 ≃ₜ R3, EqOn k g X ∧
      (∀ z ∈ Icc l r, k (axialPoint z) = axialPoint z) ∧
      ∀ z ∈ Icc a b, PLAt k (axialPoint z) := by
  let C := axialPoint '' Icc a b
  have eqC : C = axialAffine '' Icc a b := congrArg (· '' Icc a b) (funext axialAffine_apply).symm
  have cC : IsCompact C := eqC ▸ isCompact_Icc.image axialAffine.continuous_of_finiteDimensional
  have vC : Convex ℝ C := eqC ▸ (convex_Icc a b).affine_image axialAffine
  let L := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) 1
  let V := (L ⁻¹' Ioo l r ∩ Xᶜ) ∩ g '' Xᶜ
  have oV : IsOpen V := ((isOpen_Ioo.preimage L.continuous).inter closed.isOpen_compl).inter
    (g.isOpenMap _ closed.isOpen_compl)
  have sub : C ⊆ V := by
    rintro _ ⟨z,hz,rfl⟩
    have inside : z ∈ Ioo l r := ⟨la.trans_le hz.1,hz.2.trans_lt br⟩
    have off : axialPoint z ∉ X := Set.disjoint_left.mp clear (mem_image_of_mem _ hz)
    exact ⟨⟨inside,off⟩,_,off,fixed _ (Ioo_subset_Icc_self inside)⟩
  obtain ⟨s,cs,ss,small,line⟩ := compress_convex_preserving_coordinates cC vC oV sub
    (mem_image_of_mem axialPoint mark) ((isOpen_PLAt g).mem_nhds pl)
  let k := (s.trans g).trans s.symm
  refine ⟨k,?_,?_,?_⟩
  · intro x hx
    have sx := ss.eq_off (x := x) (fun h => h.1.2 hx)
    have sg := ss.eq_off (x := g x) (fun h => (g.injective.mem_set_image.mp h.2) hx)
    change s.symm (g (s x)) = g x
    rw [sx,s.symm_apply_eq]
    exact sg.symm
  · intro z hz
    let x := axialPoint z
    have gx : g x = x := fixed _ hz
    have gS : g (s x) = s x := by
      by_cases h : x ∈ V
      · have sl : s x ∈ range axialPoint := axial_mem.mpr
          ⟨line 0 x rfl,line 2 x rfl⟩
        obtain ⟨u,hu⟩ := sl
        have hu' : u ∈ Ioo l r := by
          have hs : L (s x) ∈ Ioo l r := (ss.mapsTo h).1.1
          rwa [← hu] at hs
        rw [← hu]
        exact fixed _ (Ioo_subset_Icc_self hu')
      · rwa [ss.eq_off h]
    change s.symm (g (s x)) = x
    rw [gS,s.symm_apply_apply]
  · intro z hz
    let x := axialPoint z
    have pg : HasAffineFormulasAt g (s x) := (small (mem_image_of_mem _ hz)).2
    have ps : HasAffineFormulasAt (s.trans g) x := pg.comp (germ_of_charts cs x) s.continuous.continuousAt
    exact (germ_of_charts cs.symm _).comp ps (s.trans g).continuous.continuousAt

/-- Transport a single spatial PL germ along an already parametrized
polygonal subarc, preserving the entire parametrization and the action on
the remaining closed part of the loop. -/
theorem transport_polygonal_interval_germ (q P : R3 ≃ₜ R3) (cP : AffineCharts P)
    {l a t b r : ℝ} (la : l < a) (br : b < r) (mark : t ∈ Icc a b)
    (trace : ∀ z ∈ Icc l r, q (axialPoint z) = P (axialPoint z))
    (pl : PLAt q (axialPoint t)) {X : Set R3} (closed : IsClosed X)
    (clear : Disjoint (axialPoint '' Icc a b) X) :
    ∃ Q : R3 ≃ₜ R3, EqOn Q q (X ∪ axialPoint '' Icc l r) ∧
      ∀ z ∈ Icc a b, PLAt Q (axialPoint z) := by
  let g := q.trans P.symm
  have fixed (z : ℝ) (hz : z ∈ Icc l r) : g (axialPoint z) = axialPoint z :=
    P.symm_apply_eq.mpr (trace _ hz)
  have reg : PLAt g (axialPoint t) := (germ_of_charts cP.symm _).comp pl q.continuous.continuousAt
  obtain ⟨k,off,fix,pk⟩ := transport_fixed_interval_germ g la br mark fixed reg closed clear
  refine ⟨k.trans P,?_,fun z hz => (germ_of_charts cP _).comp (pk z hz) k.continuous.continuousAt⟩
  intro x hx
  rcases hx with hx | ⟨z,hz,rfl⟩
  · change P (k x) = q x
    rw [off hx]
    exact P.apply_symm_apply _
  · exact (congrArg P (fix z hz)).trans (trace z hz).symm

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
