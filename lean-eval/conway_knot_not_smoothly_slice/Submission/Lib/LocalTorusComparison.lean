-- Adapted from: here:o053
import Submission.Lib.ChartMotion.ChartSupport
import Submission.Lib.SquareTubeGeometry
import Submission.Lib.TorusChartGluing

/-! Support-controlled comparison of PL tubes from product regions between nested topological tori. -/

namespace Submission.Lib.LocalTorusComparison

open LeanEval.KnotTheory Set
open Submission.Lib.PolyhedralTorus Submission.Lib.PolyhedralPairs
open Submission.Lib.TorusChartGluing

/-- Adjust a topological equivalence on a prescribed neighborhood so that it
identifies two PL tubes around the original component images. -/
def LocalTubeMatching : Prop :=
  ∀ (b : AffineBasis (Fin 4) ℝ R3) (e f : Chart (solid b))
    (h : solid b ≃ₜ solid b) (U : Set R3),
    e.HasAffineFormulas → f.HasAffineFormulas → FixesBoundary h → Carries h e.mark f.mark →
    IsOpen U → e.mark ⊆ U → U ⊆ interior (solid b) →
    ∃ (p q : Chart (solid b)) (t : solid b ≃ₜ solid b),
      p.HasAffineFormulas ∧ q.HasAffineFormulas ∧ p.mark = e.mark ∧ q.mark = f.mark ∧
      p.carrier ⊆ U ∧ (∀ x : solid b, x.val ∉ U → t x = h x) ∧ Carries t p.carrier q.carrier

private theorem tube_image_pair {D : Set R3} (e : Chart D) : e.coord.IsImage tube e.carrier := by
  intro x hx
  constructor
  · rintro ⟨y, hy, he⟩
    exact e.coord.injOn (e.definedOn hy) hx he ▸ hy
  · intro hy
    exact ⟨x, hy, rfl⟩

private theorem carrier_in_target {D : Set R3} (e : Chart D) : e.carrier ⊆ e.coord.target :=
  image_subset_iff.mpr (fun _ hx => e.coord.map_source (e.definedOn hx))

/-- Read a thin chart, after an ambient change of coordinates, in the model of
an enclosing tube. The resulting core is the standard core. -/
private theorem read_inside_tube {D : Set R3} (e outer : Chart D) (H : R3 ≃ₜ R3)
    (hsub : H '' e.carrier ⊆ interior outer.carrier) (hcore : H '' e.mark = outer.mark) :
    ∃ p : Chart tube, p.mark = core ∧ outer.coord '' p.carrier = H '' e.carrier := by
  let c := (e.coord.trans H.toOpenPartialHomeomorph).trans outer.coord.symm
  have htar {x : R3} (hx : x ∈ tube) : H (e.coord x) ∈ outer.coord.target :=
    carrier_in_target outer (interior_subset (hsub ⟨e.coord x, ⟨x,hx,rfl⟩, rfl⟩))
  let p : Chart tube := {
    coord := c
    definedOn := fun _ hx => ⟨⟨e.definedOn hx, trivial⟩, htar hx⟩
    inside := by
      rintro _ ⟨x, hx, rfl⟩
      exact ((tube_image_pair outer).interior.symm (htar hx)).mpr
        (hsub ⟨e.coord x, ⟨x,hx,rfl⟩, rfl⟩) }
  have hCT : core ⊆ tube := fun x hx => (show depth x = 0 from hx).le.trans (by norm_num)
  have hmark (x : R3) (hx : x ∈ core) : H (e.coord x) ∈ outer.mark :=
    hcore ▸ mem_image_of_mem H (mem_image_of_mem e.coord hx)
  refine ⟨p, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨w, hw, he⟩ := hmark x hx
      change outer.coord.symm (H (e.coord x)) ∈ core
      rw [← he, outer.coord.left_inv (outer.definedOn (hCT hw))]
      exact hw
    · intro hy
      have h : outer.coord y ∈ H '' e.mark := hcore ▸ (mem_image_of_mem outer.coord hy)
      obtain ⟨_, ⟨x,hx,rfl⟩, he⟩ := h
      refine ⟨x, hx, ?_⟩
      change outer.coord.symm (H (e.coord x)) = y
      rw [he, outer.coord.left_inv (outer.definedOn (hCT hy))]
  · ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨e.coord x, ⟨x,hx,rfl⟩, (outer.coord.right_inv (htar hx)).symm⟩
    · rintro ⟨_, ⟨x,hx,rfl⟩, rfl⟩
      exact ⟨c x, ⟨x, hx, rfl⟩, outer.coord.right_inv (htar hx)⟩

private theorem ambient_image_of_carries {D A B : Set R3} (h : D ≃ₜ D) (H : R3 ≃ₜ R3)
    (hval : ∀ x : D, H x.val = (h x).val) (hA : A ⊆ D) (hB : B ⊆ D)
    (hab : Carries h A B) : H '' A = B := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hval (⟨x, hA hx⟩ : D)]
    exact (hab _).mp hx
  · intro hy
    let y' : D := ⟨y, hB hy⟩
    refine ⟨(h.symm y').val, (hab _).mpr (by rwa [h.apply_symm_apply]), ?_⟩
    rw [hval, h.apply_symm_apply]

/-- Two closed tubes around the standard model core can be matched in the
interior of a slightly larger model tube. -/
def ModelTubeMatching : Prop :=
  ∀ p q : Chart tube, p.mark = core → q.mark = core →
    ∃ v : tube ≃ₜ tube, FixesBoundary v ∧ Carries v p.carrier q.carrier

/-- A fixed-boundary comparison in the model solid torus gives a supported
comparison in an arbitrary open neighborhood of the source polygon. -/
theorem local_match_of_model (matchModel : ModelTubeMatching) : LocalTubeMatching := by
  intro b e f h U ePL fPL hbd hcore opU heU hUD
  let D := solid b
  have hclosed : IsClosed D := ((finite_range (⇑b)).isCompact_convexHull ℝ).isClosed
  obtain ⟨H, hval, _⟩ := extend_fixed_region hclosed h hbd
  have hmark : H '' e.mark = f.mark := ambient_image_of_carries h H hval
    ((chart_mark_interior e).trans (interior_subset.trans (e.inside.trans interior_subset)))
    ((chart_mark_interior f).trans (interior_subset.trans (f.inside.trans interior_subset))) hcore
  obtain ⟨s, t, O, hse, htf, hOf, hsPL, htPL, hOU, hSU, hSO, htS, _⟩ :=
    interleave_charts e f H hmark opU heU
  have htO : t.carrier ⊆ interior O.carrier :=
    htS.trans ((image_mono interior_subset).trans hSO)
  obtain ⟨p, hpm, hpO⟩ := read_inside_tube s O H hSO (by rw [hse, hmark, hOf])
  obtain ⟨q, hqm, hqO⟩ := read_inside_tube t O (Homeomorph.refl _) (by simpa using htO)
    (by simpa using htf.trans hOf.symm)
  rw [show ⇑(Homeomorph.refl R3) = id from rfl, image_id] at hqO
  obtain ⟨v, vbd, vpq⟩ := matchModel p q hpm hqm
  obtain ⟨V, Vin, Vout⟩ := extend_fixed_region model_tube_compact.isClosed v vbd
  have vmap : V '' p.carrier = q.carrier := ambient_image_of_carries v V Vin
    (p.inside.trans interior_subset) (q.inside.trans interior_subset) vpq
  obtain ⟨G, Gon, Goff⟩ := Submission.Lib.ChartMotion.transport_compact_support O.coord V tube
    model_tube_compact O.definedOn Vout
  have mat : G '' (H '' s.carrier) = t.carrier := by
    rw [← hpO, ← hqO, ← vmap, image_image, image_image]
    exact EqOn.image_eq (fun x hx => Gon x (O.definedOn (interior_subset (p.inside hx))))
  obtain ⟨g, _, gval⟩ := Submission.Lib.SquareTubeGeometry.restrict_interior_support (D := D) G
    (Goff.mono (compl_subset_compl.mpr O.inside))
  refine ⟨s, t, h.trans g, hsPL ePL, (htPL fPL).1, hse, htf, hSU, ?_, ?_⟩
  · intro x hx
    apply Subtype.ext
    change (g (h x)).val = (h x).val
    rw [gval, ← hval]
    exact Goff (fun ho => hx (H.injective.mem_set_image.mp (hOU ho)))
  · intro x
    change x.val ∈ s.carrier ↔ (g (h x)).val ∈ t.carrier
    rw [gval, ← hval, ← mat, G.injective.mem_set_image, H.injective.mem_set_image]

private theorem enclosing_model_chart (K : Set R3) (hK : IsCompact K)
    (hin : K ⊆ interior tube) :
    ∃ n : Chart tube, n.mark = core ∧ K ⊆ interior n.carrier := by
  open Submission.Lib.SquareTubeGeometry in
    have hi : interior tube = {x | depth x < 1} := interior_sublevel zero_lt_one (by norm_num)
    have hex : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x ∈ K, depth x < r := by
      by_cases hn : K.Nonempty
      · obtain ⟨x, hx, hm⟩ := hK.exists_isMaxOn hn continuous_depth.continuousOn
        have hx' : depth x < 1 := by
          have hh := hin hx
          rwa [hi] at hh
        refine ⟨(depth x + 1) / 2, by linarith [depth_nonneg x], by linarith, fun y hy => ?_⟩
        have : depth y ≤ depth x := hm hy
        linarith
      · exact ⟨1/2, by norm_num, by norm_num, fun x hx => (hn ⟨x,hx⟩).elim⟩
    obtain ⟨r, hr, hr1, hKr⟩ := hex
    obtain ⟨n, hnc, hnm⟩ := chart_of_sublevel hr hr1
    refine ⟨n, hnm, ?_⟩
    rw [hnc, interior_sublevel hr (hr1.trans (by norm_num))]
    exact hKr

/-- The three model results used for comparing unrestricted collared tubes also
give the comparison localized to any prescribed source neighborhood. -/
theorem local_match_of_torus_results
    (piOne : ∀ p : Chart tube, p.mark = core →
      Submission.Lib.TorusRegions.PiOneInjective (frontier p.carrier) (tube \ core))
    (product : ∀ p : Chart tube, core ⊆ interior p.carrier →
      Submission.Lib.TorusRegions.PiOneInjective (frontier p.carrier) (tube \ core) →
      Submission.Lib.TorusRegions.HasBoundaryProduct p.carrier tube)
    (slide : ∀ (D : Set R3) (n : Chart D) (p : Chart tube),
      Submission.Lib.TorusRegions.HasBoundaryProduct p.carrier tube →
      ∃ g : D ≃ₜ D, FixesBoundary g ∧ Carries g n.carrier (n.coord '' p.carrier)) :
    LocalTubeMatching := by
  apply local_match_of_model
  intro p q hp hq
  obtain ⟨n, hn, hpn⟩ := enclosing_model_chart (p.carrier ∪ q.carrier)
    ((chart_carrier_compact p).union (chart_carrier_compact q)) (union_subset p.inside q.inside)
  have move (a : Chart tube) (ha : a.mark = core) (han : a.carrier ⊆ interior n.carrier) :
      ∃ g : tube ≃ₜ tube, FixesBoundary g ∧ Carries g n.carrier a.carrier := by
    obtain ⟨c, hcm, hcn⟩ := read_inside_tube a n (Homeomorph.refl _) (by simpa using han)
      (by simpa using ha.trans hn.symm)
    rw [show ⇑(Homeomorph.refl R3) = id from rfl, image_id] at hcn
    obtain ⟨g, hbd, hc⟩ := slide tube n c (product c (hcm ▸ chart_mark_interior c) (piOne c hcm))
    exact ⟨g, hbd, hcn ▸ hc⟩
  obtain ⟨u, ub, up⟩ := move p hp (subset_union_left.trans hpn)
  obtain ⟨v, vb, vq⟩ := move q hq (subset_union_right.trans hpn)
  refine ⟨u.symm.trans v, ?_, ?_⟩
  · intro x hx
    change v (u.symm x) = x
    rw [show u.symm x = x from u.symm_apply_eq.mpr (ub x hx).symm, vb x hx]
  · intro x
    have ih := up (u.symm x)
    rw [u.apply_symm_apply] at ih
    exact ih.symm.trans (vq _)

end Submission.Lib.LocalTorusComparison
