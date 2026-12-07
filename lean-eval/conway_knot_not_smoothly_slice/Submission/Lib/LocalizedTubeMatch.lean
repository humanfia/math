-- Adapted from: here:o049
import Submission.Lib.SquareTubeGeometry
import Submission.Lib.TorusChartGluing

/-! Compactly supported matching of two solid-torus neighborhoods with the same core. -/

namespace Submission.Lib.LocalizedTubeMatch

open Set Function LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs (FixesBoundary Carries)
open Submission.Lib.PolyhedralTorus (Chart tube core depth)
open Submission.Lib.TorusRegions (HasBoundaryProduct PiOneInjective)
open Submission.Lib.SquareTubeGeometry (sublevel chartLevel)
open Submission.Lib.TorusChartGluing (chart_carrier_compact chart_mark_interior extend_fixed_region)

noncomputable section

private theorem conjugate_inner {D : Set R3} (n q : Chart D) (mark : q.mark = n.mark) :
    ∃ (p : Chart tube) (r : ℝ), 0 < r ∧ r < 1 ∧ p.mark = core ∧
      n.coord '' p.carrier = chartLevel q r := by
  obtain ⟨r,hr,hr1,near⟩ := SquareTubeGeometry.chartLevel_small q isOpen_interior
    (mark.symm ▸ chart_mark_interior n)
  obtain ⟨a,ac,am⟩ := SquareTubeGeometry.chart_of_sublevel hr hr1
  let k := a.coord.trans q.coord
  have kimg (S : Set R3) : k '' S = q.coord '' (a.coord '' S) := by rw [image_image]; rfl
  have ks : tube ⊆ k.source := fun x hx =>
    ⟨a.definedOn hx,q.definedOn (interior_subset (a.inside ⟨x,hx,rfl⟩))⟩
  have kc : k '' tube = chartLevel q r := (kimg tube).trans (congrArg (fun s => q.coord '' s) ac)
  have km : k '' core = n.mark := (kimg core).trans ((congrArg (fun s => q.coord '' s) am).trans mark)
  have kn : k '' tube ⊆ interior n.carrier := kc.symm ▸ near
  have nt : n.carrier ⊆ n.coord.target :=
    image_subset_iff.mpr (fun x hx => n.coord.map_source (n.definedOn hx))
  have pull : n.coord.symm '' interior n.carrier ⊆ interior tube := by
    apply interior_maximal _ (n.coord.symm.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans nt))
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,hxy⟩ := interior_subset hy
    rw [← hxy,n.coord.left_inv (n.definedOn hx)]
    exact hx
  let c := k.trans n.coord.symm
  have cim (S : Set R3) : c '' S = n.coord.symm '' (k '' S) := by rw [image_image]; rfl
  let p : Chart tube := {
    coord := c
    definedOn := fun x hx => ⟨ks hx,nt (interior_subset (kn ⟨x,hx,rfl⟩))⟩
    inside := (cim tube).symm ▸ (image_mono kn).trans pull }
  have cs : core ⊆ tube := fun x hx => (show depth x = 0 from hx).le.trans zero_le_one
  have nc : n.coord.symm '' n.mark = core := by
    change n.coord.symm '' (n.coord '' core) = core
    rw [image_image]
    exact (image_congr (fun x hx => n.coord.left_inv (n.definedOn (cs hx)))).trans (image_id core)
  refine ⟨p,r,hr,hr1,(cim core).trans ((congrArg (fun s => n.coord.symm '' s) km).trans nc),?_⟩
  change n.coord '' (c '' tube) = _
  rw [cim, image_image]
  exact (image_congr (fun x hx => n.coord.right_inv (nt (interior_subset (kn hx))))).trans
    ((image_id _).trans kc)

/-- From the nested-torus product and the collar slide, match entire chart
carriers in every prescribed open set containing them. The compact support
can be used in a second link component's complement. -/
theorem match_in_open
    (product : ∀ p : Chart tube, p.mark = core → HasBoundaryProduct p.carrier tube)
    (slide : ∀ (D : Set R3) (n : Chart D) (p : Chart tube), HasBoundaryProduct p.carrier tube →
      ∃ g : D ≃ₜ D, FixesBoundary g ∧ Carries g n.carrier (n.coord '' p.carrier))
    {E F : Set R3} (n : Chart E) (q : Chart F) (mark : n.mark = q.mark)
    {W : Set R3} (wo : IsOpen W) (nw : n.carrier ⊆ W) (qw : q.carrier ⊆ W) :
    ∃ (g : R3 ≃ₜ R3) (L : Set R3), IsCompact L ∧ L ⊆ W ∧ EqOn g id Lᶜ ∧
      g '' n.carrier = q.carrier := by
  obtain ⟨D,dc,inside,dw⟩ := exists_compact_between
    ((chart_carrier_compact n).union (chart_carrier_compact q)) wo (union_subset nw qw)
  have nd : n.carrier ⊆ interior D := subset_union_left.trans inside
  have qd : q.carrier ⊆ interior D := subset_union_right.trans inside
  let n' : Chart D := ⟨n.coord,n.definedOn,nd⟩
  let q' : Chart D := ⟨q.coord,q.definedOn,qd⟩
  obtain ⟨p,r,hr,hr1,pm,pc⟩ := conjugate_inner n' q' mark.symm
  obtain ⟨f,ff,fm⟩ := slide D n' p (product p pm)
  obtain ⟨s,sf,sm,_⟩ := SquareTubeGeometry.shrink_chart q' hr hr1.le
  let b := f.trans s.symm
  have bf : FixesBoundary b := by
    intro x hx
    change s.symm (f x) = x
    rw [ff x hx]
    exact s.symm_apply_eq.mpr (sf x hx).symm
  have bm : Carries b n.carrier q.carrier := by
    intro x
    have fst := fm x
    rw [pc] at fst
    have snd := sm (s.symm (f x))
    rw [s.apply_symm_apply] at snd
    exact fst.trans snd.symm
  obtain ⟨g,agree,fix⟩ := extend_fixed_region dc.isClosed b bf
  refine ⟨g,D,dc,dw,fix,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    let z : D := ⟨x,interior_subset (nd hx)⟩
    exact (agree z).symm ▸ (bm z).mp hx
  · intro y hy
    let z : D := ⟨y,interior_subset (qd hy)⟩
    change (z : R3) ∈ g '' n.carrier
    refine ⟨(b.symm z).val,(bm (b.symm z)).mpr ?_,?_⟩
    · simpa only [b.apply_symm_apply] using hy
    · exact (agree _).trans (congrArg Subtype.val (b.apply_symm_apply z))

/-- Use the exact three nested-torus hypotheses in the tree. -/
theorem match_of_nested_torus
    (inj : ∀ p : Chart tube, p.mark = core → PiOneInjective (frontier p.carrier) (tube \ core))
    (product : ∀ p : Chart tube, core ⊆ interior p.carrier →
      PiOneInjective (frontier p.carrier) (tube \ core) → HasBoundaryProduct p.carrier tube)
    (slide : ∀ (D : Set R3) (n : Chart D) (p : Chart tube), HasBoundaryProduct p.carrier tube →
      ∃ g : D ≃ₜ D, FixesBoundary g ∧ Carries g n.carrier (n.coord '' p.carrier))
    {E F : Set R3} (n : Chart E) (q : Chart F) (mark : n.mark = q.mark)
    {W : Set R3} (wo : IsOpen W) (nw : n.carrier ⊆ W) (qw : q.carrier ⊆ W) :
    ∃ (g : R3 ≃ₜ R3) (L : Set R3), IsCompact L ∧ L ⊆ W ∧ EqOn g id Lᶜ ∧
      g '' n.carrier = q.carrier :=
  match_in_open (fun p pm => product p (pm ▸ chart_mark_interior p) (inj p pm))
    slide n q mark wo nw qw

end
end Submission.Lib.LocalizedTubeMatch
