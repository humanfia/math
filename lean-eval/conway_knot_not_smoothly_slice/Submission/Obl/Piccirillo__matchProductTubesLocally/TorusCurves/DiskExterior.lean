-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/DiskExterior.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.PlaneLifts

/-! Connected exteriors of the partner disks in the plane covering of the torus. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves

open Set Function Metric Topology Submission.Lib.SquareTubeGeometry

/-- In an open cover of a connected space, connected overlap forces the first
open set to be connected as soon as it is nonempty. -/
private theorem preconnected_of_cover_overlap {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (cover : U ∪ V = univ)
    (overlap : IsPreconnected (U ∩ V)) : IsPreconnected U := by
  intro A B hA hB hcover h₁ h₂
  by_contra hn
  have dis : Disjoint (U ∩ A) (U ∩ B) := disjoint_left.mpr (fun x hx hy =>
    hn ⟨x,hx.1,hx.2,hy.2⟩)
  have sub : U ∩ V ⊆ (U ∩ A) ∪ (U ∩ B) := by
    rintro x ⟨hx,_⟩
    exact (hcover hx).imp (fun ha => ⟨hx,ha⟩) (fun hb => ⟨hx,hb⟩)
  have extend {P Q : Set X} (hp : IsOpen P) (hq : IsOpen Q) (hd : Disjoint P Q)
      (hpq : U ⊆ P ∪ Q) (hqu : Q ⊆ U) (hside : U ∩ V ⊆ P) (pn : P.Nonempty) (qn : Q.Nonempty) :
      False := by
    have dd : Disjoint (P ∪ V) Q := disjoint_left.mpr (by
      intro x hx hy
      exact disjoint_left.mp hd (hx.elim id (fun hv => hside ⟨hqu hy,hv⟩)) hy)
    have full : univ ⊆ (P ∪ V) ∪ Q := by
      rw [← cover]
      intro x hx
      rcases hx with hx | hx
      · exact (hpq hx).imp Or.inl id
      · exact Or.inl (Or.inr hx)
    rcases isPreconnected_univ.subset_or_subset (hp.union hV) hq dd full with h | h
    · obtain ⟨x,hx⟩ := qn
      exact disjoint_left.mp dd (h (mem_univ x)) hx
    · obtain ⟨x,hx⟩ := pn
      exact disjoint_left.mp hd hx (h (mem_univ x))
  have cov : U ⊆ (U ∩ A) ∪ (U ∩ B) := fun x hx =>
    (hcover hx).imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)
  rcases overlap.subset_or_subset (hU.inter hA) (hU.inter hB) dis sub with h | h
  · exact extend (hU.inter hA) (hU.inter hB) dis cov inter_subset_left h h₁ h₂
  · exact extend (hU.inter hB) (hU.inter hA) dis.symm
      (union_comm (U ∩ A) (U ∩ B) ▸ cov) inter_subset_left h h₂ h₁

private theorem square_annulus_preconnected (R : ℝ) :
    IsPreconnected (ball (0:Plane) R \ closedBall 0 1) := by
  let : ConnectedSpace Square :=
    Submission.Lib.RoundTubeGeometry.squareAngle.connectedSpace_iff.mpr inferInstance
  let f (p : ℝ × Square) : Plane := p.1 • p.2.val
  have fc : Continuous f := continuous_fst.smul (continuous_subtype_val.comp continuous_snd)
  have he : f '' (Ioo 1 R ×ˢ (univ : Set Square)) = ball (0:Plane) R \ closedBall 0 1 := by
    ext z
    constructor
    · rintro ⟨⟨r,s⟩,⟨hr,_⟩,rfl⟩
      have ns : ‖s.val‖ = 1 := mem_sphere_zero_iff_norm.mp s.2
      have nr : ‖f (r,s)‖ = r := by simp [f,norm_smul,ns,abs_of_pos (zero_lt_one.trans hr.1)]
      rw [mem_sdiff,mem_ball_zero_iff,mem_closedBall_zero_iff,nr]
      exact ⟨hr.2,hr.1.not_ge⟩
    · rintro ⟨hz,ho⟩
      have lo : 1 < ‖z‖ := lt_of_not_ge (fun h => ho (mem_closedBall_zero_iff.mpr h))
      have hn : ‖z‖ ≠ 0 := (zero_lt_one.trans lo).ne'
      let s : Square := ⟨‖z‖⁻¹ • z,mem_sphere_zero_iff_norm.mpr
        (by simp [norm_smul,hn])⟩
      refine ⟨(‖z‖,s),⟨⟨lo,mem_ball_zero_iff.mp hz⟩,mem_univ _⟩,?_⟩
      simp [f,s,smul_smul,hn]
  rw [← he]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image f fc.continuousOn

/-- The complement of the image of a closed planar disk is connected if the
map is open and locally injective and it is injective on that disk. -/
theorem preconnected_disk_exterior {X : Type*} [TopologicalSpace X] [T2Space X]
    [PreconnectedSpace X] (f : C(Plane,X)) (fo : IsOpenMap f) (fl : IsLocallyInjective f)
    (fi : InjOn f (closedBall (0:Plane) 1)) :
    IsPreconnected (f '' (closedBall (0:Plane) 1))ᶜ := by
  obtain ⟨W,Wo,Wsub,Wi⟩ := fi.exists_isOpen_superset (isCompact_closedBall _ _)
    (fun _ _ => f.continuous.continuousAt) (fun x _ => by
      obtain ⟨N,No,xN,Ni⟩ := fl x
      exact ⟨N,No.mem_nhds xN,Ni⟩)
  obtain ⟨δ,hδ,hW⟩ := (isCompact_closedBall (0:Plane) 1).exists_thickening_subset_open Wo Wsub
  rw [thickening_closedBall hδ zero_le_one] at hW
  let A := closedBall (0:Plane) 1
  let O := ball (0:Plane) (δ+1)
  have ha : A ⊆ O := closedBall_subset_ball (by linarith)
  have oi : InjOn f O := Wi.mono hW
  have he : (f '' A)ᶜ ∩ f '' O = f '' (O \ A) := by
    ext x
    constructor
    · rintro ⟨hn,⟨y,hy,rfl⟩⟩
      exact ⟨y,⟨hy,fun h => hn (mem_image_of_mem _ h)⟩,rfl⟩
    · rintro ⟨y,⟨hy,hn⟩,rfl⟩
      exact ⟨fun ⟨z,hz,h⟩ => hn ((oi (ha hz) hy h) ▸ hz),mem_image_of_mem _ hy⟩
  apply preconnected_of_cover_overlap
    ((isCompact_closedBall _ _).image f.continuous).isClosed.isOpen_compl (fo O isOpen_ball)
  · exact eq_univ_of_forall (fun x => by
      by_cases hx : x ∈ f '' A
      · exact Or.inr (image_mono ha hx)
      · exact Or.inl hx)
  · rw [he]
    exact (square_annulus_preconnected _).image _ f.continuous.continuousOn

theorem planeToTorus_open : IsOpenMap planeToTorus := by
  let e := Submission.Lib.RoundTubeGeometry.squareAngle
  exact (e.symm.prodCongr e.symm).isOpenMap.comp
    (Circle.isCoveringMap_exp.isOpenMap.prodMap Circle.isCoveringMap_exp.isOpenMap)

theorem planeToTorus_locallyInjective : IsLocallyInjective planeToTorus := by
  let e := Submission.Lib.RoundTubeGeometry.squareAngle
  apply IsLocallyInjective.comp_left (g := e.symm.prodCongr e.symm) _ (e.symm.prodCongr e.symm).injective
  intro z
  obtain ⟨U,Uo,hu,Ui⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph.isLocallyInjective z.1
  obtain ⟨V,Vo,hv,Vi⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph.isLocallyInjective z.2
  exact ⟨U ×ˢ V,Uo.prod Vo,⟨hu,hv⟩,fun x hx y hy h =>
    Prod.ext (Ui hx.1 hy.1 (congrArg Prod.fst h)) (Vi hx.2 hy.2 (congrArg Prod.snd h))⟩

/-- The partner disk constructed with the plane covering leaves a connected
complement on the whole torus. -/
theorem torus_disk_with_preconnected_exterior (f : C(Square,Torus)) (hf : Injective f)
    (g : C(Square,Plane)) (lifted : ∀ z, planeToTorus (g z) = f z)
    (e : Plane ≃ₜ Plane) (he : e '' (sphere 0 1) = range g) :
    ∃ d : C(CellDisk Plane,Torus), Injective d ∧
      (∀ z : Square, d ⟨z.val,sphere_subset_closedBall z.2⟩ = f z) ∧ IsPreconnected (range d)ᶜ := by
  obtain ⟨d,di,db,dr,qi⟩ := torus_disk_with_lifted_image f hf g lifted e he
  let : ConnectedSpace Square :=
    Submission.Lib.RoundTubeGeometry.squareAngle.connectedSpace_iff.mpr inferInstance
  let F := planeToTorus.comp (e : C(Plane,Plane))
  have Fi : InjOn F (closedBall (0:Plane) 1) := fun _ hx _ hy h => e.injective
    (qi (mem_image_of_mem e hx) (mem_image_of_mem e hy) h)
  have Fo : IsOpenMap F := by
    intro T hT
    change IsOpen ((planeToTorus ∘ e) '' T)
    rw [image_comp]
    exact planeToTorus_open _ (e.isOpenMap _ hT)
  have Fl : IsLocallyInjective F := by
    change IsLocallyInjective (planeToTorus ∘ (e : Plane → Plane))
    exact planeToTorus_locallyInjective.comp_right (g := (e : Plane → Plane)) e.continuous e.injective
  have hc := preconnected_disk_exterior (X := Torus) F Fo Fl Fi
  have hr : range d = F '' closedBall (0:Plane) 1 :=
    dr.trans (image_image planeToTorus e (closedBall (0:Plane) 1))
  exact ⟨d,di,db,hr.symm ▸ hc⟩

/-- Transfer the parametrized partner disk and its connected exterior to
an arbitrary embedded torus in the ambient space. -/
theorem surface_disk_of_planar_jordan {X : Type*} [TopologicalSpace X] (S : Set X)
    (k : S ≃ₜ Torus)
    (jordan : ∀ g : C(Square,Plane), Injective g → ∃ e : Plane ≃ₜ Plane,
      e '' sphere 0 1 = range g)
    (f : C(Square,S)) (hf : Injective f) (hn : f.Nullhomotopic) :
    ∃ d : C(CellDisk Plane,S), Injective d ∧
      (∀ z : Square, d ⟨z.val,sphere_subset_closedBall z.2⟩ = f z) ∧
      IsPreconnected (S \ range (fun z => (d z).val)) := by
  let v := (k : C(S,Torus)).comp f
  obtain ⟨g,hg⟩ := plane_lift_of_nullhomotopic v (hn.comp_right (k : C(S,Torus)))
  have gi : Injective g := fun x y h => (k.injective.comp hf)
    ((hg x).symm.trans ((congrArg planeToTorus h).trans (hg y)))
  obtain ⟨e,he⟩ := jordan g gi
  obtain ⟨d,di,db,dc⟩ := torus_disk_with_preconnected_exterior v (k.injective.comp hf) g hg e he
  let d' := (k.symm : C(Torus,S)).comp d
  have hr : range d' = k.symm '' range d := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact mem_image_of_mem k.symm (mem_range_self z)
    · rintro ⟨_,⟨z,rfl⟩,rfl⟩
      exact mem_range_self z
  have pc : IsPreconnected (range d')ᶜ := by
    rw [hr,← k.symm.image_compl]
    exact dc.image _ k.symm.continuous.continuousOn
  have hx : Subtype.val '' (range d')ᶜ = S \ range (fun z => (d' z).val) := by
    ext x
    constructor
    · rintro ⟨x,h,rfl⟩
      exact ⟨x.2,fun ⟨z,hz⟩ => h ⟨z,Subtype.ext hz⟩⟩
    · rintro ⟨hs,h⟩
      exact ⟨⟨x,hs⟩,fun ⟨z,hz⟩ => h ⟨z,congrArg Subtype.val hz⟩,rfl⟩
  refine ⟨d',k.symm.injective.comp di,fun z => ?_,hx ▸ pc.image _ continuous_subtype_val.continuousOn⟩
  change k.symm (d _) = f z
  rw [db]
  exact k.symm_apply_apply _

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves
