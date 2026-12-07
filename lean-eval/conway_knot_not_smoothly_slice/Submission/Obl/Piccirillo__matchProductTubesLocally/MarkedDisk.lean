-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/MarkedDisk.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.ProtectedLongitude
import Submission.Obl.Piccirillo__matchProductTubesLocally.AngularWindow
import Submission.Obl.Piccirillo__matchProductTubesLocally.LongitudeGerm

/-! Compact matching of centered disk bundles for a homeomorphism preserving
the core of the open solid torus. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally

open Set Function Metric Topology

abbrev CylinderEndpointRealization : Prop :=
  ∀ H : unitInterval → LogSpace Circle ≃ₜ LogSpace Circle,
    Continuous (fun p : unitInterval × LogSpace Circle => H p.1 p.2) →
    Continuous (fun p : unitInterval × LogSpace Circle => (H p.1).symm p.2) →
    H 0 = Homeomorph.refl _ → ∀ K : Set (LogSpace Circle), IsCompact K →
    ∃ (g : LogSpace Circle ≃ₜ LogSpace Circle) (S : Set (LogSpace Circle)),
      IsCompact S ∧ EqOn g id Sᶜ ∧ EqOn g (H 1) K

private theorem compact_neighborhood_of_section (F : LogSpace Circle ≃ₜ LogSpace Circle)
    (fit : ∀ a : Circle, |(F (a,1,0)).2.2| < Real.pi) :
    ∃ (W K : Set (LogSpace Circle)), IsOpen W ∧ IsCompact K ∧
      (∀ a : Circle, (a,1,0) ∈ W) ∧ W ⊆ K ∧
      K ∪ F '' K ⊆ angularWindow (ContinuousMap.const _ 0) := by
  let U := {p : LogSpace Circle | |p.2.2| < Real.pi ∧ |(F p).2.2| < Real.pi}
  have ho : IsOpen U := (isOpen_lt continuous_snd.snd.abs continuous_const).inter
    (isOpen_lt F.continuous.snd.snd.abs continuous_const)
  let v := ((1:ℝ),(0:ℝ))
  have core : (univ : Set Circle) ×ˢ {v} ⊆ U := by
    rintro ⟨a,z⟩ ⟨_,hz⟩
    obtain rfl : z = v := hz
    exact ⟨by simpa [v] using Real.pi_pos,fit a⟩
  obtain ⟨Z,V,_,vo,all,one,sub⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton ho core
  obtain ⟨r,hr,inside⟩ := Metric.mem_nhds_iff.mp (vo.mem_nhds (one (mem_singleton v)))
  let K := (univ : Set Circle) ×ˢ closedBall v (r/2)
  have ku : K ⊆ U := fun p hp => sub ⟨all (mem_univ _),inside (closedBall_subset_ball (half_lt_self hr) hp.2)⟩
  refine ⟨univ ×ˢ ball v (r/2),K,isOpen_univ.prod isOpen_ball,isCompact_univ.prod (isCompact_closedBall ..),
    fun a => ⟨mem_univ a,mem_ball_self (half_pos hr)⟩,fun _ hp => ⟨hp.1,ball_subset_closedBall hp.2⟩,?_⟩
  rintro _ (hk|⟨x,hx,rfl⟩)
  · exact (mem_zero_window _).mpr (ku hk).1
  · exact (mem_zero_window _).mpr (ku hx).2

private theorem compact_of_protected_lift (models : CylinderEndpointRealization)
    (h : Circle × ℂ ≃ₜ Circle × ℂ) (F : LogSpace Circle ≃ₜ LogSpace Circle)
    (H : unitInterval → LogSpace Circle ≃ₜ LogSpace Circle)
    (lift : ∀ p, normalExp (F p) = h (normalExp p))
    (fit : ∀ a : Circle, |(F (a,1,0)).2.2| < Real.pi)
    (hc : Continuous (fun p : unitInterval × LogSpace Circle => H p.1 p.2))
    (hi : Continuous (fun p : unitInterval × LogSpace Circle => (H p.1).symm p.2))
    (start : H 0 = Homeomorph.refl _) (last : H 1 = F)
    {D : Set (Circle × ℂ)} (hD : IsCompact D) :
    ∃ (g : Circle × ℂ ≃ₜ Circle × ℂ) (S : Set (Circle × ℂ)),
      IsCompact S ∧ EqOn g id Sᶜ ∧ EqOn g h D := by
  obtain ⟨W,K,wo,hK,core,inc,both⟩ := compact_neighborhood_of_section F fit
  obtain ⟨b,S,hS,bf,matchK⟩ := models H hc hi start K hK
  rw [last] at matchK
  obtain ⟨g,L,hL,gf,ge⟩ := descend_in_angular_window b hS bf hK (ContinuousMap.const _ 0) (by
    rwa [matchK.image_eq])
  let O := normalExp '' W
  let z := Complex.exp (Complex.mk 1 0)
  have contained : (univ : Set Circle) ×ˢ {z} ⊆ O := by
    rintro ⟨a,w⟩ ⟨_,hw⟩
    obtain rfl : w = z := hw
    exact ⟨(a,1,0),core a,rfl⟩
  apply compact_model_of_longitude_germ h g hL gf (normalExp_open _ wo) z contained _ hD
  rintro _ ⟨p,hp,rfl⟩
  rw [ge p (inc hp),matchK (inc hp),lift]

/-- A normalized homeomorphism can be matched on an arbitrary compact set,
including compact neighborhoods of the core. -/
theorem compact_normalized_tube (straighten : LongitudeStraightening) (models : CylinderEndpointRealization)
    (g : Circle × ℂ ≃ₜ Circle × ℂ) (axis : ∀ a, g (a,0) = (a,0)) (u : C(TubeCylinder,ℝ))
    (act : ∀ p : TubeCylinder, (cylinderOfMarked g axis p).2.2 = p.2.2 * Circle.exp (u p))
    {K : Set (Circle × ℂ)} (hK : IsCompact K) :
    ∃ (v : Circle × ℂ ≃ₜ Circle × ℂ) (L : Set (Circle × ℂ)), IsCompact L ∧ EqOn v id Lᶜ ∧ EqOn v g K := by
  obtain ⟨c,S,F,H,hS,fix,lift,fit,hc,hi,start,last⟩ := protected_lift straighten g axis u act
  obtain ⟨v,L,hL,vf,ve⟩ := compact_of_protected_lift models (c.trans g) F H lift fit hc hi start last
    (hK.image c.symm.continuous)
  refine ⟨c.symm.trans v,S ∪ L,hS.union hL,fun x hx => ?_,fun x hx => ?_⟩
  · have cx : c x = x := fix (fun h => hx (Or.inl h))
    change v (c.symm x) = x
    rw [c.symm_apply_eq.mpr cx.symm]
    exact vf (fun h => hx (Or.inr h))
  · change v (c.symm x) = g x
    rw [ve (mem_image_of_mem c.symm hx)]
    exact congrArg g (c.apply_symm_apply x)

private theorem disk_image_of_norm (f : Circle × ℂ ≃ₜ Circle × ℂ)
    (keep : ∀ p, ‖(f p).2‖ = ‖p.2‖) (R : ℝ) :
    f '' (univ ×ˢ closedBall 0 R) = univ ×ˢ closedBall 0 R := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨mem_univ _,mem_closedBall_zero_iff.mpr ((keep p).trans_le (mem_closedBall_zero_iff.mp hp.2))⟩
  · intro hx
    refine ⟨f.symm x,⟨mem_univ _,?_⟩,f.apply_symm_apply x⟩
    apply mem_closedBall_zero_iff.mpr
    rw [← keep (f.symm x),f.apply_symm_apply]
    exact mem_closedBall_zero_iff.mp hx.2

theorem compact_centered_disk_pointwise (straighten : LongitudeStraightening) (models : CylinderEndpointRealization)
    (h : Circle × ℂ ≃ₜ Circle × ℂ) (axis : ∀ a, h (a,0) = (a,0)) (R : ℝ) :
    ∃ (v : Circle × ℂ ≃ₜ Circle × ℂ) (L : Set (Circle × ℂ)), IsCompact L ∧ EqOn v id Lᶜ ∧
      v '' (univ ×ˢ closedBall 0 R) = h '' (univ ×ˢ closedBall 0 R) := by
  obtain ⟨k,d,u,fixed,act⟩ := normalize_marked_angle h axis
  let b := normalFrame k d
  let g := b.symm.trans h
  let K := (univ : Set Circle) ×ˢ closedBall (0:ℂ) R
  have hK : IsCompact K := isCompact_univ.prod (isCompact_closedBall ..)
  obtain ⟨v,L,hL,fix,eq⟩ := compact_normalized_tube straighten models g fixed u act hK
  have keep (p : Circle × ℂ) : ‖(b.symm p).2‖ = ‖p.2‖ := by
    have e := normalFrame_norm k d (b.symm p)
    change ‖(b (b.symm p)).2‖ = _ at e
    rw [b.apply_symm_apply] at e
    exact e.symm
  refine ⟨v,L,hL,fix,eq.image_eq.trans ?_⟩
  change (h ∘ b.symm) '' K = h '' K
  rw [image_comp,disk_image_of_norm b.symm keep R]

private def axisParam : Circle ≃ₜ ↥((univ : Set Circle) ×ˢ ({0} : Set ℂ)) where
  toFun a := ⟨(a,0),mem_univ _,rfl⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl (show 0 = p.val.2 from p.property.2.symm))
  continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _
  continuous_invFun := continuous_subtype_val.fst

/-- Any core-preserving open solid-torus homeomorphism takes each closed
centered disk bundle to the same set as a compactly supported homeomorphism. -/
theorem compact_centered_disk (straighten : LongitudeStraightening) (models : CylinderEndpointRealization)
    (h : Circle × ℂ ≃ₜ Circle × ℂ)
    (core : h '' (univ ×ˢ ({0} : Set ℂ)) = univ ×ˢ {0}) (R : ℝ) :
    ∃ (v : Circle × ℂ ≃ₜ Circle × ℂ) (L : Set (Circle × ℂ)), IsCompact L ∧ EqOn v id Lᶜ ∧
      v '' (univ ×ˢ closedBall 0 R) = h '' (univ ×ˢ closedBall 0 R) := by
  let A := (univ : Set Circle) ×ˢ ({0} : Set ℂ)
  let b := ((axisParam.trans (h.image A)).trans (Homeomorph.setCongr core)).trans axisParam.symm
  have act (a : Circle) : h (a,0) = (b a,0) := by
    have mem : h (a,0) ∈ A := by
      change h (a,0) ∈ univ ×ˢ ({0} : Set ℂ)
      rw [← core]
      exact mem_image_of_mem h (axisParam a).property
    exact Prod.ext rfl mem.2
  let j := b.symm.prodCongr (Homeomorph.refl ℂ)
  let g := j.trans h
  have fixed (a : Circle) : g (a,0) = (a,0) := by
    change h (b.symm a,0) = _
    rw [act,b.apply_symm_apply]
  obtain ⟨v,L,hL,fix,eq⟩ := compact_centered_disk_pointwise straighten models g fixed R
  refine ⟨v,L,hL,fix,eq.trans ?_⟩
  change (h ∘ j) '' _ = _
  rw [image_comp,disk_image_of_norm j (fun _ => rfl)]

end Submission.Obl.Piccirillo__matchProductTubesLocally
