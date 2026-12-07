-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/LongitudeSelection.lean.
import Mathlib
import Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.Characters

/-! An essential longitude in a neighborhood of a separating angular level. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally

open Set Function Metric Topology Filter
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary
  (exists_log_of_nullhomotopic zpow_log_eq_zero homotopic_of_log)

abbrev AngularAnnulus := Circle × ℝ

/-- The longitude has no real argument on a band separating the two ends.
A putative argument on the middle level extends by Tietze. Using its
exponential below this level and longitude above it would contract the circle. -/
theorem no_longitude_log_on_band (f : C(AngularAnnulus,ℝ)) {r : ℝ} (hr : 0 < r)
    {lo hi : ℝ} (low : ∀ a, f (a,lo) < 0) (high : ∀ a, 0 < f (a,hi)) :
    ¬ ∃ u : C({p : AngularAnnulus // |f p| < r},ℝ), ∀ p, Circle.exp (u p) = p.val.1 := by
  rintro ⟨u,hu⟩
  let Z := {p : AngularAnnulus | f p = 0}
  have hz : IsClosed Z := isClosed_eq f.continuous continuous_const
  let j (p : Z) : {q : AngularAnnulus // |f q| < r} := ⟨p.val,by simp [show f p.val = 0 from p.property,hr]⟩
  have jc : Continuous j := continuous_subtype_val.subtype_mk _
  obtain ⟨v,hv⟩ := (u.comp ⟨j,jc⟩).exists_restrict_eq hz
  have mid (p : AngularAnnulus) (hp : f p = 0) : Circle.exp (v p) = p.1 := by
    have h := DFunLike.congr_fun hv (⟨p,hp⟩ : Z)
    change v p = u (j ⟨p,hp⟩) at h
    exact (congrArg Circle.exp h).trans (hu _)
  let F : C(AngularAnnulus,Circle) := ⟨fun p => if f p ≤ 0 then Circle.exp (v p) else p.1,
    (Circle.exp.continuous.comp v.continuous).if_le continuous_fst f.continuous continuous_const mid⟩
  let A : C(Circle,Circle) := ⟨fun a => Circle.exp (v (a,lo)),by fun_prop⟩
  have h₀ : (ContinuousMap.const Circle 1).Homotopic A :=
    homotopic_of_log A (.const _ 1) ⟨fun a => v (a,lo),by fun_prop⟩ (fun _ => (one_mul _).symm)
  have h₁ : A.Homotopic (ContinuousMap.id Circle) := by
    refine ⟨{ toFun := fun q => F (q.2,AffineMap.lineMap lo hi (q.1:ℝ))
              continuous_toFun := by fun_prop
              map_zero_left := fun p => ?_
              map_one_left := fun p => ?_ }⟩
    · simp [F,A,(low p).le]
    · simp [F,(high p).not_ge]
  obtain ⟨l,hl⟩ := exists_log_of_nullhomotopic (.id Circle) (h₀.trans h₁)
  have impossible := zpow_log_eq_zero 1 l (fun a => (hl a).trans (zpow_one a).symm)
  norm_num at impossible

/-- Projection from the unwrapped longitude plane. -/
def longitudeCover : C(ℝ × ℝ,AngularAnnulus) := Circle.exp.prodMap (ContinuousMap.id ℝ)

private theorem longitudeCover_surj : Surjective longitudeCover := by
  rintro ⟨a,t⟩
  obtain ⟨s,hs⟩ := Circle.exp_surjective a
  exact ⟨(s,t),Prod.ext hs rfl⟩

private theorem longitudeCover_open : IsOpenMap longitudeCover :=
  Circle.isCoveringMap_exp.isOpenMap.prodMap IsOpenMap.id

private def shiftLongitude (d : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  (Homeomorph.addRight d).prodCongr (Homeomorph.refl ℝ)

private theorem cover_deck {x y : ℝ × ℝ} (eq : longitudeCover x = longitudeCover y) :
    ∃ h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), h x = y ∧ ∀ z, longitudeCover (h z) = longitudeCover z := by
  obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp (congrArg Prod.fst eq.symm)
  let d := (k:ℝ)*(2*Real.pi)
  have hy := congrArg (Prod.snd : AngularAnnulus → ℝ) eq
  change x.2 = y.2 at hy
  refine ⟨shiftLongitude d,Prod.ext hk.symm hy,fun z => ?_⟩
  exact Prod.ext ((Circle.periodic_exp.int_mul k) z.1) rfl

/-- If projection is one-to-one on every component above an open set, it
admits a longitude logarithm there. Components project to equal or disjoint
open subsets because horizontal deck translations act transitively on fibers. -/
theorem log_of_component_injectivity (U : Set AngularAnnulus) (ho : IsOpen U)
    (inj : ∀ z ∈ longitudeCover ⁻¹' U, InjOn longitudeCover (pathComponentIn (longitudeCover ⁻¹' U) z)) :
    ∃ u : C(U,ℝ), ∀ p, Circle.exp (u p) = p.val.1 := by
  classical
  let V := longitudeCover ⁻¹' U
  let C (z : ℝ × ℝ) := pathComponentIn V z
  let D (z : ℝ × ℝ) := longitudeCover '' C z
  have vo : IsOpen V := ho.preimage longitudeCover.continuous
  have op (z : ℝ × ℝ) : IsOpen (C z) := vo.pathComponentIn z
  have dop (z : ℝ × ℝ) : IsOpen (D z) := longitudeCover_open _ (op z)
  have orbit {x y : ℝ × ℝ} (eq : longitudeCover x = longitudeCover y) : D x = D y := by
    obtain ⟨e,ex,ep⟩ := cover_deck eq
    have maps : MapsTo e V V := fun p hp => (show longitudeCover (e p) ∈ U from ep p ▸ hp)
    have emaps : MapsTo e.symm V V := fun p hp => by
      have h := ep (e.symm p)
      rw [e.apply_symm_apply] at h
      exact (show longitudeCover (e.symm p) ∈ U from h ▸ hp)
    ext a
    constructor
    · rintro ⟨p,hp,rfl⟩
      refine ⟨e p,?_,ep p⟩
      exact ex ▸ ((JoinedIn.map hp e.continuous.continuousOn).mono maps.image_subset)
    · rintro ⟨p,hp,rfl⟩
      refine ⟨e.symm p,?_,?_⟩
      · change JoinedIn V x (e.symm p)
        have h := (JoinedIn.map hp e.symm.continuous.continuousOn).mono emaps.image_subset
        simpa only [← ex,e.symm_apply_apply] using h
      · exact (ep (e.symm p)).symm.trans (congrArg longitudeCover (e.apply_symm_apply p))
  have repr (p : U) := (longitudeCover_surj p.val).choose_spec
  let rep (p : U) := (longitudeCover_surj p.val).choose
  have rv (p : U) : rep p ∈ V := by
    change longitudeCover (rep p) ∈ U
    rw [show longitudeCover (rep p) = p.val from repr p]
    exact p.property
  have inside (p : U) : p.val ∈ D (rep p) := ⟨rep p,mem_pathComponentIn_self (rv p),repr p⟩
  have agree {p q : U} (hq : q.val ∈ D (rep p)) : D (rep q) = D (rep p) := by
    obtain ⟨y,hy,ey⟩ := hq
    have cc : C (rep p) = C y := (pathComponentIn_congr hy).symm
    exact ((orbit (ey.trans (repr q).symm)).symm).trans (congrArg (fun s => longitudeCover '' s) cc.symm)
  have liftD (T : Set AngularAnnulus) (hT : ∃ p : U, D (rep p) = T) :
      ∃ l : AngularAnnulus → ℝ, ContinuousOn l T ∧ ∀ x ∈ T, Circle.exp (l x) = x.1 := by
    obtain ⟨p,rfl⟩ := hT
    let e := OpenPartialHomeomorph.ofContinuousOpenRestrict (inj _ (rv p)).toPartialEquiv
      longitudeCover.continuous.continuousOn (longitudeCover_open.comp (op _).isOpenEmbedding_subtypeVal.isOpenMap) (op _)
    refine ⟨fun x => (e.symm x).1,continuous_fst.continuousOn.comp e.continuousOn_symm (mapsTo_univ _ _),?_⟩
    intro x hx
    exact congrArg Prod.fst (e.right_inv hx)
  let L (T : Set AngularAnnulus) : AngularAnnulus → ℝ :=
    if h : ∃ p : U, D (rep p) = T then (liftD T h).choose else fun _ => 0
  have spec (p : U) : ContinuousOn (L (D (rep p))) (D (rep p)) ∧
      ∀ x ∈ D (rep p), Circle.exp (L (D (rep p)) x) = x.1 := by
    let h : ∃ q : U, D (rep q) = D (rep p) := ⟨p,rfl⟩
    simpa only [L,dite_eq_left h] using (liftD (D (rep p)) h).choose_spec
  let l (p : U) := L (D (rep p)) p.val
  refine ⟨⟨l,continuous_iff_continuousAt.mpr fun p => ?_⟩,fun p => (spec p).2 _ (inside p)⟩
  have hn := (dop (rep p)).mem_nhds (inside p)
  have cont := ((spec p).1.continuousAt hn).comp (x := p) continuous_subtype_val.continuousAt
  apply cont.congr_of_eventuallyEq
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hn] with q hq
  exact congrArg (fun T => L T q.val) (agree hq)

/-- A horizontal deck collision occurs inside a single open planar component
above every separating band. -/
theorem band_has_longitude_crossing (f : C(AngularAnnulus,ℝ)) {r : ℝ} (hr : 0 < r)
    {lo hi : ℝ} (low : ∀ a, f (a,lo) < 0) (high : ∀ a, 0 < f (a,hi)) :
    ∃ (V : Set (ℝ × ℝ)) (x y : ℝ × ℝ), IsOpen V ∧ IsPreconnected V ∧
      (∀ p ∈ V, |f (longitudeCover p)| < r) ∧ x ∈ V ∧ y ∈ V ∧
      longitudeCover x = longitudeCover y ∧ x ≠ y := by
  let U := {p : AngularAnnulus | |f p| < r}
  have ho : IsOpen U := isOpen_lt f.continuous.abs continuous_const
  have bad : ¬ ∀ z ∈ longitudeCover ⁻¹' U, InjOn longitudeCover (pathComponentIn (longitudeCover ⁻¹' U) z) :=
    fun h => no_longitude_log_on_band f hr low high (log_of_component_injectivity U ho h)
  push Not at bad
  obtain ⟨z,hz,hz'⟩ := bad
  rw [InjOn] at hz'
  push Not at hz'
  obtain ⟨x,hx,y,hy,hxy,ne⟩ := hz'
  exact ⟨_,x,y,(ho.preimage longitudeCover.continuous).pathComponentIn _,
    (isPathConnected_pathComponentIn hz).isConnected.isPreconnected,
    fun _ hp => pathComponentIn_subset hp,hx,hy,hxy,ne⟩

end Submission.Obl.Piccirillo__matchProductTubesLocally
