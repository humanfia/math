-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, BorelCoordinates.lean.
-- Adapted from this LOT tree, o060/x0148 at 5fd0472, BorelCoordinates.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.BorelNormal

/-! Continuous fiber maps and invariant radii on finite Borel bundles. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.ProjectiveCell.BorelCoordinates

open Set Topology Projectivization
open scoped LinearAlgebra.Projectivization

variable {V V' W P : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] [NormedAddCommGroup W] [NormedSpace ℂ W] [TopologicalSpace P]

def line (v : V) (w : W) (hw : w ≠ 0) : borelBundle V W :=
  ⟨mk ℂ (v,w) (fun e => hw (congrArg Prod.snd e)),fun h => hw ((mem_axis_iff V W _ _).mp h)⟩

theorem line_surjective (p : borelBundle V W) : ∃ (v : V) (w : W) (hw : w ≠ 0), p = line v w hw := by
  rcases p with ⟨p,hp⟩
  induction p with | h v hv =>
    have hn := fun h => hp ((mem_axis_iff V W v hv).mpr h)
    exact ⟨v.1,v.2,hn,rfl⟩

theorem line_eq {v v' : V} {w z : W} {hw : w ≠ 0} {hz : z ≠ 0} :
    line v w hw = line v' z hz ↔ ∃ c : ℂ, c • v' = v ∧ c • z = w := by
  change (⟨mk ℂ (_,_) _,_⟩ : borelBundle V W) = ⟨mk ℂ (_,_) _,_⟩ ↔ _
  rw [Subtype.ext_iff,mk_eq_mk_iff']
  exact ⟨fun ⟨c,h⟩ => ⟨c,congrArg Prod.fst h,congrArg Prod.snd h⟩,
    fun ⟨c,h₁,h₂⟩ => ⟨c,Prod.ext h₁ h₂⟩⟩

variable (V W) in
private abbrev Reps := (mk' ℂ : {v : V × W // v ≠ 0} → _) ⁻¹' borelBundle V W

variable (V W) in
private abbrev π : Reps V W → borelBundle V W := (borelBundle V W).restrictPreimage (mk' ℂ)

private theorem quotient_open : IsOpenQuotientMap (π V W) :=
  isOpenQuotientMap_mk'.restrictPreimage _

private theorem aux_nonzero (z : Reps V W) : z.val.val.2 ≠ 0 :=
  fun h => z.property ((mem_axis_iff V W _ _).mpr h)

private def rep (v : V) (w : W) (hw : w ≠ 0) : Reps V W :=
  ⟨⟨(v,w),fun he => hw (congrArg Prod.snd he)⟩,(line v w hw).property⟩

/-- The physical norm of the normal coordinate uses an auxiliary
representative of unit length. It is independent of the projective lift. -/
def radius : C(borelBundle V W,ℝ) := by
  let F : C(Reps V W,ℝ) := {
    toFun x := ‖x.val.val.1‖ / ‖x.val.val.2‖
    continuous_toFun := ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).norm).div
      ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).norm)
      (fun x => norm_ne_zero_iff.mpr (aux_nonzero x)) }
  refine descend (π V W) quotient_open.isQuotientMap F ?_
  intro x y h
  obtain ⟨c,hc⟩ := (mk_eq_mk_iff' ..).mp (congrArg Subtype.val h)
  have hn : c ≠ 0 := by rintro rfl; exact x.val.property (by simpa using hc.symm)
  change ‖x.val.val.1‖ / ‖x.val.val.2‖ = _
  rw [← hc]
  change ‖c • y.val.val.1‖ / ‖c • y.val.val.2‖ = _
  rw [norm_smul,norm_smul,mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hn)]
  rfl

theorem radius_line (v : V) (w : W) (hw : w ≠ 0) : radius (line v w hw) = ‖v‖ / ‖w‖ := by
  change radius (π V W (rep v w hw)) = _
  unfold radius
  rw [descend_eq]
  rfl

theorem radius_nonneg (x : borelBundle V W) : 0 ≤ radius x := by
  obtain ⟨v,w,h,rfl⟩ := line_surjective x
  rw [radius_line]; positivity

theorem radius_pos_iff (x : borelBundle V W) : 0 < radius x ↔ x.val ∈ normalNonzero V W := by
  obtain ⟨v,w,h,rfl⟩ := line_surjective x
  rw [radius_line,lt_div_iff₀ (norm_pos_iff.mpr h),zero_mul,norm_pos_iff]
  exact (normalNonzero_mk V W (v,w) (fun he => h (congrArg Prod.snd he))).symm

/-- A homogeneous normal-coordinate map descends with its external
parameter to the finite Borel model. The auxiliary coordinate is retained. -/
def mapFamily (F : C(P × V,V')) (hom : ∀ p (c : ℂ) v, F (p,c • v) = c • F (p,v)) :
    C(P × borelBundle V W,borelBundle V' W) := by
  let q := Prod.map (id : P → P) (π V W)
  let f : C(P × Reps V W,borelBundle V' W) := {
    toFun z := line (F (z.1,z.2.val.val.1)) z.2.val.val.2 (aux_nonzero _)
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply Projectivization.continuous_mk
      exact (F.continuous.comp (continuous_fst.prodMk (continuous_fst.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd))))).prodMk (continuous_snd.comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))) }
  refine descend q (IsOpenQuotientMap.id.prodMap quotient_open).isQuotientMap f ?_
  intro x y he
  have hp : x.1 = y.1 := congrArg (fun z : P × borelBundle V W => z.1) he
  obtain ⟨c,hc⟩ := (mk_eq_mk_iff' ..).mp (congrArg Subtype.val (congrArg Prod.snd he))
  apply (line_eq (hw := aux_nonzero x.2) (hz := aux_nonzero y.2)).mpr
  refine ⟨c,?_,congrArg Prod.snd hc⟩
  rw [hp,← hom,show c • y.2.val.val.1 = x.2.val.val.1 from congrArg Prod.fst hc]

theorem mapFamily_line (F : C(P × V,V')) (hom) (p : P) (v : V) (w : W) (hw : w ≠ 0) :
    mapFamily F hom (p,line v w hw) = line (F (p,v)) w hw := by
  change mapFamily F hom (p,π V W (rep v w hw)) = _
  unfold mapFamily
  exact descend_eq _ _ _ _ (p,rep v w hw)

def map (F : V →L[ℂ] V') : C(borelBundle V W, borelBundle V' W) :=
  (mapFamily (F := (⟨F,F.continuous⟩ : C(V,V')).comp ContinuousMap.snd)
    (P := Unit) (fun _ c v => F.map_smul c v)).comp ((ContinuousMap.const _ ()).prodMk (.id _))

theorem map_line (F : V →L[ℂ] V') (v : V) (w : W) (hw : w ≠ 0) :
    map F (line v w hw) = line (F v) w hw :=
  mapFamily_line _ (fun _ c z => F.map_smul c z) () v w hw

/-- A unit auxiliary coordinate presents the orbit space by an actual sphere. -/
abbrev AuxSphere (W : Type*) [NormedAddCommGroup W] := Metric.sphere (0:W) 1

omit [NormedSpace ℂ W] in
theorem aux_norm (w : AuxSphere W) : ‖w.val‖ = 1 := by simp [AuxSphere]

omit [NormedSpace ℂ W] in
theorem aux_ne (w : AuxSphere W) : w.val ≠ 0 := by
  intro h
  have he := aux_norm w
  rw [h,norm_zero] at he
  exact zero_ne_one he

variable (V W) in
def unitMap : C(V × AuxSphere W,borelBundle V W) where
  toFun x := line x.1 x.2.val (aux_ne x.2)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Projectivization.continuous_mk
    exact continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)

theorem unitMap_eq {x y : V × AuxSphere W} :
    unitMap V W x = unitMap V W y ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ c • y.1 = x.1 ∧ c • y.2.val = x.2.val := by
  change line x.1 x.2.val (aux_ne x.2) = line y.1 y.2.val (aux_ne y.2) ↔ _
  rw [line_eq]
  refine ⟨fun ⟨c,h₁,h₂⟩ => ⟨c,?_,h₁,h₂⟩,fun ⟨c,_,h⟩ => ⟨c,h⟩⟩
  simpa only [norm_smul,aux_norm,mul_one] using congrArg norm h₂

private def scaleRep (r : Reps V W) : ℂ := ((‖r.val.val.2‖ : ℝ) : ℂ)⁻¹

private theorem scaleRep_cont : Continuous (scaleRep (V := V) (W := W)) := by
  apply Continuous.inv₀
  · exact Complex.continuous_ofReal.comp (continuous_snd.comp
      (continuous_subtype_val.comp continuous_subtype_val)).norm
  · intro x
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (aux_nonzero x))

private theorem scaled_mem (r : Reps V W) : scaleRep r • r.val.val.2 ∈ AuxSphere W := by
  change dist _ 0 = 1
  rw [dist_zero_right,norm_smul,scaleRep,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (aux_nonzero r))]

private def unitize : C(Reps V W,V × AuxSphere W) where
  toFun r := (scaleRep r • r.val.val.1,⟨scaleRep r • r.val.val.2,scaled_mem r⟩)
  continuous_toFun := by
    have h := scaleRep_cont (V := V) (W := W)
    apply Continuous.prodMk
    · exact h.smul (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
    · exact (h.smul (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _

private theorem unitize_eq (r : Reps V W) : unitMap V W (unitize r) = π V W r :=
  (line_eq (hw := aux_ne (unitize r).2) (hz := aux_nonzero r)).mpr ⟨scaleRep r,rfl,rfl⟩

private theorem unitize_rep (x : V × AuxSphere W) : unitize (rep x.1 x.2.val (aux_ne x.2)) = x := by
  have h : scaleRep (rep x.1 x.2.val (aux_ne x.2)) = 1 := by
    change ((‖x.2.val‖ : ℂ))⁻¹ = 1
    rw [aux_norm]; simp
  apply Prod.ext
  · change scaleRep _ • x.1 = x.1
    rw [h,one_smul]
  · apply Subtype.ext
    change scaleRep _ • x.2.val = x.2.val
    rw [h,one_smul]

/-- Passing to unit representatives is an open quotient, including after
taking a product with any external parameter space. -/
theorem unitMap_open : IsOpenQuotientMap (unitMap V W) := by
  refine ⟨?_,(unitMap V W).continuous,?_⟩
  · intro p
    obtain ⟨r,rfl⟩ := quotient_open.surjective p
    exact ⟨unitize r,unitize_eq r⟩
  · intro U hU
    have he : unitMap V W '' U = π V W '' (unitize ⁻¹' U) := by
      ext p
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨rep x.1 x.2.val (aux_ne x.2),show unitize _ ∈ U by rwa [unitize_rep],rfl⟩
      · rintro ⟨r,hr,rfl⟩
        exact ⟨unitize r,hr,unitize_eq r⟩
    rw [he]
    exact quotient_open.isOpenMap _ (hU.preimage unitize.continuous)

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.ProjectiveCell.BorelCoordinates
