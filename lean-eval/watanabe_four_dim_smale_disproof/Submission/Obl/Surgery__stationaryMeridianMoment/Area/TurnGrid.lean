-- Adapted from o050/x0157, eeb84c5, Submission/Lib/StationaryMeridianArea/TurnGrid.lean.
-- Adapted from: here:o050
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Submission.Obl.Surgery__stationaryMeridianMoment.Area.TunnelTurns

/-! # The boundary integral on the lifted coordinate axes

On a vertical lattice line numbered k, the circle-valued function is
k times the second coordinate modulo one. On horizontal lines it is zero.
Its local real differentials along curves in the grid are a db. -/

namespace Submission.Obl.Surgery__stationaryMeridianMoment.Area.TurnGrid

open TunnelAxes TunnelTurns Set Filter Topology
open scoped unitInterval
noncomputable section

abbrev C₁ := TunnelTurns.Circle

theorem interval_contractible : ContractibleSpace I :=
  (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by norm_num⟩

theorem interval_locally_path : LocallyPathConnectedSpace I :=
  (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace

attribute [local instance] interval_contractible interval_locally_path

abbrev Grid := {p : ℝ × ℝ // (p.1 : C₁) = 0 ∨ (p.2 : C₁) = 0}

def zero : Grid := ⟨(0,0),Or.inl (by simp)⟩

theorem integral_iff {x : ℝ} : (x : C₁) = 0 ↔ ∃ n : ℤ, (n:ℝ) = x := by
  simpa only [zsmul_eq_mul,mul_one] using (AddCircle.coe_eq_zero_iff (1:ℝ) (x := x))

theorem int_zero (k : ℤ) : ((k:ℝ) : C₁) = 0 := integral_iff.mpr ⟨k,rfl⟩

theorem first_or_second (x : Axes) : turns x.val.1 = 0 ∨ turns x.val.2 = 0 := by
  rcases x.prop with h|h
  · left; rw [h,turns_base]
  · right; rw [h,turns_base]

def phase : C(Torus,C₁ × C₁) :=
  ⟨fun p ↦ (turns p.1,turns p.2),(turns.continuous.comp continuous_fst).prodMk
    (turns.continuous.comp continuous_snd)⟩

private def nearest (x : ℝ) : ℤ := ⌊x+1/2⌋

private theorem nearest_germ {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x : X}
    (hf : ContinuousAt f x) {n : ℤ} (hn : f x = n) :
    (fun y ↦ nearest (f y)) =ᶠ[𝓝 x] fun _ ↦ n := by
  have h₁ : (n:ℝ)-1/2 < f x := by rw [hn]; linarith
  have h₂ : f x < (n:ℝ)+1/2 := by rw [hn]; linarith
  filter_upwards [hf.eventually (lt_mem_nhds h₁),hf.eventually (gt_mem_nhds h₂)] with y hy hz
  apply Int.floor_eq_iff.mpr
  exact ⟨by linarith,by linarith⟩

private theorem nearest_int (n : ℤ) : nearest (n:ℝ) = n :=
  Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩

def value (p : Grid) : C₁ := nearest p.val.1 • (p.val.2 : C₁)

theorem value_vertical {p : Grid} {k : ℤ} (h : p.val.1 = k) :
    value =ᶠ[𝓝 p] fun y ↦ k • (y.val.2 : C₁) := by
  filter_upwards [nearest_germ ((continuous_fst.comp continuous_subtype_val).continuousAt) h] with y hy
  change nearest y.val.1 • _ = _
  exact congrArg (fun j : ℤ ↦ j • (y.val.2 : C₁)) hy

theorem value_horizontal {p : Grid} (h : (p.val.1 : C₁) ≠ 0) :
    value =ᶠ[𝓝 p] fun _ ↦ 0 := by
  have hc : Continuous (fun q : Grid ↦ (q.val.1 : C₁)) :=
    (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_fst.comp continuous_subtype_val)
  filter_upwards [hc.continuousAt.eventually_ne h] with y hy
  exact (congrArg (fun v : C₁ ↦ nearest y.val.1 • v) (y.prop.resolve_left hy)).trans (smul_zero _)

theorem continuous_value : Continuous value := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases h : (p.val.1 : C₁) = 0
  · obtain ⟨k,hk⟩ := integral_iff.mp h
    apply ContinuousAt.congr (f := fun y : Grid ↦ k • (y.val.2 : C₁)) _ (value_vertical hk.symm).symm
    exact (((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_snd.comp continuous_subtype_val)).const_smul k).continuousAt
  · exact continuousAt_const.congr (value_horizontal h).symm

def read : C(Grid,C₁) := ⟨value,continuous_value⟩

@[simp] theorem read_zero : read zero = 0 := by change nearest 0 • ((0:ℝ) : C₁) = 0; simp

/-- Continuous real lifts which agree modulo one have locally constant
difference. This also applies on the endpoints of a closed rectangle. -/
theorem lift_germ {X : Type*} [TopologicalSpace X] {f g : X → ℝ} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : (fun y ↦ (f y : C₁)) =ᶠ[𝓝 x] fun y ↦ (g y : C₁)) :
    f =ᶠ[𝓝 x] fun y ↦ g y + (f x-g x) := by
  have hd : (fun y ↦ ((f y-g y : ℝ) : C₁)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [h] with y hy
    change ((f y : ℝ) : C₁) - (g y : C₁) = 0
    exact sub_eq_zero.mpr hy
  obtain ⟨k,hk⟩ := integral_iff.mp hd.eq_of_nhds
  filter_upwards [hd,nearest_germ (hf.sub hg) hk.symm] with y hy hn
  obtain ⟨m,hm⟩ := integral_iff.mp hy
  have hmk : m = k := (nearest_int m).symm.trans (hm.symm ▸ hn)
  linarith [show (m:ℝ) = k by exact_mod_cast hmk]

/-- A zero coordinate modulo one has a constant real lift on every
connected parameter space once its initial lift is fixed. -/
theorem unique_lift {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, (f x : C₁) = (g x : C₁)) {x : X} (hx : f x = g x) : f = g :=
  (AddCircle.isCoveringMap_coe (1:ℝ)).eq_of_comp_eq hf hg (funext h) x hx

def projectTurns (p : ℝ × ℝ) : C₁ × C₁ := ((p.1:C₁),(p.2:C₁))

theorem unique_pair {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f g : X → ℝ × ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, projectTurns (f x) = projectTurns (g x)) {x : X} (hx : f x = g x) : f = g := by
  have h₁ := unique_lift hf.fst hg.fst (fun t ↦ congrArg Prod.fst (h t)) (congrArg Prod.fst hx)
  have h₂ := unique_lift hf.snd hg.snd (fun t ↦ congrArg Prod.snd (h t)) (congrArg Prod.snd hx)
  exact funext (fun t ↦ Prod.ext (congrFun h₁ t) (congrFun h₂ t))

theorem exists_pair {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (f : C(X,C₁ × C₁)) (x : X) {p : ℝ × ℝ} (hp : projectTurns p = f x) :
    ∃ g : C(X,ℝ × ℝ), g x = p ∧ ∀ y, projectTurns (g y) = f y := by
  let cov := AddCircle.isCoveringMap_coe (1:ℝ)
  obtain ⟨a,⟨ha,he⟩,_⟩ := cov.existsUnique_continuousMap_lifts
    ⟨fun y ↦ (f y).1,f.continuous.fst⟩ x p.1 (congrArg Prod.fst hp)
  obtain ⟨b,⟨hb,hf⟩,_⟩ := cov.existsUnique_continuousMap_lifts
    ⟨fun y ↦ (f y).2,f.continuous.snd⟩ x p.2 (congrArg Prod.snd hp)
  exact ⟨⟨fun y ↦ (a y,b y),a.continuous.prodMk b.continuous⟩,Prod.ext ha hb,
    fun y ↦ Prod.ext (congrFun he y) (congrFun hf y)⟩

abbrev based := TunnelAxes.project Submission.Lib.MeridianLinks.PlaneMeridians.origin

theorem based_phase : phase based.val = (0,0) := by
  have h : based.val = (base,base) := by
    change (project Submission.Lib.MeridianLinks.PlaneMeridians.origin).val = _
    rw [← (Submission.Lib.MeridianLinks.PlaneMeridians.meridian false).source,right_edge,loop_zero]
  rw [h]; exact Prod.ext turns_base turns_base

/-- Equality after projecting the two real lifts of a based path to its
two normalized phase circles. -/
def Lifts (p : Path based based) (P : Path zero zero) : Prop :=
  ∀ t, projectTurns (P t).val = phase (p t).val

/-- Lift both coordinates of the same homotopy. Each lifted pair takes
values in the integer grid throughout the homotopy. -/
theorem homotopic_lifts {p q : Path based based} (h : p.Homotopic q)
    {P Q : Path zero zero} (hp : Lifts p P) (hq : Lifts q Q) : P.Homotopic Q := by
  obtain ⟨H⟩ := h
  let f : C(I × I,C₁ × C₁) :=
    ⟨fun st ↦ phase (H st).val,phase.continuous.comp (continuous_subtype_val.comp H.continuous)⟩
  obtain ⟨g,hg,hg'⟩ := exists_pair f (0,0) (p := (0,0)) (by
    change projectTurns (0,0) = phase (H (0,0)).val
    rw [H.apply_zero]; change projectTurns (0,0) = phase (p 0).val
    rw [p.source,based_phase]
    exact Prod.ext (by simp [projectTurns]) (by simp [projectTurns]))
  have gm (st : I × I) : ((g st).1 : C₁) = 0 ∨ ((g st).2 : C₁) = 0 := by
    rcases first_or_second (H st) with u | v
    · exact Or.inl ((congrArg Prod.fst (hg' st)).trans u)
    · exact Or.inr ((congrArg Prod.snd (hg' st)).trans v)
  let G : C(I × I,Grid) := ⟨fun st ↦ ⟨g st,gm st⟩,g.continuous.subtype_mk gm⟩
  have h0 : (fun t : I ↦ g (0,t)) = fun t ↦ (P t).val := by
    apply unique_pair (g.continuous.comp (continuous_const.prodMk continuous_id))
      (continuous_subtype_val.comp P.continuous) (x := (0:I))
    · intro t; change projectTurns (g (0,t)) = projectTurns (P t).val; rw [hp]; exact (hg' _).trans (by change phase (H (0,t)).val = _; rw [H.apply_zero]; rfl)
    · change g (0,0) = (P 0).val; rw [P.source]; exact hg
  have hl : (fun s : I ↦ g (s,0)) = fun _ ↦ (0,0) := by
    apply unique_pair (g.continuous.comp (continuous_id.prodMk continuous_const))
      continuous_const (x := (0:I))
    · intro s
      exact (hg' _).trans (by
        change phase (H (s,0)).val = _
        rw [H.source,based_phase]; exact Prod.ext (by simp [projectTurns]) (by simp [projectTurns]))
    · exact hg
  have h1 : (fun t : I ↦ g (1,t)) = fun t ↦ (Q t).val := by
    apply unique_pair (g.continuous.comp (continuous_const.prodMk continuous_id))
      (continuous_subtype_val.comp Q.continuous) (x := (0:I))
    · intro t; change projectTurns (g (1,t)) = projectTurns (Q t).val; rw [hq]; exact (hg' _).trans (by change phase (H (1,t)).val = _; rw [H.apply_one]; rfl)
    · change g (1,0) = (Q 0).val; rw [Q.source]; exact congrFun hl 1
  have hr : (fun s : I ↦ g (s,1)) = fun _ ↦ (0,0) := by
    apply unique_pair (g.continuous.comp (continuous_id.prodMk continuous_const))
      continuous_const (x := (0:I))
    · intro s
      exact (hg' _).trans (by
        change phase (H (s,1)).val = _
        rw [H.target,based_phase]; exact Prod.ext (by simp [projectTurns]) (by simp [projectTurns]))
    · exact (congrFun h0 1).trans (congrArg Subtype.val P.target)
  refine ⟨{ toContinuousMap := G, map_zero_left := fun t ↦ Subtype.ext (congrFun h0 t),
            map_one_left := fun t ↦ Subtype.ext (congrFun h1 t), prop' := ?_ }⟩
  rintro s t (ht|ht)
  · subst t; exact Subtype.ext ((congrFun hl s).trans (congrArg Subtype.val P.source.symm))
  · change t = 1 at ht
    subst t; exact Subtype.ext ((congrFun hr s).trans (congrArg Subtype.val P.target.symm))

theorem symm_lifts {p : Path based based} {P : Path zero zero} (h : Lifts p P) :
    Lifts p.symm P.symm := fun t ↦ h (unitInterval.symm t)

private def perimeterPair (t : I) : ℝ × ℝ := (lift (perimeter t).1,lift (perimeter t).2)

private theorem perimeterPair_proj (t : I) :
    projectTurns (perimeterPair t) = phase (boundary t).val := by
  rw [boundary_square]
  exact Prod.ext (lift_spec _) (lift_spec _)

private theorem perimeterPair_grid (t : I) :
    ((perimeterPair t).1 : C₁) = 0 ∨ ((perimeterPair t).2 : C₁) = 0 := by
  have e := perimeterPair_proj t
  rcases first_or_second (boundary t) with h|h
  · exact Or.inl ((congrArg Prod.fst e).trans h)
  · exact Or.inr ((congrArg Prod.snd e).trans h)

def squareLoop : Path zero zero where
  toFun t := ⟨perimeterPair t,perimeterPair_grid t⟩
  continuous_toFun := ((lift.continuous.comp perimeter.continuous.fst).prodMk
    (lift.continuous.comp perimeter.continuous.snd)).subtype_mk perimeterPair_grid
  source' := Subtype.ext (by simp [perimeterPair,zero])
  target' := Subtype.ext (by simp [perimeterPair,zero])

theorem squareLoop_lifts : Lifts boundary squareLoop := perimeterPair_proj

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def winding (P : Path zero zero) : ℤ := AddCircle.windingNumber (p := (1:ℝ))
  (FundamentalGroup.fromPath (.mk (P.map read.continuous)))

theorem winding_congr {P Q : Path zero zero} (h : P.Homotopic Q) : winding P = winding Q :=
  congrArg (fun c ↦ AddCircle.windingNumber (p := (1:ℝ)) (FundamentalGroup.fromPath c))
    (Path.Homotopic.Quotient.eq.mpr (h.map read))

theorem winding_symm (P : Path zero zero) : winding P.symm = -winding P := by
  let f := AddCircle.windingNumberIso (p := (1:ℝ)) (read zero)
  let g := FundamentalGroup.fromPath (.mk (P.map read.continuous))
  change (f (FundamentalGroup.fromPath (.mk (P.symm.map read.continuous)))).toAdd = -(f g).toAdd
  rw [← Path.map_symm,Path.Homotopic.Quotient.mk_symm]
  exact congrArg Multiplicative.toAdd (map_inv f g)

private def turnPath : Path (0:ℝ) 1 := ⟨lift,lift_zero,lift_one⟩

private def heightPath : Path (0:ℝ) 1 :=
  ((Path.refl 0).trans turnPath).trans (Path.refl 1)

private theorem heightPath_spec (t : I) : ((heightPath t : ℝ) : C₁) = read (squareLoop t) := by
  change ((heightPath t : ℝ) : C₁) =
    nearest (lift (perimeter t).1) • (lift (perimeter t).2 : C₁)
  unfold heightPath perimeter
  rw [Path.trans_apply,Path.trans_apply]
  split_ifs
  · rw [Path.trans_apply,Path.trans_apply]
    split_ifs
    · simp
    · change (lift _ : C₁) = nearest (lift 1) • (lift _ : C₁)
      simp [show nearest 1 = 1 from by simpa using nearest_int 1]; rfl
  · rw [Path.symm_apply,Function.comp_apply,Path.trans_apply]
    split_ifs
    · change ((1:ℝ) : C₁) = nearest (lift 0) • (lift _ : C₁)
      simp [show nearest 0 = 0 from by simpa using nearest_int 0,show ((1:ℝ):C₁) = 0 from by simp]
    · change ((1:ℝ) : C₁) = nearest (lift _) • (lift 1 : C₁)
      simp [show ((1:ℝ):C₁) = 0 from by simp]

theorem winding_squareLoop : winding squareLoop = 1 := by
  have h := AddCircle.windingNumber_eq_div (p := (1:ℝ)) (squareLoop.map read.continuous)
    heightPath.toContinuousMap (funext heightPath_spec)
  change ((winding squareLoop:ℤ):ℝ) = (heightPath 1-heightPath 0)/1 at h
  rw [heightPath.target,heightPath.source,sub_zero,div_one] at h
  exact_mod_cast h

theorem winding_inverse_boundary {p : Path based based} {P : Path zero zero}
    (h : p.Homotopic boundary.symm) (hp : Lifts p P) : winding P = -1 := by
  rw [winding_congr (homotopic_lifts h hp (symm_lifts squareLoop_lifts)),winding_symm,winding_squareLoop]

end
end Submission.Obl.Surgery__stationaryMeridianMoment.Area.TurnGrid
