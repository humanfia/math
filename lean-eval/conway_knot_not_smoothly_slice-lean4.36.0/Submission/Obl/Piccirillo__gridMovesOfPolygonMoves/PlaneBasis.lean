import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.WallJoining

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure Set AffineMap
open scoped Topology

/-- The two linear functionals used to compare points of a transverse screen. -/
structure PlaneBasis where
  xx : ℝ
  xy : ℝ
  yx : ℝ
  yy : ℝ
  positive : 0 < xx*yy-xy*yx

namespace PlaneBasis

variable (A : PlaneBasis)

noncomputable def linear : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (A.xx • ContinuousLinearMap.fst ℝ ℝ ℝ + A.xy • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
  (A.yx • ContinuousLinearMap.fst ℝ ℝ ℝ + A.yy • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem values (p : ℝ × ℝ) : A.linear p=(A.xx*p.1+A.xy*p.2,A.yx*p.1+A.yy*p.2) := rfl

theorem injective : Function.Injective A.linear := by
  intro p q eq
  have x := congrArg Prod.fst eq
  have y := congrArg Prod.snd eq
  change A.xx*p.1+A.xy*p.2=A.xx*q.1+A.xy*q.2 at x
  change A.yx*p.1+A.yy*p.2=A.yx*q.1+A.yy*q.2 at y
  have det := ne_of_gt A.positive
  apply Prod.ext
  · apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (A.xx*A.yy-A.xy*A.yx)*(p.1-q.1)=0 by linear_combination A.yy*x-A.xy*y)).resolve_left det
  · apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (A.xx*A.yy-A.xy*A.yx)*(p.2-q.2)=0 by linear_combination A.xx*y-A.yx*x)).resolve_left det

def ident : PlaneBasis := ⟨1,0,0,1,by norm_num⟩

theorem ident_apply (p : ℝ × ℝ) : ident.linear p=p := by simp [values,ident]

/-- These matrices are joined to the identity by a straight line of
orientation-preserving changes of coordinates. -/
def blend (trace : 0≤A.xx+A.yy) (t : unitInterval) : PlaneBasis where
  xx := 1-t.val+t.val*A.xx
  xy := t.val*A.xy
  yx := t.val*A.yx
  yy := 1-t.val+t.val*A.yy
  positive := by
    have formula : (1-t.val+t.val*A.xx)*(1-t.val+t.val*A.yy)-t.val*A.xy*(t.val*A.yx)=
        (1-t.val)^2+(1-t.val)*t.val*(A.xx+A.yy)+t.val^2*(A.xx*A.yy-A.xy*A.yx) := by ring
    rw [formula]
    rcases t.property.1.eq_or_lt with eq|pos
    · simp [← eq]
    · exact add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (mul_nonneg
        (mul_nonneg (sub_nonneg.mpr t.property.2) t.property.1) trace)) (mul_pos (sq_pos_of_pos pos) A.positive)

theorem blend_zero (trace) : A.blend trace 0=ident := by
  cases A
  simp [blend,ident]

theorem blend_one (trace) : A.blend trace 1=A := by
  cases A
  simp [blend]

private noncomputable def screenSection : (ℝ × ℝ) →L[ℝ] R3 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (mkR3 0 0 (-1))+
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (mkR3 1 0 0)

private theorem screen_section (p : ℝ × ℝ) : screen (screenSection p)=p := by
  ext <;> simp [screenSection,screen,mkR3,PiLp.smul_apply,PiLp.add_apply]

private theorem screen_axis : screen depthAxis=0 := by ext <;> norm_num [screen,depthAxis,mkR3]

private noncomputable def lift (h : R3 →L[ℝ] ℝ) : (ℝ × ℝ) →L[ℝ] R3 :=
  screenSection - ((h depthAxis)⁻¹ • h.comp screenSection).smulRight depthAxis

/-- Lift a change in transverse coordinates independently on each height plane. -/
noncomputable def spatial (h : R3 →L[ℝ] ℝ) : R3 →L[ℝ] R3 :=
  ContinuousLinearMap.id ℝ R3 + (lift h).comp ((A.linear-ContinuousLinearMap.id ℝ _).comp screen)

theorem spatial_screen (h : R3 →L[ℝ] ℝ) (p : R3) : screen (A.spatial h p)=A.linear (screen p) := by
  simp [spatial,lift,map_sub,screen_section,screen_axis]

theorem spatial_height {h : R3 →L[ℝ] ℝ} (hn : h depthAxis≠0) (p : R3) : h (A.spatial h p)=h p := by
  simp [spatial,lift,map_sub,smul_eq_mul,hn,mul_comm]

theorem spatial_injective {h : R3 →L[ℝ] ℝ} (hn : h depthAxis≠0) : Function.Injective (A.spatial h) := by
  intro p q eq
  apply screen_height_ext hn
  · apply A.injective
    simpa only [A.spatial_screen] using congrArg screen eq
  · simpa only [A.spatial_height hn] using congrArg h eq

theorem ident_spatial (h : R3 →L[ℝ] ℝ) (p : R3) : ident.spatial h p=p := by simp [spatial,ident_apply]

theorem spatial_continuous {T : Type*} [TopologicalSpace T] {B : T → PlaneBasis}
    (xx : Continuous (fun t => (B t).xx)) (xy : Continuous (fun t => (B t).xy))
    (yx : Continuous (fun t => (B t).yx)) (yy : Continuous (fun t => (B t).yy))
    {h : T → R3 →L[ℝ] ℝ} (hc : Continuous h) (hn : ∀ t, h t depthAxis≠0)
    {q : T → R3} (qc : Continuous q) : Continuous (fun t => (B t).spatial (h t) (q t)) := by
  simp only [spatial,lift,_root_.add_apply,_root_.sub_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,_root_.smul_apply,smul_eq_mul,values]
  fun_prop (disch := assumption)

end PlaneBasis

namespace SliceFrame

variable {V : Type*} (F : SliceFrame V)

noncomputable def basis (A : PlaneBasis) : SliceFrame V where
  cycle := F.cycle
  pos v := A.spatial F.normal (F.pos v)
  embedded := by
    intro p q eq
    apply F.embedded
    apply A.spatial_injective F.transverse
    simpa only [lineMap_apply_module,map_add,map_smul] using eq
  normal := F.normal
  transverse := F.transverse
  height := F.height
  increasing := F.increasing
  at_vertex v := (F.at_vertex v).trans (A.spatial_height F.transverse _).symm

noncomputable def basisMovie (A : PlaneBasis) (trace : 0≤A.xx+A.yy) : OrderedMovie V unitInterval where
  cycle := F.cycle
  point t := (F.basis (A.blend trace t)).pos
  continuous_point v := PlaneBasis.spatial_continuous (B := A.blend trace)
    (by dsimp [PlaneBasis.blend]; fun_prop) (by dsimp [PlaneBasis.blend]; fun_prop)
    (by dsimp [PlaneBasis.blend]; fun_prop) (by dsimp [PlaneBasis.blend]; fun_prop)
    continuous_const (fun _ => F.transverse) continuous_const
  embedded t := (F.basis (A.blend trace t)).embedded
  normal _ := F.normal
  transverse _ := F.transverse
  height _ := F.height
  continuous_height _ := continuous_const
  increasing _ := F.increasing
  at_vertex t := (F.basis (A.blend trace t)).at_vertex

theorem compatible_basis_of_trace [Fintype V] [Nonempty V] (A : PlaneBasis) (trace : 0≤A.xx+A.yy) :
    F.Compatible (F.basis A) := by
  let M := F.basisMovie A trace
  have first : M.frame 0=F := by
    apply ext (A := M.frame 0) (B := F) rfl _ rfl rfl
    funext v
    change (A.blend trace 0).spatial F.normal (F.pos v)=F.pos v
    rw [A.blend_zero,PlaneBasis.ident_spatial]
  have last : M.frame 1=F.basis A := by
    apply ext (A := M.frame 1) (B := F.basis A) rfl _ rfl rfl
    funext v
    change (A.blend trace 1).spatial F.normal (F.pos v)=A.spatial F.normal (F.pos v)
    rw [A.blend_one]
  obtain ⟨ε,pos,go⟩ := M.fine_grids 0
  rw [← last,← first]
  exact ⟨ε,pos,fun N fine b => go N fine 0 1 b⟩

/-- A half turn is a pair of quarter turns. This also covers arbitrary
positive-determinant transverse bases with negative trace. -/
theorem compatible_basis [Fintype V] [Nonempty V] (A : PlaneBasis) : F.Compatible (F.basis A) := by
  by_cases trace : 0≤A.xx+A.yy
  · exact F.compatible_basis_of_trace A trace
  let B : PlaneBasis := ⟨-A.xx,-A.xy,-A.yx,-A.yy,by simpa using A.positive⟩
  let Q : PlaneBasis := ⟨0,1,-1,0,by norm_num⟩
  have bpos : 0≤B.xx+B.yy := by change 0≤ -A.xx+-A.yy; linarith
  have qpos : 0≤Q.xx+Q.yy := by norm_num [Q]
  have eq : (((F.basis B).basis Q).basis Q)=F.basis A := by
    apply ext (A := ((F.basis B).basis Q).basis Q) (B := F.basis A) rfl _ rfl rfl
    funext v
    change Q.spatial F.normal (Q.spatial F.normal (B.spatial F.normal (F.pos v)))=A.spatial F.normal (F.pos v)
    apply screen_height_ext F.transverse
    · simp [PlaneBasis.spatial_screen,PlaneBasis.values,Q,B,add_comm]
    · simp only [PlaneBasis.spatial_height _ F.transverse]
  exact eq ▸ (((F.compatible_basis_of_trace B bpos).trans ((F.basis B).compatible_basis_of_trace Q qpos)).trans
    (((F.basis B).basis Q).compatible_basis_of_trace Q qpos))

end SliceFrame

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
