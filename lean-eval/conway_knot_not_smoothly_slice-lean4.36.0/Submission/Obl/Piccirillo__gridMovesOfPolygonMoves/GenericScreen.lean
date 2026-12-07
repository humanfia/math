import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.HeightChambers

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure Set AffineMap Submission.Lib.RectangularDiagrams

/-- A rotation and positive rescaling of the transverse plane. -/
def screenTurn (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1+s*p.2,p.2-s*p.1)

theorem screenTurn_injective (s : ℝ) : Function.Injective (screenTurn s) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have x : a+s*b=c+s*d := congrArg Prod.fst h
  have y : b-s*a=d-s*c := congrArg Prod.snd h
  have sep : (1+s^2)*(a-c)=0 := by
    linear_combination x-s*y
  have ac : a=c := sub_eq_zero.mp ((mul_eq_zero.mp sep).resolve_left (by positivity))
  subst c
  exact Prod.ext rfl (by linarith)

/-- An arbitrarily small change of transverse coordinates separates the two
axis readings of all distinct points of a countable set simultaneously. -/
theorem generic_screen_turn {P : Set (ℝ × ℝ)} (count : P.Countable) {δ : ℝ} (pos : 0<δ) :
    ∃ s ∈ Ioo 0 δ, ∀ b, InjOn (fun p => axis b (screenTurn s p)) P := by
  let xc (d : (ℝ × ℝ) × (ℝ × ℝ)) := -(d.1.1-d.2.1)/(d.1.2-d.2.2)
  let yc (d : (ℝ × ℝ) × (ℝ × ℝ)) := (d.1.2-d.2.2)/(d.1.1-d.2.1)
  let bad := xc '' (P ×ˢ P) ∪ yc '' (P ×ˢ P)
  have sparse : bad.Countable := ((count.prod count).image xc).union ((count.prod count).image yc)
  obtain ⟨s,good,near⟩ := (sparse.dense_compl (𝕜 := ℝ)).exists_mem_open isOpen_Ioo
    (Set.nonempty_Ioo.mpr pos)
  refine ⟨s,near,?_⟩
  rintro b ⟨a,c⟩ hp ⟨u,w⟩ hq hit
  cases b with
  | false =>
    change c-s*a=w-s*u at hit
    by_cases h : a=u
    · subst u
      exact Prod.ext rfl (by linarith)
    · exfalso
      apply good
      apply Or.inr
      refine ⟨((a,c),(u,w)),⟨hp,hq⟩,?_⟩
      change (c-w)/(a-u)=s
      rw [div_eq_iff (sub_ne_zero.mpr h)]
      linarith
  | true =>
    change a+s*c=u+s*w at hit
    by_cases h : c=w
    · subst w
      exact Prod.ext (add_right_cancel hit) rfl
    · exfalso
      apply good
      apply Or.inl
      refine ⟨((a,c),(u,w)),⟨hp,hq⟩,?_⟩
      change -(a-u)/(c-w)=s
      rw [div_eq_iff (sub_ne_zero.mpr h)]
      linarith

private noncomputable def horizontalTurn : R3 →L[ℝ] R3 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (mkR3 1 0 0) -
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (mkR3 0 0 1)

private noncomputable def tangentTurn (h : R3 →L[ℝ] ℝ) : R3 →L[ℝ] R3 :=
  horizontalTurn - ((h depthAxis)⁻¹ • h.comp horizontalTurn).smulRight depthAxis

/-- Make the transverse change of coordinates in each physical height plane. -/
noncomputable def spatialTurn (h : R3 →L[ℝ] ℝ) (s : ℝ) : R3 →L[ℝ] R3 :=
  ContinuousLinearMap.id ℝ R3 + s • tangentTurn h

theorem continuous_spatialTurn_apply {T : Type*} [TopologicalSpace T]
    {h : T → R3 →L[ℝ] ℝ} (hc : Continuous h) (hn : ∀ t, h t depthAxis≠0)
    {s : T → ℝ} (sc : Continuous s) {q : T → R3} (qc : Continuous q) :
    Continuous (fun t => spatialTurn (h t) (s t) (q t)) := by
  simp only [spatialTurn,tangentTurn,_root_.add_apply,_root_.sub_apply,_root_.smul_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    smul_eq_mul]
  fun_prop (disch := assumption)

private theorem screen_depth : screen depthAxis=0 := by
  ext <;> norm_num [screen,depthAxis,mkR3]

private theorem screen_tangent (h : R3 →L[ℝ] ℝ) (q : R3) :
    screen (tangentTurn h q) = ((screen q).2,-(screen q).1) := by
  simp only [tangentTurn,_root_.sub_apply,ContinuousLinearMap.smulRight_apply,
    map_sub,map_smul,screen_depth,smul_zero,sub_zero]
  ext <;> simp [screen,horizontalTurn,mkR3,PiLp.smul_apply,PiLp.sub_apply]

theorem spatialTurn_screen (h : R3 →L[ℝ] ℝ) (s : ℝ) (q : R3) :
    screen (spatialTurn h s q) = screenTurn s (screen q) := by
  simp only [spatialTurn,_root_.add_apply,ContinuousLinearMap.id_apply,
    _root_.smul_apply,map_add,map_smul,screen_tangent]
  ext <;> simp [screenTurn,sub_eq_add_neg]

theorem spatialTurn_height {h : R3 →L[ℝ] ℝ} (hn : h depthAxis≠0) (s : ℝ) (q : R3) :
    h (spatialTurn h s q) = h q := by
  simp [spatialTurn,tangentTurn,map_sub,smul_eq_mul,hn,mul_comm]

theorem spatialTurn_injective {h : R3 →L[ℝ] ℝ} (hn : h depthAxis≠0) (s : ℝ) :
    Function.Injective (spatialTurn h s) := by
  intro p q eq
  apply screen_height_ext hn
  · apply screenTurn_injective s
    simpa only [spatialTurn_screen] using congrArg screen eq
  · simpa only [spatialTurn_height hn] using congrArg h eq

theorem spatialTurn_line (h : R3 →L[ℝ] ℝ) (s : ℝ) (p q : R3) (u : ℝ) :
    spatialTurn h s (lineMap p q u) = lineMap (spatialTurn h s p) (spatialTurn h s q) u := by
  simp only [lineMap_apply_module,map_add,map_smul]

namespace SliceFrame

variable {V : Type*} (A : SliceFrame V)

/-- The same sections followed continuously from the original transverse frame
to the rotated coordinates. -/
noncomputable def screen_movie (s : ℝ) : OrderedMovie V unitInterval where
  cycle := A.cycle
  point t v := spatialTurn A.normal (t.val*s) (A.pos v)
  continuous_point v := by simp only [spatialTurn,_root_.add_apply,
    ContinuousLinearMap.id_apply,_root_.smul_apply]; fun_prop
  embedded t := by
    intro u v eq
    apply A.embedded
    apply spatialTurn_injective A.transverse (t.val*s)
    simpa only [spatialTurn_line] using eq
  normal _ := A.normal
  transverse _ := A.transverse
  height _ := A.height
  continuous_height _ := continuous_const
  increasing _ := A.increasing
  at_vertex t v := (A.at_vertex v).trans (spatialTurn_height A.transverse _ _).symm

theorem screen_movie_zero (s : ℝ) : (A.screen_movie s).frame 0=A := by
  apply ext (A := (A.screen_movie s).frame 0) (B := A) rfl _ rfl rfl
  funext v
  change spatialTurn A.normal ((0:ℝ)*s) (A.pos v)=A.pos v
  simp [spatialTurn]

theorem moves_to_screen_turn [Fintype V] [Nonempty V] (s : ℝ) :
    ∃ ε > (0:ℝ), ∀ N : ℕ+, 1/(N.val:ℝ)<ε → ∀ b,
      Relation.EqvGen Move (A.grid N b) (((A.screen_movie s).frame 1).grid N b) := by
  obtain ⟨ε,pos,movie⟩ := (A.screen_movie s).fine_grids (0:unitInterval)
  refine ⟨ε,pos,fun N small b => ?_⟩
  have h := movie N small 0 1 b
  change Relation.EqvGen Move (((A.screen_movie s).frame 0).grid N b) (((A.screen_movie s).frame 1).grid N b) at h
  rwa [A.screen_movie_zero s] at h

end SliceFrame

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
