import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.WallMovie

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory Set AffineMap

namespace WallMovie

variable {V T : Type*} [TopologicalSpace T] (F : WallMovie V T)

abbrev vertexHeight (t : T) (v : V) := F.height t (F.cycle.level v)

theorem denominator (t : T) (v : V) :
    F.vertexHeight t (F.cycle.next v)-F.vertexHeight t v≠0 := by
  simp only [vertexHeight,F.at_vertex]
  exact sub_ne_zero.mpr (F.sloped t v)

/-- Parameter on the supporting line whose physical height is z. -/
noncomputable def parameter (v : V) (t : T) (z : ℝ) : ℝ :=
  (z-F.vertexHeight t v)/(F.vertexHeight t (F.cycle.next v)-F.vertexHeight t v)

noncomputable def onLine (v : V) (t : T) (z : ℝ) : R3 :=
  lineMap (F.point t v) (F.point t (F.cycle.next v)) (F.parameter v t z)

noncomputable def direction (v : V) (t : T) : R3 :=
  (F.vertexHeight t (F.cycle.next v)-F.vertexHeight t v)⁻¹ • (F.point t (F.cycle.next v)-F.point t v)

theorem onLine_height (v : V) (t : T) (z : ℝ) : F.normal t (F.onLine v t z)=z := by
  simp only [onLine,lineMap_apply_module,map_add,map_smul,smul_eq_mul,parameter,← F.at_vertex,vertexHeight]
  field_simp [F.denominator t v]
  ring

theorem onLine_origin (v : V) (t : T) (z : ℝ) :
    F.onLine v t z=F.point t v+(z-F.vertexHeight t v) • F.direction v t := by
  simp only [onLine,lineMap_apply_module,parameter,direction,smul_smul,div_eq_mul_inv]
  module

theorem onLine_end (v : V) (t : T) (z : ℝ) :
    F.onLine v t z=F.point t (F.cycle.next v)+(z-F.vertexHeight t (F.cycle.next v)) • F.direction v t := by
  have full : (F.vertexHeight t (F.cycle.next v)-F.vertexHeight t v) • F.direction v t =
      F.point t (F.cycle.next v)-F.point t v := by simp [direction,smul_smul,F.denominator]
  rw [F.onLine_origin,show F.point t (F.cycle.next v)=
    F.point t v+(F.vertexHeight t (F.cycle.next v)-F.vertexHeight t v) • F.direction v t by rw [full]; abel]
  module

theorem line_eq_of_height (v : V) (t : T) (s z : ℝ)
    (hit : F.normal t (lineMap (F.point t v) (F.point t (F.cycle.next v)) s)=z) :
    lineMap (F.point t v) (F.point t (F.cycle.next v)) s=F.onLine v t z := by
  apply congrArg (lineMap (F.point t v) (F.point t (F.cycle.next v))) (a₂ := F.parameter v t z)
  simp only [lineMap_apply_module,map_add,map_smul,smul_eq_mul,← F.at_vertex] at hit
  symm
  rw [parameter,div_eq_iff (F.denominator t v),← hit]
  dsimp only [vertexHeight]
  ring

def slabHeight (j : ℕ) (t : T) (s : unitInterval) : ℝ :=
  (1-s.val)*F.height t j+s.val*F.height t (j+1)

theorem slabHeight_bounds (j : ℕ) (t : T) (s : unitInterval) :
    F.slabHeight j t s ∈ Icc (F.height t j) (F.height t (j+1)) := by
  have gap := sub_nonneg.mpr (F.monotone t (Nat.le_succ j))
  constructor
  · dsimp [slabHeight]
    nlinarith [mul_nonneg s.property.1 gap]
  · dsimp [slabHeight]
    nlinarith [mul_nonneg (sub_nonneg.mpr s.property.2) gap]

theorem slabHeight_continuous (j : ℕ) : Continuous (fun p : T × unitInterval => F.slabHeight j p.1 p.2) := by
  dsimp only [slabHeight]
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
    ((F.continuous_height j).comp continuous_fst)).add ((continuous_subtype_val.comp continuous_snd).mul
      ((F.continuous_height (j+1)).comp continuous_fst))

/-- A coarse slab is crossed by this original edge, in either direction. -/
def covers (v : V) (j : ℕ) : Prop :=
  (F.cycle.level v≤j ∧ j+1≤F.cycle.level (F.cycle.next v)) ∨
  (F.cycle.level (F.cycle.next v)≤j ∧ j+1≤F.cycle.level v)

theorem parameter_mem {v : V} {j : ℕ} (cross : F.covers v j) (t : T) (s : unitInterval) :
    F.parameter v t (F.slabHeight j t s) ∈ Icc 0 1 := by
  obtain ⟨bot,top⟩ := F.slabHeight_bounds j t s
  have dz := F.denominator t v
  unfold parameter
  rcases cross with ⟨lo,hi⟩|⟨lo,hi⟩
  · have a := (F.monotone t lo).trans bot
    have b := top.trans (F.monotone t hi)
    have pos : 0<F.vertexHeight t (F.cycle.next v)-F.vertexHeight t v :=
      lt_of_le_of_ne (sub_nonneg.mpr (a.trans b)) dz.symm
    exact ⟨div_nonneg (sub_nonneg.mpr a) pos.le,(div_le_one pos).mpr (sub_le_sub_right b _)⟩
  · have a := (F.monotone t lo).trans bot
    have b := top.trans (F.monotone t hi)
    have neg : F.vertexHeight t (F.cycle.next v)-F.vertexHeight t v<0 :=
      lt_of_le_of_ne (sub_nonpos.mpr (a.trans b)) dz
    exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr b) neg.le,(div_le_one_of_neg neg).mpr (sub_le_sub_right a _)⟩

noncomputable def bandPoint (j : ℕ) (v : V) (t : T) (s : unitInterval) : ℝ × ℝ :=
  screen (F.onLine v t (F.slabHeight j t s))

theorem bandPoint_continuous (j : ℕ) (v : V) :
    Continuous (fun p : T × unitInterval => F.bandPoint j v p.1 p.2) := by
  let f (p : T × unitInterval) := F.parameter v p.1 (F.slabHeight j p.1 p.2)
  have cq (w : V) : Continuous (fun p : T × unitInterval => F.vertexHeight p.1 w) :=
    (F.continuous_height _).comp continuous_fst
  have ratio : Continuous f := ((F.slabHeight_continuous j).sub (cq v)).div ((cq _).sub (cq v))
    (fun p => F.denominator p.1 v)
  apply screen.continuous.comp
  change Continuous (fun p : T × unitInterval => lineMap (F.point p.1 v) (F.point p.1 (F.cycle.next v)) (f p))
  simp only [lineMap_apply_module]
  exact ((continuous_const.sub ratio).smul ((F.continuous_point v).comp continuous_fst)).add
    (ratio.smul ((F.continuous_point _).comp continuous_fst))

/-- A meeting of two closed edges occurs on the same edge or at one of their
shared endpoint labels. -/
theorem incident_of_intersection (t : T) (v w : V) {s z : ℝ} (hs : s ∈ Icc 0 1) (hz : z ∈ Icc 0 1)
    (eq : lineMap (F.point t v) (F.point t (F.cycle.next v)) s =
      lineMap (F.point t w) (F.point t (F.cycle.next w)) z) :
    v=w ∨ F.cycle.next v=w ∨ F.cycle.next w=v := by
  let parameter (v : V) (s : Icc (0:ℝ) 1) : V × Ico (0:ℝ) 1 :=
    if e : s.val=1 then (F.cycle.next v,⟨0,by norm_num⟩) else (v,⟨s.val,s.property.1,lt_of_le_of_ne s.property.2 e⟩)
  have target (v : V) (s : Icc (0:ℝ) 1) :
      lineMap (F.point t (parameter v s).1) (F.point t (F.cycle.next (parameter v s).1)) (parameter v s).2.val =
      lineMap (F.point t v) (F.point t (F.cycle.next v)) s.val := by
    by_cases e : s.val=1
    · simp only [parameter,dite_eq_left e,e,lineMap_apply_zero,lineMap_apply_one]
    · simp only [parameter,dite_eq_right e]
  have ids := congrArg Prod.fst (F.embedded t ((target v ⟨s,hs⟩).trans (eq.trans (target w ⟨z,hz⟩).symm)))
  by_cases a : s=1 <;> by_cases b : z=1 <;> simp only [parameter,a,b,dite_true,dite_false] at ids
  · exact .inl (F.cycle.next.injective ids)
  · exact .inr (.inl ids)
  · exact .inr (.inr ids.symm)
  · exact .inl ids

end WallMovie

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
