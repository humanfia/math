import Submission.Lib.DiskMeridians

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass

open Set Function Lib.DiskMeridians
open scoped unitInterval
noncomputable section

variable {X : Type*} [TopologicalSpace X] {o : X}

/-- Traverse one based loop per unit of real time, standing still outside
the specified list of intervals. -/
def runLoops (o : X) : List (Path o o) → ℝ → X
  | [], _ => o
  | p :: ps, t => if t ≤ 1 then p.extend t else runLoops o ps (t-1)

theorem runLoops_before (ps : List (Path o o)) {t : ℝ} (ht : t ≤ 0) : runLoops o ps t = o := by
  cases ps with
  | nil => rfl
  | cons p ps => simp [runLoops,ht.trans zero_le_one,p.extend_of_le_zero ht]

theorem runLoops_tail (p : Path o o) (ps : List (Path o o)) {t : ℝ} (ht : 1 ≤ t) :
    runLoops o (p::ps) t = runLoops o ps (t-1) := by
  rcases ht.eq_or_lt with e|h
  · subst t; simp [runLoops,runLoops_before]
  · simp [runLoops,not_le.mpr h]

theorem runLoops_after (ps : List (Path o o)) {t : ℝ} (ht : ps.length ≤ t) : runLoops o ps t = o := by
  induction ps generalizing t with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at ht
    rw [runLoops_tail _ _ (by linarith [Nat.cast_nonneg (α := ℝ) ps.length])]
    exact ih (by linarith)

theorem runLoops_continuous (ps : List (Path o o)) : Continuous (runLoops o ps) := by
  induction ps with
  | nil => exact continuous_const
  | cons p ps ih =>
    apply Continuous.if_le p.continuous_extend (ih.comp (continuous_id.sub continuous_const))
      continuous_id continuous_const
    intro t h
    change t = 1 at h
    simp [h,runLoops_before]

theorem runLoops_interval (ps : List (Path o o)) (j : Fin ps.length) (t : I) :
    runLoops o ps (j.val + (t:ℝ)) = ps[j.val] t := by
  induction ps with
  | nil => exact Fin.elim0 j
  | cons p ps ih =>
    cases j using Fin.cases with
    | zero => simp [runLoops,t.2.2]
    | succ j =>
      have h : (1:ℝ) ≤ j.succ.val + (t:ℝ) := by
        simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one]
        linarith [t.2.1,Nat.cast_nonneg (α := ℝ) j.val]
      rw [runLoops_tail _ _ h]
      simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one,List.getElem_cons_succ]
      convert ih j using 2
      ring

/-- Reading a continuous real-time track between two visits to the basepoint. -/
def segmentLoop (f : ℝ → X) (hf : Continuous f) (a b : ℝ) (ha : f a = o) (hb : f b = o) :
    Path o o := ((Path.segment a b).map hf).cast ha.symm hb.symm

theorem segmentLoop_apply {f : ℝ → X} (hf : Continuous f) {a b : ℝ} (ha : f a = o)
    (hb : f b = o) (t : I) : segmentLoop f hf a b ha hb t = f ((1-(t:ℝ))*a+t*b) :=
  congrArg f (AffineMap.lineMap_apply_module a b (t:ℝ))

theorem segmentLoop_trans {f : ℝ → X} (hf : Continuous f) (a b c : ℝ)
    (ha : f a = o) (hb : f b = o) (hc : f c = o) :
    ((segmentLoop f hf a b ha hb).trans (segmentLoop f hf b c hb hc)).Homotopic
      (segmentLoop f hf a c ha hc) := by
  have h := (SimplyConnectedSpace.paths_homotopic ((Path.segment a b).trans (Path.segment b c))
    (Path.segment a c)).map (⟨f,hf⟩ : C(ℝ,X))
  rw [Path.map_trans] at h
  exact h.pathCast ha.symm hc.symm

theorem loopValue_trans (p q : Path o o) : loopValue (p.trans q) = loopValue p * loopValue q := by
  unfold loopValue
  rw [← mul_inv_rev]
  rfl

theorem loopValue_homotopic {p q : Path o o} (h : p.Homotopic q) : loopValue p = loopValue q :=
  congrArg (fun g => (FundamentalGroup.fromPath g)⁻¹) (Path.Homotopic.Quotient.eq.mpr h)

/-- Reading the loop at any speed with the same endpoints gives the same
ordered product, including constant intervals before and after the word. -/
theorem runLoops_word (ps : List (Path o o)) :
    loopValue (segmentLoop (runLoops o ps) (runLoops_continuous ps) 0 ps.length
      (runLoops_before ps le_rfl) (runLoops_after ps le_rfl)) = (ps.map loopValue).prod := by
  induction ps with
  | nil =>
    change loopValue (Path.refl o) = 1
    exact inv_one (G := FundamentalGroup X o)
  | cons p ps ih =>
    let f := runLoops o (p::ps)
    let a : ℝ := (p::ps).length
    have h : f 1 = o := by simp [f,runLoops]
    rw [← loopValue_homotopic (segmentLoop_trans (f := f) (runLoops_continuous _) 0 1 a
      (runLoops_before _ le_rfl) h (runLoops_after _ le_rfl)),loopValue_trans]
    have he : segmentLoop f (runLoops_continuous _) 0 1 (runLoops_before _ le_rfl) h = p := by
      ext t
      rw [segmentLoop_apply]
      simp [f,runLoops,t.2.2]
    rw [he,List.map_cons,List.prod_cons]
    congr 1
    rw [← ih]
    congr 1
    ext t
    rw [segmentLoop_apply,segmentLoop_apply]
    unfold f
    rw [runLoops_tail]
    · congr 1
      dsimp [a]; push_cast; ring
    · dsimp [a]; push_cast
      nlinarith [mul_nonneg t.2.1 (Nat.cast_nonneg (α := ℝ) ps.length)]

end
end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
