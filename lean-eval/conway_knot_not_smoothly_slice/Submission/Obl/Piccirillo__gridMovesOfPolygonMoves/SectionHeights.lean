import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.CycleMovie

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory Set AffineMap

variable {V : Type*} (M : CycleMovie V)

/-- A strictly increasing list of physical slice heights, numbered from zero.
Every original vertex lies on its specified slice for the entire stage. -/
structure HeightRuler where
  number : V → ℕ
  height : ℕ → ℝ
  increasing : StrictMono height
  vertex_height : ∀ v, height (number v) = M.height (M.point 1 v)

private def extendRuler : {n : ℕ} → (Fin n → ℝ) → ℕ → ℝ
  | 0, _, k => k
  | n+1, h, k => if hk : k<n+1 then h ⟨k,hk⟩ else h (Fin.last n) + (k-n:ℕ)

private theorem extendRuler_at {n : ℕ} (f : Fin n → ℝ) (k : Fin n) :
    extendRuler f k.val = f k := by
  cases n with
  | zero => exact k.elim0
  | succ n => simp [extendRuler,k.isLt]

private theorem extendRuler_strict {n : ℕ} {f : Fin n → ℝ} (h : StrictMono f) :
    StrictMono (extendRuler f) := by
  cases n with
  | zero => exact Nat.strictMono_cast
  | succ n =>
    apply strictMono_nat_of_lt_succ
    intro k
    by_cases hk : k < n+1
    · by_cases hl : k+1 < n+1
      · simp only [extendRuler,dite_eq_left hk,dite_eq_left hl]
        exact h (show (⟨k,hk⟩ : Fin (n+1)) < ⟨k+1,hl⟩ from Nat.lt_succ_self _)
      · have eq : k=n := by omega
        subst k
        simp [extendRuler,Fin.last]
    · have hl : ¬k+1 < n+1 := by omega
      simp only [extendRuler,dite_eq_right hk,dite_eq_right hl,add_lt_add_iff_left,Nat.cast_lt]
      omega

/-- Number a finite set of cutting planes that contains every vertex height.
Additional planes may be shared with another polygon presentation. -/
noncomputable def rulerOn (values : Finset ℝ)
    (contains : ∀ v, M.height (M.point 1 v) ∈ values) : HeightRuler M := by
  classical
  let index := values.orderIsoOfFin rfl
  let vindex (v : V) : Fin values.card := index.symm ⟨_,contains v⟩
  let f (i : Fin values.card) : ℝ := (index i).val
  exact ⟨fun v => (vindex v).val,extendRuler f,
    extendRuler_strict (fun a b lt => index.strictMono lt),
    fun v => (extendRuler_at f _).trans (congrArg Subtype.val (index.apply_symm_apply _))⟩

/-- Sort all original vertex heights and continue this finite increasing
sequence past its last element. -/
noncomputable def coarseRuler [Fintype V] : HeightRuler M := by
  classical
  exact rulerOn M (Finset.univ.image (fun v => M.height (M.point 1 v))) (fun v =>
    Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩)

/-- Two independently triangulated movies can use exactly the same sequence
of physical cutting planes. -/
theorem exists_common_rulers {W : Type*} [Fintype V] [Fintype W] (K : CycleMovie W) :
    ∃ (r : HeightRuler M) (q : HeightRuler K), r.height=q.height := by
  classical
  let a := Finset.univ.image (fun v => M.height (M.point 1 v))
  let b := Finset.univ.image (fun w => K.height (K.point 1 w))
  let r := rulerOn M (a ∪ b) (fun v => Finset.mem_union_left b (Finset.mem_image.mpr
    ⟨v,Finset.mem_univ _,rfl⟩))
  let q := rulerOn K (a ∪ b) (fun w => Finset.mem_union_right a (Finset.mem_image.mpr
    ⟨w,Finset.mem_univ _,rfl⟩))
  exact ⟨r,q,rfl⟩

namespace HeightRuler

variable {M} (r : HeightRuler M)

theorem next_number_ne (v : V) : r.number (M.next v) ≠ r.number v := by
  intro e
  exact M.sloped v ((r.vertex_height _).symm.trans ((congrArg r.height e).trans (r.vertex_height _)))

def cycle : SlicedCycle V where
  next := M.next
  long := M.next_long
  level := r.number
  sloped := r.next_number_ne

/-- The slice of this subdivision vertex as a natural-number index. -/
def ordinal (v : r.cycle.Node) : ℕ :=
  if r.number v.1 < r.number (M.next v.1) then r.number v.1 + v.2.val else r.number v.1 - v.2.val

private theorem ordinal_range (v : r.cycle.Node) :
    (r.number v.1 ≤ r.ordinal v ∧ r.ordinal v < r.number (M.next v.1)) ∨
    (r.number (M.next v.1) < r.ordinal v ∧ r.ordinal v ≤ r.number v.1) := by
  have bound := v.2.isLt
  have ne := r.cycle.sloped v.1
  change r.number (M.next v.1) ≠ r.number v.1 at ne
  change _ < (if r.number v.1 < r.number (M.next v.1) then
    r.number (M.next v.1)-r.number v.1 else r.number v.1-r.number (M.next v.1)) at bound
  unfold ordinal
  split_ifs at * <;> omega

theorem slice_eq_ordinal (v : r.cycle.Node) : r.cycle.slice v = r.ordinal v := by
  have bound := v.2.isLt
  by_cases inc : r.number v.1 < r.number (M.next v.1) <;>
    simp [SlicedCycle.slice,SlicedCycle.width,cycle,ordinal,inc] at bound ⊢
  omega

/-- Fractional directed-edge parameter of the intersection with this slice. -/
noncomputable def fraction (v : r.cycle.Node) : ℝ :=
  (r.height (r.ordinal v)-r.height (r.number v.1)) /
    (r.height (r.number (M.next v.1))-r.height (r.number v.1))

theorem fraction_mem (v : r.cycle.Node) : r.fraction v ∈ Ico 0 1 := by
  rcases r.ordinal_range v with up | down
  · have ha := r.increasing.monotone up.1
    have hb := r.increasing up.2
    exact ⟨div_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (ha.trans hb.le)),
      (div_lt_one (sub_pos.mpr (ha.trans_lt hb))).mpr (by linarith)⟩
  · have ha := r.increasing down.1
    have hb := r.increasing.monotone down.2
    exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr hb) (sub_nonpos.mpr (ha.le.trans hb)),
      (div_lt_one_of_neg (sub_neg.mpr (ha.trans_le hb))).mpr (by linarith)⟩

noncomputable def sample (t : unitInterval) (v : r.cycle.Node) : R3 :=
  M.edge t v.1 (r.fraction v)

theorem continuous_sample (v : r.cycle.Node) : Continuous (fun t => r.sample t v) := by
  simp only [sample,CycleMovie.edge,lineMap_apply_module]
  apply Continuous.add
  · exact (continuous_const (y := (1-r.fraction v : ℝ))).smul (M.continuous_point v.1)
  · exact (continuous_const (y := r.fraction v)).smul (M.continuous_point (M.next v.1))

theorem height_sample (t : unitInterval) (v : r.cycle.Node) :
    M.height (r.sample t v) = r.height (r.ordinal v) := by
  have atVertex (w : V) : M.height (M.point t w) = r.height (r.number w) :=
    (M.stationary t w).trans (r.vertex_height w).symm
  have ne : r.height (r.number (M.next v.1)) - r.height (r.number v.1) ≠ 0 :=
    sub_ne_zero.mpr (r.increasing.injective.ne (r.cycle.sloped v.1))
  simp only [sample,CycleMovie.edge,lineMap_apply_module,map_add,map_smul,smul_eq_mul,atVertex,fraction]
  field_simp [ne]
  ring

theorem sample_injective (t : unitInterval) : Function.Injective (r.sample t) := by
  intro a b h
  have he := M.edge_injective t (a₁ := (a.1,⟨r.fraction a,r.fraction_mem a⟩))
    (a₂ := (b.1,⟨r.fraction b,r.fraction_mem b⟩)) h
  have orig := congrArg Prod.fst he
  have eq : r.ordinal a = r.ordinal b := r.increasing.injective
    ((r.height_sample t a).symm.trans ((congrArg M.height h).trans (r.height_sample t b)))
  rcases a with ⟨v,i⟩
  rcases b with ⟨w,j⟩
  change v=w at orig
  subst w
  apply congrArg (Sigma.mk v)
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  by_cases inc : r.number v < r.number (M.next v) <;>
    simp [SlicedCycle.width,cycle,ordinal,inc] at hi hj eq <;> omega

end HeightRuler

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
