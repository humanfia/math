import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.Edges

namespace Submission.Obl.Piccirillo__readOpenedGridByVertexMotions

open LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure Set Function
open Submission.Lib.GridReturnMarks
open scoped unitInterval

noncomputable section

abbrev Clock := I → ℝ

def xyz (x y d : ℝ) : R3 := mkR3 x y (-d)

@[simp] theorem xyz_x (x y d : ℝ) : xyz x y d 0 = x := rfl
@[simp] theorem xyz_y (x y d : ℝ) : xyz x y d 1 = y := rfl
@[simp] theorem xyz_z (x y d : ℝ) : xyz x y d 2 = -d := rfl

theorem xyz_cont {x y d : Clock} (hx : Continuous x) (hy : Continuous y) (hd : Continuous d) :
    Continuous fun t => xyz (x t) (y t) (d t) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  exacts [hx,hy,hd.neg]

def blend (a b u : ℝ) := (1-u)*a + u*b

@[simp] theorem blend_zero (a b : ℝ) : blend a b 0 = a := by simp [blend]
@[simp] theorem blend_one (a b : ℝ) : blend a b 1 = b := by simp [blend]
@[simp] theorem blend_self (a u : ℝ) : blend a a u = a := by unfold blend; ring

theorem blend_mono {a b c d u : ℝ} (h : a ≤ c) (k : b ≤ d) (hu : u ∈ Icc 0 1) :
    blend a b u ≤ blend c d u :=
  add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu.2)) (mul_le_mul_of_nonneg_left k hu.1)

theorem blend_lt {a b c d u : ℝ} (h : a < c) (k : b ≤ d) (hu : u ∈ Ico 0 1) :
    blend a b u < blend c d u :=
  add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h (sub_pos.mpr hu.2))
    (mul_le_mul_of_nonneg_left k hu.1)

theorem blend_inj {a b : ℝ} (h : a ≠ b) : Injective (blend a b) := by
  intro u v e
  unfold blend at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (u-v)*(a-b) = 0 by linarith only [e])).resolve_right
    (sub_ne_zero.mpr h))

theorem blend_mem {a b u : ℝ} (h : a < b) (hu : u ∈ Ico 0 1) :
    blend a b u ∈ Ico a b := by
  exact ⟨by simpa using blend_mono (le_refl a) h.le ⟨hu.1,hu.2.le⟩,
    by simpa using blend_lt h (le_refl b) hu⟩

@[simp] theorem mix_xyz (x y d x' y' d' u : ℝ) :
    mix (xyz x y d) (xyz x' y' d') u = xyz (blend x x' u) (blend y y' u) (blend d d' u) := by
  ext i
  fin_cases i <;> simp [mix,xyz,mkR3,blend,PiLp.add_apply, PiLp.smul_apply] <;> ring

def sheets {α β : Type} [Fintype α] (f : α → β) : Multiset β := Finset.univ.val.map f

@[simp] theorem mem_sheets {α β : Type} [Fintype α] {f : α → β} {y : β} :
    y ∈ sheets f ↔ ∃ i, f i = y := by simp [sheets]

@[simp] theorem map_sheets {α β γ : Type} [Fintype α] (f : α → β) (g : β → γ) :
    (sheets f).map g = sheets (g ∘ f) := by simp [sheets, Multiset.map_map]

theorem sheets_reindex {α β γ : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → γ) :
    sheets (f ∘ e) = sheets f := by
  have h := Finset.map_univ_equiv e
  have hv := congrArg Finset.val h
  change Multiset.map e Finset.univ.val = Finset.univ.val at hv
  simpa only [sheets, Multiset.map_map] using congrArg (Multiset.map f) hv

@[simp] theorem edgeUnion_add (E F : Multiset MovingEdge) (t : I) :
    edgeUnion (E+F) t = edgeUnion E t ∪ edgeUnion F t := by
  ext x
  simp only [edgeUnion, mem_iUnion, mem_union, Multiset.mem_add]
  aesop

theorem edgeInjective_add {E F : Multiset MovingEdge} (h : EdgeInjective E) (k : EdgeInjective F)
    (cross : ∀ t, ∀ e ∈ E, ∀ f ∈ F, ∀ u ∈ Ico (0:ℝ) 1, ∀ v ∈ Ico (0:ℝ) 1,
      edgePoint e t u ≠ edgePoint f t v) : EdgeInjective (E+F) := by
  intro t e he f hf u hu v hv eq
  rcases Multiset.mem_add.mp he with he|he <;> rcases Multiset.mem_add.mp hf with hf|hf
  exacts [h t e he f hf u hu v hv eq, (cross t e he f hf u hu v hv eq).elim,
    (cross t f hf e he v hv u hu eq.symm).elim, k t e he f hf u hu v hv eq]

/-- A slab of moving edges, including its incoming section and excluding its
outgoing section under the half-open edge convention. -/
structure Strip (a b : Clock) (A B : Multiset Track) where
  edges : Multiset MovingEdge
  balance : edges.map Prod.fst + B = edges.map Prod.snd + A
  cont : ∀ e ∈ edges, Continuous e.1
  inj : EdgeInjective edges
  weak : ∀ t, a t ≤ b t
  bounds : ∀ t, ∀ e ∈ edges, ∀ u ∈ Ico (0:ℝ) 1,
    -(edgePoint e t u 2) ∈ Ico (a t) (b t) ∧ edgePoint e t u 1 < 100
  start : ∀ t, ∀ e ∈ edges, ∀ u ∈ Ico (0:ℝ) 1, -(edgePoint e t u 2) = a t →
    ∃ f ∈ A, edgePoint e t u = f t

namespace Strip

variable {a b c : Clock} {A B C : Multiset Track}

def nil (a : Clock) (A : Multiset Track) : Strip a a A A where
  edges := 0
  balance := rfl
  cont := by simp
  inj := by simp [EdgeInjective]
  weak _ := le_rfl
  bounds := by simp
  start := by simp

def append (P : Strip a b A B) (Q : Strip b c B C) : Strip a c A C where
  edges := P.edges + Q.edges
  balance := by simp only [Multiset.map_add]; have := P.balance; have := Q.balance; grind
  cont e he := (Multiset.mem_add.mp he).elim (P.cont e) (Q.cont e)
  inj := edgeInjective_add P.inj Q.inj fun t e he f hf u hu v hv eq =>
    (P.bounds t e he u hu).1.2.not_ge (eq ▸ (Q.bounds t f hf v hv).1.1)
  weak t := (P.weak t).trans (Q.weak t)
  bounds t e he u hu := by
    rcases Multiset.mem_add.mp he with he|he
    · obtain ⟨⟨l,r⟩,y⟩ := P.bounds t e he u hu
      exact ⟨⟨l,r.trans_le (Q.weak t)⟩,y⟩
    · obtain ⟨⟨l,r⟩,y⟩ := Q.bounds t e he u hu
      exact ⟨⟨(P.weak t).trans l,r⟩,y⟩
  start t e he u hu eq := by
    rcases Multiset.mem_add.mp he with he|he
    · exact P.start t e he u hu eq
    · have hab : a t = b t := le_antisymm (P.weak t) (eq ▸ (Q.bounds t e he u hu).1.1)
      have hz : P.edges = 0 := by
        apply Multiset.eq_zero_of_forall_notMem
        intro f hf
        obtain ⟨⟨l,r⟩,_⟩ := P.bounds t f hf 0 (by simp)
        exact r.not_ge (hab ▸ l)
      have heq : B = A := by simpa [hz] using P.balance
      exact heq ▸ Q.start t e he u hu (eq.trans hab)

/-- One common pair of pages with a straight edge for each strand. -/
def layer {α : Type} [Fintype α] (a b : Clock) (x y x' y' : α → Clock)
    (lt : ∀ t, a t < b t)
    (ha : ∀ i, Continuous (fun t => xyz (x i t) (y i t) (a t)))
    (hy : ∀ i t, y i t < 100) (hy' : ∀ i t, y' i t ≤ 100)
    (safe : ∀ t u, u ∈ Ico (0:ℝ) 1 →
      Injective fun i => (blend (x i t) (x' i t) u, blend (y i t) (y' i t) u)) :
    Strip a b (sheets fun i t => xyz (x i t) (y i t) (a t))
      (sheets fun i t => xyz (x' i t) (y' i t) (b t)) where
  edges := sheets fun i => ((fun t => xyz (x i t) (y i t) (a t)),
    (fun t => xyz (x' i t) (y' i t) (b t)))
  balance := by simp only [map_sheets]; apply add_comm
  cont := by rintro e he; obtain ⟨i,rfl⟩ := mem_sheets.mp he; exact ha i
  inj := by
    intro t e he f hf u hu v hv eq
    obtain ⟨i,rfl⟩ := mem_sheets.mp he
    obtain ⟨j,rfl⟩ := mem_sheets.mp hf
    simp only [edgePoint, mix_xyz] at eq
    have hz := congrArg (fun p : R3 => p 2) eq
    simp only [xyz_z, neg_inj] at hz
    obtain rfl := blend_inj (lt t).ne hz
    obtain rfl := safe t u hu (Prod.ext (congrArg (fun p : R3 => p 0) eq)
      (congrArg (fun p : R3 => p 1) eq))
    exact ⟨rfl,rfl⟩
  weak t := (lt t).le
  bounds := by
    intro t e he u hu
    obtain ⟨i,rfl⟩ := mem_sheets.mp he
    simp only [edgePoint, mix_xyz, xyz_z, neg_neg, xyz_y]
    exact ⟨blend_mem (lt t) hu, blend_self 100 u ▸ blend_lt (hy i t) (hy' i t) hu⟩
  start := by
    intro t e he u hu eq
    obtain ⟨i,rfl⟩ := mem_sheets.mp he
    simp only [edgePoint, mix_xyz, xyz_z, neg_neg] at eq
    have hz := blend_inj (lt t).ne (eq.trans (blend_zero _ _).symm)
    subst u
    exact ⟨_,mem_sheets.mpr ⟨i,rfl⟩,mix_zero _ _⟩

end Strip

def ports {n : ℕ} (x : Fin n → Clock) (a : Clock) : Multiset Track :=
  sheets fun i t => xyz (x i t) 0 (a t)

def sectionEdges {n : ℕ} (x : Fin n → Clock) (h d h' d' : Clock) : Multiset MovingEdge :=
  sheets fun i => ((fun t => xyz (x i t) (h t) (d t)), (fun t => xyz (x i t) (h' t) (d' t)))

def returns {n : ℕ} (x : Fin n → Clock) (a b : Clock) : Multiset MovingEdge :=
  sectionEdges x 0 b 100 b + sectionEdges x 100 b 100 a + sectionEdges x 100 a 0 a

theorem onSection {n : ℕ} {x : Fin n → Clock} {h d h' d' : Clock}
    {e : MovingEdge} (he : e ∈ sectionEdges x h d h' d') :
    ∃ i, e = ((fun t => xyz (x i t) (h t) (d t)), (fun t => xyz (x i t) (h' t) (d' t))) := by
  simpa only [sectionEdges, mem_sheets, eq_comm] using he

theorem section_inj {n : ℕ} {x : Fin n → Clock} {h d h' d' : Clock}
    (hi : ∀ t, Injective fun i => x i t) (diff : ∀ t, h t ≠ h' t ∨ d t ≠ d' t) :
    EdgeInjective (sectionEdges x h d h' d') := by
  intro t e he f hf u hu v hv eq
  obtain ⟨i,rfl⟩ := onSection he
  obtain ⟨j,rfl⟩ := onSection hf
  simp only [edgePoint, mix_xyz, blend_self] at eq
  obtain rfl := hi t (congrArg (fun p : R3 => p 0) eq)
  refine ⟨rfl,?_⟩
  rcases diff t with h|h
  · exact blend_inj h (congrArg (fun p : R3 => p 1) eq)
  · apply blend_inj h
    exact neg_inj.mp (congrArg (fun p : R3 => p 2) eq)

def markedStrip {n : ℕ} {a b : Clock} {x : Fin n → Clock}
    (P : Strip a b (ports x a) (ports x b)) (t : I) : MarkedCarrier (Fin n × Fin 3) where
  carrier := edgeUnion P.edges t ∪ edgeUnion (returns x a b) t
  mark k := xyz (x k.1 t) (100 * quarter k.2) (b t)

theorem close_strip {n : ℕ} {a b : Clock} {x : Fin n → Clock}
    (P : Strip a b (ports x a) (ports x b)) (lt : ∀ t, a t < b t)
    (ha : Continuous a) (hb : Continuous b) (hx : ∀ i, Continuous (x i))
    (hi : ∀ t, Injective fun i => x i t) :
    VertexMotion (markedStrip P 0) (markedStrip P 1) := by
  classical
  let D := sectionEdges x 0 b 100 b
  let K := sectionEdges x 100 b 100 a
  let U := sectionEdges x 100 a 0 a
  let F := P.edges
  have hD : EdgeInjective D := section_inj hi fun _ => Or.inl (by norm_num)
  have hK : EdgeInjective K := section_inj hi fun t => Or.inr (lt t).ne'
  have hU : EdgeInjective U := section_inj hi fun _ => Or.inl (by norm_num)
  have db (t) (e) (he : e ∈ D) (u : ℝ) (hu : u ∈ Ico 0 1) :
      -(edgePoint e t u 2) = b t ∧ edgePoint e t u 1 < 100 := by
    obtain ⟨i,rfl⟩ := onSection he
    simp only [edgePoint,mix_xyz,blend_self,xyz_z,neg_neg,true_and,xyz_y]
    change blend 0 100 u < 100
    simp only [blend, mul_zero, zero_add]
    linarith [hu.2]
  have kb (t) (e) (he : e ∈ K) (u : ℝ) (hu : u ∈ Ico 0 1) :
      a t < -(edgePoint e t u 2) ∧ edgePoint e t u 1 = 100 := by
    obtain ⟨i,rfl⟩ := onSection he
    have h := blend_lt (lt t) (le_refl (a t)) hu
    simpa [edgePoint] using h
  have ub (t) (e) (he : e ∈ U) (u : ℝ) (hu : u ∈ Ico 0 1) :
      -(edgePoint e t u 2) = a t ∧ 0 < edgePoint e t u 1 := by
    obtain ⟨i,rfl⟩ := onSection he
    simp only [edgePoint,mix_xyz,blend_self,xyz_z,neg_neg,true_and,xyz_y]
    change 0 < blend 100 0 u
    simp only [blend,mul_zero,add_zero]
    linarith [hu.2]
  have hDK : EdgeInjective (D+K) := edgeInjective_add hD hK fun t e he f hf u hu v hv eq =>
    (db t e he u hu).2.ne ((congrArg (fun p : R3 => p 1) eq).trans (kb t f hf v hv).2)
  have hR : EdgeInjective ((D+K)+U) := by
    apply edgeInjective_add hDK hU
    intro t e he f hf u hu v hv eq
    have h := (congrArg (fun p : R3 => -(p 2)) eq).trans (ub t f hf v hv).1
    rcases Multiset.mem_add.mp he with he|he
    · exact (lt t).ne' ((db t e he u hu).1.symm.trans h)
    · exact (kb t e he u hu).1.ne' h
  apply motion_of_edges (F + returns x a b)
  · have h := P.balance
    simp only [returns, sectionEdges, ports, Multiset.map_add, map_sheets, Function.comp_def] at h ⊢
    change P.edges.map Prod.fst + (ports x b + _ + _) = P.edges.map Prod.snd + (_ + _ + ports x a)
    unfold ports
    calc
      _ = (P.edges.map Prod.fst + sheets (fun i t => xyz (x i t) 0 (b t))) +
        sheets (fun i t => xyz (x i t) 100 (b t)) + sheets (fun i t => xyz (x i t) 100 (a t)) := by ac_rfl
      _ = _ := by rw [h]; ac_rfl
  · intro e he
    rcases Multiset.mem_add.mp he with he|he
    · exact P.cont e he
    rcases Multiset.mem_add.mp he with he|he
    · rcases Multiset.mem_add.mp he with he|he <;> obtain ⟨i,rfl⟩ := onSection he <;>
        exact xyz_cont (hx i) continuous_const hb
    · obtain ⟨i,rfl⟩ := onSection he
      exact xyz_cont (hx i) continuous_const ha
  · apply edgeInjective_add P.inj hR
    intro t e he f hf u hu v hv eq
    have bh := P.bounds t e he u hu
    rcases Multiset.mem_add.mp hf with hf|hf
    · rcases Multiset.mem_add.mp hf with hf|hf
      · exact bh.1.2.ne ((congrArg (fun p : R3 => -(p 2)) eq).trans (db t f hf v hv).1)
      · exact bh.2.ne ((congrArg (fun p : R3 => p 1) eq).trans (kb t f hf v hv).2)
    · obtain ⟨d,hd,hh⟩ := P.start t e he u hu
        ((congrArg (fun p : R3 => -(p 2)) eq).trans (ub t f hf v hv).1)
      obtain ⟨i,rfl⟩ := mem_sheets.mp hd
      exact (ub t f hf v hv).2.ne ((congrArg (fun p : R3 => p 1) (hh.symm.trans eq)))
  · exact edgeUnion_add .. 
  · exact edgeUnion_add ..
  · rintro ⟨i,k⟩
    let e : MovingEdge := (fun t => xyz (x i t) 0 (b t), fun t => xyz (x i t) 100 (b t))
    have hm : e ∈ D := mem_sheets.mpr ⟨i,rfl⟩
    have hq : quarter k ∈ Icc (0:ℝ) 1 := by
      fin_cases k <;> norm_num [quarter]
    refine ⟨e, Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inl
      (Multiset.mem_add.mpr (.inl hm))))), ⟨_,hq⟩, ?_, ?_⟩ <;>
      simp only [markedStrip,e,edgePoint,mix_xyz,blend_self,blend,mul_zero,zero_add,mul_comm (quarter _) 100] <;> congr 1 <;> ring

end
end Submission.Obl.Piccirillo__readOpenedGridByVertexMotions
