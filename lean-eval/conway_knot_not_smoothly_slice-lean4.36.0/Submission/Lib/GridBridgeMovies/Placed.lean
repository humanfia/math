import Submission.Lib.GridBridgeMovies.Refinement

namespace Submission.Lib.GridBridgeMovies

open Function Set Equiv
open Submission.Lib.GridMoveCalculus Submission.Lib.RectangularDiagrams

abbrev Marks := Bool → Set (ℝ × ℝ)

def positioned {C R : Type*} (D : Incidence C R) (x : C → ℝ) (y : R → ℝ) : Marks :=
  fun b => range (fun c => (x c, y (D.markRow b c)))

/-- Actual coordinates for the order of the two axes of a grid. -/
def Placed (G : Grid) (M : Marks) : Prop :=
  ∃ x y : G.Slot → ℝ, StrictMono x ∧ StrictMono y ∧ M = positioned (incidence G) x y

theorem ranked_lt {A : Type*} {n : ℕ} {f : A → ℝ} {r : A ≃ Fin n} (hf : Injective f)
    (hr : Refines f r) {a b : A} : r a < r b ↔ f a < f b := by
  refine ⟨?_,hr a b⟩
  intro hab
  rcases lt_trichotomy (f a) (f b) with h | h | h
  · exact h
  · exact (hab.ne (congrArg r (hf h))).elim
  · exact (hab.asymm (hr b a h)).elim

theorem placed_ranked {C R : Type*} (D : Incidence C R) {n : ℕ+} (c : C ≃ Fin n.val) (r : R ≃ Fin n.val)
    {x : C → ℝ} {y : R → ℝ} (hx : Injective x) (hy : Injective y) (rx : Refines x c) (ry : Refines y r) :
    Placed (D.grid c r) (positioned D x y) := by
  refine ⟨x ∘ c.symm,y ∘ r.symm,?_,?_,?_⟩
  · change StrictMono (x ∘ c.symm)
    exact fun i j h => (ranked_lt hx rx).mp (by simpa only [apply_symm_apply] using h)
  · change StrictMono (y ∘ r.symm)
    exact fun i j h => (ranked_lt hy ry).mp (by simpa only [apply_symm_apply] using h)
  · funext b
    let M := D.markRow b
    change range (fun i => (x i,y (M i))) =
      range (fun i : Fin n.val => (x (c.symm i),y (r.symm (((incidence (D.grid c r)).markRow b) i))))
    have value (i : Fin n.val) : r.symm (((incidence (D.grid c r)).markRow b) i) = M (c.symm i) := by
      cases b <;> exact r.symm_apply_apply _
    simp_rw [value]
    exact (c.symm.surjective.range_comp (fun i => (x i,y (M i)))).symm

private theorem range_fst {C R : Type*} (D : Incidence C R) (x : C → ℝ) (y : R → ℝ) (b : Bool) :
    Prod.fst '' positioned D x y b = range x := by
  rw [positioned,← range_comp]; rfl

private theorem range_snd {C R : Type*} (D : Incidence C R) (x : C → ℝ) (y : R → ℝ) (b : Bool) :
    Prod.snd '' positioned D x y b = range y := by
  rw [positioned,← range_comp]
  exact (D.markRow b).surjective.range_comp y

theorem placed_unique {G H : Grid} {M : Marks} (pg : Placed G M) (ph : Placed H M) : G = H := by
  obtain ⟨x,y,hx,hy,rfl⟩ := pg
  obtain ⟨u,v,hu,hv,shape⟩ := ph
  have hcol : range x = range u := by
    rw [← range_fst (incidence G) x y true,shape,range_fst]
  have hrow : range y = range v := by
    rw [← range_snd (incidence G) x y true,shape,range_snd]
  have size : G.size = H.size := by
    have e := ((Equiv.ofInjective x hx.injective).trans (Set.equivOfEq hcol)).trans
      (Equiv.ofInjective u hu.injective).symm
    simpa using Fintype.card_congr e
  cases G with | mk n gx go gsep =>
   cases H with | mk m ux uo usep =>
    change n = m at size
    subst m
    have ex : x = u := (hx.range_inj_of_wellFoundedLT hu).mp hcol
    have ey : y = v := (hy.range_inj_of_wellFoundedLT hv).mp hrow
    subst u v
    have eqColor (b : Bool) (i : Fin n.val) :
        (incidence (Grid.mk n gx go gsep)).markRow b i =
          (incidence (Grid.mk n ux uo usep)).markRow b i := by
      have hit : (x i,y ((incidence (Grid.mk n gx go gsep)).markRow b i)) ∈ positioned (incidence (Grid.mk n gx go gsep)) x y b := ⟨i,rfl⟩
      rw [congrFun shape b] at hit
      obtain ⟨j,he⟩ := hit
      obtain rfl : j = i := hx.injective (congrArg Prod.fst he)
      exact hy.injective (congrArg Prod.snd he).symm
    congr 1
    · exact Equiv.ext (eqColor true)
    · exact Equiv.ext (eqColor false)

def cornerChange (M : Marks) (b : Bool) (p q : ℝ × ℝ) : Marks := fun s =>
  if s = b then insert (q.1,p.2) (insert (p.1,q.2) (M b \ {p})) else insert q (M s)

private theorem option_elim_inj {A : Type*} {f : A → ℝ} (hf : Injective f) {z : ℝ}
    (hz : z ∉ range f) : Injective (fun a : Option A => a.elim z f) := by
  rintro (_ | a) (_ | b) eq
  · rfl
  · exact (hz ⟨b,eq.symm⟩).elim
  · exact (hz ⟨a,eq⟩).elim
  · exact congrArg some (hf eq)

private theorem positioned_split {C R : Type*} [DecidableEq C] (D : Incidence C R) (x : C → ℝ)
    (y : R → ℝ) (hx : Injective x) (a : C) (b : Bool) (q : ℝ × ℝ) :
    positioned (D.split b a) (fun i => i.elim q.1 x) (fun i => i.elim q.2 y) =
      cornerChange (positioned D x y) b (x a,y (D.markRow b a)) q := by
  classical
  funext s
  ext p
  by_cases hsb : s = b
  · subst s
    simp only [positioned,cornerChange,ite_true,Incidence.mark_split,trans_apply,optionCongr_apply,
      mem_range,mem_insert_iff,mem_sdiff,mem_singleton_iff]
    constructor
    · rintro ⟨_ | i,rfl⟩
      · exact .inl (by simp)
      · by_cases e : i = a
        · subst i; exact .inr (.inl (by simp))
        · simp only [swap_apply_of_ne_of_ne (Option.some_ne_none i) (mt Option.some.inj e),
            Option.map_some,Option.elim_some]
          exact .inr (.inr ⟨⟨i,rfl⟩, fun h => e (hx (congrArg Prod.fst h))⟩)
    · rintro (rfl | rfl | ⟨⟨i,rfl⟩,hne⟩)
      · exact ⟨none,by simp⟩
      · exact ⟨some a,by simp⟩
      · have hi : i ≠ a := fun eq => hne (eq ▸ rfl)
        exact ⟨some i,by simp [swap_apply_of_ne_of_ne (Option.some_ne_none i) (mt Option.some.inj hi)]⟩
  · have eq : s = !b := by cases s <;> cases b <;> simp_all
    rw [eq] at hsb ⊢
    simp only [positioned,cornerChange,ite_eq_right hsb,Incidence.mark_split_other,optionCongr_apply,
      mem_range,mem_insert_iff]
    constructor
    · rintro ⟨_ | i,rfl⟩
      · exact .inl rfl
      · exact .inr ⟨i,rfl⟩
    · rintro (rfl | ⟨i,rfl⟩)
      · exact ⟨none,rfl⟩
      · exact ⟨some i,rfl⟩

def strictlyBetween (a x b : ℝ) : Prop := a < x ∧ x < b ∨ b < x ∧ x < a

private theorem between_of_gap {A : Type*} {n : ℕ} {f : A → ℝ} {r : A ≃ Fin n} {u : Fin (n+1)}
    {z : ℝ} (fresh : z ∉ range f) (hf : Injective f)
    (hr : Refines (fun i : Option A => i.elim z f) (insertRank r u))
    {a i : A} (gap : betweenGap (r a).val u.val (r i).val) : strictlyBetween (f a) (f i) z := by
  have order := @ranked_lt _ _ _ _ (option_elim_inj hf fresh) hr
  have lo (t : A) : (r t).val < u.val → f t < z := by
    intro ht
    exact (order (a := some t) (b := none)).mp (by
      change (insertRank r u (some t)).val < (insertRank r u none).val
      simp [insertRank_some_val,insertRank_none,skip,ht])
  have hi (t : A) : u.val ≤ (r t).val → z < f t := by
    intro ht
    exact (order (a := none) (b := some t)).mp (by
      change (insertRank r u none).val < (insertRank r u (some t)).val
      simp [insertRank_some_val,insertRank_none,skip,not_lt.mpr ht,Nat.lt_succ_of_le ht])
  have orig (s t : A) (ht : r s < r t) : f s < f t :=
    (order (a := some s) (b := some t)).mp (Fin.strictMono_succAbove u ht)
  rcases gap with ⟨left,right⟩ | ⟨left,right⟩
  · exact .inl ⟨orig _ _ left,lo i right⟩
  · exact .inr ⟨hi i left,orig _ _ right⟩

/-- Replace a marked corner with the three remaining corners of an empty
rectangle in actual coordinates. Only the two new levels must be fresh. -/
theorem Placed.split {G : Grid} {M : Marks} (pg : Placed G M) (b : Bool) {p q : ℝ × ℝ}
    (mark : p ∈ M b) (newx : q.1 ∉ Prod.fst '' M b) (newy : q.2 ∉ Prod.snd '' M b)
    (clear : ∀ s w, w ∈ M s → strictlyBetween p.1 w.1 q.1 → ¬ strictlyBetween p.2 w.2 q.2) :
    ∃ H, Relation.EqvGen Move G H ∧ Placed H (cornerChange M b p q) := by
  classical
  obtain ⟨x,y,hx,hy,rfl⟩ := pg
  obtain ⟨a,rfl⟩ := mark
  let D := incidence G
  let idr := Equiv.refl G.Slot
  have rx : Refines x idr := fun i j h => hx.lt_iff_lt.mp h
  have ry : Refines y idr := fun i j h => hy.lt_iff_lt.mp h
  obtain ⟨u,cu⟩ := exists_insert_refinement rx q.1
  obtain ⟨v,rv⟩ := exists_insert_refinement ry q.2
  rw [range_fst] at newx
  rw [range_snd] at newy
  let c' := insertRank idr u
  let r' := insertRank idr v
  refine ⟨(D.split b a).grid (n := G.size+1) c' r',
    D.split_empty_rectangle b a idr idr u v ?_,?_⟩
  · intro i s hi hj
    exact clear s _ ⟨i,rfl⟩ (between_of_gap newx hx.injective cu hi)
      (between_of_gap newy hy.injective rv hj)
  · rw [← positioned_split D x y hx.injective a b q]
    exact placed_ranked (n := G.size+1) (D.split b a) c' r' (option_elim_inj hx.injective newx) (option_elim_inj hy.injective newy) cu rv

end Submission.Lib.GridBridgeMovies
