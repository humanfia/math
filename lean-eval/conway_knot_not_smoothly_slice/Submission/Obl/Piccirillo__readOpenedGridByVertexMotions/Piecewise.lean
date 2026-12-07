import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.Strips

namespace Submission.Obl.Piccirillo__readOpenedGridByVertexMotions

open Set
open scoped unitInterval

/-- A finite subdivision of a nontrivial interval. -/
inductive Partition (P : ℝ → ℝ → Prop) : ℝ → ℝ → Prop
  | single {a b} (lt : a < b) (h : P a b) : Partition P a b
  | join {a b c} (left : Partition P a b) (right : Partition P b c) : Partition P a c

theorem Partition.lt {P a b} (h : Partition P a b) : a < b := by
  induction h with
  | single h _ => exact h
  | join _ _ h k => exact h.trans k

theorem Partition.bind {P Q a b} (h : Partition P a b)
    (f : ∀ l r, a ≤ l → r ≤ b → l < r → P l r → Partition Q l r) : Partition Q a b := by
  induction h with
  | single lt hp => exact f _ _ le_rfl le_rfl lt hp
  | join u v ih jh =>
    exact .join (ih fun l r hl hr => f l r hl (hr.trans v.lt.le))
      (jh fun l r hl hr => f l r (u.lt.le.trans hl) hr)

def IntervalLocal (P : ℝ → ℝ → Prop) := ∀ {a b l r}, P a b → a ≤ l → r ≤ b → P l r

def Splittable (P : ℝ → ℝ → Prop) := ∀ a b, a < b → Partition P a b

theorem Splittable.and {P Q} (hp : Splittable P) (hq : Splittable Q) (res : IntervalLocal P) :
    Splittable (fun a b => P a b ∧ Q a b) := fun a b hab =>
  (hp a b hab).bind fun l r _ _ hlr p =>
    (hq l r hlr).bind fun _ _ h k lt q => .single lt ⟨res p h k,q⟩

theorem Splittable.all {α : Type*} [Finite α] {P : α → ℝ → ℝ → Prop}
    (h : ∀ i, Splittable (P i)) (res : ∀ i, IntervalLocal (P i)) :
    Splittable (fun a b => ∀ i, P i a b) := by
  classical
  let := Fintype.ofFinite α
  have go (s : Finset α) : Splittable (fun a b => ∀ i ∈ s, P i a b) := by
    induction s using Finset.induction with
    | empty => exact fun _ _ lt => .single lt (by simp)
    | insert i s _ ih =>
      simpa only [Finset.forall_mem_insert] using (h i).and ih (res i)
  simpa using go Finset.univ

def LinearOn (f : ℝ → ℝ) (a b : ℝ) : Prop := ∃ m q, ∀ x ∈ Icc a b, f x = m*x + q

def PL (f : ℝ → ℝ) := Splittable (LinearOn f)

theorem LinearOn.localize (f) : IntervalLocal (LinearOn f) := by
  rintro _ _ _ _ ⟨m,q,h⟩ l r
  exact ⟨m,q,fun x hx => h x ⟨l.trans hx.1,hx.2.trans r⟩⟩

theorem LinearOn.at_blend {f a b} (h : LinearOn f a b) (le : a ≤ b) (u : I) :
    f (blend a b u) = blend (f a) (f b) u := by
  obtain ⟨m,q,h⟩ := h
  have hm : blend a b u ∈ Icc a b :=
    ⟨by simpa using blend_mono (le_refl a) le u.2, by simpa using blend_mono le (le_refl b) u.2⟩
  rw [h _ hm,h _ ⟨le_rfl,le⟩,h _ ⟨le,le_rfl⟩]
  unfold Piccirillo__readOpenedGridByVertexMotions.blend
  ring

namespace PL

theorem affine (m q : ℝ) : PL (fun s => m*s+q) := fun _ _ lt =>
  .single lt ⟨m,q,fun _ _ => rfl⟩

theorem const (q : ℝ) : PL (fun _ => q) := by simpa using affine 0 q
theorem id : PL (fun s => s) := by simpa using affine 1 0

theorem add {f g} (h : PL f) (k : PL g) : PL fun s => f s + g s :=
  fun l r lr => (h.and k (LinearOn.localize f) l r lr).bind
    fun _ _ _ _ lt ⟨⟨m,b,hm⟩,n,c,hn⟩ => .single lt ⟨m+n,b+c,fun s hs => by
      dsimp only; rw [hm s hs, hn s hs]; ring⟩

theorem scale {f} (h : PL f) (c : ℝ) : PL fun s => c * f s := fun l r lr =>
  (h l r lr).bind fun _ _ _ _ lt ⟨m,q,h⟩ => .single lt ⟨c*m,c*q,fun s hs => by dsimp only; rw [h s hs]; ring⟩

theorem interpolate {f g} (h : PL f) (k : PL g) (t : ℝ) : PL fun s => blend (f s) (g s) t :=
  (h.scale (1-t)).add (k.scale t)

theorem congrOn {f g a b} (h : Partition (LinearOn f) a b) (he : EqOn g f (Icc a b)) :
    Partition (LinearOn g) a b := h.bind fun _ _ lo hi lt ⟨m,q,k⟩ =>
  .single lt ⟨m,q,fun s hs => (he ⟨lo.trans hs.1,hs.2.trans hi⟩).trans (k _ hs)⟩

theorem glue {f g} (h : PL f) (k : PL g) (c : ℝ) (eq : f c = g c) :
    PL fun s => if s < c then f s else g s := by
  intro a b ab
  have left (l r : ℝ) (lt : l < r) (le : r ≤ c) :
      Partition (LinearOn (fun s => if s < c then f s else g s)) l r :=
    congrOn (h l r lt) fun s hs => by
      rcases (hs.2.trans le).lt_or_eq with hh|rfl <;> simp [*, eq]
  have right (l r : ℝ) (lt : l < r) (le : c ≤ l) :
      Partition (LinearOn (fun s => if s < c then f s else g s)) l r :=
    congrOn (k l r lt) fun _ hs => if_neg (not_lt.mpr (le.trans hs.1))
  by_cases hb : b ≤ c
  · exact left a b ab hb
  by_cases ha : c ≤ a
  · exact right a b ab ha
  exact .join (left a c (lt_of_not_ge ha) le_rfl) (right c b (lt_of_not_ge hb) le_rfl)

private theorem pull {f : ℝ → ℝ} {a b m q : ℝ} (hm : m ≠ 0)
    (p : Partition (LinearOn f) a b) :
    ∀ l r, l < r → (m*l+q = a ∧ m*r+q = b ∨ m*l+q = b ∧ m*r+q = a) →
      Partition (LinearOn (fun x => f (m*x+q))) l r := by
  induction p with
  | single lt h =>
    rintro l r lr e
    obtain ⟨n,c,k⟩ := h
    refine .single lr ⟨n*m,n*q+c,fun x hx => ?_⟩
    dsimp only
    rw [k (m*x+q) (by
      rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · have pos : 0 < m := pos_of_mul_pos_left (by linarith only [lt] : 0 < m*(r-l)) (sub_nonneg.mpr lr.le)
        exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hx.1 pos.le],by nlinarith [mul_le_mul_of_nonneg_left hx.2 pos.le]⟩
      · have neg : m ≤ 0 := by by_contra! pos; nlinarith [mul_pos pos (sub_pos.mpr lr)]
        exact ⟨by nlinarith [mul_le_mul_of_nonpos_left hx.2 neg],by nlinarith [mul_le_mul_of_nonpos_left hx.1 neg]⟩)]
    ring
  | @join a b c u v ih jh =>
    intro l r lr e
    let z := (b-q)/m
    have hz : m*z+q = b := by dsimp [z]; field_simp; ring
    have ab := u.lt
    have bc := v.lt
    rcases e with ⟨el,er⟩|⟨el,er⟩
    · have hp : 0 < m := by by_contra! h; nlinarith [mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr lr.le)]
      exact .join (ih l z (by nlinarith) (Or.inl ⟨el,hz⟩))
        (jh z r (by nlinarith) (Or.inl ⟨hz,er⟩))
    · have hn : m < 0 := by by_contra! h; nlinarith [mul_nonneg h (sub_nonneg.mpr lr.le)]
      exact .join (jh l z (by nlinarith) (Or.inr ⟨el,hz⟩))
        (ih z r (by nlinarith) (Or.inr ⟨hz,er⟩))

theorem compAffine {f} (h : PL f) (m q : ℝ) : PL fun s => f (m*s+q) := by
  intro l r lr
  rcases lt_trichotomy m 0 with hm|rfl|hm
  · exact pull hm.ne (h _ _ (add_lt_add_left (mul_lt_mul_of_neg_left lr hm) q)) l r lr
      (Or.inr ⟨rfl,rfl⟩)
  · simpa using const (f q) l r lr
  · exact pull hm.ne' (h _ _ (add_lt_add_left (mul_lt_mul_of_pos_left lr hm) q)) l r lr
      (Or.inl ⟨rfl,rfl⟩)

theorem comp {f g} (hf : PL f) (hg : PL g) : PL fun s => f (g s) := fun l r lr =>
  (hg l r lr).bind fun a b _ _ lt ⟨m,q,k⟩ =>
    congrOn (hf.compAffine m q a b lt) fun s hs => congrArg f (k _ hs)

theorem sub {f g} (hf : PL f) (hg : PL g) : PL fun s => f s - g s := by
  simpa [sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem minZero {f} (hf : PL f) : PL fun s => min 0 (f s) := by
  have h := glue id (const 0) 0 rfl
  convert h.comp hf using 1
  funext s
  split_ifs with h <;> simp_all [min_def]

theorem min {f g} (hf : PL f) (hg : PL g) : PL fun s => Min.min (f s) (g s) := by
  convert hf.add ((hg.sub hf).minZero) using 1
  funext s
  simp only [min_def]
  split_ifs <;> linarith

theorem max {f g} (hf : PL f) (hg : PL g) : PL fun s => Max.max (f s) (g s) := by
  convert (hf.add hg).sub (hf.min hg) using 1
  funext s
  simp only [min_def,max_def]
  split_ifs <;> linarith

theorem continuous {f} (h : PL f) : Continuous f := by
  have hc {a b : ℝ} (p : Partition (LinearOn f) a b) : ContinuousOn f (Icc a b) := by
    induction p with
    | single lt ha =>
      obtain ⟨m,q,k⟩ := ha
      exact (show Continuous (fun s : ℝ => m*s+q) by fun_prop).continuousOn.congr k
    | join u v ih jh =>
      rw [← Icc_union_Icc_eq_Icc u.lt.le v.lt.le]
      exact ih.union_of_isClosed jh isClosed_Icc isClosed_Icc
  apply continuous_iff_continuousAt.mpr
  intro s
  exact (hc (h (s-1) (s+1) (by linarith))).continuousAt (Icc_mem_nhds (by linarith) (by linarith))

end PL

end Submission.Obl.Piccirillo__readOpenedGridByVertexMotions
