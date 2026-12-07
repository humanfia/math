import Submission.Lib.GridBridgeMovies.BandMovie

namespace Submission.Lib.GridBridgeMovies.Bands

open Set Filter Function Topology
open Submission.Lib.GridMoveCalculus Submission.Lib.RectangularDiagrams

abbrev Point := ℝ × ℝ

def separatedPair (a b c d : Point) : Prop :=
  agree a.1 b.1 c.1 d.1 ∨ agree a.2 b.2 c.2 d.2

theorem separatedPair_refl {a b : Point} (h : a ≠ b) : separatedPair a b a b := by
  rcases lt_trichotomy a.1 b.1 with h₁ | h₁ | h₁
  · exact .inl (.inl ⟨h₁,h₁⟩)
  · rcases lt_or_gt_of_ne (fun e => h (Prod.ext h₁ e)) with h₂ | h₂
    · exact .inr (.inl ⟨h₂,h₂⟩)
    · exact .inr (.inr ⟨h₂,h₂⟩)
  · exact .inl (.inr ⟨h₁,h₁⟩)

theorem separatedPair_swap {a b c d : Point} (h : separatedPair a b c d) : separatedPair c d a b := by
  unfold separatedPair agree at *
  tauto

private theorem eventually_agree {Z : Type*} [TopologicalSpace Z] {f g v w : Z → ℝ}
    {z : Z} (cf : ContinuousAt f z) (cg : ContinuousAt g z)
    (cv : ContinuousAt v z) (cw : ContinuousAt w z) (h : agree (f z) (g z) (v z) (w z)) :
    ∀ᶠ u in 𝓝 z, agree (f u) (g u) (v u) (w u) := by
  rcases h with ⟨h,h'⟩ | ⟨h,h'⟩
  · exact ((cf.eventually_lt cg h).and (cv.eventually_lt cw h')).mono fun _ he => .inl he
  · exact ((cg.eventually_lt cf h).and (cw.eventually_lt cv h')).mono fun _ he => .inr he

private theorem eventually_separated {Z : Type*} [TopologicalSpace Z] {f g v w : Z → Point}
    {z : Z} (cf : ContinuousAt f z) (cg : ContinuousAt g z)
    (cv : ContinuousAt v z) (cw : ContinuousAt w z) (h : separatedPair (f z) (g z) (v z) (w z)) :
    ∀ᶠ u in 𝓝 z, separatedPair (f u) (g u) (v u) (w u) := by
  rcases h with h | h
  · exact (eventually_agree cf.fst cg.fst cv.fst cw.fst h).mono fun _ => Or.inl
  · exact (eventually_agree cf.snd cg.snd cv.snd cw.snd h).mono fun _ => Or.inr

/-- A strict test holding near each point of a compact fiber holds uniformly
over that fiber on a neighborhood of its base point. -/
private theorem compact_eventually {T Z : Type*} [TopologicalSpace T] [TopologicalSpace Z]
    [CompactSpace T] {z : Z} {P : T × Z → Prop} (h : ∀ t : T, ∀ᶠ q in 𝓝 (t,z), P q) :
    ∀ᶠ w in 𝓝 z, ∀ t, P (t,w) := by
  let U := interior {q | P q}
  have hU : IsOpen U := isOpen_interior
  let B := Prod.snd '' Uᶜ
  have hB : IsClosed B := isClosedMap_snd_of_compactSpace _ hU.isClosed_compl
  have hz : z ∈ Bᶜ := by
    rintro ⟨⟨t,w⟩,ht,rfl⟩
    exact ht (mem_interior_iff_mem_nhds.mpr (h t))
  filter_upwards [hB.isOpen_compl.mem_nhds hz] with w hw
  intro t
  apply interior_subset (s := {q | P q})
  by_contra hn
  exact hw ⟨(t,w),hn,rfl⟩

variable {C R T : Type*} [TopologicalSpace T] (D : Incidence C R)
abbrev Tracks (T C : Type*) := T → ℝ → Track C → Point

/-- The two ends of each lower cap lie on its column and the two ends of
each upper cap lie on its row. Throughout the open height interval the
strands are configurations of distinct points. -/
structure Bridge (p : Tracks T C) : Prop where
  cont : ∀ m, Continuous (fun q : T × ℝ => p q.1 q.2 m)
  regular : ∀ t z, z ∈ Ioo (0:ℝ) 1 → Injective (p t z)
  lower : ∀ t (m : Track C), (p t 0 (m.1,true)).1 = (p t 0 m).1
  upper : ∀ t (m : Track C), (p t 1 (topTrack D (D.markRow m.2 m.1) true)).2 = (p t 1 m).2
  lowerCaps : ∀ t c d, c ≠ d → (p t 0 (c,true)).1 = (p t 0 (d,true)).1 →
    apartCaps (fun s => (p t 0 (c,s)).2) (fun s => (p t 0 (d,s)).2)
  upperCaps : ∀ t r v, r ≠ v → (p t 1 (topTrack D r true)).2 = (p t 1 (topTrack D v true)).2 →
    apartCaps (fun s => (p t 1 (topTrack D r s)).1) (fun s => (p t 1 (topTrack D v s)).1)

variable {p : Tracks T C} [CompactSpace T] [Finite C] [Finite R]

private def good (p : Tracks T C) (u v : ℝ) : Prop :=
  ∀ (t : T) m n, m ≠ n → separatedPair (p t u m) (p t u n) (p t v m) (p t v n)

omit [Finite R] in
private theorem Bridge.near_regular (h : Bridge D p) {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ w in 𝓝 z, good p z w := by
  apply compact_eventually (P := fun q : T × ℝ => ∀ m n, m ≠ n →
    separatedPair (p q.1 z m) (p q.1 z n) (p q.1 q.2 m) (p q.1 q.2 n))
  intro t
  apply eventually_all.mpr
  intro m
  apply eventually_all.mpr
  intro n
  by_cases ne : m = n
  · exact .of_forall fun _ h => (h ne).elim
  · let g (m : Track C) (q : T × ℝ) := p q.1 z m
    have cg (m) : Continuous (g m) := (h.cont m).comp (continuous_fst.prodMk continuous_const)
    have ev := eventually_separated (z := (t,z)) (cg m).continuousAt (cg n).continuousAt
      (h.cont m).continuousAt (h.cont n).continuousAt
      (separatedPair_refl ((h.regular t z hz).ne ne))
    exact ev.mono fun _ hw _ => hw

omit [Finite R] in
private theorem height_chain (h : Bridge D p) {a b : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    ∃ (k : ℕ) (z : Fin (k+1) → ℝ), z 0 = a ∧ z (Fin.last k) = b ∧
      (∀ j, z j ∈ Ioo (0:ℝ) 1) ∧ ∀ j : Fin k, good p (z j.castSucc) (z j.succ) := by
  let H := Ioo (0:ℝ) 1
  let r (x y : H) := good p x.val y.val
  let : Std.Symm r := ⟨fun _ _ e t m n ne => separatedPair_swap (e t m n ne)⟩
  let val : H → Quot r := Quot.mk r
  have hloc : IsLocallyConstant val := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    filter_upwards [continuous_subtype_val.continuousAt.eventually (h.near_regular D x.property)] with y hy
    exact (Quot.sound (r := r) hy).symm
  let : PreconnectedSpace H := Subtype.preconnectedSpace isPreconnected_Ioo
  have walk := Quot.eqvGen_exact (hloc.apply_eq_of_preconnectedSpace ⟨a,ha⟩ ⟨b,hb⟩)
  rw [Relation.EqvGen.eqvGen_eq_reflTransGen] at walk
  generalize hsrc : (⟨a,ha⟩ : H) = A at walk
  generalize hdst : (⟨b,hb⟩ : H) = B at walk
  suffices ∃ k, ∃ f : Fin (k+1) → H, f 0 = A ∧ f (Fin.last k) = B ∧
        ∀ i : Fin k, r (f i.castSucc) (f i.succ) by
    obtain ⟨k,f,e,g,hf⟩ := this
    exact ⟨k,fun i => f i,congrArg Subtype.val (e.trans hsrc.symm),congrArg Subtype.val (g.trans hdst.symm),
      fun i => (f i).property,hf⟩
  clear hsrc hdst
  induction walk with
  | refl => exact ⟨0,fun _ => A,rfl,rfl,Fin.elim0⟩
  | @tail v w _ step ih =>
    obtain ⟨k,f,e,g,hf⟩ := ih
    refine ⟨k+1,Fin.snoc f w,?_,by simp,?_⟩
    · simpa only [Fin.snoc_apply_zero] using e
    · intro i
      induction i using Fin.lastCases with
      | last => simpa only [Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last,g] using step
      | cast i => simpa only [Fin.snoc_castSucc,← Fin.castSucc_succ] using hf i

private def capGood {A : Type*} (f : Tracks T A) (u w : ℝ) : Prop :=
  ∀ t a b, a ≠ b →
    ((f t u (a,true)).1 = (f t u (b,true)).1 →
      apartCaps (fun s => (f t w (a,s)).2) (fun s => (f t w (b,s)).2)) ∧
    ∀ s l, separatedPair (f t u (a,s)) (f t u (b,l)) (f t w (a,s)) (f t w (b,l))

private theorem near_cap {A : Type*} [Finite A] (f : Tracks T A) (u : ℝ)
    (cont : ∀ m, Continuous (fun q : T × ℝ => f q.1 q.2 m))
    (proj : ∀ t (a : A) s, (f t u (a,true)).1 = (f t u (a,s)).1)
    (caps : ∀ t a b, a ≠ b → (f t u (a,true)).1 = (f t u (b,true)).1 →
      apartCaps (fun s => (f t u (a,s)).2) (fun s => (f t u (b,s)).2)) :
    ∀ᶠ w in 𝓝 u, capGood f u w := by
  apply compact_eventually (P := fun q : T × ℝ => ∀ a b, a ≠ b →
    ((f q.1 u (a,true)).1 = (f q.1 u (b,true)).1 →
      apartCaps (fun s => (f q.1 q.2 (a,s)).2) (fun s => (f q.1 q.2 (b,s)).2)) ∧
    ∀ s l, separatedPair (f q.1 u (a,s)) (f q.1 u (b,l))
      (f q.1 q.2 (a,s)) (f q.1 q.2 (b,l)))
  intro t
  apply eventually_all.mpr
  intro a
  apply eventually_all.mpr
  intro b
  by_cases ne : a = b
  · exact .of_forall fun _ h => (h ne).elim
  let F (m : Track A) (q : T × ℝ) := f q.1 u m
  have cf (m) : Continuous (F m) := (cont m).comp (continuous_fst.prodMk continuous_const)
  have cpoint (s l : Bool) : f t u (a,s) ≠ f t u (b,l) := by
    intro eq
    have xeq := (proj t a s).trans ((congrArg Prod.fst eq).trans (proj t b l).symm)
    rcases caps t a b ne xeq with h | h
    · exact (h s l).ne (congrArg Prod.snd eq)
    · exact (h l s).ne (congrArg Prod.snd eq).symm
  have stable : ∀ᶠ q in 𝓝 (t,u), ∀ s l, separatedPair (F (a,s) q) (F (b,l) q)
      (f q.1 q.2 (a,s)) (f q.1 q.2 (b,l)) := by
    apply eventually_all.mpr
    intro s
    apply eventually_all.mpr
    intro l
    exact eventually_separated (cf _).continuousAt (cf _).continuousAt
      (cont _).continuousAt (cont _).continuousAt (separatedPair_refl (cpoint s l))
  suffices ev : ∀ᶠ q in 𝓝 (t,u), (F (a,true) q).1 = (F (b,true) q).1 →
      apartCaps (fun s => (f q.1 q.2 (a,s)).2) (fun s => (f q.1 q.2 (b,s)).2) from
    (ev.and stable).mono fun _ e _ => e
  by_cases tie : (F (a,true) (t,u)).1 = (F (b,true) (t,u)).1
  · have persist (a b : A) (lt : ∀ s l, (f t u (a,s)).2 < (f t u (b,l)).2) :
        ∀ᶠ q in 𝓝 (t,u), ∀ s l, (f q.1 q.2 (a,s)).2 < (f q.1 q.2 (b,l)).2 := by
      apply eventually_all.mpr
      intro s
      apply eventually_all.mpr
      intro l
      exact (cont (a,s)).continuousAt.snd.eventually_lt (cont (b,l)).continuousAt.snd (lt s l)
    rcases caps t a b ne tie with lt | lt
    · exact (persist a b lt).mono fun _ e _ => .inl e
    · exact (persist b a lt).mono fun _ e _ => .inr e
  · have hz : ∀ᶠ q in 𝓝 (t,u), (F (a,true) q).1 ≠ (F (b,true) q).1 := (isClosed_eq (cf (a,true)).fst (cf (b,true)).fst).isOpen_compl.mem_nhds tie
    exact hz.mono fun _ hn he => (hn he).elim

private def topView (p : Tracks T C) : Tracks T R := fun t z m => (p t z (topTrack D m.1 m.2)).swap

omit [Finite R] in
private theorem Bridge.near_lower (h : Bridge D p) :
    ∀ᶠ w in 𝓝 (0:ℝ), capGood p 0 w :=
  near_cap p 0 h.cont (fun t a s => h.lower t (a,s)) h.lowerCaps

omit [Finite C] in
private theorem Bridge.near_upper (h : Bridge D p) :
    ∀ᶠ w in 𝓝 (1:ℝ), capGood (topView D p) 1 w := by
  apply near_cap _ _ (fun m => continuous_swap.comp (h.cont (topTrack D m.1 m.2))) _ h.upperCaps
  intro t r s
  simpa only [topView,Prod.fst_swap,topTrack,Equiv.apply_symm_apply] using h.upper t (topTrack D r s)


def sampleX {k : ℕ} (p : Tracks T C) (z : Fin k → ℝ) (t : T) : Values C k :=
  Fin.cons (fun m => (p t 0 m).1) (fun j m => (p t (z j) m).1)

def sampleY {k : ℕ} (p : Tracks T C) (z : Fin k → ℝ) (t : T) : Values C k :=
  Fin.snoc (fun j m => (p t (z j) m).2) (fun m => (p t 1 m).2)

private theorem agree_ne_left {a b c d : ℝ} (h : agree a b c d) : a ≠ b :=
  h.elim (fun e => e.1.ne) (fun e => e.1.ne')

private theorem agree_ne_right {a b c d : ℝ} (h : agree a b c d) : c ≠ d :=
  h.elim (fun e => e.2.ne) (fun e => e.2.ne')

private theorem agree_flip {a b c d : ℝ} (h : agree a b c d) : agree c d a b := by
  unfold agree at *
  tauto

omit [Finite C] [Finite R] in
private theorem view_of_track (m : Track C) :
    topTrack D (D.markRow m.2 m.1) m.2 = m := by simp [topTrack]

omit [CompactSpace T] [Finite C] [Finite R] in
private theorem regular_samples (h : Bridge D p) {N : ℕ} (z : Fin (N+1) → ℝ)
    (bot : capGood p 0 (z 0)) (top : capGood (topView D p) 1 (z (Fin.last N)))
    (chain : ∀ j : Fin N, good p (z j.castSucc) (z j.succ))
    (t : T) : Regular D (sampleX p z t) (sampleY p z t) where
  bottom m := by simpa only [sampleX,Fin.cons_zero] using h.lower t m
  top m := by simpa only [sampleY,Fin.snoc_last] using h.upper t m
  lowerCaps c d ne he := by
    apply (bot t c d ne).1 at he
    simpa only [sampleY,Fin.snoc_apply_zero] using he
  upperCaps r s ne he := by
    simp only [sampleY,Fin.snoc_last] at he
    have test := (top t r s ne).1 he
    simpa only [sampleX,← Fin.succ_last,Fin.cons_succ,topView,Prod.snd_swap] using test
  colTie j m n ne he := by
    simp only [sampleX,Fin.cons_succ] at he
    simp only [sampleY,Fin.snoc_castSucc]
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.succ_last,rowAt_last,rowAt_last,Fin.snoc_last]
      by_cases hr : D.markRow m.2 m.1 = D.markRow n.2 n.1
      · exact .inl (congrArg Sum.inl hr)
      · have test := (top t _ _ hr).2 m.2 n.2
        simp only [topView,view_of_track] at test
        exact .inr (agree_flip (test.resolve_right fun bad => agree_ne_right bad he))
    | cast j =>
      right
      rw [← Fin.castSucc_succ,Fin.snoc_castSucc]
      exact (chain j t m n ne).resolve_left fun bad => agree_ne_left bad he
  rowTie j m n ne he := by
    simp only [sampleY,Fin.snoc_castSucc] at he
    simp only [sampleX,Fin.cons_succ]
    induction j using Fin.cases with
    | zero =>
      simp only [Fin.castSucc_zero,colAt_zero,Fin.cons_zero]
      by_cases hc : m.1 = n.1
      · exact .inl (congrArg Sum.inl hc)
      · have test := (bot t _ _ hc).2 m.2 n.2
        exact .inr (test.resolve_right fun bad => agree_ne_right bad he)
    | succ j =>
      right
      rw [Fin.castSucc_succ,Fin.cons_succ]
      exact (chain j t m n ne).resolve_right fun bad => agree_ne_right bad he

/-- One finite collection of sample heights works throughout a compact
family, even when the order of projected coordinates has simultaneous ties. -/
theorem Bridge.sampling (h : Bridge D p) :
    ∃ (N : ℕ) (z : Fin (N+1) → ℝ), (∀ j, z j ∈ Ioo (0:ℝ) 1) ∧
      ∀ t, Regular D (sampleX p z t) (sampleY p z t) := by
  have cl0 : (0:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl,zero_le_one⟩
  have cl1 : (1:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact ⟨zero_le_one,le_rfl⟩
  obtain ⟨a,bot,ha⟩ := (mem_closure_iff_nhds.mp cl0) _ (h.near_lower D)
  obtain ⟨b,top,hb⟩ := (mem_closure_iff_nhds.mp cl1) _ (h.near_upper D)
  obtain ⟨N,z,za,zb,bdd,chain⟩ := height_chain D h ha hb
  exact ⟨N,z,bdd,regular_samples D h z (za ▸ bot) (zb ▸ top) chain⟩


end Submission.Lib.GridBridgeMovies.Bands
