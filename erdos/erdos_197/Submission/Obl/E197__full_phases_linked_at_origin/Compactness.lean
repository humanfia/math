import Submission.Obl.E197__full_phases_linked_at_origin.Geometry

namespace Submission.Obl.E197__full_phases_linked_at_origin
open Filter Set
open scoped Topology
noncomputable section

namespace Diagram

variable {R : Type} {D : Diagram R}

/-- A pair of clear bands cannot extend far below a pure interval. At the
last site of the opposite section before the interval, reflect the interval
at zero and reflect its half back at a small positive disagreeing anchor. -/
theorem no_wide_clear {i r s u v a b} (hclosed : IsClosed (D.sites (!i)))
    (hanchor : ∀ ε : ℝ, 0 < ε → ∃ c ∈ D.bad (!i) s, 0 < c ∧ c < ε)
    (ha : 0 < a) (hab : a < b) (hu : 6*u < b) (hv : b ≤ v)
    (hp : D.Pure i a b) (h₁ : D.Clear i r u v) (h₂ : D.Clear (!i) s u v) : False := by
  have hba := D.pure_le_double ha hab hp
  have hb : 0 < b/3 := by linarith
  have hex : (Icc (b/3) a ∩ D.sites (!i)).Nonempty := by
    by_contra hn
    have hband : D.Pure i (b/3) b := by
      apply disjoint_left.mpr
      intro x hx hs
      rcases le_or_gt x a with h | h
      · exact hn ⟨x,⟨hx.1.le,h⟩,hs⟩
      · exact disjoint_left.mp hp ⟨h,hx.2⟩ hs
    linarith [D.pure_le_double hb (by linarith) hband]
  obtain ⟨z,hz,hmax⟩ := (isCompact_Icc.inter_right hclosed).exists_isMaxOn hex continuous_id.continuousOn
  have hzb : z < b := hz.1.2.trans_lt hab
  have hzu : u < z/2 := by linarith [hz.1.1]
  have hpos : 0 < z := hb.trans_le hz.1.1
  have hpz : D.Pure i z b := by
    apply disjoint_left.mpr
    intro x hx hs
    rcases le_or_gt x a with h | h
    · exact hx.1.not_ge (hmax (show x ∈ Icc (b/3) a ∩ D.sites (!i)
        from ⟨⟨hz.1.1.trans hx.1.le,h⟩,hs⟩))
    · exact disjoint_left.mp hp ⟨h,hx.2⟩ hs
  have half : D.Pure (!i) (z/2) (b/2) := by
    apply D.reflected_pure hpos.le hpz (D.clear_sub h₁ (by linarith) hv) (D.origin i r) h₁
    · exact Ioo_subset_Ioo hzu.le (by linarith)
    · intro x hx
      exact Or.inr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨c,hc,hc₀,hc₁⟩ := hanchor (b-z) (sub_pos.mpr hzb)
  have hz' : z ∉ D.bad (!i) s := disjoint_left.mp h₂ ⟨by linarith, hzb.trans_le hv⟩
  exact (D.exclude (!i) s _ _ (by positivity) half (D.clear_sub h₂ hzu.le (by linarith))
    c hc z hz.2 hz').1 ⟨by linarith, by linarith⟩

end Diagram

/-- The local upper limit of closed supports. With an ultrafilter, finitely
many open neighbourhoods of limit sites can be hit in the same row. -/
def limitSet (F : Ultrafilter ℕ) (S : ℕ → Set ℝ) : Set ℝ :=
  {x | ∀ U ∈ 𝓝 x, ∃ᶠ n in F, (U ∩ S n).Nonempty}

namespace limitSet
variable {F : Ultrafilter ℕ} {S : ℕ → Set ℝ}

theorem missing {x : ℝ} (hx : x ∉ limitSet F S) :
    ∃ U ∈ 𝓝 x, ∀ᶠ n in F, Disjoint U (S n) := by
  change ¬ ∀ U ∈ 𝓝 x, ∃ᶠ n in F, (U ∩ S n).Nonempty at hx
  push Not at hx
  obtain ⟨U,hU,h⟩ := hx
  refine ⟨U,hU,?_⟩
  filter_upwards [h] with n hn
  exact disjoint_iff_inter_eq_empty.mpr hn

theorem closed (F : Ultrafilter ℕ) (S : ℕ → Set ℝ) : IsClosed (limitSet F S) := by
  apply isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)
  intro x hx
  obtain ⟨U,hU,he⟩ := missing hx
  filter_upwards [interior_mem_nhds.mpr hU] with y hy hym
  exact (hym U (mem_interior_iff_mem_nhds.mp hy))
    (he.mono fun _ hh ↦ fun ⟨w,hw,hs⟩ ↦ disjoint_left.mp hh hw hs)

theorem compact_disjoint {K : Set ℝ} (hc : IsCompact K) (hd : Disjoint K (limitSet F S)) :
    ∀ᶠ n in F, Disjoint K (S n) := by
  choose U hU he using fun (x : ℝ) (hx : x ∈ K) ↦ missing (disjoint_left.mp hd hx)
  obtain ⟨t,ht⟩ := hc.elim_nhds_subcover' U hU
  filter_upwards [(eventually_all_finset t).mpr (fun x _ ↦ he x.1 x.2)] with n hn
  apply disjoint_left.mpr
  intro x hx hs
  obtain ⟨y,hyt,hy⟩ := mem_iUnion₂.mp (ht hx)
  exact disjoint_left.mp (hn y hyt) hy hs

theorem subinterval {a b l u : ℝ} (h : Disjoint (Ioo a b) (limitSet F S))
    (hal : a < l) (hub : u < b) :
    ∀ᶠ n in F, Disjoint (Ioo l u) (S n) := by
  exact (compact_disjoint isCompact_Icc (h.mono_left (Icc_subset_Ioo hal hub))).mono
    fun n hn ↦ hn.mono_left Ioo_subset_Icc_self

theorem disjoint_open {U : Set ℝ} (hU : IsOpen U) (he : ∀ᶠ n in F, Disjoint U (S n)) :
    Disjoint U (limitSet F S) := by
  apply disjoint_left.mpr
  intro x hx hm
  exact (hm U (hU.mem_nhds hx))
    (he.mono fun _ h ↦ fun ⟨y,hy,hs⟩ ↦ disjoint_left.mp h hy hs)

end limitSet

namespace Diagram
variable {R : Type} [Nonempty R] (F : Ultrafilter ℕ) (d : ℕ → Diagram R)

private abbrev Lsites (i : Bool) := limitSet F (fun n ↦ (d n).sites i)
private abbrev Lbad (i : Bool) (r : ℕ → R) := limitSet F (fun n ↦ (d n).bad i (r n))

/-- On every compact subinterval the rows eventually have a common rank.
Those values agree with the rank chosen on a fixed inner band. -/
private theorem limit_rank
    (hsep : ∀ n i r s, r ≠ s → (d n).sites i ⊆ (d n).bad i r ∪ (d n).bad i s)
    (i : Bool) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : Disjoint (Ioo a b) (Lsites F d (!i))) :
    ∃ r, Disjoint (Ioo a b) (Lbad F d i r) := by
  let c := (2*a+b)/3
  let e := (a+2*b)/3
  have hac : a < c := by dsimp [c]; linarith
  have hce : c < e := by dsimp [c,e]; linarith
  have heb : e < b := by dsimp [e]; linarith
  classical
  let r := fun n ↦ if h : (d n).Pure i c e then
    ((d n).rank i c e (ha.trans hac) hce h).choose else Classical.ofNonempty
  refine ⟨r, disjoint_left.mpr ?_⟩
  intro x hx hxBad
  obtain ⟨l,hal,hl⟩ := exists_between (lt_min hx.1 hac)
  obtain ⟨u,hu,hub⟩ := exists_between (max_lt hx.2 heb)
  have hsub := Ioo_subset_Ioo (hl.trans_le (min_le_right ..)).le ((le_max_right ..).trans_lt hu).le
  have hx' : x ∈ Ioo l u := ⟨hl.trans_le (min_le_left ..),(le_max_left ..).trans_lt hu⟩
  apply disjoint_left.mp (limitSet.disjoint_open isOpen_Ioo (S := fun n ↦ (d n).bad i (r n)) ?_) hx' hxBad
  filter_upwards [limitSet.subinterval hp hal hub] with n hn
  have hn' : (d n).Pure i c e := hn.mono_left hsub
  obtain ⟨s,hs⟩ := (d n).rank i l u (ha.trans hal) (hx'.1.trans hx'.2) hn
  have hr : (d n).Clear i (r n) c e := by
    dsimp only [r]
    rw [dite_eq_left hn']
    exact ((d n).rank i c e (ha.trans hac) hce hn').choose_spec
  suffices h : r n = s by rwa [h]
  by_contra h
  obtain ⟨y,hy⟩ := nonempty_Ioo.mpr hce
  have hmem := (d n).cover i y ((ha.trans hac).trans hy.1) (disjoint_left.mp hn' hy)
  exact (hsep n i _ _ h hmem).elim (disjoint_left.mp hr hy) (disjoint_left.mp hs (hsub hy))

omit [Nonempty R] in
/-- Transport a forbidden reflection through the limit by testing both of
its input sites in small neighbourhoods. -/
private theorem limit_exclude (i : Bool) (r : ℕ → R) {a b c x : ℝ} (ha : 0 ≤ a)
    (hp : Disjoint (Ioo a b) (Lsites F d (!i))) (hr : Disjoint (Ioo a b) (Lbad F d i r))
    (hc : c ∈ Lbad F d i r) (hx : x ∈ Lsites F d i) (hn : x ∉ Lbad F d i r)
    (f : ℝ × ℝ → ℝ) (hf : Continuous f)
    (test : ∀ (n : ℕ) a b, 0 ≤ a → (d n).Pure i a b → (d n).Clear i (r n) a b →
      ∀ c ∈ (d n).bad i (r n), ∀ x ∈ (d n).sites i, x ∉ (d n).bad i (r n) → f (c,x) ∉ Ioo a b) :
    f (c,x) ∉ Ioo a b := by
  intro hm
  obtain ⟨l,hal,hl⟩ := exists_between hm.1
  obtain ⟨u,hu,hub⟩ := exists_between hm.2
  obtain ⟨U,hU,V,hV,hsub⟩ := mem_nhds_prod_iff.mp
    ((isOpen_Ioo.preimage hf).mem_nhds (show f (c,x) ∈ Ioo l u from ⟨hl,hu⟩))
  obtain ⟨W,hW,hw⟩ := limitSet.missing hn
  obtain ⟨n,⟨cc,hcc,hbc⟩,⟨xx,⟨hxv,hxw⟩,hsx⟩,hno,hp',hr'⟩ := (
    ((hc U hU).eventually).and (((hx (V ∩ W) (inter_mem hV hW)).eventually).and
      (hw.and ((limitSet.subinterval hp hal hub).and (limitSet.subinterval hr hal hub))))).exists
  exact test n _ _ (ha.trans hal.le) hp' hr' cc hbc xx hsx (disjoint_left.mp hno hxw)
    (hsub (show (cc,xx) ∈ U ×ˢ V from ⟨hcc,hxv⟩))

def limitDiagram
    (hsep : ∀ n i r s, r ≠ s → (d n).sites i ⊆ (d n).bad i r ∪ (d n).bad i s) :
    Diagram (ℕ → R) where
  sites := Lsites F d
  bad := Lbad F d
  bad_closed := fun _ _ ↦ limitSet.closed _ _
  origin := fun i r U hU ↦ (Eventually.of_forall (fun n ↦
    ⟨0,mem_of_mem_nhds hU,(d n).origin i (r n)⟩)).frequently
  cover := by
    intro i x hpos hm U hU
    obtain ⟨W,hW,hw⟩ := limitSet.missing hm
    apply Filter.Eventually.frequently
    filter_upwards [hw] with n h
    exact ⟨x,mem_of_mem_nhds hU,(d n).cover i x hpos (disjoint_left.mp h (mem_of_mem_nhds hW))⟩
  rank := fun i a b ha hab hp ↦ limit_rank F d hsep i ha hab hp
  exclude := by
    intro i r a b ha hp hr c hc x hx hn
    exact ⟨limit_exclude F d i r ha hp hr hc hx hn (fun z ↦ (z.2+z.1)/2) (by fun_prop)
      (fun n a b hl h₁ h₂ c hb x hs he ↦ ((d n).exclude i (r n) a b hl h₁ h₂ c hb x hs he).1),
      limit_exclude F d i r ha hp hr hc hx hn (fun z ↦ 2*z.2-z.1) (by fun_prop)
      (fun n a b hl h₁ h₂ c hb x hs he ↦ ((d n).exclude i (r n) a b hl h₁ h₂ c hb x hs he).2)⟩

section Rescaling
variable {t : ℝ} (ht : 0 < t)

include ht in
private theorem rescale_band {a b} {S : Set ℝ} :
    Disjoint (Ioo a b) ((fun x ↦ t*x) ⁻¹' S) ↔ Disjoint (Ioo (t*a) (t*b)) S := by
  simp only [Set.disjoint_left, mem_Ioo, mem_preimage]
  constructor
  · intro h x ⟨ha,hb⟩
    have he : t*(x/t) = x := by field_simp
    simpa only [he] using h (a := x/t) ⟨(lt_div_iff₀ ht).mpr (by linarith),
      (div_lt_iff₀ ht).mpr (by linarith)⟩
  · intro h x ⟨ha,hb⟩
    exact h ⟨mul_lt_mul_of_pos_left ha ht,mul_lt_mul_of_pos_left hb ht⟩

omit [Nonempty R] in
private def scaled (D : Diagram R) : Diagram R where
  sites := fun i ↦ (fun x ↦ t*x) ⁻¹' D.sites i
  bad := fun i r ↦ (fun x ↦ t*x) ⁻¹' D.bad i r
  bad_closed := fun i r ↦ (D.bad_closed i r).preimage (by fun_prop)
  origin := fun i r ↦ by simpa using D.origin i r
  cover := fun i x hx hm ↦ D.cover i (t*x) (mul_pos ht hx) hm
  rank := by
    intro i a b ha hab hp
    obtain ⟨r,hr⟩ := D.rank i _ _ (mul_pos ht ha) (mul_lt_mul_of_pos_left hab ht) ((rescale_band ht).mp hp)
    exact ⟨r,(rescale_band ht).mpr hr⟩
  exclude := by
    intro i r a b ha hp hr c hc x hx hn
    have h := D.exclude i r _ _ (mul_nonneg ht.le ha) ((rescale_band ht).mp hp) ((rescale_band ht).mp hr)
      (t*c) hc (t*x) hx hn
    have hmem {y : ℝ} (hy : y ∈ Ioo a b) : t*y ∈ Ioo (t*a) (t*b) :=
      ⟨mul_lt_mul_of_pos_left hy.1 ht,mul_lt_mul_of_pos_left hy.2 ht⟩
    constructor <;> intro hh
    · exact h.1 (by convert hmem hh using 1; ring)
    · exact h.2 (by convert hmem hh using 1; ring)

end Rescaling

/-- No diagram with disagreeing positive anchors arbitrarily near zero for both
sections can contain a pure interval. -/
theorem no_pure_interval (D : Diagram R)
    (hclosed : ∀ i, IsClosed (D.sites i))
    (hsep : ∀ i r s, r ≠ s → D.sites i ⊆ D.bad i r ∪ D.bad i s)
    (hanchor : ∀ i r ε, 0 < ε → ∃ c ∈ D.bad i r, 0 < c ∧ c < ε)
    {i a b} (ha : 0 < a) (hab : a < b) (hp : D.Pure i a b) : False := by
  let ratios := {q : ℝ | ∃ i a, 0 < a ∧ 1 < q ∧ D.Pure i a (q*a)}
  let P := sSup ratios
  have hba : 1 < b/a := (one_lt_div ha).mpr hab
  have hmem : b/a ∈ ratios := ⟨i,a,ha,hba,by simpa only [div_mul_cancel₀ _ ha.ne']⟩
  have hmax : ∀ q ∈ ratios, q ≤ 2 := by
    rintro q ⟨j,x,hx,hq,hpq⟩
    exact le_of_mul_le_mul_right (D.pure_le_double hx (lt_mul_of_one_lt_left hx hq) hpq) hx
  have hbound : BddAbove ratios := ⟨2,hmax⟩
  have hP : 1 < P := hba.trans_le (le_csSup hbound hmem)
  have hP' : P ≤ 2 := csSup_le ⟨_,hmem⟩ hmax
  obtain ⟨q,-,hlim,hm⟩ := exists_seq_tendsto_sSup (show ratios.Nonempty from ⟨_,hmem⟩) hbound
  choose j scale hs hq hband using hm
  let F := hyperfilter ℕ
  let d := fun n ↦ D.scaled (hs n)
  have he (n k r s) (hne : r ≠ s) : (d n).sites k ⊆ (d n).bad k r ∪ (d n).bad k s :=
    fun _ hx ↦ hsep k r s hne hx
  let E := limitDiagram F d he
  have bound (k : Bool) {l u} (hl : 0 < l) (hlu : l < u) (n : ℕ) (h : (d n).Pure k l u) : u ≤ P*l := by
    have hz := (rescale_band (hs n)).mp h
    have hrat : u/l ∈ ratios := ⟨k,scale n*l,mul_pos (hs n) hl,(one_lt_div hl).mpr hlu,by
      rw [show u/l*(scale n*l) = scale n*u by field_simp]
      exact hz⟩
    exact (div_le_iff₀ hl).mp (le_csSup hbound hrat)
  have hE (k l u) (hl : 0 ≤ l) (h : E.Pure k l u) : u ≤ P*l := by
    by_contra! hlarge
    obtain ⟨l',hll,hl'⟩ := exists_between (show l < u/P from
      (lt_div_iff₀ (zero_lt_one.trans hP)).mpr (by linarith))
    obtain ⟨u',hu',huu⟩ := exists_between ((lt_div_iff₀ (zero_lt_one.trans hP)).mp hl')
    obtain ⟨n,hn⟩ := (limitSet.subinterval h hll huu).exists
    have hp' : 0 < l' := hl.trans_lt hll
    have := bound k hp' (show l' < u' by nlinarith [mul_pos (sub_pos.mpr hP) hp']) n hn
    linarith
  have constColour : ∃ k, ∀ᶠ n in F, j n = k := by
    have H := (F.eventually_or.mp (Eventually.of_forall (fun n ↦ Bool.eq_false_or_eq_true (j n))))
    exact H.elim (fun h ↦ ⟨true,h⟩) (fun h ↦ ⟨false,h⟩)
  obtain ⟨k,hk⟩ := constColour
  have hnear : Tendsto q (F : Filter ℕ) (𝓝 P) := hlim.mono_left Nat.hyperfilter_le_atTop
  have hpur : E.Pure k 1 (P*1) := by
    rw [mul_one]
    apply disjoint_left.mpr
    intro x hx hm
    obtain ⟨u,hxu,hu⟩ := exists_between hx.2
    refine disjoint_left.mp (limitSet.disjoint_open (S := fun n ↦ (d n).sites (!k)) isOpen_Ioo ?_)
      (show x ∈ Ioo 1 u from ⟨hx.1,hxu⟩) hm
    filter_upwards [hk,hnear.eventually (Ioi_mem_nhds hu)] with n heq hn
    have hp' := hband n
    rw [heq] at hp'
    apply (rescale_band (hs n)).mpr
    apply hp'.mono_left
    exact Ioo_subset_Ioo (by simp) (by nlinarith [mul_pos (hs n) (sub_pos.mpr hn)])
  obtain ⟨i,r,s,l,b,v,hl,hlb,hbv,hp',hc,hd⟩ := zero_components hP hP' hE zero_lt_one hpur
  let l' := (2*l+b)/3
  let b' := (l+2*b)/3
  have hll : l < l' := by dsimp [l']; linarith
  have hlb' : l' < b' := by dsimp [l',b']; linarith
  have hb'b : b' < b := by dsimp [b']; linarith
  have hpos := (hl.trans hll).trans hlb'
  obtain ⟨n,h₁,h₂,h₃⟩ := ((limitSet.subinterval hp' hll hb'b).and
    ((limitSet.subinterval hc (show 0 < b'/12 by positivity) (hb'b.trans hbv)).and
     (limitSet.subinterval hd (show 0 < b'/12 by positivity) (hb'b.trans hbv)))).exists
  apply (d n).no_wide_clear (i := i) (r := r n) (s := s n)
    ((hclosed _).preimage (show Continuous (fun x : ℝ ↦ scale n*x) by fun_prop))
    _ (hl.trans hll) hlb' (show 6*(b'/12) < b' by linarith) le_rfl h₁ h₂ h₃
  intro ε hε
  obtain ⟨c,hc,hc0,hcε⟩ := hanchor (!i) (s n) _ (mul_pos (hs n) hε)
  exact ⟨c/scale n,by change scale n*(c/scale n) ∈ D.bad (!i) (s n); rwa [show scale n*(c/scale n) = c by field_simp [(hs n).ne']],
    div_pos hc0 (hs n),(div_lt_iff₀ (hs n)).mpr (by linarith)⟩

end Diagram
end
end Submission.Obl.E197__full_phases_linked_at_origin
