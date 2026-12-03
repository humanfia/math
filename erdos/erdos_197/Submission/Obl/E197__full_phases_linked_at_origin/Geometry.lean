import Mathlib

/-!
Geometry of two linked real sections. The closed sets record colour support and
support at ranks different from a given reference rank. We also use these tests
on limits of rescaled sections, where a largest pure interval ratio is attained.
-/

namespace Submission.Obl.E197__full_phases_linked_at_origin

open Set
noncomputable section

/-- A pure interval of one section contains no support of the other section.
The two exclusion rules reflect a pure reference site through a supported site
of the same rank, or the supported site through the pure reference. -/
structure Diagram (R : Type) where
  sites : Bool → Set ℝ
  bad : Bool → R → Set ℝ
  bad_closed : ∀ i r, IsClosed (bad i r)
  origin : ∀ i r, 0 ∈ bad i r
  cover : ∀ i (x : ℝ), 0 < x → x ∉ sites (!i) → x ∈ sites i
  rank : ∀ i a b : _, 0 < a → a < b → Disjoint (Ioo a b) (sites (!i)) →
    ∃ r, Disjoint (Ioo a b) (bad i r)
  exclude : ∀ i r a b, 0 ≤ a → Disjoint (Ioo a b) (sites (!i)) →
    Disjoint (Ioo a b) (bad i r) → ∀ c ∈ bad i r, ∀ x ∈ sites i, x ∉ bad i r →
    (x+c)/2 ∉ Ioo a b ∧ 2*x-c ∉ Ioo a b

namespace Diagram

variable {R : Type} (D : Diagram R)

def Pure (i : Bool) (a b : ℝ) := Disjoint (Ioo a b) (D.sites (!i))
def Clear (i : Bool) (r : R) (a b : ℝ) := Disjoint (Ioo a b) (D.bad i r)

theorem pure_sub {i a b a' b'} (h : D.Pure i a b) (ha : a ≤ a') (hb : b' ≤ b) :
    D.Pure i a' b' := h.mono_left (Ioo_subset_Ioo ha hb)

theorem clear_sub {i r a b a' b'} (h : D.Clear i r a b) (ha : a ≤ a') (hb : b' ≤ b) :
    D.Clear i r a' b' := h.mono_left (Ioo_subset_Ioo ha hb)

theorem reflected_pure {i r a b u v c l h : _} (ha : 0 ≤ a)
    (hp : D.Pure i a b) (hr : D.Clear i r a b)
    (hc : c ∈ D.bad i r) (hclean : D.Clear i r u v)
    (hband : Ioo l h ⊆ Ioo u v)
    (hmap : ∀ x ∈ Ioo l h, (x+c)/2 ∈ Ioo a b ∨ 2*x-c ∈ Ioo a b) :
    D.Pure (!i) l h := by
  change Disjoint _ (D.sites (!(!i)))
  rw [Bool.not_not, Set.disjoint_left]
  intro x hx hs
  exact (hmap x hx).elim (D.exclude i r a b ha hp hr c hc x hs
    (disjoint_left.mp hclean (hband hx))).1 (D.exclude i r a b ha hp hr c hc x hs
    (disjoint_left.mp hclean (hband hx))).2

/-- A clear interval about a pure band, with disagreeing boundaries. The
right endpoint may be capped at twice the end of the band if no boundary occurs. -/
theorem boundaries {i a b} (ha : 0 < a) (hab : a < b) (hp : D.Pure i a b) :
    ∃ r u v, 0 ≤ u ∧ u ≤ a ∧ b ≤ v ∧ u ∈ D.bad i r ∧
      (v ∈ D.bad i r ∨ 2*b ≤ v) ∧ D.Clear i r u v := by
  obtain ⟨r, hr⟩ := D.rank i a b ha hab hp
  let L := Icc 0 a ∩ D.bad i r
  have hL : IsCompact L := isCompact_Icc.inter_right (D.bad_closed i r)
  obtain ⟨u, hu, hmax⟩ := hL.exists_isMaxOn (show L.Nonempty from
    ⟨0, ⟨le_rfl, ha.le⟩, D.origin i r⟩) continuous_id.continuousOn
  let V := Icc b (2*b) ∩ D.bad i r
  have hV : IsCompact V := isCompact_Icc.inter_right (D.bad_closed i r)
  have extend (v : ℝ) (hv : b ≤ v) (hmin : ∀ x ∈ D.bad i r, b ≤ x → x < v → False) :
      D.Clear i r u v := by
    apply disjoint_left.mpr
    intro x hx hbad
    rcases le_or_gt x a with h | h
    · exact hx.1.not_ge (hmax (show x ∈ L from ⟨⟨hu.1.1.trans hx.1.le,h⟩,hbad⟩))
    rcases lt_or_ge x b with h' | h'
    · exact disjoint_left.mp hr ⟨h,h'⟩ hbad
    · exact hmin x hbad h' hx.2
  by_cases he : V.Nonempty
  · obtain ⟨v, hv, hmin⟩ := hV.exists_isMinOn he continuous_id.continuousOn
    exact ⟨r,u,v,hu.1.1,hu.1.2,hv.1.1,hu.2,Or.inl hv.2,extend v hv.1.1 fun x hx hb hlt ↦
      hlt.not_ge (hmin (show x ∈ V from ⟨⟨hb,hlt.le.trans hv.1.2⟩,hx⟩))⟩
  · have hb : b ≤ 2*b := by linarith
    exact ⟨r,u,2*b,hu.1.1,hu.1.2,hb,hu.2,Or.inr le_rfl,extend _ hb fun x hx hx' hx'' ↦
      he ⟨x,⟨hx',hx''.le⟩,hx⟩⟩

theorem ratio_bound_of_anchor {i r a b c} (ha : 0 ≤ a) (hab : a < b)
    (hp : D.Pure i a b) (hr : D.Clear i r a b) (hc : c ∈ D.bad i r) (hca : c ≤ a) :
    c ≤ 2*a-b := by
  by_contra! h
  let x := (2*a-c+b)/2
  have hx : x ∈ Ioo a b := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hs := D.cover i x (ha.trans_lt hx.1) (disjoint_left.mp hp hx)
  exact (D.exclude i r a b ha hp hr c hc x hs (disjoint_left.mp hr hx)).1
    ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩

theorem pure_le_double {i a b} (ha : 0 < a) (hab : a < b) (hp : D.Pure i a b) : b ≤ 2*a := by
  obtain ⟨r, hr⟩ := D.rank i a b ha hab hp
  linarith [D.ratio_bound_of_anchor ha.le hab hp hr (D.origin i r) ha.le]

/-- The exact strip bounds at an interval attaining the maximal ratio. -/
theorem maximal_bounds {P : ℝ} (hP : 1 < P)
    (hbound : ∀ i a b, 0 ≤ a → D.Pure i a b → b ≤ P*a)
    {i r a u v : _} (ha : 0 < a) (hp : D.Pure i a (P*a))
    (hu : 0 ≤ u) (hua : u ≤ a) (hbv : P*a ≤ v)
    (hleft : u ∈ D.bad i r) (hright : v ∈ D.bad i r ∨ 2*(P*a) ≤ v)
    (hclean : D.Clear i r u v) :
    u ≤ (2-P)*a ∧ 2*(P*a)-P*u ≤ v ∧
      (0 < u → v = P*(2*a-u) ∧ v ∈ D.bad i r ∧
        D.Pure (!i) u (P*u) ∧ D.Pure (!i) (2*a-u) (P*(2*a-u))) := by
  have hab : a < P*a := lt_mul_of_one_lt_left ha hP
  have hr := D.clear_sub hclean hua hbv
  have hleftBound := D.ratio_bound_of_anchor ha.le hab hp hr hleft hua
  have hlo : 0 < 2*a-u := by linarith
  have hlstrip : D.Pure (!i) (2*a-u) (min v (2*(P*a)-u)) := by
    apply D.reflected_pure ha.le hp hr hleft hclean
    · exact Ioo_subset_Ioo (by linarith) (min_le_left ..)
    · intro x hx
      exact Or.inl ⟨by linarith [hx.1], by linarith [hx.2.trans_le (min_le_right ..)]⟩
  have hrstrip (hv : v ∈ D.bad i r) : D.Pure (!i) (max u (2*a-v)) (2*(P*a)-v) := by
    apply D.reflected_pure ha.le hp hr hv hclean
    · exact Ioo_subset_Ioo (le_max_left ..) (by linarith)
    · intro x hx
      exact Or.inl ⟨by linarith [(le_max_right ..).trans_lt hx.1], by linarith [hx.2]⟩
  have hlow : 2*(P*a)-P*u ≤ v := by
    rcases hright with hv | hv
    · have h := hbound _ _ _ (hu.trans (le_max_left ..)) (hrstrip hv)
      rcases max_cases u (2*a-v) with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at h
      · linarith
      · nlinarith [mul_pos (sub_pos.mpr hP) (ha.trans_le (hab.le.trans hbv))]
    · linarith [mul_nonneg (zero_lt_one.trans hP).le hu]
  refine ⟨by linarith, hlow, fun hu' ↦ ?_⟩
  have h := hbound _ _ _ hlo.le hlstrip
  have hlt : P*(2*a-u) < 2*(P*a)-u := by nlinarith [mul_pos (sub_pos.mpr hP) hu']
  have heq : v = P*(2*a-u) := by rcases min_le_iff.mp h with h | h <;> linarith
  have hv : v ∈ D.bad i r := hright.resolve_right (by nlinarith [mul_pos (zero_lt_one.trans hP) hu'])
  have hmax : 2*a-v ≤ u := by nlinarith [mul_pos (sub_pos.mpr hP) hlo]
  have hmin : v ≤ 2*(P*a)-u := by linarith
  refine ⟨heq,hv,?_,?_⟩
  · simpa only [max_eq_left hmax, show 2*(P*a)-v = P*u by linarith] using hrstrip hv
  · rw [min_eq_left hmin] at hlstrip
    rwa [← heq]

/-- A maximal-ratio interval, in coordinates normalized by its own start. -/
structure Peak (P : ℝ) (i : Bool) where
  a : ℝ
  τ : ℝ
  rank : R
  pos : 0 < a
  nonneg : 0 ≤ τ
  bound : τ ≤ 2-P
  pure : D.Pure i a (P*a)
  clear_zero : τ = 0 → D.Clear i rank 0 (2*(P*a))
  strips : 0 < τ → D.Pure (!i) (τ*a) (P*(τ*a)) ∧
    D.Pure (!i) ((2-τ)*a) (P*((2-τ)*a))
  unique_start : 0 < τ → ∀ x : ℝ, τ*a ≤ x → x ≤ (2-τ)*a → D.Pure i x (P*x) → x = a

variable {D}

theorem peak_exists {P : ℝ} (hP : 1 < P) (hbound : ∀ i a b, 0 ≤ a → D.Pure i a b → b ≤ P*a)
    {i a} (ha : 0 < a) (hp : D.Pure i a (P*a)) : ∃ k : D.Peak P i, k.a = a := by
  obtain ⟨r,u,v,hu,hua,hbv,hl,hr,hc⟩ := D.boundaries ha (lt_mul_of_one_lt_left ha hP) hp
  obtain ⟨hf,hlow,hs⟩ := D.maximal_bounds hP hbound ha hp hu hua hbv hl hr hc
  let τ := u/a
  have he : τ*a = u := div_mul_cancel₀ _ ha.ne'
  have he' : (2-τ)*a = 2*a-u := by rw [sub_mul,he]
  refine ⟨⟨a,τ,r,ha,div_nonneg hu ha.le,(div_le_iff₀ ha).mpr hf,hp,?_,?_,?_⟩,rfl⟩
  · intro h
    rw [h,zero_mul] at he
    exact D.clear_sub hc he.ge (by simpa [← he] using hlow)
  · intro ht
    have HH := hs (he ▸ mul_pos ht ha)
    rw [he,he']
    exact HH.2.2
  · intro ht x hx hx' hpx
    have hu' : 0 < u := he ▸ mul_pos ht ha
    obtain ⟨hv,hvr,-⟩ := hs hu'
    rw [he] at hx
    rw [he'] at hx'
    have hbx : P*x ≤ v := hv ▸ mul_le_mul_of_nonneg_left hx' (zero_lt_one.trans hP).le
    have hsame := (D.maximal_bounds hP hbound (hu'.trans_le hx) hpx hu hx hbx hl
      (Or.inl hvr) hc).2.2 hu'
    have := mul_left_cancel₀ (zero_lt_one.trans hP).ne' (hsame.1.symm.trans hv)
    linarith

private def decrement (P : ℝ) := (P-1)^2/4

private theorem fraction_drops {P : ℝ} (hP : 1 < P) (hP' : P ≤ 2)
    {i} (k : D.Peak P i) (ht : 0 < k.τ) {σ : ℝ} (hσ : σ ≤ 2-P)
    (hret : D.Pure i (k.τ*(2-σ)*k.a) (P*(k.τ*(2-σ)*k.a))) :
    σ + decrement P ≤ k.τ := by
  by_contra! hh
  have ht' := k.bound
  have hsmall : decrement P ≤ P-1 := by
    dsimp [decrement]
    nlinarith [mul_nonneg (sub_nonneg.mpr hP.le) (sub_nonneg.mpr hP')]
  have h₁ : k.τ ≤ k.τ*(2-σ) := by nlinarith [mul_nonneg ht.le (show 0 ≤ 1-σ by linarith)]
  have h₂ : k.τ*(2-σ) ≤ 2-k.τ := by
    nlinarith [mul_le_mul_of_nonneg_left (show 2-σ ≤ 2-k.τ+decrement P by linarith) ht.le,
      mul_le_mul_of_nonneg_right (show k.τ ≤ 1 by linarith)
        (show 0 ≤ decrement P by unfold decrement; positivity),
      sq_nonneg (1-k.τ)]
  have he := k.unique_start ht _ (mul_le_mul_of_nonneg_right h₁ k.pos.le)
    (mul_le_mul_of_nonneg_right h₂ k.pos.le) hret
  have he' : k.τ*(2-σ) = 1 := mul_right_cancel₀ k.pos.ne' (he.trans (one_mul _).symm)
  have heq : (1-k.τ)^2 = k.τ*(k.τ-σ) := by nlinarith
  have hle := mul_le_mul_of_nonneg_right (show k.τ ≤ 1 by linarith)
    (show 0 ≤ decrement P by unfold decrement; positivity)
  have hsq : (P-1)^2 ≤ (1-k.τ)^2 := by
    apply pow_le_pow_left₀ (by linarith) _ 2
    linarith
  have hlt := mul_lt_mul_of_pos_left (show k.τ-σ < decrement P by linarith) ht
  dsimp [decrement] at hle hlt
  nlinarith [sq_pos_of_pos (sub_pos.mpr hP)]

private theorem first_zero {P : ℝ} (hP : 1 < P) (hP' : P ≤ 2)
    (hb : ∀ i a b, 0 ≤ a → D.Pure i a b → b ≤ P*a)
    {i} (k : D.Peak P i) : ∃ j, ∃ z : D.Peak P j, z.τ = 0 := by
  by_contra! h
  let S := {t : ℝ | ∃ j, ∃ z : D.Peak P j, z.τ = t}
  have hS : S.Nonempty := ⟨k.τ,i,k,rfl⟩
  have hbound : BddBelow S := ⟨0, fun t ⟨_,z,he⟩ ↦ he ▸ z.nonneg⟩
  have hpos : 0 < decrement P := div_pos (sq_pos_of_pos (sub_pos.mpr hP)) (by norm_num)
  obtain ⟨_, ⟨j,p,rfl⟩, hnear⟩ := exists_lt_of_csInf_lt hS (lt_add_of_pos_right _ hpos)
  have ht := p.nonneg.lt_of_ne' (h j p)
  obtain ⟨q,hq⟩ := peak_exists hP hb (mul_pos ht p.pos) (p.strips ht).1
  have hs := q.nonneg.lt_of_ne' (h _ q)
  have hreturn := (q.strips hs).2
  simp only [Bool.not_not,hq,show (2-q.τ)*(p.τ*p.a) = p.τ*(2-q.τ)*p.a by ring] at hreturn
  have := fraction_drops hP hP' p ht q.bound hreturn
  linarith [csInf_le hbound (show q.τ ∈ S from ⟨_,q,rfl⟩)]

private theorem half_interval {P : ℝ} (hP : 1 < P) {i} (p : D.Peak P i) (hz : p.τ = 0)
    {a : ℝ} (ha : 0 < a) (hp : D.Pure i a (P*a)) (hlim : a ≤ 2*p.a) :
    D.Pure (!i) (a/2) (P*(a/2)) := by
  have hpos := zero_lt_one.trans hP
  have hle := mul_le_mul_of_nonneg_left hlim hpos.le
  have hc := p.clear_zero hz
  apply D.reflected_pure ha.le hp (D.clear_sub hc ha.le (by linarith)) (D.origin i p.rank) hc
  · exact Ioo_subset_Ioo (by positivity) (by linarith [mul_pos hpos ha])
  · intro x hx
    exact Or.inr ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem double_interval {P : ℝ} (hP : 1 < P) {i} (p : D.Peak P i) (hz : p.τ = 0)
    {a : ℝ} (ha : 0 < a) (hp : D.Pure i a (P*a)) (hlim : a ≤ p.a) :
    D.Pure (!i) (2*a) (P*(2*a)) := by
  have hpos := zero_lt_one.trans hP
  have hle := mul_le_mul_of_nonneg_left hlim hpos.le
  have hc := p.clear_zero hz
  apply D.reflected_pure ha.le hp (D.clear_sub hc ha.le (by linarith [mul_pos hpos ha]))
    (D.origin i p.rank) hc
  · exact Ioo_subset_Ioo (by positivity) (by linarith)
  · intro x hx
    exact Or.inl ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- A maximal ratio produces two components with zero normalized left boundary
and overlapping real scales. -/
theorem zero_components {P : ℝ} (hP : 1 < P) (hP' : P ≤ 2)
    (hb : ∀ i a b, 0 ≤ a → D.Pure i a b → b ≤ P*a)
    {i a} (ha : 0 < a) (hp : D.Pure i a (P*a)) :
    ∃ j r s l b v, 0 < l ∧ l < b ∧ b < v ∧ D.Pure j l b ∧
      D.Clear j r 0 v ∧ D.Clear (!j) s 0 v := by
  obtain ⟨seed,-⟩ := peak_exists hP hb ha hp
  obtain ⟨f,p,hz⟩ := first_zero hP hP' hb seed
  have posP := zero_lt_one.trans hP
  by_contra h
  have posFrac (q : D.Peak P (!f)) (hsize : q.a ≤ p.a/2) : 0 < q.τ := by
    refine q.nonneg.lt_of_ne' fun he ↦ h ?_
    have hle := mul_le_mul_of_nonneg_left (show q.a ≤ p.a by linarith [p.pos]) posP.le
    refine ⟨!f,q.rank,p.rank,q.a,P*q.a,2*(P*q.a),q.pos,lt_mul_of_one_lt_left q.pos hP,
      by linarith [mul_pos posP q.pos],q.pure,q.clear_zero he,?_⟩
    simpa only [Bool.not_not] using D.clear_sub (p.clear_zero hz) le_rfl
      (show 2*(P*q.a) ≤ 2*(P*p.a) by linarith)
  have start : ∃ q : D.Peak P (!f), q.a = p.a/2 :=
    peak_exists hP hb (half_pos p.pos) (half_interval hP p hz p.pos p.pure (by linarith [p.pos]))
  have leftStrip (q : D.Peak P (!f)) (ht : 0 < q.τ) : D.Pure f (q.τ*q.a) (P*(q.τ*q.a)) := by
    simpa only [Bool.not_not] using (q.strips ht).1
  have left_le (q : D.Peak P (!f)) : q.τ*q.a ≤ q.a :=
    mul_le_of_le_one_left q.pos.le (by linarith [q.bound])
  have small (n : ℕ) : ∃ q : D.Peak P (!f), (2:ℝ)^n*q.a ≤ p.a/2 := by
    induction n with
    | zero => simpa using start.imp (fun q hq ↦ hq.le)
    | succ n ih =>
      obtain ⟨q,hq⟩ := ih
      have hsize : q.a ≤ p.a/2 := le_trans (le_mul_of_one_le_left q.pos.le (one_le_pow₀ (by norm_num))) hq
      have ht := posFrac q hsize
      have hu := mul_pos ht q.pos
      obtain ⟨q',he⟩ := peak_exists hP hb (half_pos hu)
        (half_interval hP p hz hu (leftStrip q ht) (by linarith [left_le q,p.pos]))
      refine ⟨q',?_⟩
      rw [he,pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left (left_le q) (show 0 ≤ (2:ℝ)^n by positivity)]
  have hdec : 0 < decrement P := div_pos (sq_pos_of_pos (sub_pos.mpr hP)) (by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / decrement P)
  obtain ⟨q,hq⟩ := small n
  have climb (k : ℕ) (w : D.Peak P (!f)) (hlim : (2:ℝ)^k*w.a ≤ p.a/2) :
      (k:ℝ)*decrement P ≤ w.τ := by
    induction k generalizing w with
    | zero => simpa using w.nonneg
    | succ k ih =>
      have htwo : 2*w.a ≤ p.a/2 := by
        rw [pow_succ,mul_assoc] at hlim
        exact le_trans (le_mul_of_one_le_left (by linarith [w.pos] : 0 ≤ 2*w.a) (one_le_pow₀ (by norm_num))) hlim
      have ht := posFrac w (by linarith [w.pos])
      have hu := mul_pos ht w.pos
      obtain ⟨z,he⟩ := peak_exists hP hb (show 0 < 2*(w.τ*w.a) by positivity)
        (double_interval hP p hz hu (leftStrip w ht) (by linarith [left_le w,p.pos]))
      have hlim' : (2:ℝ)^k*z.a ≤ p.a/2 := by
        rw [he]
        rw [pow_succ,mul_assoc] at hlim
        exact le_trans (mul_le_mul_of_nonneg_left (by linarith [left_le w]) (by positivity)) hlim
      have hsize : z.a ≤ p.a/2 := le_trans (le_mul_of_one_le_left z.pos.le (one_le_pow₀ (by norm_num))) hlim'
      have hs := posFrac z hsize
      have hright : D.Pure f ((2-z.τ)*z.a) (P*((2-z.τ)*z.a)) := by
        simpa only [Bool.not_not] using (z.strips hs).2
      have hv := mul_pos (show 0 < 2-z.τ by linarith [z.bound]) z.pos
      have hret := half_interval hP p hz hv hright (by nlinarith [mul_nonneg z.nonneg z.pos.le,p.pos])
      rw [he,show (2-z.τ)*(2*(w.τ*w.a))/2 = w.τ*(2-z.τ)*w.a by ring] at hret
      have hdrop := fraction_drops hP hP' w ht z.bound hret
      rw [Nat.cast_succ]
      linarith [ih z hlim']
  linarith [(div_lt_iff₀ hdec).mp hn, climb n q hq, q.bound]

end Diagram
end
end Submission.Obl.E197__full_phases_linked_at_origin
