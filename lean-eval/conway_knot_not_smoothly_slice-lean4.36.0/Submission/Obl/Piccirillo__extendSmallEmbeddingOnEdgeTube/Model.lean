import Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube.Wrap

noncomputable section
namespace Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube
open Set Metric Filter Topology Function Change

def Equivariant (a : Change E) (j : Fin 3) :=
  ∀ (m : ℤ) (n : ℕ), Function.Commute (a.f n) (slide j m) ∧ Function.Commute (a.g n) (slide j m)

theorem slide_comm (i j : Fin 3) (m l : ℤ) : Function.Commute (slide i m) (slide j l) :=
  fun x => add_right_comm x _ _

private theorem eqv_copy {a : Change E} {j} (h : Equivariant a j) (i m) :
    Equivariant (copy a i m) j := by
  intro l n
  simp only [copy,carry,slide_symm]
  exact ⟨(slide_comm i j m l).comp_left ((h l n).1.comp_left (slide_comm i j (-m) l)),
    (slide_comm i j m l).comp_left ((h l n).2.comp_left (slide_comm i j (-m) l))⟩

private theorem eqv_trans {a b : Change E} {j} (h : Equivariant a j) (k : Equivariant b j) :
    Equivariant (a.trans b) j := fun m n =>
  ⟨(k m n).1.comp_left (h m n).1,(h m n).2.comp_left (k m n).2⟩

private theorem eqv_symm {a : Change E} {j} (h : Equivariant a j) : Equivariant a.symm j :=
  fun m n => ⟨(h m n).2,(h m n).1⟩

private theorem eqv_stretch {i j : Fin 3} (h : i ≠ j) : Equivariant (ofHomeo (stretchAxis i)) j := by
  intro m n
  have he : Function.Commute (stretchAxis i) (slide j m) := by
    intro x
    ext l
    by_cases hl : l = i
    · subst l
      simp [stretchAxis, slide_other h]
    · simp [stretch_other hl,slide,Pi.single_apply]
  exact ⟨he,fun x => (stretchAxis i).injective (by change stretchAxis i ((stretchAxis i).symm _) = stretchAxis i (slide j m ((stretchAxis i).symm x)); rw [Homeomorph.apply_symm_apply,he,Homeomorph.apply_symm_apply])⟩

theorem wrap_equivariant (a : Change E) i : Equivariant (wrap a i) i := by
  intro l n
  let b := seam a i
  constructor <;> intro x <;> simp only [wrap,tile,copy,carry,slide_same,
    Int.floor_add_intCast,slide_symm,slide_add] <;> congr 2 <;> abel_nf

theorem wrap_preserves {a : Change E} {i j} (h : i ≠ j) (hp : Equivariant a j) :
    Equivariant (wrap a i) j := by
  have ht := eqv_copy hp i 1
  have hk := eqv_stretch h
  have hs : Equivariant (seam a i) j :=
    eqv_trans (eqv_trans (eqv_trans (eqv_trans hp hk) (eqv_symm ht)) (eqv_symm hk)) ht
  intro l n
  constructor <;> intro x <;> simp only [wrap,tile,slide_other h]
  · exact (eqv_copy hs i _ l n).1 x
  · exact (eqv_copy hs i _ l n).2 x

def plane (S : Finset (Fin 3)) : Set E := {x | ∀ i ∈ S, x i = 0}
def slab (S : Finset (Fin 3)) : Set E := {x | ∀ i ∈ S, |x i| ≤ 3}
def far (S : Finset (Fin 3)) (R : ℝ) (x : E) := ∃ j ∉ S, R < |x j|

/-- Wrap the normal coordinates and retain every fixed outer tangential fiber. -/
theorem normal_model (S : Finset (Fin 3)) (a : Change E) (R : ℝ)
    (hr : ∀ x ∈ slab S, a.At x x)
    (hf : ∀ n x, far S R x → a.f n x = x ∧ a.g n x = x) :
    ∃ b : Change E, (∀ x, b.At x x) ∧ (∀ i ∈ S, Equivariant b i) ∧
      (∀ x ∈ plane S, Same b a x) ∧
      ∀ n x, far S R x → b.f n x = x ∧ b.g n x = x := by
  have aux (T : Finset (Fin 3)) (hTS : T ⊆ S) :
      ∃ b : Change E, (∀ x ∈ slab (S \ T), b.At x x) ∧ (∀ i ∈ T, Equivariant b i) ∧
        (∀ x ∈ plane S, Same b a x) ∧
        ∀ n x, far S R x → b.f n x = x ∧ b.g n x = x := by
    induction T using Finset.induction_on with
    | empty => exact ⟨a,by simpa using hr,by simp,fun x _ => same_self _ _,hf⟩
    | @insert i T hi ih =>
      obtain ⟨b,reg,per,agree,fix⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hTS)
      have H {x : E} (hx : x ∈ slab (S \ insert i T)) : ∀ y ∈ fiber i x, |y i| ≤ 3 → b.At y y := by
        intro y hy bound
        apply reg
        intro j hj
        obtain ⟨js,jt⟩ := Finset.mem_sdiff.mp hj
        by_cases eq : j = i
        · simpa [eq] using bound
        · exact (hy j eq) ▸ hx j (Finset.mem_sdiff.mpr ⟨js,by simp [eq,jt]⟩)
      refine ⟨wrap b i,fun x hx => wrap_at (H hx),?_,?_,?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|h
        · exact wrap_equivariant _ _
        · exact wrap_preserves (fun he => hi (he ▸ h)) (per j h)
      · intro x hx
        have xi := hx i (hTS (Finset.mem_insert_self _ _))
        have xs : x ∈ slab (S \ insert i T) := fun j hj => by simp [hx j (Finset.mem_sdiff.mp hj).1]
        exact (wrap_agree xi (H xs)).trans (agree x hx)
      · intro n x ⟨j,hj,hx⟩
        apply wrap_fixed
        intro y hy
        have hji : j ≠ i := fun he => hj (he ▸ hTS (Finset.mem_insert_self _ _))
        exact fix n y ⟨j,hj,(hy j hji) ▸ hx⟩
  obtain ⟨b,hb,hp,ha,hf⟩ := aux S (by rfl)
  exact ⟨b,fun x => hb x (by simp [slab]),hp,ha,hf⟩

def good (a : Change E) (ε : ℝ) (n : ℕ) (x : E) := ContinuousAt (a.f n) x ∧
  ContinuousAt (a.g n) x ∧ a.g n (a.f n x) = x ∧ a.f n (a.g n x) = x ∧
  dist (a.f n x) x < ε ∧ dist (a.g n x) x < ε

private theorem good_shift {a : Change E} {i} (h : Equivariant a i) {ε n x}
    (m : ℤ) (hg : good a ε n x) : good a ε n (slide i m x) := by
  let s := slide i m
  have cont {f : E → E} (hp : Function.Commute f ⇑s) (hc : ContinuousAt f x) : ContinuousAt f (s x) := by
    have eq : f = s ∘ f ∘ s.symm := by funext y; simpa using hp (s.symm y)
    have ht : ContinuousAt f (s.symm (s x)) := by simpa using hc
    conv => lhs; rw [eq]
    exact s.continuous.continuousAt.comp (ht.comp s.symm.continuous.continuousAt)
  obtain ⟨c,d,hf,hg,b,k⟩ := hg
  obtain ⟨p,q⟩ := h m n
  refine ⟨cont p c,cont q d,?_,?_,?_,?_⟩
  · rw [p,q,hf]
  · rw [q,p,hg]
  · rw [p]; change dist (a.f n x + _) (x + _) < ε; rwa [dist_add_right]
  · rw [q]; change dist (a.g n x + _) (x + _) < ε; rwa [dist_add_right]

theorem eventually_good {a : Change E} {S R} (h : ∀ x, a.At x x) (hp : ∀ i ∈ S, Equivariant a i)
    (hf : ∀ n x, far S R x → a.f n x = x ∧ a.g n x = x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x, good a ε n x := by
  let r := max 1 R
  have nearGood (x : E) : ∀ᶠ p in near x, good a ε p.1 p.2 := by
    have est {f : Field E} (hf : Tendsto (liftField f) (near x) (near x)) :
        ∀ᶠ p in near x, dist (f p.1 p.2) p.2 < ε := by
      have lim := (tendsto_snd.comp hf).dist (tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 x))
      exact lim.eventually_lt tendsto_const_nhds (by simpa using he)
    exact (h x).toCont.and ((h x).invCont.and ((h x).leftInv.and ((h x).rightInv.and
      ((est (h x).toLim).and (est (h x).invLim)))))
  filter_upwards [near_compact (P := good a ε) (isCompact_closedBall (0:E) r) (fun x _ => nearGood x)] with n hn
  intro x
  by_cases hx : far S R x
  · obtain ⟨j,hj,hx⟩ := hx
    have hh : ∀ᶠ y in 𝓝 x, far S R y := ((continuous_abs.comp (continuous_apply j)).continuousAt.eventually
      (Ioi_mem_nhds hx)).mono fun y hy => ⟨j,hj,hy⟩
    have f : a.f n =ᶠ[𝓝 x] id := hh.mono fun y hy => (hf n y hy).1
    have g : a.g n =ᶠ[𝓝 x] id := hh.mono fun y hy => (hf n y hy).2
    exact ⟨continuousAt_id.congr f.symm,continuousAt_id.congr g.symm,by simp [f.eq_of_nhds,g.eq_of_nhds],
      by simp [f.eq_of_nhds,g.eq_of_nhds],by simpa [f.eq_of_nhds] using he,by simpa [g.eq_of_nhds] using he⟩
  · have step (T : Finset (Fin 3)) (hT : T ⊆ S) : ∀ y : E, (∀ j ∉ T, |y j| ≤ r) → good a ε n y := by
      induction T using Finset.induction_on with
      | empty =>
        intro y hy
        exact hn y (mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonempty y).mpr (by simpa using hy)))
      | @insert i T hi ih =>
        intro y hy
        let t := slide i (-⌊y i⌋) y
        have hb : good a ε n t := by
          apply ih (Finset.Subset.trans (Finset.subset_insert _ _) hT)
          intro j hj
          by_cases hji : j = i
          · subst j
            simp only [t,slide_same,Int.cast_neg]
            apply le_trans _ (le_max_left _ _)
            apply abs_le.mpr
            constructor <;> linarith [Int.floor_le (y i),Int.lt_floor_add_one (y i)]
          · simpa [t,slide_other hji] using hy j (by simp [hji,hj])
        simpa only [t,slide_add,add_neg_cancel,slide_zero] using
          good_shift (hp i (hT (Finset.mem_insert_self _ _))) ⌊y i⌋ hb
    exact step S (by rfl) x fun j hj => (not_lt.mp (fun hh => hx ⟨j,hj,hh⟩)).trans (le_max_right _ _)

end Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube
