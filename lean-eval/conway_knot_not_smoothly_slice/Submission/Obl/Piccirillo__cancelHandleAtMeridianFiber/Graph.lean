import Submission.Obl.Piccirillo__cancelHandleAtMeridianFiber.Coordinates

namespace Submission.Obl.Piccirillo__cancelHandleAtMeridianFiber

open Set Function Filter MeasureTheory Submission.Lib.KnotTrace
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open scoped Topology ContDiff

noncomputable section

abbrev Transverse := ℝ × Plane
abbrev Lines := ℝ × Transverse

/-- Points off a graph in the hyperplane with second coordinate zero. -/
def offGraph (g : Plane → ℝ) : Set Lines := {q | q.2.1 ≠ 0 ∨ q.1 ≠ g q.2.2}

theorem open_offGraph {g : Plane → ℝ} (hg : Continuous g) : IsOpen (offGraph g) :=
  (isOpen_ne_fun (continuous_fst.comp continuous_snd) continuous_const).union
    (isOpen_ne_fun continuous_fst (hg.comp (continuous_snd.comp continuous_snd)))

private def primitive (a : ℝ) (d : Lines → ℝ) (q : Lines) : ℝ :=
  ∫ s in a..q.1, d (s,q.2)

private theorem primitive_smooth {d : Lines → ℝ} (hd : ContDiff ℝ ∞ d) (a : ℝ) :
    ContDiff ℝ ∞ (primitive a d) := by
  let k (q : Lines × ℝ) := d ((q.1.1 - a)*q.2 + a,q.1.2)
  have hk : ContDiff ℝ ∞ k := by dsimp [k]; fun_prop
  convert (contDiff_fst.sub (contDiff_const (c := a))).smul
    (hk.parametric_intervalIntegral (μ := volume) (a := 0) (b := 1)) using 1
  ext q
  simpa [primitive,k] using (intervalIntegral.smul_integral_comp_mul_add
    (f := fun s => d (s,q.2)) (a := 0) (b := 1) (q.1 - a) a).symm

private theorem primitive_deriv {d : Lines → ℝ} (hd : Continuous d) (a x : ℝ)
    (p : Transverse) : HasDerivAt (fun s => primitive a d (s,p)) (d (x,p)) x := by
  have h := hd.comp (continuous_id.prodMk (continuous_const (y := p)))
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

private theorem primitive_zero {d : Lines → ℝ} {p : Transverse} {a x : ℝ}
    (h : ∀ s ∈ uIcc a x, d (s,p) = 0) : primitive a d (x,p) = 0 := by
  unfold primitive
  rw [intervalIntegral.integral_congr h]
  simp

private theorem weights {S : Set Lines} (hs : IsOpen S) :
    ∃ f : Lines → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, 0 < f x ↔ x ∈ S) := by
  obtain ⟨f,hf,hd,hr⟩ := hs.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  have nn (x) : 0 ≤ f x := (hr (mem_range_self x)).1
  exact ⟨f,hd,nn,fun x => by rw [← hf]; exact
    ⟨fun h => h.ne', fun h => (nn x).lt_of_ne (Ne.symm h)⟩⟩

/-- A smooth monotone function of the longitudinal variable which vanishes
on the continuous graph. Its derivative is positive off the graph. -/
private theorem defining_function (g : Plane → ℝ) (hg : Continuous g)
    (hb : ∀ z, g z ∈ Icc 0 3) :
    ∃ B : Lines → ℝ, ContDiff ℝ ∞ B ∧ (∀ p : Transverse, B (g p.2,p) = 0) ∧
      ∀ x (p : Transverse), x ≠ g p.2 → 0 < deriv (fun s => B (s,p)) x := by
  have cg : Continuous (fun q : Lines => g q.2.2) := by fun_prop
  obtain ⟨l,ld,ln,lp⟩ := weights (isOpen_lt continuous_fst cg)
  obtain ⟨r,rd,rn,rp⟩ := weights (isOpen_lt cg continuous_fst)
  refine ⟨fun q => primitive 0 r q + primitive 3 l q,
    (primitive_smooth rd _).add (primitive_smooth ld _), ?_, ?_⟩
  · intro p
    have hr : primitive 0 r (g p.2,p) = 0 := by
      apply primitive_zero
      rw [uIcc_of_le (hb p.2).1]
      intro s hs
      exact le_antisymm (le_of_not_gt fun h => hs.2.not_gt ((rp _).mp h)) (rn _)
    have hl : primitive 3 l (g p.2,p) = 0 := by
      apply primitive_zero
      rw [uIcc_of_ge (hb p.2).2]
      intro s hs
      exact le_antisymm (le_of_not_gt fun h => hs.1.not_gt ((lp _).mp h)) (ln _)
    simp [hr,hl]
  · intro x p hx
    apply lt_of_lt_of_eq _ (((primitive_deriv rd.continuous 0 x p).add (primitive_deriv ld.continuous 3 x p)).deriv.symm)

    rcases lt_or_gt_of_ne hx with h | h
    · exact add_pos_of_nonneg_of_pos (rn _) ((lp _).mpr h)
    · exact add_pos_of_pos_of_nonneg ((rp _).mpr h) (ln _)

private def partialX (b : Lines → ℝ) (q : Lines) : ℝ :=
  fderiv ℝ b q (1,0)

private theorem partialX_smooth {b : Lines → ℝ} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (partialX b) := by
  unfold partialX
  exact (hb.fderiv_right (by simp)).clm_apply contDiff_const

private theorem partialX_deriv {b : Lines → ℝ} (hb : ContDiff ℝ ∞ b) (x : ℝ) (p : Transverse) :
    HasDerivAt (fun s => b (s,p)) (partialX b (x,p)) x :=
  ((hb.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x p))

private theorem line_regular {b : Lines → ℝ} (hb : ContDiff ℝ ∞ b) (p : Lines)
    (hp : 0 < deriv (fun x => b (x,p.2)) p.1) : RegularAt (fun q => (b q,q.2)) p := by
  refine ⟨hb.contDiffAt.prodMk contDiffAt_snd, ?_⟩
  rw [((hb.differentiable (by simp) _).hasFDerivAt.prodMk hasFDerivAt_snd).fderiv]
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨s,t⟩ h
  change (fderiv ℝ b p (s,t),t) = (0,0) at h
  obtain ⟨hs,rfl⟩ := Prod.mk.inj h
  rw [show (s,(0:Transverse)) = s • ((1,0) : Lines) by simp, map_smul, smul_eq_mul] at hs
  rw [(partialX_deriv hb _ _).deriv] at hp
  simp [(mul_eq_zero.mp hs).resolve_right hp.ne']

private theorem strictMono_off_point {f : ℝ → ℝ} {a : ℝ} (hf : Continuous f)
    (hd : ∀ x, x ≠ a → 0 < deriv f x) : StrictMono f := by
  apply StrictMonoOn.Iic_union_Ici (a := a)
  · apply strictMonoOn_of_deriv_pos (convex_Iic _) hf.continuousOn
    rw [interior_Iic]
    exact fun x hx => hd x (ne_of_lt hx)
  · apply strictMonoOn_of_deriv_pos (convex_Ici _) hf.continuousOn
    rw [interior_Ici]
    exact fun x hx => hd x (ne_of_gt hx)

/-- Reparametrize whole lines by two increasing functions that agree at both
ends. Removing their corresponding marked points leaves identical images. -/
private theorem compare_lines {g : Plane → ℝ} (hg : Continuous g)
    {A B : Lines → ℝ} (as : ContDiff ℝ ∞ A) (bs : ContDiff ℝ ∞ B)
    (ad : ∀ q ∈ offGraph 0, 0 < deriv (fun x => A (x,q.2)) q.1)
    (bd : ∀ q ∈ offGraph g, 0 < deriv (fun x => B (x,q.2)) q.1)
    (marks : ∀ z : Plane, B (g z,0,z) = A (0,0,z))
    (ends : ∀ q : Lines, 5 ≤ |q.1| → A q = B q) :
    ∃ e : Coord (offGraph g) (offGraph 0), ∀ q ∈ offGraph g, A q = B q → e.f q = q := by
  let lift (H : Lines → ℝ) (q : Lines) : Lines := (H q,q.2)
  have mono {H : Lines → ℝ} {k : Plane → ℝ} (hs : ContDiff ℝ ∞ H)
      (hd : ∀ q ∈ offGraph k, 0 < deriv (fun x => H (x,q.2)) q.1) (p : Transverse) :
      StrictMono (fun x : ℝ => H (x,p)) :=
    strictMono_off_point (a := k p.2) (by fun_prop) (fun x hx => hd (x,p) (Or.inr hx))
  have inj {H : Lines → ℝ} (h : ∀ p : Transverse, StrictMono (fun x : ℝ => H (x,p))) :
      Injective (lift H) := by
    rintro ⟨x,p⟩ ⟨y,q⟩ he
    obtain ⟨e,rfl⟩ := Prod.mk.inj he
    rw [(h p).injective e]
  have im {H L : Lines → ℝ} {k j : Plane → ℝ}
      (mh : ∀ p : Transverse, StrictMono (fun x : ℝ => H (x,p)))
      (cl : Continuous L) (he : ∀ q : Lines, 5 ≤ |q.1| → H q = L q)
      (hm : ∀ z : Plane, H (k z,0,z) = L (j z,0,z)) :
      lift H '' offGraph k ⊆ lift L '' offGraph j := by
    rintro _ ⟨⟨x,y,z⟩,hx,rfl⟩
    let lo := min x (-5)
    let hi := max x 5
    have hlo : lo ≤ x := min_le_left _ _
    have hhi : x ≤ hi := le_max_left _ _
    have elo := he (lo,y,z) (le_abs.mpr (Or.inr (show 5 ≤ -lo by dsimp [lo]; linarith [min_le_right x (-5)])))
    have ehi := he (hi,y,z) (le_abs.mpr (Or.inl (le_max_right _ _)))
    have hc : Continuous (fun s : ℝ => L (s,y,z)) := by fun_prop
    obtain ⟨s,_,es⟩ := intermediate_value_Icc (hlo.trans hhi) hc.continuousOn
      (show H (x,y,z) ∈ Icc (L (lo,y,z)) (L (hi,y,z)) by
        rw [← elo, ← ehi]; exact ⟨(mh _).monotone hlo, (mh _).monotone hhi⟩)
    refine ⟨(s,y,z), ?_, Prod.ext es rfl⟩
    by_cases hy : y = 0
    · subst y
      refine Or.inr (fun hs => ?_)
      change s = j z at hs
      subst s
      exact (hx.resolve_left (not_not_intro rfl)) ((mh (0,z)).injective (es.symm.trans (hm z).symm))
    · exact Or.inl hy
  have ma := mono as ad
  have mb := mono bs bd
  have eqim := (im mb as.continuous (fun q h => (ends q h).symm) marks).antisymm
    (im ma bs.continuous ends fun z => (marks z).symm)
  let ca := Coord.ofRegular (lift A) (open_offGraph continuous_const) (inj ma).injOn
    (fun q h => line_regular as q (ad q h)) rfl
  let cb := Coord.ofRegular (lift B) (open_offGraph hg) (inj mb).injOn
    (fun q h => line_regular bs q (bd q h)) eqim
  refine ⟨cb.trans ca.symm, fun q h e => ?_⟩
  change ca.g (lift B q) = q
  have hx : lift A q = lift B q := Prod.ext e rfl
  have hm := cb.fm h
  obtain ⟨p,hp,ep⟩ := hm
  have pq := inj ma (ep.trans hx.symm)
  subst p
  rw [← hx]
  exact ca.left hp

/-- A continuous graph in the plane y=0 can be moved to x=0 by smooth
coordinates on its complement. The change has support in any prescribed
open neighborhood of the intervening segments. -/
theorem straighten_graph (g : Plane → ℝ) (hg : Continuous g)
    (hb : ∀ z, g z ∈ Icc 0 3) (O : Set Lines) (ho : IsOpen O)
    (hseg : ∀ z x, x ∈ Icc 0 (g z) → (x,0,z) ∈ O)
    (hbound : ∀ q ∈ O, |q.1| < 5) :
    ∃ e : Coord (offGraph g) (offGraph 0), ∀ q ∈ offGraph g, q ∉ O → e.f q = q := by
  let S : Set Lines := {q | q.2.1 = 0 ∧ 0 ≤ q.1 ∧ q.1 ≤ g q.2.2}
  have closedS : IsClosed S :=
    (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const).inter
      ((isClosed_le continuous_const continuous_fst).inter
        (isClosed_le continuous_fst (hg.comp (continuous_snd.comp continuous_snd))))
  have sub : S ⊆ O := by rintro ⟨x,y,z⟩ ⟨(hy : y = 0),h⟩; subst y; exact hseg _ _ h
  obtain ⟨c,cs,cr,co,ce⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) ho closedS sub
  obtain ⟨B,bs,bz,bd⟩ := defining_function g hg hb
  let k (q : Lines) := Real.smoothTransition (4*c q - 2)
  let w (q : Lines) := Real.smoothTransition (4*(1-c q))
  have ks : ContDiff ℝ ∞ k := by dsimp [k]; fun_prop
  have ws : ContDiff ℝ ∞ w := by dsimp [w]; fun_prop
  let d (q : Lines) := w q * (1 + (partialX k q)^2 + q.1^2 + (B q)^2) + q.2.1^2
  have dk := partialX_smooth ks
  have ds : ContDiff ℝ ∞ d := by dsimp [d]; fun_prop (disch := exact partialX_smooth ks)
  have kz {q : Lines} (hq : q ∉ O) : k q = 0 := by
    rw [← co] at hq
    simp [k,notMem_support.mp hq,Real.smoothTransition.zero_of_nonpos]
  let F (G : Lines → ℝ) (q : Lines) := primitive 0 d q + k q * G q
  have fs {G : Lines → ℝ} (gs : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (F G) :=
    (primitive_smooth ds 0).add (ks.mul gs)
  have fd {G : Lines → ℝ} (gs : ContDiff ℝ ∞ G) (q : Lines)
      (hG : G q = q.1 ∨ G q = B q)
      (hn : 0 ≤ partialX G q) (hp : q.2.1 = 0 → 0 < partialX G q) :
      0 < deriv (fun x => F G (x,q.2)) q.1 := by
    have de := (primitive_deriv ds.continuous 0 q.1 q.2).add
      ((partialX_deriv ks q.1 q.2).mul (partialX_deriv gs q.1 q.2))
    apply lt_of_lt_of_eq _ de.deriv.symm
    change 0 < d q + (partialX k q * G q + k q * partialX G q)
    have hk : 0 ≤ k q := Real.smoothTransition.nonneg _
    have hw : 0 ≤ w q := Real.smoothTransition.nonneg _
    by_cases hc : 3/4 < c q
    · have ev : k =ᶠ[𝓝 q] fun _ => (1:ℝ) := by
        filter_upwards [cs.continuous.continuousAt (Ioi_mem_nhds hc)] with t ht
        change 3/4 < c t at ht
        exact Real.smoothTransition.one_of_one_le (by linarith)
      have der : partialX k q = 0 := by simp [partialX,ev.fderiv_eq]
      rw [der,ev.self_of_nhds,zero_mul,zero_add,one_mul]
      have dd : 0 ≤ w q * (1 + (partialX k q)^2 + q.1^2 + (B q)^2) := by positivity
      dsimp only [d]
      by_cases h : q.2.1 = 0
      · linarith [hp h,sq_nonneg q.2.1]
      · linarith [sq_pos_of_ne_zero h]
    · have hw1 : w q = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      dsimp only [d]
      rw [hw1, one_mul]
      have hn' := mul_nonneg hk hn
      rcases hG with h | h <;> rw [h] <;>
        nlinarith [sq_nonneg (partialX k q + q.1),sq_nonneg (partialX k q + B q),
          sq_nonneg (partialX k q),sq_nonneg q.1,sq_nonneg (B q),sq_nonneg q.2.1]
  have db (q : Lines) : 0 ≤ partialX B q := by
    by_cases h : q.1 = g q.2.2
    · have ev : ∀ᶠ x in 𝓝[≠] q.1, 0 ≤ partialX B (x,q.2) := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        rw [← (partialX_deriv bs x q.2).deriv]
        exact (bd _ _ (h ▸ hx : x ≠ g q.2.2)).le
      exact le_of_tendsto_of_tendsto tendsto_const_nhds
        (((partialX_smooth bs).continuous.comp (continuous_id.prodMk continuous_const)).continuousAt.continuousWithinAt) ev
    · rw [← (partialX_deriv bs q.1 q.2).deriv]
      exact (bd _ _ h).le
  have dA (q : Lines) : partialX (Prod.fst : Lines → ℝ) q = 1 := by rw [partialX,hasFDerivAt_fst.fderiv]; rfl
  have hit (z : Plane) : primitive 0 d (g z,0,z) = 0 := by
    apply primitive_zero
    rw [uIcc_of_le (hb z).1]
    intro t ht
    have h := (ce (t,0,z)).mp (show (t,0,z) ∈ S from ⟨rfl,ht⟩)
    simp [d,w,h]
  have agree (q : Lines) (h : q ∉ O) : F Prod.fst q = F B q := by simp [F,kz h]
  obtain ⟨e,ef⟩ := compare_lines hg (fs contDiff_fst) (fs bs)
    (fun q _ => fd contDiff_fst q (Or.inl rfl) (by rw [dA]; norm_num)
      (fun _ => by rw [dA]; norm_num))
    (fun q h => fd bs q (Or.inr rfl) (db q) (fun hy => by
      rw [← (partialX_deriv bs q.1 q.2).deriv]
      exact bd _ _ (h.resolve_left (not_not_intro hy))))
    (fun z => by
      have bz' : B (g z,0,z) = 0 := bz (0,z)
      simp only [F,hit,bz',mul_zero,add_zero]
      simp [primitive])
    (fun q h => agree q (fun hq => (hbound _ hq).not_ge h))
  exact ⟨e,fun q hq hoq => ef q hq (agree _ hoq)⟩

end
end Submission.Obl.Piccirillo__cancelHandleAtMeridianFiber
