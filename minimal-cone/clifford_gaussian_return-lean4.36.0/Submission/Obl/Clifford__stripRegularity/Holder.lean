import Submission.Obl.Clifford__stripRegularity.Dyadic

/-! Local Hölder control at order n. We use exponent 1/3. -/
open Filter Set Metric
open scoped ContDiff Topology
open Submission.Lib.CliffordElliptic
noncomputable section
namespace Submission.Obl.Clifford__stripRegularity

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {x : E} {f f' : E → F} {g : E → G} {n : ℕ}

def dir (f : E → F) (v x : E) := fderiv ℝ f x v

def Reg : ℕ → (E → F) → E → Prop
| 0, f, x => ContDiffAt ℝ 0 f x ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ U ∈ 𝓝 x,
    ∀ s ∈ Ioc (0:ℝ) 1, ∀ y ∈ U, ∀ z ∈ U, ‖y-z‖ ≤ s^3 → ‖f y - f z‖ ≤ C*s
| n+1, f, x => ContDiffAt ℝ (n+1 : ℕ) f x ∧ ∀ v, Reg n (dir f v) x

theorem Reg.cd (h : Reg n f x) : ContDiffAt ℝ n f x := by
  cases n with
  | zero => rw [Reg] at h; simpa using h.1
  | succ n => rw [Reg] at h; exact h.1

theorem Reg.congr (h : Reg n f x) (he : f' =ᶠ[𝓝 x] f) : Reg n f' x := by
  induction n generalizing F with
  | zero =>
    rw [Reg] at h ⊢
    obtain ⟨hc,C,hC,U,hU,hh⟩ := h
    refine ⟨hc.congr_of_eventuallyEq he,C,hC,_,inter_mem hU he,fun s hs y hy z hz hyz => ?_⟩
    change _ ∧ f' y = f y at hy
    change _ ∧ f' z = f z at hz
    rw [hy.2,hz.2]
    exact hh s hs y hy.1 z hz.1 hyz
  | succ n ih =>
    rw [Reg] at h ⊢
    exact ⟨h.1.congr_of_eventuallyEq he,fun v => ih (h.2 v)
      ((he.fderiv (𝕜 := ℝ)).mono fun y hy => DFunLike.congr_fun hy v)⟩

theorem dir_cd (h : ContDiffAt ℝ (n+1 : ℕ) f x) (v : E) :
    ContDiffAt ℝ n (dir f v) x :=
  (h.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem reg_of_cd (h : ContDiffAt ℝ (n+1 : ℕ) f x) : Reg n f x := by
  induction n generalizing f with
  | zero =>
    rw [Reg]
    obtain ⟨K,U,hU,hh⟩ := (show ContDiffAt ℝ 1 f x by simpa using h).exists_lipschitzOnWith
    refine ⟨h.of_le bot_le,K,K.coe_nonneg,U,hU,fun s hs y hy z hz hyz => ?_⟩
    exact (hh.norm_sub_le hy hz).trans (mul_le_mul_of_nonneg_left
      (hyz.trans (pow_le_of_le_one hs.1.le hs.2 (by decide))) K.coe_nonneg)
  | succ n ih =>
    rw [Reg]
    exact ⟨h.of_le (by simp),fun v => ih (dir_cd h v)⟩

theorem Reg.prod (hf : Reg n f x) (hg : Reg n g x) :
    Reg n (fun y => (f y,g y)) x := by
  induction n generalizing f g with
  | zero =>
    rw [Reg] at hf hg ⊢
    obtain ⟨hc,C,hC,U,hU,hh⟩ := hf
    obtain ⟨hc',D,hD,V,hV,hh'⟩ := hg
    refine ⟨hc.prodMk hc', max C D, le_max_of_le_left hC,U ∩ V,
      inter_mem hU hV,fun s hs y hy z hz hyz => ?_⟩
    rw [Prod.norm_def,max_mul_of_nonneg _ _ hs.1.le]
    exact max_le_max (hh _ hs _ hy.1 _ hz.1 hyz) (hh' _ hs _ hy.2 _ hz.2 hyz)
  | succ n ih =>
    rw [Reg] at hf hg ⊢
    refine ⟨hf.1.prodMk hg.1,fun v => (ih (hf.2 v) (hg.2 v)).congr ?_⟩
    filter_upwards [hf.1.eventually (by simp),hg.1.eventually (by simp)] with y h h'
    unfold dir
    rw [((h.differentiableAt (by simp)).hasFDerivAt.prodMk
      (h'.differentiableAt (by simp)).hasFDerivAt).fderiv]
    rfl

theorem Reg.comp {P : F → G} (h : Reg n f x) (hp : ContDiffAt ℝ (n+1 : ℕ) P (f x)) :
    Reg n (P ∘ f) x := by
  induction n generalizing F G with
  | zero =>
    rw [Reg] at h ⊢
    obtain ⟨hc,C,hC,U,hU,hh⟩ := h
    obtain ⟨K,V,hV,hl⟩ := (show ContDiffAt ℝ 1 P (f x) by simpa using hp).exists_lipschitzOnWith
    refine ⟨(hp.of_le bot_le).comp x hc,K*C,by positivity,_,inter_mem hU (hc.continuousAt hV),
      fun s hs y hy z hz hyz => ?_⟩
    rw [mul_assoc]
    exact (hl.norm_sub_le (show f y ∈ V from hy.2) (show f z ∈ V from hz.2)).trans
      (mul_le_mul_of_nonneg_left (hh _ hs _ hy.1 _ hz.1 hyz) K.coe_nonneg)
  | succ n ih =>
    rw [Reg] at h ⊢
    refine ⟨(hp.of_le (by simp)).comp x h.1,fun v => ?_⟩
    have h1 := (reg_of_cd h.1).prod (h.2 v)
    have h2 : ContDiffAt ℝ (n+1 : ℕ)
        (fun z : F × F => fderiv ℝ P z.1 z.2) (f x,dir f v x) :=
      ((hp.fderiv_right (m := (n+1 : ℕ)) (by simp)).comp (f := Prod.fst) (f x,dir f v x) contDiffAt_fst).clm_apply contDiffAt_snd
    apply (ih h1 h2).congr
    filter_upwards [h.1.eventually (by simp),
      h.1.continuousAt.eventually (hp.eventually (by simp))] with y hy hy'
    unfold dir
    rw [fderiv_comp y (hy'.differentiableAt (by simp)) (hy.differentiableAt (by simp))]
    rfl

theorem Reg.sub (hf : Reg n f x) (hh : Reg n f' x) : Reg n (fun z => f z - f' z) x :=
  (hf.prod hh).comp (P := fun z : F × F => z.1-z.2) (by fun_prop)

theorem Reg.app {a : E → F →L[ℝ] G} (ha : Reg n a x) (hf : Reg n f x) :
    Reg n (fun z => a z (f z)) x :=
  (ha.prod hf).comp (P := fun z : (F →L[ℝ] G) × F => z.1 z.2) (by fun_prop)

theorem Reg.sum {ι : Type} {s : Finset ι} {p : ι → E → F}
    (hp : ∀ i ∈ s, Reg n (p i) x) : Reg n (fun y => ∑ i ∈ s, p i y) x := by
  classical
  induction s using Finset.induction with
  | empty => simp; exact reg_of_cd contDiffAt_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((hp a (by simp)).prod (ih fun i hi => hp i (by simp [hi]))).comp
      (P := fun z : F × F => z.1+z.2) (by fun_prop)

variable [FiniteDimensional ℝ E]
open ContinuousLinearMap

omit [NormedAddCommGroup G] [NormedSpace ℝ G] in
theorem decomp (a : G → E →L[ℝ] F) :
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → E) (L : ι → F →L[ℝ] (E →L[ℝ] F)),
      a = fun y => ∑ i, L i (a y (b i)) := by
  let b := Module.finBasis ℝ E
  refine ⟨_,inferInstance,b,fun i => smulRightL ℝ E F ((b.coord i).toContinuousLinearMap),?_⟩
  ext y v
  rw [sum_apply]
  exact (show a y v = ∑ i, (b.repr v i) • a y (b i) by
    simpa only [map_sum,map_smul] using (congrArg (a y) (b.sum_repr v)).symm)

theorem clm_cd {a : G → E →L[ℝ] F} {z : G} {m : WithTop ℕ∞}
    (h : ∀ v, ContDiffAt ℝ m (fun y => a y v) z) : ContDiffAt ℝ m a z := by
  obtain ⟨ι,hi,b,L,he⟩ := decomp a
  rw [he]
  exact ContDiffAt.sum (fun i _ => (L i).contDiff.contDiffAt.comp z (h (b i)))

theorem clm_reg {a : G → E →L[ℝ] F} {z : G}
    (h : ∀ v, Reg n (fun y => a y v) z) : Reg n a z := by
  obtain ⟨ι,hi,b,L,he⟩ := decomp a
  rw [he]
  exact Reg.sum (p := fun i y => L i (a y (b i)))
    (fun i _ => (h (b i)).comp (L i).contDiff.contDiffAt)

theorem Reg.df (h : Reg (n+1) f x) : Reg n (fderiv ℝ f) x :=
  clm_reg (by rw [Reg] at h; exact h.2)

omit [FiniteDimensional ℝ E] in
theorem cd_succ (h : ContDiffAt ℝ 1 f x) (hd : ContDiffAt ℝ n (fderiv ℝ f) x) :
    ContDiffAt ℝ (n+1 : ℕ) f x := by
  rw [Nat.cast_add,Nat.cast_one,contDiffAt_succ_iff_hasFDerivAt]
  exact ⟨_,⟨_,h.eventually (by simp),fun _ hy =>
    (show ContDiffAt ℝ 1 f _ from hy).differentiableAt one_ne_zero |>.hasFDerivAt⟩,hd⟩

omit [FiniteDimensional ℝ E] in
theorem reg_succ (h : ContDiffAt ℝ 1 f x) (hd : Reg n (fderiv ℝ f) x) :
    Reg (n+1) f x := by
  rw [Reg]
  exact ⟨cd_succ h hd.cd,fun v => hd.app (reg_of_cd contDiffAt_const)⟩

omit [FiniteDimensional ℝ E] in
theorem osc_global (hk : HasCompactSupport f) (hr : ∀ x, Reg 0 f x) :
    ∃ C, 0 ≤ C ∧ Osc 3 C f := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous
    (continuous_iff_continuousAt.mpr fun x => (hr x).cd.continuousAt)
  have hb := (norm_nonneg _).trans (hB 0)
  let P := fun S : Set E => ∃ C, 0 ≤ C ∧ ∀ y ∈ S,
    ∀ s ∈ Ioc (0:ℝ) 1, ∀ z, ‖y-z‖ ≤ s^3 → ‖f y - f z‖ ≤ C*s
  have h : P (tsupport f) := by
    refine hk.isCompact.induction_on (p := P) ?_ ?_ ?_ ?_
    · exact ⟨0,le_rfl,by simp⟩
    · rintro S T h ⟨C,hC,h'⟩
      exact ⟨C,hC,fun y hy => h' y (h hy)⟩
    · rintro S T ⟨C,hC,h'⟩ ⟨D,hD,h''⟩
      refine ⟨max C D,le_max_of_le_left hC,fun y hy s hs z hz => ?_⟩
      rcases hy with hy|hy
      · exact (h' _ hy s hs z hz).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hs.1.le)
      · exact (h'' _ hy s hs z hz).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hs.1.le)
    · intro a _
      have hh := hr a
      rw [Reg] at hh
      obtain ⟨_,C,hC,U,hU,hu⟩ := hh
      obtain ⟨r,hr',hrU⟩ := Metric.mem_nhds_iff.mp hU
      have hp : 0 < r/2 := by positivity
      refine ⟨ball a (r/2),nhdsWithin_le_nhds (ball_mem_nhds a hp),
        max C ((B+B)/(r/2)),le_max_of_le_left hC,fun y hy s hs z hz => ?_⟩
      rw [max_mul_of_nonneg _ _ hs.1.le]
      rcases lt_or_ge s (r/2) with hs'|hs'
      · apply le_max_of_le_left
        have hzy := hz.trans (pow_le_of_le_one hs.1.le hs.2 (by decide))
        rw [← dist_eq_norm,dist_comm] at hzy
        have hya := mem_ball.mp hy
        exact hu s hs y (hrU (ball_subset_ball (by linarith) hy)) z
          (hrU (mem_ball.mpr (by linarith [dist_triangle z y a]))) hz
      · apply le_max_of_le_right
        refine (norm_sub_le_of_le (hB _) (hB _)).trans ?_
        rw [div_mul_eq_mul_div,le_div_iff₀ hp]
        exact mul_le_mul_of_nonneg_left hs' (by positivity)
  obtain ⟨C,hC,hh⟩ := h
  refine ⟨C,hC,fun s hs y z hz => ?_⟩
  by_cases hy : y ∈ tsupport f
  · exact hh y hy _ hs _ hz
  by_cases hz' : z ∈ tsupport f
  · rw [norm_sub_rev]; rw [norm_sub_rev] at hz
    exact hh z hz' _ hs _ hz
  rw [image_eq_zero_of_notMem_tsupport hy,image_eq_zero_of_notMem_tsupport hz',sub_self,norm_zero]
  exact mul_nonneg hC hs.1.le

end Submission.Obl.Clifford__stripRegularity
