import Submission.Lib.CliffordElliptic.Bernstein

/-! The estimate for quasilinear equations, normalised secants and Jacobi fields. -/
open Set Filter Metric
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile
noncomputable section
namespace Submission.Lib.CliffordElliptic

variable {I E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem partial_smooth {f : ℝ × F → G} {x : ℝ × F} (hf : ContDiffAt ℝ ∞ f x) (k : ℕ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × F => iteratedFDeriv ℝ k (fun y => f (p.1,y)) p.2) x := by
  induction k generalizing G with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ F G).symm.contDiff.contDiffAt.comp x hf
  | succ k ih =>
    let g := fun p : ℝ × F => fderiv ℝ (fun y => f (p.1,y)) p.2
    have hg : ContDiffAt ℝ ∞ g x := by
      apply ContDiffAt.fderiv (f := fun (p : ℝ × F) y => f (p.1,y)) (n := ∞)
        _ contDiffAt_snd (by simp)
      exact hf.comp (x,x.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have h := (continuousMultilinearCurryRightEquiv' ℝ k F G).symm.contDiff.contDiffAt.comp x (ih hg)
    simp only [iteratedFDeriv_succ_eq_comp_right]
    exact h

theorem increment {r : ℝ} {S : Set F} {g : ℝ × F → G}
    (hs : IsCompact S) (hr : 0 < r) (hg : ∀ p ∈ Icc 0 r ×ˢ S, ContDiffAt ℝ ∞ g p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 r, ∀ x ∈ S, ‖g (t,x) - g (0,x)‖ ≤ C * ‖t‖ := by
  obtain ⟨C,hC⟩ := ((show IsCompact (Icc 0 r) from isCompact_Icc).prod hs).exists_bound_of_continuousOn
    (f := fderiv ℝ g) (fun p hp => (deriv_smooth (hg p hp)).continuousAt.continuousWithinAt)
  refine ⟨max C 0,le_max_right _ _,fun t ht x hx => ?_⟩
  have h := ((convex_Icc (0:ℝ) r).prod (convex_singleton (𝕜 := ℝ) x)).norm_image_sub_le_of_norm_fderiv_le
    (s := Icc 0 r ×ˢ ({x} : Set F)) (f := g) (𝕜 := ℝ) (fun p hp => (hg p ⟨hp.1,(singleton_subset_iff.mpr hx) hp.2⟩).differentiableAt (by simp))
    (fun p hp => hC _ ⟨hp.1,(singleton_subset_iff.mpr hx) hp.2⟩)
    (x := (0,x)) (y := (t,x)) ⟨⟨le_rfl,hr.le⟩,rfl⟩ ⟨ht,rfl⟩
  simp only [Prod.mk_sub_mk,sub_zero,sub_self,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))


theorem secant {e : I → ℝ} {r : ℝ} {S : Set F} {f : ℝ × F → ℝ}
    (hs : IsCompact S) (he : ∀ i, 0 < e i ∧ e i ≤ r) (hr : 0 < r)
    (hf : ∀ t ∈ Icc 0 r, ∀ x ∈ S, ContDiffAt ℝ ∞ f (t,x))
    (hz : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, f (0,y) = 0) (n : ℕ) :
    UJ S n (fun i => (e i)⁻¹ • (fun x => f (e i,x))) := by
  have sm (i) (x) (hx : x ∈ S) : ContDiffAt ℝ ∞ (fun y => f (e i,y)) x :=
    (hf _ ⟨(he i).1.le,(he i).2⟩ x hx).comp x (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨fun i x hx => (sm i x hx).const_smul (e i)⁻¹,fun k hk => ?_⟩
  let g := fun p : ℝ × F => iteratedFDeriv ℝ k (fun y => f (p.1,y)) p.2
  have hg (p) (hp : p ∈ Icc 0 r ×ˢ S) : ContDiffAt ℝ ∞ g p :=
    partial_smooth (hf _ hp.1 _ hp.2) k
  obtain ⟨C,hC,hC'⟩ := increment hs hr hg
  refine ⟨C,hC,fun i x hx => ?_⟩
  have h := hC' (e i) ⟨(he i).1.le,(he i).2⟩ x hx
  have hz' : g (0,x) = 0 := by
    have he' : (fun y => f (0,y)) =ᶠ[𝓝 x] (0 : F → ℝ) := hz x hx
    exact ((he'.iteratedFDeriv ℝ k).self_of_nhds).trans (by simp)
  rw [hz',sub_zero] at h
  rw [iteratedFDeriv_const_smul_apply ((sm i x hx).of_le (by simp)),norm_smul,norm_inv]
  simp only [Pi.one_apply,mul_one]
  exact (inv_mul_le_iff₀ (norm_pos_iff.mpr (he i).1.ne')).mpr
    (h.trans (le_of_eq (mul_comm _ _)))

abbrev OneJet (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := ℝ × Dual E
abbrev Args (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E × ℝ × OneJet E
abbrev State (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := ℝ × Args E

def oneJet (u : E → ℝ) (x : E) : OneJet E := (u x,fderiv ℝ u x)
def args (u : E → ℝ) (t : ℝ) (x : E) : Args E := (x,t,oneJet u x)

structure Eqn (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  A : State E → Symb E
  B : State E → ℝ

namespace Eqn
variable (q : Eqn E)
def point (p : State E) : State E :=
  (p.1^2,p.2.1,p.2.2.1,p.1 • p.2.2.2)
def mat (p : State E) := q.A (point p)
def low (p : State E) := -q.B (point p)

def eval (l : ℝ) (x : E) (t : ℝ) (j : OneJet E) (B : Hess E) :=
  q.A (l,x,t,j) B + q.B (l,x,t,j)

structure Regular (U : Set E) (r : ℝ) : Prop where
  pos : 0 < r
  sm : ∀ p : State E, p.2.1 ∈ U → |p.2.2.2.1| ≤ r →
    ContDiffAt ℝ ∞ q.A p ∧ ContDiffAt ℝ ∞ q.B p
  ell : ∀ p : State E, p.2.1 ∈ U → |p.2.2.2.1| ≤ r → 0 ≤ p.1 → Ell (q.A p)
  base : ∀ x ∈ U, ∀ t, q.B (0,x,t,0) = 0

variable {q} {U K : Set E} {r : ℝ} {e t : I → ℝ} {u v : I → E → ℝ} {n : ℕ}

theorem J_wt {f : I → E → F} (h : UJ K n f) (u : I → E → ℝ) :
    J K n (weight u n) f := h.weaken le_rfl (fun _ _ _ _ _ => wt_one ..)

theorem J_jet (hn : 4 ≤ n) (h : UJ K (n-1) u) :
    J K n (weight u n) (fun i => oneJet (u i)) := by
  have h₁ := weighted h hn
  have h₂ : J K n (weight u n) u :=
    h₁.weaken (by omega) (fun j _ i x _ => wt_mono u n (by omega) i x)
  exact h₂.pair (by simpa only [Nat.add_sub_cancel] using h₁.diff (m := n) le_rfl)

theorem wt_comp {f : I → E → F} {b : I → F → G} {S : Set F} (hn : 4 ≤ n)
    (h : J K n (weight u n) f) (hb : UJ S n b) (hm : ∀ i, MapsTo (f i) K S) :
    J K n (weight u n) (fun i => b i ∘ f i) :=
  h.compose hb hm (fun _ _ _ => wt_one ..) (fun a d had i x _ =>
    (wt_mul u hn a d (by omega) i x).trans (wt_mono u n (by omega) i x))

structure Family (U : Set E) (u : I → E → ℝ) : Prop where
  sm : ∀ K, IsCompact K → K ⊆ U → UJ K 3 u
  small : ∀ i, ∀ x ∈ U, |u i x| ≤ 1

theorem point_ok (p : State E) (hp : p.1 ∈ Icc 0 r) (hx : |p.2.2.2.1| ≤ 1) :
    |(point p).2.2.2.1| ≤ r := by
  change |p.1 * p.2.2.2.1| ≤ r
  rw [abs_mul, abs_of_nonneg hp.1]
  exact (mul_le_of_le_one_right hp.1 hx).trans hp.2

theorem smooth_point (p : State E) : ContDiffAt ℝ ∞ point p := by unfold point; fun_prop

variable [FiniteDimensional ℝ E]

theorem arg_compact (h : Family U u) (ht : ∀ i, t i ∈ Icc (0:ℝ) 1)
    (hk : IsCompact K) (hs : K ⊆ U) :
    ∃ S : Set (Args E), IsCompact S ∧ (∀ i, MapsTo (args (u i) (t i)) K S) ∧
      ∀ p ∈ S, p.1 ∈ U ∧ |p.2.2.1| ≤ 1 := by
  obtain ⟨C,_,hb⟩ := UJ.bound ((h.sm K hk hs).diff (m := 0) (by decide)) 0 le_rfl
  refine ⟨K ×ˢ Icc 0 1 ×ˢ Icc (-1) 1 ×ˢ closedBall 0 C,
    hk.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall ..))),
    fun i x hx => ⟨hx,ht i,abs_le.mp (h.small i x (hs hx)),?_⟩,
    fun p hp => ⟨hs hp.1,abs_le.mpr hp.2.2.1⟩⟩
  change fderiv ℝ (u i) x ∈ closedBall 0 C
  simpa [mem_closedBall] using hb i x hx

omit [FiniteDimensional ℝ E] in
theorem mat_sm (hq : q.Regular U r) {p : State E} (he : p.1 ∈ Icc 0 r)
    (hx : p.2.1 ∈ U ∧ |p.2.2.2.1| ≤ 1) :
    ContDiffAt ℝ ∞ q.mat p ∧ ContDiffAt ℝ ∞ q.low p ∧ Ell (q.mat p) := by
  have h := hq.sm (point p) hx.1 (point_ok _ he hx.2)
  exact ⟨h.1.comp p (smooth_point p),(h.2.comp p (smooth_point p)).neg,
    hq.ell (point p) hx.1 (point_ok _ he hx.2) (sq_nonneg _)⟩

def principal (q : Eqn E) (e t : I → ℝ) (u : I → E → ℝ) :=
  fun i x => q.mat (e i,args (u i) (t i) x)

theorem principal_uniform (hq : q.Regular U r) (h : Family U u)
    (he : ∀ i, 0 < e i ∧ e i ≤ r) (ht : ∀ i, t i ∈ Icc (0:ℝ) 1)
    (hk : IsCompact K) (hs : K ⊆ U) : ∃ c, Uniform (q.principal e t u) K c := by
  obtain ⟨S,hS,hm,hp⟩ := arg_compact h ht hk hs
  apply uniform_of_compact (S := q.mat '' (Icc 0 r ×ˢ S))
  · exact (isCompact_Icc.prod hS).image_of_continuousOn fun p hp' =>
      (mat_sm hq hp'.1 (hp _ hp'.2)).1.continuousAt.continuousWithinAt
  · rintro _ ⟨p,hp',rfl⟩
    exact (mat_sm hq hp'.1 (hp _ hp'.2)).2.2
  · exact fun i x hx => ⟨(e i,_),⟨⟨(he i).1.le,(he i).2⟩,hm i hx⟩,rfl⟩

theorem solution (ho : IsOpen U) (hq : q.Regular U r) (h : Family U u)
    (he : ∀ i, 0 < e i ∧ e i ≤ r) (ht : ∀ i, t i ∈ Icc (0:ℝ) 1)
    (heq : ∀ i, ∀ x ∈ U, q.eval (e i ^ 2) x (t i) (e i • oneJet (u i) x)
      (e i • dd (u i) x) = 0) (n : ℕ) : ∀ K, IsCompact K → K ⊆ U → UJ K n u := by
  apply bootstrap (A := q.principal e t u) ho h.sm
  intro K hk hs m hm h'
  obtain ⟨S,hS,hM,hp⟩ := arg_compact h ht hk hs
  have hj : J K m (weight u m) (fun i => args (u i) (t i)) :=
    (J_wt (UJ.fixed I m hk (fun _ _ => contDiffAt_id)) u).pair
      ((J_wt (UJ.param K m isCompact_Icc ht) u).pair (J_jet hm h'))
  have hep (i) : e i ∈ Icc 0 r := ⟨(he i).1.le,(he i).2⟩
  have hmat : UJ (Icc 0 r ×ˢ S) m (fun _ : I => q.mat) :=
    UJ.fixed I m (isCompact_Icc.prod hS) (fun p hp' => (mat_sm hq hp'.1 (hp _ hp'.2)).1)
  refine ⟨principal_uniform hq h he ht hk hs,wt_comp hm
    ((J_wt (UJ.param K m isCompact_Icc hep) u).pair hj) hmat
    (fun i _ hx => ⟨hep i,hM i hx⟩),?_⟩
  have hb := secant (f := q.low) hS he hq.pos
    (fun s h₁ p h₂ => (mat_sm hq (p := (s,p)) h₁ (hp _ h₂)).2.1) (by
      intro p hp'
      filter_upwards [continuousAt_fst.eventually (ho.mem_nhds (hp _ hp').1)] with y hy
      simp [low,point,hq.base _ hy]) m
  apply (wt_comp hm hj hb hM).congr
  intro i x hx
  filter_upwards [ho.mem_nhds (hs hx)] with y hy
  have ht' := heq i y hy
  unfold eval at ht'
  rw [map_smul,smul_eq_mul] at ht'
  change _ = (e i)⁻¹ * (-q.B (e i ^ 2,y,t i,e i • oneJet (u i) y))
  rw [← eq_neg_of_add_eq_zero_left ht',inv_mul_cancel_left₀ (he i).1.ne']
  rfl

end Eqn
end Submission.Lib.CliffordElliptic
