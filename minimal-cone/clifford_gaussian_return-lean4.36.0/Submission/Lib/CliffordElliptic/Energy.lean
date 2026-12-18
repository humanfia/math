import Submission.Lib.CliffordElliptic.Commute

/-! Sums of squares and a differential inequality for the energy of a jet. -/
open Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
noncomputable section
namespace Submission.Lib.CliffordElliptic

variable {I E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : E} {f g : E → ℝ}

theorem dd_mul (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    dd (fun y => f y * g y) x =
      f x • dd g x + (fderiv ℝ f x).smulRight (fderiv ℝ g x) +
      (g x • dd f x + (fderiv ℝ g x).smulRight (fderiv ℝ f x)) := by
  have he : fderiv ℝ (fun y => f y * g y) =ᶠ[𝓝 x]
      f • fderiv ℝ g + g • fderiv ℝ f := by
    filter_upwards [near_diff hf,near_diff hg] with _ h h' using fderiv_fun_mul h h'
  rw [dd,he.fderiv_eq]
  exact ((((hf.differentiableAt (by simp)).hasFDerivAt).smul
    ((deriv_smooth hg).differentiableAt (by simp)).hasFDerivAt).add
    (((hg.differentiableAt (by simp)).hasFDerivAt).smul
    ((deriv_smooth hf).differentiableAt (by simp)).hasFDerivAt)).fderiv

theorem op_sum {α : Type} (S : Finset α) {f : α → E → ℝ}
    (hf : ∀ i ∈ S, ContDiffAt ℝ ∞ (f i) x) (A : E → Symb E) :
    op A (fun y => ∑ i ∈ S, f i y) x = ∑ i ∈ S, op A (f i) x := by
  have he : fderiv ℝ (fun y => ∑ i ∈ S, f i y) =ᶠ[𝓝 x]
      fun y => ∑ i ∈ S, fderiv ℝ (f i) y := by
    filter_upwards [S.eventually_all.mpr (fun i hi => near_diff (hf i hi))] with _ h
    exact fderiv_fun_sum h
  unfold op dd
  rw [he.fderiv_eq,fderiv_fun_sum
    (fun i hi => (deriv_smooth (hf i hi)).differentiableAt (by simp)),map_sum]

theorem op_add (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (A : E → Symb E) (t : ℝ) :
    op A (fun y => f y + t * g y) x = op A f x + t * op A g x := by
  have he : fderiv ℝ (fun y => f y + t * g y) =ᶠ[𝓝 x]
      fun y => fderiv ℝ f y + t • fderiv ℝ g y := by
    filter_upwards [near_diff hf,near_diff hg] with y h h'
    rw [fderiv_fun_add h (h'.const_mul _),fderiv_const_mul h']
  unfold op dd
  have h := (deriv_smooth hf).differentiableAt (by simp)
  have h' := (deriv_smooth hg).differentiableAt (by simp)
  rw [he.fderiv_eq,fderiv_fun_add h (h'.fun_const_smul t),fderiv_fun_const_smul h',
    map_add,map_smul,smul_eq_mul]

theorem coercive [FiniteDimensional ℝ F] {P : Type} [TopologicalSpace P] {S : Set P}
    (hs : IsCompact S) (q : P → F → ℝ)
    (hc : ∀ p ∈ S, ∀ z, ContinuousAt (fun x : P × F => q x.1 x.2) (p,z))
    (hq : ∀ p ∈ S, ∀ z, z ≠ 0 → 0 < q p z)
    (hh : ∀ p ∈ S, ∀ (a : ℝ) z, q p (a • z) = a^2 * q p z) :
    ∃ c : ℝ, 0 < c ∧ ∀ p ∈ S, ∀ z, c * ‖z‖^2 ≤ q p z := by
  have h := hs.prod (isCompact_sphere (0 : F) 1)
  obtain ⟨c,hc',hl⟩ := h.exists_forall_le' (f := fun x : P × F => q x.1 x.2)
    (fun x hx => (hc _ hx.1 _).continuousWithinAt)
    (fun x hx => hq _ hx.1 _ (by
      have := hx.2
      simp at this
      exact norm_ne_zero_iff.mp (by rw [this]; norm_num)))
  refine ⟨c,hc',fun p hp z => ?_⟩
  by_cases hz : z = 0
  · subst z
    simpa using le_of_eq (hh p hp 0 0).symm
  have hm : ‖‖z‖⁻¹ • z‖ = 1 := by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have h₁ : c ≤ q p (‖z‖⁻¹ • z) := hl (b := (p,_)) ⟨hp,by simpa⟩
  rw [hh p hp,inv_pow,← div_eq_inv_mul] at h₁
  exact (le_div_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz))).mp h₁

abbrev Tensor (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  E [×n]→L[ℝ] ℝ
abbrev ev {n : ℕ} (z : Fin n → E) : Dual (Tensor E n) :=
  ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℝ z

variable [FiniteDimensional ℝ E]
local instance tensorFinite (n : ℕ) : FiniteDimensional ℝ (Tensor E n) :=
  FiniteDimensional.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
    ContinuousMultilinearMap.toMultilinearMap_injective

theorem frame (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) :
    ∃ (S : Finset (Fin n → E)) (a b : ℝ), 0 < a ∧ 0 < b ∧
      (∀ z : Tensor E n, a * ‖z‖^2 ≤ ∑ j ∈ S, (ev j z)^2) ∧
      ∀ L : E →L[ℝ] Tensor E n, b * ‖L‖^2 ≤ ∑ j ∈ S, ‖(ev j).comp L‖^2 := by
  classical
  obtain ⟨S,hS⟩ := (isCompact_sphere (0 : Tensor E n) 1).elim_finite_subcover
    (fun v : Fin n → E => {z | ev v z ≠ 0})
    (fun v => isOpen_ne_fun (ev v).continuous continuous_const) (by
      intro z hz
      simp only [mem_iUnion,mem_ofPred_eq]
      by_contra! he
      have h : z = 0 := by ext v; exact he v
      simp [h] at hz)
  have hS' (z : Tensor E n) (hz : z ≠ 0) : ∃ v ∈ S, ev v z ≠ 0 := by
    have hm : ‖‖z‖⁻¹ • z‖ = 1 := by
      rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    obtain ⟨v,hv⟩ := mem_iUnion.mp (hS (by simpa using hm))
    obtain ⟨hv,he⟩ := mem_iUnion.mp hv
    refine ⟨v,hv,fun h => he ?_⟩
    simp [map_smul,h]
  obtain ⟨a,ha,ha'⟩ := coercive (isCompact_singleton (x := (0:ℝ)))
    (fun _ (z : Tensor E n) => ∑ j ∈ S, (ev j z)^2)
    (by intros; fun_prop) (by
      intro p hp z hz
      obtain ⟨v,hv,he⟩ := hS' z hz
      exact Finset.sum_pos' (by intros; positivity) ⟨v,hv,sq_pos_of_ne_zero he⟩)
    (by intros; simp [map_smul,mul_pow,Finset.mul_sum])
  obtain ⟨b,hb,hb'⟩ := coercive (isCompact_singleton (x := (0:ℝ)))
    (fun _ (L : E →L[ℝ] Tensor E n) => ∑ j ∈ S, ‖(ev j).comp L‖^2)
    (by intros; fun_prop) (by
      intro p hp L hL
      obtain ⟨x,hx⟩ : ∃ x, L x ≠ 0 := by
        by_contra! h
        exact hL (by ext x; simp [h])
      obtain ⟨v,hv,he⟩ := hS' _ hx
      exact Finset.sum_pos' (by intros; positivity)
        ⟨v,hv,sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h => he (DFunLike.congr_fun h x))⟩)
    (by intros; simp [norm_smul,mul_pow,Finset.mul_sum])
  exact ⟨S,a,b,ha,hb,ha' _ rfl,hb' _ rfl⟩

def Ell (A : Symb E) : Prop :=
  (∀ B : Hess E, (∀ v, B v v ≤ 0) → A B ≤ 0) ∧
  ∀ z : Dual E, z ≠ 0 → 0 < A (z.smulRight z)

structure Uniform (A : I → E → Symb E) (K : Set E) (c : ℝ) : Prop where
  pos : 0 < c
  max : ∀ i, ∀ x ∈ K, ∀ B : Hess E, (∀ v, B v v ≤ 0) → A i x B ≤ 0
  lower : ∀ i, ∀ x ∈ K, ∀ z : Dual E, c * ‖z‖^2 ≤ A i x (z.smulRight z)
  upper : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ K, ‖A i x‖ ≤ C

variable {A : I → E → Symb E} {K : Set E} {c : ℝ} {n : ℕ}
  {u : I → E → ℝ}

omit [FiniteDimensional ℝ E] in
theorem cont_pair : Continuous (fun x : Dual E × F => x.1.smulRight x.2) :=
  ((ContinuousLinearMap.smulRightL ℝ E F).continuous.comp continuous_fst).clm_apply continuous_snd

set_option maxHeartbeats 250000 in
theorem uniform_of_compact {S : Set (Symb E)} (hs : IsCompact S) (he : ∀ L ∈ S, Ell L)
    (hm : ∀ i, ∀ x ∈ K, A i x ∈ S) : ∃ c, Uniform A K c := by
  obtain ⟨c,hc,h⟩ := coercive hs (fun L (z : Dual E) => L (z.smulRight z))
    (by
      intro p hp z
      have hb : Continuous (fun x : Symb E × Dual E => x.2.smulRight x.2) :=
        cont_pair.comp (continuous_snd.prodMk continuous_snd)
      exact (continuous_fst.clm_apply hb).continuousAt)
    (fun L hL => (he L hL).2) (by
        intro p hp a z
        rw [show (a • z).smulRight (a • z) = a^2 • (z.smulRight z) by
          ext x y; simp [sq,mul_assoc,mul_left_comm,mul_comm],map_smul,smul_eq_mul])
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn (f := id) continuousOn_id
  exact ⟨c,hc,fun i x hx => (he _ (hm i x hx)).1,fun i x hx => h _ (hm i x hx),
    max C 0,le_max_right _ _,fun i x hx => (hC _ (hm i x hx)).trans (le_max_left _ _)⟩

structure Energy (A : I → E → Symb E) (K : Set E) (u : I → E → ℝ)
    (n : ℕ) (P : I → E → ℝ) (a b C : ℝ) : Prop where
  pos : 0 < a
  grad : 0 < b
  const : 0 ≤ C
  sm : ∀ i, ∀ x ∈ K, ContDiffAt ℝ ∞ (P i) x
  lo : ∀ i, ∀ x ∈ K, a * size n (u i) x ^ 2 ≤ P i x
  hi : ∀ i, ∀ x ∈ K, P i x ≤ C * size n (u i) x ^ 2
  der : ∀ i, ∀ x ∈ K, ‖fderiv ℝ (P i) x‖ ≤ C * size n (u i) x * size (n+1) (u i) x
  est : ∀ i, ∀ x ∈ K, b * size (n+1) (u i) x ^ 2 -
    C * size n (u i) x * (1 + size n (u i) x + size (n+1) (u i) x) ≤ op (A i) (P i) x

omit [FiniteDimensional ℝ E] in
lemma val_grad {f : E → ℝ} (hf : ContDiffAt ℝ ∞ f x) (z : Fin n → E) :
    |compJet z f x| ≤ ‖ev z‖ * size n f x ∧
    fderiv ℝ (compJet z f) x = (ev z).comp (fderiv ℝ (iteratedFDeriv ℝ n f) x) ∧
    ‖fderiv ℝ (compJet z f) x‖ ≤ ‖ev z‖ * size (n+1) f x := by
  have he : fderiv ℝ (compJet z f) x =
      (ev z).comp (fderiv ℝ (iteratedFDeriv ℝ n f) x) :=
    ((ev z).hasFDerivAt.comp x ((hf.iteratedFDeriv_right (m := ∞) (i := n)
      (by simp)).differentiableAt (by simp)).hasFDerivAt).fderiv
  refine ⟨(ev z).le_opNorm _,he,?_⟩
  rw [he,size,← norm_fderiv_iteratedFDeriv]
  exact ContinuousLinearMap.opNorm_comp_le _ _

set_option maxHeartbeats 800000 in
theorem energy (hA : Uniform A K c)
    (hu : ∀ i, ∀ x ∈ K, ContDiffAt ℝ ∞ (u i) x)
    (h : ∀ z : Fin n → E, ∃ D : ℝ, 0 ≤ D ∧ ∀ i, ∀ x ∈ K,
      |op (A i) (compJet z (u i)) x| ≤
        D * (1 + size n (u i) x + size (n+1) (u i) x)) :
    ∃ P a b C, Energy A K u n P a b C := by
  obtain ⟨S,a,b,ha,hb,hl,hg⟩ := frame E n
  choose D hD hd using h
  let M := fun z : Fin n → E => 2 * ‖ev z‖ ^ 2 + 2 * ‖ev z‖ * D z
  have hM (z) : 0 ≤ M z := by dsimp [M]; have := hD z; positivity
  let F := fun i (z : Fin n → E) => compJet z (u i)
  let Q := fun i z x => F i z x * F i z x
  let P := fun i x => ∑ z ∈ S, Q i z x
  have sm (i z) (x) (hx : x ∈ K) : ContDiffAt ℝ ∞ (F i z) x := jet_sm (hu i x hx) z
  have sq (i z) (x) (hx : x ∈ K) : ContDiffAt ℝ ∞ (Q i z) x := (sm i z x hx).mul (sm i z x hx)
  have hc := hA.pos
  refine ⟨P,a,2*c*b,∑ z ∈ S, M z,ha,by positivity,Finset.sum_nonneg (fun z _ => hM z),
    fun i x hx => ContDiffAt.sum (fun z _ => sq i z x hx),?_,?_,?_,?_⟩
  · intro i x hx
    have hh := hl (iteratedFDeriv ℝ n (u i) x)
    simp only [pow_two] at hh ⊢
    exact hh
  · intro i x hx
    unfold P
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro z _
    change F i z x * F i z x ≤ _
    have h₁ : ‖ev z‖^2 ≤ M z := by
      unfold M
      nlinarith [sq_nonneg ‖ev z‖,mul_nonneg (norm_nonneg (ev z)) (hD z)]
    have h₂ : |F i z x| ≤ _ := (val_grad (hu i x hx) z).1
    rw [← pow_two,← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) h₂ 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)
  · intro i x hx
    unfold P
    rw [fderiv_fun_sum (fun z _ => (sq i z x hx).differentiableAt (by simp)),
      Finset.sum_mul,Finset.sum_mul]
    apply (norm_sum_le ..).trans
    apply Finset.sum_le_sum
    intro z _
    have h₁ := (sm i z x hx).differentiableAt (by simp)
    unfold Q
    rw [fderiv_fun_mul h₁ h₁]
    apply (norm_add_le ..).trans
    rw [norm_smul,Real.norm_eq_abs]
    have h₂ := val_grad (hu i x hx) z
    have h₃ : |F i z x| * ‖fderiv ℝ (F i z) x‖ ≤
        (‖ev z‖ * size n (u i) x) * (‖ev z‖ * size (n+1) (u i) x) :=
      mul_le_mul h₂.1 h₂.2.2 (by positivity) ((abs_nonneg _).trans h₂.1)
    refine (add_le_add h₃ h₃).trans ?_
    have h₄ : 0 ≤ 2 * ‖ev z‖ * D z * size n (u i) x * size (n+1) (u i) x := by
      have := hD z; unfold size; positivity
    dsimp [M]
    linarith only [h₄]
  · intro i x hx
    have h₁ := hg (fderiv ℝ (iteratedFDeriv ℝ n (u i)) x)
    rw [norm_fderiv_iteratedFDeriv] at h₁
    unfold P
    rw [op_sum S (fun z _ => sq i z x hx),mul_assoc (2*c)]
    apply le_trans (sub_le_sub (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*c by positivity)) le_rfl)
    rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro z _
    obtain ⟨hv,he,_⟩ := val_grad (hu i x hx) z
    rw [← he]
    change 2*c*‖fderiv ℝ (F i z) x‖^2 - _ ≤ A i x (dd (fun y => F i z y * F i z y) x)
    rw [dd_mul (sm i z x hx) (sm i z x hx)]
    simp only [map_add,map_smul,smul_eq_mul]
    have h₂ := hA.lower i x hx (fderiv ℝ (F i z) x)
    let r := size n (u i) x
    let s := size (n+1) (u i) x
    have hr : 0 ≤ r := norm_nonneg _
    have hs : 0 ≤ s := norm_nonneg _
    have h₃ : -(‖ev z‖*r * (D z * (1+r+s))) ≤ F i z x * A i x (dd (F i z) x) := by
      apply neg_le_of_abs_le
      rw [abs_mul]
      exact mul_le_mul hv (hd z i x hx) (abs_nonneg _) ((abs_nonneg _).trans hv)
    have h₄ : 0 ≤ 2 * ‖ev z‖ ^ 2 * r * (1+r+s) := by positivity
    dsimp [M]
    change 2*c*‖fderiv ℝ (F i z) x‖^2 - _ * r * (1+r+s) ≤ _
    linarith only [h₂,h₃,h₄]

end Submission.Lib.CliffordElliptic
