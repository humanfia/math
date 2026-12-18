import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Lp.lpSpace
import Submission.Lib.CliffordProfile

-- From x0007 on o002, 024df54, Submission/Obl/Clifford__continueProfile/Series.lean.
/-! # Smoothness of locally summable series and encoding by a Banach space -/

open CliffordGaussianReturn Filter Set
open scoped ContDiff Topology ENNReal
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__continueProfile
open Submission.Lib.CliffordProfile

abbrev Pt := X × ℝ

/-- A local version of the differentiable series test, with a different
summable majorant in each order. -/
theorem smooth_sum {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set Pt} (hs : IsOpen s) {f : ℕ → Pt → F}
    (hc : ∀ n, ContDiffOn ℝ ∞ (f n) s)
    (hv : ∀ j : ℕ, ∃ v : ℕ → ℝ, Summable v ∧
      ∀ n, ∀ x ∈ s, ‖iteratedFDeriv ℝ j (f n) x‖ ≤ v n) :
    ContDiffOn ℝ ∞ (fun x => ∑' n, f n x) s := by
  rw [contDiffOn_infty]
  intro m
  induction m generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    obtain ⟨v,hv',hb⟩ := hv 0
    simp only [norm_iteratedFDeriv_zero] at hb
    exact continuousOn_tsum (fun n => (hc n).continuousOn) hv' hb
  | succ m ih =>
    have dg (x : Pt) (hx : x ∈ s) :
        HasFDerivAt (fun x => ∑' n, f n x) (∑' n, fderiv ℝ (f n) x) x := by
      obtain ⟨v,hv',hb⟩ := hv 1
      obtain ⟨w,hw',hw⟩ := hv 0
      simp only [norm_iteratedFDeriv_zero] at hw
      simp only [norm_iteratedFDeriv_one] at hb
      refine hasFDerivAt_of_tendstoUniformlyOn (f := fun t : Finset ℕ =>
        fun y => ∑ n ∈ t, f n y) (f' := fun t : Finset ℕ => fun y => ∑ n ∈ t, fderiv ℝ (f n) y)
        hs (tendstoUniformlyOn_tsum (f := fun n => fderiv ℝ (f n)) hv' hb) ?_ ?_ hx
      · intro t y hy
        exact HasFDerivAt.fun_sum fun i _ =>
          (((hc i).contDiffAt (hs.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
      · intro y hy
        exact (Summable.of_norm_bounded hw' (fun n => hw n y hy)).hasSum
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun x hx => (dg x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine (ih (f := fun n => fderiv ℝ (f n))
      (fun n => (hc n).fderiv_of_isOpen hs (by simp)) ?_).congr
        (fun x hx => (dg x hx).fderiv)
    intro j
    simp only [norm_iteratedFDeriv_fderiv]
    exact hv (j+1)

section Encoding
variable (ι : ℕ → Type) [∀ n, Fintype (ι n)]

abbrev Block (n : ℕ) := (ι n → ℝ) →L[ℝ] ℝ
abbrev Space := lp (Block ι) 1

def select (n : ℕ) : (ι n → ℝ) →L[ℝ] Space ι →L[ℝ] ℝ :=
  (lp.evalCLM ℝ (Block ι) 1 n).flip

theorem select_bound (n : ℕ) (v : ι n → ℝ) : ‖select ι n v‖ ≤ ‖v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖x n v‖ ≤ _
  rw [mul_comm]
  exact ((x n).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    (lp.norm_apply_le_norm one_ne_zero x n) (norm_nonneg _))

def digit (n : ℕ) (i : ι n) : Space ι :=
  lp.single 1 n (((1/2 : ℝ)^n) • (ContinuousLinearMap.proj i : Block ι n))

theorem digit_bound (n : ℕ) (i : ι n) : ‖digit ι n i‖ ≤ (1/2 : ℝ)^n := by
  rw [digit, lp.norm_single zero_lt_one]
  have h : ‖(ContinuousLinearMap.proj i : Block ι n)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact norm_le_pi_norm x i
  exact (norm_smul_of_nonneg (t := (1/2:ℝ)^n) (by positivity)
    (ContinuousLinearMap.proj i : Block ι n)).trans_le (mul_le_of_le_one_right (by positivity) h)

def code (u : (n : ℕ) → ι n) : Space ι := ∑' n, digit ι n (u n)

theorem half_sum : Summable fun n : ℕ => (1/2 : ℝ)^n :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem compact_codes : IsCompact (range (code ι)) := by
  let (n : ℕ) : TopologicalSpace (ι n) := ⊥
  let (n : ℕ) : DiscreteTopology (ι n) := ⟨rfl⟩
  exact isCompact_range (continuous_tsum (f := fun n (u : ∀ n, ι n) => digit ι n (u n))
    (fun n => (show Continuous (digit ι n) from continuous_of_discreteTopology).comp (continuous_apply n)) half_sum
      (fun n u => digit_bound ι n (u n)))

theorem code_apply (u : (n : ℕ) → ι n) (n : ℕ) (v : ι n → ℝ) :
    select ι n v (code ι u) = (1/2 : ℝ)^n * v (u n) := by
  have h : Summable (fun m => digit ι m (u m)) :=
    .of_norm_bounded half_sum fun m => digit_bound ι m (u m)
  rw [code,(select ι n v).map_tsum h,tsum_eq_single n]
  · change (lp.single (E := Block ι) 1 n _ n) v = _
    rw [lp.single_apply_self]
    rfl
  · intro m hmn
    change (lp.single (E := Block ι) 1 m _ n) v = _
    rw [lp.single_apply_ne _ _ _ hmn.symm]
    rfl


def layer (D : (n : ℕ) → ι n → Profile) (n : ℕ) (x : Pt) : Space ι →L[ℝ] ℝ :=
  (2:ℝ)^n • select ι n (fun i => D n i x)

variable {ι} {D : (n : ℕ) → ι n → Profile}

theorem smooth_layer (hc : ∀ n i, ContDiffOn ℝ ∞ (D n i) {0}ᶜ) (n : ℕ) {x : Pt}
    (hx : x ≠ 0) : ContDiffAt ℝ ∞ (layer ι D n) x := by
  have c : ContDiffAt ℝ ∞ (fun y => fun i => D n i y) x :=
    contDiffAt_pi.mpr fun i => (hc n i).contDiffAt (isOpen_compl_singleton.mem_nhds hx)
  have g := (ContinuousLinearMap.contDiff (F := Space ι →L[ℝ] ℝ)
    (n := ∞) (select ι n)).contDiffAt.comp x c
  have b := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Space ι →L[ℝ] ℝ) (F := Space ι →L[ℝ] ℝ) (n := ∞)
    ((2:ℝ)^n • ContinuousLinearMap.id ℝ (Space ι →L[ℝ] ℝ))
  exact b.contDiffAt.comp x g

theorem layer_bound (hc : ∀ n i, ContDiffOn ℝ ∞ (D n i) {0}ᶜ) (n j : ℕ) {x : Pt}
    (hx : x ≠ 0) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ i, ‖iteratedFDeriv ℝ j (D n i) x‖ ≤ C) :
    ‖iteratedFDeriv ℝ j (layer ι D n) x‖ ≤ (2:ℝ)^n * C := by
  let f (y : Pt) (i : ι n) := D n i y
  have c : ContDiffAt ℝ ∞ f x :=
    contDiffAt_pi.mpr fun i => (hc n i).contDiffAt (isOpen_compl_singleton.mem_nhds hx)
  have g := (ContinuousLinearMap.contDiff (F := (Space ι →L[ℝ] ℝ)) (n := ∞) (select ι n)).contDiffAt.comp x c
  change ‖iteratedFDeriv ℝ j ((2:ℝ)^n • (select ι n ∘ f)) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (g.of_le (by simp))]
  refine (norm_smul_of_nonneg (t := (2:ℝ)^n) (by positivity)
    (iteratedFDeriv ℝ j (select ι n ∘ f) x)).trans_le ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [ContinuousLinearMap.iteratedFDeriv_comp_left (G := Space ι →L[ℝ] ℝ) (select ι n) c (by simp)]
  apply ContinuousMultilinearMap.opNorm_le_bound hC
  intro m
  refine (select_bound ι n _).trans ?_
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  let L : (ι n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have d := L.iteratedFDeriv_comp_left (i := j) c (by simp)
  have h : (iteratedFDeriv ℝ j f x m) i = iteratedFDeriv ℝ j (D n i) x m := by
    change L _ = iteratedFDeriv ℝ j (L ∘ f) x m
    rw [d]
    rfl
  change ‖iteratedFDeriv ℝ j f x m i‖ ≤ _
  rw [h]
  exact ((iteratedFDeriv ℝ j (D n i) x).le_opNorm m).trans
    (mul_le_mul_of_nonneg_right (hd i) (by positivity))

def decode (ι : ℕ → Type) [∀ n, Fintype (ι n)] (D : (n : ℕ) → ι n → Profile)
    (z : Space ι) (x : Pt) := (∑' n, layer ι D n x) z

theorem digit_cancel (u : ∀ n, ι n) (n : ℕ) (p : Pt) :
    layer ι D n p (code ι u) = D n (u n) p := by
  rw [layer,smul_apply,smul_eq_mul,code_apply]
  rw [← mul_assoc,← mul_pow]
  norm_num

theorem local_sum {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : ℕ → Pt → F) (hc : ∀ n, ∀ {x : Pt}, x ≠ 0 → ContDiffAt ℝ ∞ (f n) x)
    (hb : ∀ K : Set Pt, IsCompact K → 0 ∉ K → ∀ j : ℕ,
      ∀ᶠ n in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (f n) x‖ ≤ 4*(1/2:ℝ)^n)
    (p : Pt) (hp : p ≠ 0) :
      ContDiffAt ℝ ∞ (fun x => ∑' n, f n x) p ∧
      Summable (fun n => f n p) := by
    obtain ⟨K,hK,hpInt,ho⟩ := exists_compact_subset isOpen_compl_singleton hp
    have hpK := mem_interior_iff_mem_nhds.mp hpInt
    have h0 : (0:Pt) ∉ K := fun h => ho h rfl
    have bound (j : ℕ) : ∃ v : ℕ → ℝ, Summable v ∧
        ∀ n, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (f n) x‖ ≤ v n := by
      have hcont (n : ℕ) : ContinuousOn (fun x => ‖iteratedFDeriv ℝ j (f n) x‖) K :=
        fun x hx => ((hc n (ho hx)).continuousAt_iteratedFDeriv
          (k := j) (by simp)).norm.continuousWithinAt
      choose v hv using fun n => hK.bddAbove_image (hcont n)
      obtain ⟨N,hN⟩ := eventually_atTop.mp (hb K hK h0 j)
      let w (n : ℕ) : ℝ := if n < N then v n else 4*(1/2:ℝ)^n
      have sw : Summable w := by
        apply (half_sum.mul_left (4:ℝ)).congr_cofinite
        rw [Nat.cofinite_eq_atTop]
        filter_upwards [eventually_ge_atTop N] with n hn
        simp [w,not_lt.mpr hn]
      refine ⟨w,sw,fun n x hx => ?_⟩
      by_cases hn : n < N
      · rw [show w n = v n from ite_eq_left hn]
        exact hv n (mem_image_of_mem _ hx)
      · rw [show w n = _ from ite_eq_right hn]
        exact hN n (by omega) x hx
    constructor
    · apply ContDiffOn.contDiffAt (s := interior K) _ (isOpen_interior.mem_nhds
        (mem_interior_iff_mem_nhds.mpr hpK))
      apply smooth_sum isOpen_interior
      · exact fun n x hx => (hc n (ho (interior_subset hx))).contDiffWithinAt
      · intro j
        obtain ⟨v,sv,hv⟩ := bound j
        exact ⟨v,sv,fun n x hx => hv n x (interior_subset hx)⟩
    · obtain ⟨v,sv,hv⟩ := bound 0
      simp only [norm_iteratedFDeriv_zero] at hv
      exact Summable.of_norm_bounded sv (fun n => hv n p (mem_of_mem_nhds hpK))

theorem decode_smooth
    (hc : ∀ n i, ContDiffOn ℝ ∞ (D n i) {0}ᶜ)
    (hb : ∀ K : Set Pt, IsCompact K → 0 ∉ K → ∀ j : ℕ,
      ∀ᶠ n in atTop, ∀ i, ∀ x ∈ K, (2:ℝ)^n * ‖iteratedFDeriv ℝ j (D n i) x‖ ≤
        4*(1/2:ℝ)^n) :
    (∀ z p, p ≠ 0 → ContDiffAt ℝ ∞ (Function.uncurry (decode ι D)) (z,p)) ∧
    ∀ x : Pt, x ≠ 0 → Summable (fun n => layer ι D n x) := by
  have h := local_sum (layer ι D) (smooth_layer hc) (by
    intro K hK h0 j
    filter_upwards [hb K hK h0 j] with n hn x hx
    have h2 : 0 < (2:ℝ)^n := by positivity
    refine (layer_bound hc n j (fun he => h0 (he ▸ hx))
      (show 0 ≤ 4*(1/2:ℝ)^n / 2^n by positivity) fun i =>
        (le_div_iff₀' h2).mpr (hn i x hx)).trans ?_
    rw [mul_div_cancel₀ _ h2.ne'])
  refine ⟨?_,fun x hx => (h x hx).2⟩
  intro z p hp
  have d := (h p hp).1.comp (f := @Prod.snd (Space ι) Pt) (z,p) contDiffAt_snd
  have d' := d.clm_apply (g := Prod.fst) contDiffAt_fst
  exact d'

end Encoding
end Submission.Obl.Clifford__continueProfile
