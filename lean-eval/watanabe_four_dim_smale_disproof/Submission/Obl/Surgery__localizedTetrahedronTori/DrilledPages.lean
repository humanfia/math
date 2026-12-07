import Submission.Obl.Surgery__localizedTetrahedronTori.PageLimits

/-! The actual type-I and type-II drilled three-balls, thickened in a
fourth coordinate. One reparametrization of each whole page separates the
longitudinal positions of its holes before any holes are filled. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori
namespace DrilledPages

open Submission.Lib.TetrahedronIntegral LinkedSpines PageRadial PageHeights PageLimits Metric Filter
open scoped ContDiff Topology

noncomputable section

/-- The type-I axes are at −1 and 1 with a marked origin. Type II has the
axial tunnel at 0, the peg at (1,0,0), and the mark at (1,0,1). -/
def physical : Fin 4 → Centers := ![
  ![pt (-1) 0 0 0,0,pt 1 0 0 0],
  ![pt (-1) 0 0 0,0,pt 1 0 0 0],
  ![pt 1 0 1 0,pt 1 0 0 0,0],
  ![0,pt 1 0 1 0,pt 1 0 0 0]]

def factor (i : Fin 4) (s : ℝ) : ℝ :=
  if i.val ≤ 1 then 1 else if i = 2 then -(1+Real.smoothTransition (2*s-1/2))
  else 2-Real.smoothTransition (2*s-1/2)

def bias (i : Fin 4) : ℝ := if i.val ≤ 1 then 1 else if i = 2 then 2 else 0

private theorem factor_smooth (i : Fin 4) : ContDiff ℝ ∞ (factor i) := by
  change ContDiff ℝ ∞ (fun s ↦ _)
  by_cases h : i.val ≤ 1
  · simpa [factor,h] using (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ ↦ (1:ℝ))
  · simp only [factor,h,ite_false]
    have hs := Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun s : ℝ ↦ 2*s-1/2))
    split <;> first | exact (contDiff_const.add hs).neg | exact contDiff_const.sub hs

private theorem factor_ne (i : Fin 4) (s : ℝ) : factor i s ≠ 0 := by
  have h := Real.smoothTransition.nonneg (2*s-1/2)
  have h' := Real.smoothTransition.le_one (2*s-1/2)
  unfold factor
  split_ifs <;> simp <;> linarith

def rechart (i : Fin 4) (x : E) : E := pt (bias i+factor i (x 2)*x 0) (x 1) (x 2) (x 3)
private def undo (i : Fin 4) (x : E) : E := pt ((x 0-bias i)/factor i (x 2)) (x 1) (x 2) (x 3)

theorem smooth_rechart (i : Fin 4) : ContDiff ℝ ∞ (rechart i) := by
  have hd := factor_smooth i
  apply contDiff_euclidean.mpr
  intro j
  fin_cases j <;> simp [rechart,pt] <;> fun_prop

def prepare (i : Fin 4) : SmoothPlacement E E := by
  have hd := factor_smooth i
  have h := smooth_rechart i
  have h' : ContDiff ℝ ∞ (undo i) := by
    apply contDiff_euclidean.mpr
    intro j
    fin_cases j <;> simp [undo,pt] <;> fun_prop (disch := intro x; exact factor_ne _ _)
  exact SmoothPlacement.ofHomeomorph
    { toFun := rechart i
      invFun := undo i
      left_inv := fun x ↦ by ext k; fin_cases k <;> simp [rechart,undo,pt,factor_ne]
      right_inv := fun x ↦ by
        ext k
        fin_cases k <;> simp [rechart,undo,pt]
        field_simp [factor_ne]
        ring
      continuous_toFun := h.continuous
      continuous_invFun := h'.continuous } h h'

def centers (i : Fin 4) (j : Fin 3) : E := rechart i (physical i j)

theorem center_height (i : Fin 4) (j : Fin 3) : centers i j 0 = (j.val:ℝ) := by
  have h₀ : Real.smoothTransition (-(1/2)) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have h₁ : Real.smoothTransition (3/2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  fin_cases i <;> fin_cases j <;>
    norm_num [centers,rechart,bias,factor,physical,pt,h₀,h₁]

theorem tunnel_axial {i : Fin 4} (hi : ¬ i.val ≤ 1) {j : Fin 3} (hb : (leaf i j).1 = true) :
    physical i j 0 = 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [physical,leaf,pt] at *

theorem avoid {i : Fin 4} {j : Fin 3} {x : E}
    (h : keep (leaf i j).1 (x-physical i j) ≠ 0) :
    keep (leaf i j).1 (rechart i x-centers i j) ≠ 0 := by
  intro he
  have h0 := congrArg (fun v : E ↦ v 0) he
  have h1 := congrArg (fun v : E ↦ v 1) he
  have h2 := congrArg (fun v : E ↦ v 2) he
  simp only [keep,centers,rechart,pt,PiLp.sub_apply,PiLp.toLp_apply,PiLp.zero_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at h0 h1 h2
  apply h
  have hprod : factor i (x 2) * x 0 = factor i (physical i j 2) * physical i j 0 := by linarith
  by_cases hb : (leaf i j).1 = true
  · have hx : x 0 = physical i j 0 := by
      by_cases hi : i.val ≤ 1
      · simpa [factor,hi] using hprod
      · rw [tunnel_axial hi hb,mul_zero,mul_eq_zero] at hprod
        exact (hprod.resolve_left (factor_ne i (x 2))).trans (tunnel_axial hi hb).symm
    ext k
    fin_cases k <;> simp [keep,pt,hb,PiLp.sub_apply,hx,h1]
  · have hx2 : x 2 = physical i j 2 := by simpa [hb,sub_eq_zero] using h2
    rw [hx2] at hprod
    have eqx := mul_left_cancel₀ (factor_ne i _) hprod
    ext k
    fin_cases k <;> simp [keep,pt,hb,PiLp.sub_apply,eqx,hx2,h1]

/-- The three spatial coordinates lie in a closed ball of radius R, and
the fourth coordinate runs from 0 to 1. Omitted inequalities fill exactly
the selected drilled tubes or balls. -/
def piece (i : Fin 4) (R : ℝ) (r : Fin 3 → ℝ) (b : Leaf → Bool) : Set E :=
  {x | x 3 ∈ Set.Icc (0:ℝ) 1 ∧ ‖keep false x‖ ≤ R ∧
    ∀ j, b (leaf i j) = false → r j ≤ ‖keep (leaf i j).1 (x-physical i j)‖}

theorem compact_piece (i : Fin 4) (R : ℝ) (r : Fin 3 → ℝ) (b : Leaf → Bool) : IsCompact (piece i R r b) := by
  have hcl : IsClosed (piece i R r b) := by
    unfold piece
    simp only [Set.ofPred_and]
    apply IsClosed.inter
    · exact (isClosed_Icc (a := (0:ℝ)) (b := 1)).preimage (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous
    apply IsClosed.inter
    · exact isClosed_le (proj false).continuous.norm continuous_const
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (((proj (leaf i j).1).continuous.comp (continuous_id.sub continuous_const)).norm)
  apply (isCompact_closedBall (0 : E) (|R|+1)).of_isClosed_subset hcl
  intro x hx
  obtain ⟨ht,hv,_⟩ := hx
  have he : x = keep false x + (x 3) • EuclideanSpace.single 3 1 := by
    ext k; fin_cases k <;> simp [keep,pt,PiLp.add_apply,PiLp.smul_apply]
  rw [mem_closedBall_zero_iff]
  calc ‖x‖ = ‖keep false x + (x 3) • EuclideanSpace.single 3 1‖ := congrArg norm he
       _ ≤ ‖keep false x‖ + ‖(x 3) • (EuclideanSpace.single 3 1 : E)‖ := norm_add_le _ _ 
       _ ≤ |R|+1 := by simpa [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] using add_le_add (hv.trans (le_abs_self R)) ht.2

theorem prepared_allowed (i : Fin 4) (R : ℝ) (r : Fin 3 → ℝ) (hr : ∀ j, 0 < r j) (b : Leaf → Bool) :
    rechart i '' piece i R r b ⊆ allowed i (centers i) b := by
  rintro _ ⟨x,hx,rfl⟩ j hj
  exact avoid (norm_pos_iff.mp ((hr j).trans_le (hx.2.2 j hj)))

def place (i : Fin 4) (n : ℕ) : SmoothPlacement E E := (prepare i).trans (chart i (centers i) (rate_pos n))

private theorem eval_trans (A B : SmoothPlacement E E) (x : E) : (A.trans B).chart x = B.chart (A.chart x) := rfl

private theorem prepare_apply (i : Fin 4) (x : E) : (prepare i).chart x = rechart i x := rfl

theorem place_apply (i : Fin 4) (n : ℕ) (x : E) :
    (place i n).chart x = (chart i (centers i) (rate_pos n)).chart (rechart i x) := by
  rw [place,eval_trans,prepare_apply]

theorem eventual_piece (i : Fin 4) (R : ℝ) (r : Fin 3 → ℝ) (hr : ∀ j, 0 < r j) (b : Leaf → Bool)
    {U : Set E} (ho : IsOpen U) (hu : spine i b ⊆ U) : ∀ᶠ n in atTop, (place i n).chart '' piece i R r b ⊆ U := by
  have h := eventually_subset i (centers i) (center_height i) b
    ((compact_piece i R r b).image (smooth_rechart i).continuous)
    (prepared_allowed i R r hr b) ho hu
  refine h.mono fun n hn _ hy ↦ ?_
  obtain ⟨x,hx,rfl⟩ := hy
  rw [place_apply]
  exact hn ⟨_,⟨_,hx,rfl⟩,rfl⟩

def compatible (i j : Fin 4) (f g : Leaf → Bool) : Prop :=
  ∀ l, owner l = i → owner (other l) = j → f l = false ∧ g (other l) = false

theorem eventual_disjoint (i j : Fin 4) (hij : i ≠ j) (R S : ℝ) (r s : Fin 3 → ℝ)
    (hr : ∀ k, 0 < r k) (hs : ∀ k, 0 < s k) (f g : Leaf → Bool) (hfg : compatible i j f g) :
    ∀ᶠ n in atTop, Disjoint ((place i n).chart '' piece i R r f) ((place j n).chart '' piece j S s g) := by
  obtain ⟨U,V,hU,hV,hi,hj,hd⟩ := normal_separation (compact_spine i f).isClosed (compact_spine j g).isClosed
    (disjoint_spines hij hfg)
  filter_upwards [eventual_piece i R r hr f hU hi,eventual_piece j S s hs g hV hj] with n h k
  exact hd.mono h k

/-- A single choice of all four embeddings works for every pair of
compatible fillings, including the single-leaf cancellations. -/
theorem all_fillings (R : Fin 4 → ℝ) (r : Fin 4 → Fin 3 → ℝ) (hr : ∀ i j, 0 < r i j) :
    ∀ᶠ n : ℕ in atTop, ∀ i j, i ≠ j → ∀ f g, compatible i j f g →
      Disjoint ((place i n).chart '' piece i (R i) (r i) f)
        ((place j n).chart '' piece j (R j) (r j) g) := by
  apply Filter.eventually_all.mpr
  intro i
  apply Filter.eventually_all.mpr
  intro j
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ hn ↦ (hn hij).elim
  have h : ∀ᶠ n : ℕ in atTop, ∀ f g, compatible i j f g →
      Disjoint ((place i n).chart '' piece i (R i) (r i) f)
        ((place j n).chart '' piece j (R j) (r j) g) := by
    apply Filter.eventually_all.mpr
    intro f
    apply Filter.eventually_all.mpr
    intro g
    by_cases hfg : compatible i j f g
    · exact (eventual_disjoint i j hij _ _ _ _ (hr i) (hr j) f g hfg).mono fun _ hn _ ↦ hn
    · exact Eventually.of_forall fun _ hh ↦ (hfg hh).elim
  exact h.mono fun _ hn _ ↦ hn

end
end DrilledPages
end Submission.Obl.Surgery__localizedTetrahedronTori
