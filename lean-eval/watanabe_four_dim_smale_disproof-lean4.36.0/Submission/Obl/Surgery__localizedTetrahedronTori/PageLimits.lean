import Submission.Obl.Surgery__localizedTetrahedronTori.PageHeights
import Submission.Obl.Surgery__localizedTetrahedronTori.PageBend

/-! Compact drilled pages concentrate on their prescribed linked spines.
A hole may be filled by retaining the full radial disk or ball in the
target spine. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori
namespace PageLimits

open Submission.Lib.TetrahedronIntegral LinkedSpines PageRadial PageHeights Filter Metric
open scoped Topology

noncomputable section

abbrev Centers := Fin 3 → E

def chart (i : Fin 4) (c : Centers) {a : ℝ} (ha : 0 < a) : SmoothPlacement E E :=
  (linearPage (fun j ↦ (leaf i j).1) c (fun j ↦ radius (leaf i j)) (fun j ↦ (radius_pos (leaf i j)).le)
    (drift i) (smooth_drift i) (monotone_drift i) ha).trans (PageBend.bend i)

def allowed (i : Fin 4) (c : Centers) (filled : Leaf → Bool) : Set E :=
  {x | ∀ j, filled (leaf i j) = false → keep (leaf i j).1 (x-c j) ≠ 0}

private def thin (a : ℝ) (x : E) : E := pt (a*x 0) (a^2*x 1) (a^2*x 2) (a^2*x 3)

private theorem thin_eq {a : ℝ} (ha : 0 < a) (x : E) : a^2 • long a⁻¹ x = thin a x := by
  ext k
  fin_cases k <;> simp [thin,long,pt,PiLp.smul_apply,pow_two,← mul_assoc,ha.ne']

theorem thin_zero {α : Type*} {F : Filter α} {a : α → ℝ} (ha : ∀ n, 0 < a n)
    (h₀ : Tendsto a F (𝓝 0)) {x : α → E} {p : E} (hx : Tendsto x F (𝓝 p)) :
    Tendsto (fun n ↦ (a n)^2 • long (a n)⁻¹ (x n)) F (𝓝 0) := by
  have h : Continuous (fun z : ℝ × E ↦ thin z.1 z.2) := by
    apply (EuclideanSpace.equiv (Fin 4) ℝ).toHomeomorph.isInducing.continuous_iff.mpr
    apply continuous_pi
    intro j
    fin_cases j <;> simp [thin,pt] <;> fun_prop
  have H := h.continuousAt.tendsto.comp (h₀.prodMk_nhds hx)
  have he : thin 0 p = 0 := by ext k; fin_cases k <;> simp [thin,pt]
  change Tendsto (fun n ↦ thin (a n) (x n)) F (𝓝 (thin 0 p)) at H
  simpa only [thin_eq (ha _),he] using H

theorem replace_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) (f g : ι → E)
    (h : ∀ k, k ≠ j → f k = g k) (hj : g j = 0) :
    ∑ k, f k = (∑ k, g k) + f j := by
  have hs : ∑ k ∈ Finset.univ.erase j, f k = ∑ k ∈ Finset.univ.erase j, g k :=
    Finset.sum_congr rfl fun k hk ↦ h k (Finset.mem_erase.mp hk).1
  have hg := Finset.sum_erase_add Finset.univ g (Finset.mem_univ j)
  rw [hj,add_zero] at hg
  rw [← Finset.sum_erase_add Finset.univ f (Finset.mem_univ j),hs,hg]

private theorem trans_eval (A B : SmoothPlacement E E) (x : E) :
    (A.trans B).chart x = B.chart (A.chart x) := rfl

theorem chart_apply (i : Fin 4) (c : Centers) {a : ℝ} (ha : 0 < a) (x : E) :
    (chart i c ha).chart x = (PageBend.bend i).chart
      (a^2 • long a⁻¹ x + (drift i (x 0) • axis +
        ∑ j : Fin 3, radius (leaf i j) • unit (leaf i j).1 (c j) a x)) := by
  rw [chart,trans_eval,linearPage_apply]

/-- All simultaneous limits of the three compressed normal directions and
their source points lie on the three assigned leaves or their connector. -/
theorem chart_limit {α : Type*} {F : Filter α} [F.NeBot] {a : α → ℝ} (ha : ∀ n, 0 < a n)
    (h₀ : Tendsto a F (𝓝 0)) {x : α → E} {p : E} (hx : Tendsto x F (𝓝 p))
    (i : Fin 4) (c : Centers) (hc : ∀ j, c j 0 = (j.val:ℝ)) (b : Leaf → Bool)
    (hallow : p ∈ allowed i c b) (u : Fin 3 → E)
    (hu : ∀ j, Tendsto (fun n ↦ unit (leaf i j).1 (c j) (a n) (x n)) F (𝓝 (u j))) :
    ∃ z ∈ spine i b, Tendsto (fun n ↦ (chart i c (ha n)).chart (x n)) F (𝓝 z) := by
  let r (j : Fin 3) := radius (leaf i j)
  let v := drift i (p 0) • axis + ∑ j, r j • u j
  refine ⟨(PageBend.bend i).chart v,?_,?_⟩
  · have hregular (j : Fin 3) (hj : p 0 ≠ j.val) : u j = sgn j (p 0) • axis := by
      rw [sgn_sign,← hc j]
      exact tendsto_nhds_unique (hu j) (unit_off_center ha h₀ hx _ _ (by simpa [hc] using hj))
    have axial : ∑ j, (r j * sgn j (p 0)) • axis = offset i (p 0) • axis := (Finset.sum_smul ..).symm
    by_cases he : ∃ j : Fin 3, p 0 = j.val
    · obtain ⟨j,hj⟩ := he
      have hh := replace_sum j (fun k ↦ r k • u k) (fun k ↦ (r k * sgn k (p 0)) • axis)
        (fun k hk ↦ by
          have hne : p 0 ≠ k.val := by rw [hj]; exact_mod_cast (fun h ↦ hk (Fin.ext h.symm) : j.val ≠ k.val)
          rw [hregular k hne,smul_smul]) (by simp [sgn,hj])
      have hv : v = center (leaf i j) • axis + r j • u j := by
        dsimp only [v]
        rw [hh,axial,← add_assoc,← add_smul,← height,hj,height_at]
      rw [hv]
      apply Or.inl
      apply Set.mem_iUnion_of_mem (⟨leaf i j,owner_leaf i j⟩ : {l : Leaf // owner l = i})
      have hp := limit_on_plane (hu j)
      have hb := PageBend.bend_leaf (leaf i j) (b (leaf i j)) (u j) hp.1 hp.2 fun h ↦
        limit_on_sphere ha h₀ hx (hu j) (hj.trans (hc j).symm) (hallow j h)
      rwa [owner_leaf] at hb
    · push Not at he
      have hh : ∑ j, r j • u j = offset i (p 0) • axis := by
        simpa only [fun j ↦ hregular j (he j),smul_smul] using axial
      have hv : v = height i (p 0) • axis := by dsimp [v,height]; rw [hh,add_smul]
      rw [hv,PageBend.bend_axis]
      exact Or.inr ⟨_,wire_time i he,rfl⟩
  · have hsum : Tendsto (fun n ↦ ∑ j, r j • unit (leaf i j).1 (c j) (a n) (x n)) F (𝓝 (∑ j, r j • u j)) :=
      tendsto_finsetSum _ fun j _ ↦ (hu j).const_smul _
    have hheight := (smooth_drift i).continuous.continuousAt.tendsto.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.continuousAt.tendsto.comp hx)
    have hlin := (thin_zero ha h₀ hx).add ((hheight.smul_const axis).add hsum)
    rw [zero_add] at hlin
    simp only [chart_apply]
    exact (PageBend.bend i).smooth.continuous.continuousAt.tendsto.comp hlin

def rate (n : ℕ) : ℝ := 1/((n:ℝ)+1)
theorem rate_pos (n : ℕ) : 0 < rate n := by unfold rate; positivity
theorem rate_zero : Tendsto rate atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- The same sequence of charts captures every compact subset of the
partially filled page in every neighborhood of its compact spine. -/
theorem eventually_subset (i : Fin 4) (c : Centers) (hc : ∀ j, c j 0 = (j.val:ℝ)) (b : Leaf → Bool)
    {K U : Set E} (hK : IsCompact K) (hallow : K ⊆ allowed i c b) (hU : IsOpen U)
    (hsub : spine i b ⊆ U) : ∀ᶠ n in atTop, (chart i c (rate_pos n)).chart '' K ⊆ U := by
  classical
  by_contra hn
  obtain ⟨s,hs,hsbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  have hbad (n) : ∃ x ∈ K, (chart i c (rate_pos (s n))).chart x ∉ U := by
    obtain ⟨y,⟨x,hx,rfl⟩,hy⟩ := Set.not_subset.mp (hsbad n)
    exact ⟨x,hx,hy⟩
  choose x hx hno using hbad
  let points (n : ℕ) : E × (Fin 3 → E) := (x n,fun j ↦ unit (leaf i j).1 (c j) (rate (s n)) (x n))
  have HC : IsCompact (K ×ˢ Set.pi Set.univ (fun _ : Fin 3 ↦ closedBall (0 : E) 1)) :=
    hK.prod (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _)
  obtain ⟨p,hp,k,hk,hlim⟩ := HC.tendsto_subseq (x := points) fun n ↦ ⟨hx n,fun j _ ↦
    mem_closedBall_zero_iff.mpr (unit_norm_lt ..).le⟩
  change Tendsto (fun n ↦ (x (k n),fun j ↦ unit (leaf i j).1 (c j) (rate (s (k n))) (x (k n)))) atTop (𝓝 p) at hlim
  have hxlim : Tendsto (fun n ↦ x (k n)) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have hulim (j : Fin 3) : Tendsto (fun n ↦ unit (leaf i j).1 (c j) (rate (s (k n))) (x (k n)))
      atTop (𝓝 (p.2 j)) := tendsto_pi_nhds.mp ((continuous_snd.tendsto p).comp hlim) j
  obtain ⟨z,hz,H⟩ := chart_limit (fun n ↦ rate_pos (s (k n))) (rate_zero.comp (hs.comp hk).tendsto_atTop)
    hxlim i c hc b (hallow hp.1) p.2 hulim
  have he := H.eventually (hU.mem_nhds (hsub hz))
  exact (he.and (Eventually.of_forall fun n ↦ hno (k n))).exists.elim fun _ h ↦ h.2 h.1

end
end PageLimits
end Submission.Obl.Surgery__localizedTetrahedronTori
