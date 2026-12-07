import Submission.Obl.Surgery__localizedTetrahedronTori.DrilledPages

/-! Parametrized meridians of fixed source radius. A reparametrization of
their longitudinal coordinate compensates for the chart stretch. Each
embedded meridian converges uniformly to its assigned oriented round leaf. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori
namespace CoreSpheres

open Submission.Lib.TetrahedronIntegral LinkedSpines PageRadial PageHeights PageLimits Metric Filter NormedSpace
open scoped Topology ContDiff

noncomputable section

def shell (b : Bool) : Set E := {u | keep b u = u ∧ ‖u‖ = 1}

theorem compact_shell (b : Bool) : IsCompact (shell b) := by
  apply (isCompact_closedBall (0 : E) 1).of_isClosed_subset
  · exact (isClosed_eq (proj b).continuous continuous_id).inter (isClosed_eq continuous_norm continuous_const)
  · exact fun _ h ↦ mem_closedBall_zero_iff.mpr h.2.le

theorem long_smul (a t : ℝ) (u : E) : long a (t • u) = t • long a u := by
  ext k; fin_cases k <;> simp [long,pt,PiLp.smul_apply]; ring

theorem keep_smul (b : Bool) (t : ℝ) (u : E) : keep b (t • u) = t • keep b u := (proj b).map_smul t u

theorem keep_long (b : Bool) (a : ℝ) (u : E) : keep b (long a u) = long a (keep b u) := by
  ext k; fin_cases k <;> cases b <;> simp [keep,long,pt]

theorem long_inv {a : ℝ} (ha : a ≠ 0) (u : E) : long a⁻¹ (long a u) = u := by
  ext k; fin_cases k <;> simp [long,pt,ha]

theorem long_ne {a : ℝ} (ha : a ≠ 0) {u : E} (hu : u ≠ 0) : long a u ≠ 0 := by
  intro h
  apply hu
  rw [← long_inv ha u,h]
  ext k; fin_cases k <;> simp [long,pt]

theorem continuous_long_pair : Continuous (fun z : ℝ × E ↦ long z.1 z.2) := by
  apply (EuclideanSpace.equiv (Fin 4) ℝ).toHomeomorph.isInducing.continuous_iff.mpr
  apply continuous_pi
  intro k
  fin_cases k <;> simp [long,pt] <;> fun_prop

def core (c : E) (a : ℝ) (u : E) : E := c + (1/8 : ℝ) • normalize (long a u)

def smallShell (c : E) (b : Bool) : Set E := (fun v : E ↦ c+(1/8:ℝ) • v) '' shell b

theorem compact_smallShell (c : E) (b : Bool) : IsCompact (smallShell c b) :=
  (compact_shell b).image (by fun_prop)

theorem core_mem {b : Bool} (c : E) {a : ℝ} (ha : a ≠ 0) {u : E} (hu : u ∈ shell b) :
    core c a u ∈ smallShell c b := by
  have hn : u ≠ 0 := by intro h; simpa [h] using hu.2
  refine ⟨_,⟨?_,norm_normalize (long_ne ha hn)⟩,rfl⟩
  rw [NormedSpace.normalize,keep_smul,keep_long,hu.1]

theorem smallShell_slab {c p : E} {b : Bool} (hp : p ∈ smallShell c b) : |p 0-c 0| ≤ 1/4 := by
  obtain ⟨u,hu,rfl⟩ := hp
  have hx : |u 0| ≤ 1 := hu.2 ▸ PiLp.norm_apply_le u 0
  simp [PiLp.add_apply,PiLp.smul_apply,abs_mul]
  linarith

theorem smallShell_clear {c p : E} {b : Bool} (hp : p ∈ smallShell c b) : keep b (p-c) ≠ 0 := by
  obtain ⟨u,hu,rfl⟩ := hp
  have hn : u ≠ 0 := by intro h; simpa [h] using hu.2
  simpa [add_sub_cancel_left,keep_smul,hu.1] using hn

private theorem raw_core {b : Bool} (c : E) {a : ℝ} (ha : 0 < a) {u : E} (hu : u ∈ shell b) :
    raw b c a (core c a u) = (8*a*‖long a u‖)⁻¹ • u := by
  rw [raw,core,add_sub_cancel_left,NormedSpace.normalize,long_smul,long_smul,long_inv ha.ne',keep_smul,keep_smul,hu.1]
  simp only [smul_smul]
  congr 1
  field_simp

private theorem unit_core_limit {α : Type*} {F : Filter α} {a : α → ℝ} (ha : ∀ n, 0 < a n)
    (h₀ : Tendsto a F (𝓝 0)) {v : α → E} {u : E} (hv : Tendsto v F (𝓝 u)) {b : Bool}
    (hs : ∀ n, v n ∈ shell b) (hu : u ∈ shell b) (c : E) :
    Tendsto (fun n ↦ unit b c (a n) (core c (a n) (v n))) F (𝓝 u) := by
  let r (n : α) := 8*a n*‖long (a n) (v n)‖
  have hr (n) : 0 < r n := by
    have hn : v n ≠ 0 := by intro e; simpa [e] using (hs n).2
    exact mul_pos (mul_pos (by norm_num) (ha n)) (norm_pos_iff.mpr (long_ne (ha n).ne' hn))
  have hl := continuous_long_pair.continuousAt.tendsto.comp (h₀.prodMk_nhds hv)
  change Tendsto (fun n ↦ long (a n) (v n)) F (𝓝 (long 0 u)) at hl
  have hz : Tendsto r F (𝓝 0) := by simpa [r] using (h₀.const_mul 8).mul hl.norm
  have hroot := ((hz.pow 2).add (hv.norm.pow 2)).sqrt
  rw [hu.2] at hroot
  norm_num at hroot
  have H := (hroot.inv₀ (by norm_num)).smul hv
  rw [inv_one,one_smul] at H
  simp only [unit,raw_core c (ha _) (hs _)]
  change Tendsto (fun n ↦ OpenPartialHomeomorph.univUnitBall ((r n)⁻¹ • v n)) F (𝓝 u)
  simpa only [PageRadial.rescale (hr _)] using H

private theorem sign_near (j k : Fin 3) (hne : k ≠ j) {t : ℝ} (h : |t-(j.val:ℝ)| ≤ 1/4) :
    t ≠ (k.val:ℝ) ∧ sgn k t = sgn k j.val := by
  have hh := abs_le.mp h
  rcases lt_or_gt_of_ne (show k.val ≠ j.val from fun h ↦ hne (Fin.ext h)) with hk | hk
  · have hs : (k.val:ℝ)+1 ≤ j.val := by exact_mod_cast hk
    have ht : (k.val:ℝ) < t := by linarith
    have hj : (k.val:ℝ) < j.val := by linarith
    exact ⟨ht.ne',by simp [sgn,ht,ht.not_gt,hj,hj.not_gt]⟩
  · have hs : (j.val:ℝ)+1 ≤ k.val := by exact_mod_cast hk
    have ht : t < (k.val:ℝ) := by linarith
    have hj : (j.val:ℝ) < k.val := by linarith
    exact ⟨ht.ne,by simp [sgn,ht,hj]⟩

def round (i : Fin 4) (j : Fin 3) (u : E) : E :=
  (PageBend.bend i).chart (center (leaf i j) • axis + radius (leaf i j) • u)

theorem round_smooth (i : Fin 4) (j : Fin 3) : ContDiff ℝ ∞ (round i j) :=
  (PageBend.bend i).smooth.comp (contDiff_const.add (contDiff_id.const_smul _))

theorem round_block {i : Fin 4} {j : Fin 3} {u : E} (hu : u ∈ shell (leaf i j).1) :
    round i j u ∈ block (leaf i j) false := by
  have H := PageBend.bend_leaf (leaf i j) false u hu.1 hu.2.le (fun _ ↦ hu.2)
  rwa [owner_leaf] at H

private theorem positioned_limit {α : Type*} {F : Filter α} [F.NeBot] {a : α → ℝ} (ha : ∀ n, 0 < a n)
    (h₀ : Tendsto a F (𝓝 0)) {v : α → E} {u : E} (hv : Tendsto v F (𝓝 u))
    (i : Fin 4) (c : Centers) (hc : ∀ j, c j 0 = j.val) (j : Fin 3)
    (hs : ∀ n, v n ∈ shell (leaf i j).1) (hu : u ∈ shell (leaf i j).1)
    (p : E) (hp : p ∈ smallShell (c j) (leaf i j).1)
    (hx : Tendsto (fun n ↦ core (c j) (a n) (v n)) F (𝓝 p)) :
    Tendsto (fun n ↦ (chart i c (ha n)).chart (core (c j) (a n) (v n))) F (𝓝 (round i j u)) := by
  classical
  let r (k : Fin 3) := radius (leaf i k)
  let w (k : Fin 3) := if k = j then u else sgn k j.val • axis
  have hslab : |p 0-(j.val:ℝ)| ≤ 1/4 := by simpa [hc] using smallShell_slab hp
  have hw (k : Fin 3) : Tendsto (fun n ↦ unit (leaf i k).1 (c k) (a n) (core (c j) (a n) (v n))) F (𝓝 (w k)) := by
    by_cases hk : k = j
    · subst k
      simpa [w] using unit_core_limit ha h₀ hv hs hu (c j)
    · have HH := sign_near j k hk hslab
      have hh := unit_off_center ha h₀ hx (leaf i k).1 (c k) (by simpa [hc] using HH.1)
      simpa only [hc,← sgn_sign,HH.2,w,hk,ite_false] using hh
  have hsum := tendsto_finsetSum Finset.univ fun k _ ↦ (hw k).const_smul (r k)
  have hD := (smooth_drift i).continuous.continuousAt.tendsto.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.continuousAt.tendsto.comp hx)
  have hl := (thin_zero ha h₀ hx).add ((hD.smul_const axis).add hsum)
  rw [zero_add] at hl
  have eq := replace_sum j (fun k ↦ r k • w k) (fun k ↦ (r k*sgn k j.val) • axis)
    (fun k hk ↦ by simp [w,hk,smul_smul]) (by simp [sgn])
  rw [← Finset.sum_smul,show ∑ k, r k*sgn k j.val = offset i j.val from rfl] at eq
  change Tendsto _ _ (𝓝 (drift i (p 0) • axis + ∑ k, r k • w k)) at hl
  rw [drift_slab i j hslab,eq,← add_assoc,← add_smul,anchor,sub_add_cancel] at hl
  simp only [w,ite_true] at hl
  simp only [chart_apply]
  exact (PageBend.bend i).smooth.continuous.continuousAt.tendsto.comp hl

/-- A single scale gives pointwise closeness simultaneously at all
directions on the whole meridian, including its axial poles. -/
theorem uniform_core (i : Fin 4) (c : Centers) (hc : ∀ j, c j 0 = j.val) (j : Fin 3)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop, ∀ u ∈ shell (leaf i j).1,
      dist ((chart i c (rate_pos n)).chart (core (c j) (rate n) u)) (round i j u) < δ := by
  classical
  by_contra hn
  obtain ⟨s,hs,H⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  push Not at H
  choose u hu hn using H
  let points (n : ℕ) := (u n,core (c j) (rate (s n)) (u n))
  obtain ⟨p,hp,k,hk,hlim⟩ := ((compact_shell (leaf i j).1).prod (compact_smallShell (c j) (leaf i j).1)).tendsto_subseq
    (x := points) fun n ↦ ⟨hu n,core_mem _ (rate_pos _).ne' (hu n)⟩
  have h₁ : Tendsto (fun n ↦ u (k n)) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have h₂ : Tendsto (fun n ↦ core (c j) (rate (s (k n))) (u (k n))) atTop (𝓝 p.2) :=
    (continuous_snd.tendsto p).comp hlim
  have hchart := positioned_limit (fun n ↦ rate_pos (s (k n))) (rate_zero.comp (hs.comp hk).tendsto_atTop)
    h₁ i c hc j (fun n ↦ hu (k n)) hp.1 p.2 hp.2 h₂
  have HH := hchart.dist (((round_smooth i j).continuous.tendsto p.1).comp h₁)
  rw [dist_self] at HH
  exact (not_le_of_gt hδ) (le_of_tendsto_of_tendsto' tendsto_const_nhds HH fun n ↦ hn (k n))

end
end CoreSpheres
end Submission.Obl.Surgery__localizedTetrahedronTori
