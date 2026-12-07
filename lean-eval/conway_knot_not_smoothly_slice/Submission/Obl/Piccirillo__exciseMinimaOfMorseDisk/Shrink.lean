import Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk.Holes

namespace Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk

open Submission.Lib.KnotTrace LeanEval.KnotTheory
open Set Function Filter
open scoped Topology ContDiff

noncomputable section

/-- A small step of simultaneous contraction, linear on each of the smaller disks. -/
private theorem contract_step (d : ℕ) :
    ∃ f, IsParam f ∧ ∃ r ∈ Ioo (0:ℝ) 1, ∀ (i : Fin d) x, x ∈ patchDisk i 6 →
      f x = center i + r • (x-center i) := by
  classical
  have bump (i : Fin d) : ∃ b : Plane → ℝ, ContDiff ℝ ∞ b ∧
      (∀ x ∈ patchDisk i 6, b x = 1) ∧ ∀ x ∉ patchDisk i 7, b x = 0 := by
    let U := {x | planeDist x (center i) < 7 * unitLen d}
    have inc : patchDisk i 6 ⊆ U := fun x hx =>
      hx.trans_lt (mul_lt_mul_of_pos_right (by norm_num : (6:ℝ)<7) (unitLen_pos d))
    obtain ⟨b, hs, _, supp, hb⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
      (isOpen_lt (planeDist_cont _) continuous_const : IsOpen U) (patchDisk_closed i 6) inc
    refine ⟨b,hs,fun x hx => (hb x).mp hx, fun x hx => ?_⟩
    apply notMem_support.mp
    rw [supp]
    exact fun h => hx (show planeDist x (center i) ≤ _ from le_of_lt h)
  choose b bs bin bout using bump
  let V (x : Plane) := ∑ i : Fin d, b i x • (center i - x)
  have vSmooth : ContDiff ℝ ∞ V := ContDiff.sum (fun i _ => (bs i).smul (contDiff_const.sub contDiff_id))
  let T := ⋃ i : Fin d, patchDisk i 7
  have vout {x : Plane} (hx : x ∉ T) : V x = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [bout _ _ (fun h => hx (mem_iUnion.mpr ⟨i,h⟩)), zero_smul]
  have vin (i : Fin d) {x : Plane} (hx : x ∈ patchDisk i 6) : V x = center i - x := by
    dsimp only [V]
    rw [Finset.sum_eq_single i, bin i x hx, one_smul]
    · intro j _ hji
      rw [bout j x (Set.disjoint_left.mp (patchDisk_disjoint hji.symm)
        (patchDisk_mono i (by norm_num) hx)), zero_smul]
    · simp
  let F (q : ℝ × Plane) := q.2 + q.1 • V q.2
  have hF : ContDiff ℝ ∞ F := contDiff_snd.add (contDiff_fst.smul (vSmooth.comp contDiff_snd))
  have ev := eventually_param (isCompact_iUnion (fun i : Fin d => patchDisk_compact i))
    (iUnion_subset (fun i => patchDisk_interior i)) F hF (by simp [F]) (by
      intro a x hx
      simp [F,vout hx])
  obtain ⟨s, hs, he, h1⟩ := (ev.and (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))).exists_gt
  refine ⟨fun x => F (s,x), he, 1-s, ⟨sub_pos.mpr h1, sub_lt_self _ hs⟩, fun i x hx => ?_⟩
  dsimp only [F]
  rw [vin i hx]
  module

theorem IsParam.iterate {f : Plane → Plane} (hf : IsParam f) (n : ℕ) : IsParam f^[n] := by
  induction n with
  | zero => exact IsParam.identity
  | succ n ih => exact ih.comp hf

/-- Contract the prescribed cap collars into any given neighborhoods of their
centers. Each collar, with an open margin, undergoes an actual homothety. -/
theorem shrink_patches {d : ℕ} {P : Fin d → Plane → Prop}
    (hP : ∀ i, ∀ᶠ x in 𝓝 (center i), P i x) :
    ∃ f, IsParam f ∧ ∃ t : ℝ, 0 < t ∧ ∀ (i : Fin d) x, x ∈ patchDisk i 5 →
      P i (f x) ∧ f =ᶠ[𝓝 x] (fun y => center i + t • (y-center i)) := by
  obtain ⟨f,hf,r,hr,he⟩ := contract_step d
  have iter (i : Fin d) (x : Plane) (hx : x ∈ patchDisk i 6) (n : ℕ) :
      f^[n] x = center i + (r^n) • (x-center i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', ih, he i]
      · simp [pow_succ', smul_smul]
      · change planeDist _ (center i) ≤ _
        rw [planeDist_scaled, abs_of_pos (pow_pos hr.1 n)]
        exact (mul_le_of_le_one_left (planeDist_nonneg _ _) (pow_le_one₀ hr.1.le hr.2.le)).trans hx
  have uniform : ∀ᶠ t : ℝ in 𝓝 0, ∀ (i : Fin d) x, x ∈ patchDisk i 7 →
      P i (center i + t • (x-center i)) := by
    apply eventually_all.mpr
    intro i
    apply (patchDisk_compact i).eventually_forall_of_forall_eventually
    intro x _
    have hc : Continuous (fun z : ℝ × Plane => center i + z.1 • (z.2-center i)) := by fun_prop
    exact (hc.continuousAt (x := (0,x))).tendsto.eventually (p := P i) (by simpa using hP i)
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).eventually uniform).exists
  refine ⟨f^[n], hf.iterate n, r^n, pow_pos hr.1 n, fun i x hx => ?_⟩
  refine ⟨?_, ?_⟩
  · rw [iter i x (patchDisk_mono i (by norm_num) hx)]
    exact hn i x (patchDisk_mono i (by norm_num) hx)
  · filter_upwards [patchDisk_nhds i (by norm_num : (5:ℝ) < 6) hx] with y hy
    exact iter i y hy n

end
end Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk
