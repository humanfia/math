-- Adapted from LOT o011/x0019, ReferenceCrossing.lean at 0e06798 (x0085).
import Submission.Obl.Piccirillo__wordOfGeometricBraid.ExchangeModel

namespace Submission.Obl.Piccirillo__wordOfGeometricBraid

open Submission.Obl.Piccirillo__distinguishedMeridiansOfPuncturedDisk.Meridians
  (comparePaths backward_cancel)
open Function Set Complex
open Submission.Lib.DiskMeridians (Conf standardConf standardPoint crossingPoint GeometricBraid PositiveLoops)
open scoped Topology unitInterval

variable {n : ℕ}

noncomputable def track (k : Fin n) (t : I) (i : Fin (n+1)) := crossingPoint (k.val+1) t (i.val+1)

private theorem track_cont (k : Fin n) (i : Fin (n+1)) : Continuous (fun t => track k t i) := by
  unfold track crossingPoint
  split_ifs <;> fun_prop

private theorem track_re (k : Fin n) (t : I) (i : Fin (n+1)) :
    (track k t i).re = (1-(t:ℝ))*(i.val+1)+(t:ℝ)*((adjacent k i).val+1) := by
  have hl : i.val+1 = k.val+1 ↔ i = k.castSucc := by simp [Fin.ext_iff]
  have hr : i.val+1 = k.val+1+1 ↔ i = k.succ := by simp [Fin.ext_iff]
  by_cases a : i = k.castSucc
  · subst i
    simp [track,crossingPoint,adjacent]; ring
  by_cases b : i = k.succ
  · subst i
    simp [track,crossingPoint,adjacent]; ring
  simp only [track,crossingPoint,ite_eq_right (mt hl.mp a),ite_eq_right (mt hr.mp b)]
  simp [adjacent,Equiv.swap_apply_of_ne_of_ne a b]; ring

private theorem track_im (k : Fin n) (t : I) (i : Fin (n+1)) :
    (track k t i).im = modelY k i * ((t:ℝ)*(1-t)) := by
  have hl : i.val+1 = k.val+1 ↔ i = k.castSucc := by simp [Fin.ext_iff]
  have hr : i.val+1 = k.val+1+1 ↔ i = k.succ := by simp [Fin.ext_iff]
  by_cases a : i = k.castSucc
  · subst i; simp [track,crossingPoint,modelY]
  by_cases b : i = k.succ
  · subst i; simp [track,crossingPoint,modelY,k.castSucc_lt_succ.ne']
  simp only [track,crossingPoint,ite_eq_right (mt hl.mp a),ite_eq_right (mt hr.mp b)]
  simp [modelY,a,b]

private theorem track_zero (k : Fin n) : track k 0 = standardPoint := by
  funext i
  apply Complex.ext <;> simp [track_re,track_im,standardPoint]

private theorem track_one (k : Fin n) : track k 1 ∘ adjacent k = standardPoint := by
  funext i
  apply Complex.ext <;> simp [Function.comp_apply,track_re,track_im,standardPoint,adjacent]

theorem standard_admissible (n : ℕ) : Admissible (@standardPoint n) := by
  intro i j hij _
  simp [standardPoint]
  exact hij

private theorem track_above (k : Fin n) {t : I} (lo : 0 < (t:ℝ)) (hi : (t:ℝ) < 1) :
    (track k t k.succ).im < (track k t k.castSucc).im := by
  rw [track_im,track_im]
  simpa [modelY,k.castSucc_lt_succ.ne'] using (show -(t:ℝ)*(1-t) < t*(1-t) by
    have pos := mul_pos lo (sub_pos.mpr hi)
    linarith)

private theorem track_admissible (k : Fin n) {t : I} (hi : (t:ℝ) < 1) : Admissible (track k t) := by
  rcases eq_or_lt_of_le t.property.1 with eq|ht
  · rw [show t = 0 from Subtype.ext eq.symm,track_zero]
    exact standard_admissible _
  intro i j hij he
  have hn : ¬(i = k.castSucc ∧ j = k.succ) := by
    rintro ⟨rfl,rfl⟩; exact (track_above k ht hi).ne' he
  have l : (i.val:ℝ)+1 < (j.val:ℝ)+1 := by exact_mod_cast Nat.add_lt_add_right hij 1
  have r : ((adjacent k i).val:ℝ)+1 < ((adjacent k j).val:ℝ)+1 := by
    exact_mod_cast Nat.add_lt_add_right (swap_increases k hij hn) 1
  rw [track_re,track_re]
  exact add_lt_add (mul_lt_mul_of_pos_left l (sub_pos.mpr hi)) (mul_lt_mul_of_pos_left r ht)

private theorem track_swap_admissible (k : Fin n) {t : I} (lo : 0 < (t:ℝ)) :
    Admissible (track k t ∘ adjacent k) := by
  rcases eq_or_lt_of_le t.property.2 with eq|ht
  · rw [show t = 1 from Subtype.ext eq,track_one]; exact standard_admissible _
  · exact (track_admissible k ht).swap k (track_above k lo ht).ne'

theorem access_standard (n : ℕ) : access (K := standardConf n) standardPoint (standard_admissible n) rfl
    = Path.refl (standardConf n) := by
  apply Path.ext
  funext t
  apply conf_ext
  change range (atTime standardPoint t) = range standardPoint
  congr 1
  funext i
  apply Complex.ext <;> simp [atTime,standardPoint]; ring

private noncomputable def middle : I := ⟨1/2, by constructor <;> norm_num⟩
private noncomputable def firstTime (t : I) : I := ⟨t/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
private noncomputable def lastTime (t : I) : I := ⟨((t:ℝ)+1)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
private theorem first_cont : Continuous firstTime := Continuous.subtype_mk (by fun_prop) _
private theorem last_cont : Continuous lastTime := Continuous.subtype_mk (by fun_prop) _

/-- The two access paths to the middle of the displayed positive crossing
give its complete fundamental-group class. -/
theorem reference_exchange (A : PositiveLoops (n+1)) (k : Fin n) :
    exchange (model k) (model_admissible k) k (model_above k).ne' =
      FundamentalGroup.fromPath (.mk (A.loop (k.val+1) ⟨Nat.succ_pos _,Nat.succ_lt_succ k.isLt⟩)) := by
  let γ := A.loop (k.val+1) ⟨Nat.succ_pos _,Nat.succ_lt_succ k.isLt⟩
  have points (t : I) : range (track k t) = ((γ t).val : Set ℂ) := (A.points _ _ t).symm
  have f0 : firstTime 0 = 0 := Subtype.ext (by norm_num [firstTime])
  have f1 : firstTime 1 = middle := Subtype.ext (by norm_num [firstTime,middle])
  have l0 : lastTime 0 = middle := Subtype.ext (by norm_num [lastTime,middle])
  have l1 : lastTime 1 = 1 := Subtype.ext (by norm_num [lastTime])
  let α : Path (standardConf (n+1)) (γ middle) := ⟨⟨γ ∘ firstTime,γ.continuous.comp first_cont⟩,
    by simp [f0],by simp [f1]⟩
  let β : Path (γ middle) (standardConf (n+1)) := ⟨⟨γ ∘ lastTime,γ.continuous.comp last_cont⟩,
    by simp [l0],by simp [l1]⟩
  have split : α.trans β = γ := by
    apply Path.ext
    funext t
    rw [Path.trans_apply]
    split_ifs
    · apply congrArg γ
      apply Subtype.ext
      change (2*(t:ℝ))/2 = t
      ring
    · apply congrArg γ
      apply Subtype.ext
      change ((2*(t:ℝ)-1)+1)/2 = t
      ring
  let u := track k middle
  have hi : (middle:ℝ) < 1 := by norm_num [middle]
  have lo : (0:ℝ) < middle := by norm_num [middle]
  have up := track_above k lo hi
  have hu := track_admissible k hi
  have fmem t : (firstTime t:ℝ) < 1 := by change (t:ℝ)/2 < 1; linarith [t.property.2]
  have lmem t : 0 < (lastTime t:ℝ) := by change 0 < ((t:ℝ)+1)/2; linarith [t.property.1]
  have ea := access_along α (fun t => track k (firstTime t)) (fun i => (track_cont k i).comp first_cont)
    (fun t => track_admissible k (fmem t)) (fun t => points (firstTime t)) (by rw [f0,track_zero])
    (by rw [f1]) (standard_admissible _) hu rfl (points middle)
  have eb := access_along β (fun t => track k (lastTime t) ∘ adjacent k)
    (fun i => (track_cont k (adjacent k i)).comp last_cont) (fun t => track_swap_admissible k (lmem t))
    (fun t => ((adjacent k).surjective.range_comp _).trans (points (lastTime t))) (by rw [l0])
    (by rw [l1,track_one]) (hu.swap k up.ne') (standard_admissible _) (((adjacent k).surjective.range_comp _).trans (points middle)) rfl
  rw [access_standard,Path.Homotopic.Quotient.mk_refl,Path.Homotopic.Quotient.refl_trans] at ea
  rw [access_standard,Path.Homotopic.Quotient.mk_refl] at eb
  change _ = FundamentalGroup.fromPath (.mk γ)
  rw [← exchange_to_model u hu k up,← exchange_at u hu (points middle),← ea]
  apply Eq.trans _ (congrArg (fun p => FundamentalGroup.fromPath (.mk p)) split)
  unfold comparePaths
  congr 1
  rw [Path.Homotopic.Quotient.mk_trans]
  congr 1
  have e := congrArg (fun z => (Path.Homotopic.Quotient.mk (access _ (hu.swap k up.ne')
    (((adjacent k).surjective.range_comp _).trans (points middle)))).symm.trans z) eb
  simpa [backward_cancel] using e.symm

end Submission.Obl.Piccirillo__wordOfGeometricBraid
