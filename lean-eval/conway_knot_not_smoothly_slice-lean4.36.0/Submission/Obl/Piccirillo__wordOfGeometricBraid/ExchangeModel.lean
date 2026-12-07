-- Adapted from LOT o011/x0019, ExchangeModel.lean at 7e56a20 (x0085).
import Submission.Obl.Piccirillo__wordOfGeometricBraid.StraightAccess
import Submission.Obl.Piccirillo__distinguishedMeridiansOfPuncturedDisk.MeridianPaths

namespace Submission.Obl.Piccirillo__wordOfGeometricBraid

open Submission.Obl.Piccirillo__distinguishedMeridiansOfPuncturedDisk.Meridians
  (comparePaths reverse_trans forward_cancel)
open Function Set Complex
open Submission.Lib.DiskMeridians (standardConf Conf GeometricBraid)
open scoped Topology unitInterval

variable {n : ℕ}

noncomputable def exchange (u : Fin (n+1) → ℂ) (hu : Admissible u) (k : Fin n)
    (h : (u k.castSucc).im ≠ (u k.succ).im) : GeometricBraid (n+1) :=
  let K := confOf u hu.injective
  comparePaths (.mk (access (K := K) u hu rfl))
    (.mk (access (u ∘ adjacent k) (hu.swap k h) ((adjacent k).surjective.range_comp u)))

theorem exchange_at {K : Conf (n+1)} (u : Fin (n+1) → ℂ) (hu : Admissible u)
    (p : range u = (K.val : Set ℂ)) (k : Fin n) (h : (u k.castSucc).im ≠ (u k.succ).im) :
    comparePaths (.mk (access u hu p)) (.mk (access (u ∘ adjacent k) (hu.swap k h)
      (((adjacent k).surjective.range_comp u).trans p))) = exchange u hu k h := by
  have e : K = confOf u hu.injective := conf_ext p.symm
  subst K; rfl

/-- Moving the end configuration while both access paths stay admissible
leaves their based difference unchanged. -/
theorem exchange_along (u v : Fin (n+1) → ℂ) (hu : Admissible u) (hv : Admissible v) (k : Fin n)
    (du : (u k.castSucc).im ≠ (u k.succ).im) (dv : (v k.castSucc).im ≠ (v k.succ).im)
    (f : I → Fin (n+1) → ℂ) (a0 : f 0 = u) (a1 : f 1 = v)
    (c : ∀ i, Continuous fun s => f s i) (adm : ∀ s, Admissible (f s))
    (diff : ∀ s, (f s k.castSucc).im ≠ (f s k.succ).im) :
    exchange u hu k du = exchange v hv k dv := by
  let K := confOf u hu.injective
  let L := confOf v hv.injective
  let γ : Path K L := ⟨⟨fun s => confOf (f s) (adm s).injective, continuous_confOf _ c⟩,
    conf_ext (congrArg range a0), conf_ext (congrArg range a1)⟩
  have points (s : I) : range (f s) = ((γ s).val : Set ℂ) := rfl
  have src := access_along γ f c adm points a0 a1 hu hv rfl rfl
  let g (s : I) := f s ∘ adjacent k
  have tgt := access_along γ g (fun i => c (adjacent k i)) (fun s => (adm s).swap k (diff s))
    (fun s => ((adjacent k).surjective.range_comp (f s)).trans (points s))
    (congrArg (fun z => z ∘ adjacent k) a0) (congrArg (fun z => z ∘ adjacent k) a1)
    (hu.swap k du) (hv.swap k dv) ((adjacent k).surjective.range_comp u) ((adjacent k).surjective.range_comp v)
  dsimp only [exchange]
  rw [← src,← tgt]
  simp [comparePaths,reverse_trans,forward_cancel]

/-- At the end of the horizontal motion, every site is at its standard
real coordinate except the exchanging sites, which share their midpoint. -/
noncomputable def middleX (k : Fin n) (i : Fin (n+1)) : ℝ :=
  ((i.val:ℝ) + ((adjacent k i).val:ℝ))/2+1

theorem middleX_pair (k : Fin n) : middleX k k.castSucc = middleX k k.succ := by
  simp only [middleX,adjacent,Equiv.swap_apply_left,Equiv.swap_apply_right]
  ring

theorem middleX_lt (k : Fin n) {i j : Fin (n+1)} (h : i < j) (hn : ¬(i = k.castSucc ∧ j = k.succ)) :
    middleX k i < middleX k j := by
  have h₁ : (i.val:ℝ) < j.val := by exact_mod_cast h
  have h₂ : ((adjacent k i).val:ℝ) < (adjacent k j).val := by exact_mod_cast swap_increases k h hn
  unfold middleX; linarith

private theorem middleX_mono (k : Fin n) {i j : Fin (n+1)} (h : i < j) : middleX k i ≤ middleX k j := by
  by_cases pair : i = k.castSucc ∧ j = k.succ
  · obtain ⟨rfl,rfl⟩ := pair
    exact (middleX_pair k).le
  · exact (middleX_lt k h pair).le

noncomputable def modelY (k : Fin n) (i : Fin (n+1)) : ℝ :=
  if i = k.castSucc then 1 else if i = k.succ then -1 else 0

noncomputable def model (k : Fin n) (i : Fin (n+1)) : ℂ := ⟨middleX k i, modelY k i⟩

theorem model_above (k : Fin n) : (model k k.succ).im < (model k k.castSucc).im := by
  norm_num [model,modelY,k.castSucc_lt_succ.ne']

theorem equalX_admissible (k : Fin n) (u : Fin (n+1) → ℂ) (re : ∀ i, (u i).re = middleX k i)
    (diff : (u k.castSucc).im ≠ (u k.succ).im) : Admissible u := by
  intro i j hij im
  rw [re,re]
  apply middleX_lt k hij
  rintro ⟨rfl,rfl⟩
  exact diff im

theorem model_admissible (k : Fin n) : Admissible (model k) :=
  equalX_admissible k _ (fun _ => rfl) (model_above k).ne'

private def blend (s : I) (a b : ℝ) := (1-(s:ℝ))*a+(s:ℝ)*b

private theorem blend_strict (s : I) {a b c d : ℝ} (h : a < c) (h' : b < d) :
    blend s a b < blend s c d := by
  unfold blend
  rcases eq_or_lt_of_le s.property.1 with h0|h0
  · simp [← h0,h]
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr s.property.2))
      (mul_lt_mul_of_pos_left h' h0)

/-- Straighten first the real coordinates, then the heights. During the first
motion, equal-height points keep their order. During the second, the only
points sharing a real coordinate have strictly ordered heights. -/
theorem exchange_to_model (u : Fin (n+1) → ℂ) (hu : Admissible u) (k : Fin n)
    (up : (u k.succ).im < (u k.castSucc).im) :
    exchange u hu k up.ne' = exchange (model k) (model_admissible k) k (model_above k).ne' := by
  let f (s : I) (i : Fin (n+1)) : ℂ := ⟨blend s (u i).re (middleX k i),(u i).im⟩
  have adm (s : I) : Admissible (f s) := by
    intro i j hij eq
    apply blend_strict s (hu i j hij eq)
    apply middleX_lt k hij
    rintro ⟨rfl,rfl⟩
    exact up.ne' eq
  let v := f 1
  have e : exchange u hu k up.ne' = exchange v (adm 1) k up.ne' :=
    exchange_along _ _ _ _ k _ _ f (funext fun i => Complex.ext (by simp [f,blend]) rfl) rfl
      (fun i => continuous_complexMk (by unfold blend; fun_prop) continuous_const)
      adm (fun _ => up.ne')
  let g (s : I) (i : Fin (n+1)) : ℂ := ⟨middleX k i,blend s (u i).im (modelY k i)⟩
  have hi (s : I) : (g s k.succ).im < (g s k.castSucc).im := blend_strict s up (model_above k)
  refine e.trans (exchange_along _ _ _ _ k _ _ g ?_ ?_ ?_ ?_ (fun s => (hi s).ne'))
  · funext i
    apply Complex.ext <;> simp [g,v,f,blend]
  · funext i
    apply Complex.ext <;> simp [g,blend,model]
  · exact fun i => continuous_complexMk continuous_const (by unfold blend; fun_prop)
  · exact fun s => equalX_admissible k _ (fun _ => rfl) (hi s).ne'

end Submission.Obl.Piccirillo__wordOfGeometricBraid
