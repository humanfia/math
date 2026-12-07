-- Adapted from this LOT tree, o070/x0183 at fb27250, PerturbedProfile.lean.
import Mathlib

/-! Incorporating an additive Morse velocity error into a Galerkin time profile. -/

noncomputable section

namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings

open Set Filter
open scoped Topology NNReal

variable {W Z Y : Type*} [PseudoMetricSpace W] [PseudoMetricSpace Z] [NormedAddCommGroup Y]

/-- Enlarge the driver by the actual measured error. The projected equation is then
an ordinary driven Galerkin equation with the original limiting source at error zero. -/
def sourceWithError (f : C(W × Z,Y)) : C(W × (Z × Y),Y) :=
  ⟨fun a => f (a.1,a.2.1) + a.2.2,
    (f.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).add continuous_snd.snd⟩

theorem sourceWithError_lipschitz (f : C(W × Z,Y)) {K : Set W} {S : Set Z} (U : Set Y)
    {B : ℝ≥0} (hf : LipschitzOnWith B f (K ×ˢ S)) :
    LipschitzOnWith (B+1) (sourceWithError f) (K ×ˢ (S ×ˢ U)) := by
  apply LipschitzOnWith.of_dist_le_mul
  rintro ⟨w,z,y⟩ hx ⟨w',z',y'⟩ hx'
  have hh := hf.dist_le_mul (w,z) ⟨hx.1,hx.2.1⟩ (w',z') ⟨hx'.1,hx'.2.1⟩
  let d := max (dist w w') (max (dist z z') (dist y y'))
  have hz : dist z z' ≤ d := (le_max_left ..).trans (le_max_right ..)
  have hw : max (dist w w') (dist z z') ≤ d := max_le (le_max_left ..) hz
  have hy : dist y y' ≤ d := (le_max_right ..).trans (le_max_right ..)
  change dist (f (w,z)+y) (f (w',z')+y') ≤ _
  simp only [Prod.dist_eq,NNReal.coe_add,NNReal.coe_one] at hh ⊢
  change _ ≤ ((B:ℝ)+1)*d
  exact (dist_add_add_le _ _ _ _).trans
    ((add_le_add (hh.trans (mul_le_mul_of_nonneg_left hw B.2)) hy).trans_eq (by ring))

theorem perturbed_profiles (p : ℕ → C(ℝ,Z)) (p₀ : C(ℝ,Z)) (hp : Tendsto p atTop (𝓝 p₀))
    (e : ℕ → C(ℝ,Y)) (he : TendstoUniformly (fun n => ⇑(e n)) (fun _ => 0) atTop)
    {B D : ℝ≥0} (lp : ∀ n, LipschitzWith B (p n)) (le : ∀ n, LipschitzWith D (e n)) :
    Tendsto (fun n => (p n).prodMk (e n)) atTop (𝓝 (p₀.prodMk (0 : C(ℝ,Y)))) ∧
    ∀ n, LipschitzWith (max B D) ((p n).prodMk (e n)) := by
  have lim : Tendsto e atTop (𝓝 (0 : C(ℝ,Y))) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr fun _ _ => he.tendstoUniformlyOn
  exact ⟨ContinuousMap.continuous_prodMk'.continuousAt.tendsto.comp (hp.prodMk_nhds lim),
    fun n => (lp n).prodMk (le n)⟩

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings
