import Submission.Obl.Clifford__stripUniformJets.Euler
import Submission.Obl.Clifford__stripUniformJets.Cutoff

/-! # The estimate at a maximum

Combine the weighted energy of order n + 1 with a multiple of the energy
of order n weighted by s². The latter supplies the s⁴ term in the cutoff
estimate through the differentiated Euler identity.
-/

open CliffordGaussianReturn Filter Set
open scoped Topology ContDiff
open Submission.Lib Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordSamples (Word partials basis coord)
open Submission.Lib.CliffordJacobi (space timeDir dir dir_dir)
open Submission.Lib.CliffordRim Submission.Lib.CliffordRimJets Submission.Lib.CliffordCollarForm
open Submission.Obl.Clifford__collarJetBounds
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__stripUniformJets

namespace Bernstein
open RimWeight
open Submission.Obl.Clifford__stripUniformJets.Graph (law)
open Metric
set_option synthInstance.maxHeartbeats 100000

def normJet (F : Profile) (p : Point) : Jet × Hess := ((F p,fderiv ℝ F p),dd F p)

theorem jet_bound {F : Profile} {p : Point} {M : ℝ} (hm : Size 2 F p M) :
    normJet F p ∈ closedBall (0 : Jet × Hess) (√M) := by
  rw [mem_closedBall,dist_zero_right (E := Jet × Hess),normJet,Prod.norm_def,
    Prod.norm_def,max_le_iff,max_le_iff]
  have h (j) (hj : j ≤ 2) := Real.le_sqrt_of_sq_le (hm.2 j hj)
  refine ⟨⟨?_,?_⟩,?_⟩
  · simpa only [norm_iteratedFDeriv_zero] using h 0 (by decide)
  · simpa only [norm_iteratedFDeriv_one] using h 1 (by decide)
  · rw [dd,← norm_iteratedFDeriv_one (𝕜 := ℝ),norm_iteratedFDeriv_fderiv]
    exact h 2 le_rfl

def parts (i : Fin 5) (x : ℝ × Args × Jet × Hess) : Numbers :=
  let a := x.2.1
  let z := x.2.2
  let D := z.1.2
  (x.1,lead (law i) a,
    (∑ j, ∑ k, field (law i) j k a * z.2 (basis j) (basis k)) + x.1 * D timeDir,
    (∑ j, ∑ k, field (law i) j k a * D (basis j) * D (basis k)),
    ∑ j, 8 * a.2.1 * RimSymbol.divided (Graph.slope i a) (.id ℝ Point) j * D (basis j))

theorem cont_parts (i : Fin 5) : Continuous (parts i) := by
  have hc (j k : I) : Continuous (field (law i) j k) :=
    continuous_iff_continuousAt.mpr fun a => ((Graph.regular i a).entry j k).continuousAt
  have hn : Continuous ((law i).normal) :=
    continuous_iff_continuousAt.mpr fun a => (Graph.regular i a).normal.continuousAt
  have hl : Continuous (lead (law i)) := by unfold lead; fun_prop
  have hd (j : Index) : Continuous (fun a => RimSymbol.divided (Graph.slope i a)
      (ContinuousLinearMap.id ℝ Point) j) := by
    unfold RimSymbol.divided Graph.slope
    unfold Submission.Obl.Clifford__interiorJetBounds.ChartEqn.tang
    fun_prop
  unfold parts
  dsimp only
  refine continuous_fst.prodMk ((hl.comp continuous_snd.fst).prodMk
    (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)))
  · fun_prop
  · fun_prop
  · refine continuous_finsetSum _ fun j _ =>
      ((continuous_const.mul continuous_snd.fst.snd.fst).mul ((hd j).comp continuous_snd.fst)).mul
        (by fun_prop)

theorem cross_time (i : Fin 5) (l b : ℝ) (U F : Profile) (p : Point) :
    let a := atJet l 0 U p
    let A := matrixAt (law i) l 0 U p
    let z := parts i (b,a,normJet F p)
    cross A height F p = p.2*z.2.2.2.2 ∧ A none none = p.2 * lead (law i) a := by
  intro a A z
  let m := fun j => RimSymbol.divided (Graph.slope i a) (ContinuousLinearMap.id ℝ Point) j
  have he (j : Index) : A none j = 4*l*p.2*m j := by cases j <;> rfl
  have he' (j : Index) : A j none = 4*l*p.2*m j := by cases j <;> rfl
  have ht (j : I) : dir (basis j) height p = if j = none then 1 else 0 := by
    change fderiv ℝ (ContinuousLinearMap.snd ℝ X ℝ) p (basis j) = _
    rw [ContinuousLinearMap.fderiv]
    cases j <;> rfl
  constructor
  · change _ = p.2*(∑ j, 8*l*m j*dir (basis j) F p)
    simp only [cross,ht,mul_add,Finset.sum_add_distrib,mul_ite,ite_mul,mul_zero,zero_mul,
      one_mul,mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true,he']
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,he]
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [he]
    change _ = p.2 * (4*l*m none)
    ring

attribute [local instance] Graph.proper

theorem uniform_pay (i : Fin 5) (S : Set Point) (hs : IsCompact S) (C M N R B : ℝ)
    (hb : 1 ≤ B) (n : ℕ) :
    ∃ D K : ℝ, 1 ≤ D ∧ 1 ≤ K ∧ ∀ p ∈ S, 0 ≤ p.2 → |p.2| ≤ R →
      ∀ l ∈ Icc (0:ℝ) 1, ∀ U F : Profile, Size 2 U p M → Size 2 F p N →
      ContDiffAt ℝ ∞ F p → 0 < F p → ∀ b : ℝ, 1 ≤ B*b → b ≤ B+n*B →
      let A := matrixAt (law i) l 0 U p
      0 ≤ loss A b (barrier D F) p - C*(barrier D F p)^2 + K*p.2^4 := by
  let X := Icc (1/B) (B+n*B) ×ˢ
    (S ×ˢ Icc (0:ℝ) 1 ×ˢ ({0} : Set ℝ) ×ˢ closedBall (0 : Jet) (√M)) ×ˢ
    closedBall (0 : Jet × Hess) (√N)
  have hx : IsCompact X := isCompact_Icc.prod
    ((hs.prod (isCompact_Icc.prod (isCompact_singleton.prod (isCompact_closedBall ..)))).prod
      (isCompact_closedBall ..))
  have hB := zero_lt_one.trans_le hb
  have hh : ∀ z ∈ parts i '' X, 0 < z.1 := by
    rintro _ ⟨x,hx,rfl⟩
    exact (div_pos one_pos hB).trans_le hx.1.1
  obtain ⟨D,K,hD,hK,h⟩ := pay (hx.image (cont_parts i)) hh C (√(N+R))
  refine ⟨D,K,hD,hK,?_⟩
  intro p hp hp' hr l hl U F hu hf hf' hF b hb' hb'' A
  let a := atJet l 0 U p
  let z := parts i (b,a,normJet F p)
  have hz : z ∈ parts i '' X := by
    have hu' := jet_bound hu
    rw [mem_closedBall,dist_zero_right (E := Jet × Hess),Prod.norm_def,max_le_iff] at hu'
    refine ⟨(b,a,normJet F p),⟨⟨(div_le_iff₀' hB).mpr hb',hb''⟩,⟨hp,hl,rfl,?_⟩,jet_bound hf⟩,rfl⟩
    rw [mem_closedBall,dist_zero_right (E := Jet)]
    exact hu'.1
  have he : z.2.2.1 = op A b F p := by
    rw [op]
    simp only [dir_dir hf']
    rfl
  have hz' : (b,lead (law i) a,op A b F p,gradSq A F p,z.2.2.2.2) ∈ parts i '' X := by
    rw [← he]
    exact hz
  have hm := hf.2 0 (by decide)
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,sq_abs] at hm
  obtain ⟨ha,hd⟩ := cross_time i l b U F p
  exact h hz' hf' hp' hF (Real.sqrt_le_sqrt (add_le_add hm ((le_abs_self _).trans hr))) ha hd

open CollarMax
def test (n : ℕ) (D Q : ℝ) (U F : Profile) :=
  cut (barrier D F) (n+1) U + Q • cut height n U

theorem test_sm (n : ℕ) (D Q : ℝ) {U F : Profile} {p : Point}
    (hu : ContDiffAt ℝ ∞ U p) (hf : ContDiffAt ℝ ∞ F p) :
    ContDiffAt ℝ ∞ (test n D Q U F) p :=
  (cut_sm (barrier_sm _ hf) hu _).add
    (contDiffAt_const.smul (cut_sm (F := height) contDiffAt_snd hu _))

theorem top_op {L : Law} {l t B r d K : ℝ} {p : Point} {U F : Profile} {n : ℕ}
    (hb : Bounds L l t U p B r d) (hr : Remainder L l t U U p n K)
    (hu : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ U y) (hf : ContDiffAt ℝ ∞ F p) :
    let A := matrixAt L l t U p
    let b := speed L l t U p n d
    (loss A b F p - (constant n B K+1)*(F p)^2)*energy n U p ≤ op A b (cut F n U) p := by
  intro A b
  have hB := hb.big
  apply upper hb.psd hf hu.self_of_nhds (hB.trans (le_add_of_nonneg_right (by positivity)))
  have ht := total_ge n U p hb.psd
  have hh (w : Word) (hw : w ∈ words n) :
      op A b (partials U w) p ^ 2 ≤ cost n B K ^ 2 * total n U p A := by
    have h := pow_le_pow_left₀ (abs_nonneg _)
      (op_bound hb (control hb U n) hu (mem_words.mp hw) hr) 2
    rwa [sq_abs,mul_pow,Real.sq_sqrt (zero_le_one.trans ht)] at h
  apply (Finset.sum_le_sum hh).trans
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (zero_le_one.trans hB)) (zero_le_one.trans ht)

theorem peak (i : Fin 5) {n : ℕ} (hn : 3 ≤ n) (S : Set Point) (hs : IsCompact S)
    (M N : ℝ) :
    ∃ D Q P : ℝ, 1 ≤ D ∧ 0 ≤ Q ∧ ∀ᶠ k : ℕ in atTop,
      ∀ p ∈ S, 0 ≤ p.2 → ∀ U F : Profile,
        (∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ U y) → ContDiffAt ℝ ∞ F p →
        Size n U p M → Size 2 F p N → Hom U p → fderiv ℝ U p (space i) = 0 →
        (∀ᶠ y in 𝓝[Collar.half] p, (law i).eval (scale k) 0 U y = 0) →
        0 < F p → IsLocalMaxOn (test n D Q U F) Collar.half p →
        test n D Q U F p ≤ P := by
  obtain ⟨B,hB,hb⟩ := Graph.uniform i S hs M
  obtain ⟨J,hJ,hj⟩ := Graph.rows i (n := n+1) (by omega) M S hs
  obtain ⟨R,hr⟩ := hs.exists_bound_of_continuousOn (f := Prod.snd) continuous_snd.continuousOn
  obtain ⟨W,hW,hw⟩ := euler_bound n B hB S hs
  obtain ⟨D,K,hD,hK,hpay⟩ := uniform_pay i S hs (constant (n+1) B J + 2) M N R B hB (n+1)
  let E := (1 + (words n).card : ℝ) * M
  let Q := K*(2*W)
  let Z := 2*W*(14*B+R^2)*E + (2*W*price n B J E)^2
  have hW' := zero_lt_one.trans_le hW
  have hK' := zero_lt_one.trans_le hK
  have hQ : 0 ≤ Q := by unfold Q; positivity
  refine ⟨D,Q,K*Z + Q*(R^2 * E),hD,hQ,?_⟩
  filter_upwards [hb,eventually_ge_atTop 2,
    CliffordMean.scale_limit.eventually (gt_mem_nhds zero_lt_one)] with k hk hk' hk''
  intro p hp hp' U F hu hf hm hN he hv hsol hx hmax
  have h := hu.self_of_nhds
  have hm' : Size 3 U p M := ⟨hm.1,fun j hj => hm.2 j (hj.trans hn)⟩
  have hl : scale k ∈ Icc (0:ℝ) 1 := ⟨(scale_pos hk').le,le_of_lt hk''⟩
  obtain ⟨h₁,h₂,h₃⟩ := hk p hp hp' U h hm' hv
  have hbound := h₁.bounds h hl.1 hp'
  let a := atJet (scale k) 0 U p
  let d := lead (law i) a
  let b := speed (law i) (scale k) 0 U p (n+1) d
  let A := matrixAt (law i) (scale k) 0 U p
  have hd : 1 ≤ B*b := by
    unfold b speed
    rw [mul_add]
    exact hbound.drift_pos.trans (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hB)
      (mul_nonneg (Nat.cast_nonneg _) hbound.inward)))
  have hd' : b ≤ B + (n+1 : ℕ)*B := by
    unfold b speed
    rw [drift_eq h₁.smooth h]
    exact add_le_add ((le_abs_self _).trans h₂)
      (mul_le_mul_of_nonneg_left hbound.add_bdd (Nat.cast_nonneg _))
  have hbp := nonneg_of_mul_nonneg_right (zero_le_one.trans hd) (zero_lt_one.trans_le hB)
  have hr' : |p.2| ≤ R := hr p hp
  have hy := hj p hp hp' _ hl U hu hm hsol
  have hg := barrier_sm D hf
  have hh : energy n U p ≤ E := by
    rw [energy]
    unfold E
    rw [add_mul,one_mul,← nsmul_eq_mul,← Finset.sum_const]
    refine add_le_add hm.1 (Finset.sum_le_sum fun w hmem => ?_)
    have h' := norm_word h w 0
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,zero_add] at h'
    simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) h' 2).trans
      (hm.2 _ (mem_words.mp hmem))
  have hlo : p.2^4 * energy (n+1) U p - Z ≤ 2*W * op A b (cut height n U) p :=
    lower h hbound hy hh hr' hp' hW (hw p hp hp' U hu he _ _ _ _ _ hbound)
      ((le_abs_self _).trans (h₃ none none))
  have hhi := top_op hbound hy hu hg
  have hmax' := op_max (test_sm n D Q h hf) hp' hmax hbound.psd hbound.face hbp
  have hc := cut_sm (F := height) contDiffAt_snd h n
  rw [test,op_add_smul (cut_sm hg h _) hc] at hmax'
  have hpay' := hpay p hp hp' hr' _ hl U F
    ⟨hm.1,fun j hj => hm.2 j (by omega)⟩ hN hf hx b hd hd'
  have hen := zero_le_one.trans (energy_one (n+1) U p)
  have htop : (barrier D F p)^2 * energy (n+1) U p ≤ K*Z := by
    unfold Q at hmax'
    linarith only [hhi,hmax',mul_le_mul_of_nonneg_right hpay' hen,
      mul_le_mul_of_nonneg_left hlo hK'.le]
  apply add_le_add htop
  apply mul_le_mul_of_nonneg_left _ hQ
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hr' 2
  rw [sq_abs] at hsq
  exact mul_le_mul hsq hh (zero_le_one.trans (energy_one ..)) (sq_nonneg _)

end Bernstein
end Submission.Obl.Clifford__stripUniformJets
