-- Adapted from: here:o002
-- x0007 3290758, Submission/Obl/Clifford__continueProfile/{Nets,Series}.lean,
-- via x0084 f920c6f. Retain the linear map before evaluating on the code.
import Submission.Obl.Clifford__continueProfile.Nets
import Submission.Obl.Clifford__continueProfile.Extension
import Submission.Obl.Clifford__gaussianJacobiLimit.Variation

/-! # A single Banach-valued function representing a bounded family

A smooth extension need only be constructed once, with values in the
dual of the encoding space. The evaluation functionals are bounded
uniformly, so the extended scalar functions inherit bounds in every order.
-/
open CliffordGaussianReturn Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordPolynomial (embed)
open Submission.Obl.Clifford__radialParametrizations (dotSmooth secPoint)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__angularPerturbation.Representation
open Submission.Obl.Clifford__continueProfile

theorem eval_bound {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {K : Set B} (h : IsCompact K) :
    ∃ C : ℝ, ∀ x ∈ K, ‖ContinuousLinearMap.apply ℝ ℝ x‖ ≤ C := by
  obtain ⟨C,hC⟩ := h.isBounded.exists_norm_le
  refine ⟨C,fun x hx => le_trans ?_ (hC x hx)⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x)
  intro f
  rw [mul_comm]
  exact f.le_opNorm x

theorem pack {u : ℕ → Profile} (hc : ∀ i, ContDiffOn ℝ ∞ (u i) {0}ᶜ)
    (hb : AmbientJetBounds u) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (A : X → E) (z : ℕ → E →L[ℝ] ℝ), ContDiff ℝ ∞ A ∧
      (∀ i x, z i (A x) = u i (embed x)) ∧ ∃ C : ℝ, ∀ i, ‖z i‖ ≤ C := by
  classical
  obtain ⟨F,hz,hfin,hc',hlim,hb'⟩ := increments hc hb
  let d (n : ℕ) (f : ℕ) := F (n+1) f - F n f
  have hd (n : ℕ) : (range (d n)).Finite := by
    refine (((hfin (n+1)).prod (hfin n)).image (fun y => y.1 - y.2)).subset ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨(F (n+1) x, F n x),⟨mem_range_self _,mem_range_self _⟩,rfl⟩
  let ι (n : ℕ) := ↥(range (d n))
  let : ∀ n, Fintype (ι n) := fun n => (hd n).fintype
  let D (n : ℕ) (i : ι n) := i.val
  let k (f : ℕ) (n : ℕ) : ι n := ⟨d n f,mem_range_self _⟩
  have c (n : ℕ) (i : ι n) : ContDiffOn ℝ ∞ (D n i) {0}ᶜ := by
    obtain ⟨v,f,rfl⟩ := i
    exact (hc' _ f).sub (hc' _ f)
  have h := local_sum (layer ι D) (smooth_layer c) (by
    intro K hK h0 j
    filter_upwards [hb' K hK h0 j] with n hn x hx
    have h2 : 0 < (2:ℝ)^n := by positivity
    refine (layer_bound c n j (fun he => h0 (he ▸ hx))
      (show 0 ≤ 4*(1/2:ℝ)^n / 2^n by positivity) fun i => ?_).trans ?_
    · obtain ⟨v,f,rfl⟩ := i
      exact (le_div_iff₀' h2).mpr (hn f x hx)
    · rw [mul_div_cancel₀ _ h2.ne'])
  let A (p : Pt) := ∑' n, layer ι D n p
  let L : Space ι →L[ℝ] (Space ι →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
  refine ⟨Space ι →L[ℝ] ℝ,inferInstance,inferInstance,inferInstance,
    A ∘ embed,fun f => L (code ι (k f)),?_,?_,?_⟩
  · have he : ContDiff ℝ ∞ embed := contDiff_id.prodMk (contDiff_const.sub dotSmooth)
    exact contDiff_iff_contDiffAt.mpr fun x =>
      (h (embed x) (secPoint x)).1.comp (f := embed) x he.contDiffAt
  · intro f x
    let p := embed x
    have hp : p ≠ 0 := secPoint x
    have ht := ((h p hp).2.hasSum.mapL (L (code ι (k f)))).tendsto_sum_nat
    have ht' : Tendsto (fun n => F n f p) atTop (𝓝 (L (code ι (k f)) (A p))) := by
      refine ht.congr' (Eventually.of_forall fun n => ?_)
      change ∑ i ∈ Finset.range n, layer ι D i p (code ι (k f)) = F n f p
      simp only [digit_cancel]
      change ∑ i ∈ Finset.range n, (F (i+1) f p - F i f p) = F n f p
      rw [Finset.sum_range_sub (fun m => F m f p)]
      simp [hz]
    exact tendsto_nhds_unique ht' (hlim f p hp)
  · obtain ⟨C,hC⟩ := eval_bound (compact_codes ι)
    exact ⟨C,fun f => hC _ (mem_range_self (k f))⟩

theorem pack_section {V : ℕ → Profile} (hv : ∀ k, Variation (V k))
    (hb : Submission.Lib.CliffordGauge.JetBounds (range V) 0) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (A : X → E) (z : ℕ → E →L[ℝ] ℝ), ContDiff ℝ ∞ A ∧
      (∀ k x, dot x x ≤ 1 → z k (A x) = V k (embed x)) ∧ ∃ C : ℝ, ∀ k, ‖z k‖ ≤ C := by
  have hs : ∀ W ∈ range V, Variation W := by rintro _ ⟨k,rfl⟩; exact hv k
  let u k := Submission.Obl.Clifford__continueProfile.extend (V k)
  have hu : AmbientJetBounds u := by
    intro K hK h0 j
    obtain ⟨C,hC⟩ := extend_bounds hs hb hK h0 j
    exact ⟨C, fun k => hC _ (mem_range_self k)⟩
  obtain ⟨E,i,j,m,A,z,ha,he,hz⟩ :=
    pack (fun k => extend_smooth hs hb (mem_range_self k)) hu
  exact ⟨E,i,j,m,A,z,ha,fun k x hx =>
    (he k x).trans (extend_agrees _ (embed x) (sub_nonneg.mpr hx)),hz⟩

end Submission.Obl.Clifford__angularPerturbation.Representation
