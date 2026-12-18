import Submission.Obl.Clifford__rimDirectionRows.Direction.Patch
import Submission.Obl.Clifford__rimDirectionRows.Direction.Bound

/-! # The differentiated rows of a solution of the directional equation -/

open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordRim Submission.Lib.CliffordRimJets Submission.Lib.CliffordSamples
open Submission.Lib.CliffordJacobi (dir dir_dir dir_smooth commute)
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__rimDirectionRows.Direction
open Submission.Lib
variable {L : Law} {V W f g : Profile} {o p : Point} {l t e B M K : ℝ}
  {n : ℕ} {w : Word}

abbrev Key := (Index × Index) ⊕ Option Index

def coeff (L : Law) : Key → Data2 → ℝ
  | .inl (i,j) => fun x => field L i j x.1
  | .inr (some i) => fun x => resp L x (gradDir i)
  | .inr none => fun x => resp L x valDir

theorem coeff_sm {x : Data2} (hx : RegularAt L x.1) (i : Key) :
    ContDiffAt ℝ ∞ (coeff L i) x := by
  rcases i with ⟨i,j⟩|(_|i)
  · exact (hx.1 i j).comp x contDiffAt_fst
  · exact resp_smooth hx _
  · exact resp_smooth hx _

theorem direction (o : Point) (_ho : o.2 = 0) (L : Law) (h : CliffordRim.Regular L o)
    (M : ℝ) : ∃ U ∈ 𝓝 (o,(0:ℝ)), ∀ n : ℕ, 4 ≤ n → ∀ K : ℝ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ p : Point, ∀ e : ℝ, (p,e) ∈ U → 0 ≤ p.2 → 0 < e → ∀ t ∈ Icc (0:ℝ) 1,
      ∀ V : Profile, (∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ V y) → Size 3 V p M →
      Size (n+2) V p K →
      ∀ W : Profile, (∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ W y) →
      (∀ᶠ y in 𝓝[side] p, L.linear e t V W y = 0) →
      Remainder L (e^2) t (e • V) W p n C := by
  obtain ⟨S,hS,hpatch,hU⟩ := compact_near h M
  obtain ⟨U,hU,hu⟩ := eventually_iff_exists_mem.mp hU
  refine ⟨U,hU,?_⟩
  intro n _ K
  obtain ⟨A,hA,ha⟩ := compact_coeff (G := coeff L) hS
    (fun i x hx => coeff_sm (hpatch x hx).self_of_nhds i) n
  let B := n.factorial * A * (1+Real.sqrt K)^n
  have hD : 1 ≤ 1+Real.sqrt K := le_add_of_nonneg_right (by positivity)
  have hB : 1 ≤ B := by
    have h₁ : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₁ hA)
      (one_le_pow₀ hD)
  refine ⟨43 * (2:ℝ)^n * B,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))) hB,?_⟩
  intro p e he hp _ t ht V hv hm hk W hw hw₀
  let u := e • V
  let x := jet (e^2) t u
  have hs : x p ∈ S := (hu (p,e) he).2 t ht V hv.self_of_nhds hm
  have hj : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ x y := hv.mono fun _ hy => jet_sm (hy.const_smul e)
  have hr : ∀ᶠ y in 𝓝 p, RegularAt L (x y).1 :=
    hj.self_of_nhds.continuousAt.fst.eventually (hpatch _ hs)
  have good (i : Key) : Good (coeff L i ∘ x) p n B := by
    refine composite_bound hj ?_ hA hD (ha i _ hs) ?_
    · exact (continuousAt_fst.eventually (hpatch _ hs)).mono fun _ hy => coeff_sm hy i
    · exact fun _ h₁ h₂ => jet_bound hv.self_of_nhds (hu (p,e) he).1 hk h₁ h₂
  refine remainder (fun i j => good (.inl (i,j))) (fun i => ?_) (good (.inr none))
    (zero_le_one.trans hB) hw hp ?_
  · apply (good (.inr (some i))).congr
    filter_upwards [hr,hv] with y hy hV using drift_eq hy (hV.const_smul e) i
  · filter_upwards [hw₀,mem_nhdsWithin_of_mem_nhds hr,mem_nhdsWithin_of_mem_nhds hv,
      mem_nhdsWithin_of_mem_nhds hw] with y hz hy hV hW
    exact (linear_eq hy hV hW).symm.trans hz

end Submission.Obl.Clifford__rimDirectionRows.Direction
