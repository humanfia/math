import Submission.Obl.Clifford__prescribedCollar.Patch

/-!
# Estimates for undetected directions

Use the linearization identity of o036 at a positive parameter l.
The coefficient bounds are taken on the actual two-jet and the full
shift interval. They involve no inverse powers of l.
-/

open Filter Set
open scoped ContDiff Topology
open Submission.Lib Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordRim Submission.Lib.CliffordRimJets
open Submission.Lib.CliffordSamples (Word partials basis)
open Submission.Obl.Clifford__rimDirectionRows.Direction
open Submission.Obl.Clifford__rimSolutionRows
open Submission.Obl.Clifford__collarJetBounds

set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__prescribedCollar

variable {P : Law} {G : Args → ℝ} {p : Point} {V W : Profile} {e l u b : ℝ}

theorem shifted_linear (hl : 0 < l) (h : Joint P G (jet l b V p).1)
    (hV : ContDiffAt ℝ ∞ V p) (hW : ContDiffAt ℝ ∞ W p) :
    deriv (fun r : ℝ => CliffordPrescribedPath.eval P G (l+r^2) u b (V+r • W) p) 0 =
      lin (principal (shift P G u) l b V) (driftFn (shift P G u) l b V)
        (potential (shift P G u) l b V) W p := by
  have h₁ := Real.sq_sqrt hl.le
  have h₂ : Real.sqrt l • ((Real.sqrt l)⁻¹ • V) = V :=
    smul_inv_smul₀ (Real.sqrt_pos.mpr hl).ne' V
  have h' : RegularAt (shift P G u)
      (jet (Real.sqrt l ^ 2) b (Real.sqrt l • ((Real.sqrt l)⁻¹ • V)) p).1 := by
    rw [h₁,h₂]
    exact h.reg u
  have he := linear_eq h' (hV.const_smul (Real.sqrt l)⁻¹) hW
  unfold Law.linear at he
  simp only [h₁,h₂,shift_eval] at he
  exact he

theorem resp_shift_smooth {z : Data2 × ℝ} (h : ∀ᶠ a in 𝓝 z.1.1, Joint P G a)
    (d : Args) : ContDiffAt ℝ ∞ (fun x : Data2 × ℝ => resp (shift P G x.2) x.1 d) z := by
  have hp := (resp_smooth (x := z.1) h.self_of_nhds.1 d).comp z contDiffAt_fst
  have hg : ContDiffAt ℝ ∞ (fun x : Data2 × ℝ => fderiv ℝ G x.1.1 d) z :=
    ((deriv_smooth h.self_of_nhds.2).comp z
      contDiffAt_fst.fst).clm_apply (contDiffAt_const (c := d))
  apply (hp.add (contDiffAt_snd.mul hg)).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.fst.eventually h] with x hx
  simp only [resp_apply,hx.diff,Function.comp_apply,add_assoc]
  rfl

def jointCoeff (P : Law) (G : Args → ℝ) (i : Key) (x : Data2 × ℝ) :=
  coeff (shift P G x.2) i x.1

theorem jointCoeff_sm {z : Data2 × ℝ} (h : ∀ᶠ a in 𝓝 z.1.1, Joint P G a) (i : Key) :
    ContDiffAt ℝ ∞ (jointCoeff P G i) z := by
  rcases i with ⟨i,j⟩|(_|i)
  · exact (h.self_of_nhds.1.1 i j).comp z contDiffAt_fst.fst
  · exact resp_shift_smooth h valDir
  · exact resp_shift_smooth h (gradDir i)

theorem directionRows (Z : Zone P G) (n : ℕ) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Point) (e l u b : ℝ) (V : Profile),
      p ∈ side → 0 < e → 0 < l → u ∈ Icc 0 e → Smooth V p → Size (n+2) V p K →
      e ≤ 1 → jet l b (e • V) p ∈ Z.S →
      ∀ W : Profile, Smooth W p →
      (∀ᶠ y in 𝓝[side] p,
        deriv (fun r : ℝ => CliffordPrescribedPath.eval P G (l+r^2) u b (e • V+r • W) y) 0 = 0) →
      Remainder (shift P G u) l b (e • V) W p n C := by
  obtain ⟨A,hA,ha⟩ := compact_coeff (G := jointCoeff P G)
    (S := Z.S ×ˢ Icc (0:ℝ) 1) (Z.compact.prod isCompact_Icc)
    (fun i x hx => jointCoeff_sm (Z.joint _ hx.1) i) n
  let D := 1 + Real.sqrt K
  let R := n.factorial * A * D ^ n
  have hD : 1 ≤ D := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨43 * (2:ℝ)^n * R,by positivity,?_⟩
  intro p e l u b V hp he hl hu hv hk h₁ hs W hw hlin
  let j := jet l b (e • V)
  let x (y : Point) := (j y,u)
  have hx : x p ∈ Z.S ×ˢ Icc (0:ℝ) 1 := ⟨hs,hu.1,hu.2.trans h₁⟩
  have hj : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ j y := hv.mono fun _ hy => jet_sm (hy.const_smul e)
  have hx' : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ x y :=
    hj.mono fun _ hy => hy.prodMk contDiffAt_const
  have hh := Z.joint _ hs
  have hr := hj.self_of_nhds.continuousAt.fst.eventually hh
  have good (i : Key) : Good (jointCoeff P G i ∘ x) p n R := by
    refine composite_bound hx' ?_ hA hD (ha i _ hx) ?_
    · exact (continuousAt_fst.fst.eventually hh.eventually_nhds).mono
        fun _ hy => jointCoeff_sm hy i
    · intro k hk₁ hk₂
      have hbd : Bound j p k (D ^ k) :=
        ⟨hj.self_of_nhds,jet_bound hv.self_of_nhds ((abs_of_pos he).trans_le h₁) hk hk₁ hk₂⟩
      exact (hbd.pair (const_bound hk₁ (one_le_pow₀ hD) u)).le
  refine remainder (fun i j => good (.inl (i,j))) (fun i => ?_) (good (.inr none))
    hR hw hp ?_
  · apply (good (.inr (some i))).congr
    filter_upwards [hr,hv] with y hy hV using drift_eq (hy.reg u) (hV.const_smul e) i
  · filter_upwards [hlin, hr.filter_mono nhdsWithin_le_nhds,
      hv.filter_mono nhdsWithin_le_nhds, hw.filter_mono nhdsWithin_le_nhds] with y h₀ hy hV hW
    exact (shifted_linear (u := u) hl hy (hV.const_smul e) hW).symm.trans h₀

end Submission.Obl.Clifford__prescribedCollar
