import Submission.Obl.Clifford__collarJetBounds.Fiber
import Submission.Obl.Clifford__collarJetBounds.Collar.Transport
import Submission.Obl.Clifford__collarJetBounds.Collar.Bounds
import Submission.Obl.Clifford__collarJetBounds.RimSymbol
import Submission.Obl.Clifford__rimSolutionRows
import Submission.Obl.Clifford__rimDirectionRows
import Submission.Obl.Clifford__collarJetBounds.RimWeight

/-! # Pointwise estimates for both kinds of samples

The equations, the two remainder estimates and the weighted estimate can
all be used on one rectangle around (rim zero, scale zero), independent
of the order. Only after extracting a common tail do we take the bounds
on lower derivatives from the section.
-/

open Submission.Lib Submission.Clifford Filter Set
open Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordRim Submission.Lib.CliffordCollarForm
open scoped Topology ContDiff

set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__collarJetBounds.Collar

variable {H : Profile} {δ : ℝ} {o : Point}

def solutions (H : Profile) (δ : ℝ) (N : ℕ) : Set Profile :=
  {V | InBall H δ V ∧ ∃ k ≥ N, ∃ t ∈ Icc (0:ℝ) 1,
    let e := Real.sqrt (scale k)
    OnPath H (e^2) t (H + e • V)}

/-- The two estimates use different orders of the background V. -/
def Tests (H : Profile) (δ : ℝ) (n : ℕ) (K C : ℝ) (p : Point) (e : ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ V : Profile, InBall H δ V → OnPath H (e^2) t (H + e • V) →
    (CliffordRimJets.Size (n-1) V p K → Estimate n C V p) ∧
    (CliffordRimJets.Size (n+2) V p K → ∀ W : Profile, InBall H δ W →
      ¬ Detected H (e^2) t (H + e • V) W → Estimate n C W p)

theorem rectangle (ho : o ∈ rim) {L : Law} (hr : Regular L o) (heq : Equations L H δ o) :
    ∃ O ∈ 𝓝 o, ∃ A ∈ 𝓝 (0:ℝ), ∀ n : ℕ, 4 ≤ n → ∀ K : ℝ,
      ∃ C : ℝ, 1 ≤ C ∧ ∀ p ∈ O, p ∈ half → ∀ e ∈ A, 0 < e → Tests H δ n K C p e := by
  obtain ⟨M,hm⟩ := scale_germs ho heq
  obtain ⟨U,hu,hs⟩ := rimSolutionRows o ho.2 L hr M
  obtain ⟨D,hd,hd'⟩ := rimDirectionRows o ho.2 L hr M
  obtain ⟨B,hb,hw⟩ := RimWeight.weighted o ho.2 L hr M
  have hall := (hm.and (eventually_mem_set.mpr hu)).and
    ((eventually_mem_set.mpr hd).and (eventually_mem_set.mpr hb))
  rw [nhds_prod_eq] at hall
  obtain ⟨O,hO,A,hA,hsub⟩ := mem_prod_iff.mp hall
  refine ⟨O,hO,A,hA,?_⟩
  intro n hn K
  obtain ⟨R,_,hR⟩ := hs n hn K
  obtain ⟨S,_,hS⟩ := hd' n hn K
  obtain ⟨C,hc,hC⟩ := hw n hn R
  obtain ⟨D',hdc,hD⟩ := hw n hn S
  refine ⟨max C D',hc.trans (le_max_left _ _),?_⟩
  intro p hp hp' e he he' t ht V hv hu
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hsub (a := (p,e)) ⟨hp,he⟩
  have h : AtScale H δ M L p e := h₁ hp' he'
  have sm := CliffordJacobi.regular_near hv.1.1 h.ne
  have low := h.small V hv
  constructor
  · intro hk
    have ha := hR p e h₂ hp' he' t ht V sm low hk (h.sol t ht V hv hu)
    exact enlarge (hC p e h₄ hp' he' t ht V sm low V sm ha) hc (le_max_left _ _)
  · intro hk W hW hdet
    have sm' := CliffordJacobi.regular_near hW.1.1 h.ne
    have ha := hS p e h₃ hp' he' t ht V sm low hk W sm' (h.direction t ht V hv hu W hW hdet)
    exact enlarge (hD p e h₄ hp' he' t ht V sm low W sm' ha) hdc (le_max_right _ _)

def Near (S : Set Profile) (n : ℕ) (p : Point) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ q in 𝓝[half] p, ∀ V ∈ S, Estimate n C V q

def Stages (H : Profile) (δ : ℝ) (N : ℕ) (p : Point) : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    (Bounded (solutions H δ N) (n-1) → Near (solutions H δ N) n p) ∧
    (Bounded (solutions H δ N) (n+2) → Near (samples H δ N) n p)

theorem stages_near (hh : Admissible H) (h0 : Solves 0 H) (hd : 0 < δ)
    (ho : o ∈ rim) (hz : H o = 0) :
    ∃ O ∈ 𝓝 o, ∀ᶠ N in atTop, ∀ p ∈ O, p ∈ rim → Stages H δ N p := by
  obtain ⟨b,hb⟩ := fiber hh hd ho hz
  obtain ⟨L,hr,hl⟩ := RimSymbol.symbol H hh h0 δ hd o ho.1 ho.2 hz b hb
  have heq := transport H hh δ hd o ho.1 ho.2 hz b hb L hl
  obtain ⟨O,hO,A,hA,h⟩ := rectangle ho hr heq
  refine ⟨interior O,interior_mem_nhds.mpr hO,?_⟩
  filter_upwards [scale_tail hA] with N hN p hp hp' n hn
  have hnO : ∀ᶠ q in 𝓝[half] p, q ∈ O :=
    mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hp)
  have hs : ∀ V ∈ solutions H δ N, CliffordReturn.Variation V := fun _ hv => hv.1.1
  constructor
  · intro hlow
    obtain ⟨K,hK⟩ := local_size hs hp' hlow
    obtain ⟨C,hc,hC⟩ := h n hn K
    refine ⟨C,hc,?_⟩
    filter_upwards [hK,hnO,self_mem_nhdsWithin] with q hq hOq hq' V hv
    have hkv := hq V hv
    obtain ⟨hv,k,hk,t,ht,hu⟩ := hv
    exact (hC q hOq hq' _ (hN k hk).2 (hN k hk).1 t ht V hv hu).1 hkv
  · intro hhigh
    obtain ⟨K,hK⟩ := local_size hs hp' hhigh
    obtain ⟨C,hc,hC⟩ := h n hn K
    refine ⟨C,hc,?_⟩
    filter_upwards [hK,hnO,self_mem_nhdsWithin] with q hq hOq hq' W hw
    obtain ⟨hw,k,hk,t,ht,hcase⟩ := hw
    have hj := hC q hOq hq' _ (hN k hk).2 (hN k hk).1 t ht
    rcases hcase with hu | ⟨_,V,hv,hu,hdet⟩
    · have hkw := hq W ⟨hw,k,hk,t,ht,hu⟩
      exact (hj W hw hu).1 ⟨hkw.1, fun j hj => hkw.2 j (by omega)⟩
    · exact (hj V hv hu).2 (hq V ⟨hv,k,hk,t,ht,hu⟩) W hw hdet

theorem localEstimates (hh : Admissible H) (h0 : Solves 0 H) (hd : 0 < δ) :
    ∀ᶠ N in atTop,
      (∀ n : ℕ, 4 ≤ n → Bounded (solutions H δ N) (n-1) → ∀ p ∈ rim, H p = 0 →
        ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ q in 𝓝[half] p, ∀ V ∈ solutions H δ N, Estimate n C V q) ∧
      (JetBounds (solutions H δ N) 0 → ∀ n : ℕ, 4 ≤ n → ∀ p ∈ rim, H p = 0 →
        ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ q in 𝓝[half] p, ∀ V ∈ samples H δ N, Estimate n C V q) := by
  filter_upwards [uniform_rim hh (Stages H δ) (fun _ => stages_near hh h0 hd)] with N h
  refine ⟨fun n hn hb p hp hz => (h p hp hz n hn).1 hb,?_⟩
  intro hsol n hn p hp hz
  obtain ⟨M,hm⟩ := size_inside hsol (n+2)
  exact (h p hp hz n hn).2 ⟨M,fun V hv z hz => hm V hv z hz hz.1⟩

end Submission.Obl.Clifford__collarJetBounds.Collar
