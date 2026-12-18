import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordGauge
import Submission.Lib.CliffordProfile
import Submission.Lib.CliffordReturn
import Submission.Obl.Clifford__collarJetBounds.Collar
import Submission.Obl.Clifford__collarJetBounds.CollarMax
import Submission.Obl.Clifford__collarJetBounds.LocalEstimates
set_option linter.unusedVariables false

/-!
# `Submission.Clifford.collarJetBounds`

The two row estimates combine with `RimSymbol.symbol` and `RimWeight.weighted`
to give, near each rim zero of `H` and for a tail of dimensions, a pointwise
estimate for one degenerate operator applied to all partial derivatives
through a given order (`LocalEstimates`). Here that estimate is turned into
bounds on the whole section. The one-sided maximum
principle (`CollarMax.bernstein`) gives a contact bound for the squared jet,
the quadratic barrier (`small_of_test`) bounds the jet near the rim zero by
a constant plus a small multiple of its size on the section, and `extend`
absorbs this multiple and treats all other points of the section. The
solutions are bounded first. Their bounds of all orders are the
coefficient bounds needed for the undetected directions.
-/

open Submission.Lib
open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Filter Set
open scoped Topology ContDiff

set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__collarJetBounds.Collar

open Submission.Lib.CliffordJets Submission.Lib.CliffordReturn
open Submission.Lib.CliffordCollarForm

variable {H : Profile} {δ : ℝ} {N n : ℕ} {S T : Set Profile} {p : Point} {C : ℝ}

theorem solutions_subset (H : Profile) (δ : ℝ) (N : ℕ) :
    solutions H δ N ⊆ samples H δ N := by
  rintro V ⟨hb,k,hk,t,ht,hp⟩
  exact ⟨hb,k,hk,t,ht,Or.inl hp⟩

theorem jetBounds_mono (h : S ⊆ T) {a : ℝ} (hb : JetBounds T a) : JetBounds S a :=
  fun j => (hb j).imp fun _ hC V hV => hC V (h hV)

/-- A uniform pointwise estimate near a rim point gives the local smallness
used by `extend`, by the one-sided maximum principle and the quadratic barrier. -/
theorem small_of_estimate (hs : ∀ V ∈ S, Variation V)
    (hi : ∀ t : ℝ, 0 < t → JetBounds S t) (hp : p ∈ rim) (hC : 1 ≤ C)
    (he : ∀ᶠ q in 𝓝[half] p, ∀ V ∈ S, Estimate n C V q) : Small S n id p := by
  obtain ⟨K,c,hc,hK,hb⟩ := CollarMax.bernstein n C p.1 hC
  have hr : 0 < radius p := by rw [section_radius hp.1]; exact one_pos
  obtain ⟨x,s⟩ := p
  obtain rfl : s = 0 := hp.2
  refine small_of_test (E := energy n) hi (raw hs n hr) hc hK ?_
  filter_upwards [he,self_mem_nhdsWithin,
    (eventually_ne_nhds (section_ne hp.1)).filter_mono nhdsWithin_le_nhds] with q hq hq' hne V hV
  exact hb V q (CliffordJacobi.regular_near (hs V hV).1 hne).self_of_nhds hq' (hq V hV)

/-- Bounds through the face, first for the solutions and then for all samples. -/
theorem through_face (hh : Admissible H) (h0 : Solves 0 H) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ N in atTop,
      (∀ a : ℝ, 0 < a → JetBounds (samples H δ N) a) → JetBounds (samples H δ N) 0 := by
  filter_upwards [extend hh,self_mem_nhdsWithin] with δ hext hδ
  filter_upwards [localEstimates hh h0 hδ] with N hN hint
  have hball : ∀ V ∈ samples H δ N, InBall H δ V := fun V hV => hV.1
  have hsub := solutions_subset H δ N
  have hint' : ∀ t : ℝ, 0 < t → JetBounds (solutions H δ N) t :=
    fun t ht => jetBounds_mono hsub (hint t ht)
  have hsol : JetBounds (solutions H δ N) 0 :=
    hext _ (fun V hV => hball V (hsub hV)) hint' fun n hn hB p hp hz => by
      obtain ⟨C,hC,he⟩ := hN.1 n hn hB p hp hz
      exact small_of_estimate (fun V hV => (hball V (hsub hV)).1) hint' hp hC he
  exact hext _ hball hint fun n hn _ p hp hz => by
    obtain ⟨C,hC,he⟩ := hN.2 hsol n hn p hp hz
    exact small_of_estimate (fun V hV => (hball V hV).1) hint hp hC he

end Submission.Obl.Clifford__collarJetBounds.Collar

theorem Submission.Clifford.collarJetBounds : ∀ H : Submission.Lib.CliffordProfile.Profile, Submission.Lib.CliffordProfile.Admissible H → Submission.Lib.CliffordReturn.Transverse H → Submission.Lib.CliffordProfile.Solves 0 H → ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ᶠ N in Filter.atTop, (∀ a : ℝ, 0 < a → Submission.Lib.CliffordGauge.JetBounds (Submission.Lib.CliffordGauge.samples H δ N) a) → Submission.Lib.CliffordGauge.JetBounds (Submission.Lib.CliffordGauge.samples H δ N) 0 :=
  fun _ hh _ h0 => Submission.Obl.Clifford__collarJetBounds.Collar.through_face hh h0
