/- Adapted from this LOT tree, o283, branch x1017, commit 12abe255e34030f9ba73e13c1fc4628338c19074.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/StripWidth.lean.
   Only this helper is reused (renamed into our namespace); the refuted o283 theorem is not used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Interface
import Submission.Lib.K4PotentialStripAtlas.Narrowing.StripMultiplicity
import Submission.Lib.K4PotentialStripAtlas.Narrowing.StripMass

/-!
# The frozen width from a strip refinement of one chart level

Any finite family of charts at one original level (path packets, a path packet together with an
atlas fragment, atlas fragments) can be refined by a finite menu of velocity strips per parent and
midpoint bins (lib `K4PotentialStripAtlas.Narrowing`, x0945). When the refined frames are narrow
by the gain `Ξ`, a parent list decodes the parents at the terminal observation, and the covered
incidences carry the requested mass, the refined charts are literally the frozen width. The
lists are the actual label multiplicities at the terminal observation, so no tempering occurs;
their size is the parent list times the menu size times the midpoint-bin slack.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open Submission.Lib.K4XInterface Submission.Lib.K4PotentialStripAtlas.Narrowing
open scoped ENNReal

noncomputable section

open Classical in
/-- The refined labels that carry an incidence at a terminal observation. -/
def stripLabelList {α : Type} [Fintype α] {W T : ℕ} (d : StripRefinement α)
    (p : α → StripParent W T) (B : Fin W → ℝ) (aL : ℝ) (γ : Fin W)
    (o : EuclideanSpace ℝ (Fin 3) × ℤ) : Finset d.Label :=
  Finset.univ.filter (fun a : d.Label => (p a.1).world = γ ∧
    ∃ x ∈ d.incidence p a, gobs (B γ) aL x = o)

/-- **Width from a strip refinement.** The refined charts of one level, indexed through an
enumeration of the labels, are the frozen width system at that level. -/
theorem width_of_strip_refinement {α : Type} [Fintype α] {W : ℕ}
    {Nk L : ℝ} {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ}
    {m : ℕ} {r : ℕ → ℝ} {T : ℕ → ℕ} {nw : ℕ → ℝ} {Ξ : ℝ} {Mi Di : ℕ} {τ : ℝ}
    (i : ℕ) (hi : i < m) (hroom : r i + 2 * Ξ * L ≤ L)
    (d : StripRefinement α) (p : α → StripParent W (T i))
    {M D : ℕ} {κ : ℝ} (hold : ∀ b, (p b).Valid Nk M D κ (r i) B E)
    (hdisj : ∀ b b', b ≠ b' → (p b).world = (p b').world →
      (p b).timeIndex = (p b').timeIndex → Disjoint (p b).trajectories (p b').trajectories)
    (hN : 1 ≤ Nk) (hM : M ≤ Mi) (hMi : 2 * Nk ^ M + 2 * (d.count : ℝ) + 2 ≤ Nk ^ Mi)
    (hDi : max D 1 ≤ Di)
    (hκ : 1 ≤ κ) (hκτ : κ ≤ Nk ^ τ) (h4 : 4 ≤ Nk ^ τ) (hB : ∀ w, 0 ≤ B w)
    (hr : 0 < d.radius) (he : ∀ b i, ‖d.tangent b i‖ = 1) (hn : ∀ b i, ‖d.normal b i‖ = 1)
    (hen : ∀ b i, inner ℝ (d.tangent b i) (d.normal b i) = 0)
    (hdata : ∀ a : d.Label,
      ‖d.center p a‖ + ‖d.velocity p a‖ ≤ Nk ^ Mi ∧
      (∑ i : Fin 2, ∑ j : Fin 2, (|d.frame p κ a i j| + |(d.frame p κ a)⁻¹ i j|)) ≤ Nk ^ Mi ∧
      (∑ i : Fin 2, ∑ j : Fin 2, |d.frame p κ a i j|) ≤ Nk ^ τ / (2 : ℝ) ^ T i)
    (hcard : (Fintype.card d.Label : ℝ) ≤ Nk ^ Mi)
    (oldList : Fin W → (EuclideanSpace ℝ (Fin 3) × ℤ) → Finset α)
    (hknown : ∀ b x, x ∈ (p b).incidences →
      b ∈ oldList (p b).world (gobs (B (p b).world) (delta Nk L) x))
    (hlist : ∀ γ o, ((oldList γ o).card : ℝ) * ((d.count : ℝ) * (2 * d.normalBudget + 1)) ≤
      Nk ^ τ)
    (hdet : ∀ a : d.Label,
      |Matrix.det (d.frame p κ a)| * (4 : ℝ) ^ T i ≤ Nk ^ (-(nw i + Ξ * L)))
    (hbins : κ ≤ (d.bins : ℝ) * d.radius)
    (hmass : ENNReal.ofReal (Nk ^ (-τ)) ≤ ∑ b, ENNReal.ofReal (ω (p b).world) *
      ((ν (p b).world).prod volume) (d.coveredIncidences p b)) :
    Width Nk L W ω ν E B m r T nw Ξ Mi Di τ := by
  classical
  let e : d.Label ≃ Fin (Fintype.card d.Label) := Fintype.equivFin d.Label
  have hvalid := d.valid p hold hN hM hκ hκτ h4 hB hr he hn hen hMi hdata
  refine ⟨i, hi, hroom, Fintype.card d.Label, fun b => (p (e.symm b).1).world,
    fun b => (p (e.symm b).1).timeIndex, fun b => d.center p (e.symm b),
    fun b => d.velocity p (e.symm b), fun b => d.frame p κ (e.symm b),
    fun b => (p (e.symm b).1).test, fun b => d.assignment p (e.symm b),
    fun b => d.incidence p (e.symm b),
    fun γ o => (stripLabelList d p B (delta Nk L) γ o).map e.toEmbedding, hcard, ?_, ?_, ?_, ?_⟩
  · intro b b' hbb' hw hj
    exact d.assignment_disjoint p hdisj (fun h => hbb' (e.symm.injective h)) hw hj
  · intro γ o
    rw [Finset.card_map]
    have h := d.observation_multiplicity p hold hr oldList hknown γ o
    have h' : ((stripLabelList d p B (delta Nk L) γ o).card : ℝ) ≤
        ((oldList γ o).card : ℝ) * ((d.count : ℝ) * (2 * d.normalBudget + 1)) := by
      exact_mod_cast h
    exact h'.trans (hlist γ o)
  · intro b
    refine ⟨?_, hdet (e.symm b)⟩
    have hv := hvalid (e.symm b)
    refine gchart_mono hv hN le_rfl hDi (by linarith) le_rfl (hB _) (fun _ => ?_)
    intro x hx
    rw [Finset.mem_map_equiv]
    simp only [stripLabelList, Finset.mem_filter, Finset.mem_univ, true_and]
    first
    | exact ⟨rfl, x, hx, rfl⟩
    | exact ⟨x, hx, rfl⟩
  · calc
      ENNReal.ofReal (Nk ^ (-τ)) ≤ _ := hmass
      _ = ∑ a : d.Label, ENNReal.ofReal (ω (p a.1).world) *
          ((ν (p a.1).world).prod volume) (d.incidence p a) :=
        (d.sum_weighted_incidence p hold hr hn hbins ω
          (fun w => (ν w).prod volume)).symm
      _ = _ := (Equiv.sum_comp e.symm (fun a : d.Label => ENNReal.ofReal (ω (p a.1).world) *
          ((ν (p a.1).world).prod volume) (d.incidence p a))).symm

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
