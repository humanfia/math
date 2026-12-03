import Submission.Obl.k4_profile_adapted_degree_reduction.NativeAtlas
import Submission.Lib.K4PotentialStripAtlas.Narrowing.StripDataBounds
import Submission.Lib.K4PotentialStripAtlas.Narrowing.StripMultiplicity
import Submission.Lib.K4PotentialStripAtlas.Narrowing.StripMass

/-!
# Velocity strips of a potential atlas give the frozen width exit

The planar regime of degree reduction: when the lines of the potential-atlas
charts have their normalized velocities in finitely many thin strips, the
accepted strip-refinement engine of `Submission.Lib.K4PotentialStripAtlas.Narrowing`
(imported, not copied) refines every chart into moving slabs. The slabs keep the
old quadratic test and the original world, time block, lines and events. Each slab's
frame determinant gains the strip factor `κ (1 + D) r`.

* `wi_of_family`: any finite family of genuine charts at an original level, with
  a determinant gain, a multiplicity bound and mass, is the frozen width exit `wi`.
* `AtlasData.stripParent` (x1055, `NativeAtlas`): the atlas charts as strip parents.
* `wi_of_atlas_strips`: a strip refinement of a valid potential atlas whose covered
  incidences carry original mass at least `N^-τ` gives `wi`.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory
open Submission.Lib.K4PotentialStripAtlas.Narrowing
open Submission.Lib.K4VelocityStrips Submission.Lib.K4XInterface

noncomputable section

open Classical in
/-- A finite family of genuine charts at an original level with the determinant
gain, a per-observation multiplicity bound and enough original mass is the
frozen width exit. The lists are exactly the charts met by an observation. -/
theorem wi_of_family {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {r : ℕ → ℝ} {T : ℕ → ℕ}
    {nw : ℕ → ℝ} {gain : ℝ} {Mi Di : ℕ} {τ : ℝ}
    {ι : Type} [Fintype ι] (i : ℕ) (hi : i < m) (hdepth : r i + 2 * gain * L ≤ L)
    (γ₂ : ι → Fin W) (j₂ : ι → Fin (2 ^ T i)) (c₂ u₂ : ι → P2)
    (Q₂ : ι → Matrix (Fin 2) (Fin 2) ℝ) (R₂ : ι → Po) (A₂ : ι → Set Ln)
    (F₂ : ι → Set Ev)
    (hcard : (Fintype.card ι : ℝ) ≤ Nk ^ Mi)
    (hdisj : ∀ b b', b ≠ b' → γ₂ b = γ₂ b' → j₂ b = j₂ b' → Disjoint (A₂ b) (A₂ b'))
    (hmult : ∀ γ₁ o, ((Finset.univ.filter (fun b => γ₂ b = γ₁ ∧
      ∃ p ∈ F₂ b, obs (B γ₁) (δ Nk L) p = o)).card : ℝ) ≤ Nk ^ τ)
    (hchart : ∀ b, gchart Nk Mi Di (Nk ^ τ) (T i) ((j₂ b : ℕ) : ℝ) (r i) (B (γ₂ b))
      (E (γ₂ b)) (c₂ b) (u₂ b) (Q₂ b) (R₂ b) (A₂ b) (F₂ b) True)
    (hdet : ∀ b, |Matrix.det (Q₂ b)| * (4 : ℝ) ^ T i ≤ Nk ^ (-(nw i + gain * L)))
    (hmass : ENNReal.ofReal (Nk ^ (-τ)) ≤
      ∑ b, ENNReal.ofReal (ω (γ₂ b)) * ((ν (γ₂ b)).prod volume) (F₂ b)) :
    wi Nk L W ω ν E B m r T nw gain Mi Di τ := by
  set e := Fintype.equivFin ι
  let lst : Fin W → Ob → Finset (Fin (Fintype.card ι)) :=
    fun γ₁ o => (Finset.univ.filter (fun b => γ₂ b = γ₁ ∧
      ∃ p ∈ F₂ b, obs (B γ₁) (δ Nk L) p = o)).map e.toEmbedding
  refine ⟨i, hi, hdepth, Fintype.card ι, γ₂ ∘ e.symm, j₂ ∘ e.symm, c₂ ∘ e.symm,
    u₂ ∘ e.symm, Q₂ ∘ e.symm, R₂ ∘ e.symm, A₂ ∘ e.symm, F₂ ∘ e.symm, lst, hcard,
    ?_, ?_, ?_, ?_⟩
  · intro b b' hbb' hγ hj
    exact hdisj (e.symm b) (e.symm b') (fun h => hbb' (e.symm.injective h)) hγ hj
  · intro γ₁ o
    simp only [lst, Finset.card_map]
    exact hmult γ₁ o
  · intro b
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := hchart (e.symm b)
    refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_⟩, hdet (e.symm b)⟩
    intro p hp
    simp only [lst, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply]
    exact ⟨e.symm b, ⟨rfl, p, hp, rfl⟩, e.apply_symm_apply b⟩
  · calc ENNReal.ofReal (Nk ^ (-τ)) ≤ _ := hmass
      _ = ∑ b, ENNReal.ofReal (ω ((γ₂ ∘ e.symm) b)) *
            ((ν ((γ₂ ∘ e.symm) b)).prod volume) ((F₂ ∘ e.symm) b) :=
          (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).symm

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- Every potential-atlas chart is a valid strip parent at the atlas slack. -/
theorem AtlasData.Valid.stripParent_valid
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i) (b : Fin d.C₂) :
    (d.stripParent T γ j R hj b).Valid Nk Mf Df (Nk ^ α) (r d.i) B E := by
  obtain ⟨-, -, -, -, -, -, -, -, hcharts, -, -⟩ := hd
  obtain ⟨-, h, -⟩ := hcharts b
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, trivial⟩

/-- The atlas terminal lists know every incidence of a strip parent. -/
theorem AtlasData.Valid.stripParent_known
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i) (b : Fin d.C₂) (x : Ev)
    (hx : x ∈ (d.stripParent T γ j R hj b).incidences) :
    b ∈ d.lst₂ (d.stripParent T γ j R hj b).world
      (gobs (B (d.stripParent T γ j R hj b).world) (gδ Nk L) x) := by
  obtain ⟨-, -, -, -, -, -, -, -, hcharts, -, -⟩ := hd
  obtain ⟨-, h, -⟩ := hcharts b
  exact h.2.2.2.2.2.2.2.2.2.2.2 x hx

/-- The planar exit for arbitrary strip parents at one original level: a strip
refinement whose covered incidences carry original mass at least `N^-τ` is the
frozen width exit. The parents need old lists, old whole-trajectory disjointness
and an old determinant bound `X`; the strip factor brings `X` to the width gain. -/
theorem wi_of_strip_parents {α : Type} [Fintype α] {Nk L : ℝ} {W : ℕ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Ln} {E : Fin W → Set Ev} {B : Fin W → ℝ}
    {m : ℕ} {r : ℕ → ℝ} {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain : ℝ}
    {M D Mi Di : ℕ} {κ τ X Λl H₁ H₂ : ℝ} (i : ℕ) (hi : i < m)
    (hdepth : r i + 2 * gain * L ≤ L)
    (p : α → StripParent W (T i)) (hold : ∀ b, (p b).Valid Nk M D κ (r i) B E)
    (hdisjOld : ∀ b b', b ≠ b' → (p b).world = (p b').world →
      (p b).timeIndex = (p b').timeIndex → Disjoint (p b).trajectories (p b').trajectories)
    (oldList : Fin W → Ob → Finset α)
    (hknown : ∀ b x, x ∈ (p b).incidences →
      b ∈ oldList (p b).world (gobs (B (p b).world) (gδ Nk L) x))
    (hlist : ∀ γ₁ o, ((oldList γ₁ o).card : ℝ) ≤ Λl)
    (hdetOld : ∀ b, |Matrix.det (p b).frame| * (4 : ℝ) ^ T i ≤ X)
    (sr : StripRefinement α)
    (hN : 1 ≤ Nk) (hB : ∀ w, 0 ≤ B w)
    (hκ1 : 1 ≤ κ) (hκτ : κ ≤ Nk ^ τ) (h4 : 4 ≤ Nk ^ τ)
    (hr : 0 < sr.radius)
    (he : ∀ b i, ‖sr.tangent b i‖ = 1) (hn : ∀ b i, ‖sr.normal b i‖ = 1)
    (hen : ∀ b i, inner ℝ (sr.tangent b i) (sr.normal b i) = 0)
    (hbins : κ ≤ (sr.bins : ℝ) * sr.radius)
    (hH₁ : 1 ≤ H₁) (hH₂ : 1 ≤ H₂) (hclock : (2 : ℝ) ^ T i ≤ H₁) (hfH : Nk ^ M ≤ H₁)
    (hoffset : ∀ b i, (sr.bins : ℝ) * sr.radius + 2 * |sr.offset b i| ≤ H₂)
    (hcenter : 4 * H₁ ^ 2 * H₂ ≤ Nk ^ Mi)
    (hentries : Nk ^ M * (2 * (κ + (1 + (sr.normalBudget : ℝ)) * sr.radius +
      κ⁻¹ + ((1 + (sr.normalBudget : ℝ)) * sr.radius)⁻¹)) ≤ Nk ^ Mi)
    (hsize : κ * (2 * (κ + (1 + (sr.normalBudget : ℝ)) * sr.radius)) ≤ Nk ^ τ)
    (hformat : 2 * Nk ^ M + 2 * (sr.count : ℝ) + 2 ≤ Nk ^ Mi)
    (hM : M ≤ Mi) (hDi : max D 1 ≤ Di)
    (hcard : (Fintype.card α : ℝ) * ((sr.count : ℝ) * (2 * (sr.bins : ℝ) + 1)) ≤ Nk ^ Mi)
    (hmult : Λl * ((sr.count : ℝ) * (2 * (sr.normalBudget : ℝ) + 1)) ≤ Nk ^ τ)
    (hgainDet : X * (κ * (1 + (sr.normalBudget : ℝ)) * sr.radius) ≤
      Nk ^ (-(nw i + gain * L)))
    (hmass : ENNReal.ofReal (Nk ^ (-τ)) ≤ ∑ b, ENNReal.ofReal (ω (p b).world) *
      ((ν (p b).world).prod volume) (sr.coveredIncidences p b)) :
    wi Nk L W ω ν E B m r T nw gain Mi Di τ := by
  classical
  have hκ0 : 0 < κ := lt_of_lt_of_le zero_lt_one hκ1
  have hτ0 : 0 < Nk ^ τ := lt_of_lt_of_le hκ0 hκτ
  have hpow2 : (0 : ℝ) < (2 : ℝ) ^ T i := by positivity
  have hdata : ∀ a : sr.Label,
      ‖sr.center p a‖ + ‖sr.velocity p a‖ ≤ Nk ^ Mi ∧
      (∑ i : Fin 2, ∑ j : Fin 2,
        (|sr.frame p κ a i j| + |(sr.frame p κ a)⁻¹ i j|)) ≤ Nk ^ Mi ∧
      (∑ i : Fin 2, ∑ j : Fin 2, |sr.frame p κ a i j|) ≤ Nk ^ τ / (2 : ℝ) ^ T i := by
    intro a
    obtain ⟨h1, h2, h3⟩ := sr.physical_data_bounds p hold hH₁ hH₂ hκ0 hr hclock hfH
      he hn hen hoffset a
    refine ⟨h1.trans hcenter, h2.trans hentries, h3.trans ?_⟩
    exact div_le_div_of_nonneg_right hsize hpow2.le
  have hvalid : ∀ a : sr.Label,
      (sr.refinedParent p κ a).Valid Nk Mi (max D 1) (Nk ^ τ) (r i) B E :=
    fun a => sr.valid p hold hN hM hκ1 hκτ h4 hB hr he hn hen hformat hdata a
  refine wi_of_family (ι := sr.Label) i hi hdepth
    (fun a => (p a.1).world) (fun a => (p a.1).timeIndex)
    (fun a => sr.center p a) (fun a => sr.velocity p a)
    (fun a => sr.frame p κ a) (fun a => (p a.1).test)
    (fun a => sr.assignment p a) (fun a => sr.incidence p a) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [sr.label_card]
    exact_mod_cast hcard
  · intro a a' hne hw ht
    exact sr.assignment_disjoint p hdisjOld hne hw ht
  · intro γ₁ o
    have hcount := sr.observation_multiplicity p hold hr oldList hknown γ₁ o
    calc ((Finset.univ.filter (fun a : sr.Label => (p a.1).world = γ₁ ∧
            ∃ x ∈ sr.incidence p a, obs (B γ₁) (δ Nk L) x = o)).card : ℝ)
        ≤ ((oldList γ₁ o).card : ℝ) * ((sr.count : ℝ) * (2 * (sr.normalBudget : ℝ) + 1)) := by
          exact_mod_cast hcount
      _ ≤ Λl * ((sr.count : ℝ) * (2 * (sr.normalBudget : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (hlist γ₁ o) (by positivity)
      _ ≤ Nk ^ τ := hmult
  · intro a
    exact gchart_mono (hvalid a) hN le_rfl hDi hτ0 le_rfl (hB _) id
  · intro a
    have hcomp := strip_composite_determinant (p a.1).frame (T i) hκ0
      (show (0 : ℝ) ≤ (sr.normalBudget : ℝ) by positivity) hr (he a.1 a.2.1) (hn a.1 a.2.1)
      (hen a.1 a.2.1)
    change |Matrix.det ((p a.1).frame * stripLocalFrame κ (sr.normalBudget : ℝ) sr.radius
      (sr.tangent a.1 a.2.1) (sr.normal a.1 a.2.1))| * (4 : ℝ) ^ T i ≤ _
    rw [hcomp]
    have hgain0 : 0 ≤ κ * (1 + (sr.normalBudget : ℝ)) * sr.radius := by positivity
    exact (mul_le_mul_of_nonneg_right (hdetOld a.1) hgain0).trans hgainDet
  · have hsum := sr.sum_weighted_incidence p hold hr hn hbins ω (fun w => (ν w).prod volume)
    calc ENNReal.ofReal (Nk ^ (-τ)) ≤ _ := hmass
      _ = ∑ a : sr.Label, ENNReal.ofReal (ω (p a.1).world) *
            ((ν (p a.1).world).prod volume) (sr.incidence p a) := hsum.symm

/-- The planar exit for the potential atlas itself: its charts are the strip
parents, its terminal lists are the old lists, and the old determinant bound is
the atlas bound `N^-(nw + βL)`. -/
theorem AtlasData.Valid.wi_of_strips
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i)
    (sr : StripRefinement (Fin d.C₂))
    {Mi Di : ℕ} {τ H₁ H₂ : ℝ}
    (hN : 1 ≤ Nk) (hL : 0 ≤ L) (hB : ∀ w, 0 ≤ B w)
    (hα1 : 1 ≤ Nk ^ α) (hατ : Nk ^ α ≤ Nk ^ τ) (h4 : 4 ≤ Nk ^ τ)
    (hr : 0 < sr.radius)
    (he : ∀ b i, ‖sr.tangent b i‖ = 1) (hn : ∀ b i, ‖sr.normal b i‖ = 1)
    (hen : ∀ b i, inner ℝ (sr.tangent b i) (sr.normal b i) = 0)
    (hbins : Nk ^ α ≤ (sr.bins : ℝ) * sr.radius)
    (hH₁ : 1 ≤ H₁) (hH₂ : 1 ≤ H₂) (hclock : (2 : ℝ) ^ T d.i ≤ H₁) (hfH : Nk ^ Mf ≤ H₁)
    (hoffset : ∀ b i, (sr.bins : ℝ) * sr.radius + 2 * |sr.offset b i| ≤ H₂)
    (hcenter : 4 * H₁ ^ 2 * H₂ ≤ Nk ^ Mi)
    (hentries : Nk ^ Mf * (2 * (Nk ^ α + (1 + (sr.normalBudget : ℝ)) * sr.radius +
      (Nk ^ α)⁻¹ + ((1 + (sr.normalBudget : ℝ)) * sr.radius)⁻¹)) ≤ Nk ^ Mi)
    (hsize : Nk ^ α * (2 * (Nk ^ α + (1 + (sr.normalBudget : ℝ)) * sr.radius)) ≤ Nk ^ τ)
    (hformat : 2 * Nk ^ Mf + 2 * (sr.count : ℝ) + 2 ≤ Nk ^ Mi)
    (hMf : Mf ≤ Mi) (hDi : max Df 1 ≤ Di)
    (hcard : (d.C₂ : ℝ) * ((sr.count : ℝ) * (2 * (sr.bins : ℝ) + 1)) ≤ Nk ^ Mi)
    (hmult : Nk ^ α * ((sr.count : ℝ) * (2 * (sr.normalBudget : ℝ) + 1)) ≤ Nk ^ τ)
    (hgainDet : Nk ^ α * (1 + (sr.normalBudget : ℝ)) * sr.radius ≤ Nk ^ (-(gain * L)))
    (hdepth : r d.i + 2 * gain * L ≤ L)
    (hmass : ENNReal.ofReal (Nk ^ (-τ)) ≤ ∑ b, ENNReal.ofReal (ω (γ (d.Χ b))) *
      ((ν (γ (d.Χ b))).prod volume) (sr.coveredIncidences (d.stripParent T γ j R hj) b)) :
    wi Nk L W ω ν E B m r T nw gain Mi Di τ := by
  have hβ : 0 ≤ d.β := hd.2.2.2.1.le
  have hdetOld : ∀ b, |Matrix.det (d.stripParent T γ j R hj b).frame| * (4 : ℝ) ^ T d.i ≤
      Nk ^ (-(nw d.i + d.β * L)) := by
    intro b
    obtain ⟨-, -, -, -, -, -, -, -, hcharts, -, -⟩ := hd
    exact (hcharts b).2.2.2.2.2.1
  refine wi_of_strip_parents (X := Nk ^ (-(nw d.i + d.β * L))) (Λl := Nk ^ α)
    d.i hd.1 hdepth (d.stripParent T γ j R hj) (hd.stripParent_valid hj) ?_ d.lst₂
    (fun b x hx => hd.stripParent_known hj b x hx) ?_ hdetOld sr hN hB hα1 hατ h4 hr
    he hn hen hbins hH₁ hH₂ hclock hfH hoffset hcenter hentries hsize hformat hMf hDi
    (by rw [Fintype.card_fin]; exact hcard) hmult ?_ hmass
  · intro b b' hbb hw' ht'
    obtain ⟨-, -, -, -, -, -, hdisj, -⟩ := hd
    apply hdisj b b' hbb hw'
    exact congrArg (fun z : Fin (2 ^ T d.i) => (z : ℕ)) ht'
  · intro γ₁ o
    obtain ⟨-, -, -, -, -, -, -, hlst, -⟩ := hd
    exact hlst γ₁ o
  · have hNpos : 0 < Nk := lt_of_lt_of_le zero_lt_one hN
    calc Nk ^ (-(nw d.i + d.β * L)) * (Nk ^ α * (1 + (sr.normalBudget : ℝ)) * sr.radius)
        ≤ Nk ^ (-(nw d.i + d.β * L)) * Nk ^ (-(gain * L)) :=
          mul_le_mul_of_nonneg_left hgainDet (by positivity)
      _ = Nk ^ (-(nw d.i + gain * L) + -(d.β * L)) := by
          rw [← Real.rpow_add hNpos]
          ring_nf
      _ ≤ Nk ^ (-(nw d.i + gain * L)) := by
          apply Real.rpow_le_rpow_of_exponent_le hN
          nlinarith [mul_nonneg hβ hL]

end
end Submission.Obl.k4_profile_adapted_degree_reduction
