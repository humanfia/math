-- Adapted from: here:o008
import Submission.Lib.ContactMonopole

/-! # Selecting a critical action in a fixed homology class

The generators and representatives can change with the parameter. The
continuity estimate compares representatives by continuation in both
directions. On a regular interval only the local list of critical actions
is needed to differentiate the selected value.
-/

namespace Submission.Lib.FloerMinmax

open Submission.Lib.ContactMonopole Set Filter
open scoped Topology

noncomputable section

/-- Possible supports of representatives of a nonzero class, with their
generator actions at one parameter. -/
structure FilteredClass (G : Type*) where
  action : G → ℝ
  supports : Set (Finset G)
  represented : supports.Nonempty
  nonzero : ∀ z ∈ supports, z.Nonempty
  finiteSpectrum : (action '' {g | ∃ z ∈ supports, g ∈ z}).Finite

namespace FilteredClass

variable {G : Type*}

/-- Representatives of the class of a cycle are its translates by boundaries.
A nonzero class has a generator in the support of every representative. -/
def ofBoundaries {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [Finite G]
    (b : Module.Basis G k V) (B : Submodule k V) (z : V) (hz : z ∉ B)
    (action : G → ℝ) : FilteredClass G where
  action := action
  supports := (fun v => (b.repr v).support) '' {v | v - z ∈ B}
  represented := ⟨_, z, by simp, rfl⟩
  nonzero := by
    rintro _ ⟨v, hv, rfl⟩
    apply Finsupp.support_nonempty_iff.mpr
    intro h
    have hvz : v = 0 := b.repr.map_eq_zero_iff.mp h
    subst v
    exact hz (by simpa using hv)
  finiteSpectrum := (toFinite _).image _

/-- The level of a chain is the largest action in its support. -/
def level (c : FilteredClass G) (z : c.supports) : ℝ :=
  z.val.sup' (c.nonzero _ z.property) c.action

/-- Minimum filtration level among representatives. -/
def minmax (c : FilteredClass G) : ℝ :=
  sInf (range c.level)

private theorem range_level_finite (c : FilteredClass G) : (range c.level).Finite := by
  apply c.finiteSpectrum.subset
  rintro _ ⟨z, rfl⟩
  obtain ⟨g, hg, heq⟩ := Finset.exists_mem_eq_sup' (c.nonzero _ z.property) c.action
  exact ⟨g, ⟨_, z.property, hg⟩, heq.symm⟩

theorem minmax_le_level (c : FilteredClass G) (z : c.supports) : c.minmax ≤ c.level z :=
  csInf_le c.range_level_finite.bddBelow (mem_range_self z)

theorem exists_minimizer (c : FilteredClass G) : ∃ z : c.supports, c.level z = c.minmax := by
  have : Nonempty c.supports := c.represented.to_subtype
  exact (range_nonempty c.level).csInf_mem c.range_level_finite

/-- One critical generator on a minimizing representative carries the selected value. -/
theorem exists_active_generator (c : FilteredClass G) :
    ∃ (z : c.supports) (g : G), g ∈ z.val ∧ c.level z = c.minmax ∧ c.action g = c.minmax := by
  obtain ⟨z, hz⟩ := c.exists_minimizer
  obtain ⟨g, hg, heq⟩ := Finset.exists_mem_eq_sup' (c.nonzero _ z.property) c.action
  exact ⟨z, g, hg, hz, heq.symm.trans hz⟩

/-- Every representative can be continued with filtration increase at most ε. -/
def ContinuesTo {H : Type*} (c : FilteredClass G) (d : FilteredClass H) (ε : ℝ) : Prop :=
  ∀ z : c.supports, ∃ w : d.supports, d.level w ≤ c.level z + ε

theorem minmax_le_of_continuation {H : Type*} {c : FilteredClass G} {d : FilteredClass H}
    {ε : ℝ} (h : c.ContinuesTo d ε) : d.minmax ≤ c.minmax + ε := by
  obtain ⟨z, hz⟩ := c.exists_minimizer
  obtain ⟨w, hw⟩ := h z
  exact (d.minmax_le_level w).trans (hz ▸ hw)

theorem continuousAt_minmax_of_continuation {G : ℝ → Type*}
    (c : (s : ℝ) → FilteredClass (G s)) {r : ℝ}
    (h : ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 r,
      (c r).ContinuesTo (c s) ε ∧ (c s).ContinuesTo (c r) ε) :
    ContinuousAt (fun s => (c s).minmax) r := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε)] with s hs
  rw [Real.dist_eq, abs_lt]
  have h₁ := minmax_le_of_continuation hs.1
  have h₂ := minmax_le_of_continuation hs.2
  constructor <;> linarith

end FilteredClass

/-- A continuous selector of finitely many critical values agrees locally with a
single branch wherever those values are distinct. The index also identifies the
generator on which to evaluate geometric estimates. -/
theorem exists_active_branch {A : ℝ → ℝ} {r : ℝ} {ι : Type*} [Finite ι]
    (f : ι → ℝ → ℝ) (hA : ContinuousAt A r) (hf : ∀ i, ContinuousAt (f i) r)
    (hspectrum : ∀ᶠ s in 𝓝 r, ∃ i, A s = f i s)
    (hsep : Function.Injective (fun i => f i r)) :
    ∃ i, A =ᶠ[𝓝 r] f i := by
  obtain ⟨i, hi⟩ := hspectrum.self_of_nhds
  have hsepN : ∀ᶠ s in 𝓝 r, ∀ j, j ≠ i → A s ≠ f j s := by
    apply eventually_all.mpr
    intro j
    by_cases hji : j = i
    · exact Eventually.of_forall fun _ h => (h hji).elim
    have hri : A r - f j r ≠ 0 := sub_ne_zero.mpr (hi ▸ hsep.ne (Ne.symm hji))
    filter_upwards [(hA.sub (hf j)).eventually_ne hri] with s hs
    exact fun _ => sub_ne_zero.mp hs
  refine ⟨i, ?_⟩
  filter_upwards [hspectrum, hsepN] with s hs huniq
  obtain ⟨j, hj⟩ := hs
  have hji : j = i := by_contra fun h => huniq j h hj
  exact hji ▸ hj

/-- Derivative of the sign-rescaled critical action. -/
theorem hasDerivAt_rescaled_minmax {A : ℝ → ℝ} {r : ℝ} {ι : Type*} [Finite ι]
    (f : ι → ℝ → ℝ) (energy : ι → ℝ)
    (hA : ContinuousAt A r) (hf : ∀ i, HasDerivAt (f i) (-(energy i) / 2) r)
    (hspectrum : ∀ᶠ s in 𝓝 r, ∃ i, A s = f i s)
    (hsep : Function.Injective (fun i => f i r)) :
    ∃ i, A r = f i r ∧ HasDerivAt (fun s => -2 * A s) (energy i) r := by
  obtain ⟨i, hi⟩ := exists_active_branch f hA (fun j => (hf j).continuousAt) hspectrum hsep
  refine ⟨i, hi.self_of_nhds, ?_⟩
  convert ((hi.hasDerivAt_iff.mpr (hf i)).const_mul (-2)) using 1
  ring

/-- Along a critical branch of the functional Q - r E / 2, variations of the
configuration drop out of the derivative. -/
theorem critical_value_derivative {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q E : V → ℝ) {u : ℝ → V} {r : ℝ} (hu : DifferentiableAt ℝ u r)
    (hE : DifferentiableAt ℝ E (u r))
    (hcrit : HasFDerivAt (fun x => Q x - r / 2 * E x) (0 : V →L[ℝ] ℝ) (u r)) :
    HasDerivAt (fun s => Q (u s) - s / 2 * E (u s)) (-(E (u r)) / 2) r := by
  have hbase := hcrit.comp_hasDerivAt r hu.hasDerivAt
  have hchange := (((hasDerivAt_id r).const_sub r).div_const 2).mul
    (hE.hasFDerivAt.comp_hasDerivAt r hu.hasDerivAt)
  convert hbase.add hchange using 1
  · ext s
    simp only [Pi.add_apply, Function.comp_apply, Pi.mul_apply, id_eq]
    ring
  · simp
    ring

/-- On a compact interval, transverse crossings of two continuous action
branches form a finite exceptional set. -/
theorem finite_transverse_crossings {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (htrans : ∀ r ∈ Icc a b, f r = g r → ∃ x y : ℝ,
      HasDerivAt f x r ∧ HasDerivAt g y r ∧ x ≠ y) :
    ({r | f r = g r} ∩ Icc a b).Finite := by
  let Z := {r | f r = g r} ∩ Icc a b
  have hclosed : IsClosed Z := by
    have hset : (f - g) ⁻¹' ({0} : Set ℝ) = {r | f r = g r} := by
      ext r
      exact sub_eq_zero
    simpa [Z, inter_comm, hset] using (hf.sub hg).preimage_isClosed_of_isClosed
      isClosed_Icc (isClosed_singleton (x := (0 : ℝ)))
  have hcompact : IsCompact Z := isCompact_Icc.of_isClosed_subset hclosed inter_subset_right
  apply hcompact.finite
  rw [isDiscrete_iff_nhdsNE]
  intro r hr
  obtain ⟨x, y, hx, hy, hne⟩ := htrans r hr.2 hr.1
  apply inf_principal_eq_bot.mpr
  filter_upwards [(hx.sub hy).eventually_ne (c := 0) (sub_ne_zero.mpr hne)] with s hs
  exact fun h => hs (sub_eq_zero.mpr h.1)

/-- A fixed grading value with a uniformly subquadratic power error makes the
adjusted Chern–Simons value subquadratic on any filter of regular parameters. -/
theorem normalized_tendsto_zero_of_grading_bound {l : Filter ℝ} (hl : l ≤ atTop)
    {q : ℝ → ℝ} {degree C p : ℝ} (hp : p < 2)
    (hgrade : ∀ᶠ r in l, |q r - degree| ≤ C * r ^ p) :
    Tendsto (fun r => q r / r ^ 2) l (𝓝 0) := by
  have hpow : Tendsto (fun r : ℝ => C * r ^ (p - 2)) l (𝓝 0) := by
    simpa [neg_sub] using
      (((tendsto_rpow_neg_atTop (sub_pos.mpr hp)).mono_left hl).const_mul C)
  have herr : Tendsto (fun r => (q r - degree) / r ^ 2) l (𝓝 0) := by
    apply squeeze_zero_norm' _ hpow
    filter_upwards [hgrade, (eventually_gt_atTop (0 : ℝ)).filter_mono hl] with r hr hr0
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg r), Real.rpow_sub hr0,
      Real.rpow_two, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hr (sq_nonneg r)
  have hd : Tendsto (fun r : ℝ => degree / r ^ 2) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).mono_left hl)
  simpa [← add_div] using herr.add hd

/-- The critical points in one regular spectral window. The action functions
only have to list the spectrum near r, and the generator labels only refer to
the fiber at r. -/
structure RegularSpectrum {G : ℝ → Type*} (c : (s : ℝ) → FilteredClass (G s))
    (energy : (s : ℝ) → G s → ℝ) (r : ℝ) where
  count : ℕ
  value : Fin count → ℝ → ℝ
  point : Fin count → G r
  atPoint : ∀ i, value i r = (c r).action (point i)
  derivative : ∀ i, HasDerivAt (value i) (-(energy r (point i)) / 2) r
  distinct : Function.Injective (fun i => value i r)
  lists : ∀ᶠ s in 𝓝 r, ∀ z : (c s).supports, ∀ g ∈ z.val, ∃ i, (c s).action g = value i s

/-- Select a single generator for each parameter. At every large regular
parameter this generator carries both the min-max action and its derivative.
The grading comparison holds on the selected generators themselves. -/
theorem select_fixed_class_action {G : ℝ → Type*} (c : (s : ℝ) → FilteredClass (G s))
    (energy : (s : ℝ) → G s → ℝ) (S : Set ℝ) {r₀ degree C p : ℝ} (hp : p < 2)
    (hS : ∀ a b, (S ∩ Icc a b).Finite)
    (hcont : ∀ r ≥ r₀, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 r,
      (c r).ContinuesTo (c s) ε ∧ (c s).ContinuesTo (c r) ε)
    (hreg : ∀ r ≥ r₀, r ∉ S → Nonempty (RegularSpectrum c energy r))
    (hgrade : ∀ r ≥ r₀, r ∉ S → ∀ g,
      |r * energy r g + 2 * (c r).action g - degree| ≤ C * r ^ p) :
    ∃ σ : (r : ℝ) → G r,
      (∀ r ≥ r₀, r ∉ S → (c r).action (σ r) = (c r).minmax) ∧
      ActionBranches S (fun r => -2 * (c r).minmax) (fun r => energy r (σ r)) := by
  classical
  let A (r : ℝ) := -2 * (c r).minmax
  have hA (r : ℝ) (hr : r₀ ≤ r) :=
    FilteredClass.continuousAt_minmax_of_continuation c (hcont r hr)
  have hchoose (r : ℝ) : ∃ g : G r, r₀ ≤ r → r ∉ S →
      (c r).action g = (c r).minmax ∧ HasDerivAt A (energy r g) r := by
    by_cases h : r₀ ≤ r ∧ r ∉ S
    · obtain ⟨w⟩ := hreg r h.1 h.2
      have hnear : ∀ᶠ s in 𝓝 r, ∃ i, (c s).minmax = w.value i s := by
        filter_upwards [w.lists] with s hs
        obtain ⟨z, g, hg, _, hval⟩ := (c s).exists_active_generator
        exact hval ▸ hs z g hg
      obtain ⟨i, hi, hd⟩ := hasDerivAt_rescaled_minmax w.value (fun i => energy r (w.point i))
        (hA r h.1) w.derivative hnear w.distinct
      exact ⟨w.point i, fun _ _ => ⟨((w.atPoint i).symm.trans hi.symm), hd⟩⟩
    · obtain ⟨_, g, _⟩ := (c r).exists_active_generator
      exact ⟨g, fun hr hs => (h ⟨hr, hs⟩).elim⟩
  choose σ hσ using hchoose
  refine ⟨σ, fun r hr hs => (hσ r hr hs).1, hS, ?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop r₀] with r hr
    exact (hA r hr).const_mul _
  · apply eventually_inf_principal.mpr
    filter_upwards [eventually_ge_atTop r₀] with r hr
    exact fun hs => (hσ r hr hs).2
  · apply normalized_tendsto_zero_of_grading_bound inf_le_left (C := C) (degree := degree) hp
    apply eventually_inf_principal.mpr
    filter_upwards [eventually_ge_atTop r₀] with r hr hs
    simpa [(hσ r hr hs).1, neg_mul] using hgrade r hr hs (σ r)

end

end Submission.Lib.FloerMinmax
