/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/KernelReferences.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/KernelReferences.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ObservationExtension
import Submission.Obl.br3_selected_profile_affine_block_laws.ConditionalApertures

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- The actual independent kernel law at the moment an observation was
adjoined. Subsequent extensions and restrictions keep a projection to this
law, with a stated density bound. Independence is never asserted for the
later restricted law itself. -/
structure KernelReference {Ω : Type} [Fintype Ω] (p : Ω → ℝ) where
  old : Type
  incoming : Type
  baseType : Type
  [oldFinite : Fintype old]
  [incomingFinite : Fintype incoming]
  [oldDecidable : DecidableEq old]
  [incomingDecidable : DecidableEq incoming]
  [baseDecidable : DecidableEq baseType]
  oldLaw : old → ℝ
  base : old → baseType
  kernel : baseType → incoming → ℝ
  old_nonneg : ∀ o, 0 ≤ oldLaw o
  old_prob : ∑ o, oldLaw o = 1
  kernel_nonneg : ∀ b d, 0 ≤ kernel b d
  kernel_row : ∀ b, ∑ d, kernel b d = fiberMass oldLaw base b
  project : Ω → old × incoming
  density : ℝ
  density_nonneg : 0 ≤ density
  domination : ∀ z, Obs.push p project z ≤
    density * adjoinedKernelLaw oldLaw base kernel z.1 z.2

namespace KernelReference

variable {Ω : Type} [Fintype Ω] {p : Ω → ℝ}

scoped instance oldFintype (R : KernelReference p) : Fintype R.old := R.oldFinite
scoped instance incomingFintype (R : KernelReference p) : Fintype R.incoming := R.incomingFinite
scoped instance oldDecidableEq (R : KernelReference p) : DecidableEq R.old := R.oldDecidable
scoped instance incomingDecidableEq (R : KernelReference p) : DecidableEq R.incoming :=
  R.incomingDecidable
scoped instance baseDecidableEq (R : KernelReference p) : DecidableEq R.baseType := R.baseDecidable

open scoped KernelReference

noncomputable def referenceLaw (R : KernelReference p) : R.old × R.incoming → ℝ :=
  fun z => adjoinedKernelLaw R.oldLaw R.base R.kernel z.1 z.2

theorem referenceLaw_nonneg (R : KernelReference p) (z : R.old × R.incoming) :
    0 ≤ R.referenceLaw z :=
  (adjoinedKernelLaw_spec R.oldLaw R.base R.kernel R.old_nonneg
    R.kernel_nonneg R.kernel_row).1 z.1 z.2

theorem referenceLaw_prob (R : KernelReference p) : ∑ z, R.referenceLaw z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [referenceLaw,
    (adjoinedKernelLaw_spec R.oldLaw R.base R.kernel R.old_nonneg
      R.kernel_nonneg R.kernel_row).2.1]
  exact R.old_prob

/-- Record a newly created kernel law before any restriction. -/
noncomputable def ofKernel {O B D : Type} [Fintype O] [Fintype D]
    [DecidableEq O] [DecidableEq D] [DecidableEq B]
    (p : O → ℝ) (base : O → B) (kernel : B → D → ℝ)
    (hp : ∀ o, 0 ≤ p o) (hp1 : ∑ o, p o = 1)
    (hk : ∀ b d, 0 ≤ kernel b d)
    (hrow : ∀ b, ∑ d, kernel b d = fiberMass p base b) :
    KernelReference (fun z : O × D => adjoinedKernelLaw p base kernel z.1 z.2) where
  old := O
  incoming := D
  baseType := B
  oldLaw := p
  base := base
  kernel := kernel
  old_nonneg := hp
  old_prob := hp1
  kernel_nonneg := hk
  kernel_row := hrow
  project := id
  density := 1
  density_nonneg := zero_le_one
  domination := by
    intro z
    simp only [Obs.push, fiberMass, id_eq, sum_ite_eq', mem_univ, ite_true, one_mul, le_refl]

/-- Extending the complete sample preserves every older reference with
exactly the same density constant. -/
noncomputable def pullback (R : KernelReference p) {Ψ : Type} [Fintype Ψ]
    [DecidableEq Ω] (q : Ψ → ℝ) (f : Ψ → Ω) (hpush : Obs.push q f = p) :
    KernelReference q :=
  { R with
    project := fun z => R.project (f z)
    domination := by
      intro z
      have hh := Obs.fiberMass_push q f R.project z
      rw [hpush] at hh
      change fiberMass q (fun z => R.project (f z)) z ≤ _
      rw [← hh]
      exact R.domination z }

/-- Restricting the present law only multiplies the comparison with each
recorded independent kernel law by the inverse selected-cell mass. -/
noncomputable def condition (R : KernelReference p) (hp : ∀ ω, 0 ≤ p ω)
    {Q : Type} [DecidableEq Q] (tag : Ω → Q) (q : Q) :
    KernelReference (Obs.condLaw p tag q) :=
  { R with
    density := R.density / fiberMass p tag q
    density_nonneg := div_nonneg R.density_nonneg (fiberMass_nonneg p tag hp q)
    domination := by
      intro z
      have hpoint (ω : Ω) : Obs.condLaw p tag q ω ≤
          (1 / fiberMass p tag q) * p ω := by
        unfold Obs.condLaw
        split_ifs
        · simp only [one_div, inv_mul_eq_div, le_refl]
        · exact mul_nonneg (one_div_nonneg.mpr (fiberMass_nonneg p tag hp q)) (hp ω)
      have hpush := Obs.fiberMass_le_mul_of_le hpoint R.project z
      have hbound := mul_le_mul_of_nonneg_left (R.domination z)
        (one_div_nonneg.mpr (fiberMass_nonneg p tag hp q))
      calc
        _ ≤ (1 / fiberMass p tag q) * Obs.push p R.project z := hpush
        _ ≤ (1 / fiberMass p tag q) *
            (R.density * adjoinedKernelLaw R.oldLaw R.base R.kernel z.1 z.2) := hbound
        _ = _ := by ring }

theorem condition_density_le (R : KernelReference p) (hp : ∀ ω, 0 ≤ p ω)
    {Q : Type} [DecidableEq Q] (tag : Ω → Q) (q : Q) {M : ℝ} (hM : 0 < M)
    (hmass : 1 / M ≤ fiberMass p tag q) :
    (R.condition hp tag q).density ≤ R.density * M := by
  have hmasspos := (one_div_pos.mpr hM).trans_le hmass
  change R.density / fiberMass p tag q ≤ _
  apply (div_le_iff₀ hmasspos).mpr
  have hh : 1 ≤ M * fiberMass p tag q := by
    simpa only [mul_comm] using (div_le_iff₀ hM).mp hmass
  nlinarith [mul_nonneg R.density_nonneg (sub_nonneg.mpr hh)]

end KernelReference

/-- The two observations and the original physical time carried by a
recorded kernel extension. The density comparison belongs to the current
law; the factorization belongs to the recorded reference law. -/
structure KernelPairReference {Ω : Type} [Fintype Ω] {n : ℕ}
    (p : Ω → ℝ) (particle : Ω → Fin n) (rawTime : Ω → ℝ) (N : ℕ)
    {Left Right : Type} (earlier : Ω → Left) (later : Ω → Right)
    extends KernelReference p where
  oldParticle : old → Fin n
  oldTime : old → ℝ
  oldLabel : old → Right
  incomingLabel : incoming → Left
  particle_eq : ∀ ω, 0 < p ω → particle ω = oldParticle (project ω).1
  time_eq : ∀ ω, 0 < p ω → rawTime ω = oldTime (project ω).1
  earlier_eq : ∀ ω, 0 < p ω → earlier ω = incomingLabel (project ω).2
  later_eq : ∀ ω, 0 < p ω → later ω = oldLabel (project ω).1
  base_partition : ∀ o o', 0 < oldLaw o → 0 < oldLaw o' →
    (base o = base o' ↔ (oldParticle o, dyadicTimeCell N (oldTime o)) =
      (oldParticle o', dyadicTimeCell N (oldTime o')))

namespace KernelPairReference

variable {Ω : Type} [Fintype Ω] {n : ℕ} {p : Ω → ℝ}
  {particle : Ω → Fin n} {rawTime : Ω → ℝ} {N : ℕ}
  {Left Right : Type} {earlier : Ω → Left} {later : Ω → Right}

noncomputable def pullback
    (R : KernelPairReference p particle rawTime N earlier later)
    {Ψ : Type} [Fintype Ψ] [DecidableEq Ω]
    (q : Ψ → ℝ) (f : Ψ → Ω) (hpush : Obs.push q f = p)
    (hsupport : ∀ ω, 0 < q ω → 0 < p (f ω)) :
    KernelPairReference q (fun ω => particle (f ω)) (fun ω => rawTime (f ω)) N
      (fun ω => earlier (f ω)) (fun ω => later (f ω)) where
  toKernelReference := R.toKernelReference.pullback q f hpush
  oldParticle := R.oldParticle
  oldTime := R.oldTime
  oldLabel := R.oldLabel
  incomingLabel := R.incomingLabel
  particle_eq := fun ω hω => R.particle_eq (f ω) (hsupport ω hω)
  time_eq := fun ω hω => R.time_eq (f ω) (hsupport ω hω)
  earlier_eq := fun ω hω => R.earlier_eq (f ω) (hsupport ω hω)
  later_eq := fun ω hω => R.later_eq (f ω) (hsupport ω hω)
  base_partition := R.base_partition

noncomputable def condition
    (R : KernelPairReference p particle rawTime N earlier later)
    (hp : ∀ ω, 0 ≤ p ω) {Q : Type} [DecidableEq Q] (tag : Ω → Q) (q : Q) :
    KernelPairReference (Obs.condLaw p tag q) particle rawTime N earlier later where
  toKernelReference := R.toKernelReference.condition hp tag q
  oldParticle := R.oldParticle
  oldTime := R.oldTime
  oldLabel := R.oldLabel
  incomingLabel := R.incomingLabel
  particle_eq := fun ω hω => R.particle_eq ω (conditional_law_support p hp tag q ω hω)
  time_eq := fun ω hω => R.time_eq ω (conditional_law_support p hp tag q ω hω)
  earlier_eq := fun ω hω => R.earlier_eq ω (conditional_law_support p hp tag q ω hω)
  later_eq := fun ω hω => R.later_eq ω (conditional_law_support p hp tag q ω hω)
  base_partition := R.base_partition

end KernelPairReference

end Submission.Obl.br3_selected_profile_affine_block_laws
