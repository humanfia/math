/-
Adapted from: here:o016
Exact current class/source ambiguity in actual physical-row mixtures.
Written in this workspace using accepted score and finite-entropy APIs.
-/

import Submission.Lib.BR3PacketClasses.AssignedMixture
import Submission.Lib.BR3PacketScore.ListBound

namespace Submission.Lib.BR3PacketClasses

open Finset
open scoped BigOperators Classical
open Submission.Lib.BR3PacketScore

/-- The actual ambiguity of the class after the physical source is known.
It depends only on the joint class/source law, not its aperture assignment. -/
noncomputable def sourceClassAmbiguity {J O : Type*} {A : J → Type*}
    [Fintype J] [Fintype O] [∀ j, Fintype (A j)]
    (pi : J → ℝ) (p : ∀ j, O → A j → ℝ) : ℝ :=
  ∑ o, ((∑ j, Real.negMulLog (pi j*(∑ a, p j o a)))-
    Real.negMulLog (∑ j, pi j*(∑ a, p j o a)))

/-- The exact mixture formula retains all geometric class entropy and
charges only the remaining ambiguity of the class given the actual source.
Zero-weight classes need no normalized or nonempty dummy table. -/
theorem assignedMixture_score_with_ambiguity {J O : Type*} {A : J → Type*}
    [Fintype J] [Fintype O] [∀ j, Fintype (A j)]
    (pi : J → ℝ) (p : ∀ j, O → A j → ℝ)
    (hpi : ∀ j, 0 ≤ pi j) (hp : ∀ j o a, 0 ≤ p j o a)
    (hlocal : ∀ j, pi j ≠ 0 → (∑ o, ∑ a, p j o a)=1)
    (m : O → ℝ) (wt : ∀ j, A j → ℝ) (ell : ℝ) :
    (∑ j, Real.negMulLog (pi j))+(∑ j, pi j*packetScoreNat (p j) m (wt j) ell)=
      packetScoreNat (assignedMixture pi p) m (fun a => wt a.1 a.2) ell+
        sourceClassAmbiguity pi p := by
  classical
  let q := assignedMixture pi p
  let H := fun j => ∑ o, Real.negMulLog (∑ a, p j o a)
  let C := fun j => ∑ o, ∑ a, p j o a*Real.log ((∑ l, p j l a)/p j o a)
  let M := fun j => ∑ o, ∑ a, p j o a*Real.log (m o)
  let W := fun j => ∑ o, ∑ a, p j o a*wt j a
  have hq : ∀ o a, 0 ≤ q o a := fun o a => mul_nonneg (hpi _) (hp _ _ _)
  have hJ (j : J) : (∑ o, Real.negMulLog (pi j*(∑ a, p j o a)))=
      Real.negMulLog (pi j)+pi j*H j := by
    by_cases hz : pi j=0
    · simp only [hz,zero_mul,Real.negMulLog_zero,sum_const_zero,zero_add]
    · dsimp only [H]
      simp_rw [Real.negMulLog_mul,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
        hlocal j hz,one_mul]
  have hH : (∑ j, Real.negMulLog (pi j))+(∑ j, pi j*H j)=
      (∑ o, Real.negMulLog (∑ a, q o a))+sourceClassAmbiguity pi p := by
    have hh : (∑ o, ∑ j, Real.negMulLog (pi j*(∑ a, p j o a)))=
        (∑ j, Real.negMulLog (pi j))+(∑ j, pi j*H j) := by
      rw [Finset.sum_comm]
      simp only [hJ,Finset.sum_add_distrib]
    simp only [sourceClassAmbiguity,Finset.sum_sub_distrib]
    dsimp only [q]
    simp_rw [assignedMixture_row]
    linarith only [hh]
  have hcol (a : (j : J) × A j) : (∑ l, q l a)=pi a.1*(∑ l, p a.1 l a.2) := by
    dsimp only [q,assignedMixture]
    rw [Finset.mul_sum]
  have hC : (∑ o, ∑ a, q o a*Real.log ((∑ l, q l a)/q o a))=∑ j, pi j*C j := by
    rw [assignedMixture_expectation]
    apply sum_congr rfl
    intro j _
    by_cases hz : pi j=0
    · simp only [hz,zero_mul]
    · apply congrArg (fun x => pi j*x)
      apply sum_congr rfl
      intro o _
      apply sum_congr rfl
      intro a _
      rw [hcol]
      change p j o a*Real.log ((pi j*(∑ l, p j l a))/(pi j*p j o a))=_
      rw [mul_div_mul_left _ _ hz]
  have hM : (∑ o, ∑ a, q o a*Real.log (m o))=∑ j, pi j*M j :=
    assignedMixture_expectation pi p (fun o _ => Real.log (m o))
  have hW : (∑ o, ∑ a, q o a*wt a.1 a.2)=∑ j, pi j*W j :=
    assignedMixture_expectation pi p (fun _ a => wt a.1 a.2)
  have hterm (j : J) : pi j*packetScoreNat (p j) m (wt j) ell =
      pi j*H j+(1/2 : ℝ)*(pi j*C j)+(3/2 : ℝ)*(pi j*M j)+(ell/2)*(pi j*W j) := by
    rw [packetScoreNat_eq_frozen _ (hp j)]
    dsimp only [H,C,M,W]
    ring
  have hlocal : (∑ j, pi j*packetScoreNat (p j) m (wt j) ell)=
      (∑ j, pi j*H j)+(1/2 : ℝ)*(∑ j, pi j*C j)+(3/2 : ℝ)*(∑ j, pi j*M j)+
        (ell/2)*(∑ j, pi j*W j) := by
    simp_rw [hterm,Finset.sum_add_distrib,← Finset.mul_sum]
  change _ = packetScoreNat q m (fun a => wt a.1 a.2) ell+sourceClassAmbiguity pi p
  rw [packetScoreNat_eq_frozen _ hq,hC,hM,hW,hlocal]
  linarith only [hH]

/-- The actual current joint law of source and selected class. -/
noncomputable def classSourceLaw {J O : Type*} {A : J → Type*}
    [∀ j, Fintype (A j)] (pi : J → ℝ) (p : ∀ j, O → A j → ℝ) (z : O × J) : ℝ :=
  pi z.2*(∑ a, p z.2 z.1 a)

theorem classSourceLaw_nonneg {J O : Type*} {A : J → Type*} [∀ j, Fintype (A j)]
    (pi : J → ℝ) (p : ∀ j, O → A j → ℝ)
    (hpi : ∀ j, 0 ≤ pi j) (hp : ∀ j o a, 0 ≤ p j o a) (z : O × J) :
    0 ≤ classSourceLaw pi p z :=
  mul_nonneg (hpi _) (sum_nonneg (fun a _ => hp _ _ a))

theorem classSourceLaw_probability {J O : Type*} {A : J → Type*}
    [Fintype J] [Fintype O] [∀ j, Fintype (A j)]
    (pi : J → ℝ) (p : ∀ j, O → A j → ℝ) (hprob : ∑ j, pi j=1)
    (hlocal : ∀ j, pi j ≠ 0 → (∑ o, ∑ a, p j o a)=1) :
    (∑ z, classSourceLaw pi p z)=1 := by
  have h := assignedMixture_probability pi p hprob hlocal
  simpa only [Fintype.sum_prod_type,classSourceLaw,assignedMixture_row] using h

open Submission.Lib.BR3PacketFinite.Information in
/-- The exact ambiguity term is the conditional entropy on the constructed
current class/source law, rather than an externally supplied error. -/
theorem sourceClassAmbiguity_eq_conditional {J O : Type*} {A : J → Type*}
    [Fintype J] [Fintype O] [∀ j, Fintype (A j)]
    [MeasurableSpace O] [MeasurableSingletonClass O]
    [MeasurableSpace J] [MeasurableSingletonClass J]
    (pi : J → ℝ) (p : ∀ j, O → A j → ℝ)
    (hpi : ∀ j, 0 ≤ pi j) (hp : ∀ j o a, 0 ≤ p j o a) (hprob : ∑ j, pi j=1)
    (hlocal : ∀ j, pi j ≠ 0 → (∑ o, ∑ a, p j o a)=1) :
    sourceClassAmbiguity pi p=
      conditional (tableMeasure (classSourceLaw pi p)) Prod.snd Prod.fst := by
  classical
  let r := classSourceLaw pi p
  have hr := classSourceLaw_nonneg pi p hpi hp
  have hn := classSourceLaw_probability pi p hprob hlocal
  have hfst (o : O) : fiberMass r Prod.fst o=∑ j, r (o,j) := by
    unfold fiberMass
    rw [Fintype.sum_prod_type,Finset.sum_eq_single o]
    · simp
    · intro o' _ ho'
      simp [ho']
    · simp
  have hpair (j : J) (o : O) :
      fiberMass r (fun z => (z.2,z.1)) (j,o)=r (o,j) := by
    simp only [fiberMass,Fintype.sum_prod_type,Prod.mk.injEq]
    rw [Finset.sum_eq_single o]
    · simp [eq_comm]
    · intro o' _ ho'
      simp [ho']
    · simp
  symm
  rw [conditional,entropy_table r hr hn,entropy_table r hr hn]
  simp only [← neg_mul]
  change (∑ z : J × O, Real.negMulLog (fiberMass r (fun z => (z.2,z.1)) z))-
    (∑ o, Real.negMulLog (fiberMass r Prod.fst o))=_
  simp_rw [Fintype.sum_prod_type,hpair,hfst]
  rw [Finset.sum_comm]
  simp only [sourceClassAmbiguity,Finset.sum_sub_distrib,r,classSourceLaw]

open Submission.Lib.BR3PacketFinite.Information in
/-- A physical source only pays for the actual finite list of classes that
can contain it. The geometric class alphabet may be arbitrarily large. -/
theorem sourceClassAmbiguity_le_lists {J O : Type*} {A : J → Type*}
    [Fintype J] [Fintype O] [∀ j, Fintype (A j)]
    [MeasurableSpace O] [MeasurableSingletonClass O]
    [MeasurableSpace J] [MeasurableSingletonClass J] [DecidableEq J]
    (pi : J → ℝ) (p : ∀ j, O → A j → ℝ)
    (hpi : ∀ j, 0 ≤ pi j) (hp : ∀ j o a, 0 ≤ p j o a) (hprob : ∑ j, pi j=1)
    (hlocal : ∀ j, pi j ≠ 0 → (∑ o, ∑ a, p j o a)=1)
    (list : O → Finset J)
    (hmem : ∀ j o a, 0 < pi j*p j o a → j ∈ list o) :
    sourceClassAmbiguity pi p ≤
      ∑ o, ∑ j, classSourceLaw pi p (o,j)*Real.log ((list o).card : ℝ) := by
  classical
  rw [sourceClassAmbiguity_eq_conditional pi p hpi hp hprob hlocal]
  have hm (z : O × J) (hz : 0 < classSourceLaw pi p z) : z.2 ∈ list z.1 := by
    have hs : 0 < ∑ a, pi z.2*p z.2 z.1 a := by
      simpa only [classSourceLaw,Finset.mul_sum] using hz
    obtain ⟨a,-,ha⟩ := (sum_pos_iff_of_nonneg (fun a _ =>
      mul_nonneg (hpi _) (hp _ _ a))).mp hs
    exact hmem _ _ _ ha
  simpa only [Fintype.sum_prod_type] using
    conditional_le_mean_log_lists (classSourceLaw pi p) (classSourceLaw_nonneg pi p hpi hp)
      (classSourceLaw_probability pi p hprob hlocal) Prod.snd Prod.fst list hm

open Submission.Lib.BR3PacketFinite.Information in
theorem sourceClassAmbiguity_nonneg {J O : Type*} {A : J → Type*}
    [Fintype J] [Fintype O] [∀ j, Fintype (A j)]
    [MeasurableSpace O] [MeasurableSingletonClass O]
    [MeasurableSpace J] [MeasurableSingletonClass J]
    (pi : J → ℝ) (p : ∀ j, O → A j → ℝ)
    (hpi : ∀ j, 0 ≤ pi j) (hp : ∀ j o a, 0 ≤ p j o a) (hprob : ∑ j, pi j=1)
    (hlocal : ∀ j, pi j ≠ 0 → (∑ o, ∑ a, p j o a)=1) :
    0 ≤ sourceClassAmbiguity pi p := by
  rw [sourceClassAmbiguity_eq_conditional pi p hpi hp hprob hlocal]
  have := tableMeasure_probability (classSourceLaw pi p) (classSourceLaw_nonneg pi p hpi hp)
    (classSourceLaw_probability pi p hprob hlocal)
  exact conditional_nonneg _ Measurable.of_discrete Measurable.of_discrete

/-- When the physical source determines its geometric class, the entire
geometric class entropy survives the actual shared-row mixture. -/
theorem sourceClassAmbiguity_eq_zero_of_source {J O : Type*} {A : J → Type*}
    [Fintype J] [Fintype O] [∀ j, Fintype (A j)]
    [DecidableEq J]
    (pi : J → ℝ) (p : ∀ j, O → A j → ℝ)
    (hpi : ∀ j, 0 ≤ pi j) (hp : ∀ j o a, 0 ≤ p j o a) (hprob : ∑ j, pi j=1)
    (hlocal : ∀ j, pi j ≠ 0 → (∑ o, ∑ a, p j o a)=1)
    (label : O → J) (hsupp : ∀ j o a, 0 < pi j*p j o a → label o=j) :
    sourceClassAmbiguity pi p=0 := by
  let : MeasurableSpace O := ⊤
  let : MeasurableSpace J := ⊤
  have h := sourceClassAmbiguity_le_lists pi p hpi hp hprob hlocal
    (fun o => {label o}) (fun j o a h => by simpa only [mem_singleton] using (hsupp j o a h).symm)
  simp only [card_singleton,Nat.cast_one,Real.log_one,mul_zero,sum_const_zero] at h
  exact le_antisymm h (sourceClassAmbiguity_nonneg pi p hpi hp hprob hlocal)

/-- Bounded actual class lists give a cost independent of the full
geometric class population. -/
theorem sourceClassAmbiguity_le_log_list_bound {J O : Type*} {A : J → Type*}
    [Fintype J] [Fintype O] [∀ j, Fintype (A j)]
    [MeasurableSpace O] [MeasurableSingletonClass O]
    [MeasurableSpace J] [MeasurableSingletonClass J] [DecidableEq J]
    (pi : J → ℝ) (p : ∀ j, O → A j → ℝ)
    (hpi : ∀ j, 0 ≤ pi j) (hp : ∀ j o a, 0 ≤ p j o a) (hprob : ∑ j, pi j=1)
    (hlocal : ∀ j, pi j ≠ 0 → (∑ o, ∑ a, p j o a)=1)
    (list : O → Finset J)
    (hmem : ∀ j o a, 0 < pi j*p j o a → j ∈ list o)
    {M : ℝ} (hcard : ∀ o, ((list o).card : ℝ) ≤ M) :
    sourceClassAmbiguity pi p ≤ Real.log M := by
  have h := sourceClassAmbiguity_le_lists pi p hpi hp hprob hlocal list hmem
  have hterm (o : O) (j : J) : classSourceLaw pi p (o,j)*Real.log ((list o).card : ℝ) ≤
      classSourceLaw pi p (o,j)*Real.log M := by
    rcases (classSourceLaw_nonneg pi p hpi hp (o,j)).eq_or_lt with hz | hz
    · simp only [← hz,zero_mul,le_refl]
    · have hs : 0 < ∑ a, pi j*p j o a := by
        simpa only [classSourceLaw,Finset.mul_sum] using hz
      obtain ⟨a,-,ha⟩ := (sum_pos_iff_of_nonneg (fun a _ => mul_nonneg (hpi j) (hp j o a))).mp hs
      have hpos : 0 < ((list o).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨j,hmem j o a ha⟩)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos (hcard o)) hz.le
  calc
    _ ≤ ∑ o, ∑ j, classSourceLaw pi p (o,j)*Real.log ((list o).card : ℝ) := h
    _ ≤ ∑ o, ∑ j, classSourceLaw pi p (o,j)*Real.log M :=
      sum_le_sum (fun o _ => sum_le_sum (fun j _ => hterm o j))
    _ = Real.log M := by
      simp_rw [← Finset.sum_mul]
      have hn := classSourceLaw_probability pi p hprob hlocal
      rw [Fintype.sum_prod_type] at hn
      rw [hn,one_mul]

end Submission.Lib.BR3PacketClasses
