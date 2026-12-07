/-
Adapted from: here:o016
Actual physical geometric-source blocks and finite source-index recoding.
Written in this workspace using accepted finite score APIs.
-/

import Submission.Lib.BR3PacketClasses.MixtureAmbiguity

namespace Submission.Lib.BR3PacketClasses

open Finset
open scoped BigOperators Classical
open Submission.Lib.BR3PacketScore

/-- Put a local table on its literal physical-source fiber. This adds no
source observation and leaves every other physical fiber at zero mass. -/
noncomputable def extendSourceRows {G : Type*} {I : G → Type*} {A : Type*}
    [DecidableEq G] (g : G) (p : I g → A → ℝ) (o : Sigma I) (a : A) : ℝ :=
  if h : o.1=g then p (h ▸ o.2) a else 0

theorem extendSourceRows_self {G : Type*} {I : G → Type*} {A : Type*}
    [DecidableEq G] (g : G) (p : I g → A → ℝ) (i : I g) (a : A) :
    extendSourceRows g p ⟨g,i⟩ a=p i a := by simp [extendSourceRows]

theorem extendSourceRows_of_ne {G : Type*} {I : G → Type*} {A : Type*}
    [DecidableEq G] (g : G) (p : I g → A → ℝ) (o : Sigma I) (a : A) (h : o.1 ≠ g) :
    extendSourceRows g p o a=0 := by simp only [extendSourceRows,dite_eq_right h]

theorem extendSourceRows_nonneg {G : Type*} {I : G → Type*} {A : Type*}
    [DecidableEq G] (g : G) (p : I g → A → ℝ) (hp : ∀ i a, 0 ≤ p i a) (o : Sigma I) (a : A) :
    0 ≤ extendSourceRows g p o a := by
  dsimp only [extendSourceRows]
  split_ifs
  · exact hp _ _
  · exact le_rfl

theorem extendSourceRows_column {G : Type*} {I : G → Type*} {A : Type*}
    [Fintype G] [∀ g, Fintype (I g)] [DecidableEq G]
    (g : G) (p : I g → A → ℝ) (a : A) :
    (∑ o, extendSourceRows g p o a)=∑ i, p i a := by
  rw [Fintype.sum_sigma,Finset.sum_eq_single g]
  · simp only [extendSourceRows_self]
  · intro g' _ hg'
    simp only [extendSourceRows,dite_eq_right hg',sum_const_zero]
  · simp

/-- Expectations use the actual local source coordinates in each fiber. -/
theorem extendSourceRows_expectation {G : Type*} {I : G → Type*} {A : Type*}
    [Fintype G] [∀ g, Fintype (I g)] [Fintype A] [DecidableEq G]
    (g : G) (p : I g → A → ℝ) (f : Sigma I → A → ℝ) :
    (∑ o, ∑ a, extendSourceRows g p o a*f o a)=∑ i, ∑ a, p i a*f ⟨g,i⟩ a := by
  rw [Fintype.sum_sigma,Finset.sum_eq_single g]
  · simp only [extendSourceRows_self]
  · intro g' _ hg'
    simp only [extendSourceRows,dite_eq_right hg',zero_mul,sum_const_zero]
  · simp

/-- Extending by zero outside the literal physical-source fiber preserves
the exact packet score. The local source alphabets may all differ. -/
theorem packetScoreNat_extendSourceRows {G : Type*} {I : G → Type*} {A : Type*}
    [Fintype G] [∀ g, Fintype (I g)] [Fintype A] [DecidableEq G]
    (g : G) (p : I g → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (m : Sigma I → ℝ) (wt : A → ℝ) (ell : ℝ) :
    packetScoreNat (extendSourceRows g p) m wt ell=
      packetScoreNat p (fun i => m ⟨g,i⟩) wt ell := by
  have hH : (∑ o, Real.negMulLog (∑ a, extendSourceRows g p o a))=
      ∑ i, Real.negMulLog (∑ a, p i a) := by
    rw [Fintype.sum_sigma,Finset.sum_eq_single g]
    · simp only [extendSourceRows_self]
    · intro g' _ hg'
      simp only [extendSourceRows,dite_eq_right hg',sum_const_zero,Real.negMulLog_zero]
    · simp
  have hC : (∑ o, ∑ a, extendSourceRows g p o a*
      Real.log ((∑ o', extendSourceRows g p o' a)/extendSourceRows g p o a))=
      ∑ i, ∑ a, p i a*Real.log ((∑ i', p i' a)/p i a) := by
    rw [extendSourceRows_expectation]
    simp only [extendSourceRows_column,extendSourceRows_self]
  have hM : (∑ o, ∑ a, extendSourceRows g p o a*Real.log (m o))=
      ∑ i, ∑ a, p i a*Real.log (m ⟨g,i⟩) :=
    extendSourceRows_expectation g p (fun o _ => Real.log (m o))
  have hW : (∑ o, ∑ a, extendSourceRows g p o a*wt a)=∑ i, ∑ a, p i a*wt a :=
    extendSourceRows_expectation g p (fun _ a => wt a)
  rw [packetScoreNat_eq_frozen _ (extendSourceRows_nonneg g p hp),packetScoreNat_eq_frozen _ hp,
    hH,hC,hM,hW]

/-- The actual global law on the sigma of physical geometric/source
pairs and the sigma of the existing local aperture alphabets. -/
noncomputable def blockMixture {G : Type*} {I A : G → Type*} [DecidableEq G]
    (pi : G → ℝ) (p : ∀ g, I g → A g → ℝ) : Sigma I → Sigma A → ℝ :=
  assignedMixture pi (fun g => extendSourceRows g (p g))

theorem blockMixture_self {G : Type*} {I A : G → Type*} [DecidableEq G]
    (pi : G → ℝ) (p : ∀ g, I g → A g → ℝ) (g : G) (i : I g) (a : A g) :
    blockMixture pi p ⟨g,i⟩ ⟨g,a⟩=pi g*p g i a := by
  simp only [blockMixture,assignedMixture,extendSourceRows_self]

theorem blockMixture_other {G : Type*} {I A : G → Type*} [DecidableEq G]
    (pi : G → ℝ) (p : ∀ g, I g → A g → ℝ) (g g' : G) (i : I g) (a : A g') (h : g ≠ g') :
    blockMixture pi p ⟨g,i⟩ ⟨g',a⟩=0 := by
  simp only [blockMixture,assignedMixture,extendSourceRows_of_ne g' (p g') ⟨g,i⟩ a h,mul_zero]

theorem blockMixture_nonneg {G : Type*} {I A : G → Type*} [DecidableEq G]
    (pi : G → ℝ) (p : ∀ g, I g → A g → ℝ) (hpi : ∀ g, 0 ≤ pi g)
    (hp : ∀ g i a, 0 ≤ p g i a) (i : Sigma I) (a : Sigma A) :
    0 ≤ blockMixture pi p i a :=
  mul_nonneg (hpi _) (extendSourceRows_nonneg _ _ (hp _) i a.2)

theorem blockMixture_local_probability {G : Type*} {I A : G → Type*}
    [Fintype G] [∀ g, Fintype (I g)] [∀ g, Fintype (A g)] [DecidableEq G]
    (p : ∀ g, I g → A g → ℝ) (g : G) (hn : (∑ i, ∑ a, p g i a)=1) :
    (∑ i, ∑ a, extendSourceRows g (p g) i a)=1 := by
  have h := extendSourceRows_expectation g (p g) (fun _ _ => (1 : ℝ))
  simpa only [mul_one,hn] using h

theorem blockMixture_probability {G : Type*} {I A : G → Type*}
    [Fintype G] [∀ g, Fintype (I g)] [∀ g, Fintype (A g)] [DecidableEq G]
    (pi : G → ℝ) (p : ∀ g, I g → A g → ℝ) (hprob : ∑ g, pi g=1)
    (hlocal : ∀ g, pi g ≠ 0 → (∑ i, ∑ a, p g i a)=1) :
    (∑ i, ∑ a, blockMixture pi p i a)=1 :=
  assignedMixture_probability pi _ hprob (fun g hg => blockMixture_local_probability p g (hlocal g hg))

/-- All geometric-class entropy survives, on the literal sigma of actual
physical sources. Each geometric cell may have its OWN source alphabet,
coefficient data, numerical preparation and aperture labels. -/
theorem blockMixture_score {G : Type*} {I A : G → Type*}
    [Fintype G] [∀ g, Fintype (I g)] [∀ g, Fintype (A g)] [DecidableEq G]
    (pi : G → ℝ) (p : ∀ g, I g → A g → ℝ) (hpi : ∀ g, 0 ≤ pi g)
    (hprob : ∑ g, pi g=1) (hp : ∀ g i a, 0 ≤ p g i a)
    (hlocal : ∀ g, pi g ≠ 0 → (∑ i, ∑ a, p g i a)=1)
    (mass : Sigma I → ℝ) (wt : ∀ g, A g → ℝ) (ell : ℝ) :
    packetScoreNat (blockMixture pi p) mass (fun a => wt a.1 a.2) ell=
      (∑ g, Real.negMulLog (pi g))+
        ∑ g, pi g*packetScoreNat (p g) (fun i => mass ⟨g,i⟩) (wt g) ell := by
  let q := fun g => extendSourceRows g (p g)
  have hq (g : G) := extendSourceRows_nonneg g (p g) (hp g)
  have hn (g : G) (hg : pi g ≠ 0) : (∑ i, ∑ a, q g i a)=1 :=
    blockMixture_local_probability p g (hlocal g hg)
  have hsupp (g : G) (i : Sigma I) (a : A g) (h : 0 < pi g*q g i a) : i.1=g := by
    by_contra hh
    have hz := extendSourceRows_of_ne g (p g) i a hh
    change 0 < pi g*extendSourceRows g (p g) i a at h
    rw [hz,mul_zero] at h
    exact (lt_irrefl _ h).elim
  have hz := sourceClassAmbiguity_eq_zero_of_source pi q hpi hq hprob hn Sigma.fst hsupp
  have hs := assignedMixture_score_with_ambiguity pi q hpi hq hn mass wt ell
  rw [hz,add_zero] at hs
  have hscore (g : G) : packetScoreNat (extendSourceRows g (p g)) mass (wt g) ell=
      packetScoreNat (p g) (fun i => mass ⟨g,i⟩) (wt g) ell :=
    packetScoreNat_extendSourceRows g (p g) (hp g) mass (wt g) ell
  simpa only [blockMixture,q,hscore] using hs.symm

/-- Every positive global pair stays in its actual geometric source
fiber. A geometric tag is never turned into a second source observation. -/
theorem blockMixture_support {G : Type*} {I A : G → Type*} [DecidableEq G]
    (pi : G → ℝ) (p : ∀ g, I g → A g → ℝ) (i : Sigma I) (a : Sigma A)
    (hi : 0 < blockMixture pi p i a) : i.1=a.1 := by
  by_contra hh
  have hz := extendSourceRows_of_ne a.1 (p a.1) i a.2 hh
  change 0 < pi a.1*extendSourceRows a.1 (p a.1) i a.2 at hi
  rw [hz,mul_zero] at hi
  exact (lt_irrefl _ hi).elim

/-- The actual global source row is exactly its geometric probability
times its local source row. -/
theorem blockMixture_row {G : Type*} {I A : G → Type*}
    [Fintype G] [∀ g, Fintype (A g)] [DecidableEq G]
    (pi : G → ℝ) (p : ∀ g, I g → A g → ℝ) (g : G) (i : I g) :
    (∑ a, blockMixture pi p ⟨g,i⟩ a)=pi g*(∑ a, p g i a) := by
  rw [blockMixture,assignedMixture_row,Finset.sum_eq_single g]
  · simp only [extendSourceRows_self]
  · intro g' _ hg'
    simp only [extendSourceRows,dite_eq_right (Ne.symm hg'),sum_const_zero,mul_zero]
  · simp

/-- Every expectation on the actual global physical law is the current
weighted expectation of its original local tables. -/
theorem blockMixture_expectation {G : Type*} {I A : G → Type*}
    [Fintype G] [∀ g, Fintype (I g)] [∀ g, Fintype (A g)] [DecidableEq G]
    (pi : G → ℝ) (p : ∀ g, I g → A g → ℝ) (f : Sigma I → Sigma A → ℝ) :
    (∑ i, ∑ a, blockMixture pi p i a*f i a)=
      ∑ g, pi g*(∑ i, ∑ a, p g i a*f ⟨g,i⟩ ⟨g,a⟩) := by
  rw [blockMixture,assignedMixture_expectation]
  apply sum_congr rfl
  intro g _
  exact congrArg (fun x => pi g*x)
    (extendSourceRows_expectation g (p g) (fun i a => f i ⟨g,a⟩))

open Submission.Lib.BR3PacketFinite.Information in
/-- All current geometric/statistical labels keep their actual mixed
law, even when they depend on both the physical source and aperture. -/
theorem blockMixture_fiberMass {G Y : Type*} {I A : G → Type*}
    [Fintype G] [∀ g, Fintype (I g)] [∀ g, Fintype (A g)] [DecidableEq G]
    (pi : G → ℝ) (p : ∀ g, I g → A g → ℝ) (stat : Sigma I → Sigma A → Y) (y : Y) :
    fiberMass (fun z : Sigma I × Sigma A => blockMixture pi p z.1 z.2) (fun z => stat z.1 z.2) y=
      ∑ g, pi g*fiberMass (fun z : I g × A g => p g z.1 z.2)
        (fun z => stat ⟨g,z.1⟩ ⟨g,z.2⟩) y := by
  have h := blockMixture_expectation pi p (fun i a => if stat i a=y then 1 else 0)
  simpa only [fiberMass,Fintype.sum_prod_type,mul_ite,mul_one,mul_zero] using h

open Submission.Lib.BR3PacketFinite.Information in
/-- Common pointwise credit survives the actual geometric block mixture.
The SAME physical law already carries the exact global packet score. -/
theorem blockMixture_credit {G P W : Type*} {I A : G → Type*}
    [Fintype G] [∀ g, Fintype (I g)] [∀ g, Fintype (A g)] [DecidableEq G]
    (pi : G → ℝ) (p : ∀ g, I g → A g → ℝ) (hpi : ∀ g, 0 ≤ pi g)
    (coarse : Sigma I → Sigma A → P) (fine : Sigma I → Sigma A → W) (gain : ℝ)
    (hcredit : ∀ g, 0 < pi g → ∀ c w,
      fiberMass (fun z : I g × A g => p g z.1 z.2)
          (fun z => (fine ⟨g,z.1⟩ ⟨g,z.2⟩,coarse ⟨g,z.1⟩ ⟨g,z.2⟩)) (w,c) ≤
        gain*fiberMass (fun z : I g × A g => p g z.1 z.2)
          (fun z => coarse ⟨g,z.1⟩ ⟨g,z.2⟩) c) (c : P) (w : W) :
    fiberMass (fun z : Sigma I × Sigma A => blockMixture pi p z.1 z.2)
        (fun z => (fine z.1 z.2,coarse z.1 z.2)) (w,c) ≤
      gain*fiberMass (fun z : Sigma I × Sigma A => blockMixture pi p z.1 z.2)
        (fun z => coarse z.1 z.2) c := by
  rw [blockMixture_fiberMass pi p (fun i a => (fine i a,coarse i a)) (w,c),
    blockMixture_fiberMass pi p coarse c,Finset.mul_sum]
  apply sum_le_sum
  intro g _
  by_cases hg : 0 < pi g
  · have h := mul_le_mul_of_nonneg_left (hcredit g hg c w) (hpi g)
    nlinarith only [h]
  · have hz : pi g=0 := le_antisymm (not_lt.mp hg) (hpi g)
    simp only [hz,zero_mul,mul_zero,le_refl]

end Submission.Lib.BR3PacketClasses
