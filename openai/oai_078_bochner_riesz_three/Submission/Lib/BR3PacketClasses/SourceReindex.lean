/-
Adapted from: here:o016
Actual physical geometric-source blocks and finite source-index recoding.
Written in this workspace using accepted finite score APIs.
-/

import Submission.Lib.BR3PacketScore.FrozenScore
import Submission.Lib.BR3PacketFinite.Information

namespace Submission.Lib.BR3PacketClasses

open Finset
open scoped BigOperators
open Submission.Lib.BR3PacketScore

/-- Reindexing the ACTUAL physical source alphabet preserves its score. -/
theorem packetScoreNat_source_equiv {O O' A : Type*} [Fintype O] [Fintype O'] [Fintype A]
    (e : O' ≃ O) (p : O → A → ℝ) (mass : O → ℝ) (wt : A → ℝ) (ell : ℝ) :
    packetScoreNat (fun o a => p (e o) a) (fun o => mass (e o)) wt ell=
      packetScoreNat p mass wt ell := by
  have hcol (a : A) : (∑ o, p (e o) a)=∑ o, p o a := e.sum_comp (fun o => p o a)
  have hO := e.sum_comp (fun o => (∑ a, p o a)*(Real.log (mass o)-Real.log (∑ a, p o a)))
  have hC := e.sum_comp (fun o => ∑ a, p o a*(Real.log (mass o)-Real.log (p o a/(∑ i, p i a))))
  have hW := e.sum_comp (fun o => ∑ a, p o a*wt a)
  simp only [packetScoreNat,obsLogSum,condLogSum,rowMass,colMass]
  simp_rw [hcol]
  rw [hO,hC,hW]

/-- A source encoding preserves every statistic of the entire source and
aperture law, including class-dependent incoming and outgoing labels. -/
theorem fiberMass_source_equiv {O O' A Y : Type*} [Fintype O] [Fintype O'] [Fintype A]
    (e : O' ≃ O) (p : O → A → ℝ) (stat : O → A → Y) (y : Y) :
    Submission.Lib.BR3PacketFinite.Information.fiberMass
        (fun z : O' × A => p (e z.1) z.2) (fun z => stat (e z.1) z.2) y=
      Submission.Lib.BR3PacketFinite.Information.fiberMass
        (fun z : O × A => p z.1 z.2) (fun z => stat z.1 z.2) y := by
  classical
  simp only [Submission.Lib.BR3PacketFinite.Information.fiberMass,Fintype.sum_prod_type]
  exact e.sum_comp (fun o => ∑ a, if stat o a=y then p o a else 0)

/-- A finite encoding of aperture labels preserves the exact score. -/
theorem packetScoreNat_label_equiv {O D D' : Type*} [Fintype O] [Fintype D] [Fintype D']
    (e : D' ≃ D) (p : O → D → ℝ) (m : O → ℝ) (wt : D → ℝ) (ell : ℝ) :
    Submission.Lib.BR3PacketScore.packetScoreNat (fun o d => p o (e d)) m (fun d => wt (e d)) ell=
      Submission.Lib.BR3PacketScore.packetScoreNat p m wt ell := by
  have hr (o : O) : (∑ d, p o (e d))=∑ d, p o d := e.sum_comp (p o)
  have hc (o : O) :
      (∑ d, p o (e d)*(Real.log (m o)-Real.log (p o (e d)/(∑ l, p l (e d)))))=
        ∑ d, p o d*(Real.log (m o)-Real.log (p o d/(∑ l, p l d))) :=
    e.sum_comp (fun d => p o d*(Real.log (m o)-Real.log (p o d/(∑ l, p l d))))
  have hw (o : O) : (∑ d, p o (e d)*wt (e d))=∑ d, p o d*wt d :=
    e.sum_comp (fun d => p o d*wt d)
  simp only [Submission.Lib.BR3PacketScore.packetScoreNat,
    Submission.Lib.BR3PacketScore.obsLogSum,Submission.Lib.BR3PacketScore.condLogSum,
    Submission.Lib.BR3PacketScore.rowMass,Submission.Lib.BR3PacketScore.colMass,hr,hc,hw]

theorem finset_preimage_card_equiv {T T' : Type*} [DecidableEq T']
    (e : T ≃ T') (s : Finset T') : (s.preimage e e.injective.injOn).card=s.card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (e.restrictPreimageFinset s)

theorem finset_preimage_sum_equiv {T T' : Type*} [DecidableEq T']
    (e : T ≃ T') (s : Finset T') (f : T' → ℝ) :
    (∑ i ∈ s.preimage e e.injective.injOn, f (e i))=∑ i ∈ s, f i := by
  classical
  apply sum_bij (fun i _ => e i)
  · intro i hi
    exact mem_preimage.mp hi
  · intro i _ j _ hij
    exact e.injective hij
  · intro j hj
    exact ⟨e.symm j,mem_preimage.mpr (by simpa only [e.apply_symm_apply] using hj),e.apply_symm_apply j⟩
  · intro i _
    rfl

theorem packetScoreNat_mass_log_congr {I L : Type*} [Fintype I] [Fintype L]
    (p : I → L → ℝ) (m m' : I → ℝ) (hm : ∀ i, Real.log (m i)=Real.log (m' i))
    (wt : L → ℝ) (ell : ℝ) : packetScoreNat p m wt ell=packetScoreNat p m' wt ell := by
  simp only [packetScoreNat,obsLogSum,condLogSum]
  simp_rw [hm]

end Submission.Lib.BR3PacketClasses
