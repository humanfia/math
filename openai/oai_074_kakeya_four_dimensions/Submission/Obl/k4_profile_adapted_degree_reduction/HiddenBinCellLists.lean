import Submission.Obl.k4_profile_adapted_degree_reduction.BaseCellOscillation
import Submission.Obl.k4_profile_adapted_degree_reduction.PotentialWindowCaps

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory MvPolynomial Classical
open Submission.Obl.k4_clean_cover_graph_atlas

noncomputable section

private theorem finite_regular_hidden_bins (Q : Po) (hQ : Q.totalDegree ≤ 2)
    {a Bv slack : ℝ} (ha : 0 < a) (hB : 0 < Bv) (hs : 0 < slack) (z : Fin 3 → ℝ) :
    ∃ L : Finset ℤ, (↑L : Set ℤ) =
      {k | (WithLp.toLp 2 z,k) ∈ polynomialBinSupport Q (slack*a) (Bv/slack) (a/Bv)} ∧
      (L.card : ℝ) ≤ 16*(1+slack^2) := by
  let bins := {k | (WithLp.toLp 2 z,k) ∈ polynomialBinSupport Q (slack*a) (Bv/slack) (a/Bv)}
  have hc := count_candidate_support Q hQ ha hB hs (WithLp.toLp 2 z)
  have hfinite : bins.Finite := Measure.count_apply_lt_top.mp
    (hc.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hfinite.toFinset,hfinite.coe_toFinset,?_⟩
  have hct := (ENNReal.toReal_le_toReal
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hc) ENNReal.ofReal_ne_top).mpr hc
  rw [Measure.count_apply_finite _ hfinite] at hct
  simpa only [Set.ncard_eq_toFinset_card _ hfinite,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 16*(1+slack^2))] using hct

/-- A sufficiently fine BASE grid has bounded original hidden-code lists
inside EVERY later fixed potential window. The mesh depends on the
actual polynomials and bounds, but not on the source or window center.
This does not refine a strip-cap partition after constructing a source. -/
theorem exists_hidden_bin_cell_mesh (R : Po) (hR : R.totalDegree ≤ 2)
    (P : MvPolynomial (Fin 3) ℝ) (baseBound hiddenBound κ windowSlack : ℝ)
    (hκ : 0 < κ) (hWindow : 0 ≤ windowSlack)
    {a Bv : ℝ} (ha : 0 < a) (hB : 0 < Bv) :
    ∃ meshMax : ℝ, 0 < meshMax ∧ ∀ mesh : ℝ, 0 < mesh → mesh ≤ meshMax →
      ∀ {Ω : Type*} (Z : Ω → Fin 3 → ℝ) (W : Ω → ℝ) (Source : Set Ω) (center : ℝ),
      (∀ p ∈ Source, ∀ i, |Z p i| ≤ baseBound) →
      (∀ p ∈ Source, |W p| ≤ hiddenBound) →
      (∀ p ∈ Source, Bv/κ ≤ |eval (Fin.snoc (Z p) (W p)) (pderiv (3 : Fin 4) R)|) →
      (∀ p ∈ Source, |eval (Fin.snoc (Z p) (W p)) R-eval (Z p) P-center| ≤ windowSlack*a) →
      ∃ lists : (Fin 3 → ℤ) → Finset ℤ,
        (∀ state, ((lists state).card : ℝ) ≤ 16*(1+(2*κ+windowSlack+2)^2)) ∧
        ∀ p ∈ Source, ⌊Bv*W p/a⌋ ∈ lists (fun i => ⌊Z p i/mesh⌋) := by
  let Qval := fun zw : (Fin 3 → ℝ) × ℝ => eval (Fin.snoc zw.1 zw.2) R
  let Pval := fun zw : (Fin 3 → ℝ) × ℝ => eval zw.1 P
  let Dval := fun zw : (Fin 3 → ℝ) × ℝ => eval (Fin.snoc zw.1 zw.2) (pderiv (3 : Fin 4) R)
  have hQc : Continuous Qval := R.continuous_eval.comp (by fun_prop)
  have hPc : Continuous Pval := P.continuous_eval.comp continuous_fst
  have hDc : Continuous Dval := (pderiv (3 : Fin 4) R).continuous_eval.comp (by fun_prop)
  obtain ⟨mQ,hmQ,hQosc⟩ := exists_mesh_for_base_oscillation Qval hQc baseBound hiddenBound ha
  obtain ⟨mP,hmP,hPosc⟩ := exists_mesh_for_base_oscillation Pval hPc baseBound 0 ha
  obtain ⟨mD,hmD,hDosc⟩ := exists_mesh_for_base_oscillation Dval hDc baseBound hiddenBound
    (div_pos hB (by positivity : 0 < 2*κ))
  refine ⟨min mQ (min mP mD),lt_min hmQ (lt_min hmP hmD),?_⟩
  intro mesh hm hsmall Ω Z W Source center hZ hW hregular hfit
  let state p := fun i => ⌊Z p i/mesh⌋
  let slack := 2*κ+windowSlack+2
  have hs : 0 < slack := by dsimp [slack]; linarith
  have hsk : 2*κ ≤ slack := by dsimp [slack]; linarith
  have hLists (code : Fin 3 → ℤ) : ∃ L : Finset ℤ,
      (L.card : ℝ) ≤ 16*(1+slack^2) ∧
      ∀ p ∈ Source, state p = code → ⌊Bv*W p/a⌋ ∈ L := by
    by_cases hactive : ∃ p ∈ Source, state p = code
    · obtain ⟨p0,hp0,hcode0⟩ := hactive
      let Q := R-C (eval (Z p0) P+center)
      have hQdeg : Q.totalDegree ≤ 2 := (totalDegree_sub_C_le _ _).trans hR
      obtain ⟨L,hL,hcard⟩ := finite_regular_hidden_bins Q hQdeg ha hB hs (Z p0)
      refine ⟨L,hcard,?_⟩
      intro p hp hcode
      have hsame : state p0 = state p := hcode0.trans hcode.symm
      have hqo := hQosc mesh hm (hsmall.trans (min_le_left _ _))
        (Z p0) (Z p) (W p) (hZ p0 hp0) (hZ p hp) (hW p hp) hsame
      have hpo := hPosc mesh hm (hsmall.trans ((min_le_right _ _).trans (min_le_left _ _)))
        (Z p) (Z p0) 0 (hZ p hp) (hZ p0 hp0) (by simp) hsame.symm
      have hdo := hDosc mesh hm (hsmall.trans ((min_le_right _ _).trans (min_le_right _ _)))
        (Z p) (Z p0) (W p) (hZ p hp) (hZ p0 hp0) (hW p hp) hsame.symm
      have hvalue : |eval (Fin.snoc (Z p0) (W p)) Q| ≤ slack*a := by
        have ht := (abs_add_le (Qval (Z p0,W p)-Qval (Z p,W p))
          (Qval (Z p,W p)-Pval (Z p,0)-center)).trans
          (add_le_add (by exact hqo) (hfit p hp))
        have ht' := abs_add_le
          ((Qval (Z p0,W p)-Qval (Z p,W p))+(Qval (Z p,W p)-Pval (Z p,0)-center))
          (Pval (Z p,0)-Pval (Z p0,0))
        have hh : |Qval (Z p0,W p)-Pval (Z p0,0)-center| ≤ a+windowSlack*a+a := by
          have heq : Qval (Z p0,W p)-Pval (Z p0,0)-center =
            ((Qval (Z p0,W p)-Qval (Z p,W p))+(Qval (Z p,W p)-Pval (Z p,0)-center))+
            (Pval (Z p,0)-Pval (Z p0,0)) := by ring
          rw [heq]
          exact ht'.trans (add_le_add ht hpo)
        have hnum : a+windowSlack*a+a ≤ slack*a := by dsimp [slack]; nlinarith
        simpa only [Q,Qval,Pval,map_sub,eval_C,sub_add_eq_sub_sub] using hh.trans hnum
      have hderiv : Bv/slack ≤ |eval (Fin.snoc (Z p0) (W p)) (pderiv (3 : Fin 4) Q)| := by
        have ht := abs_add_le (Dval (Z p,W p)-Dval (Z p0,W p)) (Dval (Z p0,W p))
        have heq : Dval (Z p,W p)-Dval (Z p0,W p)+Dval (Z p0,W p) = Dval (Z p,W p) := by ring
        rw [heq] at ht
        have hid : Bv/κ = 2*(Bv/(2*κ)) := by field_simp
        have hh : Bv/(2*κ) ≤ |Dval (Z p0,W p)| := by
          have hr := hregular p hp
          rw [hid] at hr
          change 2*(Bv/(2*κ)) ≤ |Dval (Z p,W p)| at hr
          linarith
        have hl := (div_le_div_of_nonneg_left hB.le (by positivity : 0 < 2*κ) hsk).trans hh
        simpa only [Q,Dval,map_sub,pderiv_C,sub_zero] using hl
      have hmem := mem_polynomialBinSupport Q (div_pos ha hB) (WithLp.toLp 2 (Z p0)) hvalue hderiv
      have hbin : W p/(a/Bv) = Bv*W p/a := by field_simp
      change ⌊Bv*W p/a⌋ ∈ (↑L : Set ℤ)
      rw [hL]
      change (WithLp.toLp 2 (Z p0),⌊Bv*W p/a⌋) ∈ polynomialBinSupport Q (slack*a) (Bv/slack) (a/Bv)
      simpa only [hbin] using hmem
    · refine ⟨∅,by simp only [Finset.card_empty,Nat.cast_zero]; positivity,?_⟩
      intro p hp hc
      exact (hactive ⟨p,hp,hc⟩).elim
  choose lists hcard hknown using hLists
  exact ⟨lists,hcard,fun p hp => hknown (state p) p hp rfl⟩

end
end Submission.Obl.k4_profile_adapted_degree_reduction
