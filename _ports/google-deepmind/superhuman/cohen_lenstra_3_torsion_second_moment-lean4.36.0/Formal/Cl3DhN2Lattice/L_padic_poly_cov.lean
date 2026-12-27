/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib
import Formal.Cl3DhN2Lattice.D_padic_meas
import Formal.Cl3DhN2Lattice.L_padic_linear_measure
import Formal.Cl3DhN2Lattice.L_padic_local_cov

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private def padicBall (p d : ℕ) [Fact p.Prime] (x : Fin d → PadicInt p) (r : ℕ) :
    Set (Fin d → PadicInt p) :=
  Set.range (fun v : Fin d → PadicInt p => x + (p : PadicInt p) ^ r • v)

private lemma self_mem_padicBall {p d : ℕ} [Fact p.Prime] (x : Fin d → PadicInt p) (r : ℕ) :
    x ∈ padicBall p d x r :=
  ⟨0, by simp⟩

private lemma padicBall_eq_of_mem {p d : ℕ} [Fact p.Prime]
    {x y : Fin d → PadicInt p} {r : ℕ} (hy : y ∈ padicBall p d x r) :
    padicBall p d y r = padicBall p d x r := by
  obtain ⟨v₀, rfl⟩ := hy
  ext z
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨v₀ + v, ?_⟩
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rintro ⟨v, rfl⟩
    refine ⟨v - v₀, ?_⟩
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma padicBall_anti {p d : ℕ} [Fact p.Prime]
    {x : Fin d → PadicInt p} {r s : ℕ} (hrs : r ≤ s) :
    padicBall p d x s ⊆ padicBall p d x r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrs
  rintro z ⟨v, rfl⟩
  refine ⟨(p : PadicInt p) ^ k • v, ?_⟩
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_add]
  ring

private lemma padicBall_eq_of_nonempty_inter {p d : ℕ} [Fact p.Prime]
    {x y : Fin d → PadicInt p} {r s : ℕ} (hrs : r ≤ s)
    (hinter : (padicBall p d x r ∩ padicBall p d y s).Nonempty) :
    padicBall p d y r = padicBall p d x r := by
  obtain ⟨z, hzx, hzy⟩ := hinter
  rw [← padicBall_eq_of_mem (padicBall_anti hrs hzy), padicBall_eq_of_mem hzx]

private structure IsGoodBall {p d : ℕ} [Fact p.Prime]
    (P : Fin d → MvPolynomial (Fin d) (PadicInt p))
    (U B : Set (Fin d → PadicInt p)) : Prop where
  isCompact : IsCompact B
  isOpen : IsOpen B
  subset_U : B ⊆ U
  norm_det_const : ∀ z₁ ∈ B, ∀ z₂ ∈ B,
    ‖Matrix.det (Matrix.of (fun i j => MvPolynomial.eval z₁ (MvPolynomial.pderiv j (P i))))‖ =
    ‖Matrix.det (Matrix.of (fun i j => MvPolynomial.eval z₂ (MvPolynomial.pderiv j (P i))))‖
  isCompact_image : IsCompact ((fun x i => MvPolynomial.eval x (P i)) '' B)
  isOpen_image : IsOpen ((fun x i => MvPolynomial.eval x (P i)) '' B)
  exists_homeomorph :
    ∃ e : Homeomorph B ((fun x i => MvPolynomial.eval x (P i)) '' B),
      ∀ x : B, (e x).1 = (fun i => MvPolynomial.eval x.1 (P i))
  lintegral_eq :
    ∀ h : (Fin d → PadicInt p) → ENNReal, Measurable h →
      MeasureTheory.lintegral ((padicMeasPi p d).restrict B) h =
        MeasureTheory.lintegral
          ((padicMeasPi p d).restrict ((fun x i => MvPolynomial.eval x (P i)) '' B))
          (fun y =>
            h (Function.invFunOn (fun x i => MvPolynomial.eval x (P i)) B y) /
              ENNReal.ofReal
                ‖Matrix.det (Matrix.of (fun i j =>
                  MvPolynomial.eval
                    (Function.invFunOn (fun x i => MvPolynomial.eval x (P i)) B y)
                    (MvPolynomial.pderiv j (P i))))‖)

open Classical in
private theorem padic_poly_global_cov_part1 (p d : ℕ) [Fact p.Prime] (hd : 1 ≤ d)
    (P : Fin d → MvPolynomial (Fin d) (PadicInt p))
    (U : Set (Fin d → PadicInt p)) (hU : IsOpen U)
    (hdet : ∀ x ∈ U,
      Matrix.det
        (Matrix.of (fun i j : Fin d =>
          MvPolynomial.eval x (MvPolynomial.pderiv j (P i)))) ≠ 0) :
    (∀ y : Fin d → PadicInt p,
      Set.Countable
        {x : Fin d → PadicInt p |
          x ∈ U ∧ (fun i : Fin d => MvPolynomial.eval x (P i)) = y}) ∧
    ∀ (h : (Fin d → PadicInt p) → ENNReal), Measurable h →
      Measurable (fun y : Fin d → PadicInt p =>
        ∑' x : Fin d → PadicInt p,
          Set.indicator
            {z : Fin d → PadicInt p |
              z ∈ U ∧ (fun i : Fin d => MvPolynomial.eval z (P i)) = y}
            (fun z =>
              h z / ENNReal.ofReal
                ‖Matrix.det
                  (Matrix.of (fun i j : Fin d =>
                    MvPolynomial.eval z (MvPolynomial.pderiv j (P i))))‖)
            x) ∧
      MeasureTheory.lintegral ((padicMeasPi p d).restrict U) h =
        MeasureTheory.lintegral (padicMeasPi p d)
          (fun y : Fin d → PadicInt p =>
            ∑' x : Fin d → PadicInt p,
              Set.indicator
                {z : Fin d → PadicInt p |
                  z ∈ U ∧ (fun i : Fin d => MvPolynomial.eval z (P i)) = y}
                (fun z =>
                  h z / ENNReal.ofReal
                    ‖Matrix.det
                      (Matrix.of (fun i j : Fin d =>
                        MvPolynomial.eval z (MvPolynomial.pderiv j (P i))))‖)
                x) := by
  let evalP : (Fin d → PadicInt p) → (Fin d → PadicInt p) :=
    fun x i => MvPolynomial.eval x (P i)
  let detDP : (Fin d → PadicInt p) → PadicInt p :=
    fun x => Matrix.det (Matrix.of (fun i j : Fin d =>
      MvPolynomial.eval x (MvPolynomial.pderiv j (P i))))
  have hex : ∀ x : U, ∃ r : ℕ, IsGoodBall P U (padicBall p d x.1 r) := by
    intro x
    obtain ⟨r, B, hB_eq, hB_comp, hB_open, hB_sub, hB_det, hPB_comp, hPB_open, he, _, hlint⟩ :=
      padic_poly_local_cov p d hd P U hU x.1 x.2 (hdet x.1 x.2)
    have hB_eq' : padicBall p d x.1 r = B := hB_eq.symm
    refine ⟨r, ?_⟩
    rw [hB_eq']
    exact
      { isCompact := hB_comp
        isOpen := hB_open
        subset_U := hB_sub
        norm_det_const := fun z₁ hz₁ z₂ hz₂ => (hB_det z₁ hz₁).trans (hB_det z₂ hz₂).symm
        isCompact_image := hPB_comp
        isOpen_image := hPB_open
        exists_homeomorph := he
        lintegral_eq := hlint }
  let rmin (x : U) : ℕ := Nat.find (hex x)
  have hrmin_spec (x : U) : IsGoodBall P U (padicBall p d x.1 (rmin x)) :=
    Nat.find_spec (hex x)
  have hrmin_min (x : U) {r : ℕ} (hr : IsGoodBall P U (padicBall p d x.1 r)) : rmin x ≤ r :=
    Nat.find_min' (hex x) hr
  have hball_inter : ∀ (x₁ x₂ : U),
      (padicBall p d x₁.1 (rmin x₁) ∩ padicBall p d x₂.1 (rmin x₂)).Nonempty →
      padicBall p d x₁.1 (rmin x₁) = padicBall p d x₂.1 (rmin x₂) := by
    have haux : ∀ (a b : U), rmin a ≤ rmin b →
        (padicBall p d a.1 (rmin a) ∩ padicBall p d b.1 (rmin b)).Nonempty →
        padicBall p d a.1 (rmin a) = padicBall p d b.1 (rmin b) := by
      intro a b hab hinter
      have heq := padicBall_eq_of_nonempty_inter hab hinter
      have hgood_b : IsGoodBall P U (padicBall p d b.1 (rmin a)) := by
        rw [heq]
        exact hrmin_spec a
      have hr_eq : rmin a = rmin b := le_antisymm hab (hrmin_min b hgood_b)
      rw [← hr_eq, heq]
    intro x₁ x₂ hinter
    rcases le_total (rmin x₁) (rmin x₂) with hle | hle
    · exact haux x₁ x₂ hle hinter
    · exact (haux x₂ x₁ hle (by rwa [Set.inter_comm])).symm
  let ℬ : Set (Set (Fin d → PadicInt p)) :=
    Set.range (fun x : U => padicBall p d x.1 (rmin x))
  have hℬ_good : ∀ i : ℬ, IsGoodBall P U i.1 := by
    rintro ⟨_, x, rfl⟩
    exact hrmin_spec x
  have hℬ_ne : ∀ i : ℬ, i.1.Nonempty := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x.1, self_mem_padicBall x.1 (rmin x)⟩
  have hℬ_disj : ℬ.PairwiseDisjoint id := by
    rintro B₁ ⟨x₁, rfl⟩ B₂ ⟨x₂, rfl⟩ hne
    rw [Function.onFun]
    by_contra hnd
    rw [Set.not_disjoint_iff_nonempty_inter] at hnd
    exact hne (hball_inter x₁ x₂ hnd)
  have hℬ_count : ℬ.Countable :=
    hℬ_disj.countable_of_isOpen
      (fun B hB => (hℬ_good ⟨B, hB⟩).isOpen)
      (fun B hB => hℬ_ne ⟨B, hB⟩)
  have : Countable ℬ := hℬ_count.to_subtype
  have hB_union : (⋃ i : ℬ, i.1) = U := by
    ext z
    simp only [Set.mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨B, hB, hz⟩
      exact (hℬ_good ⟨B, hB⟩).subset_U hz
    · intro hz
      exact ⟨padicBall p d z (rmin ⟨z, hz⟩), ⟨⟨z, hz⟩, rfl⟩, self_mem_padicBall z _⟩
  let xc (i : ℬ) : Fin d → PadicInt p := Classical.choose (hℬ_ne i)
  have hxc (i : ℬ) : xc i ∈ i.1 := Classical.choose_spec (hℬ_ne i)
  let e (i : ℬ) : Homeomorph i.1 (evalP '' i.1) :=
    Classical.choose (hℬ_good i).exists_homeomorph
  have he (i : ℬ) : ∀ z : i.1, (e i z).1 = evalP z.1 :=
    Classical.choose_spec (hℬ_good i).exists_homeomorph
  have hInj (i : ℬ) : Set.InjOn evalP i.1 := by
    intro z₁ hz₁ z₂ hz₂ hfz
    have h1 : e i ⟨z₁, hz₁⟩ = e i ⟨z₂, hz₂⟩ :=
      Subtype.ext ((he i ⟨z₁, hz₁⟩).trans (hfz.trans (he i ⟨z₂, hz₂⟩).symm))
    exact congrArg Subtype.val ((e i).injective h1)
  let φ (i : ℬ) (y : Fin d → PadicInt p) : Fin d → PadicInt p :=
    if hy : y ∈ evalP '' i.1 then ((e i).symm ⟨y, hy⟩).1 else xc i
  have hφ_mem (i : ℬ) (y : Fin d → PadicInt p) : φ i y ∈ i.1 := by
    dsimp only [φ]
    split_ifs with hy
    · exact ((e i).symm ⟨y, hy⟩).2
    · exact hxc i
  have hφ_eval (i : ℬ) {y : Fin d → PadicInt p} (hy : y ∈ evalP '' i.1) :
      evalP (φ i y) = y := by
    have hφ_eq : φ i y = ((e i).symm ⟨y, hy⟩).1 := dif_pos hy
    rw [hφ_eq, ← he i ((e i).symm ⟨y, hy⟩), Homeomorph.apply_symm_apply]
  have hφ_invFunOn (i : ℬ) {y : Fin d → PadicInt p} (hy : y ∈ evalP '' i.1) :
      Function.invFunOn evalP i.1 y = φ i y := by
    have hex_a : ∃ a ∈ i.1, evalP a = y := ⟨φ i y, hφ_mem i y, hφ_eval i hy⟩
    exact hInj i (Function.invFunOn_mem hex_a) (hφ_mem i y)
      ((Function.invFunOn_eq hex_a).trans (hφ_eval i hy).symm)
  have hφ_cont (i : ℬ) : Continuous (φ i) := by
    rw [continuous_def]
    intro V hV
    have hs_open : IsOpen (evalP '' i.1) := (hℬ_good i).isOpen_image
    have hs_closed : IsClosed (evalP '' i.1) := (hℬ_good i).isCompact_image.isClosed
    have hpre : φ i ⁻¹' V =
        Subtype.val '' ((fun z : evalP '' i.1 => ((e i).symm z).1) ⁻¹' V) ∪
          (if xc i ∈ V then (evalP '' i.1)ᶜ else ∅) := by
      ext y
      by_cases hy : y ∈ evalP '' i.1
      · have hφy : φ i y = ((e i).symm ⟨y, hy⟩).1 := dif_pos hy
        constructor
        · intro hmem
          change φ i y ∈ V at hmem
          rw [hφy] at hmem
          exact Or.inl ⟨⟨y, hy⟩, hmem, rfl⟩
        · rintro (⟨⟨z, hz⟩, hmem, rfl⟩ | hmem)
          · change φ i z ∈ V
            have hφz : φ i z = ((e i).symm ⟨z, hz⟩).1 := dif_pos hz
            rw [hφz]
            exact hmem
          · split_ifs at hmem
            · exact False.elim (hmem hy)
            · exact False.elim hmem
      · have hφy : φ i y = xc i := dif_neg hy
        constructor
        · intro hmem
          change φ i y ∈ V at hmem
          rw [hφy] at hmem
          right
          rw [if_pos hmem]
          exact hy
        · rintro (⟨⟨z, hz⟩, _, rfl⟩ | hmem)
          · exact False.elim (hy hz)
          · change φ i y ∈ V
            rw [hφy]
            split_ifs at hmem with hxcV
            · exact hxcV
            · exact False.elim hmem
    rw [hpre]
    refine IsOpen.union
      (hs_open.isOpenMap_subtype_val _
        (hV.preimage (continuous_subtype_val.comp (e i).symm.continuous)))
      ?_
    split_ifs
    · exact hs_closed.isOpen_compl
    · exact isOpen_empty
  have hfib_equiv : ∀ y : Fin d → PadicInt p,
      ∃ ef : {z : Fin d → PadicInt p | z ∈ U ∧ evalP z = y} ≃ {i : ℬ // y ∈ evalP '' i.1},
        ∀ j : {i : ℬ // y ∈ evalP '' i.1}, (ef.symm j).1 = φ j.1 y := by
    intro y
    let F := {z : Fin d → PadicInt p | z ∈ U ∧ evalP z = y}
    have hex_i : ∀ z : F, ∃ i : ℬ, z.1 ∈ i.1 :=
      fun z => Set.mem_iUnion.mp (hB_union.symm ▸ z.2.1)
    let idx (z : F) : ℬ := Classical.choose (hex_i z)
    have hidx (z : F) : z.1 ∈ (idx z).1 := Classical.choose_spec (hex_i z)
    refine ⟨{
      toFun := fun z => ⟨idx z, ⟨z.1, hidx z, z.2.2⟩⟩
      invFun := fun j => ⟨φ j.1 y, (hℬ_good j.1).subset_U (hφ_mem j.1 y), hφ_eval j.1 j.2⟩
      left_inv := fun z => by
        apply Subtype.ext
        exact hInj (idx z) (hφ_mem (idx z) y) (hidx z)
          ((hφ_eval (idx z) ⟨z.1, hidx z, z.2.2⟩).trans z.2.2.symm)
      right_inv := fun j => by
        apply Subtype.ext
        let z : F := ⟨φ j.1 y, (hℬ_good j.1).subset_U (hφ_mem j.1 y), hφ_eval j.1 j.2⟩
        by_contra hne
        have hdisj : Disjoint (idx z).1 j.1.1 :=
          hℬ_disj (idx z).2 j.1.2 (Subtype.coe_ne_coe.mpr hne)
        exact Set.disjoint_left.mp hdisj (hidx z) (hφ_mem j.1 y)
    }, fun _ => rfl⟩
  refine ⟨?_, ?_⟩
  · intro y
    obtain ⟨ef, _⟩ := hfib_equiv y
    exact Set.countable_coe_iff.mp ef.injective.countable
  · intro h hh
    let w : (Fin d → PadicInt p) → ENNReal :=
      fun z => h z / ENNReal.ofReal ‖detDP z‖
    let g (i : ℬ) : (Fin d → PadicInt p) → ENNReal :=
      Set.indicator (evalP '' i.1) (fun y' => w (φ i y'))
    have hg_meas (i : ℬ) : Measurable (g i) := by
      have hwφ : (fun y' => w (φ i y')) =
          (fun y' => h (φ i y') / ENNReal.ofReal ‖detDP (xc i)‖) := by
        ext y'
        dsimp only [w]
        rw [(hℬ_good i).norm_det_const (φ i y') (hφ_mem i y') (xc i) (hxc i)]
      dsimp only [g]
      rw [hwφ]
      exact ((hh.comp (hφ_cont i).measurable).div_const _).indicator
        (hℬ_good i).isOpen_image.measurableSet
    have htsum : ∀ y : Fin d → PadicInt p,
        (∑' x : Fin d → PadicInt p,
          Set.indicator {z : Fin d → PadicInt p | z ∈ U ∧ evalP z = y} w x) =
          ∑' i : ℬ, g i y := by
      intro y
      let F := {z : Fin d → PadicInt p | z ∈ U ∧ evalP z = y}
      obtain ⟨ef, hef⟩ := hfib_equiv y
      rw [← tsum_subtype F w]
      rw [← ef.symm.tsum_eq (fun z : F => w z.1)]
      have hsub : (fun j : {i : ℬ // y ∈ evalP '' i.1} => w (ef.symm j).1) =
          (fun j : {i : ℬ // y ∈ evalP '' i.1} => w (φ j.1 y)) := by
        ext j
        rw [hef j]
      rw [hsub]
      change (∑' j : ({i : ℬ | y ∈ evalP '' i.1} : Set ℬ), w (φ j.1 y)) = ∑' i : ℬ, g i y
      exact tsum_subtype {i : ℬ | y ∈ evalP '' i.1} (fun i : ℬ => w (φ i y))
    have hg_int (i : ℬ) :
        MeasureTheory.lintegral ((padicMeasPi p d).restrict i.1) h =
          MeasureTheory.lintegral (padicMeasPi p d) (g i) := by
      dsimp only [g]
      rw [MeasureTheory.lintegral_indicator]
      · rw [(hℬ_good i).lintegral_eq h hh]
        refine MeasureTheory.lintegral_congr_ae
          ((MeasureTheory.ae_restrict_mem (hℬ_good i).isOpen_image.measurableSet).mono ?_)
        intro y hy
        dsimp only [w]
        rw [hφ_invFunOn i hy]
      · exact (hℬ_good i).isOpen_image.measurableSet
    refine ⟨?_, ?_⟩
    · have hfn_eq :
          (fun y : Fin d → PadicInt p =>
            ∑' x : Fin d → PadicInt p,
              Set.indicator {z : Fin d → PadicInt p | z ∈ U ∧ evalP z = y} w x) =
          (fun y : Fin d → PadicInt p => ∑' i : ℬ, g i y) :=
        funext htsum
      rw [hfn_eq]
      exact Measurable.tsum hg_meas
    · have hdisj_sub : Pairwise (Function.onFun Disjoint (fun i : ℬ => i.1)) :=
        fun i₁ i₂ hne => hℬ_disj i₁.2 i₂.2 (Subtype.coe_ne_coe.mpr hne)
      have hlhs :
          MeasureTheory.lintegral ((padicMeasPi p d).restrict U) h =
            ∑' i : ℬ, MeasureTheory.lintegral ((padicMeasPi p d).restrict i.1) h := by
        rw [← hB_union]
        exact MeasureTheory.lintegral_iUnion
          (fun i : ℬ => (hℬ_good i).isOpen.measurableSet) hdisj_sub h
      rw [hlhs]
      simp_rw [hg_int]
      rw [← MeasureTheory.lintegral_tsum (fun i : ℬ => (hg_meas i).aemeasurable)]
      congr 1
      ext y
      exact (htsum y).symm

open Classical in
private lemma padicMeas_singleton (p : ℕ) [Fact p.Prime] (a : PadicInt p) :
    padicMeas p {a} = 0 := by
  have hconst : ∀ x : PadicInt p, padicMeas p {x} = padicMeas p {a} := by
    intro x
    have hpre : (fun y : PadicInt p => (x - a) + y) ⁻¹' {x} = {a} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h => by linear_combination h, fun h => by subst h; ring⟩
    rw [← hpre, MeasureTheory.measure_preimage_add (padicMeas p) (x - a) {x}]
  by_contra hne
  have htop : padicMeas p {a} ≠ ⊤ := MeasureTheory.measure_ne_top (padicMeas p) {a}
  have hc_pos : 0 < (padicMeas p {a}).toReal := ENNReal.toReal_pos hne htop
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (padicMeas p {a}).toReal)
  let S : Finset (PadicInt p) := Finset.image (Nat.cast : ℕ → PadicInt p) (Finset.range N)
  have hcard : S.card = N := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hS_eq : (S : Set (PadicInt p)) = ⋃ x ∈ S, ({x} : Set (PadicInt p)) := by
    ext y
    simp
  have hmeas_S : padicMeas p (S : Set (PadicInt p)) = (N : ENNReal) * padicMeas p {a} := by
    rw [hS_eq, MeasureTheory.measure_biUnion_finset
      (fun x _ y _ hxy => Set.disjoint_singleton.mpr hxy)
      (fun x _ => measurableSet_singleton x)]
    simp_rw [hconst]
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hle_one : (N : ENNReal) * padicMeas p {a} ≤ 1 := by
    rw [← hmeas_S, ← MeasureTheory.measure_univ (μ := padicMeas p)]
    exact MeasureTheory.measure_mono (Set.subset_univ _)
  have hle_real : (N : ℝ) * (padicMeas p {a}).toReal ≤ 1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top hle_one
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at h
  have hgt_real : 1 < (N : ℝ) * (padicMeas p {a}).toReal := (div_lt_iff₀ hc_pos).mp hN
  linarith

open Classical in
private lemma padicMeas_polynomial_roots (p : ℕ) [Fact p.Prime]
    (g : Polynomial (Padic p)) (hg : g ≠ 0) :
    padicMeas p {t : PadicInt p | Polynomial.eval (t : Padic p) g = 0} = 0 := by
  have : MeasureTheory.NullSingletonClass (padicMeas p) := ⟨padicMeas_singleton p⟩
  have hfin_padic : Set.Finite {y : Padic p | Polynomial.eval y g = 0} := by
    refine g.roots.toFinset.finite_toSet.subset ?_
    intro y hy
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hg]
    exact hy
  have hinj : Set.InjOn (fun t : PadicInt p => (t : Padic p))
      ((fun t : PadicInt p => (t : Padic p)) ⁻¹' {y : Padic p | Polynomial.eval y g = 0}) :=
    fun _ _ _ _ h => Subtype.ext h
  have hfin : Set.Finite {t : PadicInt p | Polynomial.eval (t : Padic p) g = 0} :=
    hfin_padic.preimage hinj
  exact hfin.measure_zero (padicMeas p)

private lemma continuous_coe_padicInt (p : ℕ) [Fact p.Prime] :
    Continuous (fun t : PadicInt p => (t : Padic p)) := by
  refine Metric.continuous_iff.mpr (fun a ε hε => ⟨ε, hε, fun b hab => ?_⟩)
  rw [dist_eq_norm] at hab ⊢
  have hsub : (b : Padic p) - (a : Padic p) = ((b - a : PadicInt p) : Padic p) := by
    push_cast
    rfl
  rw [hsub]
  exact hab

private lemma continuous_mvPolynomial_eval_padic (p d : ℕ) [Fact p.Prime]
    (f : MvPolynomial (Fin d) (Padic p)) :
    Continuous (fun x : Fin d → PadicInt p =>
      MvPolynomial.eval (fun i : Fin d => (x i : Padic p)) f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact continuous_const
  | add f₁ f₂ hf₁ hf₂ =>
    simp only [map_add]
    exact Continuous.add hf₁ hf₂
  | mul_X f₁ i hf₁ =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact Continuous.mul hf₁ ((continuous_coe_padicInt p).comp (continuous_apply i))

private lemma mvPolynomial_eval_finCons {R : Type*} [CommSemiring R] (d : ℕ)
    (y : R) (s : Fin d → R) (f : MvPolynomial (Fin (d + 1)) R) :
    MvPolynomial.eval (Fin.cons y s) f =
      Polynomial.eval y (Polynomial.map (MvPolynomial.eval s) (MvPolynomial.finSuccEquiv R d f)) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have hcomm :
        MvPolynomial.finSuccEquiv R d (MvPolynomial.C a) =
          Polynomial.C (MvPolynomial.C a) :=
      (MvPolynomial.finSuccEquiv R d).commutes a
    rw [hcomm]
    simp
  | add f₁ f₂ hf₁ hf₂ =>
    simp [hf₁, hf₂]
  | mul_X f₁ i hf₁ =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, hf₁,
        MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.eval_X,
        MvPolynomial.eval_X, Fin.cons_zero]
    · rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, hf₁,
        MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.eval_C,
        MvPolynomial.eval_X, MvPolynomial.eval_X, Fin.cons_succ]

private lemma mvPolynomial_fin0_eq_C {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin 0) R) :
    f = MvPolynomial.C (MvPolynomial.constantCoeff f) := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.constantCoeff_C]
  | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, ← hp₁, ← hp₂]
  | mul_X _ i _ => exact Fin.elim0 i

private theorem padicMeasPi_mvPolynomial_zero_set (p : ℕ) [Fact p.Prime] :
    ∀ (d : ℕ) (f : MvPolynomial (Fin d) (Padic p)), f ≠ 0 →
      padicMeasPi p d
        {x : Fin d → PadicInt p |
          MvPolynomial.eval (fun i : Fin d => (x i : Padic p)) f = 0} = 0
  | 0, f, hf => by
    have hfC : f = MvPolynomial.C (MvPolynomial.constantCoeff f) :=
      mvPolynomial_fin0_eq_C f
    have hc : MvPolynomial.constantCoeff f ≠ 0 := by
      intro h0
      apply hf
      rw [hfC, h0, map_zero]
    have hempty :
        {x : Fin 0 → PadicInt p |
          MvPolynomial.eval (fun i : Fin 0 => (x i : Padic p)) f = 0} = ∅ := by
      ext x
      refine ⟨fun hx => hc ?_, False.elim⟩
      have hval :
          MvPolynomial.eval (fun i : Fin 0 => (x i : Padic p)) f =
            MvPolynomial.constantCoeff f := by
        conv_lhs => rw [hfC]
        exact MvPolynomial.eval_C _
      exact hval.symm.trans hx
    exact (congrArg (padicMeasPi p 0) hempty).trans MeasureTheory.measure_empty
  | d + 1, f, hf => by
    let F : Polynomial (MvPolynomial (Fin d) (Padic p)) :=
      MvPolynomial.finSuccEquiv (Padic p) d f
    have hF : F ≠ 0 := by
      intro hF0
      exact hf ((MvPolynomial.finSuccEquiv (Padic p) d).injective (hF0.trans (map_zero _).symm))
    let c : MvPolynomial (Fin d) (Padic p) := F.coeff F.natDegree
    have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF
    have ih_c :
        padicMeasPi p d
          {x' : Fin d → PadicInt p |
            MvPolynomial.eval (fun j : Fin d => (x' j : Padic p)) c = 0} = 0 :=
      padicMeasPi_mvPolynomial_zero_set p d c hc
    let Z : Set (Fin (d + 1) → PadicInt p) :=
      {x : Fin (d + 1) → PadicInt p |
        MvPolynomial.eval (fun i : Fin (d + 1) => (x i : Padic p)) f = 0}
    have hZ_meas : MeasurableSet Z :=
      (isClosed_singleton.preimage (continuous_mvPolynomial_eval_padic p (d + 1) f)).measurableSet
    let eqv := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => PadicInt p) 0
    have hmp :
        MeasureTheory.MeasurePreserving eqv (padicMeasPi p (d + 1))
          ((padicMeas p).prod (padicMeasPi p d)) :=
      MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => padicMeas p) 0
    let S : Set (PadicInt p × (Fin d → PadicInt p)) := eqv.symm ⁻¹' Z
    have hS_meas : MeasurableSet S := hZ_meas.preimage eqv.symm.measurable
    have hZ_eq_S : padicMeasPi p (d + 1) Z = ((padicMeas p).prod (padicMeasPi p d)) S := by
      have hpre : eqv ⁻¹' S = Z := by
        ext x
        simp [S]
      rw [← hmp.map_eq, MeasureTheory.Measure.map_apply eqv.measurable hS_meas, hpre]
    change padicMeasPi p (d + 1) Z = 0
    rw [hZ_eq_S, MeasureTheory.Measure.prod_apply_symm hS_meas]
    have hae :
        (fun x' : Fin d → PadicInt p =>
          padicMeas p ((fun t : PadicInt p => (t, x')) ⁻¹' S))
          =ᵐ[padicMeasPi p d] (fun _ => 0) := by
      rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
      refine MeasureTheory.measure_mono_null (fun x' hx' => ?_) ih_c
      by_contra hc_ne
      apply hx'
      change padicMeas p {t : PadicInt p | eqv.symm (t, x') ∈ Z} = 0
      let eval_x' : MvPolynomial (Fin d) (Padic p) →+* Padic p :=
        MvPolynomial.eval (fun j : Fin d => (x' j : Padic p))
      let gx' : Polynomial (Padic p) := Polynomial.map eval_x' F
      have hgx'_ne : gx' ≠ 0 := fun h0 =>
        hc_ne <|
          (Polynomial.coeff_map eval_x' F.natDegree (p := F)).symm.trans
            ((congrArg (fun q : Polynomial (Padic p) => q.coeff F.natDegree) h0).trans
              (Polynomial.coeff_zero F.natDegree))
      have hsucc0 : ∀ j : Fin d, Fin.succAbove (0 : Fin (d + 1)) j = j.succ :=
        fun j => by simp
      have hset_eq :
          {t : PadicInt p | eqv.symm (t, x') ∈ Z} =
            {t : PadicInt p | Polynomial.eval (t : Padic p) gx' = 0} := by
        ext t
        have heqv := eqv.apply_symm_apply (t, x')
        have h0 : eqv.symm (t, x') 0 = t :=
          congrArg Prod.fst heqv
        have hsucc : ∀ j : Fin d, eqv.symm (t, x') j.succ = x' j := fun j => by
          rw [← hsucc0 j]
          exact congrFun (congrArg Prod.snd heqv) j
        have hcons :
            (fun i : Fin (d + 1) => (eqv.symm (t, x') i : Padic p)) =
              Fin.cons (t : Padic p) (fun j : Fin d => (x' j : Padic p)) := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · exact congrArg (fun z : PadicInt p => (z : Padic p)) h0
          · exact congrArg (fun z : PadicInt p => (z : Padic p)) (hsucc j)
        have hval_eq :
            MvPolynomial.eval (fun i : Fin (d + 1) => (eqv.symm (t, x') i : Padic p)) f =
              Polynomial.eval (t : Padic p) gx' :=
          (congrArg (fun s => MvPolynomial.eval s f) hcons).trans
            (mvPolynomial_eval_finCons d (t : Padic p) (fun j : Fin d => (x' j : Padic p)) f)
        exact ⟨fun h => hval_eq.symm.trans h, fun h => hval_eq.trans h⟩
      exact (congrArg (padicMeas p) hset_eq).trans (padicMeas_polynomial_roots p gx' hgx'_ne)
    rw [MeasureTheory.lintegral_congr_ae hae, MeasureTheory.lintegral_zero]

theorem padic_poly_global_cov (p d : ℕ) [Fact p.Prime] (hd : 1 ≤ d) :
    (∀ (P : Fin d → MvPolynomial (Fin d) (PadicInt p))
      (U : Set (Fin d → PadicInt p)),
      IsOpen U →
      (∀ x ∈ U,
        Matrix.det
          (Matrix.of (fun i j : Fin d =>
            MvPolynomial.eval x (MvPolynomial.pderiv j (P i)))) ≠ 0) →
      (∀ y : Fin d → PadicInt p,
        Set.Countable
          {x : Fin d → PadicInt p |
            x ∈ U ∧ (fun i : Fin d => MvPolynomial.eval x (P i)) = y}) ∧
      ∀ (h : (Fin d → PadicInt p) → ENNReal), Measurable h →
        Measurable (fun y : Fin d → PadicInt p =>
          ∑' x : Fin d → PadicInt p,
            Set.indicator
              {z : Fin d → PadicInt p |
                z ∈ U ∧ (fun i : Fin d => MvPolynomial.eval z (P i)) = y}
              (fun z =>
                h z / ENNReal.ofReal
                  ‖Matrix.det
                    (Matrix.of (fun i j : Fin d =>
                      MvPolynomial.eval z (MvPolynomial.pderiv j (P i))))‖)
              x) ∧
        MeasureTheory.lintegral ((padicMeasPi p d).restrict U) h =
          MeasureTheory.lintegral (padicMeasPi p d)
            (fun y : Fin d → PadicInt p =>
              ∑' x : Fin d → PadicInt p,
                Set.indicator
                  {z : Fin d → PadicInt p |
                    z ∈ U ∧ (fun i : Fin d => MvPolynomial.eval z (P i)) = y}
                  (fun z =>
                    h z / ENNReal.ofReal
                      ‖Matrix.det
                        (Matrix.of (fun i j : Fin d =>
                          MvPolynomial.eval z (MvPolynomial.pderiv j (P i))))‖)
                  x)) ∧
    (∀ (f : MvPolynomial (Fin d) (Padic p)), f ≠ 0 →
      padicMeasPi p d
        {x : Fin d → PadicInt p |
          MvPolynomial.eval (fun i : Fin d => (x i : Padic p)) f = 0} = 0) :=
  ⟨fun P U hU hdet => padic_poly_global_cov_part1 p d hd P U hU hdet,
    padicMeasPi_mvPolynomial_zero_set p d⟩

end Cl3DhN2Lattice
end
