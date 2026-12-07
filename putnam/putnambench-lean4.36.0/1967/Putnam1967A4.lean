import Mathlib

open Nat Topology Filter MeasureTheory Set
open scoped ENNReal

private noncomputable def putnam_1967_a4_shearEquiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  ((MeasurableEquiv.prodComm : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ)).trans
      (MeasurableEquiv.shearSubRight ℝ)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ))

private lemma putnam_1967_a4_shearEquiv_apply (p : ℝ × ℝ) :
    putnam_1967_a4_shearEquiv p = (p.2, p.2 - p.1) := by
  cases p
  simp [putnam_1967_a4_shearEquiv, MeasurableEquiv.shearSubRight,
    MeasurableEquiv.prodComm, MeasurableEquiv.prodCongr, sub_eq_add_neg]

private lemma putnam_1967_a4_shear_measurePreserving :
    MeasurePreserving (⇑putnam_1967_a4_shearEquiv) (volume.prod volume) (volume.prod volume) := by
  have h₁ :
      MeasurePreserving (fun z : ℝ × ℝ => (z.2, z.1 - z.2))
        (volume.prod volume) (volume.prod volume) := by
    simpa using (measurePreserving_prod_sub_swap (μ := volume) (ν := volume) :
      MeasurePreserving (fun z : ℝ × ℝ => (z.2, z.1 - z.2))
        (volume.prod volume) (volume.prod volume))
  have h₂ :
      MeasurePreserving (fun z : ℝ × ℝ => (z.1, -z.2))
        (volume.prod volume) (volume.prod volume) := by
    exact
      ((MeasurePreserving.id (volume : Measure ℝ)).prod
        (Measure.measurePreserving_neg (volume : Measure ℝ)) :
          MeasurePreserving (Prod.map (id : ℝ → ℝ) (fun x : ℝ => -x))
            (volume.prod volume) (volume.prod volume))
  have hraw :
      MeasurePreserving (fun z : ℝ × ℝ => (z.2, z.2 - z.1))
        (volume.prod volume) (volume.prod volume) := by
    convert h₂.comp h₁ using 1
    ext z <;> simp
  have hfun : (⇑putnam_1967_a4_shearEquiv) = (fun z : ℝ × ℝ => (z.2, z.2 - z.1)) := by
    funext p
    exact putnam_1967_a4_shearEquiv_apply p
  simpa [hfun] using hraw

private lemma putnam_1967_a4_diagonal_null :
    (volume.prod volume) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  let D : Set (ℝ × ℝ) := {p | p.1 = p.2}
  have hD : MeasurableSet D := by
    simpa [D, Set.diagonal] using (isClosed_diagonal (X := ℝ)).measurableSet
  change (volume.prod volume) D = 0
  refine Measure.measure_prod_null_of_ae_null (μ := volume) (ν := volume) hD ?_
  filter_upwards with x
  have hsec : Prod.mk x ⁻¹' D = ({x} : Set ℝ) := by
    ext y
    simp [D]
  simp [hsec]

private lemma putnam_1967_a4_triangle_half (u : ℝ → ℝ)
    (hu : IntegrableOn u (Icc (0 : ℝ) 1)) :
    let A := ∫ x in Ioo (0 : ℝ) 1, u x
    let T : Set (ℝ × ℝ) := {p | p.2 < p.1} ∩ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    ∫ p in T, u p.1 * u p.2 ∂(volume.prod volume) = (1 / 2 : ℝ) * A ^ 2 := by
  intro A T
  let S : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  let U : Set (ℝ × ℝ) := {p | p.1 < p.2} ∩ S
  let TU : Set (ℝ × ℝ) := T ∪ U
  have hSmeas : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hUmeas : MeasurableSet U :=
    (measurableSet_lt measurable_fst measurable_snd).inter hSmeas
  have hdiagS : (volume.prod volume) ({p : ℝ × ℝ | p.1 = p.2} ∩ S) = 0 := by
    exact measure_mono_null inter_subset_left putnam_1967_a4_diagonal_null
  have hS_TU : S =ᵐ[volume.prod volume] TU := by
    rw [ae_eq_set]
    constructor
    · apply measure_mono_null ?_ hdiagS
      intro p hp
      rcases hp with ⟨hpS, hpnot⟩
      have hnotT : p ∉ T := fun hpT => hpnot (Or.inl hpT)
      have hnotU : p ∉ U := fun hpU => hpnot (Or.inr hpU)
      have hle1 : ¬ p.2 < p.1 := by
        intro hlt
        exact hnotT ⟨hlt, hpS⟩
      have hle2 : ¬ p.1 < p.2 := by
        intro hlt
        exact hnotU ⟨hlt, hpS⟩
      exact ⟨le_antisymm (le_of_not_gt hle1) (le_of_not_gt hle2), hpS⟩
    · have hsubset : TU ⊆ S := by
        rintro p (hp | hp) <;> exact hp.2
      rw [diff_eq_empty.mpr hsubset]
      simp
  have huoo : IntegrableOn u (Ioo (0 : ℝ) 1) := hu.mono_set Ioo_subset_Icc_self
  have hprodS :
      IntegrableOn (fun p : ℝ × ℝ => u p.1 * u p.2) S (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact huoo.mul_prod huoo
  have hprodT :
      IntegrableOn (fun p : ℝ × ℝ => u p.1 * u p.2) T (volume.prod volume) :=
    hprodS.mono_set (by intro p hp; exact hp.2)
  have hprodU :
      IntegrableOn (fun p : ℝ × ℝ => u p.1 * u p.2) U (volume.prod volume) :=
    hprodS.mono_set (by intro p hp; exact hp.2)
  have hdisj : Disjoint T U := by
    rw [Set.disjoint_left]
    intro p hpT hpU
    have ht : p.2 < p.1 := by simpa [T] using hpT.1
    have hu' : p.1 < p.2 := by simpa [U] using hpU.1
    exact (not_lt_of_gt ht) hu'
  have hswap :
      ∫ p in U, u p.1 * u p.2 ∂(volume.prod volume) =
        ∫ p in T, u p.1 * u p.2 ∂(volume.prod volume) := by
    have hmap := setIntegral_map_equiv (μ := volume.prod volume)
      (e := MeasurableEquiv.prodComm) (f := fun p : ℝ × ℝ => u p.1 * u p.2) T
    have hmapvol :
        Measure.map (⇑(MeasurableEquiv.prodComm : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ)))
          (volume.prod volume) = volume.prod volume := by
      exact (Measure.prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) :
        Measure.map Prod.swap (volume.prod volume) = volume.prod volume)
    rw [hmapvol] at hmap
    symm
    calc
      ∫ p in T, u p.1 * u p.2 ∂(volume.prod volume)
          = ∫ x in (⇑(MeasurableEquiv.prodComm : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ))) ⁻¹' T,
              u ((MeasurableEquiv.prodComm : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ)) x).1 *
                u ((MeasurableEquiv.prodComm : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ)) x).2
                ∂(volume.prod volume) := hmap
      _ = ∫ p in U, u p.1 * u p.2 ∂(volume.prod volume) := by
        have hpre :
            (⇑(MeasurableEquiv.prodComm : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ))) ⁻¹' T = U := by
          change Prod.swap ⁻¹' T = U
          ext p
          cases p
          simp [T, U, S, Prod.swap, _root_.and_left_comm, and_assoc]
        rw [hpre]
        apply setIntegral_congr_ae hUmeas
        filter_upwards with p hpU
        change u p.2 * u p.1 = u p.1 * u p.2
        rw [mul_comm]
  have hsq :
      ∫ p in S, u p.1 * u p.2 ∂(volume.prod volume) = A ^ 2 := by
    have h := setIntegral_prod_mul (μ := volume) (ν := volume) u u
      (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1)
    simpa [S, A, pow_two] using h
  have hsplit :
      ∫ p in S, u p.1 * u p.2 ∂(volume.prod volume) =
        ∫ p in T, u p.1 * u p.2 ∂(volume.prod volume) +
          ∫ p in U, u p.1 * u p.2 ∂(volume.prod volume) := by
    calc
      ∫ p in S, u p.1 * u p.2 ∂(volume.prod volume)
          = ∫ p in TU, u p.1 * u p.2 ∂(volume.prod volume) :=
            setIntegral_congr_set hS_TU
      _ = ∫ p in T, u p.1 * u p.2 ∂(volume.prod volume) +
            ∫ p in U, u p.1 * u p.2 ∂(volume.prod volume) := by
        dsimp [TU]
        exact setIntegral_union hdisj hUmeas hprodT hprodU
  nlinarith

private lemma putnam_1967_a4_iterated_eq_triangle (u : ℝ → ℝ)
    (hu : IntegrableOn u (Icc (0 : ℝ) 1)) :
    ∫ x in Icc (0 : ℝ) 1, ∫ y in Ioo x 1, u y * u (y - x)
      = ∫ p in ({p : ℝ × ℝ | p.2 < p.1} ∩ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)),
          u p.1 * u p.2 ∂(volume.prod volume) := by
  let R : Set (ℝ × ℝ) :=
    regionBetween (fun x : ℝ => x) (fun _ : ℝ => (1 : ℝ)) (Ioo (0 : ℝ) 1)
  let T : Set (ℝ × ℝ) := {p | p.2 < p.1} ∩ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
  let F : ℝ × ℝ → ℝ := fun p => u p.2 * u (p.2 - p.1)
  let G : ℝ × ℝ → ℝ := fun p => u p.1 * u p.2
  have hRmeas : MeasurableSet R :=
    measurableSet_regionBetween measurable_id measurable_const measurableSet_Ioo
  have hTmeas : MeasurableSet T :=
    (measurableSet_lt measurable_snd measurable_fst).inter
      (measurableSet_Ioo.prod measurableSet_Ioo)
  have hpre : (⇑putnam_1967_a4_shearEquiv) ⁻¹' T = R := by
    ext p
    cases p
    simp [R, T, putnam_1967_a4_shearEquiv, MeasurableEquiv.shearSubRight,
      MeasurableEquiv.prodComm, MeasurableEquiv.prodCongr, regionBetween, sub_eq_add_neg,
      _root_.and_left_comm, and_assoc]
    intro hxy hx0
    constructor
    · intro h
      exact ⟨lt_trans hxy h.2.1, h.2.1⟩
    · intro h
      exact ⟨lt_trans hx0 hxy, h.2, by linarith⟩
  have huoo : IntegrableOn u (Ioo (0 : ℝ) 1) := hu.mono_set Ioo_subset_Icc_self
  have hprodT : IntegrableOn G T (volume.prod volume) := by
    have hprodS : IntegrableOn G (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
        (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict]
      exact huoo.mul_prod huoo
    exact hprodS.mono_set (by intro p hp; exact hp.2)
  have hTind : Integrable (T.indicator G) (volume.prod volume) :=
    hprodT.integrable_indicator hTmeas
  have hcomp : Integrable ((T.indicator G) ∘ (⇑putnam_1967_a4_shearEquiv))
      (volume.prod volume) :=
    ((putnam_1967_a4_shear_measurePreserving.integrable_comp hTind.aestronglyMeasurable).2
      hTind)
  have hpoint : ((T.indicator G) ∘ (⇑putnam_1967_a4_shearEquiv)) = R.indicator F := by
    ext p
    by_cases hp : p ∈ R
    · have hTp : putnam_1967_a4_shearEquiv p ∈ T := by
        rwa [← hpre] at hp
      rw [Function.comp_apply, Set.indicator_of_mem hTp, Set.indicator_of_mem hp]
      simp [F, G, putnam_1967_a4_shearEquiv_apply]
    · have hTnp : putnam_1967_a4_shearEquiv p ∉ T := by
        intro ht
        exact hp (by rwa [← hpre])
      rw [Function.comp_apply, Set.indicator_of_notMem hTnp, Set.indicator_of_notMem hp]
  have hRint : Integrable (R.indicator F) (volume.prod volume) :=
    hcomp.congr (Eventually.of_forall fun p => congrFun hpoint p)
  have hfub := integral_prod (f := fun p : ℝ × ℝ => R.indicator F p) hRint
  have hiter_univ :
      (∫ x, ∫ y, R.indicator F (x, y) ∂volume ∂volume)
        = ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo x 1, u y * u (y - x) := by
    rw [← integral_indicator (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · have hinner :
          (fun y : ℝ => R.indicator F (x, y)) =
            (Ioo x 1).indicator (fun y : ℝ => u y * u (y - x)) := by
        ext y
        by_cases hy : y ∈ Ioo x 1
        · have hR : (x, y) ∈ R := by
            simpa [R, regionBetween] using And.intro hx hy
          simp [Set.indicator_of_mem hR, Set.indicator_of_mem hy, F]
        · have hRnot : (x, y) ∉ R := by
            intro hp
            exact hy (by simpa [R, regionBetween, hx] using hp.2)
          simp [Set.indicator_of_notMem hRnot, Set.indicator_of_notMem hy]
      rw [hinner, integral_indicator measurableSet_Ioo]
      simp [Set.indicator_of_mem hx]
    · have hinnerzero : (fun y : ℝ => R.indicator F (x, y)) = fun _ => 0 := by
        ext y
        have hRnot : (x, y) ∉ R := by
          intro hp
          exact hx (by simpa [R, regionBetween] using hp.1)
        simp [Set.indicator_of_notMem hRnot]
      rw [hinnerzero]
      simp [Set.indicator_of_notMem hx]
  have hR_eq_iter :
      ∫ p in R, F p ∂(volume.prod volume)
        = ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo x 1, u y * u (y - x) := by
    rw [← integral_indicator hRmeas]
    exact hfub.trans hiter_univ
  have hT_eq_R :
      ∫ p in T, G p ∂(volume.prod volume) = ∫ p in R, F p ∂(volume.prod volume) := by
    have hmap :=
      setIntegral_map_equiv (μ := volume.prod volume) (e := putnam_1967_a4_shearEquiv)
        (f := G) T
    have hmapvol :
        Measure.map (⇑putnam_1967_a4_shearEquiv) (volume.prod volume) = volume.prod volume :=
      putnam_1967_a4_shear_measurePreserving.map_eq
    rw [hmapvol] at hmap
    calc
      ∫ p in T, G p ∂(volume.prod volume)
          = ∫ p in (⇑putnam_1967_a4_shearEquiv) ⁻¹' T, G (putnam_1967_a4_shearEquiv p)
              ∂(volume.prod volume) := hmap
      _ = ∫ p in R, F p ∂(volume.prod volume) := by
        rw [hpre]
        apply setIntegral_congr_ae hRmeas
        filter_upwards with p hp
        simp [F, G, putnam_1967_a4_shearEquiv_apply]
  calc
    ∫ x in Icc (0 : ℝ) 1, ∫ y in Ioo x 1, u y * u (y - x)
        = ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo x 1, u y * u (y - x) := by
          exact (setIntegral_congr_set
            (f := fun x => ∫ y in Ioo x 1, u y * u (y - x)) Ioo_ae_eq_Icc).symm
    _ = ∫ p in R, F p ∂(volume.prod volume) := hR_eq_iter.symm
    _ = ∫ p in T, G p ∂(volume.prod volume) := hT_eq_R.symm
    _ = ∫ p in ({p : ℝ × ℝ | p.2 < p.1} ∩ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)),
          u p.1 * u p.2 ∂(volume.prod volume) := rfl

private lemma putnam_1967_a4_integral_relation (lambda : ℝ) (u : ℝ → ℝ)
    (hu : IntegrableOn u (Icc (0 : ℝ) 1))
    (hEq : ∀ x ∈ Icc (0 : ℝ) 1,
      u x = 1 + lambda * (∫ y in Ioo x 1, u y * u (y - x))) :
    let A := ∫ x in Icc (0 : ℝ) 1, u x
    A = 1 + lambda * ((1 / 2 : ℝ) * A ^ 2) := by
  intro A
  let K : ℝ → ℝ := fun x => ∫ y in Ioo x 1, u y * u (y - x)
  have hEqAE : u =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      (fun x => 1 + lambda * K x) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hEq x hx
  have hRhsInt : IntegrableOn (fun x => 1 + lambda * K x) (Icc (0 : ℝ) 1) :=
    (integrableOn_congr_fun_ae hEqAE).mp hu
  have hEqInt : A = ∫ x in Icc (0 : ℝ) 1, (1 : ℝ) + lambda * K x := by
    change (∫ x in Icc (0 : ℝ) 1, u x) =
      ∫ x in Icc (0 : ℝ) 1, (1 : ℝ) + lambda * K x
    apply setIntegral_congr_ae measurableSet_Icc
    filter_upwards with x hx
    exact hEq x hx
  have hExpand :
      (∫ x in Icc (0 : ℝ) 1, (1 : ℝ) + lambda * K x) =
        1 + lambda * (∫ x in Icc (0 : ℝ) 1, K x) := by
    have hConstInt : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (0 : ℝ) 1) :=
      integrableOn_const (C := (1 : ℝ)) (s := Icc (0 : ℝ) 1) (μ := volume)
        (hs := by simp [Real.volume_Icc])
    have hLamKInt : IntegrableOn (fun x => lambda * K x) (Icc (0 : ℝ) 1) := by
      rw [IntegrableOn] at hRhsInt hConstInt ⊢
      have hsub := hRhsInt.sub hConstInt
      convert hsub using 1
      ext x
      simp [Pi.sub_apply]
    rw [integral_add hConstInt hLamKInt]
    rw [integral_const_mul]
    simp [measureReal_def, Real.volume_Icc]
  have hKval : ∫ x in Icc (0 : ℝ) 1, K x = (1 / 2 : ℝ) * A ^ 2 := by
    have hiter := putnam_1967_a4_iterated_eq_triangle u hu
    have htri := putnam_1967_a4_triangle_half u hu
    have hopen : ∫ x in Ioo (0 : ℝ) 1, u x = A := by
      change (∫ x in Ioo (0 : ℝ) 1, u x) = ∫ x in Icc (0 : ℝ) 1, u x
      exact setIntegral_congr_set Ioo_ae_eq_Icc
    calc
      ∫ x in Icc (0 : ℝ) 1, K x
          = ∫ p in ({p : ℝ × ℝ | p.2 < p.1} ∩ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)),
              u p.1 * u p.2 ∂(volume.prod volume) := hiter
      _ = (1 / 2 : ℝ) * (∫ x in Ioo (0 : ℝ) 1, u x) ^ 2 := by
        simpa using htri
      _ = (1 / 2 : ℝ) * A ^ 2 := by rw [hopen]
  calc
    A = ∫ x in Icc (0 : ℝ) 1, (1 : ℝ) + lambda * K x := hEqInt
    _ = 1 + lambda * (∫ x in Icc (0 : ℝ) 1, K x) := hExpand
    _ = 1 + lambda * ((1 / 2 : ℝ) * A ^ 2) := by rw [hKval]

/--
Show that if $\lambda > \frac{1}{2}$ there does not exist a real-valued function $u$ such that for all $x$ in the closed interval $0 \leq x \leq 1$, $u(x)=1+\lambda\int_x^1 u(y)u(y-x)\,dy$.
-/
theorem putnam_1967_a4
(lambda : ℝ)
(hlambda : lambda > 1 / 2)
: ¬∃ u : ℝ → ℝ, MeasureTheory.IntegrableOn u (Set.Icc 0 1) ∧ ∀ x ∈ Set.Icc 0 1, u x = 1 + lambda * (∫ y in Set.Ioo x 1, u y * u (y - x)) :=
by
  rintro ⟨u, hu, hEq⟩
  let A := ∫ x in Icc (0 : ℝ) 1, u x
  have hA : A = 1 + lambda * ((1 / 2 : ℝ) * A ^ 2) := by
    simpa [A] using putnam_1967_a4_integral_relation lambda u hu hEq
  have hquad : lambda * A ^ 2 = 2 * A - 2 := by
    nlinarith [hA]
  have hsq : (lambda * A - 1) ^ 2 = 1 - 2 * lambda := by
    nlinarith [hquad]
  have hnonneg : 0 ≤ (lambda * A - 1) ^ 2 := sq_nonneg _
  nlinarith
