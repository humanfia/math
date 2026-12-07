import Submission.Obl.Surgery__sphericalTetrahedronSignedCount.Properness

/-!
# Almost-everywhere compact spherical fibers

Sphere measure assigns zero mass to the intersection with a proper linear
subspace, by its radial definition. Successively sampling three sphere
factors shows that their imaginary parts almost surely span three-space.
-/

namespace Submission.Obl.Surgery__sphericalTetrahedronSignedCount

open Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronDegree
open Set Filter Metric MeasureTheory Topology
open scoped Pointwise

noncomputable section

abbrev Sphere := sphere (0 : E) 1
abbrev sphereMeasure := (volume : Measure E).toSphere
abbrev targetMeasure (n : ℕ) := Measure.pi (fun _ : Fin n ↦ sphereMeasure)

theorem ae_avoid_submodule (S : Submodule ℝ E) (hS : S ≠ ⊤) :
    ∀ᵐ u : Sphere ∂sphereMeasure, (u : E) ∉ S := by
  rw [ae_iff]
  change sphereMeasure {u : Sphere | ¬¬ (u : E) ∈ S} = 0
  simp only [not_not]
  change (volume : Measure E).toSphere (Subtype.val ⁻¹' (S : Set E)) = 0
  rw [Measure.toSphere_apply' volume (S.isClosed_of_finiteDimensional.measurableSet.preimage measurable_subtype_coe)]
  have hsub : Ioo (0 : ℝ) 1 • ((↑) '' {u : Sphere | (u : E) ∈ S}) ⊆ (S : Set E) := by
    rintro _ ⟨r, _, _, ⟨u, hu, rfl⟩, rfl⟩
    exact S.smul_mem r hu
  exact mul_eq_zero.mpr (.inr (measure_mono_null hsub (Measure.addHaar_submodule volume S hS)))

theorem ae_coordForm (L : E →ₗ[ℝ] ℝ) {x : E} (hx : L x ≠ 0) :
    ∀ᵐ u : Sphere ∂sphereMeasure, L u.val ≠ 0 := by
  apply ae_avoid_submodule L.ker
  intro htop
  exact hx (LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top : x ∈ L.ker))

private theorem ae_sphere_ne (x : Sphere) : ∀ᵐ u ∂sphereMeasure, u ≠ x := by
  let S := Submodule.span ℝ {x.val}
  have hS : S ≠ ⊤ := by
    intro h
    have hdim : Module.finrank ℝ S ≤ 1 := by
      simpa [S] using (finrank_span_le_card (R := ℝ) ({x.val} : Set E))
    rw [h, finrank_top] at hdim
    norm_num at hdim
  filter_upwards [ae_avoid_submodule S hS] with u hu h
  exact hu (h ▸ Submodule.subset_span (Set.mem_singleton _))

theorem ae_insert {n : ℕ} (i : Fin (n+1)) {P : (Fin (n+1) → Sphere) → Prop}
    (hP : MeasurableSet {y | P y})
    (h : ∀ᵐ x ∂sphereMeasure, ∀ᵐ y ∂targetMeasure n, P (i.insertNth x y)) :
    ∀ᵐ z ∂targetMeasure (n+1), P z := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ Sphere) i
  have hm := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ sphereMeasure) i
  have hprod : ∀ᵐ z ∂sphereMeasure.prod (targetMeasure n), P (e.symm z) :=
    (Measure.ae_prod_iff_ae_ae (hP.preimage e.symm.measurable)).mpr h
  simpa only [e, MeasurableEquiv.symm_apply_apply] using hm.quasiMeasurePreserving.tendsto_ae.eventually hprod

private theorem ae_cons {n : ℕ} {P : (Fin (n+1) → Sphere) → Prop}
    (hP : MeasurableSet {y | P y})
    (h : ∀ᵐ x ∂sphereMeasure, ∀ᵐ y ∂targetMeasure n, P (Fin.cons x y)) :
    ∀ᵐ z ∂targetMeasure (n+1), P z := by
  apply ae_insert 0 hP
  simpa [Fin.insertNth_zero'] using h

theorem ae_injective_tuple : ∀ᵐ y ∂targetMeasure 6, Function.Injective (fun i ↦ (y i).val) := by
  have hpair (i j : Fin 6) (hij : i ≠ j) : ∀ᵐ y ∂targetMeasure 6, y i ≠ y j := by
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij.symm
    apply ae_insert i (isOpen_ne_fun (continuous_apply i) (continuous_apply (i.succAbove k))).measurableSet
    apply Eventually.of_forall
    intro u
    filter_upwards [(Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 5 ↦ sphereMeasure) (i := k)).eventually
      (ae_sphere_ne u)] with y hy
    simpa only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using Ne.symm hy
  filter_upwards [eventually_all.mpr (fun i ↦ eventually_all.mpr (fun j ↦
    show ∀ᵐ y ∂targetMeasure 6, i ≠ j → y i ≠ y j from
      if h : i ≠ j then (hpair i j h).mono (fun _ hh _ ↦ hh) else .of_forall (by simp [h])))] with y hy
  exact fun i j h ↦ by by_contra hn; exact hy i j hn (Subtype.ext h)

private def coord (i : Fin 4) : E →ₗ[ℝ] ℝ :=
  (EuclideanSpace.proj i).toLinearMap

private def minor (u v : E) : ℝ := u 1 * v 2 - u 2 * v 1

private theorem ae_minor {u : E} (hu : u 1 ≠ 0) :
    ∀ᵐ v : Sphere ∂sphereMeasure, minor u v.val ≠ 0 := by
  let L := u 1 • coord 2 - u 2 • coord 1
  apply ae_coordForm L (x := WithLp.toLp 2 ![0,0,1,0])
  simpa [L, coord] using hu

private theorem ae_triangle {u v : E} (h : minor u v ≠ 0) :
    ∀ᵐ w : Sphere ∂sphereMeasure, triangleDet u v w.val ≠ 0 := by
  let L := minor u v • coord 3 + (u 3 * v 1 - u 1 * v 3) • coord 2 +
    (u 2 * v 3 - u 3 * v 2) • coord 1
  apply ae_coordForm L (x := WithLp.toLp 2 ![0,0,0,1])
  simpa [L, coord] using h

private theorem continuous_entry {n : ℕ} (i : Fin n) :
    Continuous (fun y : Fin n → Sphere ↦ (y i).val) :=
  continuous_subtype_val.comp (continuous_apply i)

set_option maxHeartbeats 400000 in
theorem ae_triangleDet_ne_zero :
    ∀ᵐ y ∂targetMeasure 6, triangleDet (y 0).val (y 1).val (y 3).val ≠ 0 := by
  apply ae_cons (n := 5) (P := fun y ↦ triangleDet (y 0).val (y 1).val (y 3).val ≠ 0)
  · exact (isOpen_ne_fun (continuous_triangleDet (continuous_entry (0 : Fin 6))
      (continuous_entry 1) (continuous_entry 3))
      continuous_const).measurableSet
  filter_upwards [ae_coordForm (coord 1) (x := WithLp.toLp 2 ![0,1,0,0]) (by norm_num [coord])]
    with u hu
  simp only [show (3 : Fin 6) = (2 : Fin 5).succ from rfl,
    show (1 : Fin 6) = (0 : Fin 5).succ from rfl, Fin.cons_zero, Fin.cons_succ]
  apply ae_cons (n := 4) (P := fun y ↦ triangleDet u.val (y 0).val (y 2).val ≠ 0)
  · exact (isOpen_ne_fun (continuous_triangleDet continuous_const
      (continuous_entry (0 : Fin 5)) (continuous_entry 2))
      continuous_const).measurableSet
  filter_upwards [ae_minor (u := u.val) hu] with v hv
  simp only [show (2 : Fin 5) = (1 : Fin 4).succ from rfl, Fin.cons_zero, Fin.cons_succ]
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 4 ↦ sphereMeasure) (i := 1)).eventually
    (p := fun w : Sphere ↦ triangleDet u.val v.val w.val ≠ 0) (ae_triangle (u := u.val) (v := v.val) hv)

theorem ae_nonexceptional : ∀ᵐ y ∂targetMeasure 6, (fun e ↦ (y e).val) ∉ exceptional := by
  filter_upwards [ae_injective_tuple,ae_triangleDet_ne_zero] with y hinj hm
  exact fun h ↦ h.elim (fun ht ↦ hm ht.1) (fun hh ↦ hh hinj)

/-- For almost every target in exactly the measure of the frozen count,
the entire fiber over the open configuration domain is compact. -/
theorem ae_isCompact_fiber {p : SmoothLoop} (G : DirectionMap p) :
    ∀ᵐ y ∂targetMeasure 6, IsCompact {z ∈ configurationInterior | ∀ e, edgeMap G e z = (y e).val} := by
  filter_upwards [ae_nonexceptional] with y hy
  simpa only [Set.mem_singleton_iff, funext_iff] using
    isCompact_preimage G (isCompact_singleton (x := fun e ↦ (y e).val)) (by simpa using hy)

end

end Submission.Obl.Surgery__sphericalTetrahedronSignedCount
