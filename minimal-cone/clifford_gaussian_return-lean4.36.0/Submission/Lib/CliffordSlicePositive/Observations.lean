import Submission.Lib.CliffordSlice

/-! # Linear observations of continuous functions -/
open MeasureTheory Set
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordSlice

set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordSlicePositive

def continuousAmplitudes : Submodule ℝ Function2 where
  carrier := {F | Continuous F}
  zero_mem' := continuous_const
  add_mem' := fun {_ _} (h : Continuous _) (k : Continuous _) => h.add k
  smul_mem' := fun _ _ (h : Continuous _) => continuous_const.smul h

private theorem moment_int (r : ℝ) (F : continuousAmplitudes) :
    IntegrableOn (fun z => kernel r z * (Real.sqrt r * F.val (r,z))) (Ioo (0:ℝ) 1) := by
  have hc : Continuous F.val := F.property
  have ht : Continuous (fun z => kernel r z * (Real.sqrt r * F.val (r,z))) := by
    have hk : Continuous (kernel r) := by delta kernel; fun_prop
    exact hk.mul (continuous_const.mul (hc.comp (continuous_const.prodMk continuous_id)))
  exact ht.integrableOn_Icc.mono_set Ioo_subset_Icc_self

def observe (r : ℝ) : continuousAmplitudes →ₗ[ℝ] ℝ where
  toFun F := moment r (fun z => Real.sqrt r * F.val (r,z))
  map_add' F G := by
    delta moment
    rw [← integral_add (moment_int r F) (moment_int r G)]
    congr 1
    funext z
    change kernel r z * (Real.sqrt r * (F.val (r,z) + G.val (r,z))) = _
    ring
  map_smul' c F := by
    change moment r (fun z => Real.sqrt r * (c * F.val (r,z))) =
      c * moment r (fun z => Real.sqrt r * F.val (r,z))
    delta moment
    rw [← integral_const_mul]
    congr 1
    funext z
    ring

/-- Both moments on continuous amplitudes, extended linearly to all amplitudes. -/
theorem observations (a b : ℝ) :
    ∃ obs : Function2 →ₗ[ℝ] (Fin 2 → ℝ), ∀ F : Function2, Continuous F → obs F = 0 →
      moment a (fun z => Real.sqrt a * F (a,z)) = 0 ∧
      moment b (fun z => Real.sqrt b * F (b,z)) = 0 := by
  let map : continuousAmplitudes →ₗ[ℝ] (Fin 2 → ℝ) :=
    LinearMap.pi (fun i => observe (![a,b] i))
  obtain ⟨obs,h⟩ := map.exists_extend
  refine ⟨obs,?_⟩
  intro F hF hzero
  have hm : map ⟨F,hF⟩ = 0 := (LinearMap.congr_fun h ⟨F,hF⟩).symm.trans hzero
  exact ⟨congrFun hm 0,congrFun hm 1⟩

end Submission.Lib.CliffordSlicePositive
