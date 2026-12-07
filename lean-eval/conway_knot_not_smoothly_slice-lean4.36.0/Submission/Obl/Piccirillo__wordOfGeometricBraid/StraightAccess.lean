-- Adapted from LOT o011/x0019, StraightAccess.lean at 7e56a20 (x0085).
import Submission.Obl.Piccirillo__wordOfGeometricBraid.BraidOrdering
import Submission.Obl.Piccirillo__wordOfGeometricBraid.PointConfigurations
import Submission.Obl.Piccirillo__wordOfGeometricBraid.PathComparison

namespace Submission.Obl.Piccirillo__wordOfGeometricBraid

open Function Set Complex
open Submission.Lib.DiskMeridians (Conf standardConf standardPoint)
open scoped Topology unitInterval

theorem sorted_admissible {n : ℕ} (v : Fin n → ℂ) (hv : Injective v) :
    ∃ e : Equiv.Perm (Fin n), Admissible (v ∘ e) := by
  classical
  let e := Tuple.sort (fun i => (v i).re)
  refine ⟨e,fun i j lt he => lt_of_le_of_ne (Tuple.monotone_sort (fun i => (v i).re) lt.le) ?_⟩
  exact fun eq => lt.ne (e.injective (hv (Complex.ext eq he)))

theorem isOpen_admissible {n : ℕ} {Y : Type*} [TopologicalSpace Y] (u : Y → Fin n → ℂ)
    (hu : ∀ i, Continuous (fun y => u y i)) : IsOpen {y | Admissible (u y)} := by
  let U (i j : Fin n) := {y : Y | i < j → (u y i).im = (u y j).im → (u y i).re < (u y j).re}
  have each (i j) : IsOpen (U i j) := by
    by_cases hij : i < j
    · have eq : U i j = {y | (u y i).im ≠ (u y j).im} ∪ {y | (u y i).re < (u y j).re} := by
        ext y; simp [U,hij,or_iff_not_imp_left]
      rw [eq]
      exact (isOpen_ne_fun (continuous_im.comp (hu i)) (continuous_im.comp (hu j))).union
        (isOpen_lt (continuous_re.comp (hu i)) (continuous_re.comp (hu j)))
    · simp [U,hij]
  have eq : {y | Admissible (u y)} = ⋂ i, ⋂ j, U i j := by ext; simp [U,Admissible]
  rw [eq]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite (each i)

theorem access_neighborhood {n : ℕ} (K : Conf n) :
    ∃ U : Set (Conf n), K ∈ U ∧ IsOpen U ∧ ∃ s : U → Fin n → ℂ,
      (∀ i, Continuous (fun x => s x i)) ∧
      ∀ x, Admissible (s x) ∧ range (s x) = (x.val.val : Set ℂ) := by
  obtain ⟨V,_,hK,ho,_,_,v,_,cont⟩ := configuration_chart K
  let k : V := ⟨K,hK⟩
  obtain ⟨e,he⟩ := sorted_admissible (fun i => (v k i).val) (Subtype.val_injective.comp (v k).injective)
  let u (x : V) (i : Fin n) := (v x (e i)).val
  let S := {x : V | Admissible (u x)}
  have os : IsOpen S := isOpen_admissible u (fun i => cont (e i))
  let W := Subtype.val '' S
  have incl : W ⊆ V := image_subset_iff.mpr (fun x _ => x.property)
  let lift (x : W) : V := ⟨x.val,incl x.property⟩
  have cl : Continuous lift := continuous_subtype_val.subtype_mk _
  refine ⟨W,⟨k,he,rfl⟩,ho.isOpenMap_subtype_val S os,u ∘ lift,fun i => (cont (e i)).comp cl,?_⟩
  intro x
  obtain ⟨y,hy,ey⟩ := x.property
  have eq : lift x = y := Subtype.ext ey.symm
  refine ⟨?_,?_⟩
  · change Admissible (u (lift x)); rw [eq]; exact hy
  change range ((Subtype.val ∘ (v (lift x))) ∘ e) = _
  rw [e.surjective.range_comp,(v (lift x)).surjective.range_comp,Subtype.range_coe]

theorem continuous_complexMk {Y : Type*} [TopologicalSpace Y] {a b : Y → ℝ}
    (ha : Continuous a) (hb : Continuous b) : Continuous (fun x => (⟨a x,b x⟩ : ℂ)) :=
  equivRealProdCLM.symm.continuous.comp (ha.prodMk hb)

/-- Linear motion from the standard real row to a listed configuration. -/
noncomputable def atTime {n : ℕ} (u : Fin n → ℂ) (t : I) (i : Fin n) : ℂ :=
  ⟨(1-(t:ℝ))*(i.val+1)+(t:ℝ)*(u i).re, (t:ℝ)*(u i).im⟩

theorem atTime_zero {n : ℕ} (u : Fin n → ℂ) (i : Fin n) : atTime u 0 i = standardPoint i := by
  apply Complex.ext <;> simp [atTime,standardPoint]

theorem atTime_one {n : ℕ} (u : Fin n → ℂ) (i : Fin n) : atTime u 1 i = u i := by
  apply Complex.ext <;> simp [atTime]

theorem atTime_injective {n : ℕ} {u : Fin n → ℂ} (hu : Admissible u) (t : I) : Injective (atTime u t) := by
  have imp {i j : Fin n} (hij : i < j) : atTime u t i ≠ atTime u t j := by
    intro eq
    obtain h0|ht := eq_or_lt_of_le t.property.1
    · have h : t = 0 := Subtype.ext h0.symm
      have hr := congrArg Complex.re eq
      simp [h,atTime] at hr
      exact hij.ne (Fin.ext (by exact_mod_cast hr))
    have im : (u i).im = (u j).im := mul_left_cancel₀ (ne_of_gt ht) (congrArg Complex.im eq)
    have re := hu i j hij im
    have hr := congrArg Complex.re eq
    change (1-(t:ℝ))*(i.val+1)+t*(u i).re = (1-(t:ℝ))*(j.val+1)+t*(u j).re at hr
    have h₁ : (i.val:ℝ)+1 ≤ (j.val:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right (Nat.le_of_lt hij) 1
    exact (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr t.property.2))
      (mul_lt_mul_of_pos_left re ht)).ne hr
  intro i j e
  exact le_antisymm (le_of_not_gt (fun h => imp h e.symm)) (le_of_not_gt (fun h => imp h e))

noncomputable def access {n : ℕ} {K : Conf n} (u : Fin n → ℂ) (hu : Admissible u)
    (points : range u = (K.val : Set ℂ)) : Path (standardConf n) K where
  toFun t := confOf _ (atTime_injective hu t)
  continuous_toFun := continuous_confOf _ (fun i => by unfold atTime; apply continuous_complexMk <;> fun_prop)
  source' := conf_ext (by change range (atTime u 0) = range standardPoint; simp only [funext (atTime_zero u)])
  target' := conf_ext (by change range (atTime u 1) = _; simpa only [funext (atTime_one u)] using points)

/-- A continuously listed family of admissible rays fills the square whose
right edge is the given path of configurations. -/
theorem access_along {n : ℕ} {K L : Conf n} (γ : Path K L) (u : I → Fin n → ℂ)
    (c : ∀ i, Continuous (fun s => u s i)) (adm : ∀ s, Admissible (u s))
    (points : ∀ s, range (u s) = ((γ s).val : Set ℂ))
    {a b : Fin n → ℂ} (a0 : u 0 = a) (a1 : u 1 = b) (ha : Admissible a) (hb : Admissible b)
    (pa : range a = (K.val : Set ℂ)) (pb : range b = (L.val : Set ℂ)) :
    (Path.Homotopic.Quotient.mk (access a ha pa)).trans (.mk γ) = .mk (access b hb pb) := by
  let H : C(I × I,Conf n) := ⟨fun z => confOf _ (atTime_injective (adm z.1) z.2),
    continuous_confOf _ (fun i => by unfold atTime; apply continuous_complexMk <;> fun_prop (disch := assumption))⟩
  have h := square_sides (access a ha pa) (access b hb pb) (Path.refl (standardConf n)) γ H
    (fun t => by apply conf_ext; change range (atTime (u 0) t) = _; rw [a0]; rfl)
    (fun t => by apply conf_ext; change range (atTime (u 1) t) = _; rw [a1]; rfl)
    (fun t => conf_ext (by change range (atTime (u t) 0) = range standardPoint; rw [funext (atTime_zero _)]))
    (fun t => conf_ext (by change range (atTime (u t) 1) = _; rw [funext (atTime_one _),points]))
  simpa using h

end Submission.Obl.Piccirillo__wordOfGeometricBraid
