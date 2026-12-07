import Submission.Obl.Piccirillo__normalSectionOfZeroFraming.Logarithm
import Submission.Lib.SliceHandle

namespace Submission.Obl.Piccirillo__normalSectionOfZeroFraming

open LeanEval.KnotTheory Submission.Lib.KnotTrace Mathoverflow1973.SingularMayerVietoris
open Set Function Filter Topology
open scoped ContinuousMap

noncomputable section

/-- A nullhomotopy in the complement of the origin, with its initial map specified
in ambient coordinates. -/
def NullOffZero {X E : Type} [TopologicalSpace X] [TopologicalSpace E] [Zero E] (f : X → E) :=
  ∃ F : C(X, Punct E), (∀ x, (F x).val = f x) ∧ F.Nullhomotopic

theorem nullOffZero_const {X E : Type} [TopologicalSpace X] [TopologicalSpace E] [Zero E]
    {e : E} (he : e ≠ 0) : NullOffZero (fun _ : X => e) :=
  ⟨.const X ⟨e, he⟩, fun _ => rfl, ContinuousMap.nullhomotopic_of_constant _⟩

theorem NullOffZero.deform {X E : Type} [TopologicalSpace X] [TopologicalSpace E] [Zero E]
    {f g : X → E} (hg : NullOffZero g) (H : unitInterval × X → E) (hc : Continuous H)
    (hn : ∀ z, H z ≠ 0) (h0 : ∀ x, H (0,x) = f x) (h1 : ∀ x, H (1,x) = g x) : NullOffZero f := by
  obtain ⟨G, hG, y, hy⟩ := hg
  let K : C(unitInterval × X, Punct E) := ⟨fun z => ⟨H z, hn z⟩, hc.subtype_mk _⟩
  let F : C(X, Punct E) := K.comp ⟨fun x => (0,x), continuous_const.prodMk continuous_id⟩
  refine ⟨F, h0, y, ContinuousMap.Homotopic.trans ?_ hy⟩
  exact ⟨⟨K, fun _ => rfl, fun x => Subtype.ext ((h1 x).trans (hG x).symm)⟩⟩

theorem NullOffZero.comp {X Y E : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace E] [Zero E] {f : Y → E} (hf : NullOffZero f) (g : C(X,Y)) :
    NullOffZero (fun x => f (g x)) := by
  obtain ⟨F, hF, h⟩ := hf
  exact ⟨F.comp g, fun x => hF _, h.comp_left g⟩

theorem NullOffZero.map {X E F : Type} [TopologicalSpace X] [TopologicalSpace E] [Zero E]
    [TopologicalSpace F] [Zero F] {f : X → E} (hf : NullOffZero f)
    (g : E → F) (hc : Continuous g) (hn : ∀ x ≠ 0, g x ≠ 0) : NullOffZero (fun x => g (f x)) := by
  obtain ⟨K, hK, h⟩ := hf
  let G : C(Punct E, Punct F) := ⟨fun x => ⟨g x, hn _ x.2⟩,
    (hc.comp continuous_subtype_val).subtype_mk _⟩
  exact ⟨G.comp K, fun x => congrArg g (hK x), h.comp_right G⟩

def boundary : Set (Plane × Plane) :=
  {z | z.1 ∈ disk2 ∧ z.2 ∈ disk2 ∧ (z.1 ∈ circle1 ∨ z.2 ∈ circle1)}

theorem radius_norm (p : Plane) : radius p = ‖Complex.equivRealProdCLM.symm p‖ := by
  cases p with
  | mk x y =>
    change Real.sqrt (x^2 + y^2) = ‖(⟨x,y⟩ : ℂ)‖
    exact congrArg Real.sqrt (by simp [Complex.normSq_apply, pow_two] : x^2 + y^2 = Complex.normSq ⟨x,y⟩)

theorem radius_continuous : Continuous radius := by unfold radius; fun_prop

theorem radius_zero : radius 0 = 0 := by simp [radius_norm]

theorem radius_pos {p : Plane} (hp : p ≠ 0) : 0 < radius p := by simpa [radius_norm] using hp

theorem radius_nonneg (p : Plane) : 0 ≤ radius p := Real.sqrt_nonneg _

theorem radius_smul (t : ℝ) (p : Plane) : radius (t • p) = |t| * radius p := by
  simp [radius_norm, Real.norm_eq_abs]

theorem mem_circle (p : Plane) : p ∈ circle1 ↔ radius p = 1 := by
  change p.1^2+p.2^2 = 1 ↔ Real.sqrt (p.1^2+p.2^2) = 1
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) zero_le_one]
  norm_num

theorem mem_disk (p : Plane) : p ∈ disk2 ↔ radius p ≤ 1 := by
  change p.1^2+p.2^2 ≤ 1 ↔ Real.sqrt (p.1^2+p.2^2) ≤ 1
  rw [Real.sqrt_le_iff]
  norm_num

theorem circle_closed : IsClosed circle1 :=
  isClosed_eq (f := fun p : Plane => p.1^2 + p.2^2) (by fun_prop) continuous_const

theorem circle_disk : circle1 ⊆ disk2 := fun _ h => h.le

theorem circle_compact : IsCompact circle1 :=
  Lib.SliceHandle.disk2_compact.of_isClosed_subset circle_closed circle_disk

theorem circle_ne {u : Plane} (hu : u ∈ circle1) : u ≠ 0 :=
  fun h => by simp [h] at hu

theorem disk_scale {p : Plane} (hp : p ∈ disk2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t • p ∈ disk2 := by
  apply (mem_disk _).mpr
  rw [radius_smul, abs_of_nonneg ht.1]
  exact (mul_le_mul_of_nonneg_right ht.2 (radius_nonneg _)).trans (by simpa using (mem_disk _).mp hp)

theorem exists_cone (b : Plane → Plane) (hb : ContinuousOn b circle1) (hn : ∀ u ∈ circle1, b u ≠ 0) :
    ∃ f : C(Plane, Plane), EqOn f b circle1 ∧ ∀ x ≠ 0, f x ≠ 0 := by
  let u (p : Plane) := (radius p)⁻¹ • p
  have hu {p : Plane} (hp : p ≠ 0) : u p ∈ circle1 := by
    simp only [mem_circle, u, radius_smul, abs_of_pos (inv_pos.mpr (radius_pos hp)), inv_mul_cancel₀ (radius_pos hp).ne']
  let f (p : Plane) := radius p • b (u p)
  have h0 : f 0 = 0 := by simp [f, radius_zero]
  obtain ⟨C, hC⟩ := circle_compact.exists_bound_of_continuousOn hb
  have bound (p : Plane) : ‖f p‖ ≤ radius p * C := by
    rcases eq_or_ne p 0 with rfl | hp
    · simp [h0,radius_zero]
    · simp only [f, norm_smul, Real.norm_eq_abs, abs_of_nonneg (radius_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hC _ (hu hp)) (radius_nonneg _)
  have c : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hp : p = 0
    · subst p
      rw [ContinuousAt, h0]
      exact squeeze_zero_norm bound (by simpa [radius_zero] using (radius_continuous.continuousAt (x := 0)).tendsto.mul_const C)
    · have cu : ContinuousAt u p := (radius_continuous.continuousAt.inv₀ (radius_pos hp).ne').smul continuousAt_id
      exact radius_continuous.continuousAt.smul ((hb _ (hu hp)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨cu, (eventually_ne_nhds hp).mono fun _ h => hu h⟩))
  refine ⟨⟨f,c⟩, fun p hp => ?_, fun p hp => smul_ne_zero (radius_pos hp).ne' (hn _ (hu hp))⟩
  simp [f, u, (mem_circle p).mp hp]

private def heightRadius (z : ℝ × ℝ × Plane) := max (radius (z.1,z.2.1)) (radius z.2.2)

private theorem heightRadius_pos (z : Punct (ℝ × ℝ × Plane)) : 0 < heightRadius z := by
  rcases eq_or_ne (z.val.1,z.val.2.1) 0 with h | h
  · have hq : z.val.2.2 ≠ 0 := fun h' => z.property (Prod.ext (Prod.mk.inj h).1
        (Prod.ext (Prod.mk.inj h).2 h'))
    exact lt_max_of_lt_right (radius_pos hq)
  · exact lt_max_of_lt_left (radius_pos h)

private def toBoundary : C(Punct (ℝ × ℝ × Plane), boundary) := by
  let r (z : Punct (ℝ × ℝ × Plane)) := (heightRadius z.val)⁻¹
  have hr z : 0 < r z := inv_pos.mpr (heightRadius_pos z)
  have c : Continuous r := by
    dsimp [r,heightRadius]
    exact (((radius_continuous.comp (by fun_prop)).max (radius_continuous.comp (by fun_prop))).inv₀
      (fun z => (heightRadius_pos z).ne'))
  let p (z : Punct (ℝ × ℝ × Plane)) : Plane := (z.val.1,z.val.2.1)
  let q (z : Punct (ℝ × ℝ × Plane)) := z.val.2.2
  have eq (z) : r z * max (radius (p z)) (radius (q z)) = 1 := inv_mul_cancel₀ (heightRadius_pos z).ne'
  have mem (z) : (r z • p z, r z • q z) ∈ boundary := by
    change _ ∈ disk2 ∧ _ ∈ disk2 ∧ (_ ∈ circle1 ∨ _ ∈ circle1)
    simp only [mem_disk, mem_circle, radius_smul, abs_of_pos (hr z)]
    rw [← eq z]
    exact ⟨mul_le_mul_of_nonneg_left (le_max_left ..) (hr z).le,
      mul_le_mul_of_nonneg_left (le_max_right ..) (hr z).le,
      (le_total (radius (p z)) (radius (q z))).elim
        (fun h => Or.inr (by rw [max_eq_right h])) (fun h => Or.inl (by rw [max_eq_left h]))⟩
  exact ⟨fun z => ⟨(r z • p z, r z • q z), mem z⟩, ((c.smul (by dsimp [p]; fun_prop)).prodMk
    (c.smul (by dsimp [q]; fun_prop))).subtype_mk _⟩


/-- A nullhomotopy of the stabilized boundary field forces the unstabilized normal
coordinate to have a logarithm, and therefore to extend without vanishing. -/
theorem extend_from_bidisk {f : C(Plane,Plane)} (hf : ∀ x ≠ 0, f x ≠ 0)
    (h : NullOffZero (fun z : boundary => (z.val.1, f z.val.2))) :
    ∃ g : C(Plane,Plane), (∀ x, g x ≠ 0) ∧ EqOn g f circle1 := by
  let S := punctMap (suspend (suspend f)) (suspend_ne _ (suspend_ne _ hf))
  have h' := (h.comp toBoundary).map (fun z : Plane × Plane => (z.1.1,z.1.2,z.2)) (by fun_prop)
    (fun z hz e => hz (Prod.ext (Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).1)
      (Prod.mk.inj (Prod.mk.inj e).2).2))
  let r (z : Punct (ℝ × ℝ × Plane)) := (heightRadius z.val)⁻¹
  have cr : Continuous r := by
    apply Continuous.inv₀ _ (fun z => (heightRadius_pos z).ne')
    dsimp [heightRadius]
    exact (radius_continuous.comp (by fun_prop)).max (radius_continuous.comp (by fun_prop))
  let a (z : unitInterval × Punct (ℝ × ℝ × Plane)) := (1 - z.1.val) + z.1.val * r z.2
  have ha z : 0 < a z := by
    by_cases ht : z.1.val = 0
    · simp [a, ht]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr z.1.property.2)
        (mul_pos (lt_of_le_of_ne z.1.property.1 (Ne.symm ht)) (inv_pos.mpr (heightRadius_pos _)))
  let K (z : unitInterval × Punct (ℝ × ℝ × Plane)) : Punct (ℝ × ℝ × Plane) :=
    ⟨a z • z.2.val, smul_ne_zero (ha z).ne' z.2.property⟩
  have cK : Continuous K := ((show Continuous a by
    dsimp [a]; fun_prop).smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have hS : NullOffZero (fun z => (S z).val) := h'.deform (fun z => (S (K z)).val)
    (continuous_subtype_val.comp (S.continuous.comp cK)) (fun z => (S (K z)).property)
    (fun x => congrArg (fun v => (S v).val) (Subtype.ext (by simp [K,a])))
    (fun x => by simp [K, a, S, punctMap, suspend, toBoundary, r])
  obtain ⟨S', heq, hS'⟩ := hS
  have hEq : S' = S := ContinuousMap.ext (fun x => Subtype.ext (heq x))
  rw [hEq] at hS'
  have H : singularHomologyMap (punctMap f hf) 1 = 0 := homology_zero_of_suspension f hf 1 one_ne_zero (homology_zero_of_suspension
    (suspend f) (suspend_ne _ hf) 2 (by decide) (homologyMap_zero_of_null hS' (by decide)))
  let e := Complex.equivRealProdCLM
  let i : C(Circle, Punct Plane) := ⟨fun z => ⟨e (z : ℂ), (map_ne_zero_iff e e.injective).mpr z.coe_ne_zero⟩,
    (e.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let j : C(Punct Plane, Punct ℂ) := ⟨fun z => ⟨e.symm z.val, (map_ne_zero_iff _ e.symm.injective).mpr z.2⟩,
    (e.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let G := j.comp ((punctMap f hf).comp i)
  have hG : singularHomologyMap G 1 = 0 := by
    simp only [G, Mathoverflow1973.PeriodTorusHigherHomology.singularHomologyMap_comp, H,
      LinearMap.zero_comp, LinearMap.comp_zero]
  let _ : LocallyPathConnectedSpace Circle := (Circle.isCoveringMap_exp.isOpenMap.isQuotientMap Circle.isCoveringMap_exp.continuous Circle.exp_surjective).locallyPathConnectedSpace
  obtain ⟨L,hL⟩ := logarithm_of_homology_zero G hG
  have emb : IsClosedEmbedding (fun z : Circle => e (z : ℂ)) :=
    e.toHomeomorph.isClosedEmbedding.comp (Metric.isClosed_sphere.isClosedEmbedding_subtypeVal)
  obtain ⟨L',hL'⟩ := L.exists_extension' emb
  refine ⟨⟨fun p => e (L' p).exp, e.continuous.comp (Complex.continuous_exp.comp L'.continuous)⟩,
    fun p => (map_ne_zero_iff _ e.injective).mpr (Complex.exp_ne_zero _), fun p hp => ?_⟩
  have norm : ‖e.symm p‖ = 1 := by simpa [← radius_norm, e] using (mem_circle p).mp hp
  let z : Circle := ⟨e.symm p, by change e.symm p ∈ Metric.sphere (0 : ℂ) 1; simpa using norm⟩
  have eq : e (z : ℂ) = p := e.apply_symm_apply p
  have hl : L' p = L z := eq ▸ congrFun hL' z
  change e (L' p).exp = f p
  rw [hl, hL]
  exact (e.apply_symm_apply _).trans (congrArg f eq)

end
end Submission.Obl.Piccirillo__normalSectionOfZeroFraming
