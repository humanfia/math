import Mathlib
import ChallengeDeps
import Submission.Lib.KnotTrace
import Submission.Lib.Bidisk
import Submission.Lib.SliceHandle

namespace Submission.Obl.Piccirillo__linearizeBidiskDifference

open Set Function Filter Topology LeanEval.KnotTheory Submission.Lib.KnotTrace
open Submission.Lib.Bidisk
open scoped ContinuousMap
noncomputable section

abbrev Punct (E : Type) [Zero E] := {x : E // x ≠ 0}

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

theorem mem_faces {z : Plane × Plane} :
    z ∈ (circle1 ×ˢ disk2) ∪ (disk2 ×ˢ circle1) ↔ z ∈ boundary := by
  constructor
  · rintro (h|h)
    · exact ⟨circle_disk h.1, h.2, Or.inl h.1⟩
    · exact ⟨h.1, circle_disk h.2, Or.inr h.2⟩
  · rintro ⟨hp,hq,h|h⟩
    · exact Or.inl ⟨h,hq⟩
    · exact Or.inr ⟨hp,h⟩

theorem null_of_filling {E : Type} [TopologicalSpace E] [Zero E] {f : Plane × Plane → E}
    (h : HasNonzeroFilling f) : NullOffZero (fun z : boundary => f z.val) := by
  obtain ⟨F, cF, nF, bd⟩ := h
  have center : (0 : Plane × Plane) ∈ disk2 ×ˢ disk2 := by norm_num [disk2]
  let P (z : unitInterval × boundary) := (1-z.1.val) • z.2.val
  have hP (z : unitInterval × boundary) : P z ∈ disk2 ×ˢ disk2 :=
    ⟨disk_scale z.2.2.1 ⟨by linarith [z.1.2.2], by linarith [z.1.2.1]⟩,
     disk_scale z.2.2.2.1 ⟨by linarith [z.1.2.2], by linarith [z.1.2.1]⟩⟩
  apply (nullOffZero_const (nF 0 center)).deform (fun z => F (P z))
    (cF.comp_continuous (by dsimp [P]; fun_prop) hP) (fun z => nF _ (hP z))
  · intro x
    simpa [P] using bd (mem_faces.mpr x.2)
  · intro x
    simp [P]

private def size (z : Plane × Plane) := max (radius z.1) (radius z.2)

private theorem size_boundary (z : Plane × Plane) : z ∈ boundary ↔ size z = 1 := by
  change z.1 ∈ disk2 ∧ z.2 ∈ disk2 ∧ (z.1 ∈ circle1 ∨ z.2 ∈ circle1) ↔ _
  simp only [mem_disk, mem_circle, size]
  constructor
  · rintro ⟨h,k,h'|h'⟩
    · simp [h',k]
    · simp [h',h]
  · intro h
    exact ⟨h ▸ le_max_left .., h ▸ le_max_right ..,
      (le_total (radius z.1) (radius z.2)).elim (fun e => Or.inr ((max_eq_right e).symm.trans h))
        (fun e => Or.inl ((max_eq_left e).symm.trans h))⟩

private theorem boundary_closed : IsClosed boundary := by
  have h : boundary = (size ⁻¹' {1}) := Set.ext size_boundary
  exact h ▸ isClosed_singleton.preimage ((radius_continuous.comp continuous_fst).max
    (radius_continuous.comp continuous_snd))

/-- Thicken the cone on the boundary nullhomotopy by a constant central bidisk. -/
theorem filling_of_null {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : Plane × Plane → E} (h : NullOffZero (fun z : boundary => f z.val)) :
    HasNonzeroFilling f := by
  obtain ⟨F, hF, y, ⟨H⟩⟩ := h
  let K : C(unitInterval × boundary, E) := ⟨fun z => (H z).val,
    continuous_subtype_val.comp H.continuous⟩
  have emb : IsClosedEmbedding (fun z : unitInterval × boundary => (z.1,z.2.val)) :=
    IsClosedEmbedding.id.prodMap boundary_closed.isClosedEmbedding_subtypeVal
  obtain ⟨L,hL⟩ := K.exists_extension' emb
  have side (t : unitInterval) (z) (hz : z ∈ boundary) : L (t,z) = (H (t,⟨z,hz⟩)).val :=
    congrFun hL (t,⟨z,hz⟩)
  let time (z : Plane × Plane) := projIcc (0 : ℝ) 1 zero_le_one (2-2*size z)
  let q (z : Plane × Plane) := (max (1/2 : ℝ) (size z))⁻¹ • z
  let g (z : Plane × Plane) := L (time z,q z) - L (1,q z) + y.val
  have cs : Continuous size := (radius_continuous.comp continuous_fst).max (radius_continuous.comp continuous_snd)
  have cq : Continuous q := (continuous_const.max cs).inv₀
    (fun z => ne_of_gt (lt_max_of_lt_left (by norm_num : (0 : ℝ) < 1/2))) |>.smul continuous_id
  have ct : Continuous time := continuous_projIcc.comp (continuous_const.sub (continuous_const.mul cs))
  refine ⟨g, ((L.continuous.comp (ct.prodMk cq)).sub
    (L.continuous.comp (continuous_const.prodMk cq))).add continuous_const |>.continuousOn, ?_, ?_⟩
  · intro z _
    by_cases hz : size z ≤ 1/2
    · have ht : time z = 1 := Subtype.ext (by
        change max 0 (min 1 (2 - 2*size z)) = 1
        rw [min_eq_left (by linarith), max_eq_right zero_le_one])
      simpa [g,ht] using y.property
    · have hs : 0 < size z := by linarith [lt_of_not_ge hz]
      have hq : q z ∈ boundary := (size_boundary _).mpr (by
        change max (radius (_ • z.1)) (radius (_ • z.2)) = 1
        rw [max_eq_right (le_of_not_ge hz), radius_smul, radius_smul, abs_of_pos (inv_pos.mpr hs),
          ← mul_max_of_nonneg _ _ (inv_pos.mpr hs).le]
        exact inv_mul_cancel₀ hs.ne')
      have h1 : L (1, q z) = y.val := (side 1 _ hq).trans (congrArg Subtype.val (H.map_one_left _))
      simpa [g, h1, side (time z) _ hq] using (H (time z, ⟨q z,hq⟩)).property
  · intro z hz
    have hb := mem_faces.mp hz
    have hs := (size_boundary _).mp hb
    have ht : time z = 0 := Subtype.ext (by norm_num [time,hs,projIcc])
    have hq : q z = z := by norm_num [q,hs]
    change L (time z,q z) - L (1,q z) + y.val = f z
    rw [ht,hq,(side 0 z hb).trans (congrArg Subtype.val (H.map_zero_left _)),(side 1 z hb).trans (congrArg Subtype.val (H.map_one_left _))]
    exact (sub_add_cancel _ _).trans (hF ⟨z,hb⟩)


end
end Submission.Obl.Piccirillo__linearizeBidiskDifference
