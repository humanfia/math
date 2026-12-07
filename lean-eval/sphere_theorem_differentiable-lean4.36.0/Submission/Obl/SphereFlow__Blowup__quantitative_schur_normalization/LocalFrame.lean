import Submission.Obl.SphereFlow__quarter_pinched_pic2.Geometry
import Submission.Obl.constant_curvature_sphere.WeakMetric

/-!
# Local orthonormal frames

Globally smooth vector fields that are orthonormal on a neighbourhood of a given point.
They are produced by Gram–Schmidt: each step projects a smooth extension of the next
vector of an orthonormal basis, normalizes it near the point, and globalizes it with a
bump function.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization

open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

lemma fields_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Fields I M) (y : M) :
    (∑ i ∈ s, f i) y = ∑ i ∈ s, f i y := by
  have h := map_sum (ContMDiffSection.coeAddHom I E ∞ (TangentSpace I : M → Type _)) f s
  simp only [ContMDiffSection.coeAddHom_apply] at h
  rw [h, Finset.sum_apply]

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- A field of unit length at a point is, near that point, a positive multiple of a
smooth field of unit length. -/
lemma exists_local_normalization (Y : Fields I M) (x : M)
    (hunit : inner ℝ (Y x) (Y x) = 1) :
    ∃ Z : Fields I M, Z x = Y x ∧ (∀ᶠ y in 𝓝 x, inner ℝ (Z y) (Z y) = 1) ∧
      (∀ᶠ y in 𝓝 x, ∃ a : ℝ, Z y = a • Y y) := by
  let q : M → ℝ := fun y => inner ℝ (Y y) (Y y)
  have hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q := (pairing Y Y).contMDiff
  have hqx : q x = 1 := hunit
  let u : Set M := {y | 0 < q y}
  have hu : IsOpen u := isOpen_lt continuous_const hq.continuous
  have hxu : x ∈ u := by change 0 < q x; rw [hqx]; exact zero_lt_one
  let g : ℝ → ℝ := fun t => (Real.sqrt t)⁻¹
  let a : M → ℝ := g ∘ q
  have hg {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ ∞ g t :=
    (Real.contDiffAt_sqrt ht.ne').inv (Real.sqrt_pos.mpr ht).ne'
  have ha : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ a u := by
    intro y hy
    exact ((hg hy).contMDiffAt.comp y (hq y)).contMDiffWithinAt
  have hax : a x = 1 := by simp [a, g, hqx]
  have hloc : ContMDiffOn I I.tangent ∞ (fun y => TotalSpace.mk' E y (a y • Y y)) u :=
    ha.smul_section Y.contMDiff.contMDiffOn
  obtain ⟨Z, hZ, he⟩ :=
    Submission.Obl.constant_curvature_sphere.exists_contMDiff_section_eventuallyEq hu hxu hloc
  refine ⟨⟨Z, hZ⟩, ?_, ?_, ?_⟩
  · change Z x = Y x
    rw [he.self_of_nhds, hax, one_smul]
  · filter_upwards [he, hu.mem_nhds hxu] with y hy hyu
    change inner ℝ (Z y) (Z y) = 1
    rw [hy, real_inner_smul_left, real_inner_smul_right]
    change a y * (a y * q y) = 1
    have hqy : 0 < q y := hyu
    have hs : √(q y) ^ 2 = q y := Real.sq_sqrt hqy.le
    change (√(q y))⁻¹ * ((√(q y))⁻¹ * q y) = 1
    rw [← mul_assoc, ← sq, inv_pow, hs, inv_mul_cancel₀ hqy.ne']
  · filter_upwards [he] with y hy
    exact ⟨a y, hy⟩

/-- One Gram–Schmidt step near a point. -/
lemma exists_orthonormal_step {m : ℕ} (e : Fin m → Fields I M) (x : M)
    (he : ∀ᶠ y in 𝓝 x, ∀ i j, inner ℝ (e i y) (e j y) = if i = j then (1 : ℝ) else 0)
    (X : Fields I M) (hX : inner ℝ (X x) (X x) = 1)
    (hXe : ∀ i, inner ℝ (e i x) (X x) = 0) :
    ∃ Z : Fields I M, Z x = X x ∧
      ∀ᶠ y in 𝓝 x, inner ℝ (Z y) (Z y) = 1 ∧ ∀ i, inner ℝ (e i y) (Z y) = 0 := by
  classical
  let Y : Fields I M := X - ∑ i, fmul (pairing (e i) X) (e i)
  have hYy (y : M) : Y y = X y - ∑ i, inner ℝ (e i y) (X y) • e i y := by
    simp only [Y, ContMDiffSection.coe_sub, Pi.sub_apply, fields_sum_apply, fmul_apply,
      pairing_apply]
  have hYx : Y x = X x := by
    rw [hYy]
    simp [hXe]
  have hperp : ∀ᶠ y in 𝓝 x, ∀ j, inner ℝ (e j y) (Y y) = 0 := by
    filter_upwards [he] with y hy j
    rw [hYy, inner_sub_right, inner_sum]
    simp_rw [real_inner_smul_right, hy j]
    simp
  obtain ⟨Z, hZx, hZu, hZa⟩ := exists_local_normalization Y x (by rw [hYx]; exact hX)
  refine ⟨Z, hZx.trans hYx, ?_⟩
  filter_upwards [hZu, hZa, hperp] with y h1 h2 h3
  refine ⟨h1, fun i => ?_⟩
  obtain ⟨a, ha⟩ := h2
  rw [ha, real_inner_smul_right, h3 i, mul_zero]

/-- Smooth global vector fields forming an orthonormal frame on a neighbourhood of `x`. -/
theorem exists_local_orthonormal_frame (x : M) :
    ∃ e : Fin (Module.finrank ℝ E) → Fields I M,
      ∀ᶠ y in 𝓝 x, ∀ i j, inner ℝ (e i y) (e j y) = if i = j then (1 : ℝ) else 0 := by
  classical
  let n := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin n) ℝ (TangentSpace I x) :=
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr rfl)
  have hb (i j : Fin n) : inner ℝ (b i) (b j) = if i = j then (1 : ℝ) else 0 :=
    orthonormal_iff_ite.mp b.orthonormal i j
  choose X hX hXx using fun i =>
    Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (I := I) (b i)
  let XX : Fin n → Fields I M := fun i => ⟨X i, hX i⟩
  have key : ∀ m (hm : m ≤ n), ∃ e : Fin m → Fields I M,
      (∀ i, e i x = b (Fin.castLE hm i)) ∧
      ∀ᶠ y in 𝓝 x, ∀ i j, inner ℝ (e i y) (e j y) = if i = j then (1 : ℝ) else 0 := by
    intro m
    induction m with
    | zero =>
      intro hm
      exact ⟨Fin.elim0, fun i => i.elim0, Filter.Eventually.of_forall fun y i => i.elim0⟩
    | succ m ih =>
      intro hm
      obtain ⟨e, hex, he⟩ := ih (Nat.le_of_succ_le hm)
      let k : Fin n := ⟨m, hm⟩
      have hXk : XX k x = b k := hXx k
      obtain ⟨Z, hZx, hZ⟩ := exists_orthonormal_step e x he (XX k)
        (by rw [hXk, hb]; simp)
        (by
          intro i
          rw [hex i, hXk, hb]
          have hne : Fin.castLE (Nat.le_of_succ_le hm) i ≠ k := by
            intro h
            have h' := congrArg Fin.val h
            simp only [Fin.val_castLE, k] at h'
            exact absurd h' (Nat.ne_of_lt i.isLt)
          simp [hne])
      refine ⟨Fin.snoc (α := fun _ => Fields I M) e Z, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [Fin.snoc_last, hZx, hXk]
          congr 1
        · rw [Fin.snoc_castSucc, hex i]
          congr 1
      · filter_upwards [he, hZ] with y hy hz
        intro i j
        refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
        · simp only [Fin.snoc_last, ite_true]
          exact hz.1
        · rw [Fin.snoc_last, Fin.snoc_castSucc, real_inner_comm, hz.2 j,
            if_neg (Fin.castSucc_lt_last j).ne']
        · rw [Fin.snoc_last, Fin.snoc_castSucc, hz.2 i, if_neg (Fin.castSucc_lt_last i).ne]
        · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hy i j]
          simp only [Fin.castSucc_inj]
  obtain ⟨e, -, he⟩ := key n le_rfl
  exact ⟨e, he⟩

end Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization
