import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskFrame
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.DiskStokes
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskNeighborhood

open Set Filter
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (diskGram)

/-- Extend a smooth vector-valued function while preserving its germ on a
closed subset of its open domain of regularity. -/
theorem exists_contDiff_vector_extension_near_closed
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ∞} {P : ℝ × ℝ → V} {K U : Set (ℝ × ℝ)}
    (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) (hP : ContDiffOn ℝ n P U) :
    ∃ P' : ℝ × ℝ → V, ContDiff ℝ n P' ∧ ∀ p ∈ K, P' =ᶠ[𝓝 p] P := by
  obtain ⟨V, hV, hKV, hVU⟩ := normal_exists_closure_subset hK hU hKU
  obtain ⟨W, hW, hKW, hWV⟩ := normal_exists_closure_subset hK hV hKV
  obtain ⟨χ, hχ, _, hχs, hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := n) hV isClosed_closure hWV
  refine ⟨fun p => χ p • P p, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p ∈ U
    · exact hχ.contDiffAt.smul (hP.contDiffAt (hU.mem_nhds hp))
    · have hpV : p ∈ (closure V)ᶜ := fun h => hp (hVU h)
      apply contDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0 : _))
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hpV] with q hq
      have hzero : χ q = 0 := by
        apply Function.notMem_support.mp
        rw [hχs]
        exact fun h => hq (subset_closure h)
      simp only [hzero, zero_smul]
  · intro p hp
    filter_upwards [hW.mem_nhds (hKW hp)] with q hq
    rw [(hχone q).mp (subset_closure hq), one_smul]

noncomputable def planarMetricPairing (A B C : ℝ) (v w : ℝ × ℝ) : ℝ :=
  A * v.1 * w.1 + B * (v.1 * w.2 + v.2 * w.1) + C * v.2 * w.2

/-- The outward unit normal in a positive planar metric, at radial vector p.
On the unit circle the positively oriented tangent is (-p.2,p.1). -/
noncomputable def planarOutwardNormal (A B C : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let den := Real.sqrt (A * C - B ^ 2) *
    Real.sqrt (A * p.2 ^ 2 - 2 * B * p.1 * p.2 + C * p.1 ^ 2)
  ((C * p.1 - B * p.2) / den, (A * p.2 - B * p.1) / den)

lemma planarTangent_norm_sq_pos {A B C : ℝ} (hA : 0 < A)
    (hdet : 0 < A * C - B ^ 2) {p : ℝ × ℝ} (hp : p ≠ 0) :
    0 < A * p.2 ^ 2 - 2 * B * p.1 * p.2 + C * p.1 ^ 2 := by
  have hcoords : -p.2 ≠ 0 ∨ p.1 ≠ 0 := by
    by_contra! h
    apply hp
    exact Prod.ext h.2 (neg_eq_zero.mp h.1)
  have h := positive_quadratic_of_principal_minors hA hdet hcoords
  convert h using 1 <;> ring

theorem contDiffOn_planarOutwardNormal {A B C : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U)
    (hC : ContDiffOn ℝ ∞ C U) (hAp : ∀ p ∈ U, 0 < A p)
    (hD : ∀ p ∈ U, 0 < A p * C p - B p ^ 2) (hp : ∀ p ∈ U, p ≠ 0) :
    ContDiffOn ℝ ∞ (fun p => planarOutwardNormal (A p) (B p) (C p) p) U := by
  have hQ : ContDiffOn ℝ ∞
      (fun p => A p * p.2 ^ 2 - 2 * B p * p.1 * p.2 + C p * p.1 ^ 2) U := by
    fun_prop
  have hQp (p) (hpU : p ∈ U) := planarTangent_norm_sq_pos (hAp p hpU)
    (hD p hpU) (hp p hpU)
  have hρ := ((hA.mul hC).sub (hB.pow 2)).sqrt (fun p hp => (hD p hp).ne')
  have hℓ := hQ.sqrt (fun p hp => (hQp p hp).ne')
  have hden := hρ.mul hℓ
  have hden0 (p) (hpU : p ∈ U) :
      Real.sqrt (A p * C p - B p ^ 2) *
        Real.sqrt (A p * p.2 ^ 2 - 2 * B p * p.1 * p.2 + C p * p.1 ^ 2) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr (hD p hpU)).ne' (Real.sqrt_pos.mpr (hQp p hpU)).ne'
  apply ContDiffOn.prodMk
  · exact ((hC.mul contDiffOn_fst).sub (hB.mul contDiffOn_snd)).div hden hden0
  · exact ((hA.mul contDiffOn_snd).sub (hB.mul contDiffOn_fst)).div hden hden0

theorem exists_planarOutwardNormal_field {A B C : ℝ × ℝ → ℝ}
    {K U : Set (ℝ × ℝ)} (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U)
    (hC : ContDiffOn ℝ ∞ C U) (hAp : ∀ p ∈ U, 0 < A p)
    (hD : ∀ p ∈ U, 0 < A p * C p - B p ^ 2) (hp : ∀ p ∈ U, p ≠ 0) :
    ∃ X : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ X ∧ ∀ p ∈ K,
      X =ᶠ[𝓝 p] (fun q => planarOutwardNormal (A q) (B q) (C q) q) :=
  exists_contDiff_vector_extension_near_closed hK hU hKU
    (contDiffOn_planarOutwardNormal hA hB hC hAp hD hp)

theorem planarOutwardNormal_facts {A B C : ℝ} (hA : 0 < A)
    (hdet : 0 < A * C - B ^ 2) {p : ℝ × ℝ} (hp : p ≠ 0) :
    let n := planarOutwardNormal A B C p
    planarMetricPairing A B C n (-p.2, p.1) = 0 ∧
    planarMetricPairing A B C n n = 1 ∧
    Real.sqrt (A * C - B ^ 2) * (n.1 * p.1 + n.2 * p.2) =
      Real.sqrt (A * p.2 ^ 2 - 2 * B * p.1 * p.2 + C * p.1 ^ 2) := by
  let Q := A * p.2 ^ 2 - 2 * B * p.1 * p.2 + C * p.1 ^ 2
  let D := A * C - B ^ 2
  let ρ := Real.sqrt D
  let ℓ := Real.sqrt Q
  have hcoords : -p.2 ≠ 0 ∨ p.1 ≠ 0 := by
    by_contra! h
    apply hp
    exact Prod.ext h.2 (neg_eq_zero.mp h.1)
  have hQ : 0 < Q := by
    have h := positive_quadratic_of_principal_minors hA hdet hcoords
    convert h using 1
    dsimp [Q]
    ring
  have hρ : 0 < ρ := Real.sqrt_pos.mpr hdet
  have hℓ : 0 < ℓ := Real.sqrt_pos.mpr hQ
  have hden : ρ * ℓ ≠ 0 := ne_of_gt (mul_pos hρ hℓ)
  have hρsq : ρ ^ 2 = D := Real.sq_sqrt hdet.le
  have hℓsq : ℓ ^ 2 = Q := Real.sq_sqrt hQ.le
  change planarMetricPairing A B C
      ((C * p.1 - B * p.2) / (ρ * ℓ), (A * p.2 - B * p.1) / (ρ * ℓ)) (-p.2, p.1) = 0 ∧
    planarMetricPairing A B C
      ((C * p.1 - B * p.2) / (ρ * ℓ), (A * p.2 - B * p.1) / (ρ * ℓ))
      ((C * p.1 - B * p.2) / (ρ * ℓ), (A * p.2 - B * p.1) / (ρ * ℓ)) = 1 ∧
    ρ * (((C * p.1 - B * p.2) / (ρ * ℓ)) * p.1 +
      ((A * p.2 - B * p.1) / (ρ * ℓ)) * p.2) = ℓ
  refine ⟨?_, ?_, ?_⟩
  · dsimp [planarMetricPairing]
    field_simp
    ring
  · have halg : A * (C * p.1 - B * p.2) ^ 2 +
        2 * B * (C * p.1 - B * p.2) * (A * p.2 - B * p.1) +
        C * (A * p.2 - B * p.1) ^ 2 = D * Q := by dsimp [D, Q]; ring
    dsimp [planarMetricPairing]
    calc
      _ = (A * (C * p.1 - B * p.2) ^ 2 +
        2 * B * (C * p.1 - B * p.2) * (A * p.2 - B * p.1) +
        C * (A * p.2 - B * p.1) ^ 2) / (ρ * ℓ) ^ 2 := by field_simp; ring
      _ = 1 := by
        rw [halg, mul_pow, hρsq, hℓsq]
        exact div_self (mul_ne_zero (ne_of_gt hdet) (ne_of_gt hQ))
  · have halg : (C * p.1 - B * p.2) * p.1 + (A * p.2 - B * p.1) * p.2 = Q := by
      dsimp [Q]
      ring
    calc
      _ = Q / ℓ := by rw [← halg]; field_simp
      _ = ℓ := by rw [← hℓsq]; field_simp

section Disk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

set_option backward.isDefEq.respectTransparency false in
theorem diskGram_eq_planarMetricPairing
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (F : ℝ × ℝ → M) (p v w : ℝ × ℝ) :
    diskGram g F p v w = planarMetricPairing
      (diskGram g F p (1, 0) (1, 0)) (diskGram g F p (1, 0) (0, 1))
      (diskGram g F p (0, 1) (0, 1)) v w := by
  let L : (ℝ × ℝ) →L[ℝ] TangentSpace I (F p) :=
    mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ)) I F p
  have hL (v : ℝ × ℝ) : L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
    have hv : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • (0, 1) := by ext <;> simp
    calc
      L v = L (v.1 • ((1, 0) : ℝ × ℝ) + v.2 • (0, 1)) := congrArg L hv
      _ = _ := by rw [L.map_add, L.map_smul, L.map_smul]
  change g.inner (F p) (L v) (L w) = _
  rw [hL v, hL w]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [g.symm (F p) (L (0, 1)) (L (1, 0))]
  change _ = planarMetricPairing (g.inner (F p) (L (1, 0)) (L (1, 0)))
    (g.inner (F p) (L (1, 0)) (L (0, 1)))
    (g.inner (F p) (L (0, 1)) (L (0, 1))) v w
  dsimp [planarMetricPairing]
  ring

variable [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [IsManifold I ∞ M]

/-- The disk's outward unit normal is the boundary value of a globally smooth
parameter vector field. Its metric norm and flux use the exact frozen Gram form. -/
theorem exists_disk_normal_field
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (hdim : Module.finrank ℝ E = 2) {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F) :
    ∃ X : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ X ∧ ∀ p : ℝ × ℝ,
      p.1 ^ 2 + p.2 ^ 2 = 1 →
      diskGram g F p (X p) (-p.2, p.1) = 0 ∧
      diskGram g F p (X p) (X p) = 1 ∧
      Real.sqrt (diskGram g F p (1, 0) (1, 0) * diskGram g F p (0, 1) (0, 1) -
        diskGram g F p (1, 0) (0, 1) ^ 2) * ((X p).1 * p.1 + (X p).2 * p.2) =
        Real.sqrt (diskGram g F p (-p.2, p.1) (-p.2, p.1)) := by
  let A := fun p => diskGram g F p (1, 0) (1, 0)
  let B := fun p => diskGram g F p (1, 0) (0, 1)
  let C := fun p => diskGram g F p (0, 1) (0, 1)
  obtain ⟨U, hU, hDU, hU2, _, hdU⟩ := (IsEmbeddedDisk.exists_regular_neighborhood (hF := hF)) g hg hdim
  let V := U \ {0}
  have hV : IsOpen V := hU.inter isClosed_singleton.isOpen_compl
  have hA : ContDiffOn ℝ ∞ A V :=
    (contMDiffOn_diskGram g hg hF (1, 0) (1, 0)).contDiffOn.mono
      (fun p hp => hU2 hp.1)
  have hB : ContDiffOn ℝ ∞ B V :=
    (contMDiffOn_diskGram g hg hF (1, 0) (0, 1)).contDiffOn.mono
      (fun p hp => hU2 hp.1)
  have hC : ContDiffOn ℝ ∞ C V :=
    (contMDiffOn_diskGram g hg hF (0, 1) (0, 1)).contDiffOn.mono
      (fun p hp => hU2 hp.1)
  have hAp (p) (hp : p ∈ V) : 0 < A p := by
    apply g.pos
    intro hz
    have hzero := hdU p hp.1 (hz.trans (map_zero _).symm)
    change ((1 : ℝ), (0 : ℝ)) = ((0 : ℝ), (0 : ℝ)) at hzero
    norm_num at hzero
  have hdet (p) (hp : p ∈ V) : 0 < A p * C p - B p ^ 2 :=
    gram_det_pos_of_injective g _ (hdU p hp.1)
  have hK : IsClosed {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have hKV : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} ⊆ V := by
    intro p hp
    refine ⟨hDU hp.le, ?_⟩
    intro hz
    have hz' : p = 0 := hz
    subst p
    norm_num at hp
  obtain ⟨X, hX, hXe⟩ := exists_planarOutwardNormal_field hK hV hKV hA hB hC
    hAp hdet (fun p hp => hp.2)
  refine ⟨X, hX, ?_⟩
  intro p hp
  have hpV := hKV hp
  have hn := planarOutwardNormal_facts (hAp p hpV) (hdet p hpV) hpV.2
  rw [(hXe p hp).self_of_nhds]
  refine ⟨?_, ?_, ?_⟩
  · rw [diskGram_eq_planarMetricPairing g F p _ (-p.2, p.1)]
    exact hn.1
  · rw [diskGram_eq_planarMetricPairing g F p _ _]
    exact hn.2.1
  · convert hn.2.2 using 1
    rw [diskGram_expand g F p (-p.2, p.1)]
    congr 1
    dsimp [A, B, C]
    ring

end Disk

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
