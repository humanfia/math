import Submission.Obl.Weinstein__contactTangentFraming.Volume

namespace Submission.Obl.Weinstein__contactTangentFraming

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ReebFlow
open Set Bundle Function Filter Module
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M]
  {a : OneForm I (M := M)} {da : TwoForm I (M := M)}

/-- Normalize a smooth transversal to a nowhere-zero one-form. -/
theorem exists_transversal [SigmaCompactSpace M] (ha : ∀ x, a x ≠ 0) :
    ∃ T : SmoothVectorField I (M := M), ∀ x, a x (T x) = 1 := by
  have hpos : ∃ S : SmoothVectorField I (M := M), ∀ x, 0 < a x (S x) := by
    apply exists_contMDiffSection_forall_mem_convex_of_local I (TangentSpace I)
      (fun x => {v | 0 < a x v}) (fun x => convex_halfSpace_gt (a x).toLinearMap.isLinear 0)
    intro x
    obtain ⟨w, hw⟩ : ∃ w, a x w ≠ 0 := by
      by_contra! hall
      exact ha x (ContinuousLinearMap.ext hall)
    obtain ⟨s, hs⟩ := exists_smoothVectorField_apply_eq ((a x w) • w)
    have hx : 0 < a x (s x) := by simpa [hs] using mul_self_pos.mpr hw
    exact ⟨_, (isOpen_lt continuous_const (contMDiff_oneForm_apply a s).continuous).mem_nhds hx,
      s, s.contMDiff.contMDiffOn, fun _ hy => hy⟩
  obtain ⟨s, hs⟩ := hpos
  refine ⟨⟨fun x => (a x (s x))⁻¹ • s x,
    ((contMDiff_oneForm_apply a s).inv₀ (fun x => (hs x).ne')).smul_section s.contMDiff⟩, ?_⟩
  intro x
  change a x ((a x (s x))⁻¹ • s x) = 1
  simp [(hs x).ne']

/-- A fixed Euclidean space into which the tangent fibers embed, and in which smooth local
sections have smooth images. This supplies a common metric for normalizing contact-plane bases. -/
theorem exists_euclidean_tangent_injection [CompactSpace M] :
    ∃ (n : ℕ) (D : ∀ x : M, TangentSpace I x →L[ℝ] EuclideanSpace ℝ (Fin n)),
      (∀ x, Injective (D x)) ∧ ∀ {s : Set M} {X : (x : M) → TangentSpace I x},
        ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)) s →
          ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (fun x => D x (X x)) s := by
  obtain ⟨n, f, hf, -, hinj⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  refine ⟨n, mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f, hinj, ?_⟩
  intro s X hX
  exact (contMDiff_snd_tangentBundle_modelSpace _ _).comp_contMDiffOn
    ((hf.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn hX)

private def projectHorizontal (a : OneForm I (M := M)) (T W : SmoothVectorField I (M := M)) :
    SmoothVectorField I (M := M) :=
  ⟨fun y => W y - a y (W y) • T y,
    W.contMDiff.sub_section ((contMDiff_oneForm_apply a W).smul_section T.contMDiff)⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem projectHorizontal_mem {T W : SmoothVectorField I (M := M)}
    (hT : ∀ x, a x (T x) = 1) (x : M) : a x (projectHorizontal a T W x) = 0 := by
  change a x (W x - a x (W x) • T x) = 0
  simp [hT]

/-- At each point there are global smooth horizontal fields whose ordered pair has positive
exterior-derivative area on an open neighborhood. -/
theorem exists_local_horizontal_pair (h : IsContactForm3 I a da)
    (T : SmoothVectorField I (M := M)) (hT : ∀ x, a x (T x) = 1) (x : M) :
    ∃ X Y : SmoothVectorField I (M := M), (∀ y, a y (X y) = 0) ∧
      (∀ y, a y (Y y) = 0) ∧ 0 < da x (X x) (Y x) := by
  obtain ⟨u, v, hu, hv, huv⟩ := (h.2 x).2
  obtain ⟨S, hS⟩ := exists_smoothVectorField_apply_eq (da x u v • u)
  obtain ⟨W, hW⟩ := exists_smoothVectorField_apply_eq v
  refine ⟨projectHorizontal a T S, projectHorizontal a T W, projectHorizontal_mem hT,
    projectHorizontal_mem hT, ?_⟩
  change 0 < da x (S x - a x (S x) • T x) (W x - a x (W x) • T x)
  simpa [hS, hW, hu, hv] using mul_self_pos.mpr huv

section Normalize

variable {n : ℕ} {D : ∀ x : M, TangentSpace I x →L[ℝ] EuclideanSpace ℝ (Fin n)}

private def unitField (D : ∀ x : M, TangentSpace I x →L[ℝ] EuclideanSpace ℝ (Fin n))
    (X : (x : M) → TangentSpace I x) (x : M) :=
  ‖D x (X x)‖⁻¹ • X x

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private theorem norm_unitField {X : (x : M) → TangentSpace I x} {x : M}
    (h : D x (X x) ≠ 0) : ‖D x (unitField D X x)‖ = 1 := by
  simp [unitField, norm_smul, norm_ne_zero_iff.mpr h]

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem contMDiffOn_unitField {X : (x : M) → TangentSpace I x} {s : Set M}
    (hX : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)) s)
    (hD : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (fun x => D x (X x)) s)
    (hn : ∀ x ∈ s, D x (X x) ≠ 0) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, unitField D X x⟩ : TangentBundle I M)) s := by
  have hN : ContMDiffOn I 𝓘(ℝ) ∞ (fun x => ‖D x (X x)‖) s := fun x hx =>
    (contDiffAt_norm ℝ (hn x hx)).contMDiffAt.comp_contMDiffWithinAt x (hD x hx)
  exact (hN.inv₀ (fun x hx => norm_ne_zero_iff.mpr (hn x hx))).smul_section hX

/-- Normalize a positive contact-plane pair using the same Euclidean tangent injection in
every chart. The resulting horizontal vectors have unit length and positive orientation. -/
theorem orthonormalize_horizontal_pair (h : IsExteriorDerivative I a da)
    (D : ∀ x : M, TangentSpace I x →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hinj : ∀ x, Injective (D x))
    (hD : ∀ {s : Set M} {X : (x : M) → TangentSpace I x},
      ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)) s →
        ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (fun x => D x (X x)) s)
    (X Y : SmoothVectorField I (M := M)) (hX : ∀ x, a x (X x) = 0)
    (hY : ∀ x, a x (Y x) = 0) {s : Set M} (hp : ∀ x ∈ s, 0 < da x (X x) (Y x)) :
    ∃ P Q : (x : M) → TangentSpace I x,
      ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, P x⟩ : TangentBundle I M)) s ∧
      ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, Q x⟩ : TangentBundle I M)) s ∧
      ∀ x ∈ s, a x (P x) = 0 ∧ a x (Q x) = 0 ∧
        ‖D x (P x)‖ = 1 ∧ ‖D x (Q x)‖ = 1 ∧ ⟪D x (P x), D x (Q x)⟫ = 0 ∧
        0 < da x (P x) (Q x) := by
  let P := unitField D X
  have hn (x : M) (hx : x ∈ s) : D x (X x) ≠ 0 := by
    intro hz
    have hz' := (hinj x) (hz.trans (map_zero (D x)).symm)
    simpa [hz'] using hp x hx
  have hP := contMDiffOn_unitField X.contMDiff.contMDiffOn (hD X.contMDiff.contMDiffOn) hn
  let c (x : M) := ⟪D x (P x), D x (Y x)⟫
  have hc : ContMDiffOn I 𝓘(ℝ) ∞ c s :=
    ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).contMDiff.comp_contMDiffOn
      (hD hP)).clm_apply (hD Y.contMDiff.contMDiffOn)
  let W (x : M) := Y x - c x • P x
  have hW : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, W x⟩ : TangentBundle I M)) s :=
    Y.contMDiff.contMDiffOn.sub_section (hc.smul_section hP)
  have hor (x : M) (hx : x ∈ s) : 0 < da x (P x) (W x) := by
    have hzero := exteriorDerivative_apply_self h x (X x)
    simpa [W, map_sub, hzero, P, unitField] using
      (mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hn x hx))) (hp x hx))
  have hnW (x : M) (hx : x ∈ s) : D x (W x) ≠ 0 := by
    intro hz
    have hz' := (hinj x) (hz.trans (map_zero (D x)).symm)
    simpa [hz'] using hor x hx
  refine ⟨P, unitField D W, hP, contMDiffOn_unitField hW (hD hW) hnW, fun x hx => ?_⟩
  have hPx : a x (P x) = 0 := by simp [P, unitField, hX]
  have hPunit : ‖D x (P x)‖ = 1 := norm_unitField (hn x hx)
  refine ⟨hPx, by simp [unitField, W, hY, hPx], hPunit, norm_unitField (hnW x hx), ?_, ?_⟩
  · simp [unitField, W, real_inner_smul_right, inner_sub_right,
      hPunit, c]
  · simpa [unitField] using
      (mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hnW x hx))) (hor x hx))

end Normalize

/-- Contact coordinates with a fixed transverse vector and a positively oriented orthonormal
basis of the contact plane on each member of an open cover. -/
structure PlaneAtlas (a : OneForm I (M := M)) (da : TwoForm I (M := M)) (ι : Type*) where
  U : ι → Set M
  isOpen : ∀ i, IsOpen (U i)
  cover : ∀ x, ∃ i, x ∈ U i
  n : ℕ
  D : ∀ x : M, TangentSpace I x →L[ℝ] EuclideanSpace ℝ (Fin n)
  smooth_image : ∀ {s : Set M} {X : (x : M) → TangentSpace I x},
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)) s →
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (fun x => D x (X x)) s
  T : SmoothVectorField I (M := M)
  transversal : ∀ x, a x (T x) = 1
  P : ι → (x : M) → TangentSpace I x
  Q : ι → (x : M) → TangentSpace I x
  smooth_P : ∀ i, ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
    (fun x => (⟨x, P i x⟩ : TangentBundle I M)) (U i)
  smooth_Q : ∀ i, ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
    (fun x => (⟨x, Q i x⟩ : TangentBundle I M)) (U i)
  horizontal : ∀ i, ∀ x ∈ U i, a x (P i x) = 0 ∧ a x (Q i x) = 0
  orthonormal : ∀ i, ∀ x ∈ U i, ‖D x (P i x)‖ = 1 ∧ ‖D x (Q i x)‖ = 1 ∧
    ⟪D x (P i x), D x (Q i x)⟫ = 0
  positive : ∀ i, ∀ x ∈ U i, 0 < da x (P i x) (Q i x)

/-- The contact hypotheses supply a finite atlas of oriented horizontal orthonormal frames. -/
theorem exists_planeAtlas [CompactSpace M] (h : IsContactForm3 I a da) :
    ∃ N : ℕ, Nonempty (PlaneAtlas a da (Fin N)) := by
  classical
  obtain ⟨T, hT⟩ := exists_transversal (fun x => (h.2 x).1)
  obtain ⟨n, D, hinj, hD⟩ := exists_euclidean_tangent_injection (I := I) (M := M)
  choose X Y hX hY hp using exists_local_horizontal_pair h T hT
  let U (x : M) := {y | 0 < da y (X x y) (Y x y)}
  have ho (x : M) : IsOpen (U x) :=
    isOpen_lt continuous_const (contMDiff_twoForm_apply da (X x) (Y x)).continuous
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x, hp x⟩)
  let e := (Fintype.equivFin J).symm
  let p (i : Fin (Fintype.card J)) : M := e i
  choose P Q hP hQ horth using fun i => orthonormalize_horizontal_pair h.1 D hinj hD
    (X (p i)) (Y (p i)) (hX (p i)) (hY (p i)) (s := U (p i)) (fun y hy => hy)
  refine ⟨_, ⟨⟨fun i => U (p i), fun i => ho (p i), ?_, n, D, hD, T, hT, P, Q, hP, hQ,
    fun i y hy => ⟨(horth i y hy).1, (horth i y hy).2.1⟩,
    fun i y hy => ⟨(horth i y hy).2.2.1, (horth i y hy).2.2.2.1, (horth i y hy).2.2.2.2.1⟩,
    fun i y hy => (horth i y hy).2.2.2.2.2⟩⟩⟩
  intro x
  obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp (hJ (mem_univ x))
  refine ⟨e.symm ⟨j, hj⟩, ?_⟩
  simpa [p] using hx

end

end Submission.Obl.Weinstein__contactTangentFraming
