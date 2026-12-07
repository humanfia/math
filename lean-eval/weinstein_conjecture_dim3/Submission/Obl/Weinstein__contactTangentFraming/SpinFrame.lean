import ChallengeDeps
import Submission.Obl.Weinstein__contactTangentFraming.QuaternionLift

namespace Submission.Obl.Weinstein__contactTangentFraming

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Bundle Set Filter Function Module
open scoped Manifold ContDiff Topology Quaternion

noncomputable section

private def imaginaryQuaternion : (Fin 3 → ℝ) →ₗ[ℝ] ℍ where
  toFun v := ⟨0, v 0, v 1, v 2⟩
  map_add' v w := by ext <;> simp
  map_smul' r v := by ext <;> simp

private def imaginaryCoordinates : ℍ →ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearMap.pi ![QuaternionAlgebra.imIₗ (-1) 0 (-1), QuaternionAlgebra.imJₗ (-1) 0 (-1),
    QuaternionAlgebra.imKₗ (-1) 0 (-1)]

private lemma imaginaryCoordinates_apply (q : ℍ) :
    imaginaryCoordinates q = ![q.imI, q.imJ, q.imK] := by
  ext j
  fin_cases j <;> rfl

/-- Action of a quaternion by (v ↦ q v \bar q) in the three imaginary coordinates. -/
def spinRotation (q : ℍ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  imaginaryCoordinates ∘ₗ LinearMap.mulLeftRight ℝ (q, star q) ∘ₗ imaginaryQuaternion

private lemma imaginaryQuaternion_spinRotation (q : ℍ) (v : Fin 3 → ℝ) :
    imaginaryQuaternion (spinRotation q v) = q * imaginaryQuaternion v * star q := by
  have hzero : (q * imaginaryQuaternion v * star q).re = 0 := by
    simp [imaginaryQuaternion]
    ring
  rw [spinRotation, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeftRight_apply,
    imaginaryCoordinates_apply]
  exact Quaternion.ext _ _ hzero.symm rfl rfl rfl

private theorem imaginaryQuaternion_injective : Injective imaginaryQuaternion := by
  intro v w h
  ext i
  fin_cases i
  exacts [congrArg QuaternionAlgebra.imI h, congrArg QuaternionAlgebra.imJ h,
    congrArg QuaternionAlgebra.imK h]

theorem spinRotation_mul (p q : ℍ) (v : Fin 3 → ℝ) :
    spinRotation (p * q) v = spinRotation p (spinRotation q v) := by
  apply imaginaryQuaternion_injective
  simp only [imaginaryQuaternion_spinRotation, star_mul, mul_assoc]

theorem spinRotation_injective {q : ℍ} (hq : q ≠ 0) : Injective (spinRotation q) := by
  intro u v huv
  have h := congrArg imaginaryQuaternion huv
  simp only [imaginaryQuaternion_spinRotation] at h
  exact imaginaryQuaternion_injective (mul_left_cancel₀ hq (mul_right_cancel₀ (by simpa using hq) h))

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem contMDiffOn_spinRotation {s : Set M} {q : M → ℍ}
    (hq : ContMDiffOn I 𝓘(ℝ, ℍ) ∞ q s) (v : Fin 3 → ℝ) :
    ContMDiffOn I 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun x => spinRotation (q x) v) s := by
  let conj : ℍ →ₗ[ℝ] ℍ := {
    toFun := star
    map_add' := star_add
    map_smul' := fun c w => by ext <;> simp }
  have hs : ContMDiffOn I 𝓘(ℝ, ℍ) ∞ (fun x => star (q x)) s :=
    conj.toContinuousLinearMap.contMDiff.comp_contMDiffOn hq
  have hmul {f g : M → ℍ} (hf : ContMDiffOn I 𝓘(ℝ, ℍ) ∞ f s)
      (hg : ContMDiffOn I 𝓘(ℝ, ℍ) ∞ g s) :
      ContMDiffOn I 𝓘(ℝ, ℍ) ∞ (fun x => f x * g x) s :=
    ((ContinuousLinearMap.mul ℝ ℍ).contMDiff.comp_contMDiffOn hf).clm_apply hg
  exact imaginaryCoordinates.toContinuousLinearMap.contMDiff.comp_contMDiffOn
    (hmul (hmul hq (contMDiffOn_const (c := imaginaryQuaternion v))) hs)

/-- Local tangent frames whose changes of coordinates admit a smooth quaternionic lift
with the cocycle law give a global smooth tangent frame. -/
theorem smooth_frame_of_spin_lift [T2Space M] [CompactSpace M]
    (hdim : finrank ℝ E < 4) {U : ι → Set M}
    (ho : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (q : ι → ι → M → ℍ)
    (hq : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℍ) ∞ (q i j) (U i ∩ U j))
    (hid : ∀ i, ∀ x ∈ U i, q i i x = 1)
    (hmul : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, q j k x * q i j x = q i k x)
    (B : ι → (x : M) → (Fin 3 → ℝ) →ₗ[ℝ] TangentSpace I x)
    (hinj : ∀ i, ∀ x ∈ U i, Injective (B i x))
    (hB : ∀ i k, ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, B i x ((Pi.basisFun ℝ (Fin 3)) k)⟩ : TangentBundle I M)) (U i))
    (htrans : ∀ i j, ∀ x ∈ U i ∩ U j, ∀ v, B j x (spinRotation (q i j x) v) = B i x v) :
    ∃ V : Fin 3 → SmoothVectorField I (M := M), ∀ x, LinearIndependent ℝ (V · x) := by
  obtain ⟨z, hz, hn, hcompat⟩ := trivialize_quaternion_cocycle hdim ho hcover q hq hid hmul
  choose ind hind using hcover
  let b := Pi.basisFun ℝ (Fin 3)
  let G (j : Fin 3) (x : M) := B (ind x) x (spinRotation (z (ind x) x) (b j))
  have heq (i j x) (hx : x ∈ U i) : G j x = B i x (spinRotation (z i x) (b j)) := by
    rw [hcompat (ind x) i x ⟨hind x, hx⟩, spinRotation_mul]
    exact (htrans _ _ x ⟨hind x, hx⟩ _).symm
  have hs (j) : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, G j x⟩ : TangentBundle I M)) := by
    intro x
    let i := ind x
    let v (y : M) := spinRotation (z i y) (b j)
    have hv := contMDiffOn_spinRotation (hz i) (b j)
    have hc (k : Fin 3) : ContMDiffOn I 𝓘(ℝ) ∞ (fun y => v y k) (U i) :=
      (ContinuousLinearMap.proj (R := ℝ) k).contMDiff.comp_contMDiffOn hv
    have hsum : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
        (fun y => (⟨y, ∑ k, v y k • B i y (b k)⟩ : TangentBundle I M)) (U i) :=
      .sum_section (fun k _ => (hc k).smul_section (hB i k))
    apply (hsum.congr (fun y hy => ?_)).contMDiffAt ((ho i).mem_nhds (hind x))
    congr 1
    rw [heq i j y hy]
    have hcoord := congrArg (B i y) (b.sum_repr (v y))
    simpa [v, b] using hcoord.symm
  refine ⟨fun j => ⟨G j, hs j⟩, fun x => ?_⟩
  exact b.linearIndependent.map' ((B (ind x) x).comp (spinRotation (z (ind x) x)))
    (LinearMap.ker_eq_bot.mpr ((hinj _ _ (hind x)).comp (spinRotation_injective (hn _ _ (hind x)))))

end

end Submission.Obl.Weinstein__contactTangentFraming
