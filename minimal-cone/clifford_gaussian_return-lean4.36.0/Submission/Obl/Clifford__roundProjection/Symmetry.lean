import Submission.Obl.Clifford__roundProjection.Moments
import Submission.Obl.Clifford__areaFormulas.ConeJac

/-! # Equivariance of polynomial moments

Each symmetry needed here can be realized by an involution. In particular
one reflection per block suffices even at points with collapsed blocks.
-/

open CliffordGaussianReturn MeasureTheory Set Filter
open Submission.Lib.CliffordProfile Submission.Lib.CliffordRound
open Submission.Lib.CliffordSobolev Submission.Lib.CliffordRotations
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Clifford__roundProjection

variable {k n : ℕ}

open Submission.Obl.Clifford__areaFormulas (inner_dot)

theorem reflect_pair {ι : Type} [Fintype ι] {u v : E ι} (h : dot u u = dot v v) :
    ∃ L : E ι → E ι, Function.Involutive L ∧
      (∀ x y, dot (L x) (L y) = dot x y) ∧ L u = v := by
  let e : E ι → EuclideanSpace ℝ ι := WithLp.toLp 2
  have hn : ‖e u‖ = ‖e v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_dot, inner_dot]
    exact h
  let V := (ℝ ∙ (e u - e v))ᗮ
  refine ⟨fun x => (V.reflection (e x)).ofLp, fun x => ?_, fun x y => ?_, ?_⟩
  · exact congrArg WithLp.ofLp (V.reflection_reflection (e x))
  · have he := V.reflection.inner_map_map (e x) (e y)
    rw [inner_dot, inner_dot] at he
    exact he
  · exact congrArg WithLp.ofLp (Submodule.reflection_sub hn)

theorem avg_involution (L : Pt k → Pt k) (hi : Function.Involutive L)
    (ho : ∀ x y, dot (L x) (L y) = dot x y) (g : Fn k) :
    avg (g ∘ L) = avg g := by
  have hc (x : Pt k) (i : Index k) : L x i = dot (L (axis i)) x := by
    have h := ho (L (axis i)) x
    rw [hi] at h
    rw [← h, ← dot_of_axis (L x) i]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  let M : Pt k →ₗ[ℝ] Pt k :=
    { toFun := L
      map_add' := fun x y => funext fun i => by
        rw [Pi.add_apply, hc, hc, hc, dot_add_right]
      map_smul' := fun c x => funext fun i => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, hc, dot_right] }
  have hM : M.comp M = LinearMap.id := LinearMap.ext hi
  have hdet : |LinearMap.det M| = 1 := by
    have hd := congrArg LinearMap.det hM
    rw [LinearMap.det_comp, LinearMap.det_id] at hd
    rcases mul_self_eq_one_iff.mp hd with h | h <;> simp [h]
  have hn : LinearMap.det M ≠ 0 := fun e => by simp [e] at hdet
  have hpres : MeasurePreserving M := by
    refine ⟨M.continuous_of_finiteDimensional.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply M.continuous_of_finiteDimensional.measurable hs,
      Measure.addHaar_preimage_linearMap volume hn, abs_inv, hdet]
    simp
  have hband : M ⁻¹' Angular.band (Index k) = Angular.band (Index k) := by
    ext x
    change (1 ≤ dot (L x) (L x) ∧ dot (L x) (L x) ≤ 2) ↔ _
    rw [ho]
    rfl
  have hproj (x : Pt k) : L (Angular.proj x) = Angular.proj (M x) := by
    change M (Angular.proj x) = _
    rw [Angular.proj, map_smul, Angular.proj, show dot (M x) (M x) = _ from ho x x]
  have H := hpres.setIntegral_preimage_emb
    (M.continuous_of_finiteDimensional.measurableEmbedding hi.injective)
    (fun x => g (Angular.proj x)) (Angular.band (Index k))
  rw [hband] at H
  simpa only [avg, Function.comp_apply, hproj] using H

theorem moments_action {f : Fn k} (hf : Smooth f)
    (L : Pt k → Pt k) (hi : Function.Involutive L)
    (ho : ∀ x y, dot (L x) (L y) = dot x y) (s : ℝ)
    (hs : ∀ p ∈ shell k, f (L p) = s * f p) (n : ℕ) (p : Pt k) :
    realize k n (moments n f) (L p) = s * realize k n (moments n f) p := by
  change dot (tensor n (L p)) _ = s * dot (tensor n p) _
  rw [moments_pair hf, moments_pair hf, ← avg_involution L hi ho]
  change mean _ = s * mean _
  rw [← mean_scale]
  apply mean_congr
  intro x hx
  change dot (tensor n (L x)) (tensor n (L p)) * f (L x) =
    s * (dot (tensor n x) (tensor n p) * f x)
  rw [tensor_kernel, tensor_kernel, ho, hs x hx]
  ring

def leftPair (p : Pt k) : E (Fin 2) := ![foot p 0, foot p 1]
def rightPair (p : Pt k) : E (Fin 2) := ![foot p 2, foot p 3]
def joinPairs (x y : E (Fin 2)) (z : E (Fin k)) : Pt k := Sum.elim ![x 0,x 1,y 0,y 1] z

theorem split_dot (p q : Pt k) :
    dot p q = dot (leftPair p) (leftPair q) + dot (rightPair p) (rightPair q)
      + dot (axial p) (axial q) := by
  have he : dot p q = dot (foot p) (foot q) + dot (axial p) (axial q) :=
    Fintype.sum_sum_type _
  rw [he]
  simp [dot, leftPair, rightPair, Fin.sum_univ_succ, add_assoc]

theorem pair_lengths (p q : Pt k) :
    sameBlocks (plane (foot p)) (plane (foot q)) ↔
      dot (leftPair p) (leftPair p) = dot (leftPair q) (leftPair q) ∧
      dot (rightPair p) (rightPair p) = dot (rightPair q) (rightPair q) := by
  simp [sameBlocks, plane, dot, leftPair, rightPair, Fin.sum_univ_succ, sq]

theorem join_split (p : Pt k) : joinPairs (leftPair p) (rightPair p) (axial p) = p := by
  funext i
  rcases i with i | i
  · fin_cases i <;> rfl
  · rfl

theorem moments_signed {f : Fn k} (hf : Smooth f) (hs : Signed f) (n : ℕ) :
    Signed (realize k n (moments n f)) := by
  constructor
  · intro p _ q _ he hz
    obtain ⟨hl,hr⟩ := (pair_lengths p q).mp he
    obtain ⟨A, hA, iA, eA⟩ := reflect_pair hl
    obtain ⟨B, hB, iB, eB⟩ := reflect_pair hr
    obtain ⟨C, hC, iC, eC⟩ := reflect_pair hz
    let L : Pt k → Pt k := fun x => joinPairs (A (leftPair x)) (B (rightPair x)) (C (axial x))
    have l (x) : leftPair (L x) = A (leftPair x) := by funext i; fin_cases i <;> rfl
    have r (x) : rightPair (L x) = B (rightPair x) := by funext i; fin_cases i <;> rfl
    have z (x) : axial (L x) = C (axial x) := rfl
    have hi : Function.Involutive L := by
      intro x
      change joinPairs (A (leftPair (L x))) (B (rightPair (L x))) (C (axial (L x))) = x
      rw [l,r,z,hA,hB,hC,join_split]
    have ho (x y) : dot (L x) (L y) = dot x y := by
      rw [split_dot, split_dot x y,l,l,r,r,z,z,iA,iB,iC]
    have hL (x) (hx : x ∈ shell k) : f (L x) = 1 * f x := by
      rw [one_mul]
      exact hs.1 _ ((ho x x).trans hx) x hx ((pair_lengths _ _).mpr
        ⟨by rw [l,iA], by rw [r,iB]⟩) (iC _ _)
    have h := moments_action hf L hi ho 1 hL n p
    have hq : L p = q := by unfold L; rw [eA,eB,eC,join_split]
    rwa [hq, one_mul, eq_comm] at h
  · intro p _
    let L : Pt k → Pt k := fun x => Sum.elim (exchange (foot x)) (axial x)
    have hi : Function.Involutive L := by
      intro x
      funext i
      rcases i with i | i
      · fin_cases i <;> rfl
      · rfl
    have ho (x y) : dot (L x) (L y) = dot x y := by
      rw [split_dot, split_dot x y, add_comm (dot (leftPair x) (leftPair y))]
      rfl
    have hL (x) (hx : x ∈ shell k) : f (L x) = -1 * f x := by rw [neg_one_mul]; exact hs.2 x hx
    simpa only [neg_one_mul] using moments_action hf L hi ho (-1) hL n p

end Submission.Obl.Clifford__roundProjection
