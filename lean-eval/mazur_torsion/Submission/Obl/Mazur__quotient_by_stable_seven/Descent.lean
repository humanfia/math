import Mathlib
import Submission.Lib.Velu
namespace Submission.Obl.Mazur__quotient_by_stable_seven
open WeierstrassCurve WeierstrassCurve.Affine
open Submission.Lib.Velu
private abbrev K := AlgebraicClosure ℚ
private abbrev Gal := K ≃ₐ[ℚ] K
variable [DecidableEq K] (E : WeierstrassCurve ℚ)
private noncomputable abbrev act (σ : Gal) := Point.map (W' := E.toAffine) σ.toAlgHom
private theorem act_inverse (σ : Gal) (P : (E.baseChange K).toAffine.Point) :
    act E σ.symm (act E σ P) = P := by
  cases P with
  | zero => rfl
  | some x y h => simp [act, Point.map_some]
private noncomputable def pairMap (σ : Gal) : K × K →+ K × K :=
  σ.toAlgHom.toRingHom.toAddMonoidHom.prodMap σ.toAlgHom.toRingHom.toAddMonoidHom
private theorem coords_act (σ : Gal) (P : (E.baseChange K).toAffine.Point) :
    pairMap σ (coords P) = coords (act E σ P) := by
  cases P with
  | zero => exact map_zero _
  | some x y h => rfl
private theorem coeffTerm_act (σ : Gal) (P : (E.baseChange K).toAffine.Point) :
    pairMap σ (coeffTerm (E.baseChange K) P) = coeffTerm (E.baseChange K) (act E σ P) := by
  cases P with
  | zero => exact map_zero _
  | some x y h =>
    rw [act, Point.map_some]
    change (σ _, σ _) = (_,_)
    simp [coeffTerm, WeierstrassCurve.baseChange, map_ofNat]
variable (H : AddSubgroup (E.baseChange K).toAffine.Point)
variable (hH : ∀ (σ : Gal) (P : (E.baseChange K).toAffine.Point), P ∈ H → act E σ P ∈ H)
private noncomputable def permKernel (σ : Gal) : H ≃ H where
  toFun Q := ⟨act E σ Q.val, hH σ Q.val Q.property⟩
  invFun Q := ⟨act E σ.symm Q.val, hH σ.symm Q.val Q.property⟩
  left_inv Q := Subtype.ext (act_inverse E σ Q.val)
  right_inv Q := Subtype.ext (act_inverse E σ.symm Q.val)
variable [Fintype H]
include hH
private theorem sum_act (σ : Gal) (a b : (E.baseChange K).toAffine.Point → K × K)
    (hab : ∀ Q, pairMap σ (a Q) = b (act E σ Q)) :
    pairMap σ (∑ Q : H, a Q.val) = ∑ Q : H, b Q.val := by
  let e := permKernel E H hH σ
  calc
    _ = ∑ Q : H, b (e Q).val := by
      rw [map_sum]
      exact Finset.sum_congr rfl (fun Q _ => hab Q.val)
    _ = _ := Equiv.sum_comp e (fun Q : H => b Q.val)
private theorem trace_act (σ : Gal) (P : (E.baseChange K).toAffine.Point) :
    pairMap σ (traceCoords H P) = traceCoords H (act E σ P) := by
  apply sum_act E H hH σ
    (fun Q => coords (P + Q) - coords Q) (fun Q => coords (act E σ P + Q) - coords Q)
  intro Q
  rw [map_sub, coords_act, coords_act, map_add]
/-- The two half sums defining the model descend by the fixed-field theorem. -/
theorem descends_model :
    ∃ W : WeierstrassCurve ℚ, W.baseChange K = model (E.baseChange K) H := by
  let c := ∑ Q : H, coeffTerm (E.baseChange K) Q.val
  have hc (σ : Gal) : pairMap σ c = c :=
    sum_act E H hH σ _ _ (coeffTerm_act E σ)
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) c.1).mpr
    (fun σ => congrArg Prod.fst (hc σ))
  obtain ⟨b, hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) c.2).mpr
    (fun σ => congrArg Prod.snd (hc σ))
  refine ⟨⟨E.a₁, E.a₂, E.a₃, E.a₄ - 5 * (a / 2), E.a₆ - E.b₂ * (a / 2) - 7 * (b / 2)⟩, ?_⟩
  ext
  · rfl
  · rfl
  · rfl
  · change (algebraMap ℚ K) (E.a₄ - 5 * (a / 2)) = _ - 5 * (c.1 / 2)
    simp only [map_sub, map_mul, map_div₀, map_ofNat, ha]
    rfl
  · change (algebraMap ℚ K) (E.a₆ - E.b₂ * (a / 2) - 7 * (b / 2)) =
      _ - (E.baseChange K).b₂ * (c.1 / 2) - 7 * (c.2 / 2)
    simp only [WeierstrassCurve.baseChange, map_b₂, map_sub, map_mul, map_div₀, map_ofNat, ha, hb]
    rfl
omit hH [DecidableEq K] in
private theorem eq_of_coords {U : WeierstrassCurve K} {P Q : U.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (he : coords P = coords Q) : P = Q := by
  rcases P with _ | ⟨x,y,h⟩
  · exact (hP rfl).elim
  rcases Q with _ | ⟨z,v,h'⟩
  · exact (hQ rfl).elim
  exact Point.some.injEq .. |>.mpr ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
theorem equivariant_of_trace (W : WeierstrassCurve ℚ)
    (f : (E.baseChange K).toAffine.Point →+ (W.baseChange K).toAffine.Point)
    (hk : f.ker = H) (ht : ∀ P, P ∉ H → coords (f P) = traceCoords H P)
    (σ : Gal) (P : (E.baseChange K).toAffine.Point) : act W σ (f P) = f (act E σ P) := by
  have hz (T : (E.baseChange K).toAffine.Point) : f T = 0 ↔ T ∈ H := by
    rw [← hk, AddMonoidHom.mem_ker]
  by_cases hP : P ∈ H
  · rw [(hz P).mpr hP, map_zero, (hz _).mpr (hH σ P hP)]
  · have hn : act E σ P ∉ H := by
      intro hp
      exact hP (act_inverse E σ P ▸ hH σ.symm _ hp)
    apply eq_of_coords
    · intro he
      apply hP
      apply (hz P).mp
      exact Point.map_injective σ.toAlgHom (he.trans (map_zero (act W σ)).symm)
    · exact (hz _).not.mpr hn
    · rw [← coords_act, ht P hP, trace_act E H hH, ht _ hn]
end Submission.Obl.Mazur__quotient_by_stable_seven
