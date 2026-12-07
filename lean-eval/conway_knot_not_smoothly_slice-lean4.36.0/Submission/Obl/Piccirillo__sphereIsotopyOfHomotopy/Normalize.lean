import Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy.Isotopy
import LeanPool.JacobianDiffgeo.ProjectiveLine.Inversion

/-! Normalize three marked points by explicit isotopies on the compactified plane. -/

noncomputable section

open Set Filter Topology
open scoped OnePoint

namespace Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy

local notation "P" => OnePoint ℂ

/-- Translations extend to isotopies fixing infinity. -/
theorem translation_isotopic (c : ℂ) :
    Isotopic (Homeomorph.addRight c).onePointCongr (Homeomorph.refl P) := by
  let A (t : unitInterval) : ℂ ≃ₜ ℂ := Homeomorph.addRight ((t : ℝ) • c)
  have hv : Continuous (fun p : unitInterval × ℂ => (p.1 : ℝ) • c) :=
    (continuous_subtype_val.comp continuous_fst).smul continuous_const
  have h := compactify_isotopy A (continuous_snd.add hv) (continuous_snd.sub hv)
  have h₀ : A 0 = Homeomorph.refl ℂ := Homeomorph.ext (fun z => by simp [A])
  have h₁ : A 1 = Homeomorph.addRight c := Homeomorph.ext (fun z => by simp [A])
  rw [h₀, h₁, compactify_refl] at h
  exact h.symm

/-- Every nonzero complex scalar can be reached along the exponential of a segment. -/
theorem multiplier_isotopic (c : ℂ) (hc : c ≠ 0) :
    Isotopic (Homeomorph.mulLeft₀ c hc).onePointCongr (Homeomorph.refl P) := by
  let a (t : unitInterval) := Complex.exp ((t : ℝ) • Complex.log c)
  let A (t : unitInterval) : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (a t) (Complex.exp_ne_zero _)
  have ha : Continuous (fun p : unitInterval × ℂ => a p.1) :=
    Complex.continuous_exp.comp ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  have h := compactify_isotopy A (ha.mul continuous_snd)
    ((ha.inv₀ fun _ => Complex.exp_ne_zero _).mul continuous_snd)
  have h₀ : A 0 = Homeomorph.refl ℂ := Homeomorph.ext (fun z => by simp [A, a])
  have h₁ : A 1 = Homeomorph.mulLeft₀ c hc :=
    Homeomorph.ext (fun z => by simp [A, a, Complex.exp_log hc])
  rw [h₀, h₁, compactify_refl] at h
  exact h.symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.exists_finitePart, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/DiskGerm.lean:9-40, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Topology | open scoped OnePoint
/-- A homeomorphism fixing infinity is the compactification of its restriction to
finite points. -/
theorem exists_finitePart {X : Type*} [TopologicalSpace X]
    (f : OnePoint X ≃ₜ OnePoint X) (hf : f ∞ = ∞) :
    ∃ g : X ≃ₜ X, g.onePointCongr = f := by
  classical
  have hfinite (x : X) : f (x : OnePoint X) ≠ ∞ := by
    rw [← hf, f.injective.ne_iff]
    exact OnePoint.coe_ne_infty x
  have hfinite' (x : X) : f.symm (x : OnePoint X) ≠ ∞ := by
    intro h
    have he := congrArg f h
    exact OnePoint.coe_ne_infty x (by simpa only [f.apply_symm_apply, hf] using he)
  choose F hF using fun x => OnePoint.ne_infty_iff_exists.mp (hfinite x)
  choose G hG using fun x => OnePoint.ne_infty_iff_exists.mp (hfinite' x)
  have hFc : Continuous F := OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.mpr (by
    convert f.continuous.comp OnePoint.continuous_coe using 1
    exact funext hF)
  have hGc : Continuous G := OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.mpr (by
    convert f.symm.continuous.comp OnePoint.continuous_coe using 1
    exact funext hG)
  let g : X ≃ₜ X :=
    { toFun := F
      invFun := G
      left_inv := fun x => OnePoint.coe_injective (by rw [hG, hF, f.symm_apply_apply])
      right_inv := fun x => OnePoint.coe_injective (by rw [hF, hG, f.apply_symm_apply])
      continuous_toFun := hFc
      continuous_invFun := hGc }
  refine ⟨g, Homeomorph.ext fun x => ?_⟩
  induction x using OnePoint.rec with
  | infty => exact hf.symm
  | coe x => exact hF x

private theorem move_to_infty (p : P) :
    ∃ r : P ≃ₜ P, r p = ∞ ∧ Isotopic r (Homeomorph.refl P) := by
  induction p using OnePoint.rec with
  | infty => exact ⟨_, rfl, isotopic_refl (Homeomorph.refl P)⟩
  | coe z =>
    let J := RS.P1.inversionHomeomorph
    let r := (J.symm.trans (Homeomorph.addRight (-1 : ℂ)).onePointCongr).trans J
    have hr : Isotopic r (Homeomorph.refl P) := isotopic_conjugate J (translation_isotopic _)
    let T := (Homeomorph.addRight (1 - z)).onePointCongr
    refine ⟨T.trans r, ?_, isotopic_comp (translation_isotopic _) hr⟩
    have hT : T (z : P) = OnePoint.some (1 : ℂ) := congrArg OnePoint.some (by abel : z + (1-z) = 1)
    change r (T (z : P)) = ∞
    rw [hT]
    simp [r, J, RS.P1.inversion_coe one_ne_zero]

/-- Every sphere homeomorphism has a planar representative fixing zero and one. -/
theorem normalized_representative (b : P ≃ₜ P) :
    ∃ f : ℂ ≃ₜ ℂ, f 0 = 0 ∧ f 1 = 1 ∧ Isotopic b f.onePointCongr := by
  obtain ⟨r, hr, hi⟩ := move_to_infty (b ∞)
  obtain ⟨g, hg⟩ := exists_finitePart (b.trans r) hr
  let T := Homeomorph.addRight (-g 0)
  let c := (T (g 1))⁻¹
  have hg10 : g 1 ≠ g 0 := g.injective.ne one_ne_zero
  have h10 : T (g 1) ≠ 0 := by simpa [T, ← sub_eq_add_neg] using sub_ne_zero.mpr hg10
  let M := Homeomorph.mulLeft₀ c (inv_ne_zero h10)
  refine ⟨(g.trans T).trans M, ?_, ?_, ?_⟩
  · simp [M, T]
  · change (T (g 1))⁻¹ * T (g 1) = 1
    exact inv_mul_cancel₀ h10
  · have hbg : Isotopic b g.onePointCongr := by
      rw [hg]
      exact isotopic_comp (isotopic_refl b) hi.symm
    rw [compactify_trans, compactify_trans]
    exact isotopic_comp (isotopic_comp hbg (translation_isotopic _).symm)
      (multiplier_isotopic c _).symm

/-- It suffices to contract plane maps fixing the two finite marked points. -/
theorem sphere_isotopy_of_normalized
    (contract : ∀ f : ℂ ≃ₜ ℂ, f 0 = 0 → f 1 = 1 →
      (f.onePointCongr : C(P, P)).Homotopic (.id P) →
      Isotopic f.onePointCongr (Homeomorph.refl P))
    {S : Type*} [TopologicalSpace S] (e : S ≃ₜ P) (b : S ≃ₜ S)
    (hb : (b : C(S, S)).Homotopic (.id S)) : Isotopic b (Homeomorph.refl S) := by
  let B := (e.symm.trans b).trans e
  obtain ⟨f, h₀, h₁, hi⟩ := normalized_representative B
  have hf : (f.onePointCongr : C(P, P)).Homotopic (.id P) :=
    (show (f.onePointCongr : C(P, P)).Homotopic (B : C(P, P)) from
      ⟨hi.some.toHomotopy.symm⟩).trans (homotopic_conjugate e hb)
  have hB := hi.trans (contract f h₀ h₁ hf)
  have h := isotopic_conjugate e.symm hB
  have he : (e.symm.symm.trans B).trans e.symm = b := by ext z; simp [B]
  rwa [he] at h

end Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy
