-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/LongitudeCollar.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.MarkedFraming
import Submission.Obl.Piccirillo__concordanceOfTorusHomotopy
import Submission.Lib.ChartMotion.ChartSupport

/-! A bounded double collar realizes an identity-homotopic torus map on its
middle level, while fixing the central circle and an entire inner tube. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally

open Set Function Topology
open Submission.Lib.ChartMotion (transport_compact_support)
open Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy (homotopic_conjugate)

section

variable {T : Type*} [TopologicalSpace T]

private def clipHeight : C(ℝ,unitInterval) := ⟨projIcc 0 1 zero_le_one,continuous_projIcc⟩

private def extendedMap (K : unitInterval × T ≃ₜ unitInterval × T) : C(ℝ × T,ℝ × T) where
  toFun p := let v := K (clipHeight p.1,p.2)
             ((v.1:ℝ) + (p.1-(clipHeight p.1:ℝ)), v.2)
  continuous_toFun := by fun_prop

private theorem extended_low (K : unitInterval × T ≃ₜ unitInterval × T)
    {s : ℝ} (hs : s ≤ 0) (q : T) (h₀ : ∀ z, K (0,z) = (0,z)) :
    extendedMap K (s,q) = (s,q) := by
  have e : clipHeight s = 0 := projIcc_of_le_left zero_le_one hs
  simp [extendedMap,e,h₀]

private theorem extended_high (K : unitInterval × T ≃ₜ unitInterval × T)
    {s : ℝ} (hs : 1 ≤ s) (q : T) (b : T ≃ₜ T) (h₁ : ∀ z, K (1,z) = (1,b z)) :
    extendedMap K (s,q) = (s,b q) := by
  have e : clipHeight s = 1 := projIcc_of_right_le zero_le_one hs
  simp [extendedMap,e,h₁]

private theorem extended_inside (K : unitInterval × T ≃ₜ unitInterval × T)
    (s : unitInterval) (q : T) :
    extendedMap K ((s:ℝ),q) = (((K (s,q)).1:ℝ),(K (s,q)).2) := by
  have e : clipHeight (s:ℝ) = s := projIcc_val zero_le_one s
  simp [extendedMap,e]

private theorem extended_inverse (K : unitInterval × T ≃ₜ unitInterval × T)
    (b : T ≃ₜ T) (h₀ : ∀ z, K (0,z) = (0,z)) (h₁ : ∀ z, K (1,z) = (1,b z))
    (i₀ : ∀ z, K.symm (0,z) = (0,z)) (i₁ : ∀ z, K.symm (1,z) = (1,b.symm z)) :
    LeftInverse (extendedMap K.symm) (extendedMap K) := by
  rintro ⟨s,q⟩
  rcases le_or_gt s 0 with lo|lo
  · rw [extended_low K lo q h₀,extended_low K.symm lo q i₀]
  rcases le_or_gt 1 s with hi|hi
  · rw [extended_high K hi q b h₁,extended_high K.symm hi _ b.symm i₁,b.symm_apply_apply]
  let t : unitInterval := ⟨s,lo.le,hi.le⟩
  change extendedMap K.symm (extendedMap K ((t:ℝ),q)) = _
  rw [extended_inside,extended_inside,Prod.mk.eta,K.symm_apply_apply]

private theorem double_collar (K : unitInterval × T ≃ₜ unitInterval × T) (b : T ≃ₜ T)
    (h₀ : ∀ z, K (0,z) = (0,z)) (h₁ : ∀ z, K (1,z) = (1,b z)) :
    ∃ B : ℝ × T ≃ₜ ℝ × T, (∀ s ≤ 0, ∀ q, B (s,q) = (s,q)) ∧
      (∀ q, B (1,q) = (1,b q)) ∧ ∀ s ≥ 3, ∀ q, B (s,q) = (s,q) := by
  have i₀ (z : T) : K.symm (0,z) = (0,z) := K.symm_apply_eq.mpr (h₀ z).symm
  have i₁ (z : T) : K.symm (1,z) = (1,b.symm z) := K.symm_apply_eq.mpr (by rw [h₁,b.apply_symm_apply])
  let E : ℝ × T ≃ₜ ℝ × T := {
    toFun := extendedMap K
    invFun := extendedMap K.symm
    left_inv := extended_inverse K b h₀ h₁ i₀ i₁
    right_inv := extended_inverse K.symm b.symm i₀ i₁ h₀ h₁
    continuous_toFun := (extendedMap K).continuous
    continuous_invFun := (extendedMap K.symm).continuous }
  let τ := (Homeomorph.addRight (2:ℝ)).prodCongr (Homeomorph.refl T)
  let B := ((E.trans τ.symm).trans E.symm).trans τ
  have form (s : ℝ) (q : T) : B (s,q) =
      let v := extendedMap K (s,q)
      let w := extendedMap K.symm (v.1 + -2,v.2)
      (w.1+2,w.2) := rfl
  refine ⟨B,fun s hs q => ?_,fun q => ?_,fun s hs q => ?_⟩
  · simp only [form,extended_low K hs q h₀,extended_low K.symm (show s + -2 ≤ 0 by linarith) q i₀]
    simp
  · simp only [form,extended_high K le_rfl q b h₁,extended_low K.symm (by norm_num : (1:ℝ)+ -2 ≤ 0) (b q) i₀]
    norm_num
  · simp only [form,extended_high K (show 1 ≤ s by linarith) q b h₁,
      extended_high K.symm (show 1 ≤ s + -2 by linarith) (b q) b.symm i₁,b.symm_apply_apply]
    simp

end

private theorem circle_torus_concordance (b : TubeTorus ≃ₜ TubeTorus)
    (hom : (ContinuousMap.id _).Homotopic (b : C(TubeTorus,TubeTorus))) :
    ∃ K : unitInterval × TubeTorus ≃ₜ unitInterval × TubeTorus,
      (∀ q, K (0,q) = (0,q)) ∧ ∀ q, K (1,q) = (1,b q) := by
  let a := AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero
  let e := a.prodCongr a
  let c := (e.trans b).trans e.symm
  obtain ⟨H,h₀,h₁⟩ := Submission.Piccirillo.concordanceOfTorusHomotopy c
    (homotopic_conjugate e.symm hom.symm).symm
  let j := (Homeomorph.refl unitInterval).prodCongr e
  refine ⟨(j.symm.trans H).trans j,fun q => ?_,fun q => ?_⟩
  · change j (H (0,e.symm q)) = _
    rw [h₀]
    exact Prod.ext rfl (e.apply_symm_apply _)
  · change j (H (1,e.symm q)) = _
    rw [h₁]
    change (1,e (e.symm (b (e (e.symm q))))) = _
    rw [e.apply_symm_apply,e.apply_symm_apply]

/-- Compactly supported physical motion realizing the prescribed torus action
at log radius one and fixing the zero section and the level of log radius zero. -/
theorem compact_longitude_collar (b : TubeTorus ≃ₜ TubeTorus)
    (hom : (ContinuousMap.id _).Homotopic (b : C(TubeTorus,TubeTorus))) :
    ∃ (c : Circle × ℂ ≃ₜ Circle × ℂ) (S : Set (Circle × ℂ)), IsCompact S ∧ EqOn c id Sᶜ ∧
      (∀ a, c (a,0) = (a,0)) ∧ (∀ q, c (polarTube (0,q)).val = (polarTube (0,q)).val) ∧
      ∀ q, c (polarTube (1,q)).val = (polarTube (1,b q)).val := by
  obtain ⟨K,k₀,k₁⟩ := circle_torus_concordance b hom
  obtain ⟨B,lo,mid,hi⟩ := double_collar K b k₀ k₁
  let S : Set TubeCylinder := Icc 0 3 ×ˢ univ
  have hs : IsCompact S := isCompact_Icc.prod isCompact_univ
  have hf : EqOn B id Sᶜ := by
    rintro ⟨s,q⟩ h
    by_cases h₀ : s ≤ 0
    · exact lo s h₀ q
    · apply hi
      by_contra! h₃
      exact h ⟨⟨(not_le.mp h₀).le,h₃.le⟩,mem_univ _⟩
  let f (p : TubeCylinder) : Circle × ℂ := (polarTube p).val
  have op : IsOpen {p : Circle × ℂ | p.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have fe : IsOpenEmbedding f := op.isOpenEmbedding_subtypeVal.comp polarTube.isOpenEmbedding
  let chart := fe.toOpenPartialHomeomorph f
  have src : chart.source = univ := rfl
  obtain ⟨c,act,fix⟩ := transport_compact_support chart B S hs (by rw [src]; exact subset_univ _) hf
  have eq (p : TubeCylinder) : c (f p) = f (B p) := act p (src ▸ mem_univ _)
  refine ⟨c,f '' S,hs.image fe.continuous,fix,fun a => ?_,fun q => ?_,fun q => ?_⟩
  · apply fix
    rintro ⟨p,_,e⟩
    exact (polarTube p).property (congrArg Prod.snd e)
  · exact (eq (0,q)).trans (congrArg f (lo 0 le_rfl q))
  · exact (eq (1,q)).trans (congrArg f (mid q))

end Submission.Obl.Piccirillo__matchProductTubesLocally
