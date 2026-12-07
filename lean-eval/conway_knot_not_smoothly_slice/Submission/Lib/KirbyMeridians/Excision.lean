import Submission.Lib.KirbyMeridians.Absorb

namespace Submission.Lib.KirbyMeridians

open Set Function LeanEval.KnotTheory
open Submission.Lib.KnotTrace
open scoped ContDiff

noncomputable section

def punctured : Set (Plane × Plane) := {p | 0 < radius p.1 ∧ radius p.1 < 2 ∧ radius p.2 < 1}

def attachingTorus (tube : Plane × Plane → R3) : Set R3 :=
  tube '' (circle1 ×ˢ {v | radius v < 1})

/-- The attaching chart extends over every positive core radius. -/
def PuncturedChart (tube : Plane × Plane → R3) : Prop :=
    ∃ e : OpenPartialHomeomorph (Plane × Plane) FourSpace,
      e.toFun = attach tube ∧ e.source = punctured ∧ e.target = attachingTorus tube ×ˢ Ioo (-1) 1 ∧
      ContDiffOn ℝ ∞ (attach tube) punctured ∧
      ContDiffOn ℝ ∞ e.symm (attachingTorus tube ×ˢ Ioo (-1) 1)

/-- The zero-handle and the punctured attaching handle together chart an ordinary
open zero-handle. Outside the attaching torus the zero-handle chart is the identity,
so a disjoint attaching collar can be kept verbatim. -/
theorem cocore_complement_of_chart {tube : Plane × Plane → R3} (chart : PuncturedChart tube) :
    ∃ (b : OpenPartialHomeomorph FourSpace FourSpace)
      (h : OpenPartialHomeomorph (Plane × Plane) FourSpace),
      b.source = zeroHandle ∧ h.source = punctured ∧ zeroHandle = b.target ∪ h.target ∧
      ContDiffOn ℝ ∞ b b.source ∧ ContDiffOn ℝ ∞ b.symm b.target ∧
      ContDiffOn ℝ ∞ h h.source ∧ ContDiffOn ℝ ∞ h.symm h.target ∧
      (∀ a ∈ zeroHandle, a.1 ∉ attachingTorus tube → b a = a) ∧
      ∀ a ∈ zeroHandle, ∀ p ∈ punctured, b a = h p ↔ p ∈ overlap ∧ a = attach tube p := by
  let V := attachingTorus tube
  let A := V ×ˢ Ioo (-1 : ℝ) 1
  let W := extendedFloor V
  obtain ⟨k,kf,ks,kt,kc,ki⟩ := chart
  change k.target = A at kt
  have ao : IsOpen A := kt ▸ k.open_target
  have vpre : V = (fun x : R3 => (x,(0 : ℝ))) ⁻¹' A := by
    ext x
    change x ∈ V ↔ x ∈ V ∧ (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1
    simp
  have vo : IsOpen V := vpre ▸ ao.preimage (continuous_id.prodMk continuous_const)
  have wcover : W = zeroHandle ∪ A := by
    ext ⟨x,z⟩
    change (z < 0 ∨ x ∈ V ∧ z < 1) ↔ z < 0 ∨ x ∈ V ∧ -1 < z ∧ z < 1
    by_cases hz : z < 0
    · simp [hz]
    · simp [hz, show -1 < z by linarith]
  have zw : zeroHandle ⊆ W := wcover ▸ subset_union_left
  have aw : A ⊆ W := wcover ▸ subset_union_right
  obtain ⟨F,Fs,Ft,Fc,Fi,Ffix⟩ := absorb_open_collar V vo
  have sw : F.symm.source = W := Ft
  let b := F.symm.restrOpen zeroHandle (isOpen_lt continuous_snd continuous_const)
  let h := k.trans F.symm
  have bs : b.source = zeroHandle := by
    change F.symm.source ∩ zeroHandle = zeroHandle
    rw [sw,inter_eq_right.mpr zw]
  have km : MapsTo k punctured A := fun p hp => kt ▸ k.map_source (ks ▸ hp)
  have hs : h.source = punctured := by
    rw [OpenPartialHomeomorph.trans_source,ks,sw,inter_eq_left]
    exact fun _ hx => aw (km hx)
  have bt : b.target = F.symm '' zeroHandle := by rw [← b.image_source_eq_target,bs]; rfl
  have ht : h.target = F.symm '' A := by
    rw [OpenPartialHomeomorph.trans_target'',sw,kt, inter_eq_right.mpr aw]
  have cov : zeroHandle = b.target ∪ h.target := by
    rw [bt,ht,← image_union,← wcover,← sw,F.symm.image_source_eq_target]
    exact Fs.symm
  have kz : (k : (Plane × Plane) → FourSpace) = attach tube := kf
  have kcs : ContDiffOn ℝ ∞ k punctured := kz ▸ kc
  have mapsF : MapsTo F h.target A := by
    rw [ht]
    rintro _ ⟨y,hy,rfl⟩
    rwa [F.right_inv (Ft ▸ aw hy)]
  refine ⟨b,h,bs,hs,cov, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bs]; exact Fi.mono zw
  · exact Fc.mono (cov ▸ subset_union_left)
  · rw [hs]; exact Fi.comp kcs (fun _ hx => aw (km hx))
  · exact ki.comp (Fc.mono (cov ▸ subset_union_right)) mapsF
  · intro a ha hav
    change F.symm a = a
    have he := F.left_inv (Fs ▸ ha)
    rwa [Ffix a.1 hav a.2 ha] at he
  · intro a ha p hp
    change F.symm a = F.symm (k p) ↔ _
    rw [F.symm.injOn.eq_iff (sw ▸ zw ha) (sw ▸ aw (km hp)),kz]
    constructor
    · rintro rfl
      have hgt : 1 < radius p.1 := by
        have hneg : 1 - radius p.1 < 0 := ha
        linarith
      exact ⟨⟨⟨hp.2.1,hp.2.2⟩,hgt⟩,rfl⟩
    · exact And.right

end
end Submission.Lib.KirbyMeridians
