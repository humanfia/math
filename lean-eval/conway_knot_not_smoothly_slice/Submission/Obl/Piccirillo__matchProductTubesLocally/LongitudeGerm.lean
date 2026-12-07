-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/LongitudeGerm.lean.
import Submission.Lib.GermLocalization

-- Generalized from this LOT tree, o014/x0025 at 8c24416, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/LongitudeGerm.lean.

namespace Submission.Obl.Piccirillo__matchProductTubesLocally

open Set Function Metric

/-- Extend a compact realization from any one parallel longitude germ
to an arbitrary compact subset of the open solid torus. -/
theorem compact_model_of_longitude_germ {A F : Type*} [TopologicalSpace A] [CompactSpace A] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [ProperSpace F] (f b : A × F ≃ₜ A × F)
    {B O : Set (A × F)} (hb : IsCompact B) (bf : EqOn b id Bᶜ) (ho : IsOpen O)
    (v : F) (core : univ ×ˢ {v} ⊆ O) (agree : EqOn b f O) {K : Set (A × F)}
    (hk : IsCompact K) : ∃ (g : A × F ≃ₜ A × F) (S : Set (A × F)),
      IsCompact S ∧ EqOn g id Sᶜ ∧ EqOn g f K := by
  obtain ⟨U,W,_,hw,all,mem,sub⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton ho core
  obtain ⟨r,hr,inside⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds (mem (mem_singleton _)))
  obtain ⟨s,D,hd,sfix,_,sm⟩ := Lib.GermLocalization.squeeze_into_ball v (a := 0) le_rfl hr
    (hk.image continuous_snd)
  let u := (Homeomorph.refl A).prodCongr s
  let L := (univ : Set A) ×ˢ D
  have hL : IsCompact L := isCompact_univ.prod hd
  have uf : EqOn u id Lᶜ := fun x hx => Prod.ext rfl
    (sfix (fun h => hx ⟨mem_univ _,h⟩))
  have near {x} (hx : x ∈ K) : u x ∈ O := sub ⟨all (mem_univ _),
    inside (sm (mem_image_of_mem Prod.snd hx))⟩
  let a := f.trans b.symm
  let j := u.trans ((a.symm.trans u.symm).trans a)
  have jf : EqOn j id (L ∪ a '' L)ᶜ := by
    intro x hx
    have u0 : u x = x := uf (fun h => hx (Or.inl h))
    have u1 : u (a.symm x) = a.symm x := uf (fun h => hx (Or.inr ⟨_,h,a.apply_symm_apply x⟩))
    change a (u.symm (a.symm (u x))) = x
    rw [u0,u.symm_apply_eq.mpr u1.symm,a.apply_symm_apply]
  refine ⟨j.trans b,(L ∪ a '' L) ∪ B,(hL.union (hL.image a.continuous)).union hb,fun x hx => ?_,fun x hx => ?_⟩
  · change b (j x) = x
    rw [jf (fun h => hx (Or.inl h)),id_eq,bf (fun h => hx (Or.inr h)),id_eq]
  · have af : a (u x) = u x := b.symm_apply_eq.mpr (agree (near hx)).symm
    change b (a (u.symm (a.symm (u x)))) = f x
    rw [a.symm_apply_eq.mpr af.symm,u.symm_apply_apply]
    exact b.apply_symm_apply _

end Submission.Obl.Piccirillo__matchProductTubesLocally
