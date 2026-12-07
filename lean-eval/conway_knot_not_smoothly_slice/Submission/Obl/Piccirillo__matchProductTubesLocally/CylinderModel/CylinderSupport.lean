-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/CylinderModel/CylinderSupport.lean.
-- Adapted from this LOT tree, o014/x0025 at 8c24416, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CylinderSupport.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.CylinderModel.CylinderPacking
import Submission.Lib.GermLocalization

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.CylinderModel.CylinderLocalization

open Set Metric

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]

/-- A compact cylinder model can be confined to an arbitrarily small
normal disk containing both compact marked sets. -/
theorem restrict_normal_support (g : Cylinder F ≃ₜ Cylinder F) {D K : Set (Cylinder F)}
    (hc : IsCompact D) (fix : EqOn g id Dᶜ) (hk : IsCompact K) (v : F) {R : ℝ}
    (hr : 0 < R) (inside : K ∪ g '' K ⊆ Prod.snd ⁻¹' ball v R) :
    ∃ (e : Cylinder F ≃ₜ Cylinder F) (S : Set (Cylinder F)), IsCompact S ∧
      S ⊆ Prod.snd ⁻¹' ball v R ∧ EqOn e id Sᶜ ∧ EqOn e g K := by
  let A := Prod.snd '' (K ∪ g '' K) ∪ {v}
  have hA : IsCompact A := ((hk.union (hk.image g.continuous)).image continuous_snd).union isCompact_singleton
  have hAB : A ⊆ ball v R := union_subset (image_subset_iff.mpr inside)
    (singleton_subset_iff.mpr (mem_ball_self hr))
  obtain ⟨z,hz,hmax⟩ := hA.exists_isMaxOn ⟨v,Or.inr (mem_singleton _)⟩
    (continuous_id.dist continuous_const).continuousOn
  have inner : A ⊆ closedBall v (dist z v) := fun x hx => hmax hx
  obtain ⟨u,_,_,_,uf,shrink⟩ := Lib.GermLocalization.squeeze_into_ball v dist_nonneg (hAB hz)
    (hc.image continuous_snd)
  let b := (Homeomorph.refl (AddCircle (1:ℝ))).prodCongr u
  have bf {x : Cylinder F} (hx : x ∈ K ∪ g '' K) : b x = x :=
    Prod.ext rfl (uf (inner (Or.inl (mem_image_of_mem Prod.snd hx))))
  refine ⟨b.symm.trans (g.trans b),b '' D,hc.image b.continuous,?_,fun x hx => ?_,fun x hx => ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact shrink (mem_image_of_mem Prod.snd hx)
  · change b (g (b.symm x)) = x
    rw [fix (fun h => hx ⟨_,h,b.apply_symm_apply x⟩),id_eq,b.apply_symm_apply]
  · change b (g (b.symm x)) = g x
    rw [b.symm_apply_eq.mpr (bf (Or.inl hx)).symm,bf (Or.inr (mem_image_of_mem _ hx))]

end Submission.Obl.Piccirillo__matchProductTubesLocally.CylinderModel.CylinderLocalization
