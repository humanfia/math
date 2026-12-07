import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard.GluedModules
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard
noncomputable section
variable {S T D : Type*} [CommRing S] [CommRing T] [CommRing D]
variable (f : S →+* D) (g : T →+* D)
/-- The change in the transition unit when both component frames are rescaled. -/
def changeOfFrames : (S×T)ˣ →* Dˣ :=
  Units.map ((g.comp (RingHom.snd S T)).toMonoidHom) /
    Units.map ((f.comp (RingHom.fst S T)).toMonoidHom)
private theorem frame_of_generator (hf : Function.Surjective f) (hg : Function.Surjective g)
    (x : (S×T)ˣ) :
    frameUnits f g hf hg (changeOfFrames f g x) =
      Units.map (Submodule.spanSingleton (gluedPair f g)).toMonoidHom x := by
  let U := Units.map (Submodule.spanSingleton (gluedPair f g)).toMonoidHom x
  obtain ⟨a,ha⟩ := frameUnits_surjective f g hf hg U
  have he : frameModule f g a = Submodule.span (gluedPair f g) {x.val} := congrArg Units.val ha
  have hx : x.val ∈ frameModule f g a := he ▸ Submodule.subset_span (Set.mem_singleton _)
  let l := Units.map (f.comp (RingHom.fst S T)).toMonoidHom x
  let r := Units.map (g.comp (RingHom.snd S T)).toMonoidHom x
  have e : r = a*l := Units.ext hx
  have hu : changeOfFrames f g x = a := by change r/l = a; rw [e,mul_div_cancel_right]
  rw [hu]
  exact ha
/-- Relative Picard group for the normalization map of two glued
components, expressed by transition units modulo changes of frame. -/
def gluingPicardEquiv (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Dˣ ⧸ (changeOfFrames f g).range ≃* CommRing.relPic (gluedPair f g) (S×T) := by
  let G := frameUnits f g hf hg
  let P := Submodule.unitsToPic (gluedPair f g) (S×T)
  let h := P.comp G
  have ker : h.ker = (changeOfFrames f g).range := by
    ext a
    change G a ∈ P.ker ↔ _
    rw [Submodule.ker_unitsToPic]
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨x,frameUnits_injective f g hf hg ((frame_of_generator f g hf hg x).trans hx)⟩
    · rintro ⟨x,rfl⟩
      exact ⟨x,(frame_of_generator f g hf hg x).symm⟩
  have ran : h.range = CommRing.relPic (gluedPair f g) (S×T) := by
    rw [← Submodule.range_unitsToPic]
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨G a,rfl⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨b,rfl⟩ := frameUnits_surjective f g hf hg a
      exact ⟨b,rfl⟩
  exact (QuotientGroup.quotientMulEquivOfEq ker.symm).trans
    ((QuotientGroup.quotientKerEquivRange h).trans (MulEquiv.subgroupCongr ran))
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard
